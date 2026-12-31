import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); v2[14] wrapped on R_A. -/
section
variable [_ca : H16CutA]
section
open scoped Classical Topology
open Hilbert16 Set Function Topology MeasureTheory
namespace Hilbert16.Continuation
private theorem zero_on_interval : ∀ {B : Type} [inst : NormedAddCommGroup B] [inst_1 : NormedSpace Real B] {I : Set Real} {g : Real → B},IsPreconnected I → Membership.mem Filter.atTop I → AnalyticOnNhd Real g I → Filter.Eventually (fun (t : Real) => Eq (g t) (0 : B)) Filter.atTop → EqOn g (fun (x : Real) => (0 : B)) I := @H16CutA.t8 _ca
end Hilbert16.Continuation
namespace Hilbert16.Elimination.Box
private theorem ordinary_near : ∀ {B : Elimination.Box} {p : Prod (X B) (Y B) → Prop},Filter.Eventually (fun (q : Prod (X B) (Y B)) => p q) (ranges B) → Filter.Eventually (fun (y : Y B) => Filter.Eventually (fun (q : Prod (X B) (Y B)) => p q) (SProd.sprod (free B) (nhds y))) (nhds (b B)) := @H16CutA.t49 _ca
private theorem ranges_le_nearby : ∀ (B : Elimination.Box),LE.le (ranges B) (nearby B) := @H16CutA.t50 _ca
end Hilbert16.Elimination.Box
namespace Hilbert16.Elimination.Scales.First
private theorem small : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {F : Elimination.Box.Scalar B} (H : Elimination.Scales.First D F),LT.lt (0 : Flags.Exponent n) (order H) → Elimination.Box.Small B F := @H16CutA.t118 _ca
end Hilbert16.Elimination.Scales.First
namespace Hilbert16.Expansion.Decays
private theorem tendsto : ∀ {X : Type} {l : Filter X} {V : X → Real} {f : X → Complex},Expansion.Decays l V f → Filter.Tendsto V l Filter.atTop → Filter.Tendsto f l (nhds (0 : Complex)) := @H16CutA.t156 _ca
end Hilbert16.Expansion.Decays
namespace Hilbert16.Flags.Layout
private theorem fixed_anchors : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) [Filter.NeBot l],Filter.Eventually (fun (x : α) => FixedAnchor L x) l := @H16CutA.t339 _ca
private theorem forward_smooth : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) (B M : Real),Ray.Smooth (forward L B M) := @H16CutA.t345 _ca
private theorem packets_iff : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {B M : Real} {P : Packet L B M → Prop},Iff (Filter.Eventually (fun (p : Packet L B M) => P p) (packets L B M)) (Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex) (h : Holo L B M b) (u : Real) (hu : LE.le (Neg.neg B) u),P { fst := a,snd := { fst := ⟨b,h⟩,snd := ⟨u,hu⟩ } }) l) := @H16CutA.t350 _ca
private theorem path_analytic_real : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex},Ready L a → ∀ (u : Real),(∀ (i : Fin (HAdd.hAdd n (1 : Nat))),dep L i → Eq (Complex.im (b i (Complex.ofReal u))) (0 : Real)) → (∀ (i : Fin (HAdd.hAdd n (1 : Nat))),dep L i → AnalyticAt Complex (b i) (Complex.ofReal u)) → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),AnalyticAt Complex (path L a b i) (Complex.ofReal u) := @H16CutA.t353 _ca
private theorem rule_conj : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) (a : α) (i : Fin (HAdd.hAdd n (1 : Nat))) (b s : Complex) (F : Fin (HAdd.hAdd n (1 : Nat)) → Complex),Eq (rule L a i (DFunLike.coe (starRingEnd Complex) b) (DFunLike.coe (starRingEnd Complex) s) (comp (DFunLike.coe (starRingEnd Complex)) F)) (DFunLike.coe (starRingEnd Complex) (rule L a i b s F)) := @H16CutA.t355 _ca
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout.Fixed
private theorem pos : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {M : Real} {L : Flags.Layout f l n},Flags.Layout.Fixed L M → LT.lt (0 : Real) M := @H16CutA.t222 _ca
end Hilbert16.Flags.Layout.Fixed
namespace Hilbert16.Flags.Layout.Ray.Smooth
private theorem rates : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g},Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Layout.Ray.Rates R i := @H16CutA.t295 _ca
end Hilbert16.Flags.Layout.Ray.Smooth
namespace Hilbert16.Flags.Layout.ShapeGeometry
private theorem at_height : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real},Flags.Layout.ShapeGeometry L a b i B C A K ε → ∀ {u : Real},LE.le (Neg.neg B) u → Flags.SideSegment (Flags.Layout.phase L a b i u) (Flags.Layout.sideRe L a b i A K u) C (Flags.Layout.rate L a b i u) ε := @H16CutA.t319 _ca
end Hilbert16.Flags.Layout.ShapeGeometry
namespace Hilbert16.Flags.PointRate
private theorem exp_growth : ∀ {F : Real → Real} {A : Real},(∀ (u : Real),LE.le A u → Flags.PointRate F u) → ∀ {u v : Real},LE.le A u → LE.le u v → LE.le (HMul.hMul (Real.exp (HDiv.hDiv (HSub.hSub v u) (2 : Real))) (F u)) (F v) := @H16CutA.t361 _ca
private theorem rate_grows : ∀ {F : Real → Real} {A : Real},(∀ (u : Real),LE.le A u → Flags.PointRate F u) → Filter.Tendsto (deriv F) Filter.atTop Filter.atTop := @H16CutA.t363 _ca
end Hilbert16.Flags.PointRate
namespace Hilbert16.Gluing
private theorem dbar_add : ∀ {f g : Complex → Complex} {z : Complex},DifferentiableAt Real f z → DifferentiableAt Real g z → Eq (CauchyGreen.dbar (fun (v : Complex) => HAdd.hAdd (f v) (g v)) z) (HAdd.hAdd (CauchyGreen.dbar f z) (CauchyGreen.dbar g z)) := @H16CutA.t430 _ca
private theorem dbar_congr : ∀ {f g : Complex → Complex} {z : Complex},Filter.EventuallyEq (nhds z) f g → Eq (CauchyGreen.dbar f z) (CauchyGreen.dbar g z) := @H16CutA.t431 _ca
private theorem dbar_exp : ∀ {f : Complex → Complex} {z : Complex},DifferentiableAt Real f z → Eq (CauchyGreen.dbar (fun (v : Complex) => Complex.exp (f v)) z) (HMul.hMul (Complex.exp (f z)) (CauchyGreen.dbar f z)) := @H16CutA.t432 _ca
end Hilbert16.Gluing
namespace Hilbert16.Flags.Exponent
private theorem inj {n : ℕ} {x y : Exponent (n + 1)} (h : head x = head y) (k : tail x = tail y) : x = y := by rw [← cons_head_tail x, ← cons_head_tail y, h, k]
end Hilbert16.Flags.Exponent
end
section -- module Hilbert16.Flags.Variations.OrdinaryCapture
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Response GraphTangent
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
    {P : Profile n ι} {v w y : ι → ℂ} {D : Tree n (ι → ℂ) (n+1)}
theorem OrdinaryReady.near (h : P.OrdinaryReady y) :
    ∀ᶠ a in 𝓝 y,P.Root L bg 0 (0,a) (P.ordinary L bg a) :=
  ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually (h.section (x:=(0,y))).1.near)
theorem OrdinaryReady.unique_radius (h : P.OrdinaryReady y) :
    ∃ r > 0,∀ᶠ a in 𝓝 y,∀ b,‖b-a‖ ≤ r → P.Root L bg 0 (0,a) b → b = P.ordinary L bg a := by
  have hg := (h.section (x:=(0,y)) (L:=L) (bg:=bg)).1.graph
  obtain ⟨A,hA,B,hB,he⟩ := mem_nhds_prod_iff.mp hg
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨r/2,half_pos hr,?_⟩
  have ha : ∀ᶠ a in 𝓝 y,((0,a) : (Point n (ι → ℂ))) ∈ A :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hA
  filter_upwards [ha,Metric.ball_mem_nhds y (half_pos hr)] with a ha hb b hd he'
  refine (he (a:=((0,a),b)) ⟨ha,hB ?_⟩).mp he'
  change dist a y < r/2 at hb
  change dist b y < r
  rw [← dist_eq_norm] at hd
  linarith [dist_triangle b a y]
theorem OrdinaryReady.capture (h : P.OrdinaryReady y) :
    ∃ r > 0,∀ᶠ a in 𝓝 y,∀ x : (Point n (ι → ℂ)),x.2 = a →
      P.Capture L bg 0 x r ∧ AnalyticAt ℂ (P.restore L bg 0) x ∧ ‖P.restore L bg 0 x - x.2‖ < r := by
  obtain ⟨r,hr,hg⟩ := h.unique_radius (L:=L) (bg:=bg)
  have ha := h.analytic (L:=L) (bg:=bg)
  have hd : ∀ᶠ a in 𝓝 y,‖P.ordinary L bg a - a‖ < r := by
    apply (ha.continuousAt.sub continuousAt_id).norm.tendsto.eventually_lt_const
    simpa [h.value] using hr
  have hf : P.restore L bg 0 = P.ordinary L bg ∘ Prod.snd := funext h.restore_eq
  refine ⟨r,hr,?_⟩
  filter_upwards [ha.eventually_analyticAt,hd,eventually_eventually_nhds.mpr hg,
    eventually_eventually_nhds.mpr (h.near (L:=L) (bg:=bg))] with a ha hd hu hh x hx
  subst a
  have hs : AnalyticAt ℂ (P.restore L bg 0) x := by rw [hf];exact ha.comp analyticAt_snd
  refine ⟨⟨hs.continuousAt,?_,?_⟩,hs,by rwa [h.restore_eq]⟩
  · filter_upwards [continuousAt_snd.tendsto.eventually hh] with t ht
    rw [h.restore_eq,h.root_iff];exact ht
  filter_upwards [continuousAt_snd.tendsto.eventually hu] with t ht b hb he
  rw [h.restore_eq];exact ht b hb ((h.root_iff _ _).mp he)
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Variations.OrdinaryCapture
section -- module Hilbert16.Flags.Intrinsic.Columns
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (P : Profile n ι) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
public structure Columns where
  inc : ComplexSpace E →L[ℂ] ((ι→ℂ))
  prj : ((ι→ℂ)) →L[ℂ] ComplexSpace E
  left : LeftInverse prj inc
  ker : ∀ w,w ∈ P.offsets ↔ prj w=0
  real : ∀ w,lift (retract (inc (incline E w)))=inc (incline E w)
  reality : ∀ v,∃ w,prj (lift v)=incline E w
namespace Columns
public def start : Columns (Profile.empty : Profile n (Fin (Module.finrank ℝ E))) E where
  inc := ContinuousLinearMap.id ℂ _
  prj := ContinuousLinearMap.id ℂ _
  left _ := rfl
  ker _ := Iff.rfl
  real _ := rfl
  reality v := ⟨(realCoords E).symm v,(congrArg lift ((realCoords E).apply_symm_apply v)).symm⟩
variable {E P} (C : Columns P E) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι→ℝ)
public def window (w : ComplexSpace E) := lift y + C.inc (w-C.prj (lift y))
public def embed := P.ordinary L bg ∘ C.window y
omit [Fintype ι] in
lemma window_center : C.window y (C.prj (lift y)) = lift y := by simp [window]
lemma window_analytic (w : ComplexSpace E) : AnalyticAt ℂ (C.window y) w :=
  analyticAt_const.add ((C.inc.analyticAt _).comp (analyticAt_id.sub analyticAt_const))
omit [Fintype ι] in
lemma window_left : LeftInverse C.prj (C.window y) := fun w => by rw [window,map_add,C.left,add_sub_cancel]
omit [Fintype ι] in
lemma window_real (w : E) : lift (retract (C.window y (incline E w))) = C.window y (incline E w) := by
  obtain ⟨z,hz⟩ := C.reality y
  rw [window,hz,← map_sub,← C.real (w-z)]
  ext j; exact Complex.ofReal_add _ _
variable {y L bg} (h : P.OrdinaryReady (lift y))
include h
lemma center : C.embed L bg y (C.prj (lift y)) = lift y := by
  rw [embed,comp_apply,window_center,h.value]
lemma analytic : AnalyticAt ℂ (C.embed L bg y) (C.prj (lift y)) :=
  h.analytic.comp_of_eq (C.window_analytic y _) (C.window_center y)
lemma ordinary_prj : C.prj ∘ P.ordinary L bg =ᶠ[𝓝 (lift y)] C.prj := by
  filter_upwards [h.near (L:=L) (bg:=bg)] with w hw
  exact sub_eq_zero.mp ((map_sub ..).symm.trans ((C.ker _).mp hw.1))
theorem onto : C.embed L bg y ∘ C.prj =ᶠ[𝓝 (lift y)] P.ordinary L bg := by
  have ht : Tendsto (C.window y ∘ C.prj) (𝓝 (lift y)) (𝓝 (lift y)) := by
    conv_rhs => rw [← C.window_center y]
    exact (C.window_analytic y _).continuousAt.tendsto.comp (C.prj.continuous.tendsto _)
  have hu : Tendsto (P.ordinary L bg) (𝓝 (lift y)) (𝓝 (lift y)) :=
    by simpa only [h.value] using (h.analytic (L:=L) (bg:=bg)).continuousAt.tendsto
  have hv := (h.section (L:=L) (bg:=bg) (x:=(0,lift y))).1.graph
  filter_upwards [((tendsto_const_nhds (x:=0)).prodMk_nhds ht |>.prodMk_nhds hu).eventually hv,
    C.ordinary_prj (L:=L) (bg:=bg) h,h.near (L:=L) (bg:=bg)] with u he hp hw
  refine (he.mp ⟨(C.ker _).mpr ?_,hw.2⟩).symm
  change C.prj (P.ordinary L bg u - C.window y (C.prj u)) = 0
  change C.prj (P.ordinary L bg u)=_ at hp
  rw [map_sub,C.window_left,hp,sub_self]
lemma domain {O : Set (ComplexSpace E)} (ho : O ∈ 𝓝 (C.prj (lift y))) :
    P.ordinary L bg ⁻¹' (C.embed L bg y '' O) ∈ 𝓝 (lift y) := by
  filter_upwards [(C.prj.continuous.tendsto _).eventually ho,C.onto (L:=L) (bg:=bg) h] with u hu he
  exact ⟨_,hu,he⟩
end Columns
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Intrinsic.Columns
section -- module Hilbert16.Flags.Intrinsic.ColumnStep
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Profile.Columns
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {P : Profile n ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : Columns P (E × ℝ)) (D : Tree n (ι→ℂ) (n+1))
private lemma split_real (w : E × ℝ) :
    incline ((E × ℝ)) w=((extendArrow (ContinuousLinearMap.inl ℝ E ℝ))) (((extendArrow (ContinuousLinearMap.fst ℝ E ℝ))) (incline ((E × ℝ)) w))+(((extendMap (E × ℝ) (ContinuousLinearMap.snd ℝ E ℝ))) (incline ((E × ℝ)) w)) • ((incline (E × ℝ) (0,1))) := by
  rw [extendArrow_eq,extendArrow_eq,extendMap_eq]
  change _ = incline ((E × ℝ)) (w.1,0) + w.2 • ((incline (E × ℝ) (0,1)))
  rw [← map_smul,← map_add]
  simp
theorem split_complex (w : ComplexSpace ((E × ℝ))) : w=((extendArrow (ContinuousLinearMap.inl ℝ E ℝ))) (((extendArrow (ContinuousLinearMap.fst ℝ E ℝ))) w)+(((extendMap (E × ℝ) (ContinuousLinearMap.snd ℝ E ℝ))) w) • ((incline (E × ℝ) (0,1))) := by
  rw [← line_I ((E × ℝ)) w,line]
  simp only [map_add,map_smul]
  conv_lhs => rw [split_real (project ((E × ℝ)) Complex.reCLM w),split_real (project ((E × ℝ)) Complex.imCLM w)]
  simp only [smul_eq_mul,add_smul,smul_add,mul_smul]
  abel
public def vertical := retract (C.inc ((incline (E × ℝ) (0,1))))
public def slot := (extendMap ((E × ℝ)) (ContinuousLinearMap.snd ℝ E ℝ)).comp C.prj
omit [Fintype ι] in
lemma direction : lift C.vertical = C.inc ((incline (E × ℝ) (0,1))) := C.real _
omit [Fintype ι] in
lemma unit : C.slot (lift C.vertical)=1 := by rw [direction,slot,ContinuousLinearMap.comp_apply,C.left,extendMap_eq];rfl
omit [Fintype ι] in
lemma extend_offset (z : ((ι→ℂ))) (hz : z ∈ (P.step (lift C.vertical) D).offsets) :
    z - C.slot z • lift C.vertical ∈ P.offsets := by
  obtain ⟨s,hs⟩ := hz
  have he := (C.ker _).mp hs
  rw [map_sub,map_smul,direction,C.left,sub_eq_zero] at he
  have : C.slot z=s := by
    rw [slot,ContinuousLinearMap.comp_apply,he,map_smul,extendMap_eq]
    simp
  rwa [this]
public def step : Columns (P.step (lift C.vertical) D) E where
  inc := C.inc.comp ((extendArrow (ContinuousLinearMap.inl ℝ E ℝ)))
  prj := (((extendArrow (ContinuousLinearMap.fst ℝ E ℝ)))).comp C.prj
  left w := by
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,C.left]
    rw [← line_I E w,line]
    simp only [map_add,map_smul,extendArrow_eq]
    rfl
  ker w := by
    change (∃ c : ℂ,w-c • lift C.vertical ∈ P.offsets) ↔ ((extendArrow (ContinuousLinearMap.fst ℝ E ℝ))) (C.prj w)=0
    simp only [C.ker,direction,map_sub,map_smul,C.left ((incline (E × ℝ) (0,1))),sub_eq_zero]
    constructor
    · rintro ⟨s,hs⟩
      rw [hs,map_smul,extendArrow_eq]
      simp
    intro h
    refine ⟨C.slot w,?_⟩
    nth_rw 1 [split_complex (C.prj w)]
    rw [h,map_zero,zero_add]
    rfl
  real w := by simp only [ContinuousLinearMap.comp_apply,extendArrow_eq,C.real]
  reality x := by
    obtain ⟨w,hw⟩ := C.reality x
    exact ⟨w.1,by rw [ContinuousLinearMap.comp_apply,hw,extendArrow_eq];rfl⟩
omit [Fintype ι] in
lemma step_center {y : ι→ℝ} {e : E} {c : ℝ} (h : C.prj (lift y) = incline ((E × ℝ)) (e,c)) :
    (C.step D).prj (lift y)=incline E e := by
  rw [step,ContinuousLinearMap.comp_apply,h,extendArrow_eq]
  rfl
omit [Fintype ι] in
lemma window_factor (y : ι→ℝ) (w : ComplexSpace ((E × ℝ))) :
    C.window y w=(C.step D).window y (((extendArrow (ContinuousLinearMap.fst ℝ E ℝ))) w)+(((extendMap (E × ℝ) (ContinuousLinearMap.snd ℝ E ℝ))) (w-C.prj (lift y))) • lift C.vertical := by
  change lift y + C.inc (w-C.prj (lift y)) = lift y + C.inc (((extendArrow (ContinuousLinearMap.inl ℝ E ℝ))) (((extendArrow (ContinuousLinearMap.fst ℝ E ℝ))) w - ((extendArrow (ContinuousLinearMap.fst ℝ E ℝ))) (C.prj (lift y)))) + _ • _
  nth_rw 1 [split_complex (w-C.prj (lift y))]
  rw [map_add,map_smul,add_assoc,direction,map_sub ((extendArrow (ContinuousLinearMap.fst ℝ E ℝ)))]
end Hilbert16.Flags.Layout.Profile.Columns
end
end -- module Hilbert16.Flags.Intrinsic.ColumnStep
section -- module Hilbert16.Flags.Intrinsic.ColumnDomain
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {P : Profile n ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ}
theorem empty_restore (q : ℕ) (u : Point n ((ι→ℂ))) : Profile.empty.restore L bg q u=u.2 :=
  (Section.empty (L:=L) (bg:=bg) (q:=q) (u:=u)).canonical.eq_of_nhds
theorem empty_ordinary : Profile.empty.ordinary L bg=id := funext fun x => empty_restore 0 (0,x)
lemma OrdinaryReady.fixed (h : P.OrdinaryReady (Complexify.lift y)) :
    ∀ᶠ z in 𝓝 (Complexify.lift y),P.solves 0 (0,z) → P.ordinary L bg z = z := by
  obtain ⟨r,hr,he⟩ := h.unique_radius (L:=L) (bg:=bg)
  filter_upwards [he] with z he hz
  refine (he z (by simpa using hr.le) ⟨?_,(h.same (x:=point L bg (0,z) z) (x':=(0,z)) rfl).mpr hz⟩).symm
  obtain ⟨S,hs⟩ := P.offset_subspace
  rw [← hs,sub_self];exact S.zero_mem
namespace Columns
theorem embed_start (L : Layout f l n) (bg : Fin (n+1) → ComplexSpace E → ℂ) (y) :
    (start (n:=n) E).embed L bg y=id := by
  rw [embed,empty_ordinary,id_comp]
  exact funext fun _ => add_sub_cancel _ _
variable (C : Columns P E) (h : P.OrdinaryReady (Complexify.lift y))
include h
include C in
theorem same {β : Type} {m : Filter β} {u v : β→((ι→ℂ))}
    (hu : Tendsto u m (𝓝 (Complexify.lift y))) (hv : Tendsto v m (𝓝 (Complexify.lift y)))
    (he : ∀ᶠ x in m,u x-v x ∈ P.offsets) :
    P.ordinary L bg ∘ u =ᶠ[m] P.ordinary L bg ∘ v := by
  have ha := C.onto (L:=L) (bg:=bg) h
  filter_upwards [hu.eventually ha,hv.eventually ha,he] with x hu hv he
  have hh := sub_eq_zero.mp ((map_sub C.prj _ _).symm.trans ((C.ker _).mp he))
  exact hu.symm.trans ((congrArg (C.embed L bg y) hh).trans hv)
theorem embed_left : C.prj ∘ C.embed L bg y =ᶠ[𝓝 (C.prj (Complexify.lift y))] id := by
  have ht := (C.window_analytic y (C.prj (Complexify.lift y))).continuousAt.tendsto
  rw [window_center] at ht
  exact ((C.ordinary_prj (L:=L) (bg:=bg) h).comp_tendsto ht).trans (.of_forall (C.window_left y))
variable (K : Columns P (E × ℝ)) {D : Tree n (ι→ℂ) (n+1)}
  (hg : (P.step (lift K.vertical) D).OrdinaryReady (Complexify.lift y))
include hg
theorem step_project :
    P.ordinary L bg ∘ ((K.step D)).embed L bg y =ᶠ[𝓝 (((K.step D)).prj (Complexify.lift y))] ((K.step D)).embed L bg y := by
  have ht := (((K.step D)).window_analytic y (((K.step D)).prj (Complexify.lift y))).continuousAt.tendsto
  rw [window_center] at ht
  have hh := (((K.step D)).analytic (L:=L) (bg:=bg) hg).continuousAt.tendsto
  rw [center _ hg] at hh
  filter_upwards [ht.eventually (hg.near (L:=L) (bg:=bg)),hh.eventually (h.fixed (L:=L) (bg:=bg))] with u hu hv
  exact hv ((h.same (x:=(0,((K.step D)).embed L bg y u)) (x':=point L bg (0,((K.step D)).window y u) (((K.step D)).embed L bg y u)) rfl).mpr hu.2.1)
theorem step_domain {O : Set (ComplexSpace (E × ℝ))} (ho : O ∈ 𝓝 (K.prj (Complexify.lift y))) :
    ∃ J ∈ 𝓝 (((K.step D)).prj (Complexify.lift y)),((K.step D)).embed L bg y '' J ⊆ K.embed L bg y '' O := by
  have ht := (((K.step D)).analytic (L:=L) (bg:=bg) hg).continuousAt.tendsto
  rw [center _ hg] at ht
  refine ⟨_,?_,image_preimage_subset ..⟩
  filter_upwards [ht.eventually (K.domain h ho),K.step_project (L:=L) (bg:=bg) h hg] with w hw he
  change _ ∈ K.embed L bg y '' O
  rw [← he];exact hw
end Columns
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Intrinsic.ColumnDomain
section -- module Hilbert16.Flags.DeckDepth
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable [l.NeBot] {M:ℝ}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (h : D.Draft bg B y d) (u : D.Rows bg B A p d)
  (h' : D.Draft bg (B+1) y d) (u' : D.Rows bg (B+1) A (p+1) d)
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p+4 ≤ (d:ℝ)) (hk : p ≤ (k:ℝ))
variable (j : ι)
variable (hj : i ≠ 0)
include hg hs h u hM hA hp hd
theorem Rows.echo_depth : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ u : ℝ,0 < u → ∀ᶠ x in (D.active bg B i A p) δ,
    0 < (TargetFamily.depthCost (D.sample bg B) i) x ∧ (TargetFamily.depthCost (D.sample bg B) i) x/2 ≤ ((D.echo bg B) i).depthCost i x ∧
    (u ≤ ((D.sample bg B)).depthTilt i x → u/4*(TargetFamily.depthCost (D.sample bg B) i) x ≤ height i (((D.echo bg B) i).point x)) := by
  obtain ⟨S⟩ := h.sampling.attains hg hs
  filter_upwards [u.echo_cost hg hs h hM hA hp hd (i:=i)] with δ h u hu
  have ht := (S.grows i).mono_left (show (D.active bg B i A p) δ ≤ (late m B) from TargetFamily.part_le)
  have hh := TargetFamily.shifted_depth ht h.2.2.2.2 h.2.2.2.1 (half_pos hu)
  filter_upwards [hh,h.2.2.2.2,ht.eventually_gt_atTop 0] with x hx he ht
  refine ⟨hx.1,hx.2.1,fun hb => ?_⟩
  have hp : u/2 ≤ ((D.echo bg B) i).depthTilt i x := by linarith [(abs_le.mp hx.2.2.2).1]
  have hr : 0 < ((D.echo bg B) i).speed i x := he.symm ▸ ht
  rw [TargetFamily.depth_height _ _ _ hr.ne']
  calc
    _ = ((TargetFamily.depthCost (D.sample bg B) i) x/2)*(u/2) := by ring
    _ ≤ _ := mul_le_mul hx.2.1 hp (half_pos hu).le ((half_pos hx.1).le.trans hx.2.1)
include hj
theorem Rows.child_depth : ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ t > (0:ℝ),∀ᶠ x in ((D.overlap bg B i A p)) δ,
    defectSize 2 (((fun i => ((fun t => component (D.row t) j)) i ∘ Prod.fst)) (prev i) x) ((TargetFamily.place (D.sample bg B)) x) ≤ Real.exp (-t*(TargetFamily.depthCost (D.sample bg B) i) x) := by
  filter_upwards [u.echo_depth hg hs h hM hA hp hd (i:=i),
    u.lower_charge hg hs h hM hA hp hd j hj] with δ h hc
  obtain ⟨t,ht,hc⟩ := hc
  refine ⟨t/2,half_pos ht,?_⟩
  filter_upwards [hc,(h 1 one_pos).filter_mono (show ((D.overlap bg B i A p)) δ ≤ (D.active bg B i A p) δ from inf_le_left)] with x hc hh
  exact hc.trans (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hh.2.1 ht.le]))
theorem Rows.overlap_data : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ u : ℝ,0 < u → ∃ k > (0:ℝ),∀ᶠ x in ((D.overlap bg B i A p)) δ,
    u ≤ ((D.sample bg B)).depthTilt i x → DiscEstimate.DiscData 2 (((fun i => ((fun t => component (D.row t) j)) i ∘ Prod.fst)) i x-((fun i => ((fun t => component (D.row t) j)) i ∘ Prod.fst)) (prev i) x) ((TargetFamily.place (D.sample bg B)) x) (2*Real.exp (-k*(TargetFamily.depthCost (D.sample bg B) i) x)) := by
  filter_upwards [u.gap i hj,u.echo_same (i:=i),u.echo_cost hg hs h hM hA hp hd (i:=i),
    u.echo_damping hg hs h hM hA hp hd j (i:=i),
    u.regular i,
    u.regular (prev i),
    u.child_depth hg hs h hM hA hp hd j hj,
    u.echo_depth hg hs h hM hA hp hd (i:=i)] with δ hgap hsame hc he hp hj hs hd u hu
  obtain ⟨t,ht,C,hh⟩ := hgap
  have ht' := half_pos ht
  obtain ⟨s,hs,hS⟩ := hs
  let k := min (t/2*(u/4)) s
  refine ⟨k,lt_min (by positivity) hs,?_⟩
  have h₁ : ((D.overlap bg B i A p)) δ ≤ (D.active bg B i A p) δ := inf_le_left
  have h₂ : ((D.overlap bg B i A p)) δ ≤ ((D.sample bg B)).part A p (prev i) δ := inf_le_right
  have hgap : Expansion.Estimate (((D.overlap bg B i A p)) δ) (height i ∘ ((D.echo bg B) i).point)
      (fun x => ((fun i => ((fun t => component (D.row t) j)) i ∘ Prod.fst)) i x ((TargetFamily.place (D.sample bg B)) x)-((fun i => ((fun t => component (D.row t) j)) i ∘ Prod.fst)) (prev i) x ((TargetFamily.place (D.sample bg B)) x)) t := by
    refine ⟨C,?_⟩
    filter_upwards [hh,hsame.filter_mono h₁] with x hx he
    simp only [comp_apply,he.2]
    exact (norm_le_pi_norm (D.row i x.1 x.2-D.row (prev i) x.1 x.2) j).trans hx
  filter_upwards [hgap.absorb ((hc.1.large i le_rfl).mono_left h₁) (half_lt_self ht),
    (hd u hu).filter_mono h₁,(he.2 (t/2) ht'.le).filter_mono h₁,hS,
    hp.filter_mono h₁,hj.filter_mono h₂] with x hgap hd hp hj h₁ h₂ hx
  have hmain : Real.exp (-(t/2)*height i (((D.echo bg B) i).point x)) ≤ Real.exp (-k*(TargetFamily.depthCost (D.sample bg B) i) x) := by
    rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hd.1.le).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hd.2.2 hx) ht'.le))
  have hnext : Real.exp (-s*(TargetFamily.depthCost (D.sample bg B) i) x) ≤ Real.exp (-k*(TargetFamily.depthCost (D.sample bg B) i) x) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hd.1.le)
  rw [two_mul]
  refine DiscEstimate.difference (contDiffAt_pi.mp h₁.1 j) (contDiffAt_pi.mp h₂.1 j) ((hgap.trans hmain).trans (le_add_of_nonneg_right (Real.exp_pos _).le)) ?_
  exact fun j hj' => add_le_add ((defectSize_le hj').trans (hp.trans hmain)) ((defectSize_le hj').trans (hj.trans hnext))
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckDepth
section -- module Hilbert16.Flags.DeckBelt
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable [l.NeBot] {M:ℝ}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (h : D.Draft bg B y d) (u : D.Rows bg B A p d)
  (h' : D.Draft bg (B+1) y d) (u' : D.Rows bg (B+1) A (p+1) d)
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p+4 ≤ (d:ℝ)) (hk : p ≤ (k:ℝ))
variable (j : ι)
variable (hj : i ≠ 0)
variable (hd' : p+5 ≤ (d:ℝ))
omit [l.NeBot] in
lemma less_defect (u : ℂ→ℂ) (t : ℂ) : defectSize 1 u t ≤ defectSize 2 u t :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => norm_nonneg _)
include hg hs h h' u' hM hA hp hk hj hd'
theorem Draft.overlap_disc : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ η : ℝ,0 < η → ∃ s > (0:ℝ),∀ᶠ x in ((D.overlap bg B i A p)) δ,
    η ≤ ((D.sample bg B)).depthTilt i x → ∀ t,dist t x.2 ≤ ((radius k (β:=β))) x →
      DiscEstimate.DiscData 2 (((fun i => ((fun t => component (D.row t) j)) i ∘ Prod.fst)) i x - ((fun i => ((fun t => component (D.row t) j)) i ∘ Prod.fst)) (prev i) x) t (2*Real.exp (-s*(TargetFamily.depthCost (D.sample bg B) i) x)) := by
  have hu := u'.overlap_data hg hs h' hM hA (by linarith : 2 ≤ p+1) (by linarith : p+1+4 ≤ (d:ℝ)) j hj
  obtain ⟨ε,hε,hu⟩ := ((TestPath.small_parameters one_pos).and hu).exists
  filter_upwards [TestPath.small_parameters (half_pos hε.1)] with δ hδ η hη
  let R := surround (((D.overlap bg B i A p)) δ) Prod.snd ((radius k (β:=β)))
  have h₀ : R ≤ surround ((D.active bg B i A p) δ) Prod.snd ((radius k (β:=β))) := surround.mono_base inf_le_left
  have hW : R ≤ halo m B k := h₀.trans (surround.mono_base TargetFamily.part_le)
  have hh := h.nest hg hs h' (by linarith [hM.large] : 0 ≤ A) hp hk hδ.1.le (hδ.2.trans_lt (half_lt_self hε.1))
  have ht : Tendsto projectDisc R (((D.sample bg (B+1))).overlap A (p+1) i ε) :=
    le_inf ((hh i).mono_left h₀) ((hh (prev i)).mono_left (surround.mono_base inf_le_right))
  have hC := h.carry hg hs h' (k:=k) (half_pos hη).le (half_lt_self hη) i
  have hD := h.cost (k:=k) (A:=A) (p:=p) (i:=i) (δ:=δ) hg hs h'
  obtain ⟨s,hs,hu⟩ := hu (η/2) (half_pos hη)
  refine ⟨s/4,by positivity,?_⟩
  filter_upwards [surround.every.mp (ht.eventually hu),surround.every.mp (hC.filter_mono hW),surround.every.mp (hD.filter_mono h₀),
    TargetFamily.part_here.filter_mono (show ((D.overlap bg B i A p)) δ ≤ (D.active bg B i A p) δ from inf_le_left)] with x hu hc hd hx hη t ht
  have hc := (hc t ht ⟨hx.1.1,hη⟩).2
  refine (hu t ht hc).weaken (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hdepth := mul_le_mul_of_nonneg_left (hd t ht) hs.le
  linarith
include u
theorem Draft.belt_decay : ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ s > (0:ℝ),∀ᶠ x in (TargetFamily.belt (D.sample bg B) i) ε,
    defectSize 1 (((fun ε x => mixture (D.gates bg ε (Prod.fst x) i) (((fun i => ((fun t => component (D.row t) j)) i ∘ Prod.fst)) i x) (((fun i => ((fun t => component (D.row t) j)) i ∘ Prod.fst)) (prev i) x))) ε x) ((TargetFamily.place (D.sample bg B)) x) ≤ Real.exp (-s*(TargetFamily.depthCost (D.sample bg B) i) x) := by
  have hd : p+4 ≤ (d:ℝ) := by linarith
  obtain ⟨S⟩ := h.sampling.attains hg hs
  filter_upwards [ArcCenters.taper_width.eventually (h.overlap_disc hg hs h' u' hM hA hp hk j hj hd'),
    ArcCenters.taper_width.eventually (u.child_depth hg hs h hM hA hp hd j hj),
    ArcCenters.taper_width.eventually (u.regular (prev i)),
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hD hC hS he
  obtain ⟨t,ht,hD⟩ := hD (ε/4) (div_pos he.1 (by norm_num))
  obtain ⟨U,hu,hC⟩ := hC
  let s := min (t/4) (U/2)
  have hpos : 0 < s := lt_min (by positivity) (by positivity)
  have ht' : s ≤ t/4 := min_le_left _ _
  have hu' : s ≤ U/2 := min_le_right _ _
  refine ⟨s,hpos,?_⟩
  have hB := TargetFamily.belt_prop (P:=(D.sample bg B)) (i:=i) (h.tapers hg hs u hM hA hp he)
  have h₀ : (TargetFamily.belt (D.sample bg B) i) ε ≤ (late m B) := TargetFamily.belt_le
  have h₁ : (TargetFamily.belt (D.sample bg B) i) ε ≤ ((D.overlap bg B i A p)) (5*ε) := le_inf (le_inf h₀ (le_principal_iff.mpr (hB.mono fun _ h => h.1)))
    (le_inf h₀ (le_principal_iff.mpr (hB.mono fun _ h => h.2.1 hj)))
  let R := S.reindex (tendsto_id.mono_left h₀)
  have hw : ∀ᶠ x in (TargetFamily.belt (D.sample bg B) i) ε,|(((D.sample bg B)).place x).im| * ((D.sample bg B)).speed i x ≤ 2 := hB.mono fun _ h => h.1.1.1.2.1
  have hcap := R.depth_cap (i:=i) hw (k+3) 2 ht
  filter_upwards [hB,hcap,hD.filter_mono h₁,hC.filter_mono h₁,hS.filter_mono (h₁.trans inf_le_right),
    h.gate_cap hg hs u hM hA hp (i:=i) he,
    R.depth_absorb (i:=i) hw 16 9 hpos,R.depth_absorb (i:=i) hw 2 0 hpos,
    (R.depth_grows (i:=i) hw).eventually_gt_atTop 0] with x hB hcap hD hC hS hG hF h₂ hd
  have hH := hB.2.2.2.1
  have hV : (((D.sample bg B)).place x).im = x.2.im := rfl
  have hF : 16/|x.2.im|^9 ≤ Real.exp (s*(TargetFamily.depthCost (D.sample bg B) i) x) := hV ▸ hF hH
  have h₂ : 2 ≤ Real.exp (s*(TargetFamily.depthCost (D.sample bg B) i) x) := by
    have hu := h₂ hH
    rw [pow_zero,div_one] at hu
    exact hu
  have hcap : JetCap 2 (((fun i => ((fun t => component (D.row t) j)) i ∘ Prod.fst)) i x-((fun i => ((fun t => component (D.row t) j)) i ∘ Prod.fst)) (prev i) x) ((TargetFamily.place (D.sample bg B)) x) (Real.exp (-(t/2)*(TargetFamily.depthCost (D.sample bg B) i) x)) := hcap hH _ (fun w hw =>
    hD hB.2.2.1.1 w hw)
  have hdecay (q : ℝ) (hq : 2*s ≤ q) : Real.exp (s*(TargetFamily.depthCost (D.sample bg B) i) x)*Real.exp (-q*(TargetFamily.depthCost (D.sample bg B) i) x) ≤ Real.exp (-s*(TargetFamily.depthCost (D.sample bg B) i) x) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    change 0 < (TargetFamily.depthCost (D.sample bg B) i) x at hd
    nlinarith only [mul_le_mul_of_nonneg_right hq hd.le]
  have hu := (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos (-U*(TargetFamily.depthCost (D.sample bg B) i) x)).le).trans (hdecay U (by linarith))
  have ht := (mul_le_mul_of_nonneg_right hF (Real.exp_pos (-(t/2)*(TargetFamily.depthCost (D.sample bg B) i) x)).le).trans (hdecay (t/2) (by linarith))
  have hC := (less_defect _ _).trans hC
  have hS : ContDiffAt ℝ 2 (((fun i => ((fun t => component (D.row t) j)) i ∘ Prod.fst)) (prev i) x) ((TargetFamily.place (D.sample bg B)) x) := (contDiffAt_pi.mp hS.1 j).of_le (by norm_num)
  rw [defectSize_one] at hC ⊢
  refine (hG.mix_defect hcap hS).trans ?_
  change _+8*(|x.2.im|^9)⁻¹*Real.exp (-(t/2)*(TargetFamily.depthCost (D.sample bg B) i) x) ≤ _
  rw [div_eq_mul_inv] at ht
  linarith
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckBelt
section -- module Hilbert16.Flags.DeckHigh
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable [l.NeBot] {M:ℝ}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (h : D.Draft bg B y d) (u : D.Rows bg B A p d)
  (h' : D.Draft bg (B+1) y d) (u' : D.Rows bg (B+1) A (p+1) d)
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p+4 ≤ (d:ℝ)) (hk : p ≤ (k:ℝ))
variable (j : ι)
variable (hj : i ≠ 0)
variable (hd' : p+5 ≤ (d:ℝ))
include hg hs h h' u' hM hA hp hk hj hd'
include u
theorem Draft.high_decay : ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ t>0,∀ᶠ x in (late m B),
    Highest (D.gates bg ε x.1) ((TargetFamily.place (D.sample bg B)) x) i → ((fun ε x => defectSize 1 (((fun ε => component (D.shift bg ε 0) j ∘ Prod.fst)) ε x) ((TargetFamily.place (D.sample bg B)) x))) ε x ≤ Real.exp (-t*(TargetFamily.depthCost (D.sample bg B) i) x) := by
  have hd : p+4 ≤ (d:ℝ) := by linarith
  filter_upwards [h.belt_decay hg hs u h' u' hM hA hp hk j hj hd',
    ArcCenters.taper_width.eventually (u.echo_depth hg hs h hM hA hp hd (i:=i)),
    ArcCenters.taper_width.eventually (u.echo_damping hg hs h hM hA hp hd j (i:=i)),
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hh he hd hu
  obtain ⟨t,ht,hh⟩ := hh
  have hp' : 0 < ε/4 := div_pos hu.1 (by norm_num)
  have hc : 0 < (ε/4)/4 := by positivity
  refine ⟨t,ht,?_⟩
  filter_upwards [h.tapers hg hs u hM hA hp hu,
    eventually_inf_principal.mp hh,eventually_inf_principal.mp (he (ε/4) hp'),
    eventually_inf_principal.mp (hd.2 (t/((ε/4)/4)) (by positivity))] with x hx hh he hd h
  let s := fun i₁ => ((fun i => ((fun t => component (D.row t) j)) i ∘ Prod.fst)) i₁ x
  by_cases hχ : D.gates bg ε x.1 i =ᶠ[𝓝 ((TargetFamily.place (D.sample bg B)) x)] 1
  · have hm : ((fun ε => component (D.shift bg ε 0) j ∘ Prod.fst)) ε x =ᶠ[𝓝 ((TargetFamily.place (D.sample bg B)) x)] ((fun i => ((fun t => component (D.row t) j)) i ∘ Prod.fst)) i x := h.inner s ((component D.seed j) x.1) 0 (Nat.zero_le _) hχ
    have hZ := hx.highest h
    have hb := (he hZ.2).2.2 hZ.1.2
    change defectSize 1 (((fun ε => component (D.shift bg ε 0) j ∘ Prod.fst)) ε x) _ ≤ _
    rw [defectSize_congr hm]
    refine ((less_defect _ _).trans (hd hZ.2)).trans (Real.exp_le_exp.mpr ?_)
    have he := mul_le_mul_of_nonneg_left hb (div_pos ht hc).le
    rw [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at he
    linarith
  have hm : ((fun ε => component (D.shift bg ε 0) j ∘ Prod.fst)) ε x =ᶠ[𝓝 ((TargetFamily.place (D.sample bg B)) x)] mixture (D.gates bg ε x.1 i) (s i) (s (prev i)) := by
    have hm := hx.mixture_at s ((component D.seed j) x.1) h (Nat.zero_le _)
    rwa [lowerField,if_neg hj] at hm
  exact (defectSize_congr hm _).trans_le (hh ⟨h,hχ⟩)
theorem Draft.master_decay : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ C : ℝ,0 ≤ C → ∀ᶠ x in (late m B),
    (TargetFamily.place (D.sample bg B)) x ∈ L.targetZone ((TargetFamily.anchor (D.sample bg B)) x) ((TargetFamily.background (D.sample bg B)) x) A B p i → ((fun ε x => defectSize 1 (((fun ε => component (D.shift bg ε 0) j ∘ Prod.fst)) ε x) ((TargetFamily.place (D.sample bg B)) x))) ε x ≤ Real.exp (-C*((D.sample bg B)).rayValue i x) := by
  have hd : p+4 ≤ (d:ℝ) := by linarith
  obtain ⟨S⟩ := h.sampling.attains hg hs
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ i₁,i ≤ i₁ → ∃ t>0,∀ᶠ x in (late m B),Highest (D.gates bg ε x.1) ((TargetFamily.place (D.sample bg B)) x) i₁ → ((fun ε x => defectSize 1 (((fun ε => component (D.shift bg ε 0) j ∘ Prod.fst)) ε x) ((TargetFamily.place (D.sample bg B)) x))) ε x ≤ Real.exp (-t*((D.sample bg B)).depthCost i₁ x) := by
    refine eventually_all.mpr fun i₁ => ?_
    by_cases h'₀ : i ≤ i₁
    · have hu := ((Fin.pos_iff_ne_zero.mpr hj).trans_le h'₀).ne'
      exact (h.high_decay hg hs u h' u' hM hA hp hk j hu hd').mono fun _ h _ => h
    exact .of_forall fun _ h' => (h'₀ h').elim
  filter_upwards [hh,ArcCenters.taper_width.eventually (u.child_depth hg hs h hM hA hp hd j hj),
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hh hc he C hC
  have ht (i₁ : Fin (n+1)) (hj : i ≤ i₁) (t : ℝ) (ht : 0 < t) :
      ∀ᶠ x in (late m B),(TargetFamily.place (D.sample bg B)) x ∈ L.targetActive ((TargetFamily.anchor (D.sample bg B)) x) ((TargetFamily.background (D.sample bg B)) x) A B p i₁ (5*ε) →
        Real.exp (-t*((D.sample bg B)).depthCost i₁ x) ≤ Real.exp (-C*((D.sample bg B)).rayValue i x) := by
    have h₀ : Tendsto id (((D.sample bg B)).part A p i₁ (5*ε)) (late m B) := tendsto_id.mono_left TargetFamily.part_le
    have hw := (TargetFamily.part_here (P:=(D.sample bg B)) (A:=A) (p:=p) (i:=i₁) (δ:=5*ε)).mono fun _ h => h.1.1.2.1
    exact eventually_inf_principal.mp ((S.reindex h₀).thin_depth hj hw ht hC)
  have hT := h.tapers hg hs u hM hA hp he
  have hu : ∀ᶠ x in (late m B),∀ i₁,i ≤ i₁ → Highest (D.gates bg ε x.1) ((TargetFamily.place (D.sample bg B)) x) i₁ → ((fun ε x => defectSize 1 (((fun ε => component (D.shift bg ε 0) j ∘ Prod.fst)) ε x) ((TargetFamily.place (D.sample bg B)) x))) ε x ≤ Real.exp (-C*((D.sample bg B)).rayValue i x) := by
    refine eventually_all.mpr fun i₁ => ?_
    by_cases h'₀ : i ≤ i₁
    · obtain ⟨t,hp,hh⟩ := hh i₁ h'₀
      filter_upwards [hh,ht _ h'₀ _ hp,hT] with x hh ht hT _ h
      exact (hh h).trans (ht (hT.highest h).2)
    exact .of_forall fun _ h' => (h'₀ h').elim
  obtain ⟨t,hp,hc⟩ := hc
  filter_upwards [hT,hu,TargetFamily.of_overlap hc,ht i le_rfl _ hp] with x hT hu hc ht hz
  obtain ⟨h₁,h₂,hm⟩|⟨i₁,hj,hm⟩ := hT.master (fun i₁ => ((fun i => ((fun t => component (D.row t) j)) i ∘ Prod.fst)) i₁ x) ((component D.seed j) x.1) hj hz
  · exact (defectSize_congr hm _).trans_le ((less_defect _ _).trans ((hc h₁ h₂).trans (ht h₁)))
  exact hu i₁ hj hm
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckHigh
section -- module Hilbert16.Flags.Intrinsic.VectorDefect
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags
open Complexify CauchyGreen
variable {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ} {g : (ι → ℂ) → ℂ} {z : ℂ}
open scoped Classical
lemma dbar_vector (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ g (f z)) :
    dbar (g ∘ f) z = ∑ i, fderiv ℂ g (f z) (Pi.single i 1) * dbar (fun w => f w i) z := by
  let J := fderiv ℂ g (f z)
  let H := fderiv ℝ f z
  let v := fun i => dbar (fun w => f w i) z
  have hd (i) (t) : fderiv ℝ (fun w => f w i) z t = H t i :=
    DFunLike.congr_fun (((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp z hf.hasFDerivAt).fderiv) t
  have he : v = (2:ℂ)⁻¹ • (H 1 + I • H I) := by
    ext i
    simp only [v,dbar,hd,Pi.smul_apply,smul_eq_mul,Pi.add_apply,div_eq_inv_mul]
  have hv : dbar (g ∘ f) z = J v := by
    rw [he,map_smul,map_add,map_smul,dbar,((hg.hasFDerivAt.restrictScalars ℝ).comp z hf.hasFDerivAt).fderiv]
    exact div_eq_inv_mul _ _
  have hu : v = ∑ i, v i • (Pi.single i 1 : ι → ℂ) := by
    ext j
    simp [Pi.single_apply]
  rw [hv,hu,map_sum]
  exact Finset.sum_congr rfl fun _ _ => (map_smul _ _ _).trans (mul_comm _ _)
omit [Fintype ι] in
private lemma jet_sum (k : Finset ι) (p : ι → ℂ → ℂ) (hp : ∀ i,DifferentiableAt ℝ (p i) z) :
    jetNorm (fun w => ∑ i ∈ k,p i w) z ≤ ∑ i ∈ k,jetNorm (p i) z := by
  induction k using Finset.induction with
  | empty => simp [jetNorm]
  | insert i k hi ih =>
    simp only [Finset.sum_insert hi]
    exact (jetNorm_add (hp i) (DifferentiableAt.fun_sum fun i _ => hp i)).trans (add_le_add_right ih _)
lemma jet_vector (hf : ContDiffAt ℝ 2 f z) (hg : AnalyticAt ℂ g (f z)) :
    jetNorm (dbar (g ∘ f)) z ≤ ∑ i, jetNorm (fun w => fderiv ℂ g (f w) (Pi.single i 1)) z *
      jetNorm (dbar (fun w => f w i)) z := by
  let u := fun i w => fderiv ℂ g (f w) (Pi.single i 1)
  let v := fun i => dbar (fun w => f w i)
  have he : dbar (g ∘ f) =ᶠ[𝓝 z] fun w => ∑ i,u i w * v i w := by
    filter_upwards [hf.eventually (by norm_num),hf.continuousAt.eventually hg.eventually_analyticAt] with w hf hg
    exact dbar_vector (hf.differentiableAt (by norm_num)) hg.differentiableAt
  have hu (i) : DifferentiableAt ℝ (u i) z :=
    ((scalar_clm hg _).differentiableAt.restrictScalars ℝ).comp z (hf.differentiableAt (by norm_num))
  have hv (i) : DifferentiableAt ℝ (v i) z :=
    (dbar_contDiffAt (n:=1) (contDiffAt_pi.mp hf i)).differentiableAt one_ne_zero
  rw [jetNorm_congr he]
  exact (jet_sum Finset.univ (fun i w => u i w * v i w) (fun i => (hu i).mul (hv i))).trans
    (Finset.sum_le_sum (fun i _ => jetNorm_mul (hu i) (hv i)))
variable {β : Type} {m : Filter β} {F : β → ℂ → ι → ℂ} {x : β → ℂ} {t : ι → ℂ}
theorem RecedingJets.vector_defect (h : RecedingJets m t 2 F x) (hg : AnalyticAt ℂ g t) :
    ∃ C > 0, ∀ᶠ a in m,∀ M ≥ 0,(∀ j,jetNorm (dbar (fun z => F a z j)) (x a) ≤ M) →
      jetNorm (dbar (g ∘ F a)) (x a) ≤ C*M := by
  let c := fun i => ‖fderiv ℂ g t (Pi.single i 1)‖+1
  have hu (i) : ∀ᶠ a in m,jetNorm (fun z => fderiv ℂ g (F a z) (Pi.single i 1)) (x a) ≤ c i := by
    have hh := h.comp (scalar_clm hg (Pi.single i 1)).restrictScalars.contDiffAt
    have ht := hh.value.norm.add (hh.jets 1 Nat.one_pos one_le_two)
    simp only [norm_iteratedFDeriv_one,add_zero] at ht
    exact ht.eventually_le_const (lt_add_one _)
  refine ⟨(∑ i,c i)+1,by unfold c;positivity,?_⟩
  filter_upwards [h.smooth,h.value.eventually hg.eventually_analyticAt,eventually_all.mpr hu] with a hf hg hu M hp hM
  refine (jet_vector hf hg).trans ?_
  calc
    _ ≤ ∑ i,c i * M := Finset.sum_le_sum fun i _ => mul_le_mul (hu i) (hM i) (jetNorm_nonneg _ _) (by unfold c;positivity)
    _ ≤ _ := by rw [← Finset.sum_mul];exact mul_le_mul_of_nonneg_right (lt_add_one _).le hp
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Intrinsic.VectorDefect
section -- module Hilbert16.Flags.DeckBounds
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
open CauchyGreen
variable {W R₀ : ℝ}
public def pilot (D : L.Deck m ι) (B : ℝ) (y : ι→ℝ) : L.Pilot m B y :=
  ⟨D.a,D.far,fun _ _ => lift y,ForwardArc.stationary y tendsto_const_nhds _⟩
variable [l.NeBot] (H : D.Data bg y M A B p d k)
lemma strips : ((Pilot.points (D.pilot B y) W)) ≤ (late m B) :=
  tendsto_id'.mp (late.arrives ((((D.pilot B y))).base W) ((((D.pilot B y))).lower W) ((((D.pilot B y))).height W))
include H
theorem Data.master_jets : ∀ᶠ ε in 𝓝[>] (0:ℝ),RecedingJets (late m B) (lift y) 2 ((D.shift bg) ε 0 ∘ Prod.fst) Prod.snd :=
  H.recedes.mono fun _ ht => ht 0 (late m B) le_rfl (.of_forall fun _ => .inl rfl)
lemma Data.symmetric : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in (late m B),∀ j,L.dep j →
    ((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x.1 j (conj x.2) = conj (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x.1 j x.2) := by
  filter_upwards [H.draft.mirror H.analytic H.symmetry H.rows H.fixed H.ample H.low,H.master_jets] with ε he hj
  filter_upwards [he,hj.value.eventually H.symmetry] with x he hs j hj
  change bg j ((D.shift bg) ε 0 x.1 (conj x.2)) = _
  rw [he]
  exact hs j hj
public def BoundAt (a : ℂ → ℂ) (z : ℂ) (K : ℝ) : Prop :=
  ContDiffAt ℝ 2 a z ∧ (∀ j ≤ 2,‖iteratedFDeriv ℝ j a z‖ ≤ K) ∧ ‖dbar a z‖ ≤ K*|z.im|^3
lemma Data.bounds : ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ K ≥ (0:ℝ),∀ᶠ x in (late m B),∀ j,L.dep j → BoundAt (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x.1 j) x.2 K := by
  filter_upwards [H.master_jets,eventually_all.mpr H.width] with ε ht hw
  have hrow (i) : ∃ K>0,∀ᶠ x in (late m B),L.dep i → BoundAt (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x.1 i) x.2 K := by
    by_cases hi : L.dep i
    swap
    · exact ⟨1,one_pos,.of_forall fun _ hh => (hi hh).elim⟩
    have hg := ht.comp (H.analytic i hi).restrictScalars.contDiffAt
    obtain ⟨C,hC,hb⟩ := ht.vector_defect (H.analytic i hi)
    let K := ‖bg i (lift y)‖ + 1 + 20*C
    have hK : ‖bg i (lift y)‖ < K := by unfold K;linarith
    have hk : 0 < K := (norm_nonneg _).trans_lt hK
    refine ⟨K,hk,?_⟩
    filter_upwards [hb,eventually_all.mpr hw,hg.smooth,hg.value.norm.eventually_le_const hK,
      (hg.jets 1 (by omega) one_le_two).eventually_le_const hk,(hg.jets 2 (by omega) le_rfl).eventually_le_const hk]
      with x hb hw hs h₀ h₁ h₂ _
    refine ⟨hs,fun j hj => ?_,(val_le_jetNorm _ _).trans ?_⟩
    · rcases (by omega : j=0 ∨ j=1 ∨ j=2) with rfl|rfl|rfl
      · rw [norm_iteratedFDeriv_zero];exact h₀
      · exact h₁
      exact h₂
    refine (hb (20*|x.2.im|^3) (by positivity) (fun j => ?_)).trans ?_
    · rw [← defectSize_one]
      exact hw j 0 (Or.inl rfl)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold K;linarith [norm_nonneg (bg i (lift y))]) (by positivity)
  choose K hK ht using hrow
  obtain ⟨Y,hy⟩ := (finite_range K).bddAbove
  refine ⟨Y,(hK 0).le.trans (hy (mem_range_self _)),?_⟩
  filter_upwards [eventually_all.mpr ht] with x ht j hj
  have hu := hy (mem_range_self j)
  exact ⟨(ht j hj).1,fun t h => ((ht j hj).2.1 t h).trans hu,((ht j hj).2.2).trans (mul_le_mul_of_nonneg_right hu (by positivity))⟩
lemma Data.base_thin : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ C : ℝ,0 ≤ C → ∀ᶠ x in (late m B),
    x.2 ∈ L.targetZone (D.a x.1) (((background bg D.seed)) x.1) A B p i → L.baseJet (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x.1) i x.2 ≤ Real.exp (-C*((D.sample bg B)).rayValue i x) := by
  by_cases h₀ : i = 0
  · subst i
    refine .of_forall fun ε C _ => .of_forall fun x _ => ?_
    obtain ht|⟨j,hj,hd,ht⟩ := L.biggest_cases 0 (fun j => jetNorm (dbar (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x.1 j)) x.2)
    · exact ht.trans_le (Real.exp_pos _).le
    exact (L.zero_free (le_antisymm hj (Fin.zero_le _) ▸ hd)).elim
  obtain ⟨S⟩ := H.draft.sampling.attains H.analytic H.symmetry
  have ht := Real.tendsto_exp_atTop.comp (S.ray_grows i)
  filter_upwards [H.master_jets,eventually_all.mpr fun j => H.draft.master_decay H.analytic H.symmetry
    H.rows H.more H.next H.fixed H.ample H.low H.radius j h₀ H.room] with ε hE hM C hC
  have hh (j) : ∀ᶠ x in (late m B),x.2 ∈ L.targetZone (D.a x.1) (((background bg D.seed)) x.1) A B p i → L.dep j →
      jetNorm (dbar (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x.1 j)) x.2 ≤ Real.exp (-C*((D.sample bg B)).rayValue i x) := by
    by_cases hj : L.dep j
    swap
    · exact .of_forall fun _ _ he => (hj he).elim
    obtain ⟨K,hK,hK'⟩ := hE.vector_defect (H.analytic j hj)
    filter_upwards [hK',eventually_all.mpr fun t => hM t (C+1) (by linarith),ht.eventually_ge_atTop K] with x hk hm he hx _
    refine (hk (Real.exp (-(C+1)*((D.sample bg B)).rayValue i x)) (Real.exp_pos _).le (fun t => ?_)).trans ?_
    · rw [← defectSize_one]
      exact hm t hx
    refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
    rw [comp_apply,← Real.exp_add]
    congr 1
    ring
  filter_upwards [eventually_all.mpr hh] with x hh hx
  obtain ht|⟨j,_,hd,ht⟩ := L.biggest_cases i (fun j => jetNorm (dbar (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x.1 j)) x.2)
  · exact ht.trans_le (Real.exp_pos _).le
  exact ht.trans_le (hh j hx hd)
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckBounds
section -- module Hilbert16.Flags.DeckOrigin
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
public def At (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (ε : ℝ)
    {U q : ℝ} (T : L.Roaming m A R₀ U q 0) :=
    ∀ᶠ x in m,T.a x = D.a x ∧ T.b x = background bg (D.shift bg ε 0) x
variable (D bg i T)
public def view (u : β→ℂ→ι→ℂ) : L.TargetFamily (T.points 0 (T.zone i)) R₀ (Y:=ι→ℂ) :=
  ⟨D.a ∘ Prod.fst,Prod.snd,Or.inl (D.far.comp (T.anchor _ _)),(T.here 0 _).mono fun _ hx => (T.back _ _).le.trans hx.2,
    background bg u ∘ Prod.fst,uncurry u⟩
public def channel (ε : ℝ) (t : ℕ) := D.view bg i T (D.shift bg ε t)
public def actual (ε : ℝ) (t : ℕ) := D.point bg (D.shift bg ε t)
variable {D bg i T}
omit [Fintype ι] in
lemma At.origin (h : D.At bg ε T) : T.Origin i ((D.channel bg i T) ε 0) :=
  ((T.anchor _ _).eventually h).mono fun _ ht => ⟨ht.1.symm,ht.2.symm,rfl⟩
lemma view_sampling {u : β→ℂ→ι→ℂ} (hm : Tendsto id (Moving.points T 0 (Moving.zone T i)) (late m B)) (h : (((D.scene bg B) u).reindex hm).Sampling bg y d) :
    ((D.view bg i T) u).Sampling bg y d := by
  obtain ⟨Q,K,hq,ht⟩ := h
  refine ⟨Q,K,hq,ht.pos,ht.place,ht.target,?_⟩
  exact ht.reach.mono fun _ hh => ⟨hh.target,hh.center,hh.speed⟩
omit [Fintype ι] in
lemma view_shift {u v : β→ℂ→ι→ℂ} (hm : Tendsto id (Moving.points T 0 (Moving.zone T i)) (late m B)) (h : (((D.scene bg B) u).reindex hm).Shift (((D.scene bg B) v).reindex hm) d) :
    ((D.view bg i T) u).Shift ((D.view bg i T) v) d := ⟨rfl,rfl,h.speed,h.height,h.bound⟩
omit [Fintype ι] in
lemma view_compose {u v w : β→ℂ→ι→ℂ} (h : ((D.view bg i T) u).Shift ((D.view bg i T) v) d) (g : ((D.view bg i T) v).Shift ((D.view bg i T) w) d) :
    ((D.view bg i T) u).Shift ((D.view bg i T) w) d := by
  refine ⟨rfl,rfl,fun j => (g.speed j).trans (h.speed j),h.height,fun j hj => ?_⟩
  refine ((g.bound j hj).add (h.bound j hj)).congr' ?_ .rfl
  exact .of_forall fun _ => sub_add_sub_cancel _ _ _
omit [Fintype ι] in
lemma channel_reads (t : ℕ) : ((D.channel bg i T) ε t).point = D.actual bg ε t :=
  funext fun x => D.scene_point bg R₀ ((D.shift bg) ε t) x
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckOrigin
section -- module Hilbert16.Flags.DeckView
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
variable [l.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
include h hR in
lemma At.late : (Moving.points T 0 (Moving.zone T i)) ≤ (late m B) := by
  rcases m.eq_or_neBot with hm|hm
  · simp [Moving.points,hm]
  let F := D.pilot B (0:ι→ℝ)
  refine (show (Moving.points T 0 (Moving.zone T i)) ≤ F.points 2 from le_inf inf_le_left (le_principal_iff.mpr ?_)).trans strips
  filter_upwards [(T.here 0 (T.zone 0)).filter_mono (T.zone_le (Fin.zero_le i) 0),(T.anchor _ _).eventually h] with x hx hh
  have hz := (T.D x.1).zone_sector 0 hx.1
  refine ⟨le_trans (neg_le_neg hR) hz.1,?_⟩
  change |x.2.im| * L.rate (D.a x.1) (fun _ _ => 0) 0 x.2.re ≤ 2
  rw [← hh.1,L.zero_rate_eq _ _ (T.b x.1)]
  exact hz.2.1
public structure Bounds (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι→ℝ) (A B p U ε : ℝ) (d : ℕ) : Prop where
  small : ε ∈ Ioc 0 (1/5)
  back : ∀ᶠ x in late m B,∀ i,x.2 ∈ L.targetZone (D.a x.1) (background bg (D.shift bg ε 0) x.1) A B U i →
      x.2 ∈ L.targetZone (D.a x.1) (background bg D.seed x.1) A B p i
  stages : ∀ v (s : Filter (β × ℂ)) (hm : Tendsto id s (late m B)),
    (∀ᶠ x in s,D.protectedAt bg B A p v x) →
      ((D.stage bg B ε v).reindex hm).Sampling bg y d ∧
        ((D.sample bg B).reindex hm).Shift ((D.stage bg B ε v).reindex hm) d
  gap : ∀ i,i ≠ 0 → (D.stage bg B ε (i.val+1)).TinyMove (D.stage bg B ε 0) (D.zone bg B i A p) i ∧
    (D.stage bg B ε (i.val+1)).CoordinateBudget (D.zone bg B i A p) i
  jets : ∀ v (s : Filter (β × ℂ)),s ≤ late m B → (∀ᶠ x in s,D.protectedAt bg B A p v x) →
    RecedingJets s (lift y) 2 (D.shift bg ε v ∘ Prod.fst) Prod.snd
variable (H : D.Data bg y M A B p d k) (hU : 2 ≤ U) (hu : U < p)
include H hU hu in
theorem Data.ranges : ∀ᶠ ε in 𝓝[>] (0:ℝ),D.Bounds bg y A B p U ε d := by
  have ht : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ j,j ≠ 0 → ((D.stage bg B) ε (j.val+1)).TinyMove ((D.stage bg B) ε 0) (D.zone bg B j A p) j ∧
      ((D.stage bg B) ε (j.val+1)).CoordinateBudget (D.zone bg B j A p) j := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j=0
    · exact .of_forall fun _ he => (he hj).elim
    exact (H.draft.protected_gap H.analytic H.symmetry H.rows H.fixed H.ample H.low
      (by linarith [H.room]) hj).mono fun _ hv _ => hv
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/5),H.original_zone hU hu,
    H.draft.stages H.analytic H.symmetry H.rows H.fixed H.ample H.low,ht,H.recedes] with ε he hb hs hg hj
  exact ⟨he,hb,hs,hg,hj⟩
variable (G : D.Bounds bg y A B p U ε d)
include h hR G
lemma Bounds.zone : (Moving.points T 0 (Moving.zone T i)) ≤ D.zone bg B i A p := by
  have ht := h.late (i:=i) hR
  refine le_inf ht (le_principal_iff.mpr ?_)
  filter_upwards [G.back.filter_mono ht,(h.origin (i:=i)).zone] with x hx he
  exact hx i ⟨⟨(neg_le_neg hR).trans he.1.1,he.1.2⟩,he.2⟩
lemma Bounds.protected : ∀ᶠ x in (Moving.points T 0 (Moving.zone T i)),D.protectedAt bg B A p ((i.val+1)) x :=
  (zone.here.filter_mono (G.zone h hR)).mono fun _ hv => Or.inr ⟨i,rfl,hv⟩
lemma Bounds.sample (v : ℕ) (hv : ∀ᶠ x in (Moving.points T 0 (Moving.zone T i)),D.protectedAt bg B A p v x) :
    ((D.channel bg i T) ε v).Sampling bg y d ∧ (D.view bg i T D.seed).Shift ((D.channel bg i T) ε v) d := by
  have ht := tendsto_id.mono_left (h.late (i:=i) hR)
  obtain ⟨ha,hb⟩ := G.stages v (Moving.points T 0 (Moving.zone T i)) ht hv
  exact ⟨view_sampling ht ha,view_shift ht hb⟩
include H hu
theorem Bounds.trial : T.MasterTrial y bg i (D.actual bg ε ((i.val+1))) := by
  have ha := G.sample h hR (i:=i) 0 (.of_forall fun _ => .inl rfl)
  have hb := G.sample h hR ((i.val+1)) (G.protected h hR)
  refine h.origin.trial (by have := H.reserve;omega : 2 ≤ d) (by linarith [H.room] : U ≤ (d:ℝ)) ha.1 hb.1 ?_ (channel_reads _).eventuallyEq
  exact view_compose ha.2.symm hb.2
theorem Bounds.tracks : T.Tracks i (D.actual bg ε ((i.val+1))) := by
  by_cases hi : i=0
  · subst i
    exact (G.trial h hR H hu).tracks_zero
  have hz := G.zone h hR (i:=i)
  obtain ⟨he,hg⟩ := G.gap i hi
  have hv : ((D.channel bg i T) ε ((i.val+1))).TinyMove ((D.channel bg i T) ε 0) (Moving.points T 0 (Moving.zone T i)) i :=
    ⟨rfl,rfl,fun j hj hh => by obtain ⟨s,hs,K,hK⟩ := he.gap j hj hh;exact ⟨s,hs,K,hK.filter_mono hz⟩⟩
  have hh := hg.mono hz
  exact h.origin.tracks (channel_reads _).eventuallyEq ⟨hv,hh.large,hh.growth⟩
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckView
section -- module Hilbert16.Flags.DeckZero
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable (D bg B) (u v : β→ℂ→ι→ℂ)
omit [Fintype ι] in
lemma zero_point (x : β × ℂ) : (((D.scene bg B) u).point x).1 0 = (((D.scene bg B) v).point x).1 0 :=
  congrArg Complex.exp (L.free_path_independent _ _ _ _ L.zero_free)
omit [Fintype ι] in
lemma zero_log (x : β × ℂ) (hj : L.dep i) (hi : L.child i ≤ 0) :
    ((D.scene bg B) u).path i x-((D.scene bg B) v).path i x = bg i (((D.scene bg B) u).ord x)-bg i (((D.scene bg B) v).ord x) := by
  have he (t) : (L.coeff i t:ℂ)*(((D.scene bg B) u).point x).1 t = (L.coeff i t:ℂ)*(((D.scene bg B) v).point x).1 t := by
    by_cases h : L.coeff i t = 0
    · simp [h]
    rw [le_antisymm ((L.coeff_le_child h).trans hi) (Fin.zero_le _),D.zero_point B bg u v]
  unfold TargetFamily.path
  rw [L.path_rule (((D.scene bg B) u).anchor x) (((D.scene bg B) u).background x) i,L.path_rule (((D.scene bg B) v).anchor x) (((D.scene bg B) v).background x) i]
  simp only [rule,hj,ite_true]
  have hh : (∑ t,(L.coeff i t:ℂ)*(((D.scene bg B) u).point x).1 t) = (∑ t,(L.coeff i t:ℂ)*(((D.scene bg B) v).point x).1 t) :=
    Finset.sum_congr rfl fun t _ => he t
  simp only [TargetFamily.point] at hh
  rw [hh,add_sub_add_left_eq_sub]
  rfl
variable {D bg B u v} {s : Filter (β × ℂ)}
lemma zero_cover (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
    (hu : Tendsto ((D.scene bg B) u).ord s (𝓝 (lift y))) (hv : Tendsto ((D.scene bg B) v).ord s (𝓝 (lift y)))
    (hz : ∀ᶠ x in s,0 ≤ height 0 (((D.scene bg B) u).point x)) :
    ∀ᶠ x in s,L.WeightCover 0 (((D.scene bg B) u).point x) (((D.scene bg B) v).point x) := by
  have ht (j) : ∀ᶠ x in s,L.dep j → L.child j ≤ 0 → ‖(((D.scene bg B) v).point x).1 j‖ ≤ 8*‖(((D.scene bg B) u).point x).1 j‖ := by
    by_cases hj : L.dep j ∧ L.child j ≤ 0
    swap
    · exact .of_forall fun _ h h' => (hj ⟨h,h'⟩).elim
    have ha := (hg j hj.1).continuousAt.tendsto
    have hb := ((ha.comp hv).sub (ha.comp hu)).norm
    rw [sub_self,norm_zero] at hb
    filter_upwards [hb.eventually_le_const (Real.log_pos (by norm_num : (1:ℝ) < 2))] with x hx _ _
    have hh : ‖((D.scene bg B) v).path j x-((D.scene bg B) u).path j x‖ ≤ Real.log 2 := by
      rw [D.zero_log B bg v u x hj.1 hj.2];exact hx
    exact (TargetFamily.double_exp_norm hh).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  filter_upwards [eventually_all.mpr ht,hz] with x hx hz j t hj hi ht
  cases t with
  | none => simpa [compensated] using hx j hj hi
  | some w =>
    have he := le_antisymm (ht w (by simp)) (Fin.zero_le _)
    subst w
    rw [compensated,compensated,Option.elim_some,Option.elim_some,D.zero_point B bg v u,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hx j hj hi) (div_nonneg hz (norm_nonneg _))
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckZero
section -- module Hilbert16.Flags.DeckCover
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
include h in
omit [m.NeBot] [l.NeBot] [Fintype ι] in
lemma At.master (ord : β × ℂ → ι→ℂ) : ∀ᶠ x in (Moving.points T 0 (Moving.zone T i)),(((D.stage bg B) ε 0).point x).1 = (T.point ord x).1 := by
  filter_upwards [(T.anchor _ _).eventually h] with x hx
  change (fun j => Complex.exp (L.path (D.a x.1) (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x.1) j x.2)) =
    fun j => Complex.exp (L.path (T.a x.1) (T.b x.1) j x.2)
  rw [hx.1,hx.2]
omit [m.NeBot] [l.NeBot] [Fintype ι] in
lemma cover_coords {u v w : Point n (ι→ℂ)} (h : L.WeightCover i u v) (he : v.1 = w.1) :
    L.WeightCover i u w := by
  intro j s hj hk hl
  simp only [compensated,← he]
  exact h j s hj hk hl
omit [m.NeBot] [l.NeBot] [Fintype ι] in
lemma damped_coords {v w : Point n (ι→ℂ)} {u r : ℝ} (h : L.JetDamped i v r u) (he : v.1 = w.1) :
    L.JetDamped i w r u := by
  cases h with
  | zero => exact .zero
  | cutoff j s hj ho hl hs hw => exact .cutoff j s hj ho hl hs (by rw [compensated,← he];exact hw)
omit [m.NeBot] in
include h hR H G in
theorem Bounds.cover (ord : β × ℂ → ι→ℂ) : ∀ᶠ x in (Moving.points T 0 (Moving.zone T i)),L.WeightCover i ((D.actual bg ε ((Fin.val i+1))) x) (T.point ord x) := by
  have ha := h.master (B:=B) (i:=i) ord
  have hb : ∀ᶠ x in (Moving.points T 0 (Moving.zone T i)),L.WeightCover i (((D.stage bg B) ε ((Fin.val i+1))).point x) (((D.stage bg B) ε 0).point x) := by
    by_cases hi : i=0
    · subst i
      have hz := (h.late (i:=0) hR)
      have h₀ := G.jets 0 _ hz (.of_forall fun _ => .inl rfl)
      have h₁ := G.jets 1 _ hz (G.protected (i:=0) h hR)
      refine zero_cover (B:=B) H.analytic h₁.value h₀.value ?_
      filter_upwards [T.here 0 (T.zone 0),ha] with x hx ha
      change 0 ≤ (((D.scene bg B ((D.shift bg) ε 1)).point x).1 0).re
      rw [D.zero_point B bg _ ((D.shift bg) ε 0),show (D.scene bg B ((D.shift bg) ε 0)) = (D.stage bg B) ε 0 from rfl,ha]
      exact (T.D x.1).nonneg ((T.D x.1).zone_sector _ hx.1)
    have hg := G.gap i hi
    exact ((hg.1.covers hg.2).filter_mono (G.zone h hR)).mono fun _ hh => hh.1
  filter_upwards [ha,hb] with x ha hb
  change L.WeightCover i (D.point bg ((D.shift bg) ε ((Fin.val i+1))) x) _
  rw [← D.scene_point bg B]
  exact cover_coords hb ha
omit [m.NeBot] [l.NeBot] [Fintype ι] in
lemma local_cutoff {x : β × ℂ} {a : ℂ} {r w : ℝ} {j : Fin (n+1)} {ord : β × ℂ → ι→ℂ}
    (hv : ‖a‖ ≤ w) (hd : L.JetDamped j (T.point ord x) r w) (hj : i ≤ j)
    (hx : x.2 ∈ (T.D x.1).zone j) (hm : i < j → ε ≤ (T.D x.1).margin j x.2) :
    T.LocalCost i ε r x a := by
  cases hd with
  | zero => exact Or.inl (norm_le_zero_iff.mp hv)
  | cutoff k s hd ho hl hs hb =>
    refine .inr ⟨compensated k s (T.point ord x),?_,hv.trans hb⟩
    simp only [Moving.point,Moving.Z,TestPath.Z,compensated_eq]
    exact .cutoff j k s hj ((T.D x.1).zone_sector _ hx) hd ho hl hs (((T.D x.1).motion _).buffer _ hx) hm
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckCover
section -- module Hilbert16.Flags.DeckInner
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
variable {j : Fin (n+1)}
public def inner (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (ε : ℝ) (T : L.Roaming m A R₀ U q 0)
    (i j : Fin (n+1)) := T.points 0 (T.zone i) ⊓ 𝓟 {x | Highest (D.gates bg ε x.1) x.2 j}
include h hR H G
lemma Bounds.inner (he : ε ≤ 1/10) : ∀ᶠ x in (D.inner bg ε T i j),x.2 ∈ (T.D x.1).zone j ∧ ε/8 ≤ (T.D x.1).margin j x.2 ∧
    (¬(D.gates bg ε) x.1 j =ᶠ[𝓝 x.2] 1 → (T.D x.1).margin j x.2 ≤ 1) ∧
    L.junctionWeight (T.a x.1) (T.b x.1) j x.2.re ≤ 2*((D.sample bg B)).depthCost j x := by
  have hsub : (D.inner bg ε T i j) ≤ (Moving.points T 0 (Moving.zone T i)) := inf_le_left
  have h₀ : Tendsto id (D.inner bg ε T i j) (late m B) := tendsto_id.mono_left (hsub.trans (h.late hR))
  have hT := h₀.eventually (H.draft.tapers H.analytic H.symmetry H.rows H.fixed H.ample H.low G.small)
  have hs : ∀ᶠ x in (D.inner bg ε T i j),Highest ((D.gates bg ε) x.1) x.2 j := le_principal_iff.mp inf_le_right
  have hc : ∀ᶠ x in (D.inner bg ε T i j),x.2 ∈ L.targetCore (D.a x.1) (((background bg D.seed)) x.1) B j (ε/4) :=
    (hT.and hs).mono fun _ ht => (ht.1.highest ht.2).1
  obtain ⟨Y⟩ := (H.draft.sampling.reindex h₀).attains H.analytic H.symmetry
  obtain ⟨hv,hv'⟩ := G.stages 0 (D.inner bg ε T i j) h₀ (.of_forall fun _ => .inl rfl)
  obtain ⟨Z⟩ := hv.attains H.analytic H.symmetry
  have hε : ε/8 ∈ Ioc (0:ℝ) 1 := ⟨by linarith [G.small.1],by linarith⟩
  have hC := hv'.symm.reverse_core Z hε.1.le (by linarith [G.small.1] : ε/8 < ε/4) (i:=j) hc
  have hw : ∀ᶠ x in (D.inner bg ε T i j),|x.2.im| * ((D.sample bg B)).speed j x ≤ 2 := hc.mono fun _ ht => ht.1.2.1
  have hy := TargetFamily.shifted_depth (Y.grows j) (hv'.speed j) (hv'.cost Y hw) hε.1
  have hAt := ((T.anchor 0 (T.zone i)).eventually h).filter_mono hsub
  have hcore : ∀ᶠ x in (D.inner bg ε T i j),x.2 ∈ (T.D x.1).core j (ε/8) := by
    filter_upwards [hC,hAt,(T.here 0 _).filter_mono hsub] with x hc he hl
    apply ((T.D x.1).core_iff hε).mpr
    change x.2 ∈ L.targetCore (T.a x.1) (T.b x.1) R₀ j (ε/8)
    rw [he.1,he.2]
    exact ⟨⟨(T.back _ _).le.trans hl.2,hc.1.2⟩,hc.2⟩
  have hzone := T.every.mp ((T.here 0 (T.zone j)).filter_mono (T.core_zone j 0 hε))
  filter_upwards [hAt,hT,hs,hcore,hy,((T.anchor 0 (T.zone i)).eventually hzone).filter_mono hsub,
    (T.here 0 _).filter_mono hsub,h₀.eventually (H.seam_rule G.small),Y.depth_floor (i:=j) hw,(Y.grows j).eventually_gt_atTop 0]
    with x hAt hT hs hc hy hzone hl hseam hf hspeed
  refine ⟨(hzone _ hc hl.2).1,(((T.D x.1).core_iff hε).mp hc).2,fun hh => ?_,?_⟩
  · have ht : ((D.sample bg B)).depthTilt j x < 5*ε := (hT.highest_belt hs hh).2.2.1.2
    have hb : |((D.stage bg B) ε 0).depthTilt j x - ((D.sample bg B)).depthTilt j x| ≤ ε/8 := hy.2.2.2
    have ha : (T.D x.1).margin j x.2 = ((D.stage bg B) ε 0).depthTilt j x := by
      rw [TestPath.margin,hAt.1,hAt.2]
      rfl
    rw [ha]
    linarith [(abs_le.mp hb).2]
  simp only [id_eq] at hseam
  rw [hAt.1,hAt.2,junctionWeight,rate,(hseam 0 j).eq_of_nhds,(hseam 0 j).deriv_eq]
  change ((D.sample bg B)).weight j x / ((D.sample bg B)).speed j x ≤ 2 * (‖(((D.sample bg B)).point x).1 j‖/((D.sample bg B)).speed j x)
  change 0 < ((D.sample bg B)).speed j x at hspeed
  change ((D.sample bg B)).weight j x/2 ≤ ‖(((D.sample bg B)).point x).1 j‖ at hf
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right hspeed]
  linarith
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckInner
section -- module Hilbert16.Flags.DeckSummit
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
variable {j : Fin (n+1)}
public def Summit (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (A B p ε : ℝ) (i j : Fin (n+1)) (x : β × ℂ) :=
  x.2 ∈ L.targetActive (D.a x.1) (background bg D.seed x.1) A B p j (5*ε) ∧
  ((i=j ∧ D.shift bg ε (i.val+1) x.1 =ᶠ[𝓝 x.2] D.row j x.1) ∨
    (i < j ∧ Highest (D.gates bg ε x.1) x.2 j ∧
      ((D.shift bg ε (i.val+1) x.1 =ᶠ[𝓝 x.2] D.row j x.1 ∧ D.shift bg ε 0 x.1 x.2 = D.row j x.1 x.2) ∨
        (¬ D.gates bg ε x.1 j =ᶠ[𝓝 x.2] 1 ∧ ∀ a,component (D.shift bg ε (i.val+1)) a x.1 =ᶠ[𝓝 x.2]
          mixture (D.gates bg ε x.1 j) (component (D.row j) a x.1) (component (D.row (prev j)) a x.1)))))
omit [m.NeBot] [l.NeBot] in
lemma summit {x : β × ℂ} (ht : L.Tapers (D.a x.1) (((background bg D.seed)) x.1) ε A B p x.2)
    (hz : x.2 ∈ L.targetZone (D.a x.1) (((background bg D.seed)) x.1) A B p i) : ∃ j,D.Summit bg A B p ε i j x := by
  let s := fun a j => ((fun r a => component (D.row r) a)) j a x.1
  let f := fun a => component D.seed a x.1
  by_cases hh : ∀ j,i < j → (D.gates bg ε) x.1 j =ᶠ[𝓝 x.2] 0
  · refine ⟨i,ht.active hz hh,Or.inl ⟨rfl,?_⟩⟩
    exact (eventually_all.mpr fun a => fullBlend_own (s a) (f a) hh).mono fun _ he => funext he
  obtain ha|⟨j,hj⟩ := highest_cases ((D.gates bg ε) x.1) x.2
  · exact (hh fun r _ => ha r).elim
  have hij : i < j := lt_of_not_ge fun hv => hh fun r hr => hj.2 _ (hv.trans_lt hr)
  refine ⟨j,(ht.highest hj).2,Or.inr ⟨hij,hj,?_⟩⟩
  by_cases hv : (D.gates bg ε) x.1 j =ᶠ[𝓝 x.2] 1
  · left
    have he (v : ℕ) (hh : v ≤ j.val+1) : (D.shift bg) ε v x.1 =ᶠ[𝓝 x.2] D.row j x.1 :=
      (eventually_all.mpr fun a => hj.inner (s a) (f a) v hh hv).mono fun _ he => funext he
    exact ⟨he _ (Nat.add_le_add_right hij.le 1),(he _ (Nat.zero_le _)).eq_of_nhds⟩
  refine Or.inr ⟨hv,fun a => ?_⟩
  have he := ht.mixture_at (s a) (f a) hj (show i.val+1 ≤ j.val from hij)
  rw [lowerField,if_neg ((Fin.zero_le _).trans_lt hij).ne'] at he
  exact he
public structure Charges (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (A B p ε : ℝ) : Prop where
  half : ε ≤ 1/10
  defect : ∀ i a,∃ r>0,∀ᶠ x in D.active bg B i A p (5*ε),
    L.JetDamped i (D.raw bg i x) r (defectSize 2 (component (D.row i) a x.1) x.2)
  belt : ∀ i a,i ≠ 0 → ∃ r>0,∀ᶠ x in (D.sample bg B).belt i ε,
    defectSize 1 (mixture (D.gates bg ε x.1 i) (component (D.row i) a x.1) (component (D.row (prev i)) a x.1))
      x.2 ≤ Real.exp (-r*(D.sample bg B).depthCost i x)
omit [m.NeBot] in
include H in
theorem Data.charges : ∀ᶠ ε in 𝓝[>] (0:ℝ),D.Charges bg A B p ε := by
  have hw (i a) : ∀ᶠ ε in 𝓝[>] (0:ℝ),i ≠ 0 → ∃ r>0,∀ᶠ x in ((D.sample bg B)).belt i ε,
      defectSize 1 (mixture (D.gates bg ε x.1 i) (((fun r a => component (D.row r) a)) i a x.1) (((fun r a => component (D.row r) a)) (prev i) a x.1)) x.2 ≤ Real.exp (-r*((D.sample bg B)).depthCost i x) := by
    by_cases hi : i=0
    · exact .of_forall fun _ he => (he hi).elim
    exact (H.draft.belt_decay H.analytic H.symmetry H.rows H.more H.next H.fixed H.ample H.low H.radius a hi H.room).mono fun _ he _ => he
  filter_upwards [TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/10),
    ArcCenters.taper_width.eventually (eventually_all.mpr fun i => eventually_all.mpr (H.rows.defect i)),
    eventually_all.mpr fun i => eventually_all.mpr (hw i)] with ε he hd hh
  exact ⟨he.2,hd,hh⟩
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckSummit
section -- module Hilbert16.Flags.DeckCost
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
variable {j : Fin (n+1)}
open CauchyGreen
variable (K : D.Charges bg A B p ε) (c : ι)
omit [l.NeBot] [m.NeBot] [Fintype ι] in
lemma norm_dbar_le_defect (f : ℂ → ℂ) (z : ℂ) : ‖dbar f z‖ ≤ defectSize 1 f z := by
  rw [defectSize_one]
  exact val_le_jetNorm _ _
omit [l.NeBot] [Fintype ι] in
lemma cheaper {r s : ℝ} (he : ε ∈ Ioc (0:ℝ) 1) (hr : s ≤ r) :
    ∀ᶠ x in (Moving.points T 0 (Moving.zone T i)),∀ v,T.LocalCost i ε r x v → T.LocalCost i ε s x v := by
  filter_upwards [T.cost i 0 (T.zone i) he one_pos (show (0:ℝ) ≤ 0 from le_rfl)] with x hx v hv
  rcases hv with hv|⟨w,hw,hv⟩
  · exact .inl hv
  exact .inr ⟨w,hw,hv.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (hx _ hw).1.le))⟩
include h hR H G K
lemma Bounds.at_summit : ∃ r>0,∀ᶠ x in (Moving.points T 0 (Moving.zone T i)),(D.Summit bg A B p ε i j) x → T.LocalCost i (ε/8) r x (((fun x : β × ℂ => dbar ((component (((fun j => D.shift bg ε (Fin.val j+1))) i) c) (Prod.fst x)) (Prod.snd x))) x) := by
  obtain ⟨s,hs,hd⟩ := K.defect j c
  have hz := h.late (i:=i) hR
  have hd := (eventually_inf_principal.mp hd).filter_mono hz
  have hh := (eventually_inf_principal.mp (G.inner (j:=j) (i:=i) h hR H K.half))
  have h₀ : ε/8 ∈ Ioc (0:ℝ) 1 := ⟨by linarith [G.small.1],by linarith [K.half]⟩
  have hraw (x : β × ℂ) (he : ((fun j => D.shift bg ε (Fin.val j+1))) i x.1 =ᶠ[𝓝 x.2] D.row j x.1) :
      ‖((fun x : β × ℂ => dbar ((component (((fun j => D.shift bg ε (Fin.val j+1))) i) c) (Prod.fst x)) (Prod.snd x))) x‖ ≤ defectSize 2 (component (D.row j) c x.1) x.2 := by
    have he' : (component (((fun j => D.shift bg ε (Fin.val j+1))) i) c) x.1 =ᶠ[𝓝 x.2] component (D.row j) c x.1 := he.fun_comp (fun v => v c)
    exact ((norm_dbar_le_defect _ _).trans_eq (defectSize_congr he' _)).trans (less_defect _ _)
  by_cases hij : i = j
  · subst j
    refine ⟨s/8,by positivity,?_⟩
    filter_upwards [hd,T.here 0 (T.zone i),G.cover h hR H (i:=i) ((Prod.snd ∘ (D.actual bg ε ((Fin.val i+1)))))] with x hd hx hc he
    rcases he.2 with he'|he'
    swap
    · exact (lt_irrefl _ he'.1).elim
    have hv : (D.actual bg ε ((Fin.val i+1))) x = D.raw bg i x := congrArg (fun v => L.jointPoint bg (D.a x.1) (x.2,v)) he'.2.eq_of_nhds
    rw [hv] at hc
    exact local_cutoff (hraw x he'.2) (hc.jet le_rfl hs.le (hd he.1)) le_rfl hx.1 (fun hh => (lt_irrefl _ hh).elim)
  by_cases hj : i < j
  swap
  · exact ⟨1,one_pos,.of_forall fun _ hx => (hx.2.elim (fun h => hij h.1) (fun h => hj h.1)).elim⟩
  obtain ⟨r,hr,hb⟩ := K.belt j c ((Fin.zero_le _).trans_lt hj).ne'
  let v := min s (r/2)
  refine ⟨v,lt_min hs (half_pos hr),?_⟩
  filter_upwards [hd,hh,(eventually_inf_principal.mp hb).filter_mono hz,h.master (i:=i) (B:=B) ((Prod.snd ∘ (D.actual bg ε ((Fin.val i+1))))),
    cheaper (T:=T) (i:=i) h₀ (show v ≤ s from min_le_left _ _),
    cheaper (T:=T) (i:=i) h₀ (show v ≤ r/2 from min_le_right _ _)] with x hd hh hb hm hs' hr' he
  obtain hw|⟨_,hχ,hw⟩ := he.2
  · exact (hij hw.1).elim
  have hh := hh hχ
  obtain ⟨ht,hv⟩|⟨ht,hv⟩ := hw
  · have hy : ((D.stage bg B) ε 0).point x = (D.raw bg j) x := by
      rw [stage,scene_point,point,hv];rfl
    rw [hy] at hm
    exact hs' _ (local_cutoff (hraw x ht) (damped_coords (hd he.1) hm) hj.le hh.1 (fun _ => hh.2.1))
  apply hr'
  refine .inr ⟨_,.junction j hj ((T.D x.1).zone_sector _ hh.1) (hh.2.2.1 ht),?_⟩
  have he := (norm_dbar_le_defect _ _).trans_eq (defectSize_congr (hv c) 1)
  refine (he.trans (hb ⟨hχ,ht⟩)).trans (Real.exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left hh.2.2.2 hr.le]
theorem Bounds.costs : T.Costs i 0 (T.zone i) (Moving.delta (fun x => ((D.actual bg ε ((Fin.val i+1))) x).2 c)) := by
  have h₀ : ε/8 ∈ Ioc (0:ℝ) 1 := ⟨by linarith [G.small.1],by linarith [K.half]⟩
  have ht (j : Fin (n+1)) : ∀ᶠ s in 𝓝[>] (0:ℝ),∀ᶠ x in (Moving.points T 0 (Moving.zone T i)),
      D.Summit bg A B p ε i j x → T.LocalCost i (ε/8) s x (((fun x : β × ℂ => dbar ((component (((fun j => D.shift bg ε (Fin.val j+1))) i) c) (Prod.fst x)) (Prod.snd x))) x) := by
    obtain ⟨r,hr,ht⟩ := G.at_summit h hR H K c (i:=i) (j:=j)
    filter_upwards [TestPath.small_parameters hr] with s hs
    filter_upwards [ht,cheaper (T:=T) (i:=i) h₀ hs.2] with x ht hc hx
    exact hc _ (ht hx)
  obtain ⟨r,hr,hc⟩ := ((TestPath.small_parameters one_pos).and (eventually_all.mpr ht)).exists
  refine ⟨ε/8,h₀,r,hr.1,?_⟩
  filter_upwards [eventually_all.mpr hc,zone.here.filter_mono (G.zone h hR (i:=i)),
    (H.draft.tapers H.analytic H.symmetry H.rows H.fixed H.ample H.low G.small).filter_mono (h.late (i:=i) hR)]
    with x hc hz ht
  obtain ⟨j,hj⟩ := summit ht hz
  exact hc j hj
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckCost
section -- module Hilbert16.Flags.DeckReading
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
variable {η : ℝ}
include h hR H G
omit [m.NeBot] in
lemma Bounds.active (hd : δ ∈ Ioc (0:ℝ) 1) (he : δ < η) :
    T.points 0 (T.active i δ) ≤ D.active bg B i A p η := by
  have ht := T.active_zone i δ 0
  have hh := G.sample (i:=i) h hR 0 (.of_forall fun _ => .inl rfl)
  obtain ⟨S⟩ := hh.1.attains H.analytic H.symmetry
  have hr := (eventually_all.mpr (hh.2.symm.reverse_if S hd.1.le he)).filter_mono ht
  have h₀ := (zone.here.filter_mono (G.zone h hR)).filter_mono ht
  refine le_inf (ht.trans (h.late hR)) (le_principal_iff.mpr ?_)
  filter_upwards [hr,h₀,(h.origin (i:=i)).active hd] with x hr hz ha
  exact ⟨hz,fun j hj hv => ha.2 j hj (hr j ⟨⟨ha.1.1.1,hv.1.2⟩,hv.2⟩)⟩
omit [m.NeBot] in
lemma Bounds.reading : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in T.points 0 (T.active i δ),
    (fun z => (D.actual bg ε ((Fin.val i+1))) (x.1,z)) =ᶠ[𝓝 x.2] (fun z => D.raw bg i (x.1,z)) := by
  have hp := H.draft.own H.analytic H.symmetry H.rows H.fixed H.ample H.low G.small i
  filter_upwards [TestPath.small_parameters (by linarith [G.small.1] : 0 < ε/8)] with δ hδ
  have hd : δ ∈ Ioc (0:ℝ) 1 := ⟨hδ.1,by linarith [hδ.2,G.small.2]⟩
  filter_upwards [hp.filter_mono (G.active h hR H hd (by linarith [hδ.2,G.small.1]))] with x hx
  filter_upwards [hx] with z hz
  exact congrArg (fun s => L.jointPoint bg (D.a x.1) (z,s)) hz
omit [m.NeBot] in
lemma Bounds.read : ∀ᶠ δ in 𝓝[>] (0:ℝ),(D.actual bg ε ((Fin.val i+1))) =ᶠ[T.points 0 (T.active i δ)] D.raw bg i :=
  (G.reading h hR H).mono fun _ hh => hh.mono fun _ hx => hx.eq_of_nhds
omit [m.NeBot] in
lemma Bounds.pair {s : Filter (β × ℂ)}
    (hs : ∀ δ ∈ Ioc (0:ℝ) 1,s ≤ T.points 0 (T.active i δ) ∧ s ≤ T.points 0 (T.active (prev i) δ)) :
    (∀ η>0,s ≤ D.overlap bg B i A p η) ∧ (D.actual bg ε ((Fin.val i+1))) =ᶠ[s] D.raw bg i ∧
      D.actual bg ε ((prev i).val+1) =ᶠ[s] D.raw bg (prev i) := by
  have hd := (TestPath.small_parameters one_pos).and ((G.read h hR H (i:=i)).and (G.read h hR H (i:=prev i)))
  obtain ⟨δ,hδ,h₁,h₂⟩ := hd.exists
  refine ⟨fun η hη => ?_,h₁.filter_mono (hs δ hδ).1,h₂.filter_mono (hs δ hδ).2⟩
  have ht : min δ (η/2) ∈ Ioc (0:ℝ) 1 := ⟨lt_min hδ.1 (half_pos hη),(min_le_left _ _).trans hδ.2⟩
  have hu := (min_le_right δ _).trans_lt (half_lt_self hη)
  exact le_inf ((hs _ ht).1.trans (G.active h hR H ht hu)) ((hs _ ht).2.trans (G.active h hR H ht hu))
lemma Bounds.narrow : (∀ η>0,T.narrow i 0 ≤ D.overlap bg B i A p η) ∧
    (D.actual bg ε ((Fin.val i+1))) =ᶠ[T.narrow i 0] D.raw bg i ∧ D.actual bg ε ((prev i).val+1) =ᶠ[T.narrow i 0] D.raw bg (prev i) :=
  G.pair h hR H (fun _ hd => ⟨fun _ he => (T.collar_active i 0 hd).mono (fun _ hh => hh he),T.narrow_child i 0 hd⟩)
lemma Bounds.flank : (∀ η>0,T.flank i 0 ≤ D.overlap bg B i A p η) ∧
    (D.actual bg ε ((Fin.val i+1))) =ᶠ[T.flank i 0] D.raw bg i ∧ D.actual bg ε ((prev i).val+1) =ᶠ[T.flank i 0] D.raw bg (prev i) :=
  G.pair h hR H (fun _ hd => ⟨T.flank_active i 0 hd,T.flank_child_active i 0 hd⟩)
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckReading
section -- module Hilbert16.Flags.PilotRegular
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
variable {bg : Fin (n+1) → (ι→ℂ) → ℂ} {w : ι → ℝ} {F : Tree n (ι→ℂ) (n+1)} {d : ℕ} {A M p W : ℝ}
namespace Pilot
variable [l.NeBot] (P : L.Pilot m B y) (W : ℝ) (H : L.ArcPolicy bg y w F M A) (hr : ArcReserve p d)
include H hr
open CauchyGreen
lemma recession : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ (u : ℕ) (q : Filter (β × ℂ)),q ≤ (P.points W) →
    (∀ᶠ x in q,P.protectedAt bg w F d A p u x) → RecedingJets q (lift y) 2 ((P.input bg w F d) ε u ∘ Prod.fst) Prod.snd := by
  obtain ⟨_,_,hp⟩ := H.pivot
  obtain ⟨k,hk,hN⟩ := hr.jets
  have ht := (P.equipped W).1.joined_recedes H.analytic H.conj_bg hp H.real_in (P.equipped W).2 (P.height W)
    H.fixed H.enough hr.low hr.room H.freeze hk
  rw [P.target W] at ht
  exact ht.mono fun ε he => he 2 (by omega)
lemma axis {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) :
    ∀ᶠ x in (P.points W),∀ u,AnalyticAt ℂ ((P.input bg w F d) ε u x.1) x.2.re ∧
      (P.input bg w F d) ε u x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] P.draft bg w F d x.1 ∘ ofReal := by
  obtain ⟨_,_,hp⟩ := H.pivot
  exact (P.equipped W).1.joined_axis H.analytic H.conj_bg hp H.real_in (P.equipped W).2 H.fixed H.enough hr.low hr.room he
lemma symmetric : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in (P.points W),∀ j,L.dep j →
    (P.background bg w F d) ε 0 x.1 j (conj x.2) = conj ((P.background bg w F d) ε 0 x.1 j x.2) := by
  obtain ⟨_,_,hp⟩ := H.pivot
  have hφ : ∀ᶠ x in (P.points W),P.φ x.1 (conj (((P.sweep W)).atHeight ((im ∘ (Prod.snd : β × ℂ → ℂ))) x)) = conj ∘ P.φ x.1 (((P.sweep W)).atHeight ((im ∘ (Prod.snd : β × ℂ → ℂ))) x) := by
    rw [P.target W]
    exact ((P.base W).eventually P.forward.reflection |>.and (P.window W)).mono fun x h => h.1 _ h.2
  have ht := (P.equipped W).1.master_mirror H.analytic H.conj_bg hp H.real_in (P.equipped W).2 (P.height W)
    H.fixed H.enough hr.low hr.room H.freeze H.reflection hφ
  rw [P.target W] at ht
  filter_upwards [P.recession W H hr,ht] with ε h ht
  have h₀ := h 0 (P.points W) le_rfl (.of_forall fun _ => Or.inl rfl)
  filter_upwards [ht,h₀.value.eventually H.conj_bg] with x ht hs j hj
  exact (congrArg (bg j) ht).trans (hs _ hj)
lemma bounds : ∃ D ≥ (0:ℝ),∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in (P.points W),∀ j,L.dep j →
    ContDiffAt ℝ 2 ((P.background bg w F d) ε 0 x.1 j) x.2 ∧ (∀ k ≤ 2,‖iteratedFDeriv ℝ k ((P.background bg w F d) ε 0 x.1 j) x.2‖ ≤ D) ∧
    ‖dbar ((P.background bg w F d) ε 0 x.1 j) x.2‖ ≤ D*|x.2.im|^3 := by
  let G := fun j => max (‖bg j (lift y)‖+1) ((‖fderiv ℂ (bg j) (lift y) (lift w)‖+1)*20)
  obtain ⟨D,hD⟩ := (finite_range G).bddAbove
  have hD' (j) : 0 < G j := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hpos := (hD' 0).trans_le (hD (mem_range_self 0))
  refine ⟨D,hpos.le,?_⟩
  obtain ⟨_,_,hp⟩ := H.pivot
  obtain ⟨k,hk,hN⟩ := hr.jets
  have ha := (P.equipped W).1.background_error H.analytic H.conj_bg hp H.real_in (P.equipped W).2 (P.height W)
    H.fixed H.enough hr.low hr.room H.freeze hk hN
  have hb := (P.equipped W).1.switched_width H.analytic H.conj_bg hp H.real_in (P.equipped W).2 (P.height W)
    H.fixed H.enough hr.low hr.room H.freeze hk hN
  rw [P.target W] at ha hb
  filter_upwards [P.recession W H hr,ha,hb] with ε h ha hb
  have h₀ := h 0 (P.points W) le_rfl (.of_forall fun _ => Or.inl rfl)
  refine eventually_all.mpr fun j => ?_
  by_cases hj : L.dep j
  swap
  · exact .of_forall fun _ he => (hj he).elim
  have hk := h₀.comp (H.analytic j hj).restrictScalars.contDiffAt
  have hD := hD (mem_range_self j)
  have hK : ‖bg j (lift y)‖ < D := (lt_add_one _).trans_le ((le_max_left _ _).trans hD)
  filter_upwards [ha,hb,hk.smooth,hk.value.norm.eventually_le_const hK,
    (hk.jets 1 (by omega) one_le_two).eventually_le_const hpos,(hk.jets 2 (by omega) le_rfl).eventually_le_const hpos]
      with x ha hb hs h₀ h₁ h₂ _
  refine ⟨hs,fun k hk => ?_,(val_le_jetNorm _ _).trans ((ha j hj).trans ?_)⟩
  · rcases (by omega : k=0 ∨ k=1 ∨ k=2) with rfl|rfl|rfl
    · rw [norm_iteratedFDeriv_zero];exact h₀
    · exact h₁
    exact h₂
  refine (mul_le_mul_of_nonneg_left (hb 0 (Or.inl rfl)) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hD) (by positivity)
end Pilot
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.PilotRegular
section -- module Hilbert16.Flags.PilotDrift
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
variable {bg : Fin (n+1) → (ι→ℂ) → ℂ} {w : ι → ℝ} {F : Tree n (ι→ℂ) (n+1)} {d : ℕ} {A M p W : ℝ}
namespace Pilot
variable [l.NeBot] (P : L.Pilot m B y) (W : ℝ) (H : L.ArcPolicy bg y w F M A) (hr : ArcReserve p d)
include H hr
open CauchyGreen
variable {R₀ : ℝ} (hR : R₀+1 ≤ B) (hw : 2 ≤ W)
include hR hw
omit [l.NeBot] H hr hw in
lemma strip_of_window {x : β} {z : ℂ} {c : Fin (n+1) → ℂ → ℂ}
    (h : z ∈ L.driftWindow (P.a x) c R₀ W) : z ∈ P.strip W x := by
  refine ⟨by linarith [h.1],?_⟩
  rw [L.zero_rate_eq _ _ c]
  exact h.2
theorem drifting : ∃ D ≥ (0:ℝ),∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in m,
    L.Drifting (P.a x) ((P.background bg w F d) ε 0 x) R₀ W D ∧ L.WideDecay (P.a x) ((P.background bg w F d) ε 0 x) R₀ W D := by
  obtain ⟨D,hD,hb⟩ := P.bounds W H hr
  refine ⟨D,hD,?_⟩
  filter_upwards [P.symmetric W H hr,hb,P.recession W H hr,TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)]
    with ε hs hb h₀ he
  have ha := P.axis W H hr he
  have h₀ := h₀ 0 (P.points W) le_rfl (.of_forall fun _ => Or.inl rfl)
  have hg := ArcCenters.near_background H.analytic h₀.value
  have hd := P.far.eventually (eventually_all.mpr (L.drift_slab R₀ W D le_rfl))
  filter_upwards [(P.every W).mp hs,(P.every W).mp hb,(P.every W).mp ha,(P.every W).mp hg,hd] with x hs hb ha hg hd
  let c := (P.background bg w F d) ε 0 x
  have hD' : L.Drifting (P.a x) c R₀ W D := by
    refine ⟨by linarith,fun u hu i hi => ?_,fun z hz => hs _ (P.strip_of_window W hR hz),
      fun z hz i hi => (hb _ (P.strip_of_window W hR hz) i hi).1,
      fun z hz i hi => (hb _ (P.strip_of_window W hR hz) i hi).2.1⟩
    have h : (u:ℂ) ∈ P.strip W x := ⟨by simpa using (show -B ≤ u by linarith),by simp;linarith⟩
    exact (hg u h i hi).comp_of_eq ((ha u h 0).1) rfl
  refine ⟨hD',fun i z hz => ?_⟩
  have h := (hd i _ hD' _ hz.1 _ hz.2).1
  rw [point_re_im] at h
  obtain he|⟨j,hj,hj',he⟩ := L.biggest_cases i (fun j => ‖dbar (c j) z‖)
  · exact he.trans_le (mul_nonneg hD (by positivity))
  exact he.trans_le (hb _ (P.strip_of_window W hR h) j hj').2.2
omit hR hw in
lemma seam_rule {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) :
    ∀ᶠ x in (P.points W),∀ u i,L.realPath (P.a x.1) ((P.background bg w F d) ε u x.1) i =ᶠ[𝓝 x.2.re] L.realPath (P.a x.1) (((fun x j => bg j ∘ P.draft bg w F d x)) x.1) i := by
  filter_upwards [P.axis W H hr he] with x hx u i
  filter_upwards [(hx u).2] with t ht
  exact congrArg re (L.path_eq_at (fun j _ => congrArg (bg j) ht) i)
omit hR hw in
lemma original_zone {q : ℝ} (hq : 2 ≤ q) (hp : q < p) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in (P.points W),∀ i,x.2 ∈ L.targetZone (P.a x.1) ((P.background bg w F d) ε 0 x.1) A B q i →
      x.2 ∈ L.targetZone (P.a x.1) (((fun x j => bg j ∘ P.draft bg w F d x)) x.1) A B p i := by
  filter_upwards [P.master_sample W H hr] with ε hh
  obtain ⟨S⟩ := hh.1.attains H.analytic H.conj_bg
  refine eventually_all.mpr fun i => ?_
  let K := {x : β × ℂ | x.2 ∈ L.targetZone (P.a x.1) ((P.background bg w F d) ε 0 x.1) A B q i}
  have he : Tendsto id ((P.points W) ⊓ 𝓟 K) (P.points W) := tendsto_id.mono_left inf_le_left
  have hz : ∀ᶠ x in (P.points W) ⊓ 𝓟 K,((P.stages W bg w F d) ε 0).place x ∈ L.targetZone (P.a x.1) ((P.background bg w F d) ε 0 x.1) A B q i := by
    rw [stage_place];exact le_principal_iff.mp inf_le_right
  have ht := (hh.2.symm.reindex he).zone (S.reindex he) (H.fixed.pos.le.trans H.enough) hq hp
    (by linarith [hr.room] : q ≤ (d:ℝ)) hz
  refine eventually_inf_principal.mp (ht.mono fun x ht => ?_)
  have he : ((P.original W bg w F d)).place x ∈ L.targetZone (P.a x.1) (((fun x j => bg j ∘ P.draft bg w F d x)) x.1) A B p i := ht.1
  rwa [original_place] at he
end Pilot
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.PilotDrift
section -- module Hilbert16.Flags.PilotThin
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
variable {bg : Fin (n+1) → (ι→ℂ) → ℂ} {w : ι → ℝ} {F : Tree n (ι→ℂ) (n+1)} {d : ℕ} {A M p W : ℝ}
namespace Pilot
variable [l.NeBot] (P : L.Pilot m B y) (W : ℝ) (H : L.ArcPolicy bg y w F M A) (hr : ArcReserve p d)
include H hr
open CauchyGreen
variable {R₀ q : ℝ} (hR : R₀+1 ≤ B) (hw : 2 ≤ W) (hq : 2 ≤ q) (hp : q < p)
include hR hw
lemma side_strip : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in m,∀ i z,L.FirstSector (P.a x) ((P.background bg w F d) ε 0 x) R₀ 2 i z → z ∈ P.strip W x := by
  obtain ⟨D,_,hh⟩ := P.drifting W H hr hR hw
  filter_upwards [hh] with ε hh
  filter_upwards [hh,P.far.eventually (eventually_all.mpr (L.drift_slab R₀ W D hw)),
    P.far.eventually (L.drift_rates R₀ W D)] with x hh hs hr i z hz
  have ht := (hr _ hh.1 _ hz.1 i).1
  have hd : 0 < L.rate (P.a x) ((P.background bg w F d) ε 0 x) i z.re := by unfold rate;linarith [ht.large,ht.lower]
  have ht := (hs i _ hh.1 _ hz.1 _ ((le_div_iff₀ hd).mpr hz.2.1)).1
  rw [point_re_im] at ht
  exact P.strip_of_window W hR ht
include hq hp
theorem thin : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ C : ℝ,0 ≤ C → ∀ᶠ x in m,L.ThinDrift (P.a x) ((P.background bg w F d) ε 0 x) A R₀ q C := by
  obtain ⟨_,_,hp'⟩ := H.pivot
  obtain ⟨k,hk,hN⟩ := hr.jets
  have ht := eventually_all.mpr fun i => (P.equipped W).1.base_thin (i:=i) H.analytic H.conj_bg hp' H.real_in
    (P.equipped W).2 (P.height W) H.fixed H.enough hr.low hr.room H.freeze hk H.gap hN
  rw [P.target W] at ht
  filter_upwards [P.side_strip W H hr hR hw,P.original_zone W H hr hq hp,
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5),ht] with ε hs hz he ht C hC
  have hh := eventually_all.mpr fun i => ht i C hC
  filter_upwards [hs,(P.every W).mp hh,(P.every W).mp hz,(P.every W).mp (P.seam_rule W H hr he)] with x hs hh hz hE i z hi
  have h := hs i z hi.1
  have hz := hz z h i ⟨⟨h.1,hi.1.2⟩,hi.2⟩
  have ht := hh z h i hz
  change L.baseJet ((P.background bg w F d) ε 0 x) i z ≤ Real.exp (-C*((P.original W bg w F d)).rayValue i (x,z)) at ht
  rw [TargetFamily.rayValue,original_place] at ht
  rw [(hE z h 0 i).eq_of_nhds,← neg_mul]
  exact ht
end Pilot
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.PilotThin
section -- module Hilbert16.Flags.DeckDrifting
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
open CauchyGreen
variable {W R₀ : ℝ}
variable [l.NeBot] (H : D.Data bg y M A B p d k)
include H
variable (hR : R₀+1 ≤ B) (hw : 2 ≤ W)
include hR hw
theorem Data.drifting : ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ K ≥ (0:ℝ),∀ᶠ x in m,
    L.Drifting (D.a x) (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x) R₀ W K ∧ L.WideDecay (D.a x) (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x) R₀ W K := by
  have hμ : ((Pilot.points (D.pilot B y) W)) ≤ (late m B) := strips
  filter_upwards [H.symmetric,H.bounds,H.master_jets,TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)]
    with ε hs hb h₀ he
  obtain ⟨K,hD,hb⟩ := hb
  refine ⟨K,hD,?_⟩
  have ha := H.axis he
  have hg := ArcCenters.near_background H.analytic h₀.value
  have hd := D.far.eventually (eventually_all.mpr (L.drift_slab R₀ W K le_rfl))
  filter_upwards [((((D.pilot B y))).every W).mp (hs.filter_mono hμ),((((D.pilot B y))).every W).mp (hb.filter_mono hμ),((((D.pilot B y))).every W).mp (ha.filter_mono hμ),((((D.pilot B y))).every W).mp (hg.filter_mono hμ),hd] with x hs hb ha hg hd
  let c := ((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x
  have hD' : L.Drifting (D.a x) c R₀ W K := by
    refine ⟨by linarith,fun u hu i hi => ?_,fun z hz => hs _ ((((D.pilot B y))).strip_of_window W hR hz),
      fun z hz i hi => (hb _ ((((D.pilot B y))).strip_of_window W hR hz) i hi).1,
      fun z hz i hi => (hb _ ((((D.pilot B y))).strip_of_window W hR hz) i hi).2.1⟩
    have h : (u:ℂ) ∈ (((D.pilot B y))).strip W x := ⟨by simpa using (show -B ≤ u by linarith),by simp;linarith⟩
    exact (hg u h i hi).comp_of_eq ((ha u h 0).1) rfl
  refine ⟨hD',fun i z hz => ?_⟩
  have h := (hd i _ hD' _ hz.1 _ hz.2).1
  rw [point_re_im] at h
  obtain he|⟨j,hj,hj',he⟩ := L.biggest_cases i (fun j => ‖dbar (c j) z‖)
  · exact he.trans_le (mul_nonneg hD (by positivity))
  exact he.trans_le (hb _ ((((D.pilot B y))).strip_of_window W hR h) j hj').2.2
lemma Data.side_strip : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in m,∀ i z,L.FirstSector (D.a x) (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x) R₀ 2 i z → z ∈ (((D.pilot B y))).strip W x := by
  filter_upwards [H.drifting hR hw] with ε hh
  obtain ⟨K,_,hh⟩ := hh
  filter_upwards [hh,D.far.eventually (eventually_all.mpr (L.drift_slab R₀ W K hw)),
    D.far.eventually (L.drift_rates R₀ W K)] with x hh hs hr i z hz
  have ht := (hr _ hh.1 _ hz.1 i).1
  have hd : 0 < L.rate (D.a x) (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x) i z.re := by unfold rate;linarith [ht.large,ht.lower]
  have ht := (hs i _ hh.1 _ hz.1 _ ((le_div_iff₀ hd).mpr hz.2.1)).1
  rw [point_re_im] at ht
  exact (((D.pilot B y))).strip_of_window W hR ht
theorem Data.thin {q : ℝ} (hq : 2 ≤ q) (hp : q < p) : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ C : ℝ,0 ≤ C → ∀ᶠ x in m,L.ThinDrift (D.a x) (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x) A R₀ q C := by
  have hμ : ((Pilot.points (D.pilot B y) W)) ≤ (late m B) := strips
  have ht := eventually_all.mpr fun i => H.base_thin (i:=i)
  filter_upwards [H.side_strip hR hw,H.original_zone hq hp,
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5),ht] with ε hs hz he ht C hC
  have hh := eventually_all.mpr fun i => ht i C hC
  filter_upwards [hs,((((D.pilot B y))).every W).mp (hh.filter_mono hμ),((((D.pilot B y))).every W).mp (hz.filter_mono hμ),((((D.pilot B y))).every W).mp ((H.seam_rule he).filter_mono hμ)] with x hs hh hz hE i z hi
  have h := hs i z hi.1
  have hz := hz z h i ⟨⟨h.1,hi.1.2⟩,hi.2⟩
  have ht := hh z h i hz
  change L.baseJet (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x) i z ≤ Real.exp (-C*((D.sample bg B)).rayValue i (x,z)) at ht
  change _ ≤ Real.exp (-C*L.realPath (D.a x) (((background bg D.seed)) x) i z.re) at ht
  rw [(hE z h 0 i).eq_of_nhds,← neg_mul]
  exact ht
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckDrifting
section -- module Hilbert16.Flags.MasterPath
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {M A U p q r W : ℝ} {N : ℕ}
theorem Fixed.master (H : L.Fixed M) (B Y : ℝ)
    (hA : M ≤ A) (hW : max 2 (extent M+1) ≤ W)
    (hp : 2 ≤ p) (hq : p < q) (hU : q ≤ U) (hN : U+1 < (N:ℝ)) :
    ∀ᶠ C in atTop,∀ᶠ a in l,∀ b,L.Drifting a b (B+1) W Y → L.WideDecay a b (B+1) W Y →
      L.ThinDrift a b A (B+1) q C → ∃ D : L.Dynamic a b A B U p 0, D.M = M ∧ D.N = N := by
  classical
  obtain ⟨K,hK,hcost,hproxy⟩ := choose_cost B M
  have hW' := (le_max_left _ _).trans hW
  have ht : ∀ᶠ a in l, ∀ i : Fin (n+1), i ≠ 0 → ∀ b, L.Drifting a b B W Y → L.Along a b M A B 2 U 1 N i 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i = 0
    · exact Eventually.of_forall fun _ h => (h hi).elim
    exact (H.drift_along hi hW' hA hN one_pos).mono fun _ hh _ => hh
  filter_upwards [eventually_all.mpr (H.master_density (B:=B) (Y:=Y) hA hp hq hU hW' hK)] with C hC
  filter_upwards [ht,L.drift_rates B W Y,eventually_all.mpr (H.drift_strip (B := B) (Y := Y) hW' hA hN one_pos),
    eventually_all.mpr (L.drift_wide (B+1) W Y hK),
    eventually_all.mpr hC]
      with a ht hr' hs hw hd b hb he hg
  have hb' := hb.restrict (show B ≤ B+1 by linarith)
  have h (i) : L.Shield a b A B U p q 0 K i := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hd i b hb hg
    exact ⟨h₁,h₂,h₃,h₄,h₅,fun h => (lt_irrefl _ h).elim⟩
  choose P hP using fun i => (h i).band hK.le hcost
  have hm := Shield.motion h hP (fun i => hw i b hb he) hW hK.le hproxy
    ⟨hp.trans hq.le,hU⟩ ⟨le_rfl,zero_le_one⟩
  rw [zero_div] at hm
  refine ⟨⟨M,N,H,hA,⟨hp,hq.le.trans hU⟩,hN,fun i u hu => (hr' b hb' u hu i).1,
    fun i j hj u hu => (hr' b hb' u hu i).2 _ hj,fun i hi => ht i hi b hb',
    fun i u hu => L.path_real _ (hb'.real ((sub_lt_self _ one_pos).trans_le hu)) i,
    P,fun i => (hP i).log,fun i => (hP i).side,fun i => (hP i).outer,fun i => (hP i).left,
    fun i => (hP i).level,?_,hm⟩,rfl,rfl⟩
  intro i z hz
  have hu := (h i).inner.shape.at_height hz.1
  have hv := hs i b hb' _ hz.1 _ ((le_div_iff₀ hu.turn.rate).mpr hz.2.1) (by
    simpa only [phase,point_re_im] using hz.2.2)
  simpa only [sideRe,point_re_im] using hv
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.MasterPath
section -- module Hilbert16.Flags.DeckRoaming
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
open CauchyGreen
variable {W R₀ : ℝ}
variable [l.NeBot] (H : D.Data bg y M A B p d k)
lemma late.along {u : β→ℝ} (h : ∀ᶠ x in m,-B ≤ u x) :
    Tendsto (fun x => (x,(u x:ℂ))) m (late m B) := late.arrives tendsto_id h tendsto_const_nhds
include H
variable {U q : ℝ} (hR : R₀+2 ≤ B) (hq : 2 ≤ q) (hU : q < U) (hu : U < p)
include hR hq hU hu
lemma Data.domains {N : ℕ} (hn : U+1 < (N:ℝ)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in m,∃ T : L.Dynamic (D.a x) (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x) A R₀ U q 0,T.M = M ∧ T.N = N := by
  let W := max 2 (extent M+1)
  have hw : 2 ≤ W := le_max_left _ _
  have hR' : R₀+1+1 ≤ B := by linarith
  filter_upwards [H.drifting hR' hw,H.thin hR' hw (hq.trans hU.le) hu] with ε hd he
  obtain ⟨K,_,hd⟩ := hd
  obtain ⟨C,hC,h₀⟩ := ((eventually_ge_atTop 0).and (H.fixed.master R₀ K H.ample le_rfl hq hU le_rfl hn)).exists
  filter_upwards [hd,he C hC,D.far.eventually h₀] with x hd he ht
  exact ht _ hd.1 hd.2 he
omit hq hU hu in
lemma Data.growth (a : β→ℝ) (ha : ∀ x,-R₀ < a x) : ∀ᶠ ε in 𝓝[>] (0:ℝ),
    (∀ i,Tendsto (fun x => L.realPath (D.a x) (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x) i (a x)) m atTop) ∧
    (∀ i j,j < i → Tendsto (fun x => L.realPath (D.a x) (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x) i (a x)-L.realPath (D.a x) (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x) j (a x)) m atTop) := by
  have ht := late.along (m:=m) (B:=B) (.of_forall fun x => by linarith [ha x] : ∀ᶠ x in m,-B ≤ a x)
  filter_upwards [H.master_sample] with ε hh
  obtain ⟨S⟩ := hh.1.attains H.analytic H.symmetry
  refine ⟨fun i => (S.ray_grows i).comp ht,fun i j hj => ?_⟩
  obtain ⟨K,hK⟩ := S.control B
  have hg : Tendsto (fun x => ((D.stage bg B) ε 0).rayValue i x - ((D.stage bg B) ε 0).rayValue j x) (late m B) atTop := by
    refine tendsto_atTop.mpr fun C => ?_
    have ha := L.packets_iff.mp ((((L.forward_smooth B K).rates i).gaps j hj).grows.eventually_ge_atTop C)
    filter_upwards [(D.far.comp late.far).eventually ha,hK,((D.stage bg B) ε 0).lower,S.matchAt] with x ha hb hu he
    rw [TargetFamily.rayValue,TargetFamily.rayValue,← he.1.ray,← he.1.ray]
    exact ha _ hb _ hu
  exact hg.comp ht
theorem Data.roaming [m.NeBot] (a : β→ℝ) (ha : ∀ x,-R₀ < a x) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ T : L.Roaming m A R₀ U q 0,T.M = M ∧ T.d = a ∧ D.At bg ε T := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (U+1)
  filter_upwards [H.domains hR hq hU hu hN,H.growth hR a ha] with ε hg hu
  let good := fun x => ∃ T : L.Dynamic (D.a x) (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x) A R₀ U q 0,T.M = M ∧ T.N = N
  obtain ⟨v,hv⟩ := hg.exists
  let π := fun x => if good x then x else v
  have hπ : ∀ᶠ x in m,π x = x := hg.mono fun _ h => if_pos h
  have hs (x) : good (π x) := by
    by_cases hx : good x
    · rwa [show π x = x from if_pos hx]
    rwa [show π x = v from if_neg hx]
  choose S hM hN using hs
  let T : L.Roaming m A R₀ U q 0 := {
    a := D.a ∘ π
    b := ((fun ε t => background bg ((D.shift bg) ε t))) ε 0 ∘ π
    D := S
    M := M
    N := N
    common := fun x => ⟨hM x,hN x⟩
    d := a
    start := ha
    large := fun i => (hu.1 i).congr' (hπ.mono fun x hx => by simp only [comp_apply,hx])
    gaps := fun i j hj => (hu.2 i j hj).congr' (hπ.mono fun x hx => by simp only [comp_apply,hx,Pi.sub_apply]) }
  exact ⟨T,rfl,rfl,hπ.mono fun _ hx => ⟨congrArg D.a hx,congrArg (((fun ε t => background bg ((D.shift bg) ε t))) ε 0) hx⟩⟩
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckRoaming
section -- module Hilbert16.Flags.Segment.RealPhase
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
variable {g : β × ℂ → Point n (ι→ℂ)}
lemma MasterTrial.center (h : T.MasterTrial y bg i g) :
    Tendsto (Prod.snd ∘ g) (T.points 0 (T.zone i)) (𝓝 (lift y)) := by
  obtain ⟨P,X,_,_,⟨_,_,_,_,hq,hr⟩,_,hx⟩ := h
  exact (hr.target_limit.congr' hq.target).congr' (hx.fun_comp Prod.snd)
theorem MasterTrial.real (h : T.MasterTrial y bg i g) :
    ∀ᶠ x in (T.points 0 (T.zone i)),x.2.im = 0 → ∀ j,coord j (g x) = T.Z j x := by
  obtain ⟨P,X,hp,_,_,⟨k,_,hh⟩,hx⟩ := h
  have he : ∀ᶠ x in (T.points 0 (T.zone i)),∀ j,L.dep j → (P.place x).im = 0 →
      X.background x j (P.place x) = P.background x j (P.place x) := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : L.dep j
    · obtain ⟨C,hC⟩ := (hh.bound j hj).bound
      filter_upwards [hC] with x hC _ hu
      rw [hh.place,hu,abs_zero,zero_pow (by omega),norm_zero,mul_zero] at hC
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hC)
    exact .of_forall fun _ h => (hj h).elim
  filter_upwards [he,hx,hp] with x he hx hp hv j
  rw [←hx]
  change Complex.exp (L.path (X.anchor x) (X.background x) j (X.place x)) = _
  rw [hh.anchor,hh.place,L.path_eq_at (fun j hj => he j hj (hp.2.2.symm ▸ hv)),hp.1,hp.2.1,hp.2.2]
  rfl
theorem MasterTrial.ray (h : T.MasterTrial y bg i g) :
    ∀ᶠ x in m,∀ᶠ u : ℝ in atTop,∀ j,coord j (g (x,u)) = (T.D x).Z j u := by
  filter_upwards [T.every.mp h.real] with x hx
  filter_upwards [eventually_ge_atTop (T.stage 0 x)] with u hu
  exact hx (u:ℂ) ((T.D x).ray_zone i ((T.back 0 x).le.trans hu)) hu rfl
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Segment.RealPhase
section -- module Hilbert16.Flags.Segment.WeightRegular
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
variable {g : β × ℂ → Point n (ι→ℂ)}
open Expansion
variable {O : β → Set ℂ} {F G : β × ℂ → ℂ}
lemma Regular.const (a : ℂ) : T.Regular i k O (fun _ => a) :=
  .of_hol (.of_forall fun _ => analyticAt_const) (.bounded (.of_forall fun _ => le_rfl))
lemma Regular.germs (h : T.Regular i k O F)
    (he : ∀ᶠ x in T.points k O,sectionAt x.1 G =ᶠ[𝓝 x.2] sectionAt x.1 F) :
    T.Regular i k O G := by
  obtain ⟨C,hC,K,hK,hh⟩ := h.growth
  refine ⟨(h.smooth.and he).mono fun _ h => h.1.congr_of_eventuallyEq h.2,⟨C,hC,K,hK,?_⟩,
    h.costs.congr (he.mono fun _ h => (Gluing.dbar_congr h).symm)⟩
  filter_upwards [hh,he] with x hh he
  exact (congrArg norm he.eq_of_nhds).le.trans hh
lemma Regular.cexp [m.NeBot] (h : T.Regular i k O F) (hg : T.Growth i k O (Complex.exp ∘ F)) :
    T.Regular i k O (Complex.exp ∘ F) := by
  refine ⟨h.smooth.mono fun _ h => h.cexp,hg,(h.costs.mul hg).congr ?_⟩
  filter_upwards [h.smooth] with x hx
  exact (Gluing.dbar_exp (hx.differentiableAt one_ne_zero)).symm
lemma Regular.weighted [m.NeBot] (h : T.Regular i 0 (T.zone i) F)
    (he : ∀ᶠ x in (T.points 0 (T.zone i)),‖F x - T.Z i x‖ ≤ 1) (t : ℝ) :
    T.Regular i 0 (T.zone i) (weight F t) := by
  have hg : T.Growth i 0 (T.zone i) (weight F t) := by
    refine ⟨|t|,abs_nonneg _,|t|,abs_nonneg _,?_⟩
    filter_upwards [he,(T.re_large i 0).eventually_ge_atTop 0] with x hx hz
    have hv : |(F x).re - (T.Z i x).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hx
    have hu : |(F x).re| ≤ (T.Z i x).re + 1 := by
      have hh := abs_sub_abs_le_abs_sub (F x).re (T.Z i x).re
      rw [abs_of_nonneg (show 0 ≤ (T.Z i x).re from hz)] at hh
      linarith
    rw [norm_weight,Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg t)]
  exact ((Regular.const (t:ℂ)).mul h).cexp hg
lemma Regular.rephase [m.NeBot] (h : T.Regular i 0 (T.zone i) F) (he : ∀ᶠ x in (T.points 0 (T.zone i)),‖F x - T.Z i x‖ ≤ 1) :
    ∀ᶠ x in m,∀ (t ε : ℝ),ε ∈ Ioc (0:ℝ) 1 →
      (T.D x).Regular i ((T.D x).core i ε) (weight (sectionAt x F) t) := by
  filter_upwards [h.fixed,T.fixed he] with x hx he t ε hε
  let D := T.D x
  have hf := hx.moving.weighted (D.moving_lift he) t
  obtain ⟨_,hu⟩ := (hf.restrict (D.moving.core_zone _ _ hε)).fixed.exists
  exact hu
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Segment.WeightRegular
section -- module Hilbert16.Flags.Segment.ScaleRegular
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
variable {g : β × ℂ → Point n (ι→ℂ)}
open Expansion
variable [m.NeBot] {j : Fin (n+1)}
omit [Fintype ι] [m.NeBot] in
lemma Tracks.unit (ht : T.Tracks i g) (hj : j ≤ i) :
    ∀ᶠ x in (T.points 0 (T.zone i)),‖coord j (g x) - T.Z j x‖ ≤ 1 := by
  have hu := (ht _ hj).norm
  rw [norm_zero] at hu
  exact hu.eventually_le_const one_pos
omit [Fintype ι] in
lemma Tracks.scaleGrowth (ht : T.Tracks i g) (hA : 0 < A) (hj : j ≤ i) :
    T.Growth i 0 (T.zone i) (coord j ∘ g) := by
  have hb : T.Growth i 0 (T.zone i) (T.Z j) := by
    refine ⟨1+1/A,by positivity,0,le_rfl,?_⟩
    filter_upwards [T.re_buffer hA hj 0,(T.log_small j 0 one_pos).filter_mono (T.zone_le hj 0)] with x hx hh
    rw [add_zero,Z,TestPath.Z,Complex.norm_exp,Real.exp_le_exp]
    rw [one_mul] at hh
    exact hh.trans ((le_abs_self _).trans hx)
  have he : T.Growth i 0 (T.zone i) (coord j ∘ g - T.Z j) := Growth.one (ht.unit hj)
  simpa only [sub_add_cancel] using he.add hb ((T.re_large i 0).eventually_ge_atTop 0)
variable [l.NeBot] (h : T.Restores bg i g) (hm : T.MasterTrial y bg i g) (hc : L.FreezeContext M y bg)
include h hm hc
omit [l.NeBot] in
lemma Restores.background (hj : L.dep j) :
    T.Regular i 0 (T.zone i) (bg j ∘ Prod.snd ∘ g) := by
  obtain ⟨K,hK,hy,hg⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (hc.analytic j hj).eventually_analyticAt)
  have hu (k : ι) : T.Regular i 0 (T.zone i) (fun x => (g x).2 k) := by
    refine ⟨h.smooth k,?_,h.defect k⟩
    exact Growth.bounded ((((continuous_apply k).tendsto _).comp hm.center).norm.eventually_le_const (lt_add_one _))
  exact Regular.compose hu hK (hm.center (mem_interior_iff_mem_nhds.mp hy)) (hg.trans interior_subset)
theorem Restores.scale_regular (ht : T.Tracks i g) (hA : 0 < A) (hj : j ≤ i) :
    T.Regular i 0 (T.zone i) (coord j ∘ g) := by
  classical
  have hy := (T.re_large i 0).eventually_ge_atTop 0
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hb := ht.scaleGrowth hA hj
    by_cases hd : L.dep j
    · let X := fun k => (fun _ : β × ℂ => (L.coeff j k:ℂ))*(coord k ∘ g)
      have hx (k) : T.Regular i 0 (T.zone i) (X k) := by
        by_cases he : L.coeff j k = 0
        · rw [show X k = 0 by ext;simp [X,he]]
          exact .zero
        have hu := (L.coeff_le_child he).trans_lt (L.child_lt hd)
        exact (Regular.const _).mul (ih k hu (hu.le.trans hj))
      let Q := ∑ k,X k
      let P := Q + (bg j ∘ Prod.snd ∘ g)
      have hr : T.Regular i 0 (T.zone i) P :=
        (Regular.sum (fun k _ => hx k) hy).add (h.background hm hc hd) hy
      have he : ∀ᶠ x in (T.points 0 (T.zone i)),sectionAt x.1 (coord j ∘ g) =ᶠ[𝓝 x.2] sectionAt x.1 (Complex.exp ∘ P) := by
        filter_upwards [h.independent] with x hy
        filter_upwards [hy.2] with z hz
        simp only [sectionAt,comp_apply,P,Q,X,Pi.add_apply,Pi.mul_apply,Finset.sum_apply]
        exact hz.1 _ hd
      have hg : T.Growth i 0 (T.zone i) (Complex.exp ∘ P) := by
        obtain ⟨C,hC,K,hK,hb⟩ := hb
        exact ⟨C,hC,K,hK,(he.and hb).mono fun _ h => (congrArg norm h.1.eq_of_nhds.symm).le.trans h.2⟩
      exact (hr.cexp hg).germs he
    apply Regular.of_hol _ hb
    filter_upwards [h.expression,hm.free_log hc hj hd] with x hx ha
    refine ha.cexp.congr ?_
    filter_upwards [hx] with z hz
    change Complex.exp _ = coord j (g (x.1,z))
    rw [hz]
    exact congrArg Complex.exp (L.free_path_independent _ _ _ _ hd)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Segment.ScaleRegular
section -- module Hilbert16.Flags.Segment.Weights
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
variable {g : β × ℂ → Point n (ι→ℂ)}
open Expansion
variable [l.NeBot] [m.NeBot]
    {X : Fin (n+1) → β × ℂ → Point n (ι→ℂ)}
    (hs : ∀ i,T.Restores bg i (X i)) (ht : ∀ i,T.Tracks i (X i))
    (hm : ∀ i,T.MasterTrial y bg i (X i)) (hc : L.FreezeContext M y bg) (hA : 0 < A)
include hs ht hm hc hA
theorem Restores.weights : T.Weights (fun i => coord i ∘ X i) := by
  have hr i := (hs i).scale_regular (hm i) hc (ht i) hA le_rfl
  have he i := (ht i).unit le_rfl
  refine ⟨fun i t ε hε => ((hr i).weighted (he i) t).restrict (T.core_zone i 0 hε),?_⟩
  filter_upwards [eventually_all.mpr fun i => (hm i).ray,
    eventually_all.mpr fun i => (hr i).rephase (he i)] with x hx hh
  exact ⟨fun i => (hx i).mono fun _ h => h i,hh⟩
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Segment.Weights
section -- module Hilbert16.Flags.DeckRestore
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
variable (K : D.Charges bg A B p ε)
include h hR H G K
theorem Bounds.restores : T.Restores bg i (D.actual bg ε ((Fin.val i+1))) := by
  have hx := G.jets ((Fin.val i+1)) (Moving.points T 0 (Moving.zone T i)) (h.late hR) (G.protected h hR)
  refine ⟨?_,?_,?_,fun j => G.costs h hR H K j,G.cover h hR H _⟩
  · filter_upwards [(T.anchor _ _).eventually h] with x hx
    rw [hx.1]
    exact .of_forall fun _ => rfl
  · intro j
    exact hx.smooth.mono fun _ hh => (contDiffAt_pi.mp hh j).of_le (by norm_num)
  intro j
  have hv := hx.comp (ContinuousLinearMap.proj j : (ι→ℂ) →L[ℝ] ℂ).contDiff.contDiffAt
  refine ⟨1,?_⟩
  filter_upwards [(hv.jets 1 one_pos one_le_two).eventually_le_const one_pos] with x hh
  rw [norm_iteratedFDeriv_one] at hh
  exact hh
omit h hR H G K [l.NeBot] [Fintype ι] in
theorem comparable {F : Fin (n+1) → β × ℂ → Point n (ι→ℂ)}
    (ht : ∀ i,T.Tracks i (F i)) : T.Similar (fun i => coord i ∘ F i) := by
  intro i
  refine Expansion.Collars.comparable_of_bounded ?_
  filter_upwards [TestPath.small_parameters one_pos] with δ hδ
  have hv := ((ht i i le_rfl).mono_left (T.collar_zone i 0 hδ)).norm
  rw [norm_zero] at hv
  refine ⟨1,?_⟩
  filter_upwards [hv.eventually_le_const one_pos] with x hx
  exact (norm_sub_rev _ _).trans_le hx
omit h hR G K [l.NeBot] [m.NeBot] in
lemma Data.context : L.FreezeContext M y bg := ⟨H.fixed,H.analytic,H.symmetry⟩
omit h hR G K H [l.NeBot] [m.NeBot] [Fintype ι] in
public def phase (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (ε : ℝ) (i : Fin (n+1)) :=
  coord i ∘ D.actual bg ε (i.val+1)
include hu
theorem Bounds.phases : T.Weights (D.phase bg ε) ∧ T.SidePhase (D.phase bg ε) ∧ T.Similar (D.phase bg ε) := by
  have ht i := G.tracks h hR H hu (i:=i)
  have hf i := G.trial h hR H hu (i:=i)
  have hs i := G.restores h hR H K (i:=i)
  exact ⟨Moving.Restores.weights hs ht hf H.context (H.fixed.pos.trans_le H.ample),Moving.Tracks.sidePhase ht,comparable ht⟩
omit h hR G K in
theorem Data.transport (hR : R₀+2 ≤ B) (hq : 2 ≤ q) (hU : q < U) (a : β→ℝ) (ha : ∀ x,-R₀ < a x) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ T : L.Roaming m A R₀ U q 0,T.M = M ∧ T.d = a ∧ D.At bg ε T ∧
      D.Bounds bg y A B p U ε d ∧ D.Charges bg A B p ε ∧
      T.Weights (D.phase bg ε) ∧ T.SidePhase (D.phase bg ε) ∧ T.Similar (D.phase bg ε) := by
  filter_upwards [H.roaming hR hq hU hu a ha,H.ranges (hq.trans hU.le) hu,H.charges] with ε ht hg hk
  obtain ⟨T,hm,hd,ha⟩ := ht
  exact ⟨T,hm,hd,ha,hg,hk,hg.phases ha (by linarith) H hu hk⟩
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckRestore
section -- module Hilbert16.Flags.DeckRoute
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
variable (hU : 2 ≤ U) (K : D.Charges bg A B p ε)
variable (base : β × ℂ → Point n (ι→ℂ))
public def route (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (ε : ℝ) (base : β × ℂ → Point n (ι→ℂ)) :
    ℕ → β × ℂ → Point n (ι→ℂ)
  | 0 => base
  | v+1 => D.actual bg ε (v+1)
public def previous (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (base : β × ℂ → Point n (ι→ℂ)) (i : Fin (n+1)) :=
  if i = 0 then base else D.raw bg (prev i)
omit [m.NeBot] [l.NeBot] [Fintype ι] in
lemma previous_eq {s : Filter (β × ℂ)} (hh : D.actual bg ε ((prev i).val+1) =ᶠ[s] D.raw bg (prev i)) :
    (D.route bg ε base) i.val =ᶠ[s] (D.previous bg base i) := by
  unfold previous
  split
  · subst i;exact .rfl
  have hi : i.val = (prev i).val+1 := by
    have hz : 0 < i.val := Fin.pos_iff_ne_zero.mpr ‹i ≠ 0›
    change _ = i.val-1+1;omega
  rw [hi]
  exact hh
include h hR H G
lemma Bounds.actual_pair {s : Filter (β × ℂ)} (hs : s = T.narrow i 0 ∨ s = T.flank i 0) :
    (∀ η>0,s ≤ D.overlap bg B i A p η) ∧ (D.route bg ε base) ((Fin.val i+1)) =ᶠ[s] ((D.raw bg i)) ∧ (D.route bg ε base) i.val =ᶠ[s] (D.previous bg base i) ∧ ((D.phase bg ε)) i =ᶠ[s] ((coord i ∘ ((D.raw bg i)))) := by
  have hx : (∀ η>0,s ≤ D.overlap bg B i A p η) ∧
      (D.actual bg ε ((Fin.val i+1))) =ᶠ[s] D.raw bg i ∧ D.actual bg ε ((prev i).val+1) =ᶠ[s] D.raw bg (prev i) := by
    rcases hs with rfl | rfl
    · exact G.narrow h hR H
    exact G.flank h hR H
  exact ⟨hx.1,hx.2.1,previous_eq base hx.2.2,hx.2.1.fun_comp _⟩
lemma Bounds.passage {s : Filter (β × ℂ)} (hs : s = T.narrow i 0 ∨ s = T.flank i 0)
    {F : Tree n (ι→ℂ) (i.val+1)} (d : ℝ)
    (hf : Expansion.Estimate s (re ∘ ((coord i ∘ ((D.raw bg i))))) (Tree.crossingError ((D.raw bg i)) (D.previous bg base i) ((coord i ∘ ((D.raw bg i)))) F d) d) :
    Expansion.Estimate s (re ∘ ((D.phase bg ε)) i) (Tree.crossingError ((D.route bg ε base) ((Fin.val i+1))) ((D.route bg ε base) i.val) (((D.phase bg ε)) i) F d) d := by
  obtain ⟨_,hb,ha,hz⟩ := G.actual_pair h hR H base hs
  obtain ⟨K,hK⟩ := hf
  refine ⟨K,?_⟩
  filter_upwards [hb,ha,hz,hK] with x hb ha hz hK
  simpa only [Tree.crossingError,Expansion.Collars.errorAt,comp_apply,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,
    Expansion.weight,hb,ha,hz] using hK
omit [m.NeBot] G H in
lemma At.endpoints {J : Set (ι→ℂ)} (hj : J ∈ 𝓝 (lift y)) (hb : Tendsto (Prod.snd ∘ base) (Deck.late m B) (𝓝 (lift y))) :
    ∃ K ⊆ J,T.Endpoints (D.route bg ε base) K := by
  obtain ⟨r,hr,hk⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hj
  exact ⟨_,hk,isCompact_closedBall _ _,(hb.mono_left (h.late (i:=0) hR)).eventually (Metric.closedBall_mem_nhds _ hr)⟩
include hu hU
lemma Bounds.incoming : Tendsto ((D.raw bg i)) (T.narrow i 0) (L.sampleBorder y bg i false) :=
  ((G.trial h hR H hu).narrow H.context hU).congr' (G.narrow h hR H).2.1
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckRoute
section -- module Hilbert16.Flags.DeckEdges
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
variable (hU : 2 ≤ U) (K : D.Charges bg A B p ε)
variable (base : β × ℂ → Point n (ι→ℂ))
variable {s : Filter (β × ℂ)}
public def junction (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (base : β × ℂ → Point n (ι→ℂ)) (i : Fin (n+1))
    (s : Filter (β × ℂ)) (hs : Tendsto (re ∘ coord i ∘ D.raw bg i) s atTop) : Junction n (ι→ℂ) :=
  ⟨β × ℂ,s,coord i ∘ D.raw bg i,hs,D.raw bg i,D.previous bg base i⟩
public def Inward (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι→ℝ) (B A p : ℝ) (i : Fin (n+1))
    (s : Filter (β × ℂ)) := (∀ η>0,s ≤ D.overlap bg B i A p η) ∧ Tendsto (D.raw bg i) s (L.sampleBorder y bg i false)
include h hR H hu G hU in
theorem Bounds.inward : D.Inward bg y B A p i (T.narrow i 0) :=
  ⟨(G.narrow h hR H).1,G.incoming h hR H hu hU⟩
include h hR H hu G K in
theorem Bounds.narrow_large : Tendsto (re ∘ ((coord i ∘ ((D.raw bg i))))) (T.narrow i 0) atTop := by
  have hs := (G.phases h hR H hu K).2.2.narrow_large i 0
  exact hs.congr' ((G.narrow h hR H).2.1.fun_comp (re ∘ coord i))
include h hR H G in
lemma Bounds.crosses {F : Tree n (ι→ℂ) (i.val+1)} (hs : s = T.narrow i 0 ∨ s = T.flank i 0)
    (ht : Tendsto (re ∘ ((coord i ∘ ((D.raw bg i))))) s atTop) (hf : (D.junction bg base i s ht).crosses F) :
    Tree.Crossing ((D.route bg ε base) ((Fin.val i+1))) ((D.route bg ε base) i.val) (((D.phase bg ε)) i) s F := by
  exact fun d => G.passage h hR H base hs d (hf d)
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckEdges
section -- module Hilbert16.Flags.DeckAttest
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
open Response
variable [l.NeBot] (H : D.Data bg y M A B p d k)
include H
lemma Data.attests : ∃ (s : Filter (β × ℂ)) (W : L.TargetFamily s B (Y:=ι→ℂ)),
    W.Sampling bg y d ∧ W.place=Prod.snd ∧ W.point =ᶠ[s] (D.raw bg i) ∧
    ∀ η>0,∀ᶠ δ in 𝓝[>] (0:ℝ),(D.active bg B i A p) δ ≤ W.part A (p+1) i η := by
  obtain ⟨ε,he,hs,hr⟩ := ((TestPath.small_parameters one_pos).and
    ((H.rows.echo_sample (i:=i) H.analytic H.draft).and (H.rows.echo_same (i:=i)))).exists
  have ht : Tendsto id ((D.active bg B i A p) ε) (late m B) := tendsto_id.mono_left TargetFamily.part_le
  let Z := (D.echo bg B i).reindex ht
  obtain ⟨S⟩ := (H.draft.sampling.reindex ht).attains H.analytic H.symmetry
  refine ⟨(D.active bg B i A p) ε,Z,hs.1,rfl,hr.mono fun _ hh => hh.2,fun η hη => ?_⟩
  filter_upwards [TestPath.small_parameters (lt_min he.1 (half_pos hη))] with δ hd
  have hc := ((D.sample bg B)).part_mono (A:=A) (p:=p) (i:=i) (hd.2.trans (min_le_left _ _))
  have hu : Tendsto id ((D.active bg B i A p) δ) ((D.active bg B i A p) ε) := tendsto_id.mono_left hc
  refine le_inf hc (le_principal_iff.mpr ?_)
  exact (hs.2.reindex hu).active (S.reindex hu) (H.fixed.pos.le.trans H.ample) H.low (lt_add_one _)
    (by linarith [H.room] : p ≤ (d:ℝ)) hd.1.le ((hd.2.trans (min_le_right _ _)).trans_lt (half_lt_self hη))
      (TargetFamily.part_here (P:=(D.sample bg B)))
theorem Data.site : ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ Z : Site L i (D.raw bg i) Prod.snd ((D.active bg B i A p) δ),Active Z bg (lift y) := by
  obtain ⟨s,W,⟨Q,C,hr,hq⟩,ht,hx,he⟩ := H.attests (i:=i)
  obtain ⟨Z,hZ⟩ := active_site H.analytic H.symmetry H.fixed H.ample hq hr (by linarith [H.low] : 2 ≤ p+1)
    i ⟨one_pos,le_rfl⟩
  filter_upwards [he 1 one_pos] with δ hd
  have hx := hx.filter_mono (hd.trans TargetFamily.part_le)
  have hc : Response.cost i W.point W.place =ᶠ[(D.active bg B i A p) δ] Response.cost i (D.raw bg i) Prod.snd := by
    filter_upwards [hx] with x hx
    rw [Response.cost,Response.cost,hx,ht]
  have G : Site L i (D.raw bg i) Prod.snd ((D.active bg B i A p) δ) := by
    refine ⟨(Z.large.mono_left hd).congr' hc,fun C => ?_⟩
    filter_upwards [(Z.cover C).filter_mono hd,hx] with x hy hx
    rwa [hx,ht] at hy
  refine ⟨G,?_,fun j hj => ?_,(hZ.base.mono_left hd).congr' (hx.fun_comp Prod.snd),H.analytic⟩
  · filter_upwards [hZ.exacts.filter_mono hd,hx] with x he hx
    rwa [hx] at he
  obtain ⟨C,hC⟩ := hZ.scales j hj
  refine ⟨C,?_⟩
  filter_upwards [hC.filter_mono hd,hx,hc] with x he hx hd
  change ‖(W.point x).1 j‖ ≤ Real.exp (C*Response.cost i W.point W.place x) at he
  rwa [hd,hx] at he
lemma Data.freezes {F : Point n (ι→ℂ) → ℂ} {U : RowFormula n (ι→ℂ)}
    (hs : L.RowFreezes bg y A i F U) : ∀ᶠ δ in 𝓝[>] (0:ℝ),samples L i (D.raw bg i) Prod.snd bg F U ((D.active bg B i A p) δ) := by
  obtain ⟨s,W,⟨Q,C,hr,hq⟩,ht,hx,he⟩ := H.attests (i:=i)
  obtain ⟨η,hη,hs⟩ := ((TestPath.small_parameters one_pos).and (hs W hq hr (by linarith [H.low] : 2 ≤ p+1))).exists
  filter_upwards [he η hη.1] with δ hd N
  obtain ⟨r,hr,C,hC⟩ := hs N
  refine ⟨r,hr,C,?_⟩
  filter_upwards [hC.filter_mono hd,hx.filter_mono (hd.trans TargetFamily.part_le)] with x he hx
  rwa [ht,hx] at he
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckAttest
section -- module Hilbert16.Flags.RegisterVisit
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
namespace Moving
variable {drift : Option ℝ} {T : L.Moving m A B U p drift} {x : β × ℂ → Point n (ι→ℂ)}
    [l.NeBot] [m.NeBot] (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ U)
    (h : T.MasterTrial y bg i x)
public def MasterTrial.sight : L.Sight bg y i where
  β := β × ℂ
  point := x
  place := Prod.snd
  region := fun δ => T.points 0 (T.active i δ)
  site := (TestPath.small_parameters (by norm_num : (0:ℝ) < 1/2)).mono fun _ hδ => h.site hc hA hp hδ
omit [m.NeBot] in
theorem MasterTrial.first : h.sight hc hA hp ∈ (Register.first L M bg y).active i := by
  rintro F ⟨s,hs⟩
  exact (h.freezes hc hA hp (hs A hA)).mono fun _ he => ⟨s,he⟩
theorem MasterTrial.near {F : Point n (ι→ℂ) → ℂ} (hr : T.Restores bg i x) (ht : T.Tracks i x)
    (hf : (h.sight hc hA hp).Tests F) : T.NearRow i (F ∘ x) := by
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ) < 1/2),hf] with δ he hh
  obtain ⟨s,hs⟩ := hh
  exact hr.activeRow ht h hc hA hp he hs
variable {W : Fin (n+1) → β × ℂ → ℂ} {z : ℕ → β × ℂ → Point n (ι→ℂ)} {J : Set (ι→ℂ)}
public def Similar.joint (hu : T.Similar W) (z : ℕ → β × ℂ → Point n (ι→ℂ)) (i : Fin (n+1)) : Junction n ((ι → ℂ)) :=
  ⟨β × ℂ,T.narrow i 0,W i,hu.narrow_large i 0,z (i.val+1),z i.val⟩
theorem visit (C : L.Register bg y) (hu : T.Similar W)
    (he : ∃ K ⊆ J,T.Endpoints z K)
    (hr : ∀ i,T.Restores bg i (z (i.val+1))) (ht : ∀ i,T.Tracks i (z (i.val+1)))
    (hm : ∀ i,T.MasterTrial y bg i (z (i.val+1)))
    (hs : ∀ i,(hm i).sight hc hA hp ∈ C.active i)
    (hj : ∀ i,hu.joint z i ∈ C.edge i.val) : T.Visits W z C.panel J := by
  refine ⟨?_,fun i D hD => hD.checked.2.1 _ (hj i),he,hu⟩
  rintro i _ ⟨D,hD,rfl⟩
  exact (hm i).near hc hA hp (hr i) (ht i) (C.fields_at.mp hD.root _ (hs i))
end Moving
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.RegisterVisit
section -- module Hilbert16.Flags.DeckSight
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
variable (hU : 2 ≤ U) (K : D.Charges bg A B p ε)
variable {F : Point n (ι→ℂ) → ℂ}
open Response
public def Data.sight (i : Fin (n+1)) : L.Sight bg y i :=
  ⟨β × ℂ,D.raw bg i,Prod.snd,D.active bg B i A p,H.site⟩
omit [m.NeBot] in
lemma Data.first : H.sight i ∈ (Register.first L M bg y).active i := by
  rintro F ⟨S,hs⟩
  exact (H.freezes (hs A H.ample)).mono fun _ hv => ⟨S,hv⟩
include h hR H hu G hU
theorem Bounds.tests (hF : (H.sight i).Tests F) :
    ((G.trial (i:=i) h hR H hu).sight H.context H.ample hU).Tests F := by
  obtain ⟨η,hη,S,hs⟩ := ((TestPath.small_parameters one_pos).and hF).exists
  filter_upwards [TestPath.small_parameters (half_pos hη.1),G.read h hR H (i:=i)] with δ hd hr
  have hδ := hd.2.trans_lt (half_lt_self hη.1)
  have he := G.active h hR H (i:=i) ⟨hd.1,hδ.le.trans hη.2⟩ hδ
  refine ⟨S,fun N => ?_⟩
  obtain ⟨r,hp,Z,hh⟩ := hs N
  refine ⟨r,hp,Z,?_⟩
  filter_upwards [hh.filter_mono he,hr] with x hx hr
  change L.FrozenAt bg i F S N r (jetPrice i ((D.actual bg ε ((Fin.val i+1))) x) x.2 Z) ((D.actual bg ε ((Fin.val i+1))) x)
  rw [hr]
  exact hx
include K
lemma Bounds.near (hF : (H.sight i).Tests F) : T.NearRow i (F ∘ (D.actual bg ε ((Fin.val i+1)))) :=
  (G.trial h hR H hu).near H.context H.ample hU (G.restores h hR H K) (G.tracks h hR H hu) (G.tests h hR H hu hU hF)
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckSight
section -- module Hilbert16.Flags.DeckVisits
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
variable (hU : 2 ≤ U) (K : D.Charges bg A B p ε)
variable (base : β × ℂ → Point n (ι→ℂ))
variable {s : Filter (β × ℂ)}
variable {J : Set (ι→ℂ)} (Q : L.Register bg y)
public def Data.Accepted : Prop :=
  (∀ i, H.sight i ∈ Q.active i) ∧
  (∀ i s (hs : Tendsto (re ∘ coord i ∘ D.raw bg i) s atTop),
    D.Inward bg y B A p i s → D.junction bg base i s hs ∈ Q.edge i.val)
include h hR H hu G hU K
theorem Bounds.visits (hj : J ∈ 𝓝 (lift y)) (hb : Tendsto (Prod.snd ∘ base) (late m B) (𝓝 (lift y)))
    (hC : H.Accepted base Q) : T.Visits ((D.phase bg ε)) (D.route bg ε base) Q.panel J := by
  refine ⟨?_,?_,h.endpoints hR base hj hb,(G.phases h hR H hu K).2.2⟩
  · rintro i _ ⟨F,hF,rfl⟩
    exact G.near h hR H hu hU K (Q.fields_at.mp hF.root _ (hC.1 i))
  intro i F hF
  have hl := G.narrow_large h hR H hu K (i:=i)
  exact G.crosses h hR H base (.inl rfl) hl
    (hF.checked.2.1 _ (hC.2 i _ hl (G.inward h hR H hu hU)))
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckVisits
section -- module Hilbert16.Flags.IndividualZone
noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B A U p : ℝ} {drift : Option ℝ} (T : L.Moving m A B U p drift)
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : β × ℂ → Point n (ι→ℂ)}
public def restrictAt (a : β) (g : β × ℂ → Y) (x : ℝ × ℂ) := g (a,x.2)
lemma individual {k : ℕ} {O : β → Set ℂ} {P : β × ℂ → Prop} (hp : ∀ᶠ x in T.points k O,P x) :
    ∀ᶠ a in m, ∀ᶠ x in (T.D a).moving.points 0 (fun _ => O a),P (a,x.2) := by
  filter_upwards [T.every.mp hp] with a ha
  refine (T.D a).moving.every.mpr ?_
  filter_upwards [eventually_ge_atTop (T.stage k a)] with u hu z hz hv
  exact ha _ hz (((hu.trans (le_max_right _ _)).trans ((T.D a).moving.stage_start 0 _)).trans hv)
lemma each {P : β × ℂ → Prop} (hp : ∀ᶠ x in (T.points 0 (T.zone i)),P x) :
    ∀ᶠ a in m, ∀ᶠ x in (T.D a).moving.points 0 ((T.D a).moving.zone i),P (a,x.2) :=
  T.individual (k:=0) (O:=T.zone i) (P:=P) hp
variable {T}
lemma Costs.each {F : β × ℂ → ℂ} (h : T.Costs i 0 (T.zone i) F) :
    ∀ᶠ a in m,(T.D a).moving.Costs i 0 ((T.D a).moving.zone i) (restrictAt a F) := by
  obtain ⟨δ,hd,r,hr,h⟩ := h
  exact (T.each h).mono fun _ hv => ⟨δ,hd,r,hr,hv⟩
lemma Restores.each (h : T.Restores bg i g) :
    ∀ᶠ a in m,(T.D a).moving.Restores bg i (restrictAt a g) := by
  choose C hC using h.bound
  filter_upwards [T.each h.expression,eventually_all.mpr (fun j => T.each (h.smooth j)),
    eventually_all.mpr (fun j => T.each (hC j)),eventually_all.mpr (fun j => (h.defect j).each),
    T.each h.cover] with a he hs hb hc hh
  exact ⟨he,hs,fun j => ⟨C j,hb j⟩,hc,hh⟩
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.IndividualZone
section -- module Hilbert16.Flags.IndividualRay
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
public def onward : Filter ℂ := comap re atTop ⊓ comap im (𝓝 0)
lemma onward.real : Tendsto re onward atTop := tendsto_comap.mono_left inf_le_left
lemma onward.height : Tendsto im onward (𝓝 0) := tendsto_comap.mono_left inf_le_right
public def address {a : α} (ha : L.FixedAnchor a) (B : ℝ) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (g : ℂ→ι→ℂ) :
    L.TargetFamily onward B (Y:=ι→ℂ) :=
  ⟨fun _ => a,id,.inr ⟨a,ha,.rfl,onward.real⟩,onward.real.eventually_ge_atTop (-B),fun _ j => bg j ∘ g,g⟩
lemma onward.arrives {a : α} {b : Fin (n+1) → ℂ → ℂ} {U : ℝ} {drift : Option ℝ}
    (S : L.TestPath a b A B U p drift) (i : Fin (n+1)) :
    Tendsto Prod.snd (S.moving.points 0 (S.moving.zone i)) onward := by
  let T := S.moving
  let s := T.points 0 (T.zone i)
  have hv : Tendsto (fun x : ℝ × ℂ => x.2.re) s atTop := by
    refine tendsto_atTop_mono' _ ?_ (T.anchor 0 (T.zone i))
    filter_upwards [T.here 0 (T.zone i)] with x hx
    exact ((le_max_right _ _).trans (T.stage_start _ _)).trans hx.2
  have hu : Tendsto (fun x : ℝ × ℂ => L.rate a b 0 x.2.re) s atTop :=
    (PointRate.rate_grows (S.rates 0)).comp hv
  refine le_inf (tendsto_comap_iff.mpr hv) (tendsto_comap_iff.mpr ?_)
  refine squeeze_zero_norm' ?_ (hu.const_div_atTop 2)
  filter_upwards [(T.here 0 (T.zone 0)).filter_mono (T.zone_le (Fin.zero_le i) 0),hu.eventually_gt_atTop 0] with x hx hu
  exact (le_div_iff₀ hu).mpr (S.zone_sector 0 hx.1).2.1
public structure RayJets (y : ι→ℝ) (g : ℂ→ι→ℂ) (N : ℕ) : Prop where
  regular : ∀ᶠ u:ℝ in atTop,AnalyticAt ℂ g (u:ℂ) ∧ ∀ᶠ t:ℝ in 𝓝 u,lift (retract (g t)) = g t
  limit : Tendsto (fun u:ℝ => g u) atTop (𝓝 (lift y))
  jets : ∀ k:ℕ,0 < k → k ≤ N → Tendsto (fun u:ℝ => iteratedDeriv k g (u:ℂ)) atTop (𝓝 0)
variable {g : ℂ→ι→ℂ} (h : RayJets y g (d+2))
include h
lemma RayJets.receding : Gaussian.Request.Receding (ask d g) y 0 onward := by
  have ht : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
  refine ⟨ht.continuousAt.tendsto.comp (h.limit.comp onward.real),tendsto_pi_nhds.mpr fun k => ?_,onward.height,?_⟩
  · exact ht.continuousAt.tendsto.comp ((h.jets (k.val+1) (by omega) k.isLt).comp onward.real)
  filter_upwards [onward.real.eventually h.regular] with x hx
  unfold Gaussian.Request.close
  rw [ask_exact _ _ _ hx.1 hx.2,show ((ask d g) x).target = predict d g x from rfl,sub_self,norm_zero,zero_mul]
theorem RayJets.sampling {a : α} (ha : L.FixedAnchor a) (B : ℝ) (hd : 0 < d)
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y)) :
    (address ha B bg (predict d g)).Sampling bg y d := by
  refine ⟨(ask d g),0,h.receding,hd,.of_forall fun _ => rfl,.of_forall fun _ => rfl,?_⟩
  have hh : ∀ᶠ x in onward,∀ j,L.dep j → AnalyticAt ℂ (bg j) (g x.re) :=
    ArcCenters.near_background hg (h.limit.comp onward.real)
  filter_upwards [onward.real.eventually h.regular,hh] with x hx hh
  have h₀ : lift ((ask d g) x).center = g x.re := hx.2.self_of_nhds
  have h₁ : lift (((ask d g) x).jets 0) = deriv g (x.re:ℂ) := by
    change Complexify.lift (retract (iteratedDeriv 1 _ _)) = _
    rw [living_jet hx.1 hx.2,iteratedDeriv_one]
  have he (j) : (fun t:ℝ => (address ha B bg (predict d g)).background x j t) = (bg j ∘ g) ∘ ofReal := by
    funext t
    exact congrArg _ (predict_axis _ _ _)
  rw [h₀,h₁]
  refine ⟨fun _ _ => rfl,fun j _ => (congrFun (he j) x.re).symm,fun j hj => ?_⟩
  rw [he]
  exact ((hh j hj).differentiableAt.hasFDerivAt.comp_hasDerivAt _ hx.1.differentiableAt.hasDerivAt).comp_ofReal
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.IndividualRay
section -- module Hilbert16.Flags.IndividualInput
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
public def Held (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (A B p ε : ℝ) (d : ℕ) :=
  ∃ C ≥ 0,∀ᶠ x in late m B,∀ v,D.protectedAt bg B A p v x →
    ‖D.shift bg ε v x.1 x.2 - D.seed x.1 x.2‖ ≤ C*|x.2.im|^(d+3)
include H in
omit [m.NeBot] in
lemma Data.holds : ∀ᶠ ε in 𝓝[>] (0:ℝ),D.Held bg A B p ε d :=
  H.draft.near H.analytic H.symmetry H.rows H.fixed H.ample H.low
public def Reaches (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι→ℝ) (d : ℕ) :=
  ∀ᶠ a in m,∃ ha : L.FixedAnchor (D.a a),∀ R₀:ℝ,(address ha R₀ bg (D.seed a)).Sampling bg y d
omit [m.NeBot] in
theorem reaches {φ : β→ℂ→ι→ℂ} (hd : 0 < d) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
    (he : D.seed = fun a => predict d (φ a)) (ht : ∀ᶠ a in m,RayJets y (φ a) (d+2)) : D.Reaches bg y d := by
  filter_upwards [D.far.eventually L.fixed_anchors,ht] with a ha ht
  rw [he]
  exact ⟨ha,fun R₀ => ht.sampling ha R₀ hd hg⟩
include h hR H hu G
variable (he : D.Held bg A B p ε d) (hr : D.Reaches bg y d)
include he hr
omit [m.NeBot] in
theorem Bounds.individual_trial : ∀ᶠ a in m,(T.D a).moving.MasterTrial y bg i (Moving.restrictAt a (D.actual bg ε ((Fin.val i+1)))) := by
  obtain ⟨C,_,hC⟩ := he
  have hv : ∀ᶠ x in (Moving.points T 0 (Moving.zone T i)),∀ v,v = 0 ∨ v = ((Fin.val i+1)) →
      ‖(D.shift bg) ε v x.1 x.2-D.seed x.1 x.2‖ ≤ C*|x.2.im|^(d+3) ∧
        (D.shift bg) ε v x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] D.seed x.1 ∘ ofReal := by
    have ha := H.draft.axis H.analytic H.symmetry H.rows H.fixed H.ample H.low G.small
    filter_upwards [hC.filter_mono (h.late hR),ha.filter_mono (h.late hR),G.protected h hR] with x hx ha hp v hv
    refine ⟨hx v ?_,(ha v).2⟩
    rcases hv with rfl|rfl
    · exact .inl rfl
    exact hp
  filter_upwards [T.each hv,h,hr] with a hv ha hr
  obtain ⟨ha',hr⟩ := hr
  let S := (T.D a).moving
  let e := S.points 0 (S.zone i)
  let π := onward.arrives (T.D a) i
  let Y := fun u : ℂ→ι→ℂ => (address ha' R₀ bg u).reindex π
  let Y₀ := Y (D.seed a)
  let Y₁ := fun v => Y ((D.shift bg) ε v a)
  have hS : S.Origin i (Y₁ 0) := .of_forall fun _ => ⟨ha.1.symm,ha.2.symm,rfl⟩
  have hy : Y₀.Sampling bg y d := (hr R₀).reindex π
  have hx (v) (hz : v=0 ∨ v=((Fin.val i+1))) : (Y₁ v).Sampling bg y d ∧ Y₀.Shift (Y₁ v) d := by
    refine hy.retarget H.analytic rfl rfl (.of_forall fun _ _ _ => rfl) ?_ (IsBigO.of_bound C ?_)
    · filter_upwards [hv] with x hv j _
      exact (hv v hz).2.fun_comp (bg j)
    filter_upwards [hv] with x hv
    change ‖(D.shift bg) ε v a x.2 - D.seed a x.2‖ ≤ C*‖|x.2.im|^(d+3)‖
    rw [Real.norm_of_nonneg (by positivity)]
    exact (hv v hz).1
  obtain ⟨h₀,ha⟩ := hx 0 (.inl rfl)
  obtain ⟨h₁,hb⟩ := hx ((Fin.val i+1)) (.inr rfl)
  refine hS.trial (by have := H.reserve;omega : 2 ≤ d) (by linarith [H.room] : U ≤ (d:ℝ)) h₀ h₁ ?_ ?_
  · refine ⟨rfl,rfl,fun j => (hb.speed j).trans (ha.speed j).symm,ha.height,fun j hj => ?_⟩
    refine ((hb.bound j hj).add (ha.symm.bound j hj)).congr' ?_ .rfl
    exact .of_forall fun _ => sub_add_sub_cancel _ _ _
  exact .of_forall fun x => D.scene_point bg B _ (a,x.2)
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.IndividualInput
section -- module Hilbert16.Flags.IndividualReading
noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B A U p : ℝ} {drift : Option ℝ} (T : L.Moving m A B U p drift)
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : β × ℂ → Point n (ι→ℂ)}
variable {X Y' : β × ℂ → Y}
public def AgreesAt (i : Fin (n+1)) (X Y' : β × ℂ → Y) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in T.points 0 (T.active i δ),
    (fun z => X (x.1,z)) =ᶠ[𝓝 x.2] (fun z => Y' (x.1,z))
variable {T}
theorem AgreesAt.each (h : T.AgreesAt i X Y') : ∀ᶠ a in m,(T.D a).moving.AgreesAt i (restrictAt a X) (restrictAt a Y') := by
  obtain ⟨δ,hd,h⟩ := ((TestPath.small_parameters one_pos).and h).exists
  filter_upwards [T.individual h] with a ha
  filter_upwards [TestPath.small_parameters hd.1] with ε he
  exact ha.filter_mono ((T.D a).moving.active_mono i 0 ⟨he.1,he.2.trans hd.2⟩ hd he.2)
variable [m.NeBot]
lemma AgreesAt.joint (h : T.AgreesAt i X Y') {j : Fin (n+1)} (hj : i = j ∨ i = prev j)
    {s : Filter (β × ℂ)} (hs : s = T.narrow j 0 ∨ s = T.flank j 0) : X =ᶠ[s] Y' := by
  obtain ⟨δ,hd,h⟩ := ((TestPath.small_parameters one_pos).and h).exists
  have hh : s ≤ T.points 0 (T.active i δ) := by
    rcases hs with rfl|rfl <;> rcases hj with rfl|rfl
    · exact fun _ he => (T.collar_active _ 0 hd).mono (fun _ ha => ha he)
    · exact T.narrow_child _ 0 hd
    · exact T.flank_active _ 0 hd
    exact T.flank_child_active _ 0 hd
  exact (h.filter_mono hh).mono fun _ hz => hz.eq_of_nhds
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.IndividualReading
section -- module Hilbert16.Flags.IndividualSurvey
noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B A U p : ℝ} {drift : Option ℝ} (T : L.Moving m A B U p drift)
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : β × ℂ → Point n (ι→ℂ)}
variable [l.NeBot] {M : ℝ} {y : ι→ℝ}
  (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ U)
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n (ι→ℂ))
  (Q : L.Register bg y)
public def Registered [m.NeBot] (hv : ∀ i,T.MasterTrial y bg i (X (i.val+1))) (hw : T.Similar W) :=
  (∀ i,(hv i).sight hc hA hp ∈ Q.active i) ∧ (∀ i,hw.joint X i ∈ Q.edge i.val)
public def FixedAcceptance (a : β) :=
  ∀ (hv : ∀ i,(T.D a).moving.MasterTrial y bg i (restrictAt a (X (i.val+1))))
    (hw : (T.D a).moving.Similar (fun i => restrictAt a (W i))),
    (T.D a).moving.Registered hc hA hp (fun i => restrictAt a (W i)) (fun j => restrictAt a (X j)) Q hv hw
variable {T W X Q}
theorem visit_each (hr : ∀ i,T.Restores bg i (X (i.val+1)))
    (ht : ∀ i,∀ᶠ a in m,(T.D a).moving.Tracks i (restrictAt a (X (i.val+1))))
    (hv : ∀ i,∀ᶠ a in m,(T.D a).moving.MasterTrial y bg i (restrictAt a (X (i.val+1))))
    (hw : ∀ᶠ a in m,(T.D a).moving.Similar (fun i => restrictAt a (W i)))
    (hq : ∀ᶠ a in m,T.FixedAcceptance hc hA hp W X Q a)
    {J : Set (ι→ℂ)} (he : ∃ K ⊆ J,T.Endpoints X K) : T.TravelsIndividually W X Q.panel J := by
  obtain ⟨K,hK,hc',he⟩ := he
  filter_upwards [eventually_all.mpr fun i => (hr i).each,eventually_all.mpr ht,eventually_all.mpr hv,hw,hq,T.each he]
    with a hr ht hv hw hq he
  obtain ⟨hs,hj⟩ := hq hv hw
  refine ⟨0,?_⟩
  rw [delay_zero]
  exact visit hc hA hp Q hw ⟨K,hK,hc',he⟩ hr ht hv hs hj
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.IndividualSurvey
section -- module Hilbert16.Flags.IndividualTrack
noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B A U p : ℝ} {drift : Option ℝ} (T : L.Moving m A B U p drift)
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : β × ℂ → Point n (ι→ℂ)}
open Expansion
public def RapidTrack (i : Fin (n+1)) (g : β × ℂ → Point n (ι→ℂ)) :=
  ∀ j ≤ i, Decays (T.points 0 (T.zone i)) (T.re i) (coord j ∘ g - T.Z j)
variable {T}
omit [Fintype ι] in
theorem RapidTrack.each (h : T.RapidTrack i g) : ∀ᶠ a in m,(T.D a).moving.Tracks i (restrictAt a g) := by
  refine eventually_all.mpr fun j => ?_
  by_cases hj : j ≤ i
  swap
  · exact .of_forall fun _ ha => (hj ha).elim
  obtain ⟨r,hr,C,hC⟩ := h j hj
  filter_upwards [T.each hC] with a ha _
  have h : Decays ((T.D a).moving.points 0 ((T.D a).moving.zone i)) ((T.D a).moving.re i)
      (coord j ∘ restrictAt a g - (T.D a).moving.Z j) := ⟨r,hr,C,ha⟩
  exact h.tendsto ((T.D a).moving.re_large i 0)
end Hilbert16.Flags.Layout.Moving
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
include h hR H hu G
theorem Bounds.rapid : T.RapidTrack i (D.actual bg ε ((Fin.val i+1))) := by
  intro j hj
  by_cases hi : i=0
  · have hf : ¬L.dep j := by simpa [le_antisymm (hj.trans_eq hi) (Fin.zero_le _)] using L.zero_free
    refine ⟨1,one_pos,0,?_⟩
    filter_upwards [h.origin.coordinate j] with x hx
    rw [Pi.sub_apply,←hx,←channel_reads (i:=i) (T:=T)]
    change ‖Complex.exp (L.path (D.a x.1) (((fun ε t => background bg ((D.shift bg) ε t))) ε ((Fin.val i+1)) x.1) j x.2) - Complex.exp (L.path (D.a x.1) (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x.1) j x.2)‖ ≤ _
    rw [L.free_path_independent _ _ (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x.1) _ hf,sub_self,norm_zero]
    positivity
  have ht := ((G.tracks h hR H hu i le_rfl).norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1))
  obtain ⟨hh,hx⟩ := G.gap i hi
  obtain ⟨r,hr,N,hN⟩ := hh.lower hx hj
  refine ⟨r,hr,N+r,?_⟩
  filter_upwards [h.origin.coordinate j,ht,hN.filter_mono (G.zone h hR)] with x hz ht hh
  have he (v) : ((D.stage bg B) ε v).point x = D.actual bg ε v x := D.scene_point bg B _ x
  have hv : T.re i x - 1 ≤ height i ((D.actual bg ε ((Fin.val i+1))) x) := by
    have he := (neg_le_of_abs_le ((abs_re_le_norm _).trans ht))
    change -1 ≤ height i ((D.actual bg ε ((Fin.val i+1))) x) - T.re i x at he
    linarith
  change ‖((D.actual bg ε ((Fin.val i+1))) x).1 j - T.Z j x‖ ≤ _
  rw [←hz,norm_sub_rev]
  change ‖(((D.stage bg B) ε 0).point x).1 j - ((D.actual bg ε ((Fin.val i+1))) x).1 j‖ ≤ _
  change ‖(((D.stage bg B) ε 0).point x).1 j - (((D.stage bg B) ε ((Fin.val i+1))).point x).1 j‖ ≤ Real.exp (N-r*height i (((D.stage bg B) ε ((Fin.val i+1))).point x)) at hh
  rw [he ((Fin.val i+1))] at hh
  exact hh.trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hv hr.le]))
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.IndividualTrack
section -- module Hilbert16.Flags.IndividualProfile
noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B A U p : ℝ} {drift : Option ℝ} (T : L.Moving m A B U p drift)
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : β × ℂ → Point n (ι→ℂ)}
variable {y : ι→ℝ}
public structure ProfileTest (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι→ℝ)
    (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n (ι→ℂ))
    (R : Fin (n+1) → β × ℂ → Point n (ι→ℂ)) : Prop where
  trial : ∀ i,T.MasterTrial y bg i (X (i.val+1))
  track : ∀ i,T.Tracks i (X (i.val+1))
  restore : ∀ i,T.Restores bg i (X (i.val+1))
  read : ∀ i,T.AgreesAt i (X (i.val+1)) (R i)
  weight : T.Weights W
  side : T.SidePhase W
  similar : T.Similar W
end Hilbert16.Flags.Layout.Moving
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
variable (hU : 2 ≤ U) (K : D.Charges bg A B p ε)
variable (base : β × ℂ → Point n (ι→ℂ))
variable (he : D.Held bg A B p ε d) (hr : D.Reaches bg y d)
variable {J : Set (ι→ℂ)} (Q : L.Register bg y)
open Moving
public def OnPath (a : β) := (T.D a).moving.ProfileTest bg y (fun j => restrictAt a (((D.phase bg ε)) j))
    (fun j => restrictAt a ((D.route bg ε base) j)) (fun j => restrictAt a (D.raw bg j))
include h hR H hu G K
theorem Bounds.profile : T.ProfileTest bg y ((D.phase bg ε)) (D.route bg ε base) (D.raw bg) := by
  obtain ⟨hw,hp,hs⟩ := G.phases h hR H hu K
  exact ⟨fun _ => G.trial h hR H hu,fun _ => G.tracks h hR H hu,fun _ => G.restores h hR H K,
    fun _ => G.reading h hR H,hw,hp,hs⟩
include he hr
theorem Bounds.profiles : ∀ᶠ a in m,OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base a := by
  have hb := G.profile h hR H hu K base
  filter_upwards [eventually_all.mpr (fun i => G.individual_trial (i:=i) h hR H hu he hr),
    eventually_all.mpr (fun i => (G.rapid (i:=i) h hR H hu).each),eventually_all.mpr (fun i => (hb.restore i).each),
    eventually_all.mpr (fun i => (hb.read i).each)] with a hv ht hs h₀
  refine ⟨hv,ht,hs,h₀,?_,Moving.Tracks.sidePhase ht,comparable ht⟩
  exact Moving.Restores.weights hs ht hv H.context (H.fixed.pos.trans_le H.ample)
include hU
theorem Bounds.individual_visits (hj : J ∈ 𝓝 (lift y)) (hb : Tendsto (Prod.snd ∘ base) (late m B) (𝓝 (lift y)))
    (hQ : ∀ᶠ a in m,T.FixedAcceptance H.context H.ample hU ((D.phase bg ε)) (D.route bg ε base) Q a) : T.TravelsIndividually ((D.phase bg ε)) (D.route bg ε base) Q.panel J := by
  have hp := G.profiles h hR H hu K base he hr
  exact visit_each (X:=(D.route bg ε base)) H.context H.ample hU (fun _ => G.restores h hR H K)
    (fun i => hp.mono fun _ ha => ha.track i) (fun i => hp.mono fun _ ha => ha.trial i)
    (hp.mono fun _ ha => ha.similar) hQ (h.endpoints hR base hj hb)
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.IndividualProfile
section -- module Hilbert16.Flags.FibrePath
noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β γ ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {e : Filter γ}
  {f : Frame α} {n : ℕ} {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ}
  (T : L.Moving (m ×ˢ e) A B U p drift)
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : (β × γ) × ℂ → Point n (ι→ℂ)}
lemma growth_batch {H : γ → ℝ → ℝ} (h : ∀ x u,-B ≤ u → PointRate (H x) u)
    {v : γ × ℝ → ℝ} (hv : Tendsto v (SProd.sprod e (atTop : Filter ℝ)) atTop) : Tendsto (fun x => H x.1 (v x)) (SProd.sprod e (atTop : Filter ℝ)) atTop := by
  refine tendsto_atTop.mpr fun C => ?_
  filter_upwards [hv.eventually_ge_atTop (max (-B) (2*C-B))] with x hu
  obtain ⟨hu,hu'⟩ := max_le_iff.mp hu
  have ha := (h x.1 (-B) le_rfl).large
  have he := PointRate.exp_growth (h x.1) le_rfl hu
  have hh := Real.add_one_le_exp ((v x-(-B))/2)
  nlinarith [Real.exp_pos ((v x-(-B))/2)]
public def fibre (a : β) : L.Moving (SProd.sprod e (atTop : Filter ℝ)) A B U p drift where
  a x := T.a (a,x.1)
  b x := T.b (a,x.1)
  D x := T.D (a,x.1)
  M := T.M
  N := T.N
  common x := T.common (a,x.1)
  d x := max (T.d (a,x.1)) x.2
  start x := (T.start (a,x.1)).trans_le (le_max_left _ _)
  large i := growth_batch (fun x => (T.D (a,x)).rates i) (tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_snd)
  gaps i j hj := growth_batch (fun x => (T.D (a,x)).gaps i j hj) (tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_snd)
public def focus (a : β) (g : (β × γ) × ℂ→Y) (x : (γ × ℝ) × ℂ) := g ((a,x.1.1),x.2)
lemma outer {P : β × γ→Prop} (h : ∀ᶠ x in m ×ˢ e,P x) :
    ∀ᶠ a in m,∀ᶠ t in (SProd.sprod e (atTop : Filter ℝ)),P (a,t.1) := by
  obtain ⟨S,hS,R,hR,hh⟩ := mem_prod_iff.mp h
  filter_upwards [hS] with a ha
  filter_upwards [tendsto_fst.eventually hR] with t ht
  exact hh ⟨ha,ht⟩
lemma slicing {k : ℕ} {O : β × γ→Set ℂ} {P : (β × γ) × ℂ→Prop}
    (h : ∀ᶠ x in T.points k O,P x) :
    ∀ᶠ a in m,∀ᶠ x in (T.fibre a).points k (fun t => O (a,t.1)),P ((a,x.1.1),x.2) := by
  filter_upwards [outer (T.every.mp h)] with a ha
  refine (T.fibre a).every.mpr ?_
  filter_upwards [ha] with x hx z hz hv
  exact hx z hz ((add_le_add_left (le_max_left _ _) _).trans hv)
lemma fibre_each {P : (β × γ) × ℂ → Prop} (h : ∀ᶠ x in T.points 0 (T.zone i),P x) :
    ∀ᶠ a in m, ∀ᶠ x in (T.fibre a).points 0 ((T.fibre a).zone i),P ((a,x.1.1),x.2) :=
  T.slicing (O := T.zone i) h
lemma fibre_onward [e.NeBot] (a : β) (i : Fin (n+1)) :
    Tendsto Prod.snd ((T.fibre a).points 0 ((T.fibre a).zone i)) Deck.onward := by
  let T' := T.fibre a
  let s := T'.points 0 (T'.zone i)
  have hv : Tendsto (fun x : (γ × ℝ) × ℂ => x.2.re) s atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_snd.comp (T'.anchor 0 (T'.zone i)))
    filter_upwards [T'.here 0 (T'.zone i)] with x hx
    exact ((le_max_right _ _).trans (T'.stage_start _ _)).trans hx.2
  have hu : Tendsto (fun x : (γ × ℝ) × ℂ => L.rate (T'.a x.1) (T'.b x.1) 0 x.2.re) s atTop := by
    refine tendsto_atTop_mono' _ ?_ ((T'.val_large 0 0 (T'.zone i)).atTop_div_const two_pos)
    filter_upwards [T'.here 0 (T'.zone i)] with x hx
    exact ((T'.D x.1).rates 0 _ ((T'.back _ _).le.trans hx.2)).lower
  refine le_inf (tendsto_comap_iff.mpr hv) (tendsto_comap_iff.mpr ?_)
  refine squeeze_zero_norm' ?_ (hu.const_div_atTop 2)
  filter_upwards [(T'.here 0 (T'.zone 0)).filter_mono (T'.zone_le (Fin.zero_le i) 0),hu.eventually_gt_atTop 0] with x hx hu
  exact (le_div_iff₀ hu).mpr ((T'.D x.1).zone_sector 0 hx.1).2.1
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.FibrePath
section -- module Hilbert16.Flags.FibreField
noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β γ ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {e : Filter γ}
  {f : Frame α} {n : ℕ} {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ}
  (T : L.Moving (m ×ˢ e) A B U p drift)
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : (β × γ) × ℂ → Point n (ι→ℂ)}
open Expansion
variable {T}
lemma Costs.fibre {F : (β × γ) × ℂ → ℂ} (h : T.Costs i 0 (T.zone i) F) :
    ∀ᶠ a in m,(T.fibre a).Costs i 0 ((T.fibre a).zone i) (focus a F) := by
  obtain ⟨δ,hd,r,hr,h⟩ := h
  exact (T.fibre_each h).mono fun _ hv => ⟨δ,hd,r,hr,hv⟩
lemma Restores.fibre (h : T.Restores bg i g) :
    ∀ᶠ a in m,(T.fibre a).Restores bg i (focus a g) := by
  choose C hC using h.bound
  filter_upwards [T.fibre_each h.expression,eventually_all.mpr (fun j => T.fibre_each (h.smooth j)),
    eventually_all.mpr (fun j => T.fibre_each (hC j)),eventually_all.mpr (fun j => (h.defect j).fibre),
    T.fibre_each h.cover] with a he hs hb hc hh
  exact ⟨he,hs,fun j => ⟨C j,hb j⟩,hc,hh⟩
omit [Fintype ι] in
theorem RapidTrack.fibre [e.NeBot] (h : T.RapidTrack i g) : ∀ᶠ a in m,(T.fibre a).Tracks i (focus a g) := by
  refine eventually_all.mpr fun j => ?_
  by_cases hj : j ≤ i
  swap
  · exact .of_forall fun _ ha => (hj ha).elim
  obtain ⟨r,hr,C,hC⟩ := h j hj
  filter_upwards [T.fibre_each hC] with a ha _
  have h : Decays ((T.fibre a).points 0 ((T.fibre a).zone i)) ((T.fibre a).re i)
      (coord j ∘ focus a g - (T.fibre a).Z j) := ⟨r,hr,C,ha⟩
  exact h.tendsto ((T.fibre a).re_large i 0)
variable {X Y' : (β × γ) × ℂ → Y}
theorem AgreesAt.fibre (h : T.AgreesAt i X Y') : ∀ᶠ a in m,(T.fibre a).AgreesAt i (focus a X) (focus a Y') := by
  obtain ⟨δ,hd,h⟩ := ((TestPath.small_parameters one_pos).and h).exists
  filter_upwards [T.slicing h] with a ha
  filter_upwards [TestPath.small_parameters hd.1] with ε he
  exact ha.filter_mono ((T.fibre a).active_mono i 0 ⟨he.1,he.2.trans hd.2⟩ hd he.2)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.FibreField
section -- module Hilbert16.Flags.QuantitativeDisc
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.Moving
open DiscEstimate
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {i : Fin (n+1)} {k : ℕ} {v : ℝ} {F G : β × ℂ → ℂ}
lemma radius_cost {a u : ℝ} (g : Defects.Rate (Ici a)) (hu : a ≤ u) : g.val u ≤ DiscEstimate.cost (g.radius u) := by
  unfold DiscEstimate.cost Defects.Rate.radius
  rw [one_div,div_inv_eq_mul]
  nlinarith [g.large _ hu,penalty_nonneg]
private lemma drop_power {r t V E M : ℝ} {N : ℕ} (hr : 0 < r) (ht : r ≤ t) (hv : t ≤ V)
    (hm : 0 ≤ M) (h : V^(N+1)*M ≤ E) : t^N*M ≤ r⁻¹*E := by
  rw [inv_mul_eq_div,le_div_iff₀ hr]
  calc
    t^N*M*r ≤ t^N*M*t := mul_le_mul_of_nonneg_left ht (mul_nonneg (pow_nonneg (hr.le.trans ht) _) hm)
    _ = t^(N+1)*M := by rw [pow_succ];ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr.le.trans ht) hv _) hm).trans h
theorem CenterExtension.precision [m.NeBot] (h : T.CenterExtension i k v 0 G F) (hv : 0 < v) (N : ℕ) :
    ∀ᶠ x in m,∀ u : ℝ,T.stage (k+1) x ≤ u → AnalyticAt ℂ (sectionAt x G) (u:ℂ) →
      TinyJet (sectionAt x G) N (T.val 0 (x,u))⁻¹ (u:ℂ) := by
  filter_upwards [T.every.mp (h.damping hv (N+1) one_pos),T.every.mp h.germ] with x hd hg u hu ha
  let D := T.D x
  let g := D.logRate 0
  let r := g.radius u
  have hh : T.stage k x+1 ≤ u := by rw [T.shift] at hu;linarith
  have h₀ : T.stage k x ≤ u := by linarith
  have hp : -B ≤ u := (T.back k x).le.trans h₀
  have hc : (u:ℂ) ∈ D.core i 1 :=
    (D.core_iff ⟨one_pos,le_rfl⟩).mpr ⟨D.ray_sector i hp,D.ray_margin i hp⟩
  have hs := hg _ hc h₀
  have hf := ha.congr hs.symm
  let a := g.val u
  have he : 0 < a := g.pos hp
  have hw (w : ℂ) (hw : w ∈ closedBall (u:ℂ) r) :
      ContDiffAt ℝ 1 (sectionAt x F) w ∧ (DiscEstimate.cost r)^N * ‖F (x,w)‖ ≤ a⁻¹ ∧
      (DiscEstimate.cost r)^N * ‖delta F (x,w)‖ ≤ a⁻¹*|w.im|^N := by
    have hw' : |w.im| ≤ 1 := by
      have hb := (Complex.abs_im_le_norm (w-(u:ℂ))).trans (show ‖w-(u:ℂ)‖ ≤ r by simpa [dist_eq_norm] using hw)
      simpa using hb.trans (g.radius_one hp)
    obtain ⟨ht,hw,hb⟩ := D.divided_disc (T.back k x).le hh hw
    obtain ⟨hF,hG,hΔ⟩ := hd w hw ht
    have hcost : a ≤ DiscEstimate.cost r := radius_cost g hp
    refine ⟨hF,?_,drop_power he hcost hb (norm_nonneg _) ?_⟩
    · simpa only [mul_one] using drop_power he hcost hb (norm_nonneg _) hG
    exact hΔ.trans (by rw [one_mul,pow_succ];exact mul_le_of_le_one_right (by positivity) hw')
  refine TinyJet.congr (g:=sectionAt x F) ?_ hs hs.eq_of_nhds
  exact tiny_disc (g.radius_pos hp) (g.radius_one hp) (inv_nonneg.mpr he.le) hf hw
      (hw _ (mem_closedBall_self (g.radius_pos hp).le)).2.1
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.QuantitativeDisc
section -- module Hilbert16.Flags.Spans.Base
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {b : q ≤ n+1} {hq : q+1 ≤ n+1}
variable {T} [m.NeBot]
lemma Regular.damp_base (h : T.Regular 0 k (T.zone 0) G)
    (hc : ∀ᶠ η in 𝓝[>] 0,Decays (T.points k (T.collar 0 η)) (T.V 0) G) (hd : δ ∈ Ioc (0:ℝ) 1) :
    ∃ v > 0,Tendsto (weight (T.Z 0) v * G) (T.points (k+1) (T.core 0 δ)) (𝓝 0) := by
  obtain ⟨η,he,hs,r,hr,K,hK⟩ := ((TestPath.small_parameters hd.1).and
    ((TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)).and hc)).exists
  have hη : η ∈ Ioc (0:ℝ) 1 := ⟨he.1,he.2.trans hd.2⟩
  let H := weight (T.Z 0) (r/2)
  have ha : T.Regular 0 k (T.zone 0) H := by
    refine .of_hol (.of_forall fun x => ?_) ((T.weight_growth k 0 (r/2)).restrict (T.sectors k 0))
    exact (analyticAt_const.mul (T.primary_hol x)).cexp
  have hb : Decays (T.points k (T.collar 0 η)) (T.V 0) (H*G) := by
    refine ⟨r/2,half_pos hr,K,?_⟩
    filter_upwards [hK,T.collar_size 0 k η] with x hx hv
    have hu : (T.Z 0 x).re ≤ T.V 0 x := hv.2.2.trans (mul_le_of_le_one_left hv.1 (by linarith [hs.2]))
    rw [Pi.mul_apply,norm_mul,show ‖H x‖ = Real.exp (r/2*(T.Z 0 x).re) from norm_weight ..]
    refine (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hu hr.le]
  have hh (σ : ℝ) : Tendsto (H*G) (T.half k (T.edge 0 η) 0 σ) (𝓝 0) :=
    (hb.tendsto (T.v_large 0 k _)).mono_left (inf_le_left.trans (T.edge_collar _ _ hη))
  have hu := ((ha.mul h).restrict (T.core_zone _ _ hη)).estimate.limit hη (hh 1) (hh (-1))
  exact ⟨r/2,half_pos hr,hu.2.mono_left (cores_le hη hd he.2)⟩
lemma Regular.base_extension (h : T.Regular 0 k (T.zone 0) G)
    (hc : ∀ᶠ η in 𝓝[>] 0,Decays (T.points k (T.collar 0 η)) (T.V 0) G) (ht : T.ThinDefect k (T.zone 0) G) :
    ∃ v > 0,T.CenterExtension 0 (k+1) v 0 G G := by
  obtain ⟨v,hv,hc⟩ := h.damp_base hc ⟨one_pos,le_rfl⟩
  exact ⟨v,hv,h.restrict (T.later (Nat.le_succ _)),ht.restrict (T.later (Nat.le_succ _)),hc,.of_forall fun _ => .rfl⟩
lemma Regular.base_trace (h : T.Regular 0 k (T.zone 0) G)
    (hc : ∀ᶠ η in 𝓝[>] 0,Decays (T.points k (T.collar 0 η)) (T.V 0) G) (ht : T.ThinDefect k (T.zone 0) G)
    (hf : Decays (T.flank 0 k) (T.re 0) G) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points (k+2) (T.zone 0),Traced G N ε x := by
  have hd : ∀ᶠ x in T.points (k+1) (T.zone 0),(T.divisionCost 0 x)^N * ‖G x‖ ≤ ε/2 := by
    refine T.flank_join (division_decay (T.flank_le _ _) (decay_flank_later hf (by omega)) N (half_pos he)) (fun δ hδ => ?_)
    obtain ⟨v,hv,hn⟩ := h.damp_base hc hδ
    refine division_decay (T.core_zone _ _ hδ) ⟨v,hv,0,?_⟩ N (half_pos he)
    filter_upwards [hn.norm.eventually_le_const (by simp : ‖(0:ℂ)‖<1)] with x hx
    rw [zero_sub,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
    simpa only [Pi.mul_apply,norm_mul,norm_weight,re] using hx
  obtain ⟨v,hv,hF⟩ := h.base_extension hc ht
  filter_upwards [hF.exterior hv N he,hd.filter_mono (T.later (Nat.le_succ _))] with x hF hd
  exact hF hd (by rw [sub_self,norm_zero];positivity)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Spans.Base
section -- module Hilbert16.Flags.Spans.Edge
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {b : q ≤ n+1} {hq : q+1 ≤ n+1}
public def EdgeDecay (k : ℕ) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | q+1,D,h => Decays (T.flank (top h) k) (fun x => (W (top h) x).re)
      (Tree.crossingError (X (q+1)) (X q) (W (top h)) D 0) ∧ EdgeDecay k (D.next 0) ((Nat.le_succ _).trans h)
public def CloseSides (k : ℕ) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | q+1,D,h => Decays (T.flank (top h) k) (T.re (top h)) (D.root ∘ X (q+1) - (D.next 0).root ∘ X q) ∧
      CloseSides k (D.next 0) ((Nat.le_succ _).trans h)
variable {T W X}
lemma EdgeDecay.later (h : T.EdgeDecay W X k D b) (hk : k ≤ d) : T.EdgeDecay W X d D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    obtain ⟨r,hr,C,hC⟩ := h.1
    exact ⟨⟨r,hr,C,hC.filter_mono (T.flank_later _ hk)⟩,ih h.2⟩
lemma CloseSides.later (h : T.CloseSides X k D b) (hk : k ≤ d) : T.CloseSides X d D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    obtain ⟨r,hr,C,hC⟩ := h.1
    exact ⟨⟨r,hr,C,hC.filter_mono (T.flank_later _ hk)⟩,ih h.2⟩
lemma SidePhase.return_decay (h : T.SidePhase W) (he : Decays (T.flank i k) (fun x => (W i x).re) F) :
    Decays (T.flank i k) (T.re i) F := by
  obtain ⟨C,hC⟩ := h i
  obtain ⟨t,ht,K,hK⟩ := he
  refine ⟨t,ht,K+t*C,?_⟩
  filter_upwards [hC.filter_mono (T.flank_later i (Nat.zero_le k)),hK] with x hx he
  have hu := (Complex.abs_re_le_norm _).trans hx
  change |T.re i x-(W i x).re| ≤ C at hu
  exact he.trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (le_of_abs_le hu) ht.le]))
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
theorem Excluded.closeSides (h : T.Excluded W X k D b) (hp : T.SidePhase W)
    (he : T.EdgeDecay W X k D b) (hl : D.Legal J) : T.CloseSides X k D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_, ih h.2 he.2 (hl.unroll.2 0)⟩
    let i := top b
    let I := (D.support.cut 0).filter (fun t => t < 0)
    have hh : ∀ t ∈ I,Decays (T.flank i k) (fun x => (W i x).re) (Tree.crossingTerm (X q) (W i) D t) := by
      intro t ht
      obtain ⟨ht,hu⟩ := Finset.mem_filter.mp ht
      exact ⟨1,one_pos,h.1 t (Support.mem_cut.mp ht).1 hu 1⟩
    have hz := (hp.large i k).eventually_ge_atTop 0
    have h₂ : Decays (T.flank i k) (fun x => (W i x).re)
        (Tree.crossingError (X (q+1)) (X q) (W i) D.trim 0) := by
      rw [Tree.crossingError_trim]
      exact he.1.add (Decays.sum hh hz) hz
    rw [cut_at_origin hl.trim (fun _ hx => hx.2),Tree.trim_root,Tree.trim_center,Tree.trim_root] at h₂
    exact hp.return_decay h₂
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Spans.Edge
section -- module Hilbert16.Flags.Spans.Line
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {b : q ≤ n+1} {hq : q+1 ≤ n+1}
variable (R : β → TestPath.Bands (J → ℂ)) (P : β × ℂ → ℂ)
public inductive ZeroLine : Fin (n+1) → List ℝ → ℕ → Prop
  | base (w : List ℝ) (I : Finset ℝ) (cut : T.Cut W R 0 w 0 I)
      (side : Decays (T.flank 0 0) (T.re 0) (raw R w-Moving.child R w 0))
      (pilot : child R w 0 =ᶠ[T.points 0 (T.zone 0)] P) : ZeroLine 0 w (3*I.card+1)
  | step (i : Fin (n+1)) (w : List ℝ) (I : Finset ℝ) (hi : i ≠ 0) (cut : T.Cut W R i w 0 I)
      (side : Decays (T.flank i 0) (T.re i) (raw R w-Moving.child R w 0))
      (d) (tail : ZeroLine (prev i) (w ++ [0]) d) : ZeroLine i w (3*I.card+1+d)
variable {T R P W X} [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma Reads.zeroLine {D : Tree n Y (q+1)}
    (hm : Reads X R w D) (hl : D.Legal J) (hf : T.Travel W X D hq) (hc : D.Cleared J 0)
    (hs : T.CloseSides X 0 D hq) (hk : K ⊆ J) (ho : T.Endpoints X K) (hw : T.Similar W) :
    ∃ d ≤ D.trimCost,T.ZeroLine W R (fun x => D.centerValue (X 0 x).2) (top hq) w d := by
  induction q using Nat.strong_induction_on generalizing w with
  | h q ih =>
    cases D with
    | step V S H =>
      let I := Tree.budget S 0
      have ht := hm.cut hl hf hk ho hw (t := 0) (fun _ ht => hc.below ht)
      have he : Decays (T.flank (top hq) 0) (T.re (top hq)) (raw R w-Moving.child R w 0) := by
        rw [hm.root,hm.child]
        exact hs.1
      cases q with
      | zero =>
        refine ⟨3*I.card+1,?_,ZeroLine.base w I ht he ?_⟩
        · change 3*I.card+1 ≤ 3*I.card+3+(H 0).trimCost
          omega
        rw [hm.child]
        obtain ⟨_,hu⟩ := hc.next.first
        filter_upwards [ho.mem] with x hx
        change (H 0).root (X 0 x) = (H 0).centerValue (X 0 x).2
        rw [Tree.center_array]
        exact hu.terminal.1 (X 0 x) (hk hx)
      | succ q =>
        have hi : top hq ≠ 0 := by intro e; have h := congrArg Fin.val e; simp [top] at h
        obtain ⟨d,hd,hh⟩ := ih q (Nat.lt_succ_self q) (hm.next 0) (hl.2 0) (hf.2.1 0) hc.next hs.2
        refine ⟨3*I.card+1+d,?_,ZeroLine.step _ w I hi ht he d hh⟩
        change 3*I.card+1+d ≤ 3*I.card+3+(H 0).trimCost
        omega
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Spans.Line
section -- module Hilbert16.Flags.Spans.Pilot
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {b : q ≤ n+1} {hq : q+1 ≤ n+1}
open DiscEstimate Metric CauchyGreen
public def Pilot (G : β × ℂ → ℂ) (c : ℂ) :=
  ∃ r ∈ Ioc (0:ℝ) 1,∀ ε > 0,∀ᶠ x in T.points 0 (T.zone 0),
    ∀ w ∈ closedBall (x.2.re:ℂ) r,AnalyticAt ℂ (sectionAt x.1 G) w ∧ ‖G (x.1,w)-c‖ ≤ ε
lemma place_ball {r : ℝ} (hr : 0 < r) : ∀ᶠ x in T.points 0 (T.zone 0),x.2 ∈ closedBall (x.2.re:ℂ) r := by
  filter_upwards [T.narrow_strip hr 0 0] with x hx
  rwa [mem_closedBall,dist_eq_norm,vertical_norm]
variable {T} {c : ℂ}
lemma Pilot.regular (h : T.Pilot G c) : T.Regular 0 0 (T.zone 0) (-G) := by
  obtain ⟨r,hr,hd⟩ := h
  have hg : ∀ᶠ x in T.points 0 (T.zone 0),AnalyticAt ℂ (sectionAt x.1 (-G)) x.2 ∧
      ‖(-G) x‖ ≤ 1+‖c‖ := by
    filter_upwards [hd 1 one_pos,T.place_ball hr.1] with x hd hx
    obtain ⟨ha,hb⟩ := hd _ hx
    refine ⟨ha.neg,?_⟩
    rw [Pi.neg_apply,norm_neg]
    linarith [norm_sub_norm_le (G x) c]
  exact .of_hol (hg.mono fun _ h => h.1) (.bounded (hg.mono fun _ h => h.2))
lemma Pilot.tiny (h : T.Pilot G c) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points 0 (T.zone 0),AnalyticAt ℂ (sectionAt x.1 G) (x.2.re:ℂ) ∧
      TinyJet (sectionAt x.1 (G - fun _ => c)) N ε x.2 := by
  obtain ⟨r,hr,hd⟩ := h
  have hb := pow_pos (zero_lt_one.trans_le (cost_one hr.1 hr.2)) N
  filter_upwards [hd _ (div_pos he hb),T.place_ball hr.1] with x hd hx
  have ha := (hd _ (mem_closedBall_self hr.1.le)).1
  refine ⟨ha,tiny_disc hr.1 hr.2 he.le (ha.sub analyticAt_const) ?_ ((le_div_iff₀' hb).mp (hd _ hx).2)⟩
  intro w hw
  have ht : AnalyticAt ℂ (sectionAt x.1 (G - fun _ => c)) w := (hd w hw).1.sub analyticAt_const
  refine ⟨ht.restrictScalars.contDiffAt,(le_div_iff₀' hb).mp (hd w hw).2,?_⟩
  rw [dbar_eq_zero ht.differentiableAt,norm_zero,mul_zero]
  positivity
lemma Pilot.subtract [m.NeBot] (h : T.Pilot F c) (hg : T.Regular 0 k (T.zone 0) G)
    (ht : T.ThinDefect k (T.zone 0) G) :
    T.Regular 0 k (T.zone 0) (G-F) ∧ T.ThinDefect k (T.zone 0) (G-F) := by
  have hl := T.later (O:=T.zone 0) (Nat.zero_le k)
  rw [sub_eq_add_neg]
  refine ⟨hg.add (h.regular.restrict hl) ((T.re_large _ _).eventually_ge_atTop 0),fun N => ?_⟩
  obtain ⟨r,hr,hd⟩ := h
  filter_upwards [hg.smooth,ht N,(hd 1 one_pos).filter_mono hl,(T.place_ball hr.1).filter_mono hl] with x hg ht hd hx
  have ha := (hd _ hx).1.neg.differentiableAt
  change ‖dbar (fun v => sectionAt x.1 G v + (-sectionAt x.1 F) v) x.2‖ ≤ _
  rw [dbar_add (hg.differentiableAt one_ne_zero) (ha.restrictScalars ℝ),dbar_eq_zero ha,add_zero]
  exact ht
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Spans.Pilot
section -- module Hilbert16.Flags.Spans.Follow
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {b : q ≤ n+1} {hq : q+1 ≤ n+1}
variable {T W} {P : β × ℂ → ℂ} {c : ℂ}
lemma decay_same {g : Filter (β × ℂ)} {v : β × ℂ → ℝ} (h : Decays g v G)
    (he : G =ᶠ[g] F) : Decays g v F := by
  obtain ⟨d,hd,C,hC⟩ := h
  exact ⟨d,hd,C,(hC.and he).mono fun _ hx => hx.2 ▸ hx.1⟩
lemma Shadows.at_flank (hh : T.Shadows k i G F) : G =ᶠ[T.flank i k] F := by
  obtain ⟨δ,hδ,h⟩ := (tiny.and hh).exists
  exact h.filter_mono (T.flank_active _ _ hδ)
lemma ZeroLine.decay (hu : T.ZeroLine W R P i w d) (hs : T.Shadows k i G (raw R w)) :
    Decays (T.flank i k) (T.re i) (G-child R w 0) := by
  have hh : Decays (T.flank i 0) (T.re i) (raw R w-child R w 0) := by cases hu <;> assumption
  exact decay_same (decay_flank_later hh (Nat.zero_le _)) (hs.at_flank.symm.sub .rfl)
variable [m.NeBot] (hw : T.Weights W) (he : T.Selections W R)
include hw he
lemma Passable.follow_zero (hb : T.Passable R i k w G) (hi : i ≠ 0) (ha : T.Cut W R i w 0 I) :
    ∀ᶠ ε in 𝓝[>] 0,T.Passable R (prev i) (k+3*I.card+1) (w ++ [0]) (T.patch i ε G (child R w 0)) := by
  have hp := hb.follow_weight hi ha he hw
  have hz : weight (W i) 0 = 1 := by ext x;simp [weight]
  rwa [hz,one_mul] at hp
lemma Passable.base_collar (hb : T.Passable R 0 k w G) (ha : T.Cut W R 0 w 0 I)
    (hp : child R w 0 =ᶠ[T.points 0 (T.zone 0)] P) :
    ∀ᶠ ε in 𝓝[>] 0,Decays (T.points (k+3*I.card) (T.collar 0 ε)) (T.V 0) (G-P) := by
  have hh := (hb.later (Nat.le_add_right k _)).weight_pass (hb.isolate_weight ha he hw)
  have hz : weight (W 0) 0 = 1 := by ext x;simp [weight]
  rw [hz,one_mul] at hh
  filter_upwards [hh,tiny] with ε hh hv
  exact decay_same hh (EventuallyEq.rfl.sub
    (hp.filter_mono ((T.collar_zone 0 _ hv).trans (T.later (Nat.zero_le _)))))
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Spans.Follow
section -- module Hilbert16.Flags.Spans.Extension
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {b : q ≤ n+1} {hq : q+1 ≤ n+1}
variable {T W} {P : β × ℂ → ℂ} {c : ℂ} [m.NeBot]
  (hw : T.Weights W) (he : T.Selections W R) (hP : T.Pilot P c)
include hw he hP
theorem ZeroLine.extend (hl : T.ZeroLine W R P i w d)
    (hg : T.Passable R i k w G) (hd : T.ThinDefect k (T.zone i) G) :
    ∃ (F : β × ℂ → ℂ) (v : ℝ),0 < v ∧ T.CenterExtension i (k+d) v 0 (G-P) (F-P) := by
  induction hl generalizing k G with
  | base w I hb hs hpilot =>
    obtain ⟨hr,ht⟩ := hP.subtract hg.regular hd
    have hc := hg.base_collar hw he hb hpilot
    have hz : k ≤ k+3*I.card := Nat.le_add_right _ _
    obtain ⟨v,hv,h⟩ := (hr.restrict (T.later hz)).base_extension hc (ht.restrict (T.later hz))
    exact ⟨G,v,hv,by rwa [← Nat.add_assoc]⟩
  | step i w I hi hb hs d hh ih =>
    obtain ⟨ε,hε,hg⟩ := ((TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)).and
      (hg.follow_zero hw he hi hb)).exists
    have ht := hd.patch hε hg.regular.costs (by omega)
    obtain ⟨F,v,hv,hF⟩ := ih hg ht
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega]
    refine ⟨F,v,hv,hF.smooth,hF.defect,hF.limit,?_⟩
    filter_upwards [hF.germ.filter_mono (T.inner hi _),T.here _ _] with x hf hx
    exact hf.trans ((T.patch_germ hε ((T.back _ _).trans_le hx.2) hx.1).sub .rfl)
theorem ZeroLine.outer (hl : T.ZeroLine W R P i w d)
    (hg : T.Passable R i k w G) (hd : T.ThinDefect k (T.zone i) G) (hi : i ≠ 0) (hδ : δ ∈ Ioc (0:ℝ) 1) :
    ∃ (F : β × ℂ → ℂ) (v : ℝ),0 < v ∧ T.CenterExtension i (k+d) v 0 (G-P) (F-P) ∧
      F =ᶠ[T.points (k+d) (T.core i δ)] G ∧ F =ᶠ[T.flank i (k+d)] child R w 0 := by
  cases hl with
  | base => exact (hi rfl).elim
  | step i w I hi hb hs d ht =>
    obtain ⟨ε,hε,hg'⟩ := ((TestPath.small_parameters (by linarith [hδ.1] : 0 < δ/4)).and
      (hg.follow_zero hw he hi hb)).exists
    have he' : ε ∈ Ioc (0:ℝ) (1/4) := ⟨hε.1,by linarith [hδ.2,hε.2]⟩
    have hd := hd.patch he' hg'.regular.costs (by omega)
    obtain ⟨F,v,hv,hF⟩ := ht.extend hw he hP hg' hd
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega]
    let j := k+3*I.card+1+d
    have hf : F =ᶠ[T.points j (T.sector i)] T.patch i ε G (child R w 0) :=
      (hF.germ.filter_mono (sector_in_core hi)).mono fun _ h => sub_left_inj.mp h.eq_of_nhds
    refine ⟨F,v,hv,⟨hF.smooth,hF.defect,hF.limit,?_⟩,?_,?_⟩
    · filter_upwards [hF.germ.filter_mono (T.inner hi _),T.here _ _] with x hf hx
      exact hf.trans ((T.patch_germ he' ((T.back _ _).trans_le hx.2) hx.1).sub .rfl)
    · filter_upwards [hf.filter_mono (T.core_sector _ _ hδ),T.here _ _] with x hf hx
      obtain ⟨hu,hm⟩ := ((T.D x.1).core_iff hδ).mp hx.1
      have hB : T.blend i ε x = 1 :=
        ((T.D x.1).blend_one (TestPath.full he') hu ((T.back _ _).trans_le hx.2) (by linarith [hε.2,hδ.1])).eq_of_nhds
      exact hf.trans (T.patch_inner hB)
    exact (hf.filter_mono ((T.flank_le _ _).trans (T.sectors _ _))).trans (T.flank_patch _ _ (TestPath.full he'))
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Spans.Extension
section -- module Hilbert16.Flags.Spans.Whole
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {b : q ≤ n+1} {hq : q+1 ≤ n+1}
open DiscEstimate
variable {T W} {P : β × ℂ → ℂ} {c : ℂ} [m.NeBot]
  (hw : T.Weights W) (he : T.Selections W R) (hP : T.Pilot P c)
include hw he hP
lemma ZeroLine.base_tiny (hl : T.ZeroLine W R P 0 w d)
    (hg : T.Passable R 0 k w G) (hd : T.ThinDefect k (T.zone 0) G)
    (hs : T.Shadows k 0 G (raw R w)) (N : ℕ) (hε : 0 < ε) :
    ∀ᶠ x in T.points (k+d+1) (T.zone 0),Traced (G-P) N ε x := by
  have ha := hl.decay hs
  cases hl with
  | step _ _ _ hi => exact (hi rfl).elim
  | base w I hb hu hpilot =>
    obtain ⟨hr,ht⟩ := hP.subtract hg.regular hd
    have hc := hg.base_collar hw he hb hpilot
    have hz : k ≤ k+3*I.card := Nat.le_add_right _ _
    have hf := decay_same ha (EventuallyEq.rfl.sub
      (hpilot.filter_mono ((T.flank_le _ _).trans (T.later (Nat.zero_le _)))))
    rw [show k+(3*I.card+1)+1=k+3*I.card+2 by omega]
    exact (hr.restrict (T.later hz)).base_trace hc (ht.restrict (T.later hz)) (decay_flank_later hf hz) N hε
theorem ZeroLine.whole (hl : T.ZeroLine W R P i w d)
    (hg : T.Passable R i k w G) (hd : T.ThinDefect k (T.zone i) G)
    (hs : T.Shadows k i G (raw R w)) (N : ℕ) (hε : 0 < ε) :
    ∀ᶠ x in T.points (k+d+1) (T.zone i),Traced (G-P) N ε x := by
  by_cases hi : i = 0
  · subst i
    exact hl.base_tiny hw he hP hg hd hs N hε
  refine T.flank_join ?_ fun δ hδ => ?_
  · obtain ⟨F,v,hv,hF,_,heq⟩ := hl.outer hw he hP hg hd hi ⟨one_pos,le_rfl⟩
    have hG := decay_flank_height (decay_flank_later (hl.decay hs) (show k ≤ k+d+1 by omega)) N (half_pos hε)
    filter_upwards [(hF.higher hv hi N hε).filter_mono (T.flank_le _ _),
      heq.filter_mono (T.flank_later _ (Nat.le_succ _)),hG] with x hF heq hG
    apply hF
    change ‖G x-P x-(F x-P x)‖ ≤ _
    rw [sub_sub_sub_cancel_right,heq]
    exact hG
  obtain ⟨F,v,hv,hF,heq,_⟩ := hl.outer hw he hP hg hd hi hδ
  filter_upwards [(hF.higher hv hi N hε).filter_mono (T.core_zone _ _ hδ),
    heq.filter_mono (T.later (Nat.le_succ _))] with x hF heq
  apply hF
  change ‖G x-P x-(F x-P x)‖ ≤ _
  rw [heq,sub_self,norm_zero]
  positivity
lemma ZeroLine.trace_here (hl : T.ZeroLine W R P i w d)
    (hg : T.Passable R i k w G) (hd : T.ThinDefect k (T.zone i) G)
    (hs : T.Shadows k i G (raw R w)) :
    T.TraceTo (k+d+1) i (G - fun _ => c) (raw R w - fun _ => c) := by
  filter_upwards [hs] with δ hx N ε hε
  have hu := T.active_zone i δ (k+d+1)
  have hv := hu.trans ((T.zone_le (Fin.zero_le i) _).trans (T.later (Nat.zero_le _)))
  filter_upwards [(hl.whole hw he hP hg hd hs N (half_pos hε)).filter_mono hu,
    (hP.tiny N (half_pos hε)).filter_mono hv,hx.filter_mono (T.later (by omega))] with x hu hv hx ha
  have his : sectionAt x.1 (G-P) + sectionAt x.1 (P - fun _ => c) = sectionAt x.1 (G - fun _ => c) :=
    funext fun _ => sub_add_sub_cancel ..
  have ha' : AnalyticAt ℂ (sectionAt x.1 (G-P)) (x.2.re:ℂ) := by
    rw [← his] at ha
    simpa only [add_sub_cancel_right] using ha.sub hv.2.analytic
  have hr := (hu ha').add hv.2
  rw [his,add_halves] at hr
  exact hr.span.congr .rfl (congrArg (· - c) hx)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Spans.Whole
section -- module Hilbert16.Flags.Spans.Trace
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {b : q ≤ n+1} {hq : q+1 ≤ n+1}
variable {T W} {P H₀ : β × ℂ → ℂ} {c : ℂ}
lemma TraceTo.remove_patch (h : T.TraceTo k j (T.patch i ε G H₀ - fun _ => c) F)
    (he : ε ∈ Ioc (0:ℝ) (1/4)) : T.TraceTo k j (G - fun _ => c) F := by
  filter_upwards [h] with δ h N ξ hx
  filter_upwards [h N ξ hx,T.here _ _] with x h hx ha
  let D := T.D x.1
  have hu := (T.back _ _).trans_le hx.2
  have hz : (x.2.re:ℂ) ∈ D.core i 1 :=
    (D.core_iff ⟨one_pos,le_rfl⟩).mpr ⟨D.ray_sector i hu.le,D.ray_margin i hu.le⟩
  have hh : sectionAt x.1 (T.patch i ε G H₀ - fun _ => c) =ᶠ[𝓝 (x.2.re:ℂ)]
      sectionAt x.1 (G - fun _ => c) := (T.patch_germ (x:=(x.1,x.2.re)) he hu hz).sub .rfl
  exact (h (ha.congr hh.symm)).congr hh rfl
variable [m.NeBot] (hw : T.Weights W) (he : T.Selections W R) (hP : T.Pilot P c)
include hw he hP
theorem ZeroLine.trace (hl : T.ZeroLine W R P i w d)
    (hg : T.Passable R i k w G) (hd : T.ThinDefect k (T.zone i) G)
    (hs : T.Shadows k i G (raw R w)) (hj : j ≤ i) :
    T.TraceTo (k+d+1) j (G - fun _ => c) (raw R (w++List.replicate (i.val-j.val) 0) - fun _ => c) := by
  induction hl generalizing k G with
  | base w I hb hv hu =>
    have hj' := le_antisymm hj (Fin.zero_le _)
    subst j
    simpa using (ZeroLine.base w I hb hv hu).trace_here hw he hP hg hd hs
  | step i w I hi hb hv d hu ih =>
    rcases hj.eq_or_lt with rfl|hj
    · simpa using (ZeroLine.step _ _ _ hi hb hv _ hu).trace_here hw he hP hg hd hs
    obtain ⟨δ,hδ,hg⟩ := ((TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)).and
      (hg.follow_zero hw he hi hb)).exists
    have hd := hd.patch hδ hg.regular.costs (by omega)
    have hj' : j ≤ prev i := by change j.val ≤ i.val-1;omega
    have ht := ih hg hd (T.patch_shadow hi hδ) hj'
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega,center_cons hi hj']
    exact ht.remove_patch hδ
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Spans.Trace
section -- module Hilbert16.Flags.Spans.Traversal
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {b : q ≤ n+1} {hq : q+1 ≤ n+1}
open DiscEstimate
public def Spans (k : ℕ) (D : Tree n Y (n+1)) (c : ℂ) : Prop :=
  ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N : ℕ,∀ ε > 0,∀ᶠ x in T.points k (T.active i δ),
    TinySpan (sectionAt x.1 (D.root ∘ X (n+1) - fun _ => c))
      (D.centerRow i (X (i.val+1) x)-c) N ε x.2
variable {T W X} {c : ℂ}
lemma Pilot.delay (h : T.Pilot G c) (d : ℕ) : (T.delay d).Pilot G c := by
  obtain ⟨r,hr,hd⟩ := h
  refine ⟨r,hr,fun e he => ?_⟩
  exact (hd e he).filter_mono (T.delay_le _ _ _)
lemma CloseSides.delay (h : T.CloseSides X k D b) : (T.delay k).CloseSides X 0 D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,ih h.2⟩
    rw [T.delay_flank,add_zero]
    exact h.1
variable {D : Tree n Y (n+1)}
lemma Spans.later (h : T.Spans X k D c) (hk : k ≤ d) : T.Spans X d D c := by
  intro i
  filter_upwards [h i] with δ h N ε he
  exact (h N ε he).filter_mono (T.later hk)
lemma Spans.shift (h : (T.delay k).Spans X d D c) : T.Spans X (k+d) D c := by
  intro i
  filter_upwards [h i] with δ h N ε he
  specialize h N ε he
  rwa [T.delay_points] at h
variable [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma Traversal.spans_of_closeSides (h : T.Traversal W X J D)
    (hc : D.Cleared J 0) (hs : T.CloseSides X 0 D le_rfl)
    (hz : T.Pilot (fun x => D.centerValue (X 0 x).2) c)
    (ha : ∀ᶠ x in T.points 0 (T.zone 0),AnalyticAt ℂ (sectionAt x.1 (D.root ∘ X (n+1))) (x.2.re:ℂ)) :
    T.Spans X (D.trimCost+1) D c := by
  obtain ⟨K,hK,ho⟩ := h.ends
  have hh := reads_journey X J D
  let R := journey X J D
  have hb : T.Passable R (Fin.last n) 0 [] (D.root ∘ X (n+1)) :=
    ⟨by simp,.of_forall fun _ => trivial,h.travel.1.whole,.of_forall fun _ _ _ _ => congrFun hh.root.symm _⟩
  obtain ⟨d,hd,hline⟩ := hh.zeroLine h.legal h.travel hc hs hK ho h.similar
  have ht := hb.regular.costs.thin_defect
  rw [T.annulus_last] at ht
  have hf : T.Shadows 0 (Fin.last n) (D.root ∘ X (n+1)) (raw R []) := by
    rw [hh.root]
    exact .of_forall fun _ => .rfl
  refine Spans.later (k:=d+1) ?_ (by omega)
  intro i
  have hu := hline.trace h.weights h.selections hz hb ht hf (Fin.le_last i)
  rw [zero_add,hh.rows,List.length_replicate] at hu
  have he : n+1-(n-i.val) = i.val+1 := by have := i.isLt;omega
  change T.TraceTo (d+1) i _ (D.centerRow i ∘ X (n+1-(n-i.val)) - fun _ => c) at hu
  rw [he] at hu
  filter_upwards [hu] with δ hu N ε he
  have hv := (T.active_zone i δ (d+1)).trans ((T.zone_le (Fin.zero_le i) _).trans (T.later (Nat.zero_le _)))
  filter_upwards [hu N ε he,ha.filter_mono hv] with x hu ha
  exact hu (ha.sub analyticAt_const)
theorem Traversal.spans (h : T.Traversal W X J D) (hc : D.Cleared J 0)
    (hp : T.SidePhase W) (he : T.EdgeDecay W X 0 D le_rfl)
    (hz : T.Pilot (fun x => D.centerValue (X 0 x).2) c)
    (ha : ∀ᶠ x in T.points 0 (T.zone 0),AnalyticAt ℂ (sectionAt x.1 (D.root ∘ X (n+1))) (x.2.re:ℂ)) :
    T.Spans X (2*D.trimCost+1) D c := by
  have hs := (h.exclude hp hc).closeSides hp (he.later (Nat.zero_le _)) h.legal
  have hu := (h.delay D.trimCost).spans_of_closeSides hc hs.delay (hz.delay D.trimCost)
    (ha.filter_mono (T.delay_le _ _ _))
  rw [two_mul,add_assoc]
  exact hu.shift
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Spans.Traversal
section -- module Hilbert16.Flags.QuantitativeSeam
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {b : q ≤ n+1} {hq : q+1 ≤ n+1}
open DiscEstimate
public def SeamBound (k : ℕ) (D : Tree n Y (n+1)) (N : ℕ) :=
  let G := D.root ∘ X (n+1) - (fun x => D.centerValue (X 0 x).2)
  ∀ᶠ x in m,∀ u : ℝ,T.stage k x ≤ u → AnalyticAt ℂ (sectionAt x G) (u:ℂ) →
    TinyJet (sectionAt x G) N (T.val 0 (x,u))⁻¹ (u:ℂ)
variable {T W X} {c : ℂ} {D : Tree n Y (n+1)}
variable [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma Traversal.seam_of_closeSides (h : T.Traversal W X J D)
    (hc : D.Cleared J 0) (hs : T.CloseSides X 0 D le_rfl)
    (hz : T.Pilot (fun x => D.centerValue (X 0 x).2) c)
    (N : ℕ) : T.SeamBound X (D.trimCost+1) D N := by
  obtain ⟨K,hK,ho⟩ := h.ends
  have hh := reads_journey X J D
  let R := journey X J D
  have hb : T.Passable R (Fin.last n) 0 [] (D.root ∘ X (n+1)) :=
    ⟨by simp,.of_forall fun _ => trivial,h.travel.1.whole,.of_forall fun _ _ _ _ => congrFun hh.root.symm _⟩
  obtain ⟨d,hd,hline⟩ := hh.zeroLine h.legal h.travel hc hs hK ho h.similar
  have ht := hb.regular.costs.thin_defect
  rw [T.annulus_last] at ht
  obtain ⟨F,v,hv,hF⟩ := hline.extend h.weights h.selections hz hb ht
  filter_upwards [hF.precision hv N] with x hh u hu
  exact hh u ((T.stage_mono (by omega) _).trans hu)
theorem Traversal.seam (h : T.Traversal W X J D) (hc : D.Cleared J 0)
    (hp : T.SidePhase W) (he : T.EdgeDecay W X 0 D le_rfl)
    (hz : T.Pilot (fun x => D.centerValue (X 0 x).2) c) (N : ℕ) :
    T.SeamBound X (2*D.trimCost+1) D N := by
  have hs := (h.exclude hp hc).closeSides hp (he.later (Nat.zero_le _)) h.legal
  have hu := (h.delay D.trimCost).seam_of_closeSides hc hs.delay (hz.delay D.trimCost) N
  filter_upwards [hu] with x hx u ht
  apply hx
  rw [T.delay_stage,← add_assoc,← two_mul]
  exact ht
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.QuantitativeSeam
section -- module Hilbert16.Flags.Intrinsic.ImplicitJet
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.ImplicitJet
public abbrev V := ℂ × ℂ
variable {f g : V → ℂ} {u : ℂ → ℂ} {z : ℂ} {w : V}
public def d (v : V) (f : V → ℂ) (w : V) := fderiv ℂ f w v
public abbrev dx := d (1,0)
public abbrev dy := d (0,1)
lemma d_analytic (ha : AnalyticAt ℂ f w) (v : V) : AnalyticAt ℂ (d v f) w :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp ha.fderiv
lemma commute (ha : AnalyticAt ℂ f w) : dy (dx f) w = dx (dy f) w := by
  have h (v s : V) : d s (d v f) w = fderiv ℂ (fderiv ℂ f) w s v := by
    exact DFunLike.congr_fun ((ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp w ha.fderiv.differentiableAt.hasFDerivAt).fderiv s
  exact (h _ _).trans ((ha.contDiffAt.isSymmSndFDerivAt_of_omega.eq _ _).trans (h _ _).symm)
public def iterateD (v : V) (f : V → ℂ) : ℕ → V → ℂ
  | 0 => f
  | n+1 => d v (iterateD v f n)
public def mix (f : V → ℂ) (k j : ℕ) := iterateD (1,0) (iterateD (0,1) f j) k
lemma iterate_analytic (ha : AnalyticAt ℂ f w) (v : V) (n : ℕ) : AnalyticAt ℂ (iterateD v f n) w := by
  induction n with
  | zero => exact ha
  | succ k ih => exact d_analytic ih v
lemma analytic (ha : AnalyticAt ℂ f w) (k j : ℕ) : AnalyticAt ℂ (mix f k j) w :=
  iterate_analytic (iterate_analytic ha _ j) _ k
lemma dy_mix (ha : AnalyticAt ℂ f w) (k j : ℕ) : dy (mix f k j) w = mix f k (j+1) w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    have he : dy (mix f k j) =ᶠ[𝓝 w] mix f k (j+1) := ha.eventually_analyticAt.mono fun _ h => ih h
    exact (commute (analytic ha k j)).trans (DFunLike.congr_fun he.fderiv_eq _)
public def read (f : V → ℂ) (u : ℂ → ℂ) (z : ℂ) := f (z,u z)
lemma read_analytic (ha : AnalyticAt ℂ f (z,u z)) (hu : AnalyticAt ℂ u z) : AnalyticAt ℂ (read f u) z :=
  ha.comp_of_eq (analyticAt_id.prod hu) rfl
lemma chain (ha : AnalyticAt ℂ f (z,u z)) (hu : AnalyticAt ℂ u z) :
    deriv (read f u) z = dx f (z,u z) + deriv u z * dy f (z,u z) := by
  have h := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq z
    ((hasDerivAt_id' z).prodMk hu.differentiableAt.hasDerivAt) rfl
  refine h.deriv.trans ?_
  rw [show ((1:ℂ),deriv u z) = (1,0) + deriv u z • (0,1) by simp,map_add,map_smul]
  rfl
theorem frozen {t : ℂ} (h : AnalyticAt ℂ f (z,t)) (k j : ℕ) :
    iteratedDeriv k (fun w => mix f 0 j (w,t)) z = mix f k j (z,t) := by
  induction k generalizing z with
  | zero => rw [iteratedDeriv_zero]
  | succ k ih =>
    have he : iteratedDeriv k (fun w => mix f 0 j (w,t)) =ᶠ[𝓝 z] read (mix f k j) (fun _ => t) :=
      (((continuousAt_id.prodMk continuousAt_const).tendsto).eventually h.eventually_analyticAt).mono fun _ hx => ih hx
    rw [iteratedDeriv_succ,he.deriv_eq,chain (analytic h k j) analyticAt_const,deriv_const,zero_mul,add_zero]
    rfl
theorem step (ha : AnalyticAt ℂ f (z,u z)) (hu : AnalyticAt ℂ u z) (k j n : ℕ) :
    iteratedDeriv (n+1) (read (mix f k j) u) z =
      iteratedDeriv n (read (mix f (k+1) j) u) z +
        ∑ a ∈ Finset.range (n+1),(n.choose a : ℂ) * iteratedDeriv (a+1) u z *
          iteratedDeriv (n-a) (read (mix f k (j+1)) u) z := by
  have he : deriv (read (mix f k j) u) =ᶠ[𝓝 z]
      read (mix f (k+1) j) u + deriv u * read (mix f k (j+1)) u := by
    filter_upwards [(continuousAt_id.prodMk hu.continuousAt).tendsto.eventually ha.eventually_analyticAt,
      hu.eventually_analyticAt] with x ha hu
    change AnalyticAt ℂ f (x,u x) at ha
    rw [chain (analytic ha k j) hu,dy_mix ha]
    rfl
  have hx := read_analytic (analytic ha (k+1) j) hu
  have hy := read_analytic (analytic ha k (j+1)) hu
  rw [iteratedDeriv_succ',he.iteratedDeriv_eq,iteratedDeriv_add hx.contDiffAt (hu.deriv.mul hy).contDiffAt,
    iteratedDeriv_mul hu.deriv.contDiffAt hy.contDiffAt]
  simp only [iteratedDeriv_succ']
end Hilbert16.Flags.ImplicitJet
end
end -- module Hilbert16.Flags.Intrinsic.ImplicitJet
section -- module Hilbert16.Flags.Intrinsic.ImplicitLimit
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.ImplicitJet
variable {α : Type} (l : Filter α) (z : α → ℂ) (u : α → ℂ → ℂ) (f : α → V → ℂ)
public structure Slow : Prop where
  analytic : ∀ᶠ x in l,AnalyticAt ℂ (f x) (z x,u x (z x))
  bound : ∀ j,∃ C,∀ᶠ x in l,‖mix (f x) 0 j (z x,u x (z x))‖ ≤ C
  vanishes : ∀ k j,0 < k → Tendsto (fun x => mix (f x) k j (z x,u x (z x))) l (𝓝 0)
public def mixed (n k j : ℕ) (x : α) := iteratedDeriv n (read (mix (f x) k j) (u x)) (z x)
public def speed (n : ℕ) (x : α) := iteratedDeriv n (u x) (z x)
public def Stops (n : ℕ) := ∀ k,0 < k → k ≤ n → Tendsto (speed z u k) l (𝓝 0)
variable {l z u f} (h : Slow l z u f) (hu : ∀ᶠ x in l,AnalyticAt ℂ (u x) (z x))
include h
lemma Slow.stationary (k j : ℕ) : ∃ C,∀ᶠ x in l,‖(mixed z u f) 0 k j x‖ ≤ C := by
  simp only [mixed,iteratedDeriv_zero,read]
  rcases k.eq_zero_or_pos with rfl|hk
  · exact h.bound j
  exact ⟨1,((h.vanishes k j hk).norm.eventually_le_const (by simp))⟩
include hu
lemma Slow.linear {n : ℕ} (hs : Stops l z u n)
    (hr : ∀ s ≤ n,∀ k j,0 < s+k → Tendsto ((mixed z u f) s k j) l (𝓝 0)) (k j : ℕ) :
    Tendsto (fun x => (mixed z u f) (n+1) k j x - (speed z u) (n+1) x * (mixed z u f) 0 k (j+1) x) l (𝓝 0) := by
  let q := fun a x => (n.choose a : ℂ)*(speed z u) (a+1) x * (mixed z u f) (n-a) k (j+1) x
  have ht : Tendsto (fun x => ∑ a ∈ Finset.range n,q a x) l (𝓝 0) := by
    have hp (a) (ha : a ∈ Finset.range n) : Tendsto (q a) l (𝓝 0) := by
      have hn := Finset.mem_range.mp ha
      have h₁ := (hs (a+1) (by omega) (by omega)).const_mul (n.choose a:ℂ)
      have h₂ := hr (n-a) (by omega) k (j+1) (by omega)
      simpa only [mul_zero] using h₁.mul h₂
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum _ hp
  have hp := (hr n le_rfl (k+1) j (by omega)).add ht
  rw [add_zero] at hp
  refine hp.congr' ?_
  filter_upwards [h.analytic,hu] with x ha hu
  simp only [mixed,speed,q,step ha hu k j n,Finset.sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self]
  ring
theorem Slow.transport {n : ℕ} (hs : Stops l z u n) :
    ∀ s ≤ n,∀ k j,0 < s+k → Tendsto ((mixed z u f) s k j) l (𝓝 0) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs' k j hk
    cases s with
    | zero =>
      change Tendsto (fun x => iteratedDeriv 0 _ _) l _
      simpa only [iteratedDeriv_zero,read] using h.vanishes k j (by omega)
    | succ t =>
      have he := h.linear hu (n:=t) (fun a ha ht => hs a ha (by omega))
        (fun a ha => ih a (by omega) (by omega)) k j
      have hp := (hs (t+1) (by omega) hs').zero_mul_isBoundedUnder_le (h.stationary k (j+1))
      simpa only [sub_add_cancel,zero_add] using he.add hp
theorem Slow.implicit {c : ℂ} (hc : c ≠ 0)
    (hd : Tendsto (fun x => dy (f x) (z x,u x (z x))) l (𝓝 c))
    (he : ∀ᶠ x in l,read (f x) (u x) =ᶠ[𝓝 (z x)] 0) :
    ∀ n,Stops l z u n := by
  have hd' : Tendsto ((mixed z u f) 0 0 1) l (𝓝 c) := by
    change Tendsto (fun x => iteratedDeriv 0 (read (dy (f x)) (u x)) (z x)) l _
    simpa only [iteratedDeriv_zero,read] using hd
  intro n
  induction n with
  | zero => intro k hk ht;omega
  | succ n ih =>
    intro k hk ht
    rcases ht.eq_or_lt with rfl|ht
    swap; exact ih k hk (by omega)
    have hlin := (h.linear hu ih (h.transport hu ih) 0 0).neg.div hd' hc
    rw [neg_zero,zero_div] at hlin
    refine hlin.congr' ?_
    filter_upwards [he,hd'.eventually (eventually_ne_nhds hc)] with x hx hd
    have hz : (mixed z u f) (n+1) 0 0 x = 0 := by
      change iteratedDeriv (n+1) (read (f x) (u x)) (z x) = 0
      rw [hx.iteratedDeriv_eq]
      simp
    simp [hz,hd]
end Hilbert16.Flags.ImplicitJet
end
end -- module Hilbert16.Flags.Intrinsic.ImplicitLimit
section -- module Hilbert16.Flags.FiniteSlow
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.ImplicitJet
variable {α : Type} (l : Filter α) (z : α → ℂ) (u : α → ℂ → ℂ) (f : α → V → ℂ)
public structure SlowThrough (N : ℕ) : Prop where
  analytic : ∀ᶠ x in l,AnalyticAt ℂ (f x) (z x,u x (z x))
  bound : ∀ j ≤ N,∃ C,∀ᶠ x in l,‖mix (f x) 0 j (z x,u x (z x))‖ ≤ C
  vanishes : ∀ k j,0 < k → k+j ≤ N → Tendsto (fun x => mix (f x) k j (z x,u x (z x))) l (𝓝 0)
variable {l z u f} {N : ℕ} (h : SlowThrough l z u f N) (hu : ∀ᶠ x in l,AnalyticAt ℂ (u x) (z x))
include h
lemma SlowThrough.stationary {k j : ℕ} (hN : k+j ≤ N) : ∃ C,∀ᶠ x in l,‖(mixed z u f) 0 k j x‖ ≤ C := by
  simp only [mixed,iteratedDeriv_zero,read]
  rcases k.eq_zero_or_pos with rfl|hk
  · exact h.bound j (by omega)
  exact ⟨1,((h.vanishes k j hk hN).norm.eventually_le_const (by simp))⟩
include hu
lemma SlowThrough.linear {n : ℕ} (hs : Stops l z u n)
    (hr : ∀ s ≤ n,∀ k j,0 < s+k → s+k+j ≤ N → Tendsto ((mixed z u f) s k j) l (𝓝 0)) (k j : ℕ) (hN : n+1+k+j ≤ N) :
    Tendsto (fun x => (mixed z u f) (n+1) k j x - (speed z u) (n+1) x * (mixed z u f) 0 k (j+1) x) l (𝓝 0) := by
  let q := fun a x => (n.choose a : ℂ)*(speed z u) (a+1) x * (mixed z u f) (n-a) k (j+1) x
  have ht : Tendsto (fun x => ∑ a ∈ Finset.range n,q a x) l (𝓝 0) := by
    have hp (a) (ha : a ∈ Finset.range n) : Tendsto (q a) l (𝓝 0) := by
      have hn := Finset.mem_range.mp ha
      have h₁ := (hs (a+1) (by omega) (by omega)).const_mul (n.choose a:ℂ)
      have h₂ := hr (n-a) (by omega) k (j+1) (by omega) (by omega)
      simpa only [mul_zero] using h₁.mul h₂
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum _ hp
  have hp := (hr n le_rfl (k+1) j (by omega) (by omega)).add ht
  rw [add_zero] at hp
  refine hp.congr' ?_
  filter_upwards [h.analytic,hu] with x ha hu
  simp only [mixed,speed,q,step ha hu k j n,Finset.sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self]
  ring
theorem SlowThrough.transport {n : ℕ} (hs : Stops l z u n) :
    ∀ s ≤ n,∀ k j,0 < s+k → s+k+j ≤ N → Tendsto ((mixed z u f) s k j) l (𝓝 0) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs' k j hk hN
    cases s with
    | zero =>
      change Tendsto (fun x => iteratedDeriv 0 _ _) l _
      simpa only [iteratedDeriv_zero,read] using h.vanishes k j (by omega) (by omega)
    | succ t =>
      have he := h.linear hu (n:=t) (fun a ha ht => hs a ha (by omega))
        (fun a ha => ih a (by omega) (by omega)) k j hN
      have hp := (hs (t+1) (by omega) hs').zero_mul_isBoundedUnder_le (h.stationary (k:=k) (j:=j+1) (by omega))
      simpa only [sub_add_cancel,zero_add] using he.add hp
theorem SlowThrough.implicit {c : ℂ} (hc : c ≠ 0)
    (hd : Tendsto (fun x => dy (f x) (z x,u x (z x))) l (𝓝 c))
    (he : ∀ᶠ x in l,read (f x) (u x) =ᶠ[𝓝 (z x)] 0) :
    ∀ n ≤ N,Stops l z u n := by
  have hd' : Tendsto ((mixed z u f) 0 0 1) l (𝓝 c) := by
    change Tendsto (fun x => iteratedDeriv 0 (read (dy (f x)) (u x)) (z x)) l _
    simpa only [iteratedDeriv_zero,read] using hd
  intro n
  induction n with
  | zero => intro _ k hk ht;omega
  | succ n ih =>
    intro hN
    specialize ih (by omega)
    intro k hk ht
    rcases ht.eq_or_lt with rfl|ht
    swap; exact ih k hk (by omega)
    have hlin := (h.linear hu ih (h.transport hu ih) 0 0 (by omega)).neg.div hd' hc
    rw [neg_zero,zero_div] at hlin
    refine hlin.congr' ?_
    filter_upwards [he,hd'.eventually (eventually_ne_nhds hc)] with x hx hd
    have hz : (mixed z u f) (n+1) 0 0 x = 0 := by
      change iteratedDeriv (n+1) (read (f x) (u x)) (z x) = 0
      rw [hx.iteratedDeriv_eq]
      simp
    simp [hz,hd]
end Hilbert16.Flags.ImplicitJet
end
end -- module Hilbert16.Flags.FiniteSlow
section -- module Hilbert16.Flags.Intrinsic.Quiet
noncomputable section
open Function Topology Filter Set
namespace Hilbert16.Flags.ImplicitJet
open DiscEstimate
variable {α : Type} (l : Filter α) (z : α → ℂ) (u : α → ℂ → ℂ) (c : ℂ)
public structure Quiet : Prop where
  hol : ∀ᶠ x in l,AnalyticAt ℂ (u x) (z x)
  limit : Tendsto (fun x => u x (z x)) l (𝓝 c)
  positive : ∀ k,0 < k → Tendsto (speed z u k) l (𝓝 0)
variable {l z u c}
lemma Quiet.congr {v : α → ℂ → ℂ} (h : Quiet l z u c) (he : ∀ᶠ x in l,u x =ᶠ[𝓝 (z x)] v x) :
    Quiet l z v c :=
  ⟨(h.hol.and he).mono (fun _ h => h.1.congr h.2),h.limit.congr' (he.mono fun _ e => e.eq_of_nhds),
    fun k hk => (h.positive k hk).congr' (he.mono fun _ e => e.iteratedDeriv_eq k)⟩
theorem Quiet.of_tiny {w : α → ℂ}
    (h : ∀ (n : ℕ) (ε : ℝ),0 < ε → ∀ᶠ x in l,∃ a,TinySpan (u x - fun _ => c) a n ε (w x)) :
    Quiet l (fun x => (w x).re) u c := by
  let z : α → ℂ := fun x => (w x).re
  have hu : ∀ᶠ x in l,AnalyticAt ℂ (u x) (z x) := by
    filter_upwards [h 0 1 one_pos] with x hx
    have hh := hx.choose_spec.analytic.add (analyticAt_const (v:=c))
    exact hh.congr (.of_forall fun _ => sub_add_cancel _ _)
  have ht (k : ℕ) : Tendsto (fun x => iteratedDeriv k (u x - fun _ => c) (z x)) l (𝓝 0) := by
    have ha : Tendsto (fun x => iteratedDeriv k (u x - fun _ => c) (z x)/(k.factorial:ℂ)) l (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [h k (ε/2) (half_pos hε)] with x hx
      rw [dist_zero_right]
      exact (hx.choose_spec.coeff _ le_rfl).trans_lt (half_lt_self hε)
    have hn : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    simpa only [div_mul_cancel₀ _ hn,zero_mul] using ha.mul_const (k.factorial:ℂ)
  refine ⟨hu,?_,fun k hk => (ht k).congr' ?_⟩
  · simpa only [iteratedDeriv_zero,Pi.sub_apply,sub_add_cancel,zero_add] using (ht 0).add_const c
  filter_upwards [hu] with x hx
  rw [iteratedDeriv_sub hx.contDiffAt contDiffAt_const]
  simp [speed,iteratedDeriv_const,hk.ne',z]
variable (z u) (f : α → V → ℂ)
public def slice (j : ℕ) (x : α) (w : ℂ) := mix (f x) 0 j (w,u x (z x))
variable {z u f}
theorem Slow.of_slices (h : ∀ᶠ x in l, AnalyticAt ℂ (f x) (z x,u x (z x)))
    (hq : ∀ j,∃ c,Quiet l z (slice z u f j) c) : Slow l z u f := by
  refine ⟨h,fun j => ?_,fun k j hk => ?_⟩
  · obtain ⟨c,hc⟩ := hq j
    exact ⟨‖c‖+1,hc.limit.norm.eventually_le_const (lt_add_one _)⟩
  obtain ⟨c,hc⟩ := hq j
  exact (hc.positive k hk).congr' (h.mono fun _ h => frozen h k j)
theorem Quiet.solve (h : Slow l z u f) (hu : ∀ᶠ x in l,AnalyticAt ℂ (u x) (z x))
    {a : ℂ} (ha : a ≠ 0) (hd : Tendsto (fun x => dy (f x) (z x,u x (z x))) l (𝓝 a))
    (he : ∀ᶠ x in l,read (f x) (u x) =ᶠ[𝓝 (z x)] 0) (hl : Tendsto (fun x => u x (z x)) l (𝓝 c)) :
    Quiet l z u c :=
  ⟨hu,hl,fun k hk => h.implicit hu ha hd he k k hk le_rfl⟩
theorem Quiet.apply {b : ℂ} (hu : Quiet l z u b) (h : Slow l z u f)
    (hl : Tendsto (fun x => f x (z x,u x (z x))) l (𝓝 c)) :
    Quiet l z (fun x => read (f x) (u x)) c :=
  ⟨(h.analytic.and hu.hol).mono (fun _ h => read_analytic h.1 h.2),hl,
    fun k hk => h.transport hu.hol (fun a ha _ => hu.positive a ha) k le_rfl 0 0 hk⟩
end Hilbert16.Flags.ImplicitJet
end
end -- module Hilbert16.Flags.Intrinsic.Quiet
section -- module Hilbert16.Flags.FiniteQuiet
noncomputable section
open Function Topology Filter Set
namespace Hilbert16.Flags.ImplicitJet
open DiscEstimate
variable {α : Type} (l : Filter α) (z : α → ℂ) (u : α → ℂ → ℂ) (c : ℂ)
public structure QuietThrough (N : ℕ) : Prop where
  hol : ∀ᶠ x in l,AnalyticAt ℂ (u x) (z x)
  limit : Tendsto (fun x => u x (z x)) l (𝓝 c)
  positive : Stops l z u N
variable {l z u c} {N : ℕ}
lemma QuietThrough.congr {v : α → ℂ → ℂ} (h : QuietThrough l z u c N) (he : ∀ᶠ x in l,u x =ᶠ[𝓝 (z x)] v x) :
    QuietThrough l z v c N :=
  ⟨(h.hol.and he).mono (fun _ h => h.1.congr h.2),h.limit.congr' (he.mono fun _ e => e.eq_of_nhds),
    fun k hk hN => (h.positive k hk hN).congr' (he.mono fun _ e => e.iteratedDeriv_eq k)⟩
theorem QuietThrough.of_tiny {w : α → ℂ}
    (h : ∀ (ε : ℝ),0 < ε → ∀ᶠ x in l,∃ a,TinySpan (u x - fun _ => c) a N ε (w x)) :
    QuietThrough l (fun x => (w x).re) u c N := by
  let z : α → ℂ := fun x => (w x).re
  have hu : ∀ᶠ x in l,AnalyticAt ℂ (u x) (z x) := by
    filter_upwards [h 1 one_pos] with x hx
    have hh := hx.choose_spec.analytic.add (analyticAt_const (v:=c))
    exact hh.congr (.of_forall fun _ => sub_add_cancel _ _)
  have ht (k : ℕ) (hN : k ≤ N) : Tendsto (fun x => iteratedDeriv k (u x - fun _ => c) (z x)) l (𝓝 0) := by
    have ha : Tendsto (fun x => iteratedDeriv k (u x - fun _ => c) (z x)/(k.factorial:ℂ)) l (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [h (ε/2) (half_pos hε)] with x hx
      rw [dist_zero_right]
      exact (hx.choose_spec.coeff _ hN).trans_lt (half_lt_self hε)
    have hn : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    simpa only [div_mul_cancel₀ _ hn,zero_mul] using ha.mul_const (k.factorial:ℂ)
  refine ⟨hu,?_,fun k hk hN => (ht k hN).congr' ?_⟩
  · simpa only [iteratedDeriv_zero,Pi.sub_apply,sub_add_cancel,zero_add] using (ht 0 (by omega)).add_const c
  filter_upwards [hu] with x hx
  rw [iteratedDeriv_sub hx.contDiffAt contDiffAt_const]
  simp [speed,iteratedDeriv_const,hk.ne',z]
variable (z u) (f : α → V → ℂ)
variable {z u f}
theorem SlowThrough.of_slices (h : ∀ᶠ x in l, AnalyticAt ℂ (f x) (z x,u x (z x)))
    (hq : ∀ j ≤ N,∃ c,QuietThrough l z (slice z u f j) c (N-j)) : SlowThrough l z u f N := by
  refine ⟨h,fun j hj => ?_,fun k j hk he => ?_⟩
  · obtain ⟨c,hc⟩ := hq j (by omega)
    exact ⟨‖c‖+1,hc.limit.norm.eventually_le_const (lt_add_one _)⟩
  obtain ⟨c,hc⟩ := hq j (by omega)
  exact (hc.positive k hk (by omega)).congr' (h.mono fun _ h => frozen h k j)
theorem QuietThrough.solve (h : SlowThrough l z u f N) (hu : ∀ᶠ x in l,AnalyticAt ℂ (u x) (z x))
    {a : ℂ} (ha : a ≠ 0) (hd : Tendsto (fun x => dy (f x) (z x,u x (z x))) l (𝓝 a))
    (he : ∀ᶠ x in l,read (f x) (u x) =ᶠ[𝓝 (z x)] 0) (hl : Tendsto (fun x => u x (z x)) l (𝓝 c)) :
    QuietThrough l z u c N :=
  ⟨hu,hl,h.implicit hu ha hd he N le_rfl⟩
theorem QuietThrough.apply {b : ℂ} (hu : QuietThrough l z u b N) (h : SlowThrough l z u f N)
    (hl : Tendsto (fun x => f x (z x,u x (z x))) l (𝓝 c)) :
    QuietThrough l z (fun x => read (f x) (u x)) c N :=
  ⟨(h.analytic.and hu.hol).mono (fun _ h => read_analytic h.1 h.2),hl,
    fun k hk hN => h.transport hu.hol hu.positive k hN 0 0 hk hN⟩
end Hilbert16.Flags.ImplicitJet
end
end -- module Hilbert16.Flags.FiniteQuiet
section -- module Hilbert16.Flags.IndividualSolve
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Deck
open Complexify ImplicitJet DiscEstimate
variable {ι : Type} [Fintype ι] {y : ι → ℝ} {N : ℕ} {g : ℂ → ι → ℂ}
theorem RayJets.of_quiet
    (hr : ∀ᶠ x : ℝ in ((atTop : Filter ℝ)),∀ᶠ t:ℝ in 𝓝 x,lift (retract (g t)) = g t)
    (h : ∀ i,QuietThrough ((atTop : Filter ℝ)) (Complex.ofReal) (fun _ t => g t i) (y i) N) :
    RayJets y g N := by
  have ha : ∀ᶠ x : ℝ in ((atTop : Filter ℝ)),AnalyticAt ℂ g (x:ℂ) :=
    (eventually_all.mpr fun i => (h i).hol).mono fun _ hx => AnalyticAt.pi hx
  refine ⟨ha.and hr,tendsto_pi_nhds.mpr (fun i => (h i).limit),?_⟩
  intro k hk hN
  refine tendsto_pi_nhds.mpr fun i => ((h i).positive k hk hN).congr' ?_
  exact ha.mono fun _ hx => project_jet hx i k
variable {u : ℂ → ℂ} {f : V → ℂ} {p : ι → V → ℂ} {c d : ℂ}
theorem RayJets.implicit
    (hu : ∀ᶠ x in ((atTop : Filter ℝ)),AnalyticAt ℂ u ((Complex.ofReal) x))
    (hl : Tendsto (u ∘ (Complex.ofReal)) ((atTop : Filter ℝ)) (𝓝 c))
    (hz : ∀ᶠ x in ((atTop : Filter ℝ)),read f u =ᶠ[𝓝 ((Complex.ofReal) x)] 0)
    (hd : d ≠ 0) (hv : Tendsto (fun x => dy f ((Complex.ofReal) x,u ((Complex.ofReal) x))) ((atTop : Filter ℝ)) (𝓝 d))
    (hf : SlowThrough ((atTop : Filter ℝ)) (Complex.ofReal) (fun _ => u) (fun _ => f) N)
    (hs : ∀ i, SlowThrough ((atTop : Filter ℝ)) (Complex.ofReal) (fun _ => u) (fun _ => p i) N)
    (hp : ∀ i,Tendsto (fun x => p i ((Complex.ofReal) x,u ((Complex.ofReal) x))) ((atTop : Filter ℝ)) (𝓝 (y i:ℂ)))
    (he : ∀ᶠ x in ((atTop : Filter ℝ)),∀ᶠ w in 𝓝 ((Complex.ofReal) x),∀ i, p i (w,u w) = g w i)
    (hr : ∀ᶠ x in ((atTop : Filter ℝ)),∀ᶠ t:ℝ in 𝓝 x,lift (retract (g t)) = g t) :
    RayJets y g N := by
  have hq := QuietThrough.solve hf hu hd hv hz hl
  refine RayJets.of_quiet hr fun i => (hq.apply (hs i) (hp i)).congr ?_
  exact he.mono fun _ hx => hx.mono fun _ he => he i
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.IndividualSolve
section -- module Hilbert16.Flags.Intrinsic.RealGerm
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.ImplicitJet
variable {K E : Type} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
public def verticalD (f : E × K → K) (w : E × K) := deriv (fun s => f (w.1,s)) w.2
lemma vertical_eq {f : E × K → K} {w} (h : AnalyticAt K f w) :
    verticalD f w = fderiv K f w (0,1) := by
  obtain ⟨x,t⟩ := w
  change AnalyticAt K f (x,t) at h
  exact (h.differentiableAt.hasFDerivAt.comp t (hasFDerivAt_prodMk_right x t)).hasDerivAt.deriv
variable {α X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {l : Filter α} {a : α → X} {b c : ℝ} {f : α → X × ℝ → ℝ}
public def realRoot (b : ℝ) (f : X × ℝ → ℝ) := chooseRoot f (fun _ => b)
theorem real_branch (hc : c ≠ 0)
    (ha : ∀ᶠ p in l ×ˢ 𝓝 b, AnalyticAt ℝ (f p.1) (a p.1,p.2))
    (hd : Tendsto (fun p : α × ℝ => verticalD (f p.1) (a p.1,p.2)) (l ×ˢ 𝓝 b) (𝓝 c))
    (hz : Tendsto (fun x => f x (a x,b)) l (𝓝 0)) :
    Tendsto (fun x => realRoot b (f x) (a x)) l (𝓝 b) ∧
    (∀ᶠ x in l, Branch (f x) (a x) (realRoot b (f x) (a x)) (realRoot b (f x))) ∧
    ∀ᶠ p in l ×ˢ 𝓝 b,f p.1 (a p.1,p.2) = 0 → p.2 = realRoot b (f p.1) (a p.1) := by
  let H := fun x s => f x (a x,b+s)
  let d := fun p : α × ℝ => verticalD (f p.1) (a p.1,b+p.2)
  have ht : Tendsto (fun p : α × ℝ => (p.1,b+p.2)) (l ×ˢ 𝓝 0) (l ×ˢ 𝓝 b) :=
    tendsto_fst.prodMk (by simpa only [add_zero] using (show Tendsto Prod.snd (l ×ˢ 𝓝 (0:ℝ)) _ from tendsto_snd).const_add b)
  have hh : ∀ᶠ p in l ×ˢ 𝓝 0,HasDerivAt (H p.1) (d p) p.2 := by
    filter_upwards [ht.eventually ha] with p hp
    have hu : AnalyticAt ℝ (fun t => f p.1 (a p.1,t)) (b+p.2) :=
      hp.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have he := hu.differentiableAt.hasDerivAt.comp p.2 ((hasDerivAt_id' p.2).const_add b)
    rw [mul_one] at he
    exact he
  obtain ⟨hl,hr,hu⟩ := nearestZero.real_solve hc hh (hd.comp ht) (by simpa only [H,add_zero] using hz)
  have hl : Tendsto (fun x => realRoot b (f x) (a x)) l (𝓝 b) := by
    have ht := hl.const_add b
    rw [add_zero] at ht
    exact ht
  have hv : ∀ᶠ p in l ×ˢ 𝓝 b,f p.1 (a p.1,p.2)=0 → p.2=realRoot b (f p.1) (a p.1) := by
    have ht : Tendsto (fun p : α × ℝ => (p.1,p.2-b)) (l ×ˢ 𝓝 b) (l ×ˢ 𝓝 0) :=
      tendsto_fst.prodMk (by simpa only [sub_self] using (show Tendsto Prod.snd (l ×ˢ 𝓝 b) _ from tendsto_snd).sub_const b)
    filter_upwards [ht.eventually hu] with p hp he
    have hq : H p.1 (p.2-b) = 0 := by simpa only [H,add_sub_cancel] using he
    exact (add_sub_cancel b p.2).symm.trans (congrArg (b+·) (hp hq))
  refine ⟨hl,?_,hv⟩
  obtain ⟨S,hS,T,hT,h⟩ := mem_prod_iff.mp (ha.and hv)
  obtain ⟨r,hr',ht⟩ := nhds_basis_closedBall.mem_iff.mp hT
  filter_upwards [hS,hr,hl.eventually (ball_mem_nhds _ hr'),
    ((hd.comp (tendsto_id.prodMk hl)).eventually (eventually_ne_nhds hc))] with x hx hz ht' hd
  have hq (s) (hs : s ∈ closedBall b r) := h (a:=(x,s)) ⟨hx,ht hs⟩
  obtain ⟨g,hg⟩ := regular (hq _ (ball_subset_closedBall ht')).1 hz hd
  exact hg.constant_nearest ht' (fun _ hs => (hq _ hs).1.continuousAt) (fun _ hs => (hq _ hs).2)
end Hilbert16.Flags.ImplicitJet
end
end -- module Hilbert16.Flags.Intrinsic.RealGerm
section -- module Hilbert16.Flags.Intrinsic.ComplexGerm
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.ImplicitJet
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  (e : X →L[ℝ] E) (p : E →L[ℝ] X) {F : E × ℂ → ℂ} {x : X} {t b : ℝ}
public def reField (F : E × ℂ → ℂ) (q : X × ℝ) := (F (e q.1,q.2)).re
public def complexRoot (b : ℝ) (F : E × ℂ → ℂ) :=
  chooseRoot F (Complex.ofReal ∘ realRoot b (reField e F) ∘ p)
omit [CompleteSpace X] [CompleteSpace E] in
lemma real_analytic (h : AnalyticAt ℂ F (e x,t)) : AnalyticAt ℝ (reField e F) (x,t) := by
  let J := e.prodMap Complex.ofRealCLM
  exact (Complex.reCLM.analyticAt _).comp ((h.restrictScalars (𝕜:=ℝ)).comp_of_eq (J.analyticAt (x,t)) rfl)
omit [CompleteSpace X] [CompleteSpace E] [IsScalarTower ℝ ℂ E] in
lemma real_vertical (h : AnalyticAt ℂ F (e x,t)) :
    verticalD (reField e F) (x,t) = (verticalD F (e x,t)).re := by
  have hg : AnalyticAt ℂ (fun z => F (e x,z)) t := h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  exact hg.differentiableAt.hasDerivAt.real_of_complex.deriv
public structure RealAlong (F : E × ℂ → ℂ) (e : X →L[ℝ] E) (x : X) (t : ℝ) : Prop where
  hol : AnalyticAt ℂ F (e x,t)
  real : ∀ᶠ q in 𝓝 (x,t), (F (e q.1,q.2)).im = 0
omit [CompleteSpace X] [IsScalarTower ℝ ℂ E] in
theorem lifted (he : p (e x) = x) (hF : RealAlong F e x t) (hd : verticalD F (e x,t) ≠ 0)
    (hr : Branch (reField e F) x t (realRoot b (reField e F))) :
    Branch F (e x) t (complexRoot e p b F) ∧
      complexRoot e p b F ∘ e =ᶠ[𝓝 x] Complex.ofReal ∘ realRoot b (reField e F) := by
  let r := realRoot b (reField e F)
  have ht : Tendsto r (𝓝 x) (𝓝 t) := hr.value ▸ hr.analytic.continuousAt.tendsto
  have hr' : ∀ᶠ q in 𝓝 x,F (e q,r q) = 0 :=
    (hr.zero.and ((tendsto_id.prodMk_nhds ht).eventually hF.real)).mono fun _ h => Complex.ext h.1 h.2
  have hz : F (e x,t) = 0 := by rw [← hr.value];exact hr'.self_of_nhds
  obtain ⟨g,hg⟩ := regular hF.hol hz hd
  have hc := ((Complex.continuous_ofReal.continuousAt.comp hr.analytic.continuousAt).comp_of_eq
    p.continuous.continuousAt he)
  have hv : (Complex.ofReal ∘ r ∘ p) (e x) = t := by rw [comp_apply,comp_apply,he,show r x = t from hr.value]
  have h : Branch F (e x) t (complexRoot e p b F) := hg.nearest hc hv
  have hu := (e.continuous.tendsto x).prodMk_nhds ((Complex.continuous_ofReal.tendsto _).comp ht)
  exact ⟨h,((hu.eventually h.unique).and hr').mono fun _ h => h.1.mp h.2⟩
variable {α : Type} {l : Filter α} {a : α → X} {c : ℝ} {f : α → E × ℂ → ℂ}
theorem complex_branch (he : ∀ x,p (e x) = x) (hc : c ≠ 0)
    (ha : ∀ᶠ q in l ×ˢ 𝓝 b,RealAlong (f q.1) e (a q.1) q.2)
    (hd : Tendsto (fun q : α × ℝ => verticalD (f q.1) (e (a q.1),q.2)) (l ×ˢ 𝓝 b) (𝓝 (c:ℂ)))
    (hz : Tendsto (fun i => f i (e (a i),b)) l (𝓝 0)) :
    let r := fun i => realRoot b (reField e (f i))
    let g := fun i => complexRoot e p b (f i)
    Tendsto (fun i => r i (a i)) l (𝓝 b) ∧
      (∀ᶠ i in l,Branch (f i) (e (a i)) (r i (a i)) (g i) ∧
        g i ∘ e =ᶠ[𝓝 (a i)] Complex.ofReal ∘ r i) ∧
      ∀ᶠ q in l ×ˢ 𝓝 b, f q.1 (e (a q.1),q.2) = 0 → q.2 = r q.1 (a q.1) := by
  have h₁ : Tendsto (fun q : α × ℝ => verticalD (reField e (f q.1)) (a q.1,q.2)) (l ×ˢ 𝓝 b) (𝓝 c) :=
    ((Complex.continuous_re.tendsto _).comp hd).congr' (ha.mono fun _ h => (real_vertical e h.hol).symm)
  obtain ⟨ht,hr,hu⟩ := real_branch (f:=fun i => reField e (f i)) hc (ha.mono fun _ h => real_analytic e h.hol)
    h₁ ((Complex.continuous_re.tendsto _).comp hz)
  refine ⟨ht,?_,hu.mono (fun _ h he => h (congrArg Complex.re he))⟩
  have hh := tendsto_id.prodMk ht
  filter_upwards [hr,hh.eventually ha,(hd.comp hh).eventually (eventually_ne_nhds (Complex.ofReal_ne_zero.mpr hc))]
    with i hr ha hd
  exact lifted e p (he _) ha hd hr
end Hilbert16.Flags.ImplicitJet
end
end -- module Hilbert16.Flags.Intrinsic.ComplexGerm
section -- module Hilbert16.Flags.SeamBase
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
public def enter : (ℝ × (ι → ℝ)) →L[ℝ] (ℂ × (ι → ℂ)) :=
  ofRealCLM.prodMap (ContinuousLinearMap.pi fun i => ofRealCLM.comp (ContinuousLinearMap.proj i))
public def leave : (ℂ × (ι → ℂ)) →L[ℝ] (ℝ × (ι → ℝ)) :=
  reCLM.prodMap (ContinuousLinearMap.pi fun i => reCLM.comp (ContinuousLinearMap.proj i))
omit [Fintype ι] in
lemma leave_enter (x : (ℝ × (ι → ℝ))) : leave (enter x) = x := rfl
public def parameter (x : ((α × ℝ) × (ι → ℝ))) : (ℝ × (ι → ℝ)) := (x.1.2,x.2)
public def readField (F : α → (ℂ × (ι → ℂ)) → ℂ) (x : ((α × ℝ) × (ι → ℝ))) := F x.1.1 (enter (parameter x))
public def Regular (F : (ℂ × (ι → ℂ)) → ℂ) (x : (ℝ × (ι → ℝ))) :=
  AnalyticAt ℂ F (enter x) ∧ ∀ᶠ w in 𝓝 x,(F (enter w)).im = 0
public def RealField (e : Filter (α × ℝ)) (y : ι → ℝ) (F : α → (ℂ × (ι → ℂ)) → ℂ) :=
  ∀ᶠ x in e ×ˢ 𝓝 y,Regular (F x.1.1) (parameter x)
public def direction (v : ι→ℝ) : (ℂ × (ι → ℂ)) := (0,lift v)
public def displace (v : ι→ℝ) (x : (ℂ × (ι → ℂ)) × ℂ) := x.1+x.2 • direction v
public def realMove (v : ι→ℝ) (x : (ℝ × (ι → ℝ)) × ℝ) := x.1+x.2 • (0,v)
public def jointTrial (v : ι→ℝ) (F : (ℂ × (ι → ℂ)) → ℂ) := F ∘ displace v
public def partialSlot (v : ι→ℝ) (F : (ℂ × (ι → ℂ)) → ℂ) (x : (ℂ × (ι → ℂ))) := fderiv ℂ F x (direction v)
public def slot (v : ι→ℝ) (F : α → (ℂ × (ι → ℂ)) → ℂ) (j : ℕ) (a : α) := (partialSlot v)^[j] (F a)
public def root (v : ι→ℝ) (F : α → (ℂ × (ι → ℂ)) → ℂ) (a : α) := complexRoot enter leave 0 (jointTrial v (F a))
public def real (v : ι→ℝ) (F : α → (ℂ × (ι → ℂ)) → ℂ) (a : α) := realRoot 0 (reField enter (jointTrial v (F a)))
omit [Fintype ι] in
lemma enter_move (x : (ℝ × (ι → ℝ))) (t : ℝ) : enter (realMove v (x,t)) = displace v (enter x,t) := by
  rw [realMove,map_add,map_smul]
  exact congrArg _ (IsScalarTower.algebraMap_smul ℂ t (direction v)).symm
lemma move_analytic (p : (ℂ × (ι → ℂ)) × ℂ) : AnalyticAt ℂ (displace v) p :=
  analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)
lemma Regular.along {F : ℂ × (ι→ℂ) → ℂ} {x : ℝ × (ι→ℝ)} {t : ℝ}
    (h : Regular F (realMove v (x,t))) : RealAlong (jointTrial v F) enter x t := by
  have hh := h.1
  rw [enter_move] at hh
  refine ⟨hh.comp (move_analytic _),?_⟩
  have ht : Continuous (realMove v) := by unfold realMove;fun_prop
  filter_upwards [(ht.tendsto (x,t)).eventually h.2] with p hp
  obtain ⟨x,t⟩ := p
  rwa [enter_move] at hp
lemma vertical_trial {F : ℂ × (ι→ℂ) → ℂ} {x : ℂ × (ι→ℂ)} {t : ℂ}
    (h : AnalyticAt ℂ F (displace v (x,t))) :
    verticalD (jointTrial v F) (x,t) = partialSlot v F (displace v (x,t)) := by
  have hh : HasDerivAt (fun c => displace v (x,c)) (direction v) t := by
    simpa only [displace,one_smul] using ((hasDerivAt_id' t).smul_const (direction v)).const_add x
  exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hh).deriv
public def offset (v : ι→ℝ) (x : ((α × ℝ) × (ι → ℝ)) × ℝ) : ((α × ℝ) × (ι → ℝ)) := (x.1.1,x.1.2+x.2 • v)
omit [Fintype ι] in
lemma offset_parameter (x : ((α × ℝ) × (ι → ℝ)) × ℝ) : parameter (offset v x) = realMove v (parameter x.1,x.2) := by
  simp [parameter,offset,realMove,Prod.smul_mk,Prod.mk_add_mk]
omit [Fintype ι] in
lemma offset_continuous : Tendsto (offset v) (((SProd.sprod e (𝓝 y))) ×ˢ 𝓝 (0:ℝ)) (SProd.sprod e (𝓝 y)) := by
  refine (tendsto_fst.comp tendsto_fst).prodMk ?_
  have ht : Tendsto (fun x : ((α × ℝ) × (ι → ℝ)) × ℝ => x.1.2) (((SProd.sprod e (𝓝 y))) ×ˢ 𝓝 (0:ℝ)) (𝓝 y) := tendsto_snd.comp tendsto_fst
  simpa using ht.add (tendsto_snd.smul_const v)
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamBase
section -- module Hilbert16.Flags.SeamCurve
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
public structure Curves (m : Filter β) (u : β → ℝ) (φ : β → ℂ → ((ι → ℂ))) (y : ι → ℝ) (N : ℕ) : Prop where
  regular : ∀ᶠ x in m,AnalyticAt ℂ (φ x) (u x:ℂ) ∧ ∀ᶠ t:ℝ in 𝓝 (u x),lift (retract (φ x t)) = φ x t
  limit : Tendsto (fun x => φ x (u x)) m (𝓝 (lift y))
  stops : ∀ k,0 < k → k ≤ N → Tendsto (fun x => iteratedDeriv k (φ x) (u x:ℂ)) m (𝓝 0)
public def testPoint (a : β→α) (u : β→ℝ) (φ : β→ℂ→((ι → ℂ))) (x : β) : ((α × ℝ) × (ι → ℝ)) := ((a x,u x),retract (φ x (u x)))
public def arc (φ : ℂ→((ι → ℂ))) (w : ℂ) := (w,φ w)
public def readArc (F : α→(ℂ × (ι → ℂ))→ℂ) (a : β→α) (φ : β→ℂ→((ι → ℂ))) (x : β) := F (a x) ∘ arc (φ x)
public def shiftArc (v : ι→ℝ) (φ : β→ℂ→((ι → ℂ))) (t : β→ℝ) (x : β) (w : ℂ) := φ x w + (t x:ℂ) • lift v
variable (h : Curves m u φ y N) (ha : Tendsto (fun x => (a x,u x)) m e)
include h
lemma Curves.weaken {k} (hk : k ≤ N) : Curves m u φ y k := ⟨h.regular,h.limit,fun _ hj h' => h.stops _ hj (h'.trans hk)⟩
lemma Curves.enter : ∀ᶠ x in m,RealProfile.enter (parameter (testPoint a u φ x)) = arc (φ x) (u x) :=
  h.regular.mono fun _ hx => Prod.ext rfl hx.2.self_of_nhds
include ha in
lemma Curves.reaches : Tendsto (testPoint a u φ) m (SProd.sprod e (𝓝 y)) := by
  have hc : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
  exact ha.prodMk (hc.continuousAt.tendsto.comp h.limit)
lemma Curves.shift {t : β→ℝ} (ht : Tendsto t m (𝓝 0)) : Curves m u (shiftArc v φ t) y N := by
  refine ⟨?_,?_,fun k hk hN => (h.stops k hk hN).congr' ?_⟩
  · filter_upwards [h.regular] with x hx
    refine ⟨hx.1.add analyticAt_const,?_⟩
    filter_upwards [hx.2] with w hw
    funext j
    change ((φ x w j+(t x:ℂ)*v j).re:ℂ) = _
    change _ = φ x w j+(t x:ℂ)*v j
    have he : ((φ x w j).re:ℂ) = φ x w j := congrFun hw j
    rw [←he,←ofReal_mul,←ofReal_add];rfl
  · simpa only [shiftArc,ofReal_zero,zero_smul,add_zero,comp_apply] using
      h.limit.add (((continuous_ofReal.tendsto _).comp ht).smul_const (lift v))
  filter_upwards [h.regular] with x hx
  change _ = iteratedDeriv k (φ x + fun _ => (t x:ℂ) • lift v) _
  rw [iteratedDeriv_add hx.1.contDiffAt contDiffAt_const]
  simp [iteratedDeriv_const,hk.ne']
include ha in
theorem RealField.arcs (hf : RealField e y F) : ∀ᶠ x in m,AnalyticAt ℂ (readArc F a φ x) (u x:ℂ) ∧
    ∀ᶠ t:ℝ in 𝓝 (u x),(readArc F a φ x t).im=0 := by
  filter_upwards [h.regular,(h.reaches ha).eventually hf,h.enter (a:=a)] with x hx hf he
  have hp : AnalyticAt ℂ (arc (φ x)) (u x:ℂ) := analyticAt_id.prod hx.1
  refine ⟨hf.1.comp_of_eq hp he.symm,?_⟩
  have ht := (leave.continuous.tendsto _).comp (hp.continuousAt.tendsto.comp (continuous_ofReal.tendsto (u x)))
  filter_upwards [ht.eventually hf.2,hx.2] with t ht hv
  change (F (a x) ((t:ℂ),lift (retract (φ x t)))).im=0 at ht
  rw [hv] at ht
  exact ht
omit h
public def Observes (e : Filter (α × ℝ)) (y : ι→ℝ) (F : α→(ℂ × (ι → ℂ))→ℂ) (c : ℂ) (N : ℕ) :=
  ∀ {β : Type} {m : Filter β} {a : β→α} {u : β→ℝ} {φ : β→ℂ→((ι → ℂ))},
    Tendsto (fun x => (a x,u x)) m e → Curves m u φ y N →
      QuietThrough m (ofReal ∘ u) (readArc F a φ) c N
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamCurve
section -- module Hilbert16.Flags.SeamProbe
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
variable {l : Filter α} {B : ℝ}
public def moving (l : Filter α) (B : ℝ) := l ×ˢ 𝓟 (Ici (-B))
public def fixed (a : α) := map (fun u : ℝ => (a,u)) atTop
public def data (N : ℕ) (x : ((α × ℝ) × (ℂ → (ι→ℂ)))) := (x.1,x.2 x.1.2,fun j : Fin N => iteratedDeriv (j.val+1) x.2 (x.1.2:ℂ))
public def valid (x : ((α × ℝ) × (ℂ → (ι→ℂ)))) := AnalyticAt ℂ x.2 (x.1.2:ℂ) ∧ ∀ᶠ w:ℝ in 𝓝 x.1.2,lift (retract (x.2 w)) = x.2 w
public def probes (e : Filter (α × ℝ)) (y : ι→ℝ) (N : ℕ) : Filter ((α × ℝ) × (ℂ → (ι→ℂ))) :=
  comap (data N) (e ×ˢ 𝓝 (lift y,0)) ⊓ 𝓟 {x | valid x}
lemma data_limit : Tendsto (data N) (probes e y N) (e ×ˢ 𝓝 (lift y,0)) := tendsto_comap.mono_left inf_le_left
lemma positions : Tendsto Prod.fst (probes e y N) e := by
  change Tendsto (Prod.fst ∘ data N) _ _
  exact tendsto_fst.comp data_limit
theorem arcs : Curves (probes e y N) (Prod.snd ∘ Prod.fst) Prod.snd y N := by
  have h := tendsto_snd.comp (data_limit (N:=N) (y:=y) (e:=e))
  refine ⟨le_principal_iff.mp inf_le_right,(continuous_fst.tendsto _).comp h,?_⟩
  intro k hk hN
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let j : Fin N := ⟨k,hN⟩
  exact ((continuous_apply j).tendsto _).comp ((continuous_snd.tendsto _).comp h)
lemma Curves.probes (h : Curves m u φ y N) (ha : Tendsto (fun x => (a x,u x)) m e) :
    Tendsto (fun x => ((a x,u x),φ x)) m (probes e y N) := by
  have ht : Tendsto (fun x (j : Fin N) => iteratedDeriv (j.val+1) (φ x) (u x:ℂ)) m (𝓝 0) :=
    tendsto_pi_nhds.mpr fun j => h.stops (j.val+1) (by omega) j.isLt
  refine le_inf ?_ (tendsto_principal.mpr h.regular)
  exact tendsto_comap_iff.mpr (ha.prodMk (h.limit.prodMk_nhds ht))
lemma fixed_event {P : α × ℝ → Prop} (h : ∀ᶠ x in moving l B,P x) :
    ∀ᶠ a in l,∀ᶠ x in fixed a,P x := by
  obtain ⟨V,hV,W,hW,h⟩ := mem_prod_iff.mp h
  filter_upwards [hV] with a ha
  exact eventually_map.mpr ((eventually_ge_atTop (-B)).mono fun u hu => h ⟨ha,hW hu⟩)
lemma fixed_prod {γ : Type} {s : Filter γ} {P : (α × ℝ) × γ → Prop} (h : ∀ᶠ x in moving l B ×ˢ s,P x) :
    ∀ᶠ a in l,∀ᶠ x in fixed a ×ˢ s,P x := by
  obtain ⟨V,hV,W,hW,h⟩ := mem_prod_iff.mp h
  exact (fixed_event hV).mono fun _ hv => mem_prod_iff.mpr ⟨V,hv,W,hW,h⟩
theorem fixed_probes {P : ((α × ℝ) × (ℂ → (ι→ℂ))) → Prop} (h : ∀ᶠ x in probes (moving l B) y N,P x) :
    ∀ᶠ a in l,∀ᶠ x in probes (fixed a) y N,P x := by
  unfold probes at *
  have hh := eventually_comap.mp (eventually_inf_principal.mp h)
  exact (fixed_prod hh).mono fun _ ht => eventually_inf_principal.mpr (eventually_comap.mpr ht)
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamProbe
section -- module Hilbert16.Flags.SeamTerminal
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
lemma norm_complex {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (k : ℕ) :
    ‖iteratedDeriv k g z‖ ≤ ‖iteratedFDeriv ℝ k g z‖ := by
  induction k generalizing g with
  | zero => rw [iteratedDeriv_zero,norm_iteratedFDeriv_zero]
  | succ k ih =>
    let B := ContinuousLinearMap.apply ℝ ℂ (1:ℂ)
    have hB : ‖B‖ ≤ 1 := by
      refine B.opNorm_le_bound zero_le_one fun u => ?_
      simpa [B] using u.le_opNorm (1:ℂ)
    have he : deriv g =ᶠ[𝓝 z] B ∘ fderiv ℝ g := by
      filter_upwards [hg.eventually_analyticAt] with w hw
      rw [comp_apply,hw.differentiableAt.fderiv_restrictScalars ℝ]
      rfl
    rw [iteratedDeriv_succ',← norm_iteratedFDeriv_fderiv]
    refine (ih hg.deriv).trans ?_
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    have hp := B.norm_iteratedFDeriv_comp_left
      ((hg.restrictScalars (𝕜:=ℝ)).fderiv.contDiffAt (n:=k)) le_rfl
    exact hp.trans (mul_le_of_le_one_left (norm_nonneg _) hB)
variable (h : Curves m u φ y N) {F₀ : (ι→ℂ) → ℂ}
include h
lemma Curves.jets : RecedingJets m (lift y) N φ ((ofReal ∘ u)) := by
  refine ⟨h.regular.mono (fun _ hx => hx.1.restrictScalars.contDiffAt),h.limit,fun k hk hN => ?_⟩
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (h.regular.mono fun _ hx => ExpJets.real_complex hx.1 k)
    (tendsto_zero_iff_norm_tendsto_zero.mp (h.stops k hk hN))
theorem Curves.terminal (hF : AnalyticAt ℂ F₀ (lift y)) :
    QuietThrough m ((ofReal ∘ u)) (fun x => F₀ ∘ φ x) (F₀ (lift y)) N := by
  have ht := h.jets.comp hF.restrictScalars.contDiffAt
  have hd := (h.regular.and (h.limit.eventually hF.eventually_analyticAt)).mono fun _ ha => ha.2.comp ha.1.1
  refine ⟨hd,ht.value,fun k hk hN => tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hd.mono fun _ hv => norm_complex hv k) (ht.jets k hk hN)
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamTerminal
section -- module Hilbert16.Flags.SeamCompare
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
variable {l : Filter α} {B : ℝ}
variable {P : (ι→ℂ) → ℂ} {τ : α × ℝ → ℝ}
public def Comparison (e : Filter (α × ℝ)) (y : ι→ℝ) (F : α → (ℂ × (ι → ℂ)) → ℂ) (P : ((ι → ℂ)) → ℂ) (N : ℕ) (τ : α × ℝ → ℝ) : Prop :=
  ∀ᶠ x in probes e y N,∀ k ≤ N,
    ‖iteratedDeriv k (F x.1.1 ∘ arc x.2 - P ∘ x.2) (x.1.2:ℂ)/(k.factorial:ℂ)‖ ≤ τ x.1
lemma Comparison.each (h : Comparison (moving l B) y F P N τ) : ∀ᶠ a in l,Comparison (fixed a) y F P N τ :=
  fixed_probes h
theorem Comparison.observes (h : Comparison e y F P N τ) (hP : AnalyticAt ℂ P (lift y))
    (ht : Tendsto τ e (𝓝 0)) (hf : ∀ᶠ x in (SProd.sprod e (𝓝 y)),AnalyticAt ℂ (F x.1.1) (enter (parameter x))) :
    Observes e y F (P (lift y)) N := by
  intro β m a u φ ha hc
  let U := readArc F a φ
  have hp := hc.terminal hP
  have hh := (hc.probes ha).eventually h
  have hg : ∀ᶠ x in m,AnalyticAt ℂ (U x) (u x:ℂ) := by
    filter_upwards [(hc.reaches ha).eventually hf,hc.enter (a:=a),hc.regular] with x hf he hc
    exact hf.comp_of_eq (analyticAt_id.prod hc.1) he.symm
  have hu (k : ℕ) (hk : k ≤ N) :
      Tendsto (fun x => iteratedDeriv k (U x) (u x:ℂ) - iteratedDeriv k (P ∘ φ x) (u x:ℂ)) m (𝓝 0) := by
    have hj : Tendsto (fun x => iteratedDeriv k (U x - P ∘ φ x) (u x:ℂ)/(k.factorial:ℂ)) m (𝓝 0) :=
      squeeze_zero_norm' (hh.mono fun _ hx => hx k hk) (ht.comp ha)
    have hd := hj.mul_const (k.factorial:ℂ)
    rw [zero_mul] at hd
    refine hd.congr' ?_
    filter_upwards [hg,hp.hol] with x hx hp
    change AnalyticAt ℂ (P ∘ φ x) (u x:ℂ) at hp
    rw [div_mul_cancel₀ _ (by exact_mod_cast k.factorial_ne_zero),iteratedDeriv_sub hx.contDiffAt hp.contDiffAt]
  refine ⟨hg,?_,fun k hk hN => ?_⟩
  · have ht := (hu 0 (by omega)).add hp.limit
    simp only [iteratedDeriv_zero,comp_apply,sub_add_cancel,zero_add] at ht
    exact ht
  have ht := (hu k hN).add (hp.positive k hk hN)
  simp only [speed,comp_apply,sub_add_cancel,zero_add] at ht
  exact ht
theorem Observes.value {c : ℂ} (h : Observes e y F c N) : Tendsto (readField F) (SProd.sprod e (𝓝 y)) (𝓝 c) := by
  let g := fun x : ((α × ℝ) × (ι → ℝ)) => fun _ : ℂ => lift x.2
  have ht : Curves (SProd.sprod e (𝓝 y)) (fun x : ((α × ℝ) × (ι → ℝ)) => x.1.2) g y N := by
    refine ⟨.of_forall fun _ => ⟨analyticAt_const,.of_forall fun _ => rfl⟩,
      (analytic_lift y).continuousAt.tendsto.comp tendsto_snd,fun k hk _ => ?_⟩
    simp [g,iteratedDeriv_const,hk.ne']
    exact tendsto_const_nhds
  exact (h (a:=fun x : ((α × ℝ) × (ι → ℝ)) => x.1.1) tendsto_fst ht).limit
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamCompare
section -- module Hilbert16.Flags.SeamClock
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
variable {l : Filter α} {B : ℝ}
variable {P : (ι→ℂ) → ℂ} {τ : α × ℝ → ℝ}
variable {n : ℕ} {f : Frame α} {L : Layout f l n}
public def clock (L : Layout f l n) (x : α × ℝ) := (L.anchorLog 0 x.1 * Real.exp x.2)⁻¹
lemma clock_active {a : α} {b : Fin (n+1) → ℂ → ℂ} {u : ℝ} :
    (L.realPath a b 0 u)⁻¹ = clock L (a,u) := by
  rw [show L.realPath a b 0 u = L.realPath a (fun _ _ => 0) 0 u from
    congrArg re (L.free_path_independent _ _ _ _ L.zero_free)]
  rw [L.realPath_rule _ (by intros;rfl)]
  simp [Layout.realRule,Layout.slow,L.zero_free,clock]
lemma clock_moving [l.NeBot] (L : Layout f l n) (B : ℝ) : Tendsto (clock L) (moving l B) (𝓝 0) := by
  have h : Tendsto (fun x : α × ℝ => L.anchorLog 0 x.1) (moving l B) atTop :=
    (L.grows_anchorLog 0).comp tendsto_fst
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono' _ ?_ (h.atTop_mul_const (Real.exp_pos (-B))))
  have ht : ∀ᶠ x in moving l B,-B ≤ x.2 := tendsto_snd.eventually (eventually_mem_principal (Ici (-B)))
  filter_upwards [ht,h.eventually_ge_atTop 0] with x hx hp
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) hp
lemma clock_fixed {a : α} (ha : L.FixedAnchor a) : Tendsto (clock L) (fixed a) (𝓝 0) :=
  tendsto_map'_iff.mpr (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.const_mul_atTop (zero_lt_one.trans_le ha.2)))
variable [l.NeBot] (h : Comparison (moving l B) y F P N (clock L)) (hp : AnalyticAt ℂ P (lift y))
  (hf : ∀ᶠ x in moving l B ×ˢ 𝓝 y,AnalyticAt ℂ (F x.1.1) (enter (parameter x)))
include h hp hf
theorem Comparison.both : Observes (moving l B) y F (P (lift y)) N ∧
    ∀ᶠ a in l,Observes (fixed a) y F (P (lift y)) N := by
  refine ⟨h.observes hp (clock_moving L B) hf,?_⟩
  filter_upwards [L.fixed_anchors,h.each,fixed_prod hf] with a ha h hf
  exact h.observes hp (clock_fixed ha) hf
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamClock
section -- module Hilbert16.Flags.SeamRepilot
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
variable {l : Filter α} {B : ℝ}
open Layout.Deck
public def repilot (N d : ℕ) (g : ℂ→((ι → ℂ))) (u : ℝ) : Gaussian.Request ι d :=
  ⟨u,lift (retract (g u)),retract (g u),fun j => if j.val+1 ≤ N then retract (iteratedDeriv (j.val+1) g (u:ℂ)) else 0⟩
public def pilot (N d : ℕ) (y : ι→ℝ) (g : ℂ→((ι → ℂ))) (u : ℝ) := (repilot N d g u).path y 1 0
lemma Curves.repilot (h : Curves m u φ y N) (d : ℕ) :
    Gaussian.Request.Receding (fun x => RealProfile.repilot N d (φ x) (u x)) y 0 m := by
  have hc : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
  refine ⟨hc.continuousAt.tendsto.comp h.limit,tendsto_pi_nhds.mpr fun j => ?_,tendsto_const_nhds,.of_forall fun x => ?_⟩
  · simp only [RealProfile.repilot,Pi.zero_apply]
    split
    · exact hc.continuousAt.tendsto.comp (h.stops (j.val+1) (by omega) ‹_›)
    exact tendsto_const_nhds
  rw [Gaussian.Request.close,(RealProfile.repilot N d (φ x) (u x)).real_taylor rfl]
  simp [RealProfile.repilot]
variable {g : ℂ→ι→ℂ} {b : ℝ} {k d : ℕ} (hg : AnalyticAt ℂ g (b:ℂ))
    (hr : ∀ᶠ t:ℝ in 𝓝 b,lift (retract (g t)) = g t) (hd : N ≤ d)
include hg hr hd
theorem pilot_jet (hk : k ≤ N) : iteratedDeriv k (pilot N d y g b) (b:ℂ) = iteratedDeriv k g (b:ℂ) := by
  let Q := repilot N d g b
  cases k with
  | zero =>
    rw [iteratedDeriv_zero,iteratedDeriv_zero]
    exact (Q.first y 1).trans hr.self_of_nhds
  | succ k =>
    unfold pilot
    rw [Gaussian.Request.complexJet]
    have ht := Q.jet y 1 one_ne_zero ⟨k,hk.trans hd⟩
    simp only [Q,repilot,Fin.val_castAdd,ofReal_re,if_pos hk] at ht
    exact ht.trans (living_jet hg hr _)
theorem compare_jet (hk : k ≤ N) {H : ℂ × (ι→ℂ) → ℂ} (hH : AnalyticAt ℂ H (arc g b)) :
    iteratedDeriv k (H ∘ arc (pilot N d y g b)) (b:ℂ) = iteratedDeriv k (H ∘ arc g) (b:ℂ) := by
  have hv : AnalyticAt ℂ (pilot N d y g b) (b:ℂ) := (repilot N d g b).analytic y 1 0 _
  have ht (j) (hj : j ≤ N) := pilot_jet (y:=y) hg hr hd hj
  by_cases hz : k=0
  · subst k
    have he := ht 0 (Nat.zero_le _)
    simp only [iteratedDeriv_zero] at he ⊢
    simp only [comp_apply,arc,he]
  have he := DiscEstimate.arc_contact hv hg hH (Nat.pos_of_ne_zero hz)
    (fun j hj => ht j (hj.le.trans hk))
  rw [ht k hk,sub_self,show ((0:ℂ),(0:((ι → ℂ))))=0 from rfl,map_zero] at he
  exact sub_eq_zero.mp he
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamRepilot
section -- module Hilbert16.Flags.SeamBound
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
variable {l : Filter α} {B : ℝ}
variable {P : (ι→ℂ) → ℂ} {τ : α × ℝ → ℝ}
variable {n : ℕ} {f : Frame α} {L : Layout f l n}
variable {d : ℕ}
open DiscEstimate
public def Bounds (L : Layout f l n) (B : ℝ) (y : ι → ℝ) (F : α→(ℂ × (ι → ℂ))→ℂ) (P : ((ι → ℂ))→ℂ) (N d : ℕ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {a : β→α} {Q : β→Gaussian.Request ι d},
    Tendsto a m l → (∀ᶠ x in m,-B ≤ (Q x).place.re) → (∀ x,(Q x).place.im=0) →
    Gaussian.Request.Receding Q y 0 m → ∀ᶠ x in m,
      TinyJet (F (a x) ∘ arc ((Q x).path y 1 0) - P ∘ (Q x).path y 1 0) N
        (clock L (a x,(Q x).place.re)) ((Q x).place.re:ℂ)
lemma Bounds.comparison (h : Bounds L B y F P N d) (hd : N ≤ d)
    (hf : ∀ᶠ x in moving l B ×ˢ 𝓝 y,AnalyticAt ℂ (F x.1.1) (enter (parameter x)))
    (hp : AnalyticAt ℂ P (lift y)) : Comparison (moving l B) y F P N (clock L) := by
  let m := probes (moving l B) y N
  let a : ((α × ℝ) × (ℂ → (ι→ℂ))) → α := fun x => x.1.1
  let u : ((α × ℝ) × (ℂ → (ι→ℂ))) → ℝ := fun x => x.1.2
  let Q : ((α × ℝ) × (ℂ → (ι→ℂ))) → Gaussian.Request ι d := fun x => repilot N d x.2 (u x)
  change ∀ᶠ x in m,_
  rcases m.eq_or_neBot with hm|hm
  · rw [hm];exact eventually_bot
  have ha : Tendsto (fun x => (a x,u x)) m (moving l B) := positions
  have hg : Curves m u Prod.snd y N := arcs
  have hh : ∀ᶠ x in moving l B,-B ≤ x.2 := tendsto_snd.eventually (eventually_mem_principal (Ici (-B)))
  have hv := h (m:=m) (a:=a) (Q:=Q) (tendsto_fst.comp ha) (ha.eventually hh) (fun _ => rfl) (hg.repilot d)
  filter_upwards [hv,hg.regular,(hg.reaches ha).eventually hf,hg.enter (a:=a),hg.limit.eventually hp.eventually_analyticAt]
    with x hx hr hf he hp k hk
  rw [he] at hf
  let H := F (a x) - P ∘ Prod.snd
  have hH : AnalyticAt ℂ H (arc x.2 (u x)) := hf.sub (hp.comp_of_eq analyticAt_snd rfl)
  have ht := compare_jet (y:=y) hr.1 hr.2 hd hk hH
  change ‖iteratedDeriv k (H ∘ arc x.2) (u x:ℂ)/(k.factorial:ℂ)‖ ≤ _
  rw [←ht]
  exact hx.coeff k hk
variable {Y' : Type} {A B' U p : ℝ} {drift : Option ℝ} {T : L.Moving m A B' U p drift}
  {D : Transfer.Tree n Y' (n+1)} {X : ℕ → β × ℂ → Transfer.Point n Y'} {k : ℕ}
lemma read_estimate (hs : T.SeamBound X k D N) (ht : ∀ᶠ x in m,T.a x = a x ∧ T.stage k x ≤ u x)
    (he : ∀ᶠ x in m,Layout.Moving.sectionAt x (D.root ∘ X (n+1) - fun z => D.centerValue (X 0 z).2)
        =ᶠ[𝓝 (u x:ℂ)] (readArc F a φ x - P ∘ φ x))
    (hf : ∀ᶠ x in m,AnalyticAt ℂ (readArc F a φ x - P ∘ φ x) (u x:ℂ)) :
    ∀ᶠ x in m,TinyJet (readArc F a φ x - P ∘ φ x) N (clock L (a x,u x)) (u x:ℂ) := by
  filter_upwards [hs,ht,he,hf] with x hs ht he hf
  have hh := (hs _ ht.2 (hf.congr he.symm)).congr he he.eq_of_nhds
  have hc : (T.val 0 (x,u x))⁻¹ = clock L (a x,u x) := by
    rw [←ht.1]
    exact clock_active
  rwa [hc] at hh
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamBound
section -- module Hilbert16.Flags.SeamTrial
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
public def along (v : ι→ℝ) (g : ℂ→((ι → ℂ))) (z : V) := displace v (arc g z.1,z.2)
public def trial (v : ι→ℝ) (g : ℂ→((ι → ℂ))) (H : (ℂ × (ι → ℂ)) → ℂ) := H ∘ along v g
variable {g : ℂ→ι→ℂ} {z : V} {H : ℂ × (ι→ℂ) → ℂ}
lemma along_analytic (hg : AnalyticAt ℂ g z.1) : AnalyticAt ℂ (along v g) z :=
  (move_analytic _).comp ((analyticAt_fst.prod (hg.comp analyticAt_fst)).prod analyticAt_snd)
lemma slot_analytic {w : (ℂ × (ι → ℂ))} (h : AnalyticAt ℂ H w) (j : ℕ) : AnalyticAt ℂ ((partialSlot v)^[j] H) w := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [iterate_succ_apply']
    exact ((ContinuousLinearMap.apply ℂ ℂ (direction v)).analyticAt _).comp ih.fderiv
lemma trial_deriv (hg : AnalyticAt ℂ g z.1) (h : AnalyticAt ℂ H (along v g z)) :
    dy (trial v g H) z = partialSlot v H (along v g z) := by
  have ht : AnalyticAt ℂ (trial v g H) z := h.comp (along_analytic hg)
  exact (vertical_eq ht).symm.trans (vertical_trial h)
lemma trial_jet (hg : AnalyticAt ℂ g z.1) (h : AnalyticAt ℂ H (along v g z)) (j : ℕ) :
    mix (trial v g H) 0 j =ᶠ[𝓝 z] trial v g ((partialSlot v)^[j] H) := by
  induction j with
  | zero => exact .rfl
  | succ j ih =>
    have hu := (along_analytic (v:=v) hg).continuousAt.tendsto
    filter_upwards [eventually_eventually_nhds.mpr ih,(continuous_fst.tendsto _).eventually hg.eventually_analyticAt,
       hu.eventually h.eventually_analyticAt] with w he hg h
    have he' : mix (trial v g H) 0 j =ᶠ[𝓝 w] trial v g ((partialSlot v)^[j] H) := he
    rw [iterate_succ_apply']
    exact (DFunLike.congr_fun he'.fderiv_eq _).trans (trial_deriv hg (slot_analytic h j))
omit [Fintype ι] in
lemma along_shift (w : ℂ) (t : β→ℝ) (x : β) :
    along v (φ x) (w,(t x:ℂ)) = arc (shiftArc v φ t x) w := by
  simp [along,displace,arc,direction,shiftArc,Prod.smul_mk,Prod.mk_add_mk]
public structure Senses (e : Filter (α × ℝ)) (y v : ι→ℝ) (F : α→(ℂ × (ι → ℂ))→ℂ) (N : ℕ) : Prop where
  regular : RealField e y F
  orders : ∀ j ≤ N,∃ c,Observes e y (slot v F j) c (N-j)
variable (hs : Senses e y v F N) (ha : Tendsto (fun x => (a x,u x)) m e) (h : Curves m u φ y N)
  {t : β→ℝ} {r : β→ℂ→ℂ} (ht : Tendsto t m (𝓝 0)) (hr : ∀ᶠ x in m,r x (u x) = t x)
include hs ha h ht hr
theorem Senses.slow : SlowThrough m ((ofReal ∘ u)) r ((fun x => trial v (φ x) (F (a x)))) N := by
  have he := h.shift (v:=v) ht
  have hh : ∀ᶠ x in m,AnalyticAt ℂ (F (a x)) (along v (φ x) (u x, r x (u x))) := by
    filter_upwards [hr,(he.reaches ha).eventually hs.regular,he.enter (a:=a)] with x hr hx hv
    rw [hr,along_shift,←hv]
    exact hx.1
  refine SlowThrough.of_slices ?_ ?_
  · filter_upwards [hh,h.regular] with x hh hp
    exact hh.comp (along_analytic hp.1)
  intro j hj
  obtain ⟨c,hc⟩ := hs.orders j hj
  refine ⟨c,(hc ha (he.weaken (Nat.sub_le ..))).congr ?_⟩
  filter_upwards [hh,h.regular,hr] with x hh hp hr
  have hq := trial_jet hp.1 hh j
  have hz : Tendsto (fun w : ℂ => (w,r x (u x))) (𝓝 (u x:ℂ)) (𝓝 ((u x:ℂ),r x (u x))) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hz.eventually hq] with w hw
  change _ = mix _ 0 j (w,r x (u x))
  rw [hw,trial,comp_apply,hr,along_shift]
  rfl
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamTrial
section -- module Hilbert16.Flags.SeamMeasured
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
variable {l : Filter α} {B : ℝ}
variable {P : (ι→ℂ) → ℂ} {τ : α × ℝ → ℝ}
variable {n : ℕ} {f : Frame α} {L : Layout f l n}
variable {d : ℕ}
open DiscEstimate
variable {b c : ℝ} [l.NeBot]
public structure Measured (L : Layout f l n) (B : ℝ) (y : ι→ℝ) (F : α→(ℂ × (ι → ℂ))→ℂ) (c : ℂ) (N : ℕ) : Prop where
  analytic : ∀ᶠ x in moving l B ×ˢ 𝓝 y,AnalyticAt ℂ (F x.1.1) (enter (parameter x))
  estimate : ∃ P : ((ι → ℂ)) → ℂ,AnalyticAt ℂ P (lift y) ∧ P (lift y)=c ∧ ∃ d ≥ N,Bounds L B y F P N d
lemma Measured.both {c : ℂ} (h : Measured L B y F c N) : Observes (moving l B) y F c N ∧
    ∀ᶠ a in l,Observes (fixed a) y F c N := by
  obtain ⟨P,hP,rfl,d,hd,hb⟩ := h.estimate
  exact (hb.comparison hd h.analytic hP).both hP h.analytic
public structure Readable (L : Layout f l n) (B : ℝ) (y v : ι→ℝ) (F : α→(ℂ × (ι → ℂ))→ℂ) (N : ℕ) : Prop where
  regular : RealField (moving l B) y F
  jet : ∀ j ≤ N,∃ c,Measured L B y (slot v F j) c (N-j)
lemma Readable.both (h : Readable L B y v F N) :
    Senses (moving l B) y v F N ∧ ∀ᶠ a in l,Senses (fixed a) y v F N := by
  constructor
  · refine ⟨h.regular,fun j hj => ?_⟩
    obtain ⟨c,h⟩ := h.jet j hj
    exact ⟨c,h.both.1⟩
  have ht : ∀ᶠ a in l,∀ j ≤ N,∃ c,Observes (fixed a) y (slot v F j) c (N-j) := by
    simp_rw [←Finset.mem_Iic]
    refine (eventually_all_finset _).mpr fun j hj => ?_
    obtain ⟨c,h⟩ := h.jet j (Finset.mem_Iic.mp hj)
    exact h.both.2.mono fun _ ht => ⟨c,ht⟩
  exact ((fixed_prod h.regular).and ht).mono fun _ hh => ⟨hh.1,hh.2⟩
theorem Readable.of_slot {C : ℕ → ℂ} (hr : RealField (moving l B) y F)
    (hj : ∀ j ≤ N,∃ P : ((ι → ℂ)) → ℂ,AnalyticAt ℂ P (lift y) ∧ P (lift y)=C j ∧
      ∃ d ≥ N-j,Bounds L B y (slot v F j) P (N-j) d) : Readable L B y v F N :=
  ⟨hr,fun j hk => ⟨C j,hr.mono (fun _ ht => slot_analytic ht.1 j),hj j hk⟩⟩
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamMeasured
section -- module Hilbert16.Flags.SeamBranch
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {F G : α → ℂ × (ι→ℂ) → ℂ} {c : ℝ}
public structure Pivot (e : Filter (α × ℝ)) (y v : ι→ℝ) (F : α → (ℂ × (ι → ℂ)) → ℂ) (c : ℝ) : Prop where
  regular : RealField e y F
  value : Tendsto (readField F) (e ×ˢ 𝓝 y) (𝓝 0)
  speed : Tendsto (readField fun a => partialSlot v (F a)) (e ×ˢ 𝓝 y) (𝓝 (c:ℂ))
  unit : c ≠ 0
public def scalar (v : ι→ℝ) (F : α → (ℂ × (ι → ℂ)) → ℂ) (x : ((α × ℝ) × (ι → ℝ))) := real v F x.1.1 (parameter x)
public def next (v : ι→ℝ) (F : α → (ℂ × (ι → ℂ)) → ℂ) (a : α) (x : (ℂ × (ι → ℂ))) := displace v (x,root v F a x)
public def forward (v : ι→ℝ) (F : α → (ℂ × (ι → ℂ)) → ℂ) (x : ((α × ℝ) × (ι → ℝ))) := offset v (x,scalar v F x)
public def inheritField (v : ι→ℝ) (F G : α → (ℂ × (ι → ℂ)) → ℂ) (a : α) := G a ∘ next v F a
variable (h : Pivot e y v F c)
include h
private theorem pivot_moves :
    let H := fun x : ((α × ℝ) × (ι → ℝ)) => jointTrial v (F x.1.1)
    (∀ᶠ z in ((SProd.sprod e (𝓝 y))) ×ˢ 𝓝 (0:ℝ),RealAlong (H z.1) enter (parameter z.1) z.2) ∧
    Tendsto (fun z : ((α × ℝ) × (ι → ℝ)) × ℝ => verticalD (H z.1) (enter (parameter z.1),z.2)) (((SProd.sprod e (𝓝 y))) ×ˢ 𝓝 (0:ℝ)) (𝓝 (c:ℂ)) ∧
    Tendsto (fun x => H x (enter (parameter x),((0:ℝ):ℂ))) (SProd.sprod e (𝓝 y)) (𝓝 0) := by
  let H := fun x : ((α × ℝ) × (ι → ℝ)) => jointTrial v (F x.1.1)
  have hd := (offset_continuous (e:=e) (y:=y) (v:=v)).eventually h.regular
  have ha : ∀ᶠ z in ((SProd.sprod e (𝓝 y))) ×ˢ 𝓝 (0:ℝ),RealAlong (H z.1) enter (parameter z.1) z.2 := by
    filter_upwards [hd] with z hz
    rw [offset_parameter] at hz
    exact hz.along
  have hb : Tendsto (fun z : ((α × ℝ) × (ι → ℝ)) × ℝ => verticalD (H z.1) (enter (parameter z.1),z.2)) (((SProd.sprod e (𝓝 y))) ×ˢ 𝓝 (0:ℝ)) (𝓝 (c:ℂ)) := by
    refine (h.speed.comp (offset_continuous (v:=v))).congr' ?_
    filter_upwards [hd] with z hz
    have ht := hz.1
    rw [offset_parameter,enter_move] at ht
    simp only [comp_apply,readField,offset_parameter,enter_move,H]
    exact (vertical_trial ht).symm
  have hc : Tendsto (fun x => H x (enter (parameter x),((0:ℝ):ℂ))) (SProd.sprod e (𝓝 y)) (𝓝 0) := by
    simp only [H,jointTrial,comp_apply,ofReal_zero,displace,zero_smul,add_zero]
    exact h.value
  exact ⟨ha,hb,hc⟩
theorem Pivot.branch : Tendsto (scalar v F) (SProd.sprod e (𝓝 y)) (𝓝 0) ∧
    (∀ᶠ x in (SProd.sprod e (𝓝 y)),Branch (jointTrial v (F x.1.1)) (enter (parameter x)) ((scalar v F) x) ((root v F) x.1.1) ∧
       (root v F) x.1.1 ∘ enter =ᶠ[𝓝 (parameter x)] ofReal ∘ real v F x.1.1) ∧
    ∀ᶠ z in ((SProd.sprod e (𝓝 y))) ×ˢ 𝓝 (0:ℝ),readField F (offset v z)=0 → z.2=(scalar v F) z.1  := by
  have ho := complex_branch (l:=(SProd.sprod e (𝓝 y))) (E:=(ℂ × (ι → ℂ))) (X:=(ℝ × (ι → ℝ))) (c:=c) (a:=parameter) (f:=fun x : ((α × ℝ) × (ι → ℝ)) => jointTrial v (F x.1.1))
    (b:=0) enter leave leave_enter h.unit (pivot_moves h).1 (pivot_moves h).2.1 (pivot_moves h).2.2
  refine ⟨ho.1,ho.2.1,?_⟩
  filter_upwards [ho.2.2] with z hz he
  rw [readField,offset_parameter,enter_move] at he
  apply hz
  unfold jointTrial
  exact he
lemma Pivot.forward : Tendsto (forward v F) (SProd.sprod e (𝓝 y)) (SProd.sprod e (𝓝 y)) :=
  (offset_continuous (v:=v)).comp (tendsto_id.prodMk h.branch.1)
lemma Pivot.fixed : ∀ᶠ x in (SProd.sprod e (𝓝 y)), next v F x.1.1 (enter (parameter x)) = enter (parameter (RealProfile.forward v F x)) := by
  filter_upwards [h.branch.2.1] with x hx
  rw [RealProfile.forward,offset_parameter,enter_move,next,hx.1.value]
lemma Pivot.realField : RealField e y (root v F) :=
  h.branch.2.1.mono fun _ hx => ⟨hx.1.analytic,hx.2.mono fun _ he => congrArg im he⟩
lemma Pivot.inherit (hg : RealField e y G) : RealField e y (inheritField v F G) := by
  filter_upwards [h.branch.2.1,h.forward.eventually hg,h.fixed] with x hx hg he
  let H := next v F x.1.1
  let w := parameter x
  have hf : AnalyticAt ℂ H (enter w) := (move_analytic _).comp (analyticAt_id.prod hx.1.analytic)
  refine ⟨hg.1.comp_of_eq hf he,?_⟩
  have ht : Tendsto (leave ∘ H ∘ enter) (𝓝 w) (𝓝 (parameter (RealProfile.forward v F x))) := by
    have hh := leave.continuous.continuousAt.comp (hf.continuousAt.comp enter.continuous.continuousAt)
    change ContinuousAt (leave ∘ H ∘ enter) w at hh
    simpa only [comp_apply,H,w,he,leave_enter] using hh.tendsto
  filter_upwards [ht.eventually hg.2,hx.2] with t ht he
  change (G x.1.1 (enter (leave (H (enter t))))).im=0 at ht
  change (G x.1.1 (H (enter t))).im=0
  have ha : H (enter t) = enter (realMove v (t,real v F x.1.1 t)) := by
    rw [enter_move];exact congrArg (fun z => displace v (enter t,z)) he
  rwa [ha,leave_enter,←ha] at ht
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamBranch
section -- module Hilbert16.Flags.SeamTransport
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
variable {c : ℝ} (hf : Pivot e y v F c) (hs : Senses e y v F N)
  (ha : Tendsto (fun x => (a x,u x)) m e) (h : Curves m u φ y N)
include hf ha h
lemma Pivot.agrees : ∀ᶠ x in m,(readArc (root v F) a φ) x (u x) = ((scalar v F ∘ testPoint a u φ)) x := by
  filter_upwards [(h.reaches ha).eventually hf.branch.2.1,h.enter (a:=a)] with x hx he
  rw [readArc,comp_apply,←he]
  exact hx.1.value
lemma Pivot.at_root : ∀ᶠ x in m, along v (φ x) (u x,(readArc (root v F) a φ) x (u x)) = enter (parameter (RealProfile.forward v F ((testPoint a u φ) x))) := by
  filter_upwards [hf.agrees ha h,h.enter (a:=a)] with x hx he
  rw [RealProfile.forward,offset_parameter,enter_move,along,he,hx]
  rfl
lemma Pivot.zero_arc : ∀ᶠ x in m,read (((fun x => trial v (φ x) (F (a x)))) x) ((readArc (root v F) a φ) x) =ᶠ[𝓝 (u x:ℂ)] 0 := by
  filter_upwards [(h.reaches ha).eventually hf.branch.2.1,h.enter (a:=a),h.regular] with x hx he hp
  have ht : Tendsto (arc (φ x)) (𝓝 (u x:ℂ)) (𝓝 (enter (parameter ((testPoint a u φ) x)))) := by
    rw [he]
    exact continuousAt_id.prodMk hp.1.continuousAt
  exact ht.eventually hx.1.zero
include hs
theorem Pivot.quiet : QuietThrough m ((ofReal ∘ u)) (readArc (root v F) a φ) 0 N := by
  have ht := hf.branch.1.comp (h.reaches ha)
  refine QuietThrough.solve (hs.slow ha h ht (hf.agrees ha h))
    ((hf.realField.arcs h ha).mono fun _ hx => hx.1)
    (ofReal_ne_zero.mpr hf.unit) ?_ (hf.zero_arc ha h) ?_
  · have hz := hf.forward.comp (h.reaches ha)
    refine (hf.speed.comp hz).congr' ?_
    filter_upwards [hf.at_root ha h,hz.eventually hf.regular,h.regular] with x hx hv hp
    change Regular (F (a x)) (parameter (RealProfile.forward v F ((testPoint a u φ) x))) at hv
    change partialSlot v (F (a x)) _ = _
    have ha := hv.1
    rw [←hx] at ha
    exact ((trial_deriv hp.1 ha).trans (congrArg (partialSlot v (F (a x))) hx)).symm
  have hv := (continuous_ofReal.tendsto 0).comp ht
  rw [ofReal_zero] at hv
  exact hv.congr' ((hf.agrees ha h).mono fun _ hx => hx.symm)
omit ha h
theorem Pivot.observes : Observes e y (root v F) 0 N := fun ha h => hf.quiet hs ha h
theorem Pivot.observes_inherit {d : ℂ} (hg : Senses e y v G N)
    (hd : Tendsto (readField G) (SProd.sprod e (𝓝 y)) (𝓝 d)) : Observes e y (inheritField v F G) d N := by
  intro β m a u φ ha h
  have ht := hf.branch.1.comp (h.reaches ha)
  refine (hf.quiet hs ha h).apply (hg.slow ha h ht (hf.agrees ha h)) ?_
  refine (hd.comp (hf.forward.comp (h.reaches ha))).congr' ?_
  exact (hf.at_root ha h).mono fun x hx => congrArg (G (a x)) hx.symm
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamTransport
section -- module Hilbert16.Flags.SeamState
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
variable {l : Filter α} {B : ℝ}
variable {P : (ι→ℂ) → ℂ} {τ : α × ℝ → ℝ}
variable {n : ℕ} {f : Frame α} {L : Layout f l n}
variable {d : ℕ}
open DiscEstimate
variable {b c : ℝ}
variable {κ : Type} [Fintype κ] {g : α→ℂ × (ι→ℂ) → κ→ℂ} {y' : κ→ℝ}
open Layout.Deck
public def state (g : α → (ℂ × (ι → ℂ)) → κ→ℂ) (a : β→α) (φ : β→ℂ→((ι → ℂ))) (x : β) := g (a x) ∘ arc (φ x)
public def project (g : α → (ℂ × (ι → ℂ)) → κ→ℂ) (j : κ) (a : α) (w : (ℂ × (ι → ℂ))) := g a w j
public structure State (e : Filter (α × ℝ)) (y : ι→ℝ) (g : α→(ℂ × (ι → ℂ))→κ→ℂ) (y' : κ→ℝ) (N : ℕ) : Prop where
  field : ∀ i,RealField e y (project g i)
  quiet : ∀ i,Observes e y (project g i) (y' i) N
theorem State.curves (hg : State e y g y' N) (h : Curves m u φ y N) (ha : Tendsto (fun x => (a x,u x)) m e) :
    Curves m u (state g a φ) y' N := by
  have hs i := hg.quiet i ha h
  have hv : ∀ᶠ x in m,AnalyticAt ℂ (state g a φ x) (u x:ℂ) ∧
      ∀ᶠ t:ℝ in 𝓝 (u x),lift (retract (state g a φ x t))=state g a φ x t := by
    filter_upwards [eventually_all.mpr fun j => (hg.field j).arcs h ha] with x hh
    refine ⟨AnalyticAt.pi (fun j => (hh j).1),?_⟩
    filter_upwards [eventually_all.mpr fun j => (hh j).2] with t ht
    exact funext fun j => Complex.ext rfl (ht j).symm
  refine ⟨hv,tendsto_pi_nhds.mpr (fun j => (hs j).limit),fun k hk hN => tendsto_pi_nhds.mpr fun j => ?_⟩
  exact ((hs j).positive k hk hN).congr' (hv.mono fun _ hx => project_jet hx.1 j k)
lemma State.seam (hg : ∀ N,State (moving l B) y g y' N) (ha : Tendsto a m l)
    (h : SeamJets m B y φ) : SeamJets m B y' (state g a φ) := by
  let x : β × ℂ → α := a ∘ Prod.fst
  let w : β × ℂ → ℝ := re ∘ Prod.snd
  have ht : Tendsto (fun z => (x z,w z)) (late m B) (moving l B) :=
    (ha.comp late.far).prodMk (tendsto_principal.mpr late.low)
  have hs (N) : Curves (late m B) w (state g x (φ ∘ Prod.fst)) y' N :=
    (hg N).curves ⟨h.regular,h.limit,fun k hk _ => h.jets k hk⟩ ht
  exact ⟨(hs 0).regular,(hs 0).limit,fun k hk => (hs k).stops k hk le_rfl⟩
lemma State.ray {x : α} {ψ : ℂ→((ι → ℂ))} (hg : State (fixed x) y g y' N) (h : RayJets y ψ N) :
    RayJets y' (g x ∘ arc ψ) N := by
  have ht : Curves (atTop:Filter ℝ) id (fun _ => ψ) y N := ⟨h.regular,h.limit,h.jets⟩
  have hv := hg.curves (a:=fun _ => x) ht tendsto_map
  exact ⟨hv.regular,hv.limit,hv.stops⟩
theorem State.rays (hg : ∀ᶠ x in l,State (fixed x) y g y' N) (ha : Tendsto a m l)
    (h : ∀ᶠ x in m,RayJets y (φ x) N) : ∀ᶠ x in m,RayJets y' (state g a φ x) N := by
  filter_upwards [ha.eventually hg,h] with x hg h
  exact hg.ray h
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamState
section -- module Hilbert16.Flags.GaussianSeam
noncomputable section
open Function Filter Set Topology Complex Metric
open scoped ComplexConjugate
namespace Hilbert16.Flags.Gaussian.Request
open Complexify Layout.Deck
variable {α β ι : Type} [Fintype ι] {d n : ℕ} (q : Request ι d) (y : ι→ℝ)
omit [Fintype ι] in
lemma path_real (u : ℝ) : lift (retract (q.path y 1 0 u)) = q.path y 1 0 u := by
  have h := q.symmetric y 1 0 (u:ℂ)
  rw [conj_ofReal] at h
  exact funext fun i => conj_eq_iff_re.mp (congrFun h.symm i)
lemma path_regular (u : ℝ) : AnalyticAt ℂ (q.path y 1 0) (u:ℂ) ∧
    ∀ᶠ w:ℝ in 𝓝 u,lift (retract (q.path y 1 0 w))=q.path y 1 0 w :=
  ⟨q.analytic y 1 0 _,.of_forall (q.path_real y)⟩
omit [Fintype ι] in
lemma path_returns (k : ℕ) :
    Tendsto (fun u:ℝ => q.path y 1 k u) atTop (𝓝 (if k=0 then lift y else 0)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  simpa only [path,scalar,Data.base,ite_apply,Complexify.lift,Pi.zero_apply] using
    (q.scalar y 1 i).returns k one_pos one_pos
theorem rayJets (N : ℕ) : RayJets y (q.path y 1 0) N := by
  refine ⟨.of_forall (q.path_regular y),by simpa using q.path_returns y 0,fun k hk _ => ?_⟩
  simpa only [complexJet,if_neg hk.ne'] using q.path_returns y k
variable {y} {Q : β→Request ι d} {m : Filter β} {C : ℝ} (h : Receding Q y C m)
include h
theorem Receding.seamJets (B : ℝ) : SeamJets m B y (fun x => (Q x).path y 1 0) := by
  have hs (k : ℕ) : Tendsto (fun x : β × ℂ => (Q x.1).path y 1 k x.2.re)
      (late m B) (𝓝 (if k=0 then lift y else 0)) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [late.far.eventually (h.uniform k he)] with x hx
    rw [dist_eq_norm]
    exact hx _ (by simp)
  refine ⟨.of_forall fun x => (Q x.1).path_regular y x.2.re,by simpa using hs 0,fun k hk => ?_⟩
  simpa only [complexJet,if_neg hk.ne'] using hs k
variable {l : Filter α} {f : Frame α} {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ}
  (T : L.Moving m A B U p drift) {P : (ι→ℂ)→ℂ}
lemma Receding.pilot (hp : AnalyticAt ℂ P (lift y)) :
    T.Pilot (fun x => P ((Q x.1).path y 1 0 x.2)) (P (lift y)) := by
  refine ⟨1,⟨one_pos,le_rfl⟩,fun ε he => ?_⟩
  have ht := hp.continuousAt.tendsto.eventually (closedBall_mem_nhds (P (lift y)) he)
  filter_upwards [(T.anchor _ _).eventually (h.in_strip (hp.eventually_analyticAt.and ht))]
    with x hx w hw
  have hz : |w.im| ≤ 1 := by
    simpa using (abs_im_le_norm (w-(x.2.re:ℂ))).trans
      (show ‖w-(x.2.re:ℂ)‖ ≤ 1 by simpa only [mem_closedBall,dist_eq_norm] using hw)
  obtain ⟨ha,hb⟩ := hx w hz
  exact ⟨ha.comp ((Q x.1).analytic y 1 0 w),by simpa only [mem_closedBall,dist_eq_norm] using hb⟩
end Hilbert16.Flags.Gaussian.Request
end
end -- module Hilbert16.Flags.GaussianSeam
section -- module Hilbert16.Flags.SeamInduction
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
variable {l : Filter α} {B : ℝ}
variable {P : (ι→ℂ) → ℂ} {τ : α × ℝ → ℝ}
variable {n : ℕ} {f : Frame α} {L : Layout f l n}
variable {d : ℕ}
open DiscEstimate
variable {b c : ℝ}
variable {κ : Type} [Fintype κ] {g : α→ℂ × (ι→ℂ) → κ→ℂ} {y' : κ→ℝ}
open Layout.Deck
public def inheritState (v : ι→ℝ) (F : α→(ℂ × (ι → ℂ))→ℂ) (g : α→(ℂ × (ι → ℂ))→κ→ℂ) (a : α) := g a ∘ next v F a
public structure Extension (e : Filter (α × ℝ)) (y v : ι→ℝ) (F : α→(ℂ × (ι → ℂ))→ℂ) (c : ℝ)
    (g : α→(ℂ × (ι → ℂ))→κ→ℂ) (y' : κ→ℝ) (N : ℕ) : Prop where
  pivot : Pivot e y v F c
  scalar : Senses e y v F N
  fields : ∀ i,Senses e y v (project g i) N
  values : ∀ i,Tendsto (readField (project g i)) (e ×ˢ 𝓝 y) (𝓝 (y' i:ℂ))
omit [Fintype κ] in
lemma Extension.state (h : Extension e y v F c g y' N) : State e y (inheritState v F g) y' N :=
  ⟨fun i => h.pivot.inherit (h.fields i).regular,fun i => h.pivot.observes_inherit h.scalar (h.fields i) (h.values i)⟩
public def extra (v : ι→ℝ) (F : α→(ℂ × (ι → ℂ))→ℂ) (g : α→(ℂ × (ι → ℂ))→κ→ℂ) (a : α) (w : (ℂ × (ι → ℂ))) (j : Option κ) :=
  j.elim (root v F a w) (inheritState v F g a w)
lemma Extension.extra (h : Extension e y v F c g y' N) :
    State e y (RealProfile.extra v F g) (fun j => j.elim 0 y') N := by
  constructor
  · rintro (_|i)
    · exact h.pivot.realField
    exact h.state.field i
  rintro (_|i)
  · exact h.pivot.observes h.scalar
  exact h.state.quiet i
public structure Preparation (L : Layout f l n) (B : ℝ) (y v : ι→ℝ) (F : α→(ℂ × (ι → ℂ))→ℂ) (c : ℝ)
    (g : α→(ℂ × (ι → ℂ))→κ→ℂ) (y' : κ→ℝ) : Prop where
  value : Measured L B y F 0 0
  speed : Measured L B y (fun a => partialSlot v (F a)) c 0
  unit : c ≠ 0
  values : ∀ i,Measured L B y (project g i) (y' i) 0
  scalar : ∀ N,Readable L B y v F N
  fields : ∀ i N,Readable L B y v (project g i) N
variable [l.NeBot] (h : Preparation L B y v F c g y')
include h
theorem Preparation.extensions (N : ℕ) : Extension (moving l B) y v F c g y' N ∧
    ∀ᶠ a in l,Extension (fixed a) y v F c g y' N := by
  have hp := (h.scalar N).both
  have he := h.value.both
  have ht := h.speed.both
  have hs i := (h.fields i N).both
  have hu i := (h.values i).both
  refine ⟨⟨⟨hp.1.regular,Observes.value he.1,Observes.value ht.1,h.unit⟩,hp.1,fun i => (hs i).1,fun i => Observes.value (hu i).1⟩,?_⟩
  filter_upwards [hp.2,he.2,ht.2,eventually_all.mpr (fun i => (hs i).2),eventually_all.mpr (fun i => (hu i).2)]
    with x hp he ht hs hu
  exact ⟨⟨hp.regular,he.value,ht.value,h.unit⟩,hp,hs,fun j => Observes.value (hu j)⟩
variable (ha : Tendsto a m l)
include ha
theorem Preparation.seam (hp : SeamJets m B y φ) :
    SeamJets m B y' (state (inheritState v F g) a φ) :=
  State.seam (fun N => (h.extensions N).1.state) ha hp
theorem Preparation.rays (hp : ∀ᶠ x in m,RayJets y (φ x) N) :
    ∀ᶠ x in m,RayJets y' (state (inheritState v F g) a φ x) N :=
  State.rays ((h.extensions N).2.mono fun _ he => he.state) ha hp
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamInduction
section -- module Hilbert16.Flags.SeamGraph
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
public def onState (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) (a : α) (w : (ℂ × (ι → ℂ))) :=
  L.jointPoint bg a (w.1,g a w)
public def field (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) (D : Tree n ((ι → ℂ)) (n+1)) (a : α) :=
  D.root ∘ onState L bg g a
public def Solved (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (P : Profile n ι)
    (a : α) (x : (ℂ × (ι → ℂ))) (b : ((ι → ℂ))) :=
  b-x.2 ∈ P.offsets ∧ P.solves (n+1) (L.jointPoint bg a (x.1,b))
omit [Fintype ι] in
lemma solved_iff (x : (ℂ × (ι → ℂ))) (b : ((ι → ℂ))) :
    Solved L bg P a x b ↔ P.Root L bg (n+1) (L.jointPoint bg a x) b := by
  obtain ⟨z,t⟩ := x
  rw [Profile.Root,Profile.point,L.joint_rebuild]
  rfl
omit [Fintype ι] in
@[simp] lemma displace_fst (p : (ℂ × (ι → ℂ)) × ℂ) : (displace v p).1=p.1.1 := by
  change p.1.1+p.2*(0:ℂ)=p.1.1
  simp
omit [Fintype ι] in
@[simp] lemma displace_snd (p : (ℂ × (ι → ℂ)) × ℂ) : (displace v p).2=p.1.2+p.2 • lift v := rfl
omit [Fintype ι] in
lemma Solved.step {t : ℂ} {b : ι→ℂ}
    (h : Solved L bg P a (displace v (w,t)) b)
    (hz : D.root (L.jointPoint bg a (w.1,b))=0) :
    Solved L bg (P.step (lift v) D) a w b := by
  simp only [Solved,displace_fst,displace_snd] at h
  exact ⟨⟨t,by rw [sub_sub];exact h.1⟩,h.2,by rwa [Tree.centralBranch_self]⟩
public structure Chart (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (P : Profile n ι)
    (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) (a : α) (w : (ℂ × (ι → ℂ))) : Prop where
  analytic : AnalyticAt ℂ (g a) w
  graph : ∀ᶠ p : (ℂ × (ι → ℂ)) × ((ι → ℂ)) in 𝓝 (w,g a w),Solved L bg P a p.1 p.2 ↔ p.2=g a p.1
lemma Chart.here (h : Chart L bg P g a w) : Solved L bg P a w (g a w) := h.graph.self_of_nhds.mpr rfl
lemma Chart.near (h : Chart L bg P g a w) : ∀ᶠ p in 𝓝 w,Solved L bg P a p (g a p) :=
  (((continuousAt_id.prodMk h.analytic.continuousAt).tendsto).eventually h.graph).mono fun _ ht => ht.mpr rfl
public def starts (_ : α) (p : (ℂ × (ι → ℂ))) := p.2
lemma Chart.empty : Chart L bg .empty starts a w := by
  refine ⟨analyticAt_snd,.of_forall fun p => ?_⟩
  simp only [Solved,Profile.offsets,mem_singleton_iff,Profile.solves,and_true,sub_eq_zero,starts]
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamGraph
section -- module Hilbert16.Flags.SeamExtend
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
theorem Chart.step (hb : Branch (jointTrial v ((field L bg g D) a)) w c ((root v (field L bg g D)) a))
    (hh : Chart L bg P g a ((next v (field L bg g D)) a w)) : Chart L bg (Profile.step P (lift v) D) (inheritState v (field L bg g D) g) a w := by
  let b := g a ((next v (field L bg g D)) a w)
  have ht : AnalyticAt ℂ ((next v (field L bg g D)) a) w := (move_analytic _).comp (analyticAt_id.prod hb.analytic)
  have hu : ∀ᶠ x in 𝓝 w,Solved L bg (Profile.step P (lift v) D) a x ((inheritState v (field L bg g D) g) a x) := by
    filter_upwards [ht.continuousAt.tendsto.eventually hh.near,hb.zero] with x hp hv
    refine Solved.step (t:=(root v (field L bg g D)) a x) hp ?_
    simpa only [jointTrial,field,onState,comp_apply,displace_fst,inheritState,next] using hv
  have hv := hu.self_of_nhds
  obtain ⟨A,hA⟩ := P.offset_split (lift v) D
  let d : (ℂ × (ι → ℂ)) × ((ι → ℂ)) → ((ι → ℂ)) := fun p => (p.2-p.1.2)-(b-w.2)
  let t : (ℂ × (ι → ℂ)) × ((ι → ℂ)) → ℂ := fun p => (root v (field L bg g D)) a w + A (d p)
  have hk : Tendsto (fun p : (ℂ × (ι → ℂ)) × ((ι → ℂ)) => (p.1,t p)) (𝓝 (w,b)) (𝓝 (w,(root v (field L bg g D)) a w)) := by
    have hs : Continuous (fun p : (ℂ × (ι → ℂ)) × ((ι → ℂ)) => (p.1,t p)) := by unfold t d;fun_prop
    simpa [d,t] using hs.tendsto (w,b)
  have hn : Tendsto (fun p : (ℂ × (ι → ℂ)) × ((ι → ℂ)) => (displace v (p.1,t p),p.2)) (𝓝 (w,b)) (𝓝 ((next v (field L bg g D)) a w,b)) :=
    ((move_analytic _).continuousAt.tendsto.comp hk).prodMk_nhds continuousAt_snd
  have hj := hb.unique
  rw [←hb.value] at hj
  refine ⟨hh.analytic.comp ht,?_⟩
  filter_upwards [continuousAt_fst.tendsto.eventually hu,hk.eventually hj,hn.eventually hh.graph] with p hp he hq
  refine ⟨fun h => ?_,fun hf => hf.symm ▸ hp⟩
  have hm := hA (d p) (Profile.offset_sub h.1 hv.1)
  have hu : Solved L bg P a (displace v (p.1,t p)) p.2 := by
    rw [Solved,displace_fst,displace_snd]
    refine ⟨?_,h.2.1⟩
    convert Profile.offset_add hh.here.1 hm using 1
    change p.2-(p.1.2+t p • lift v) = (b-(w.2+(root v (field L bg g D)) a w • lift v))+(d p-A (d p) • lift v)
    dsimp only [t,d]
    rw [add_smul];abel
  have hw : p.2=g a (displace v (p.1,t p)) := hq.mp hu
  have hz : jointTrial v ((field L bg g D) a) (p.1,t p)=0 := by
    simp only [jointTrial,field,onState,comp_apply,displace_fst,←hw]
    simpa only [Tree.centralBranch_self] using h.2.2
  have hc : (root v (field L bg g D)) a p.1=t p := he.mp hz
  rwa [←hc] at hw
public def Charts (e : Filter (α × ℝ)) (y : ι→ℝ) (L : Layout f l n)
    (bg : Fin (n+1)→((ι → ℂ))→ℂ) (P : Profile n ι) (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) :=
  ∀ᶠ x in e ×ˢ 𝓝 y,Chart L bg P g x.1.1 (enter (parameter x))
lemma Charts.step (h : Charts e y L bg P g) (hf : Pivot e y v (field L bg g D) c) : Charts e y L bg (Profile.step P (lift v) D) (inheritState v (field L bg g D) g) := by
  filter_upwards [hf.branch.2.1,hf.fixed,hf.forward.eventually h] with x hx he hg
  exact Chart.step hx.1 (he.symm ▸ hg)
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamExtend
section -- module Hilbert16.Flags.SeamCarrier
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
open Layout.Deck Metric
public structure Carrier (L : Layout f l n) (B : ℝ) (y : ι→ℝ)
    (bg : Fin (n+1)→((ι → ℂ))→ℂ) (P : Profile n ι) (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) (y' : ι→ℝ) : Prop where
  charts : Charts (moving l B) y L bg P g
  states : ∀ N,State (moving l B) y g y' N
  fixedStates : ∀ N,∀ᶠ x in l,State (fixed x) y g y' N
lemma State.starts : State e y starts y N := by
  let p := fun i => (ContinuousLinearMap.proj i : ((ι → ℂ)) →L[ℂ] ℂ)
  refine ⟨fun i => .of_forall fun x => ⟨((p i).analyticAt _).comp analyticAt_snd,.of_forall fun _ => rfl⟩,?_⟩
  intro i β m a u φ _ h
  refine ⟨h.regular.mono fun _ h => ((p i).analyticAt _).comp h.1,
    tendsto_pi_nhds.mp h.limit i,fun k hk hN => ?_⟩
  refine (tendsto_pi_nhds.mp (h.stops k hk hN) i).congr' ?_
  exact h.regular.mono fun _ hx => (DiscEstimate.project_jet hx.1 i k).symm
lemma Carrier.empty : Carrier L B y bg .empty starts y :=
  ⟨.of_forall fun _ => Chart.empty,fun _ => State.starts,fun _ => .of_forall fun _ => State.starts⟩
variable (h : Carrier L B y bg P g y')
include h
lemma Carrier.step [l.NeBot] (hf : Preparation L B y v (field L bg g D) c g y') :
    Carrier L B y bg (Profile.step P (lift v) D) (inheritState v (field L bg g D) g) y' :=
  ⟨h.charts.step (hf.extensions 0).1.pivot,fun N => (hf.extensions N).1.state,
    fun N => (hf.extensions N).2.mono fun _ ht => ht.state⟩
lemma Carrier.seam (ha : Tendsto a m l) (hp : SeamJets m B y φ) :
    SeamJets m B y' (state g a φ) := State.seam h.states ha hp
lemma Carrier.rays (ha : Tendsto a m l) (hp : ∀ᶠ x in m,RayJets y (φ x) N) :
    ∀ᶠ x in m,RayJets y' (state g a φ x) N := State.rays (h.fixedStates N) ha hp
lemma Carrier.trace (ha : Tendsto a m l) (hp : SeamJets m B y φ) :
    ∀ᶠ x in late m B,∀ᶠ z in 𝓝 (x.2.re:ℂ),
      Solved L bg P (a x.1) (arc (φ x.1) z) (state g a φ x.1 z) := by
  let u : β × ℂ→ℝ := re ∘ Prod.snd
  let b : β × ℂ→α := a ∘ Prod.fst
  have he : Tendsto (fun z => (b z,u z)) (late m B) (moving l B) :=
    (ha.comp late.far).prodMk (tendsto_principal.mpr late.low)
  have hv : Curves (late m B) u (φ ∘ Prod.fst) y 0 := ⟨hp.regular,hp.limit,fun j hj _ => hp.jets j hj⟩
  filter_upwards [(hv.reaches he).eventually h.charts,hv.enter (a:=b),hp.regular] with x hh he hr
  rw [he] at hh
  exact (continuousAt_id.prodMk hr.1.continuousAt).eventually hh.near
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamCarrier
section -- module Hilbert16.Flags.FibreAddress
noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Deck
open Complexify Transfer
variable {α β γ ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {e : Filter γ}
  {f : Frame α} {n : ℕ} {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ}
  {y y' : ι→ℝ} {d N : ℕ} {a : α} {φ : γ→ℂ→ι→ℂ}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : (β × γ) × ℂ → Point n (ι→ℂ)}
open RealProfile
public def Batch (e : Filter γ) (y : ι→ℝ) (φ : γ→ℂ→ι→ℂ) (N : ℕ) :=
  Curves (e ×ˢ onward) (re ∘ Prod.snd) (φ ∘ Prod.fst) y N
lemma Batch.of_seam (h : SeamJets e B y φ) (N : ℕ) : Batch e y φ N := by
  have ht : (SProd.sprod e onward) ≤ late e B := by
    refine le_inf (le_inf (tendsto_comap_iff.mpr tendsto_fst) ?_) ?_
    · exact le_principal_iff.mpr ((onward.real.comp tendsto_snd).eventually_ge_atTop (-B))
    exact map_le_iff_le_comap.mp (onward.height.comp tendsto_snd)
  exact ⟨h.regular.filter_mono ht,h.limit.mono_left ht,fun k hk _ => (h.jets k hk).mono_left ht⟩
lemma Batch.state {g : α→ℂ × (ι→ℂ)→ι→ℂ}
    (h : Batch e y φ N) (hg : State (fixed a) y g y' N) : Batch e y' (RealProfile.state g (fun _ => a) φ) N :=
  hg.curves (a:=fun _ => a) h (tendsto_map.comp (onward.real.comp tendsto_snd))
public def addressFamily (ha : L.FixedAnchor a) (B : ℝ) (bg : Fin (n+1)→(ι→ℂ)→ℂ) (φ : γ→ℂ→ι→ℂ) :
    L.TargetFamily (SProd.sprod e onward) B («Y»:=ι→ℂ) :=
  ⟨fun _ => a,Prod.snd,.inr ⟨a,ha,.rfl,onward.real.comp tendsto_snd⟩,
    (onward.real.comp tendsto_snd).eventually_ge_atTop (-B),fun x j => bg j ∘ φ x.1,Function.uncurry φ⟩
variable (h : Batch e y φ (d+2))
include h
lemma Batch.receding : Gaussian.Request.Receding ((fun x : γ × ℂ => ask d (φ (Prod.fst x)) (Prod.snd x))) y 0 (SProd.sprod e onward) := by
  have ht : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
  refine ⟨ht.continuousAt.tendsto.comp h.limit,tendsto_pi_nhds.mpr fun k => ?_,onward.height.comp tendsto_snd,?_⟩
  · exact ht.continuousAt.tendsto.comp (h.stops (k.val+1) (by omega) k.isLt)
  filter_upwards [h.regular] with x hx
  unfold Gaussian.Request.close
  change ‖(ask d (φ x.1) x.2).target - _‖ ≤ _
  simp only [Function.comp_apply] at hx
  rw [ask_exact _ _ _ hx.1 hx.2,show (((fun x : γ × ℂ => ask d (φ (Prod.fst x)) (Prod.snd x))) x).target = predict d (φ x.1) x.2 from rfl,sub_self,norm_zero,zero_mul]
theorem Batch.sampling (ha : L.FixedAnchor a) (B : ℝ) (hd : 0 < d)
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y)) :
    (addressFamily (e:=e) ha B bg (fun x => predict d (φ x))).Sampling bg y d := by
  refine ⟨((fun x : γ × ℂ => ask d (φ (Prod.fst x)) (Prod.snd x))),0,h.receding,hd,.of_forall fun _ => rfl,.of_forall fun _ => rfl,?_⟩
  have hh : ∀ᶠ x in (SProd.sprod e onward),∀ j,L.dep j → AnalyticAt ℂ (bg j) (φ x.1 x.2.re) :=
    ArcCenters.near_background hg h.limit
  filter_upwards [h.regular,hh] with x hx hh
  simp only [Function.comp_apply] at hx
  have h₀ : lift (((fun x : γ × ℂ => ask d (φ (Prod.fst x)) (Prod.snd x))) x).center = φ x.1 x.2.re := hx.2.self_of_nhds
  have h₁ : lift ((((fun x : γ × ℂ => ask d (φ (Prod.fst x)) (Prod.snd x))) x).jets 0) = deriv (φ x.1) (x.2.re:ℂ) := by
    change Complexify.lift (retract (iteratedDeriv 1 _ _)) = _
    rw [living_jet hx.1 hx.2,iteratedDeriv_one]
  have he (j) : (fun t:ℝ => (addressFamily (e:=e) ha B bg (fun u => predict d (φ u))).background x j t) =
      (bg j ∘ φ x.1) ∘ ofReal := by
    funext t
    exact congrArg _ (predict_axis _ _ _)
  rw [h₀,h₁]
  refine ⟨fun _ _ => rfl,fun j _ => (congrFun (he j) x.2.re).symm,fun j hj => ?_⟩
  rw [he]
  exact ((hh j hj).differentiableAt.hasFDerivAt.comp_hasDerivAt _ hx.1.differentiableAt.hasDerivAt).comp_ofReal
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.FibreAddress
section -- module Hilbert16.Flags.FibreTrial
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck (l ×ˢ m) ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming (l ×ˢ m) A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
open Moving RealProfile
public def Batches (D : L.Deck (l ×ˢ m) ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι→ℝ) (d : ℕ) :=
  ∀ᶠ a in l,∃ ha : L.FixedAnchor a,∀ R₀:ℝ,
    (addressFamily (e:=m) ha R₀ bg (fun x => D.seed (a,x))).Sampling bg y d
omit [m.NeBot] in
theorem batches {φ : α × β→ℂ→ι→ℂ} (hd : 0 < d) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
    (he : D.seed = fun a => predict d (φ a)) (ht : ∀ᶠ a in l,Batch m y (fun x => φ (a,x)) (d+2)) :
    D.Batches bg y d := by
  filter_upwards [L.fixed_anchors,ht] with a ha ht
  rw [he]
  exact ⟨ha,fun R₀ => ht.sampling ha R₀ hd hg⟩
include h hR H hu G
variable (he : D.Held bg A B p ε d) (hr : D.Batches bg y d)
variable (hfst : D.a=Prod.fst)
include he hr hfst
theorem Bounds.fibre_trial : ∀ᶠ a in l,(T.fibre a).MasterTrial y bg i (focus a (D.actual bg ε ((Fin.val i+1)))) := by
  obtain ⟨C,_,hC⟩ := he
  have hv : ∀ᶠ x in (Moving.points T 0 (Moving.zone T i)),∀ v,v = 0 ∨ v = ((Fin.val i+1)) →
      ‖(D.shift bg) ε v x.1 x.2-D.seed x.1 x.2‖ ≤ C*|x.2.im|^(d+3) ∧
        (D.shift bg) ε v x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] D.seed x.1 ∘ ofReal := by
    have ha := H.draft.axis H.analytic H.symmetry H.rows H.fixed H.ample H.low G.small
    filter_upwards [hC.filter_mono (h.late hR),ha.filter_mono (h.late hR),G.protected h hR] with x hx ha hp v hv
    refine ⟨hx v ?_,(ha v).2⟩
    rcases hv with rfl|rfl
    · exact .inl rfl
    exact hp
  filter_upwards [T.fibre_each hv,Moving.outer h,hr] with a hv ha hr
  obtain ⟨ha',hr⟩ := hr
  let S := T.fibre a
  let e := S.points 0 (S.zone i)
  have π : Tendsto (fun x : (β × ℝ) × ℂ => (x.1.1,x.2)) e (m ×ˢ onward) :=
    (tendsto_fst.comp (S.anchor _ _)).prodMk (T.fibre_onward a i)
  let Y := fun u : β→ℂ→ι→ℂ => (addressFamily ha' R₀ bg u).reindex π
  let Y₀ := Y (fun w => D.seed (a,w))
  let Y₁ := fun v => Y (fun w => (D.shift bg) ε v (a,w))
  have hS : S.Origin i (Y₁ 0) := by
    filter_upwards [(S.anchor _ _).eventually ha] with x ha
    exact ⟨(congrFun hfst _).symm.trans ha.1.symm,ha.2.symm,rfl⟩
  have hy : Y₀.Sampling bg y d := (hr R₀).reindex π
  have hx (v) (hz : v=0 ∨ v=((Fin.val i+1))) : (Y₁ v).Sampling bg y d ∧ Y₀.Shift (Y₁ v) d := by
    refine hy.retarget H.analytic rfl rfl (.of_forall fun _ _ _ => rfl) ?_ (IsBigO.of_bound C ?_)
    · filter_upwards [hv] with x hv j _
      exact (hv v hz).2.fun_comp (bg j)
    filter_upwards [hv] with x hv
    change ‖(D.shift bg) ε v (a,x.1.1) x.2 - D.seed (a,x.1.1) x.2‖ ≤ C*‖|x.2.im|^(d+3)‖
    rw [Real.norm_of_nonneg (by positivity)]
    exact (hv v hz).1
  obtain ⟨h₀,ha⟩ := hx 0 (.inl rfl)
  obtain ⟨h₁,hb⟩ := hx ((Fin.val i+1)) (.inr rfl)
  refine hS.trial (by have := H.reserve;omega : 2 ≤ d) (by linarith [H.room] : U ≤ (d:ℝ)) h₀ h₁ ?_ ?_
  · refine ⟨rfl,rfl,fun j => (hb.speed j).trans (ha.speed j).symm,ha.height,fun j hj => ?_⟩
    refine ((hb.bound j hj).add (ha.symm.bound j hj)).congr' ?_ .rfl
    exact .of_forall fun _ => sub_add_sub_cancel _ _ _
  refine .of_forall fun x => ?_
  refine Eq.trans ?_ (D.scene_point bg B ((D.shift bg) ε ((Fin.val i+1))) ((a,x.1.1),x.2))
  refine Prod.ext ?_ rfl
  funext j
  change Complex.exp (L.path a _ j _) = Complex.exp (L.path (D.a (a,x.1.1)) _ j _)
  rw [hfst]
  rfl
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FibreTrial
section -- module Hilbert16.Flags.FibreTests
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck (l ×ˢ m) ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming (l ×ˢ m) A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
open Moving RealProfile
variable (hU : 2 ≤ U) (K : D.Charges bg A B p ε)
variable (base : (α × β) × ℂ → Point n (ι→ℂ))
variable (he : D.Held bg A B p ε d) (hr : D.Batches bg y d) (h₀ : D.a=Prod.fst)
public def OnFibre (a : α) := (T.fibre a).ProfileTest bg y (fun j => focus a (((D.phase bg ε)) j))
    (fun j => focus a ((D.route bg ε base) j)) (fun j => focus a (D.raw bg j))
include h hR H hu G K he hr h₀
theorem Bounds.fibres : ∀ᶠ a in l,OnFibre (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base a := by
  have hb := G.profile h hR H hu K base
  filter_upwards [eventually_all.mpr (fun i => G.fibre_trial (i:=i) h hR H hu he hr h₀),
    eventually_all.mpr (fun i => (G.rapid (i:=i) h hR H hu).fibre),eventually_all.mpr (fun i => (hb.restore i).fibre),
    eventually_all.mpr (fun i => (hb.read i).fibre)] with a hv ht hs hR
  refine ⟨hv,ht,hs,hR,?_,Moving.Tracks.sidePhase ht,comparable ht⟩
  exact Moving.Restores.weights hs ht hv H.context (H.fixed.pos.trans_le H.ample)
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FibreTests
section -- module Hilbert16.Flags.Intrinsic.DelaySampling
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {A B U p : ℝ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {i : Fin (n+1)} {X : β × ℂ → Point n (ι→ℂ)} {Z : ℕ → β × ℂ → Point n (ι→ℂ)}
  {R : Fin (n+1) → β × ℂ → Point n (ι→ℂ)} {W : Fin (n+1) → β × ℂ → ℂ}
theorem MasterTrial.delay (h : T.MasterTrial y bg i X) (d : ℕ) : (T.delay d).MasterTrial y bg i X := by
  obtain ⟨P,Q,hP,⟨a,S,C,hS,hr⟩,⟨b,V,D,hb,hV,ht⟩,⟨k,hk,hu⟩,hx⟩ := h
  have hv : Tendsto id ((T.delay d).points 0 ((T.delay d).zone i)) (T.points 0 (T.zone i)) :=
    tendsto_id.mono_left (T.delay_le d _ _)
  have hQ {P : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
      {a : ℕ} {S : β × ℂ → Gaussian.Request ι a} (h : P.TargetJets bg S) : (P.reindex hv).TargetJets bg S :=
    ⟨h.pos,hv.eventually h.place,hv.eventually h.target,(hv.eventually h.reach).mono fun _ ⟨a,b,c⟩ => ⟨a,b,c⟩⟩
  have hm {a : ℕ} {S : β × ℂ → Gaussian.Request ι a} {C : ℝ}
      (h : Gaussian.Request.Receding S y C (T.points 0 (T.zone i))) :
      Gaussian.Request.Receding S y C ((T.delay d).points 0 ((T.delay d).zone i)) :=
    ⟨h.value.comp hv,h.jets.comp hv,h.height.comp hv,hv.eventually h.accurate⟩
  exact ⟨P.reindex hv,Q.reindex hv,hv.eventually hP,⟨a,S,C,hQ hS,hm hr⟩,
    ⟨b,V,D,hb,hQ hV,hm ht⟩,⟨k,hk,hu.reindex hv⟩,hv.eventually hx⟩
omit [Fintype ι] in
theorem Restores.delay (h : T.Restores bg i X) (d : ℕ) : (T.delay d).Restores bg i X := by
  have hv := T.delay_le d 0 (T.zone i)
  refine ⟨h.expression.filter_mono hv,fun k => (h.smooth k).filter_mono hv,fun k => ?_,fun k => ?_,h.cover.filter_mono hv⟩
  · obtain ⟨C,hC⟩ := h.bound k
    exact ⟨C,hC.filter_mono hv⟩
  obtain ⟨ε,he,r,hr,hC⟩ := h.defect k
  exact ⟨ε,he,r,hr,hC.filter_mono hv⟩
theorem ProfileTest.delay (h : T.ProfileTest bg y W Z R) (d : ℕ) :
    (T.delay d).ProfileTest bg y W Z R :=
  ⟨fun i => (h.trial i).delay d,fun i j hj => (h.track i j hj).mono_left (T.delay_le d _ _),
    fun i => (h.restore i).delay d,fun i => (h.read i).mono fun _ hg => hg.filter_mono (T.delay_le d _ _),
    h.weight.delay d,h.side.delay d,h.similar.delay d⟩
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Intrinsic.DelaySampling
section -- module Hilbert16.Flags.Intrinsic.SightRestriction
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Sight
open Transfer Complexify Response
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {i : Fin (n+1)}
  (P Q : L.Sight bg y i)
public def inputs (δ : ℝ) := map (fun x => (P.point x,P.place x)) (P.region δ)
public def Refines := ∀ S ∈ 𝓝[>] (0:ℝ),∀ᶠ δ in 𝓝[>] (0:ℝ),∃ ε ∈ S,P.inputs δ ≤ Q.inputs ε
lemma Refines.refl : P.Refines P := fun _ h => Filter.Eventually.mono h fun _ hz => ⟨_,hz,le_rfl⟩
variable {P Q} {R : L.Sight bg y i} {F : Point n (ι→ℂ) → ℂ} {c : ℂ}
lemma Refines.trans (h : P.Refines Q) (g : Q.Refines R) : P.Refines R := by
  intro S hs
  filter_upwards [h _ (g S hs)] with δ ht
  obtain ⟨ε,⟨η,hη,hε⟩,hδ⟩ := ht
  exact ⟨η,hη,hδ.trans hε⟩
lemma Refines.of_mono (h : ∀ᶠ δ in 𝓝[>] (0:ℝ),P.inputs δ ≤ Q.inputs δ) : P.Refines Q := by
  intro S hs
  filter_upwards [hs,h] with δ hs h
  exact ⟨δ,hs,h⟩
lemma Refines.tests (h : P.Refines Q) (hf : Q.Tests F) : P.Tests F := by
  filter_upwards [h _ hf] with δ ht
  obtain ⟨ε,⟨S,hS⟩,he⟩ := ht
  refine ⟨S,fun N => ?_⟩
  obtain ⟨r,hr,C,hC⟩ := hS N
  let U := {v : (Point n (ι→ℂ)) × ℂ | L.FrozenAt bg i F S N r (jetPrice i v.1 v.2 C) v.1}
  exact ⟨r,hr,C,he (show U ∈ Q.inputs ε from hC)⟩
lemma Refines.reaches (h : P.Refines Q) (hf : Q.Reaches F c) : P.Reaches F c := by
  filter_upwards [h _ hf] with δ ht
  obtain ⟨ε,hε,he⟩ := ht
  intro S hs
  exact he (show (F ∘ Prod.fst) ⁻¹' S ∈ Q.inputs ε from hε hs)
lemma Refines.first {M : ℝ} (h : P.Refines Q) (hq : Q ∈ (Register.first L M bg y).active i) :
    P ∈ (Register.first L M bg y).active i := fun _ hf => h.tests (hq _ hf)
end Hilbert16.Flags.Layout.Sight
end
end -- module Hilbert16.Flags.Intrinsic.SightRestriction
section -- module Hilbert16.Flags.Intrinsic.DeckSelect
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B p : ℝ} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ}
lemma Matches.ready_rate {z : ℂ} {b b' : Fin (n+1) → ℂ → ℂ} {a : α} (h : L.Matches b b' z)
    (ha : L.Ready a) (i : Fin (n+1)) : L.rate a b i z.re = L.rate a b' i z.re :=
  h.rate i fun j _ hj => by
    have he : L.path a b j = L.path a (fun _ _ => 0) j := funext (fun u => L.free_path_independent a b _ u hj)
    rw [he]
    exact L.path_analytic_real ha _ (fun _ _ => rfl) (fun _ _ => analyticAt_const) j
namespace Deck
variable (D : L.Deck m ι) (bg) (T : L.TargetFamily m B (Y:=ι→ℂ))
public structure Selects : Prop where
  anchor : D.a = T.anchor
  targets : ∀ᶠ x in m,D.seed x (T.place x)=T.ord x
  jets : ∀ᶠ x in m,L.Matches (background bg D.seed x) (T.background x) (T.place x)
  height : Tendsto (Complex.im ∘ T.place) m (𝓝 0)
variable {D bg T} (h : D.Selects bg T)
include h
theorem Selects.late : Tendsto T.select m (late m B) := by
  exact tendsto_inf.mpr ⟨tendsto_inf.mpr ⟨tendsto_comap_iff.mpr tendsto_id,
    tendsto_principal.mpr T.lower⟩,tendsto_comap_iff.mpr h.height⟩
theorem Selects.shape [l.NeBot] :
    ∀ᶠ x in m,∀ A p i δ,T.place x ∈ L.targetActive (D.a x) (background bg D.seed x) A B p i δ ↔
      T.place x ∈ L.targetActive (T.anchor x) (T.background x) A B p i δ := by
  filter_upwards [D.far.eventually L.eventually_ready,h.jets] with x hx hm A p i δ
  rw [← h.anchor]
  simp only [targetActive,targetZone,targetCore,mem_ofPred_eq,FirstSector,cosine,hm.side,hm.path,hm.ready_rate hx]
theorem Selects.active [l.NeBot] (A p : ℝ) (i : Fin (n+1)) (δ : ℝ) :
    Tendsto T.select (T.part A p i δ) (D.active bg B i A p δ) := by
  refine tendsto_inf.mpr ⟨h.late.mono_left inf_le_left,tendsto_principal.mpr (eventually_inf_principal.mpr ?_)⟩
  exact h.shape.mono fun _ hx hu => (hx A p i δ).mpr hu
theorem Selects.overlap [l.NeBot] (A p : ℝ) (i : Fin (n+1)) (δ : ℝ) :
    Tendsto T.select (T.overlap A p i δ) (D.overlap bg B i A p δ) :=
  tendsto_inf.mpr ⟨(h.active _ _ _ _).mono_left inf_le_left,(h.active _ _ _ _).mono_left inf_le_right⟩
theorem Selects.point : (D.sample bg B).point ∘ T.select =ᶠ[m] T.point := by
  filter_upwards [h.targets,h.jets] with x hx hm
  refine Prod.ext (funext fun j => ?_) hx
  change Complex.exp (L.path (D.a x) (background bg D.seed x) j (T.place x)) = _
  rw [h.anchor,hm.path];rfl
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.DeckSelect
section -- module Hilbert16.Flags.Intrinsic.JunctionRestriction
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Junction
open Transfer Layout
variable {n q : ℕ} {Y : Type} (p s : Junction n Y)
public def inputs := map (fun x => (p.phase x,p.before x,p.after x)) p.l
public def Refines := p.inputs ≤ s.inputs
lemma Refines.refl : p.Refines p := le_rfl
variable {p s} {U : Tree n Y (q+1)} {t d : ℝ}
lemma Refines.trans {r : Junction n Y} (h : p.Refines s) (g : s.Refines r) : p.Refines r := le_trans h g
lemma Refines.read (h : p.Refines s) (P : ℂ → Point n Y → Point n Y → Prop)
    (hp : ∀ᶠ x in s.l,P (s.phase x) (s.before x) (s.after x)) :
    ∀ᶠ x in p.l,P (p.phase x) (p.before x) (p.after x) :=
  h (show {v | P v.1 v.2.1 v.2.2} ∈ s.inputs from hp)
theorem Refines.term (h : p.Refines s) (hs : Expansion.Estimate s.l (fun x => (s.phase x).re)
    (Tree.crossingTerm s.after s.phase U t) d) :
    Expansion.Estimate p.l (fun x => (p.phase x).re) (Tree.crossingTerm p.after p.phase U t) d := by
  obtain ⟨C,hC⟩ := hs
  exact ⟨C,h.read (fun w _ v => ‖Complex.exp ((-t:ℝ)*w) * (U.next t).root v‖ ≤ Real.exp (C-d*w.re)) hC⟩
theorem Refines.crosses (h : p.Refines s) (hs : s.crosses U) : p.crosses U := by
  refine (Tree.crossing_iff _ _ _).mpr fun d => ?_
  obtain ⟨C,hC⟩ := (Tree.crossing_iff _ _ _).mp hs d
  let P := fun (w : ℂ) u v => ‖U.root u-∑ t ∈ U.support.cut d,Complex.exp ((-t:ℝ)*w) * (U.next t).root v‖ ≤ Real.exp (C-d*w.re)
  refine ⟨C,?_⟩
  simp only [Tree.crossingError,Expansion.Collars.errorAt,comp_apply,Pi.sub_apply,Finset.sum_apply,
    Pi.mul_apply,Expansion.weight] at hC ⊢
  exact h.read P hC
lemma Refines.before (h : p.Refines s) : map p.before p.l ≤ map s.before s.l :=
  fun E he => h.read (fun _ v _ => v ∈ E) he
lemma Refines.after (h : p.Refines s) : map p.after p.l ≤ map s.after s.l :=
  fun E he => h.read (fun _ _ v => v ∈ E) he
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {L : Layout f l n}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {M : ℝ} {p s : Junction n (ι→ℂ)}
lemma Refines.first (h : p.Refines s) (hs : s ∈ (Register.first L M bg y).edge q) :
    p ∈ (Register.first L M bg y).edge q := by
  obtain ⟨i,hi,he,hp,r,hr⟩ := hs
  exact ⟨i,hi,h.read (fun _ v u => u=v) he,h.read (fun z v _ => z=coord i v) hp,r,h.before.trans hr⟩
end Hilbert16.Flags.Junction
end
end -- module Hilbert16.Flags.Intrinsic.JunctionRestriction
section -- module Hilbert16.Flags.Outward
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags
open Transfer
variable {α β ι H : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
public structure TracePoint (n : ℕ) (Y' H : Type) where
  before : Point n Y'
  after : Point n Y'
  tag : H
public def Junction.record (j : Junction n ((ι → ℂ))) (e : j.ι → H) (x : j.ι) : (TracePoint n (ι → ℂ) H) := ⟨j.before x,j.after x,e x⟩
namespace Layout
public def TracePhase (i : Fin (n+1)) (x : (TracePoint n (ι → ℂ) H)) := coord i x.before
public structure Outward (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι→ℝ) (H : Type := α × ℂ) where
  pool : Fin (n+1) → Filter (TracePoint n (ι→ℂ) H)
  rises : ∀ i,Tendsto (re ∘ TracePhase i) (pool i) atTop
namespace Outward
variable (S : L.Outward bg y H)
public def band (i : Fin (n+1)) := S.pool i ⊓ comap TracePoint.before (L.sampleBorder y bg i true)
lemma large (i : Fin (n+1)) : Tendsto (re ∘ TracePhase i) (S.band i) atTop :=
  (S.rises i).mono_left inf_le_left
public def joint (i : Fin (n+1)) : Junction n ((ι → ℂ)) :=
  ⟨(TracePoint n (ι → ℂ) H),S.band i,TracePhase i,S.large i,TracePoint.before,TracePoint.after⟩
public def Projects (i : Fin (n+1)) (j : Junction n ((ι → ℂ))) :=
  j.phase =ᶠ[j.l] coord i ∘ j.before ∧ ∃ e : j.ι → H,Tendsto (j.record e) j.l (S.band i)
public def register (E : L.Register bg y) : L.Register bg y where
  active := E.active
  edge k := E.edge k ∪ {j | ∃ i : Fin (n+1), i.val=k ∧ S.Projects i j}
lemma projects (i : Fin (n+1)) : S.Projects i (S.joint i) := ⟨.rfl,TracePoint.tag,tendsto_id⟩
lemma registered (E : L.Register bg y) (i : Fin (n+1)) : S.joint i ∈ (S.register E).edge i.val :=
  .inr ⟨i,rfl,S.projects i⟩
lemma condition {u : Set (TracePoint n (ι → ℂ) H)} (h : u ∈ S.band i) :
    ∃ s ∈ L.sampleBorder y bg i true,∀ᶠ x in S.pool i,x.before ∈ s → x ∈ u := by
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_inf_iff.mp h
  obtain ⟨s,hs,hs'⟩ := mem_comap.mp hW
  refine ⟨s,hs,?_⟩
  filter_upwards [hV] with x hx hy
  rw [hVW]
  exact ⟨hx,hs' hy⟩
variable {S}
theorem Projects.arrives {j : Junction n ((ι → ℂ))} (h : S.Projects i j) :
    Tendsto j.before j.l (L.sampleBorder y bg i true) :=
  let ⟨e,ht⟩ := h.2
  show Tendsto (TracePoint.before ∘ j.record e) _ _ from tendsto_comap_iff.mp (ht.mono_right inf_le_right)
theorem Projects.crosses {j : Junction n ((ι → ℂ))} (h : S.Projects i j) {D : Tree n ((ι → ℂ)) (q+1)}
    (hd : (S.joint i).crosses D) : j.crosses D := by
  obtain ⟨he,e,ht⟩ := h
  refine (Tree.crossing_iff _ _ _).mpr fun d => ?_
  obtain ⟨C,hc⟩ := (Tree.crossing_iff _ _ _).mp hd d
  refine ⟨C,?_⟩
  change ∀ᶠ x in S.band i,‖Tree.crossingError TracePoint.before TracePoint.after (TracePhase i) D d x‖ ≤
    Real.exp (C-d*(TracePhase i x).re) at hc
  filter_upwards [he,ht.eventually hc] with x he hx
  simpa only [Tree.crossingError,Expansion.Collars.errorAt,comp_apply,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,
    Expansion.weight,TracePhase,Junction.record,he] using hx
end Outward
end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Outward
section -- module Hilbert16.Flags.OutwardEstimate
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι H : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
variable {drift : Option ℝ} (T : L.Moving m A B U p drift)
  (S : L.Outward bg y H) (W : Fin (n+1) → β × ℂ → ℂ) (Z : ℕ → β × ℂ → Point n (ι→ℂ))
public structure Moving.OutwardTest : Prop where
  trials : ∀ i,T.MasterTrial y bg i (Z (i.val+1))
  phase : ∀ i,W i =ᶠ[T.flank i 0] coord i ∘ Z (i.val+1)
  samples : ∀ i,∃ e : β × ℂ → H,Tendsto (fun x => (⟨Z (i.val+1) x,Z i.val x,e x⟩ : (TracePoint n (ι → ℂ) H))) (T.flank i 0) (S.pool i)
variable {T S W Z} [l.NeBot] (hc : L.FreezeContext M y bg) (hU : 2 ≤ U)
open Expansion
include hc hU
theorem Outward.estimate {D : Tree n ((ι → ℂ)) (i.val+1)} (h : (S.joint i).crosses D) (d : ℝ) (B : ℝ) :
    ∃ r>d,∀ᶠ A in atTop,∃ V ∈ l,∀ {β : Type} {m : Filter β} {p : ℝ} {drift : Option ℝ}
      (T : L.Moving m A B U p drift) {W : Fin (n+1) → β × ℂ → ℂ} {Z : ℕ → β × ℂ → (Point n (ι → ℂ))},
      (∀ᶠ x in m,T.a x ∈ V) → T.OutwardTest S W Z →
        Expansion.Estimate (T.flank i 0) (re ∘ W i) (Tree.crossingError (Z (i.val+1)) (Z i.val) (W i) D d) r := by
  obtain ⟨r,hr,he⟩ := D.support.right_gap d
  obtain ⟨C,hC⟩ := (Tree.crossing_iff _ _ _).mp h r
  change ∀ᶠ x in S.band i,‖Tree.crossingError TracePoint.before TracePoint.after (TracePhase i) D r x‖ ≤
    Real.exp (C-r*(TracePhase i x).re) at hC
  obtain ⟨s,hs,hu⟩ := S.condition hC
  refine ⟨r,hr,?_⟩
  filter_upwards [Moving.uniform_flanks hc hU hs B] with A hA
  obtain ⟨V,hV,hA⟩ := hA
  refine ⟨V,hV,fun {β} {m} {p} {drift} T {W} {Z} ha hh => ?_⟩
  obtain ⟨e,ht⟩ := hh.samples i
  refine ⟨C,?_⟩
  filter_upwards [hA T ha (hh.trials i),ht.eventually hu,hh.phase i] with x hx hu hz
  specialize hu hx
  simpa only [mem_ofPred_eq,Tree.crossingError,Collars.errorAt,comp_apply,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,
    weight,he,hz,TracePhase] using hu
theorem Outward.edge_decay {D : Tree n ((ι → ℂ)) q} {Q : L.Register bg y} {J : Set ((ι → ℂ))}
    (h : (S.register Q).panel.Fits J D) (hq : q ≤ n+1) (B : ℝ) :
    ∀ᶠ A in atTop,∃ V ∈ l,∀ {β : Type} {m : Filter β} {p : ℝ} {drift : Option ℝ}
      (T : L.Moving m A B U p drift) {W : Fin (n+1) → β × ℂ → ℂ} {Z : ℕ → β × ℂ → (Point n (ι → ℂ))},
      (∀ᶠ x in m,T.a x ∈ V) → T.OutwardTest S W Z → T.EdgeDecay W Z 0 D hq := by
  induction q with
  | zero => exact .of_forall fun _ => ⟨univ,univ_mem,fun {_} {_} {_} {_} _ {_} {_} _ _ => trivial⟩
  | succ q ih =>
    obtain ⟨r,hr,h₁⟩ := Outward.estimate (i:=top hq) hc hU (h.checked.2.1 _ (S.registered Q (top hq))) 0 B
    filter_upwards [h₁,ih (h.next 0) ((Nat.le_succ _).trans hq)] with A ha hb
    obtain ⟨V,hV,ha⟩ := ha
    obtain ⟨N,hN,hb⟩ := hb
    exact ⟨V ∩ N,inter_mem hV hN,fun {_} {_} {_} {_} T {_} {_} ht hh => ⟨⟨r,hr,ha T (ht.mono fun _ hv => hv.1) hh⟩,
      hb T (ht.mono fun _ hv => hv.2) hh⟩⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.OutwardEstimate
section -- module Hilbert16.Flags.Intrinsic.DeckBroad
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Deck
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ}
  {A B C M p q U r ε δ η R : ℝ} {d k t : ℕ} {i : Fin (n+1)}
  {T : L.Roaming m A R U q 0}
omit [Fintype ι] in
lemma active_longer (hC : C ≤ B) : D.active bg C i A p δ ≤ D.active bg B i A p δ := by
  have ht : late m C ≤ late m B := tendsto_id'.mp (late.arrives late.far
    (late.low.mono fun _ h => (neg_le_neg hC).trans h) late.height)
  refine le_inf (inf_le_left.trans ht) (le_principal_iff.mpr ?_)
  filter_upwards [le_principal_iff.mp (show D.active bg C i A p δ ≤ _ from inf_le_right)] with x h
  have hx := h.1.1.1
  exact ⟨⟨⟨(neg_le_neg hC).trans hx,h.1.1.2⟩,h.1.2⟩,
    fun j hj he => h.2 j hj ⟨⟨hx,he.1.2⟩,he.2⟩⟩
variable [l.NeBot] (h : D.At bg ε T) (H : D.Data bg y M A B p d k)
  (G : D.Bounds bg y A B p U ε d) (hC : C ≤ B)
  (hr : 2 ≤ r) (hq : r < q) (hd : r ≤ (d:ℝ))
  (hs : ∀ᶠ x in m,T.stage t x ≤ -C)
include h H G hC hr hq hd hs
lemma Bounds.guarded (he : 0 ≤ δ) (he' : δ < η) (hη : η ∈ Ioc (0:ℝ) 1) :
    D.active bg C i A r δ ≤ T.points t (T.active i η) := by
  let s := D.active bg C i A r δ
  have hb : s ≤ D.active bg B i A r δ := active_longer hC
  have hm : Tendsto id s (late m B) := tendsto_id.mono_left (hb.trans inf_le_left)
  have ha : Tendsto Prod.fst s m := late.far.mono_left (hb.trans inf_le_left)
  have hh := G.stages 0 _ hm (.of_forall fun _ => .inl rfl)
  obtain ⟨S⟩ := H.draft.sampling.attains H.analytic H.symmetry
  have ht := hh.2.active (S.reindex hm) (H.fixed.pos.le.trans H.ample) hr hq hd he he'
    (le_principal_iff.mp (hb.trans inf_le_right))
  refine le_inf (tendsto_iff_comap.mp ha) (le_principal_iff.mpr ?_)
  filter_upwards [ht,ha.eventually h,ha.eventually hs,late.low.filter_mono (show s ≤ late m C from inf_le_left)]
    with x ht hh hs hl
  change x.2 ∈ L.targetActive (D.a x.1) (background bg (D.shift bg ε 0) x.1) A B q i η at ht
  rw [← hh.1,← hh.2] at ht
  have hu := (T.back _ _).le.trans (hs.trans hl)
  refine ⟨⟨(T.D x.1).zone_of ⟨hu,ht.1.1.2⟩ ht.1.2,fun j hj hz => ?_⟩,hs.trans hl⟩
  have hz := ((T.D x.1).core_iff hη).mp hz
  exact ht.2 j hj ⟨⟨ht.1.1.1,hz.1.2⟩,hz.2⟩
theorem Bounds.flank_of_overlap {s : Filter (β × ℂ)} (hi : i ≠ 0)
    (ht : ∀ δ>0,s ≤ D.overlap bg C i A r δ) : s ≤ T.flank i t := by
  rintro Z ⟨e,he,hZ⟩
  let η := min 1 e
  have hη : η ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos he,min_le_left ..⟩
  have hp (j) : D.active bg C j A r (η/2) ≤ T.points t (T.active j η) :=
    G.guarded h H hC hr hq hd hs (half_pos hη.1).le (half_lt_self hη.1) hη
  have h₁ := ((ht _ (half_pos hη.1)).trans inf_le_left).trans ((hp i).trans (T.active_zone _ _ _))
  have h₂ := ((ht _ (half_pos hη.1)).trans inf_le_right).trans (hp (prev i))
  filter_upwards [hZ.filter_mono h₁,(T.here _ _).filter_mono h₁,(T.here _ _).filter_mono h₂] with x hx h₁ h₂
  apply hx
  refine (lt_of_not_ge fun hm => ?_).trans_le (min_le_right 1 e)
  exact h₂.1.2 i (prev_lt hi) (((T.D x.1).core_iff hη).mpr ⟨(T.D x.1).zone_sector _ h₁.1,hm⟩)
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Intrinsic.DeckBroad
section -- module Hilbert16.Flags.Intrinsic.FolioCenters
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Transfer
variable {α β Y : Type} {l : Filter α} {f : Frame α} {n q k : ℕ} {m : Filter β}
  {L : Layout f l n} {A B V p : ℝ} {r : Option ℝ} {T : L.Moving m A B V p r}
  {X : ℕ → β × ℂ → Point n Y} {W : Fin (n+1) → β × ℂ → ℂ} {b : q+1 ≤ n+1}
  {J : Set Y} {c : ℂ} {U : Tree n Y (q+1)}
lemma CenterLimits.flank_child [m.NeBot] (h : T.CenterLimits X k c U b)
    (hc : U.Cleared J 0) (ht : ∀ᶠ x in T.points 0 (T.zone 0),(X 0 x).2 ∈ J)
    (hz : Tendsto (fun x => U.centerValue (X 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c)) :
    Tendsto ((U.next 0).root ∘ X q) (T.flank (top b) k) (𝓝 c) := by
  cases q with
  | zero =>
    have hu : (U.next 0).Cleared J 0 := hc.next
    obtain ⟨d,hD,hd⟩ := hu.first_cost
    have hx := (T.flank_le 0 k).trans (T.later (Nat.zero_le _))
    refine (hz.mono_left hx).congr' ?_
    exact (ht.filter_mono hx).mono fun x he => (hd.terminal.1 (X 0 x) he).symm
  | succ q =>
    obtain ⟨δ,hδ,ht⟩ := (tiny.and h.2.1).exists
    exact ht.mono_left (T.flank_child_active (top b) k hδ)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Intrinsic.FolioCenters
section -- module Hilbert16.Flags.Intrinsic.DeckCoverage
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Deck
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ}
  {A B C M p q U r ε δ η R : ℝ} {d k t a : ℕ} {i : Fin (n+1)}
  {T : L.Roaming m A R U q 0}
  {J : Set (ι→ℂ)} {c : ℂ} {base : β × ℂ → Point n (ι→ℂ)}
public def ConvergingRow (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (C A r : ℝ) (i : Fin (n+1)) (V : Tree n (ι→ℂ) (a+1)) (c : ℂ) :=
  (∀ᶠ δ in 𝓝[>] (0:ℝ),Tendsto (V.root ∘ D.raw bg i) (D.active bg C i A r δ) (𝓝 c)) ∧
  (i ≠ 0 → ∀ s : Filter (β × ℂ),(∀ δ>0,s ≤ D.overlap bg C i A r δ) →
    Tendsto ((V.next 0).root ∘ D.raw bg (prev i)) s (𝓝 c) ∧
    ∀ x ∈ V.support.set,x < 0 → ∀ e,Expansion.Estimate s (fun z => (coord i (D.raw bg i z)).re)
      (Tree.crossingTerm (D.raw bg (prev i)) (coord i ∘ D.raw bg i) V x) e)
public def Coverage (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (C A r : ℝ) (c : ℂ) : {a : ℕ} → Tree n (ι→ℂ) a → (a ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,V,h => D.ConvergingRow bg C A r (top h) V c ∧ Coverage D bg C A r c (V.next 0) ((Nat.le_succ _).trans h)
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (H : D.Data bg y M A B p d k)
  (G : D.Bounds bg y A B p U ε d) (hC : C ≤ B) (hR : R ≤ B)
  (hr : 2 ≤ r) (hq : r < q) (hd : r ≤ (d:ℝ)) (hs : ∀ᶠ x in m,T.stage t x ≤ -C)
include h H G hC hR hr hq hd hs
lemma Bounds.convergingRow {V : Tree n (ι→ℂ) (a+1)} {ha : a+1 ≤ n+1}
    (hv : T.CenterLimits (D.route bg ε base) t c V ha) (hn : T.Excluded (D.phase bg ε) (D.route bg ε base) t V ha)
    (hc : V.Cleared J 0) (ht : ∀ᶠ x in T.points 0 (T.zone 0),((D.route bg ε base) 0 x).2 ∈ J)
    (hz : Tendsto (fun x => V.centerValue ((D.route bg ε base) 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c)) :
    D.ConvergingRow bg C A r (top ha) V c := by
  let i := top ha
  constructor
  · obtain ⟨η,hη,hu,he⟩ := ((TestPath.small_parameters one_pos).and (hv.1.and (G.read h hR H (i:=i)))).exists
    filter_upwards [TestPath.small_parameters (half_pos hη.1)] with δ hδ
    have hh := G.guarded (i:=i) h H hC hr hq hd hs hδ.1.le (hδ.2.trans_lt (half_lt_self hη.1)) hη
    exact (hu.mono_left hh).congr' ((he.filter_mono (hh.trans (T.later (Nat.zero_le _)))).fun_comp V.root)
  intro hi s hu
  have hl := G.flank_of_overlap h H hC hr hq hd hs hi hu
  have hl' := hl.trans (T.flank_later _ (Nat.zero_le _))
  obtain ⟨_,h₁,h₂⟩ := G.flank (i:=i) h hR H
  have he : i ≠ 0 := hi
  have h₂ := previous_eq base (h₂.filter_mono hl')
  rw [previous,if_neg he] at h₂
  change (D.route bg ε base) a =ᶠ[s] D.raw bg (prev i) at h₂
  have h₁ : D.phase bg ε i =ᶠ[s] coord i ∘ D.raw bg i := (h₁.filter_mono hl').fun_comp (coord i)
  refine ⟨((hv.flank_child hc ht hz).mono_left hl).congr' (h₂.fun_comp _),fun u hu he e => ?_⟩
  obtain ⟨K,hK⟩ := hn.1 u hu he e
  refine ⟨K,?_⟩
  filter_upwards [hK.filter_mono hl,h₁,h₂] with x hx h₁ h₂
  change D.phase bg ε (top ha) x = coord (top ha) (D.raw bg (top ha) x) at h₁
  simpa only [Tree.crossingTerm,Pi.mul_apply,Expansion.weight,comp_apply,h₁,h₂] using hx
theorem Bounds.coverage {V : Tree n (ι→ℂ) a} {ha : a ≤ n+1}
    (hv : T.CenterLimits (D.route bg ε base) t c V ha) (hn : T.Excluded (D.phase bg ε) (D.route bg ε base) t V ha)
    (hc : V.Cleared J 0) (ht : ∀ᶠ x in T.points 0 (T.zone 0),((D.route bg ε base) 0 x).2 ∈ J)
    (hz : Tendsto (fun x => V.centerValue ((D.route bg ε base) 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c)) :
    D.Coverage bg C A r c V ha := by
  induction a with
  | zero => trivial
  | succ a ih => exact ⟨G.convergingRow h H hC hR hr hq hd hs hv hn hc ht hz,ih hv.2 hn.2 hc.next hz⟩
omit hs in
theorem Bounds.coverage_of_traversal {V : Tree n (ι→ℂ) (n+1)}
    (hc : V.Cleared J 0) (hv : T.Traversal (D.phase bg ε) (D.route bg ε base) J V)
    (hp : T.SidePhase (D.phase bg ε)) (he : T.EdgeError (D.phase bg ε) (D.route bg ε base) 0 V le_rfl)
    (hz : Tendsto (fun x => V.centerValue (base x).2) (T.points 0 (T.zone 0)) (𝓝 c))
    (hs : ∀ᶠ x in m,T.stage (2*V.trimCost) x ≤ -C) : D.Coverage bg C A r c V le_rfl := by
  obtain ⟨K,hK,hx⟩ := hv.ends
  exact G.coverage h H hC hR hr hq hd hs (hv.active_centers hc hp he hz)
    ((hv.exclude hp hc).later (by omega)) hc (hx.mem.mono fun _ ht => hK ht) hz
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Intrinsic.DeckCoverage
section -- module Hilbert16.Flags.Intrinsic.DeckRows
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Flags
variable {Y : Type} {n q k : ℕ} {J : Set Y} {U : Tree n Y q}
lemma Cleared.zero_branch (h : U.Cleared J 0) (hk : k ≤ q) : (U.centralBranch k).Cleared J 0 := by
  induction q with
  | zero =>
    have : k=0 := by omega
    subst k
    rwa [centralBranch_self]
  | succ q ih =>
    by_cases he : k=q+1
    · subst k;rwa [centralBranch_self]
    rw [centralBranch_step U (by omega)]
    exact ih h.next (by omega)
end Hilbert16.Transfer.Tree
namespace Hilbert16.Flags.Layout.Deck
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ}
  {A B r : ℝ} {i : Fin (n+1)} {J : Set (ι→ℂ)} {c : ℂ} {base : β × ℂ → Point n (ι→ℂ)}
omit [Fintype ι] in
theorem Coverage.row {U : Tree n (ι→ℂ) q} {h : q ≤ n+1} (hh : D.Coverage bg B A r c U h)
    (hi : i.val+1 ≤ q) : D.ConvergingRow bg B A r i (U.centralBranch (i.val+1)) c := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases he : i.val=q
    · have hi : i=top h := Fin.ext he
      subst i
      change D.ConvergingRow bg B A r (top h) (U.centralBranch (q+1)) c
      rw [Tree.centralBranch_self]
      exact hh.1
    rw [Tree.centralBranch_step U (by omega)]
    exact ih hh.2 (by omega)
variable {U : Tree n (ι→ℂ) (n+1)} {s : Filter (β × ℂ)} (h : D.Coverage bg B A r c U le_rfl)
  (hc : U.Cleared J 0) (hi : D.Inward bg y B A r i s)
  (hb : ∀ᶠ x in s,(base x).2 ∈ J)
  (hz : Tendsto (fun x => U.centerValue (base x).2) s (𝓝 c))
  (hr : Tendsto (Complex.re ∘ coord i ∘ D.raw bg i) s atTop)
include h hc hb hz
theorem Coverage.adjacent (hu : ∀ η>0,s ≤ D.overlap bg B i A r η) :
    Tendsto ((U.centralBranch i.val).root ∘ ((D.junction bg base i s hr)).after) s (𝓝 c) ∧
      ∀ t ∈ (U.centralBranch (i.val+1)).support.set,t < 0 → ∀ e,
        Expansion.Estimate s (fun x => (((D.junction bg base i s hr)).phase x).re)
          (Tree.crossingTerm ((D.junction bg base i s hr)).after ((D.junction bg base i s hr)).phase (U.centralBranch (i.val+1)) t) e := by
  let V := U.centralBranch (i.val+1)
  have hv : V.Cleared J 0 := hc.zero_branch i.isLt
  rw [← Tree.centralBranch_next _ i.isLt]
  change Tendsto ((V.next 0).root ∘ D.previous bg base i) s (𝓝 c) ∧
    ∀ t ∈ V.support.set,t < 0 → ∀ e,Expansion.Estimate s (fun x => (coord i (D.raw bg i x)).re)
      (Tree.crossingTerm (D.previous bg base i) (coord i ∘ D.raw bg i) V t) e
  by_cases h₀ : i=0
  · subst i
    rw [previous,if_pos rfl]
    change Tree n (ι→ℂ) 1 at V
    have he : V.centerValue = U.centerValue := Tree.centralBranch_value _ (by omega)
    have ht : (V.next 0).Cleared J 0 := hv.next
    obtain ⟨d,_,hd⟩ := ht.first_cost
    rw [← he] at hz
    refine ⟨hz.congr' (hb.mono fun x hx => (hd.terminal.1 (base x) hx).symm),fun t _ ht e => ?_⟩
    have hn : (V.next t).Null J := hv.below ht
    refine ⟨0,?_⟩
    filter_upwards [hb] with x hx
    have hu : (V.next t).root (base x) = 0 := by
      cases he : V.next t with
      | pair F => rw [he] at hn;exact hn [] _ hx (Tree.sign _)
    simp [Tree.crossingTerm,hu,Real.exp_nonneg]
  rw [previous,if_neg h₀]
  exact (h.row i.isLt).2 h₀ s hu
include hi in
theorem Coverage.inward :
    Tendsto ((U.centralBranch i.val).root ∘ ((D.junction bg base i s hr)).after) s (𝓝 c) ∧
      ∀ t ∈ (U.centralBranch (i.val+1)).support.set,t < 0 → ∀ e,
        Expansion.Estimate s (fun x => (((D.junction bg base i s hr)).phase x).re)
          (Tree.crossingTerm ((D.junction bg base i s hr)).after ((D.junction bg base i s hr)).phase (U.centralBranch (i.val+1)) t) e :=
  h.adjacent hc hb hz hr hi.1
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Intrinsic.DeckRows
section -- module Hilbert16.Flags.Intrinsic.MaskTuple
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response.Masks.Formula
variable {ι I X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  {l : Filter ι} {x : ι → X} {M : Masks l} {f q : ι → X → Y}
theorem clm [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ E] (h : M.Formula x f q) (L : Y →L[ℂ] E) :
    M.Formula x (fun i => L ∘ f i) (fun i => L ∘ q i) :=
  ⟨fun n => (h.pair n).linear (L.restrictScalars ℝ),h.hol.mono fun _ hh => (L.analyticAt _).comp hh,h.agree.fun_comp L⟩
lemma plus {g r : ι → X → Y} (h : M.Formula x f q) (k : M.Formula x g r) :
    M.Formula x (f+g) (q+r) :=
  ⟨fun n => (h.pair n).add (k.pair n),(h.hol.and k.hol).mono fun _ h => h.1.add h.2,h.agree.add k.agree⟩
theorem sum (s : Finset I) {g r : I → ι → X → Y} (h : ∀ i ∈ s,M.Formula x (g i) (r i)) :
    M.Formula x (∑ i ∈ s,g i) (∑ i ∈ s,r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact .pure (fun _ => ExpJets.const _ (ExpBound.const M.large 0)) (.of_forall fun _ => analyticAt_const)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).plus (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem pi [Fintype I] [IsScalarTower ℝ ℂ Y] {g r : ι → X → I → Y}
    (h : ∀ j,M.Formula x (fun i w => g i w j) (fun i w => r i w j)) : M.Formula x g r := by
  classical
  let A := fun j : I => ContinuousLinearMap.pi (fun k : I => if k=j then ContinuousLinearMap.id ℂ Y else 0)
  have he (F : ι → X → I → Y) : (∑ j,fun i => A j ∘ fun w => F i w j) = F := by
    ext i w k
    simp [A]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj;simp [Ne.symm hj]
    simp
  rw [← he g,← he r]
  exact sum Finset.univ (fun j _ => (h j).clm (A j))
end Hilbert16.Flags.Response.Masks.Formula
end
end -- module Hilbert16.Flags.Intrinsic.MaskTuple
section -- module Hilbert16.Flags.Intrinsic.SightTuple
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι I : Type} [Fintype ι] [Fintype I] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
namespace Sight
variable {P : L.Sight bg y i} {F : Point n (ι→ℂ) → I → ℂ} {g : (I→ℂ) → ℂ} {S : Set (I→ℂ)}
public def InsideTuple (P : L.Sight bg y i) (F : Point n (ι→ℂ) → I → ℂ) (S : Set (I→ℂ)) :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ K ⊆ S,IsCompact K ∧ ∀ᶠ z in P.region δ,F (P.point z) ∈ K
lemma inside_box {m : Filter β} {w : β → I → ℂ} {D : I → Set ℂ}
    (h : ∀ j,∃ K ⊆ D j,IsCompact K ∧ ∀ᶠ z in m,w z j ∈ K) :
    ∃ K ⊆ Set.pi univ D,IsCompact K ∧ ∀ᶠ z in m,w z ∈ K := by
  choose K hs ha ht using h
  exact ⟨Set.pi univ K,fun _ h j _ => hs j (h j trivial),isCompact_univ_pi ha,
    (eventually_all.mpr ht).mono fun _ h j _ => h j⟩
lemma Inside.tuple {D : I → Set ℂ} (h : ∀ j,P.Inside (fun x => F x j) (D j)) :
    P.InsideTuple F (Set.pi univ D) :=
  (eventually_all.mpr h).mono fun _ ht => inside_box ht
theorem Tests.operate_tuple (h : ∀ j,P.Tests (fun x => F x j)) (hc : P.InsideTuple F S) (hg : AnalyticOnNhd ℂ g S) :
    P.Tests (g ∘ F) := by
  filter_upwards [P.site,eventually_all.mpr h,hc] with δ h hh ht
  obtain ⟨H,hH⟩ := h
  choose R hs using hh
  obtain ⟨K,hK,ha,ht⟩ := ht
  let A := fun w j => (R j).live w
  let B := fun x w j => (R j).frozen x w
  have hR := eventually_all.mpr fun j => (H.equivalent.mp (hs j)).2
  have hF : H.masks.Formula (lowerPoint i ∘ P.point) (fun _ => A) (fun x => B (P.point x)) :=
    Masks.Formula.pi fun j => (H.equivalent.mp (hs j)).1
  let z := Reexpansion.read (fun _ => A) (lowerPoint i ∘ P.point)
  have hv : ∀ᶠ t in P.region δ,z t ∈ K := by
    filter_upwards [hH.exacts,hR,ht] with x hx hr ht
    have he : F (P.point x) = z x := funext fun j => (hr j).self_of_nhds _ hx rfl
    rwa [he] at ht
  have he : ∀ᶠ x in P.region δ,AnalyticAt ℂ g (z x) := hv.mono fun _ h => hg _ (hK h)
  have hG : H.masks.Formula z (fun _ => g) (fun _ => g) := by
    refine .pure (fun k => ⟨he.mono fun _ he => he.restrictScalars.contDiffAt,fun j _ => ?_⟩) he
    have hC : ContinuousOn (iteratedFDeriv ℝ j g) K := fun a h =>
      (((hg a (hK h)).restrictScalars.contDiffAt (n:=j)).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
    obtain ⟨C,hC⟩ := ha.exists_bound_of_continuousOn hC
    exact ExpBound.bounded H.masks.large (hv.mono fun _ h => hC _ h)
  let V : RowFormula n (ι→ℂ) := ⟨g ∘ A,fun a => g ∘ B a⟩
  refine ⟨V,H.restore (S:=V) (hG.comp hF) ?_⟩
  filter_upwards [hR] with x hx
  filter_upwards [eventually_all.mpr hx] with t ht a ha hy
  exact congrArg g (funext fun j => ht j a ha hy)
end Sight
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.SightTuple
section -- module Hilbert16.Flags.Intrinsic.RegisterTuple
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Register
open Transfer Complexify
variable {α ι I : Type} [Fintype ι] [Fintype I] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  (C : L.Register bg y) (S : Set (I→ℂ)) {q : ℕ} {J : Set (ι→ℂ)} {D : I → Tree n (ι→ℂ) q}
public def InsideTuple : {q : ℕ} → (I → Tree n (ι→ℂ) q) → Prop
  | 0,_ => True
  | q+1,D => (∀ (i : Fin (n+1)),i.val = q → ∀ s ∈ C.active i,s.InsideTuple (Tree.feed D) S) ∧
      (∀ j ∈ C.edge q,∃ K ⊆ S,IsCompact K ∧ ∀ᶠ z in j.l,Tree.feed (Tree.centers D) (j.after z) ∈ K) ∧
      InsideTuple (Tree.centers D)
variable {C S}
lemma Inside.tuple {s : I → Set ℂ} (h : ∀ i,C.Inside (s i) (D i)) :
    C.InsideTuple (Set.pi univ s) D := by
  induction q with
  | zero => trivial
  | succ q ih =>
    exact ⟨fun k hk r hr => Sight.Inside.tuple (fun j => (h j).1 k hk r hr),
      fun r hr => Sight.inside_box (fun j => (h j).2.1 r hr),ih (fun j => (h j).2.2)⟩
theorem InsideTuple.operands (h : C.InsideTuple S D) (hd : ∀ i,C.panel.Fits J (D i)) :
    C.panel.Operands S D := by
  induction q with
  | zero => exact fun _ _ => C.fields_zero
  | succ q ih =>
    refine ⟨fun g hg => C.fields_iff.mpr fun i hi s hs => ?_,h.2.1,ih h.2.2 (fun i => (hd i).next 0)⟩
    exact Sight.Tests.operate_tuple (fun j => (C.fields_iff.mp (hd j).root) i hi s hs)
      (h.1 i (Nat.succ.inj hi) s hs) hg
theorem InsideTuple.operation [DecidableEq I] (h : C.InsideTuple S D) (hd : ∀ i,C.panel.Fits J (D i))
    (hc : ∀ i,(D i).Clean) (ht : MapsTo (Tree.tipFeed D) J S) {g : (I→ℂ) → ℂ} (hg : AnalyticOnNhd ℂ g S) :
    C.panel.Fits J (Tree.operation D hc g) :=
  Panels.Fits.operation hd hc ht (h.operands hd) hg
end Hilbert16.Flags.Layout.Register
end
end -- module Hilbert16.Flags.Intrinsic.RegisterTuple
section -- module Hilbert16.Flags.Intrinsic.RegisterTrim
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Register
open Transfer Complexify Expansion
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  (C : L.Register bg y) {q : ℕ} {J K : Set (ι→ℂ)} {D : Tree n (ι→ℂ) q} {S : Set ℂ}
public def Fewer (C' : L.Register bg y) :=
  (∀ i,C.active i ⊆ C'.active i) ∧ (∀ i,C.edge i ⊆ C'.edge i)
public def EndsIn (J : Set (ι→ℂ)) := ∀ j ∈ C.edge 0,∀ᶠ z in j.l,(j.after z).2 ∈ J
public def Excludes : {q : ℕ} → Tree n (ι→ℂ) q → Prop
  | 0,_ => True
  | q+1,D => (∀ j ∈ C.edge q,∀ t ∈ D.support.set,t < 0 →
      ∀ d,Expansion.Estimate j.l (fun z => (j.phase z).re) (Tree.crossingTerm j.after j.phase D t) d) ∧
      Excludes (D.next 0)
variable {C} {C' : L.Register bg y}
theorem Fewer.checked (h : C.Fewer C') (ht : C'.panel.Checked D) : C.panel.Checked D := by
  induction q with
  | zero => exact C.fields_zero
  | succ q ih =>
    exact ⟨C'.mono h.1 ht.1,fun j hj => ht.2.1 j (h.2 _ hj),fun t => ih (ht.2.2 t)⟩
lemma Fewer.fits (h : C.Fewer C') (ht : C'.panel.Fits J D) : C.panel.Fits J D :=
  ⟨ht.legal,h.checked ht.checked⟩
lemma EndsIn.terminal (h : C.EndsIn J) {j : Junction n (ι→ℂ)} (hj : j ∈ C.edge q) :
    ∀ᶠ z in j.l,q = 0 → (j.after z).2 ∈ J := by
  by_cases he : q = 0
  · rw [he] at hj;exact (h j hj).mono fun _ hx _ => hx
  exact .of_forall fun _ he' => (he he').elim
theorem Inside.settle (h : C.Inside S D) (hc : D.Cleared J 0) (he : C.EndsIn J) :
    C.Inside S D.settle := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨h.1,fun j hj => ?_,?_⟩
    · obtain ⟨K,hK,hk,hu⟩ := h.2.1 j hj
      refine ⟨K,hK,hk,?_⟩
      filter_upwards [he.terminal hj,hu] with x hx hu
      have hv : (D.next 0).Cleared J 0 := hc.next
      rwa [Tree.settle_center,hv.evaluates hx]
    rw [Tree.settle_center];exact ih h.2.2 hc.next
theorem Excludes.settle (h : C.Excludes D) (ht : C.panel.Fits K D) (hc : D.Cleared J 0)
    (he : C.EndsIn J) : C.panel.Fits K D.settle := by
  induction q with
  | zero => exact ⟨ht.legal.settle,C.fields_zero⟩
  | succ q ih =>
    refine ⟨ht.legal.settle,ht.root,fun j hj => ?_,fun t => ?_⟩
    · have hz := Tree.Crossing.trim (ht.checked.2.1 j hj) (h.1 j hj)
      have ha : q = 0 → ∀ᶠ u in j.l,(j.after u).2 ∈ J :=
        fun hq => (he.terminal hj).mono fun _ h => h hq
      refine (Tree.crossing_iff _ _ _).mpr fun d => ?_
      exact ((Tree.crossing_iff _ _ _).mp hz d).mono
        ((Tree.crossingError_settle hc ha d).mono fun _ hh => (congrArg norm hh).le)
    rcases lt_trichotomy t 0 with hu|rfl|hu
    · rw [Tree.settle_off _ hu.ne,Tree.trim_next_neg _ hu]
      exact (Panels.Fits.zero (J:=K)).checked
    · rw [Tree.settle_center];exact (ih h.2 (ht.next 0) hc.next).checked
    rw [Tree.settle_off _ hu.ne',Tree.trim_next_pos _ hu]
    exact (ht.next t).checked
end Hilbert16.Flags.Layout.Register
end
end -- module Hilbert16.Flags.Intrinsic.RegisterTrim
section -- module Hilbert16.Flags.Intrinsic.RegisterLimits
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Register
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  (C : L.Register bg y) {U : Tree n (ι→ℂ) q} {c : ℂ} {S : Set ℂ}
public structure Limits (U : Tree n (ι→ℂ) q) (c : ℂ) : Prop where
  active : ∀ (i : Fin (n+1)),i.val+1 ≤ q → ∀ s ∈ C.active i,s.Reaches (U.centralBranch (i.val+1)).root c
  edge : ∀ (i : Fin (n+1)),i.val+1 ≤ q → ∀ j ∈ C.edge i.val,
    Tendsto ((U.centralBranch i.val).root ∘ j.after) j.l (𝓝 c)
  exclude : ∀ (i : Fin (n+1)),i.val+1 ≤ q → ∀ j ∈ C.edge i.val,∀ t ∈ (U.centralBranch (i.val+1)).support.set,t < 0 →
    ∀ d,Expansion.Estimate j.l (fun z => (j.phase z).re) (Tree.crossingTerm j.after j.phase (U.centralBranch (i.val+1)) t) d
variable {C}
lemma Limits.next {U : Tree n (ι→ℂ) (q+1)} (h : C.Limits U c) : C.Limits (U.next 0) c := by
  constructor
  · intro i hi;rw [← Tree.centralBranch_step U hi];exact h.active i (by omega)
  · intro i hi;rw [← Tree.centralBranch_step U (show i.val ≤ q by omega)];exact h.edge i (by omega)
  intro i hi;rw [← Tree.centralBranch_step U hi];exact h.exclude i (by omega)
theorem Limits.excludes (h : C.Limits U c) (hq : q ≤ n+1) : C.Excludes U := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,ih h.next (by omega)⟩
    have hu := h.exclude (top hq) le_rfl
    change ∀ j ∈ C.edge q,∀ t ∈ (U.centralBranch (q+1)).support.set,t < 0 →
      ∀ d,Expansion.Estimate j.l (fun z => (j.phase z).re) (Tree.crossingTerm j.after j.phase (U.centralBranch (q+1)) t) d at hu
    rwa [Tree.centralBranch_self] at hu
theorem Limits.inside (h : C.Limits U c) (hq : q ≤ n+1) (hs : S ∈ 𝓝 c) : C.Inside S U := by
  obtain ⟨K,hK,hc,hk⟩ := compact_refine hs
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,?_,ih h.next (by omega)⟩
    · rintro i rfl s hs
      have hh := h.active i le_rfl s hs
      rw [Tree.centralBranch_self] at hh
      exact hh.mono fun _ ht => ⟨K,hk,hc,ht.eventually hK⟩
    intro j hj
    have ht := h.edge (top hq) le_rfl j hj
    change Tendsto ((U.centralBranch q).root ∘ j.after) j.l (𝓝 c) at ht
    rw [Tree.centralBranch_step _ le_rfl,Tree.centralBranch_self] at ht
    exact ⟨K,hk,hc,ht.eventually hK⟩
end Hilbert16.Flags.Layout.Register
end
end -- module Hilbert16.Flags.Intrinsic.RegisterLimits
section -- module Hilbert16.Flags.Intrinsic.RegisterDeck
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ)
public structure SampleSet where
  β : Type
  m : Filter β
  D : L.Deck m ι
  A : ℝ
  B : ℝ
  p : ℝ
  M : ℝ
  d : ℕ
  k : ℕ
  H : D.Data bg y M A B p d k
  base : β × ℂ → Point n (ι→ℂ)
variable {L bg y}
lemma Inward.late {β : Type} {m : Filter β} {D : L.Deck m ι} {A B p : ℝ} {i : Fin (n+1)} {s : Filter (β × ℂ)}
    (h : D.Inward bg y B A p i s) : s ≤ late m B :=
  ((h.1 1 one_pos).trans inf_le_left).trans inf_le_left
namespace SampleSet
variable (P : SampleSet L bg y) [l.NeBot] (S : Set (SampleSet L bg y)) (E : L.Register bg y)
  {i : Fin (n+1)} {U : Tree n (ι→ℂ) (n+1)} {J : Set (ι→ℂ)} {c : ℂ}
public def joints (q : ℕ) : Set (Junction n (ι→ℂ)) := {z | ∃ i : Fin (n+1),i.val=q ∧
    ∃ s,∃ hs : Tendsto (Complex.re ∘ coord i ∘ P.D.raw bg i) s atTop,
      P.D.Inward bg y P.B P.A P.p i s ∧ z = P.D.junction bg P.base i s hs}
public def register : L.Register bg y where
  active i := E.active i ∪ {s | ∃ P ∈ S,s=P.H.sight i}
  edge q := E.edge q ∪ {j | ∃ P ∈ S,j ∈ P.joints q}
variable {S}
lemma accepted (h : P ∈ S) : P.H.Accepted P.base (register S E) :=
  ⟨fun _ => .inr ⟨P,h,rfl⟩,fun i s hs ht => .inr ⟨P,h,i,rfl,s,hs,ht,rfl⟩⟩
lemma extra : E.Fewer (register S E) := ⟨fun _ _ => Or.inl,fun _ _ => Or.inl⟩
variable {P E}
lemma fewer {T : Set (SampleSet L bg y)} {F : L.Register bg y} (ht : S ⊆ T) (he : E.Fewer F) :
    (register S E).Fewer (register T F) := by
  constructor
  · rintro i s (hs|⟨P,hp,hs⟩)
    · exact .inl (he.1 i hs)
    exact .inr ⟨P,ht hp,hs⟩
  rintro q j (hj|⟨P,hp,hj⟩)
  · exact .inl (he.2 q hj)
  exact .inr ⟨P,ht hp,hj⟩
lemma ends (h : E.EndsIn J) (hb : ∀ P ∈ S,∀ᶠ x in late P.m P.B,(P.base x).2 ∈ J) :
    (register S E).EndsIn J := by
  rintro j (hj|⟨P,hp,i,hi,s,hs,hu,rfl⟩)
  · exact h j hj
  have he : i=0 := Fin.ext hi
  change ∀ᶠ x in s,(P.D.previous bg P.base i x).2 ∈ J
  rw [previous,if_pos he]
  exact (hb P hp).filter_mono hu.late
theorem limits (h : E.Limits U c) (hc : U.Cleared J 0)
    (hv : ∀ P ∈ S,P.D.Coverage bg P.B P.A P.p c U le_rfl)
    (hb : ∀ P ∈ S,∀ᶠ x in late P.m P.B,(P.base x).2 ∈ J)
    (hz : ∀ P ∈ S,Tendsto (fun x => U.centerValue (P.base x).2) (late P.m P.B) (𝓝 c)) :
    (register S E).Limits U c := by
  constructor
  · rintro i hi s (hs|⟨P,hp,rfl⟩)
    · exact h.active _ hi _ hs
    exact ((hv P hp).row hi).1
  · rintro i hi j (hj|⟨P,hp,r,hr,s,hs,hu,rfl⟩)
    · exact h.edge _ hi _ hj
    have he := Fin.ext hr
    subst r
    exact ((hv P hp).inward hc hu ((hb P hp).filter_mono hu.late) ((hz P hp).mono_left hu.late) hs).1
  rintro i hi j (hj|⟨P,hp,r,hr,s,hs,hu,rfl⟩)
  · exact h.exclude _ hi _ hj
  have he := Fin.ext hr
  subst r
  exact ((hv P hp).inward hc hu ((hb P hp).filter_mono hu.late) ((hz P hp).mono_left hu.late) hs).2
end SampleSet
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Intrinsic.RegisterDeck
section -- module Hilbert16.Flags.Intrinsic.RegisterFixed
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.TestPath
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ)
public structure FixedSet where
  a : α
  b : Fin (n+1) → ℂ → ℂ
  A : ℝ
  B : ℝ
  U : ℝ
  p : ℝ
  M : ℝ
  drift : Option ℝ
  T : L.TestPath a b A B U p drift
  X : ℕ → ℂ → Point n (ι→ℂ)
  W : Fin (n+1) → ℂ → ℂ
  hc : L.FreezeContext M y bg
  hA : M ≤ A
  hU : 2 ≤ U
  hv : ∀ i,T.moving.MasterTrial y bg i (X (i.val+1) ∘ Prod.snd)
  hw : T.moving.Similar (fun i => W i ∘ Prod.snd)
namespace FixedSet
variable {L bg y} (P : FixedSet L bg y) (i : Fin (n+1))
public def inputs (q : ℕ) : ℝ × ℂ → Point n (ι→ℂ) := P.X q ∘ Prod.snd
public def phases (i : Fin (n+1)) : ℝ × ℂ → ℂ := P.W i ∘ Prod.snd
public def joint := P.hw.joint P.inputs i
variable [l.NeBot]
public def sight := (P.hv i).sight P.hc P.hA P.hU
variable (S : Set (FixedSet L bg y))
public def register : L.Register bg y where
  active i := {s | ∃ P ∈ S,s=P.sight i}
  edge q := {j | ∃ P ∈ S,∃ i : Fin (n+1),i.val=q ∧ j=P.joint i}
variable {S}
theorem accepted (h : P ∈ S) : P.T.moving.Registered P.hc P.hA P.hU P.phases P.inputs (register S) P.hv P.hw :=
  ⟨fun _ => ⟨P,h,rfl⟩,fun i => ⟨P,h,i,rfl,rfl⟩⟩
lemma fewer {R : Set (FixedSet L bg y)} (ht : S ⊆ R) : (register S).Fewer (register R) :=
  ⟨fun _ _ ⟨P,hp,he⟩ => ⟨P,ht hp,he⟩,fun _ _ ⟨P,hp,he⟩ => ⟨P,ht hp,he⟩⟩
lemma ends {J : Set (ι→ℂ)} (hb : ∀ P ∈ S,∀ᶠ x in P.T.moving.points 0 (P.T.moving.zone 0),(P.inputs 0 x).2 ∈ J) :
    (register S).EndsIn J := by
  rintro _ ⟨P,hp,i,hi,rfl⟩
  have he : i=0 := Fin.ext hi
  subst i
  exact (hb P hp).filter_mono (P.T.moving.narrow_zone 0 0)
end FixedSet
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Flags.Intrinsic.RegisterFixed
section -- module Hilbert16.Flags.OutwardPool
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι H : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
namespace Outward
open Expansion
public structure Traced (i : Fin (n+1)) (Y' H : Type) where
  j : Junction n Y'
  tag : j.ι → H
  phase : j.phase =ᶠ[j.l] coord i ∘ j.before
variable (E : ∀ i : Fin (n+1),Set (Traced i (ι→ℂ) H))
public def gather (i : Fin (n+1)) := ⨆ e ∈ E i,map (e.j.record e.tag) e.j.l
omit [Fintype ι] in
lemma gathered {P : (TracePoint n (ι → ℂ) H) → Prop} : (∀ᶠ x in gather E i,P x) ↔ ∀ e ∈ E i,∀ᶠ x in e.j.l,P (e.j.record e.tag x) := by
  simp only [gather,eventually_iSup,eventually_map]
public def collect : L.Outward bg y H where
  pool := gather E
  rises i := tendsto_atTop.mpr fun C => (gathered E).mpr fun e _ =>
    ((e.j.large.eventually_ge_atTop C).and e.phase).mono fun x hx => by
      change C ≤ (coord i (e.j.before x)).re
      simpa only [comp_apply,hx.2] using hx.1
variable (S : L.Outward bg y H) (Q : L.Register bg y)
lemma extra : Q.Fewer (S.register Q) := ⟨fun _ _ h => h,fun _ _ => Or.inl⟩
variable {S Q}
lemma fewer {R : L.Outward bg y H} {Q' : L.Register bg y}
    (hr : ∀ i,R.pool i ≤ S.pool i) (hQ : Q'.Fewer Q) : (R.register Q').Fewer (S.register Q) := by
  refine ⟨hQ.1,?_⟩
  rintro q j (hj|⟨i,hi,he,t,ht⟩)
  · exact .inl (hQ.2 q hj)
  exact .inr ⟨i,hi,he,t,ht.mono_right (inf_le_inf_right _ (hr i))⟩
variable (L bg y)
lemma collect_mono {E' : ∀ i : Fin (n+1),Set (Traced i ((ι → ℂ)) H)} (he : ∀ i,E' i ⊆ E i) (i : Fin (n+1)) :
    ((collect (L:=L) (bg:=bg) (y:=y) E').pool i) ≤ (collect (L:=L) (bg:=bg) (y:=y) E).pool i :=
  fun _ ht => (gathered E').mpr fun e h => (gathered E).mp ht e (he _ h)
variable {E L bg y}
lemma enters {e : Traced i ((ι → ℂ)) H} (he : e ∈ E i) : Tendsto (e.j.record e.tag) e.j.l ((((collect (L:=L) (bg:=bg) (y:=y) E))).pool i) :=
  fun _ hv => (gathered E).mp hv e he
lemma ends {J : Set ((ι → ℂ))} (hQ : Q.EndsIn J) (hE : ∀ e ∈ E 0,∀ᶠ x in e.j.l,(e.j.after x).2 ∈ J) :
    ((((collect (L:=L) (bg:=bg) (y:=y) E))).register Q).EndsIn J := by
  rintro j (hj|⟨i,hi,hp,t,ht⟩)
  · exact hQ j hj
  have h₀ : i=0 := Fin.ext hi
  subst i
  have h : ∀ᶠ x in (((collect (L:=L) (bg:=bg) (y:=y) E))).pool 0,x.after.2 ∈ J := (gathered E).mpr hE
  exact (ht.mono_right inf_le_left).eventually h
end Outward
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.OutwardPool
section -- module Hilbert16.Flags.OutwardSamples
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι H : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open Outward
variable {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
namespace TestPath.FixedSet
variable (P : TestPath.FixedSet L bg y)
public def OwnPhase := ∀ i,P.phases i =ᶠ[P.T.moving.flank i 0] coord i ∘ P.inputs (i.val+1)
public def trace (i : Fin (n+1)) (h : P.T.moving.SidePhase P.phases) (hp : P.OwnPhase) : Traced i ((ι → ℂ)) (α × ℂ) :=
  ⟨⟨ℝ × ℂ,P.T.moving.flank i 0,P.phases i,h.large i 0,P.inputs (i.val+1),P.inputs i.val⟩,
    fun x => (P.a,x.2),hp i⟩
end TestPath.FixedSet
namespace Deck.SampleSet
variable (P : Deck.SampleSet L bg y)
public def trace (i : Fin (n+1)) (s : Filter (P.β × ℂ)) (hs : Tendsto (re ∘ coord i ∘ P.D.raw bg i) s atTop) :
    Traced i ((ι → ℂ)) (α × ℂ) :=
  ⟨P.D.junction bg P.base i s hs,fun x => (P.D.a x.1,x.2),.rfl⟩
end Deck.SampleSet
namespace Outward
variable (S E)
public def samples (i : Fin (n+1)) : Set (Traced i ((ι → ℂ)) (α × ℂ)) :=
  {e | ∃ P ∈ S,∃ s hs,(∀ η>0,s ≤ P.D.overlap bg P.B i P.A P.p η) ∧ e=P.trace i s hs} ∪
  {e | ∃ P ∈ E,∃ h hp,e=P.trace i h hp}
public def mixed : L.Outward bg y := collect (samples S E)
public def mixedRegister [l.NeBot] := (mixed S E).register (Deck.SampleSet.register S (TestPath.FixedSet.register E))
variable {S E} {S' : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
theorem mixed_mono [l.NeBot] (hs : S' ⊆ S) (he : E' ⊆ E) : (mixedRegister S' E').Fewer (mixedRegister S E) := by
  have h : ∀ i,samples S' E' i ⊆ samples S E i := by
    rintro i e (⟨P,hp,h⟩|⟨P,hp,h⟩)
    · exact .inl ⟨P,hs hp,h⟩
    exact .inr ⟨P,he hp,h⟩
  exact fewer (S:=mixed S E) (R:=mixed S' E') (collect_mono L bg y (samples S E) h)
    (Deck.SampleSet.fewer hs (TestPath.FixedSet.fewer he))
end Outward
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.OutwardSamples
section -- module Hilbert16.Flags.OutwardTest
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι H : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open Outward
variable {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
namespace TestPath.FixedSet
variable {P : TestPath.FixedSet L bg y} (h : P ∈ E)
include h
lemma outward (hp : P.T.moving.SidePhase P.phases) (hw : P.OwnPhase) :
    P.T.moving.OutwardTest (mixed S E) P.phases P.inputs := by
  refine ⟨P.hv,hw,fun i => ⟨fun x => (P.a,x.2),?_⟩⟩
  exact enters (L:=L) (bg:=bg) (y:=y) (show P.trace i hp hw ∈ samples S E i from .inr ⟨P,h,hp,hw,rfl⟩)
end TestPath.FixedSet
namespace Deck
variable {D : L.Deck m ι} {d k : ℕ} {ε R₀ q' : ℝ} {T : L.Roaming m A R₀ U q' 0}
  (h : D.At bg ε T) (hR : R₀ ≤ B) (V : D.Data bg y M A B p d k)
  (hu : U < p) (G : D.Bounds bg y A B p U ε d) (K : D.Charges bg A B p ε)
  (base : β × ℂ → Point n (ι→ℂ))
public def Data.packet : SampleSet L bg y := ⟨β,m,D,A,B,p,M,d,k,V,base⟩
variable [l.NeBot] [m.NeBot]
include h hR V hu G K
theorem Bounds.outward (hs : V.packet base ∈ S) : T.OutwardTest (mixed S E) (D.phase bg ε) (D.route bg ε base) := by
  refine ⟨fun _ => G.trial h hR V hu,fun _ => .rfl,fun i => ?_⟩
  obtain ⟨he,hb,ha,hz⟩ := G.actual_pair h hR V base (i:=i) (.inr rfl)
  let P := V.packet base
  let s := T.flank i 0
  have ht : Tendsto (re ∘ coord i ∘ D.raw bg i) s atTop :=
    ((G.phases h hR V hu K).2.1.large i 0).congr' (hz.fun_comp re)
  let t := P.trace i s ht
  have hm : t ∈ samples S E i := .inl ⟨P,hs,s,ht,he,rfl⟩
  refine ⟨fun x => (D.a x.1,x.2),(enters (L:=L) (bg:=bg) (y:=y) hm).congr' ?_⟩
  filter_upwards [hb,ha] with x hb ha
  rw [hb,ha]
  rfl
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.OutwardTest
section -- module Hilbert16.Flags.Intrinsic.SelectedChannels
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n d k : ℕ}
  {L : Layout f l n} {A B p q M : ℝ} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} [l.NeBot]
public def Contains {m : Filter β} (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (T : L.TargetFamily m B (Y:=ι→ℂ)) (A p q : ℝ) :=
  ∀ i δ η,0 < δ → δ < η → Tendsto T.select (T.part A p i δ) (D.active bg B i A q η)
section
variable {m : Filter β} {D : L.Deck m ι} {T : L.TargetFamily m B (Y:=ι→ℂ)}
omit [l.NeBot] [Fintype ι] in
lemma Contains.overlap (h : D.Contains bg T A p q) {δ η : ℝ} (hd : 0 < δ) (he : δ < η) :
    Tendsto T.select (T.overlap A p i δ) (D.overlap bg B i A q η) :=
  tendsto_inf.mpr ⟨(h _ _ _ hd he).mono_left inf_le_left,(h _ _ _ hd he).mono_left inf_le_right⟩
theorem contains_of_shift (ht : Tendsto T.select m (late m B))
    (hr : T.Shift ((D.sample bg B).reindex ht) d)
    (hs : T.Attains bg univ) (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ)) :
    D.Contains bg T A p q := by
  intro i δ η hδ hη
  have hv : Tendsto id (T.part A p i δ) m := tendsto_id.mono_left inf_le_left
  refine tendsto_inf.mpr ⟨ht.mono_left inf_le_left,tendsto_principal.mpr ?_⟩
  have hx : ∀ᶠ x in T.part A p i δ,T.place x ∈ L.targetActive (T.anchor x) (T.background x) A B p i δ :=
    le_principal_iff.mp inf_le_right
  have hu := (hr.reindex hv).active (hs.reindex hv) hA hp hq hd hδ.le hη hx
  exact hu
end
theorem Contains.samples {m : Filter β} {T : L.TargetFamily m B (Y:=ι→ℂ)} {D : L.Deck m ι}
    (h : D.Contains bg T A p q) (H : D.Data bg y M A B q d k) {F : Point n (ι→ℂ) → ℂ}
    {z : β → Point n (ι→ℂ)} (hz : D.raw bg i ∘ T.select =ᶠ[m] z) (hf : (H.sight i).Tests F) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ S,samples L i z T.place bg F S (T.part A p i δ) := by
  obtain ⟨η,hη,hδ⟩ := ((TestPath.small_parameters one_pos).and hf).exists
  filter_upwards [TestPath.small_parameters (half_pos hη.1)] with δ hd
  obtain ⟨S,hS⟩ := hδ
  refine ⟨S,fun N => ?_⟩
  obtain ⟨r,hr,C,hC⟩ := hS N
  refine ⟨r,hr,C,?_⟩
  filter_upwards [(h i δ η hd.1 (hd.2.trans_lt (half_lt_self hη.1))).eventually hC,hz.filter_mono inf_le_left] with x hx he
  rw [← he];exact hx
variable (j : Junction n (ι→ℂ)) {m : Filter j.ι} {T : L.TargetFamily m B (Y:=ι→ℂ)}
  {D : L.Deck m ι} {base : j.ι × ℂ → Point n (ι→ℂ)}
  {S : Set (SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
theorem Contains.transition (h : D.Contains bg T A p q) (H : D.Data bg y M A B q d k)
    (hH : H.packet base ∈ S) (hs : ∀ δ>0,j.l ≤ T.overlap A p i δ)
    (hb : D.raw bg i ∘ T.select =ᶠ[j.l] j.before)
    (ha : D.previous bg base i ∘ T.select =ᶠ[j.l] j.after)
    (hp : j.phase =ᶠ[j.l] coord i ∘ j.before) {side : Bool}
    (ht : Tendsto j.before j.l (L.sampleBorder y bg i side)) :
    ∃ e ∈ (Outward.mixedRegister S E).edge i.val,j.Refines e := by
  let s := map T.select j.l
  have hv : ∀ δ>0,s ≤ D.overlap bg B i A q δ := fun δ hd =>
    (h.overlap (half_pos hd) (half_lt_self hd)).mono_left (hs _ (half_pos hd))
  have he : (coord i ∘ D.raw bg i) ∘ T.select =ᶠ[j.l] j.phase := (hb.fun_comp (coord i)).trans hp.symm
  have hr : Tendsto (Complex.re ∘ coord i ∘ D.raw bg i) s atTop :=
    tendsto_map'_iff.mpr (j.large.congr' (he.symm.fun_comp Complex.re))
  have hu : Tendsto (D.raw bg i) s (L.sampleBorder y bg i side) := tendsto_map'_iff.mpr (ht.congr' hb.symm)
  let P := H.packet base
  let e := D.junction bg base i s hr
  refine ⟨e,?_,?_⟩
  · cases side
    · exact .inl (.inr ⟨P,hH,i,rfl,s,hr,⟨hv,hu⟩,rfl⟩)
    have hc : P.trace i s hr ∈ Outward.samples S E i := .inl ⟨P,hH,s,hr,hv,rfl⟩
    exact .inr ⟨i,rfl,.rfl,fun x => (D.a x.1,x.2),tendsto_inf.mpr
      ⟨Outward.enters hc,tendsto_comap_iff.mpr hu⟩⟩
  intro R hR
  change ∀ᶠ x in j.l,(j.phase x,j.before x,j.after x) ∈ R
  change ∀ᶠ x in j.l,(((coord i ∘ D.raw bg i) ∘ T.select) x,(D.raw bg i ∘ T.select) x,
    (D.previous bg base i ∘ T.select) x) ∈ R at hR
  filter_upwards [hR,hb,ha,he] with x hx hb ha hp
  rwa [hp,hb,ha] at hx
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Intrinsic.SelectedChannels
section -- module Hilbert16.Flags.Intrinsic.VisitsCompact
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
variable (hU : 2 ≤ U) (K : D.Charges bg A B p ε)
variable (base : β × ℂ → Point n (ι→ℂ))
variable {s : Filter (β × ℂ)}
variable {J : Set (ι→ℂ)} (Q : L.Register bg y)
include h hR H hu G hU K
theorem Bounds.visits_compact (he : ∃ K' ⊆ J,T.Endpoints (D.route bg ε base) K')
    (hC : H.Accepted base Q) : T.Visits ((D.phase bg ε)) (D.route bg ε base) Q.panel J := by
  refine ⟨?_,?_,he,(G.phases h hR H hu K).2.2⟩
  · rintro i _ ⟨F,hF,rfl⟩
    exact G.near h hR H hu hU K (Q.fields_at.mp hF.root _ (hC.1 i))
  intro i F hF
  have hl := G.narrow_large h hR H hu K (i:=i)
  exact G.crosses h hR H base (.inl rfl) hl
    (hF.checked.2.1 _ (hC.2 i _ hl (G.inward h hR H hu hU)))
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.VisitsCompact
section -- module Hilbert16.Flags.OutwardVisit
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
variable (hU : 2 ≤ U) (K : D.Charges bg A B p ε)
variable (base : β × ℂ → Point n (ι→ℂ))
variable (he : D.Held bg A B p ε d) (hr : D.Reaches bg y d)
variable {J : Set (ι→ℂ)} (Q : L.Register bg y)
open Moving Outward
variable {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
public def OnPath.packet {a : β} (f : (OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base) a) : TestPath.FixedSet L bg y where
  a := T.a a
  b := T.b a
  A := A
  B := R₀
  U := U
  p := q
  M := M
  drift := some 0
  T := T.D a
  X j z := (D.route bg ε base) j (a,z)
  W j z := ((D.phase bg ε)) j (a,z)
  hc := H.context
  hA := H.ample
  hU := hU
  hv := f.trial
  hw := f.similar
include H hU
omit [m.NeBot] [l.NeBot] in
lemma OnPath.own {a : β} (f : (OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base) a) : (f.packet H hU base).OwnPhase := fun _ => .rfl
omit [m.NeBot] in
lemma OnPath.registration {a : β} (f : (OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base) a) (he : f.packet H hU base ∈ E) :
    T.FixedAcceptance H.context H.ample hU ((D.phase bg ε)) (D.route bg ε base) (mixedRegister S E) a := by
  intro hv hw
  obtain ⟨hs,hj⟩ := (f.packet H hU base).accepted he
  exact ⟨fun i => .inl (hs i),fun i => .inl (.inl (hj i))⟩
variable (hs : H.packet base ∈ S) (hf : ∀ᶠ a in m, ∃ f : OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base a, f.packet H hU base ∈ E)
include h hR H hu G hU K hs hf
theorem Bounds.mixed_visits (hj : ∃ F ⊆ J,T.Endpoints (D.route bg ε base) F) :
    T.Visits ((D.phase bg ε)) (D.route bg ε base) ((mixedRegister S E)).panel J ∧ T.TravelsIndividually ((D.phase bg ε)) (D.route bg ε base) ((mixedRegister S E)).panel J ∧ T.OutwardTest (mixed S E) ((D.phase bg ε)) (D.route bg ε base) := by
  have ht : H.Accepted base (mixedRegister S E) := by
    obtain ⟨hv,hp⟩ := (H.packet base).accepted (TestPath.FixedSet.register E) hs
    exact ⟨hv,fun i s ht hu => .inl (hp i s ht hu)⟩
  refine ⟨G.visits_compact h hR H hu hU K base (mixedRegister S E) hj ht,?_,G.outward h hR H hu K base hs⟩
  have ha : ∀ᶠ a in m,T.FixedAcceptance H.context H.ample hU ((D.phase bg ε)) (D.route bg ε base) (mixedRegister S E) a :=
    hf.mono fun _ ⟨f,hf⟩ => f.registration H hU base hf
  exact visit_each (X:=(D.route bg ε base)) H.context H.ample hU (fun _ => G.restores h hR H K)
    (fun i => hf.mono fun _ ⟨f,_⟩ => f.track i) (fun i => hf.mono fun _ ⟨f,_⟩ => f.trial i)
    (hf.mono fun _ ⟨f,_⟩ => f.similar) ha hj
theorem Bounds.traverse (hj : ∃ F ⊆ J,T.Endpoints (D.route bg ε base) F) (hz : ∀ᶠ x in T.points 0 (T.zone 0),(base x).1 0 = T.Z 0 x)
    {F : Tree n (ι→ℂ) (n+1)} (hF : ((mixedRegister S E)).panel.Fits J F) : T.Traversal ((D.phase bg ε)) (D.route bg ε base) J F := by
  obtain ⟨hv,hi,_⟩ := G.mixed_visits h hR H hu hU K base hs hf hj
  exact hv.traversal hi (G.phases h hR H hu K).1 hz hF
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.OutwardVisit
section -- module Hilbert16.Flags.Variations.SingleBorder
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {y : ι→ℝ} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool}
variable (L y bg i side)
public def SingleBorder (e : Filter (Point n (ι→ℂ))) : Prop :=
  ∃ (β : Type) (m : Filter β) (d : ℕ) (B C p : ℝ)
    (P : L.TargetFamily m B (Y:=ι→ℂ)) (Q : β → Gaussian.Request ι d),
    P.TargetJets bg Q ∧ Gaussian.Request.Receding Q y C m ∧ 2 ≤ p ∧ e ≤ map P.point (P.border p i side)
variable {L y bg i side} {e e' : Filter (Point n (ι→ℂ))} {B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
theorem TargetFamily.TargetJets.single (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hp : 2 ≤ p) (i : Fin (n+1)) (side : Bool) :
    L.SingleBorder y bg i side (map P.point (P.border p i side)) :=
  ⟨β,m,d,B,C,p,P,Q,h,ht,hp,le_rfl⟩
theorem SingleBorder.mono (h : L.SingleBorder y bg i side e) (he : e' ≤ e) : L.SingleBorder y bg i side e' := by
  obtain ⟨β,m,d,B,C,p,P,Q,h,ht,hp,hv⟩ := h
  exact ⟨β,m,d,B,C,p,P,Q,h,ht,hp,he.trans hv⟩
theorem SingleBorder.le (h : L.SingleBorder y bg i side e) : e ≤ (L.sampleBorder y bg i side) := by
  obtain ⟨β,m,d,B,C,p,P,Q,h,ht,hp,hv⟩ := h
  exact hv.trans (h.arrives_border ht hp i side)
variable (L y bg)
public def commonRim (B : ℝ) (i : Fin (n+1)) (p : ℝ) : Filter (Point n (ι→ℂ)) :=
  let P := TargetFamily.allScenes L B y bg
  map P.point (P.rim i p)
theorem commonRim_single (B : ℝ) (i : Fin (n+1)) (p : ℝ) (hp : 2 ≤ p) : L.SingleBorder y bg i true (L.commonRim y bg B i p) :=
  (TargetFamily.allScenes_jets L B y bg).single (TargetFamily.allScenes_recedes L B y bg) hp i true
variable {L y bg} {H : Type}
namespace Outward
variable (S : L.Outward bg y H) (Q : L.Register bg y)
public def testing : L.Register bg y where
  active := Q.active
  edge k := {j | j ∈ (S.register Q).edge k ∧ ∃ i : Fin (n+1),i.val=k ∧ ∃ side,L.SingleBorder y bg i side (map j.before j.l)}
lemma testing_fewer : (S.testing Q).Fewer (S.register Q) :=
  ⟨fun _ _ h => h,fun _ _ h => h.1⟩
public def commonBand (B : ℝ) (i : Fin (n+1)) (p : ℝ) :=
  S.pool i ⊓ comap TracePoint.before (L.commonRim y bg B i p)
public def commonJoint (B : ℝ) (i : Fin (n+1)) (p : ℝ) : Junction n ((ι→ℂ)) :=
  ⟨_,S.commonBand B i p,TracePhase i,(S.rises i).mono_left inf_le_left,TracePoint.before,TracePoint.after⟩
theorem registered_common (B : ℝ) (i : Fin (n+1)) (hp : 2 ≤ p) :
    S.commonJoint B i p ∈ (S.testing Q).edge i.val := by
  have hc := L.commonRim_single y bg B i p hp
  have hs : S.commonBand B i p ≤ S.band i := inf_le_inf_left _ (comap_mono hc.le)
  exact ⟨.inr ⟨i,rfl,.rfl,TracePoint.tag,tendsto_id.mono_left hs⟩,i,rfl,true,hc.mono (map_le_iff_le_comap.mpr inf_le_right)⟩
variable {S Q} {R : L.Outward bg y H} {Q' : L.Register bg y}
lemma testing_mono (hr : ∀ i,R.pool i ≤ S.pool i) (hQ : Q'.Fewer Q) :
    (R.testing Q').Fewer (S.testing Q) :=
  ⟨hQ.1,fun _ _ h => ⟨(fewer hr hQ).2 _ h.1,h.2⟩⟩
variable (S : Set (Deck.SampleSet L bg y)) (E : Set (TestPath.FixedSet L bg y)) [l.NeBot]
public def single := (mixed S E).testing (Deck.SampleSet.register S (TestPath.FixedSet.register E))
theorem single_fewer : (single S E).Fewer (mixedRegister S E) := testing_fewer ..
variable {S E} {S' : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
theorem single_mono (hs : S' ⊆ S) (he : E' ⊆ E) : (single S' E').Fewer (single S E) := by
  have h : ∀ i,samples S' E' i ⊆ samples S E i := by
    rintro i e (⟨P,hp,h⟩|⟨P,hp,h⟩)
    · exact .inl ⟨P,hs hp,h⟩
    exact .inr ⟨P,he hp,h⟩
  exact testing_mono (S:=mixed S E) (R:=mixed S' E') (collect_mono L bg y (samples S E) h)
    (Deck.SampleSet.fewer hs (TestPath.FixedSet.fewer he))
end Outward
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.SingleBorder
section -- module Hilbert16.Flags.Variations.SingleVisits
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
theorem Moving.MasterTrial.narrow_single [l.NeBot] [m.NeBot] {bg : Fin (n+1) → (ι→ℂ) → ℂ}
    {i : Fin (n+1)} {A U p M : ℝ} {w : Option ℝ} {T : L.Moving m A B U p w}
    {g : β × ℂ → Point n (ι→ℂ)} (h : T.MasterTrial y bg i g) (hc : L.FreezeContext M y bg) (hp : 2 ≤ U) :
    L.SingleBorder y bg i false (map g (T.narrow i 0)) := by
  obtain ⟨P,X,hP,⟨_,_,_,hQ,ht⟩,⟨_,_,_,_,hR,hr⟩,⟨_,_,hh⟩,hx⟩ := h
  obtain ⟨S⟩ := hQ.attains ht hc.analytic hc.symm univ_mem
  rw [← map_congr (hx.filter_mono (T.narrow_zone i 0))]
  exact (hR.single hr hp i false).mono (map_mono (hP.joint.trans (hh.joints S i)))
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
variable (hU : 2 ≤ U) (K : D.Charges bg A B p ε)
variable (base : β × ℂ → Point n (ι→ℂ))
variable (he : D.Held bg A B p ε d) (hr : D.Reaches bg y d)
variable {J : Set (ι→ℂ)} (Q : L.Register bg y)
open Moving Outward
variable {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
omit [m.NeBot] in
lemma OnPath.single_registration {a : β} (f : (OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base) a) (he : f.packet H hU base ∈ E) :
    T.FixedAcceptance H.context H.ample hU ((D.phase bg ε)) (D.route bg ε base) (Outward.single S E) a := by
  intro hv hw
  obtain ⟨hs,hj⟩ := (f.packet H hU base).accepted he
  exact ⟨fun i => .inl (hs i),fun i => ⟨.inl (.inl (hj i)),i,rfl,false,(f.trial i).narrow_single H.context hU⟩⟩
variable (hs : H.packet base ∈ S) (hf : ∀ᶠ a in m, ∃ f : OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base a, f.packet H hU base ∈ E)
include h hR H hu G hU K hs hf
theorem Bounds.single_visits (hj : ∃ F ⊆ J,T.Endpoints (D.route bg ε base) F) :
    T.Visits ((D.phase bg ε)) (D.route bg ε base) ((Outward.single S E)).panel J ∧ T.TravelsIndividually ((D.phase bg ε)) (D.route bg ε base) ((Outward.single S E)).panel J ∧ T.OutwardTest (mixed S E) ((D.phase bg ε)) (D.route bg ε base) := by
  have hv : T.Visits ((D.phase bg ε)) (D.route bg ε base) ((Outward.single S E)).panel J := by
    obtain ⟨hv,hp⟩ := (H.packet base).accepted (TestPath.FixedSet.register E) hs
    refine ⟨?_,?_,hj,(G.phases h hR H hu K).2.2⟩
    · rintro i _ ⟨F,hF,rfl⟩
      exact G.near h hR H hu hU K (((Outward.single S E)).fields_at.mp hF.root _ (hv i))
    intro i F hF
    have hl := G.narrow_large h hR H hu K (i:=i)
    have hi := (G.trial h hR H hu (i:=i)).narrow_single H.context hU
    have hi' : L.SingleBorder y bg i false (map (D.raw bg i) (T.narrow i 0)) := by
      rw [← map_congr (G.narrow h hR H (i:=i)).2.1];exact hi
    exact G.crosses h hR H base (.inl rfl) hl
      (hF.checked.2.1 _ ⟨.inl (hp i _ hl (G.inward (m:=m) h hR H hu hU)),i,rfl,false,hi'⟩)
  refine ⟨hv,?_,G.outward h hR H hu K base hs⟩
  have ha : ∀ᶠ a in m,T.FixedAcceptance H.context H.ample hU ((D.phase bg ε)) (D.route bg ε base) (Outward.single S E) a :=
    hf.mono fun _ ⟨f,hf⟩ => f.single_registration H hU base hf
  exact visit_each (X:=(D.route bg ε base)) H.context H.ample hU (fun _ => G.restores h hR H K)
    (fun i => hf.mono fun _ ⟨f,_⟩ => f.track i) (fun i => hf.mono fun _ ⟨f,_⟩ => f.trial i)
    (hf.mono fun _ ⟨f,_⟩ => f.similar) ha hj
theorem Bounds.single_traverse (hj : ∃ F ⊆ J,T.Endpoints (D.route bg ε base) F) (hz : ∀ᶠ x in T.points 0 (T.zone 0),(base x).1 0 = T.Z 0 x)
    {F : Tree n (ι→ℂ) (n+1)} (hF : ((Outward.single S E)).panel.Fits J F) : T.Traversal ((D.phase bg ε)) (D.route bg ε base) J F := by
  obtain ⟨hv,hi,_⟩ := G.single_visits h hR H hu hU K base hs hf hj
  exact hv.traversal hi (G.phases h hR H hu K).1 hz hF
end Deck
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n d k : ℕ}
  {L : Layout f l n} {A B p q M : ℝ} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} [l.NeBot]
variable (j : Junction n (ι→ℂ)) {m : Filter j.ι} {T : L.TargetFamily m B (Y:=ι→ℂ)}
  {D : L.Deck m ι} {base : j.ι × ℂ → Point n (ι→ℂ)}
  {S : Set (SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
theorem Contains.single_transition (h : D.Contains bg T A p q) (H : D.Data bg y M A B q d k)
    (hH : H.packet base ∈ S) (hs : ∀ δ>0,j.l ≤ T.overlap A p i δ)
    (hb : D.raw bg i ∘ T.select =ᶠ[j.l] j.before)
    (ha : D.previous bg base i ∘ T.select =ᶠ[j.l] j.after)
    (hp : j.phase =ᶠ[j.l] coord i ∘ j.before) {side : Bool}
    (ht : L.SingleBorder y bg i side (map j.before j.l)) :
    ∃ e ∈ (Outward.single S E).edge i.val,j.Refines e := by
  let s := map T.select j.l
  have hv : ∀ δ>0,s ≤ D.overlap bg B i A q δ := fun δ hd =>
    (h.overlap (half_pos hd) (half_lt_self hd)).mono_left (hs _ (half_pos hd))
  have he : (coord i ∘ D.raw bg i) ∘ T.select =ᶠ[j.l] j.phase := (hb.fun_comp (coord i)).trans hp.symm
  have hr : Tendsto (Complex.re ∘ coord i ∘ D.raw bg i) s atTop :=
    tendsto_map'_iff.mpr (j.large.congr' (he.symm.fun_comp Complex.re))
  have hu : Tendsto (D.raw bg i) s (L.sampleBorder y bg i side) := tendsto_map'_iff.mpr ((show Tendsto j.before j.l _ from ht.le).congr' hb.symm)
  let P := H.packet base
  let e := D.junction bg base i s hr
  refine ⟨e,?_,?_⟩
  · have hv' : map (D.raw bg i) s ≤ map j.before j.l := by
      unfold s;rw [map_map,map_congr hb]
    refine ⟨?_,i,rfl,side,ht.mono hv'⟩
    cases side
    · exact .inl (.inr ⟨P,hH,i,rfl,s,hr,⟨hv,hu⟩,rfl⟩)
    have hc : P.trace i s hr ∈ Outward.samples S E i := .inl ⟨P,hH,s,hr,hv,rfl⟩
    exact .inr ⟨i,rfl,.rfl,fun x => (D.a x.1,x.2),tendsto_inf.mpr
      ⟨Outward.enters hc,tendsto_comap_iff.mpr hu⟩⟩
  intro R hR
  change ∀ᶠ x in j.l,(j.phase x,j.before x,j.after x) ∈ R
  change ∀ᶠ x in j.l,(((coord i ∘ D.raw bg i) ∘ T.select) x,(D.raw bg i ∘ T.select) x,
    (D.previous bg base i ∘ T.select) x) ∈ R at hR
  filter_upwards [hR,hb,ha,he] with x hx hb ha hp
  rwa [hp,hb,ha] at hx
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Variations.SingleVisits
section -- module Hilbert16.Flags.Intrinsic.RaySet
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ)
public structure RaySet where
  β : Type
  m : Filter β
  neBot : m.NeBot
  a : α
  A : ℝ
  B : ℝ
  U : ℝ
  p : ℝ
  M : ℝ
  drift : Option ℝ
  T : L.Moving m A B U p drift
  same : ∀ᶠ x in m,T.a x = a
  X : ℕ → β × ℂ → Point n ((ι → ℂ))
  input : Fin (n+1) → β × ℂ → Point n ((ι → ℂ))
  hc : L.FreezeContext M y bg
  hA : M ≤ A
  hU : 2 ≤ U
  tests : T.ProfileTest bg y (fun i => coord i ∘ X (i.val+1)) X input
namespace RaySet
variable {L bg y} (P : L.RaySet bg y) (i : Fin (n+1))
public instance : P.m.NeBot := P.neBot
public def W := coord i ∘ P.X (i.val+1)
public def delay (d : ℕ) : L.RaySet bg y :=
  {P with T := P.T.delay d,same := P.same,tests := P.tests.delay d}
public def joint := P.tests.similar.joint P.X i
public def trace : Outward.Traced i ((ι → ℂ)) (α × ℂ) :=
  ⟨⟨_,P.T.flank i 0,P.W i,P.tests.side.large i 0,P.X (i.val+1),P.X i.val⟩,
    fun x => (P.a,x.2),.rfl⟩
public def front (s : Filter (P.β × ℂ)) (hs : s ≤ P.T.flank i 0) : Junction n ((ι → ℂ)) :=
  ⟨_,s,P.W i,(P.tests.side.large i 0).mono_left hs,P.X (i.val+1),P.X i.val⟩
variable [l.NeBot]
public def sight := (P.tests.trial i).sight P.hc P.hA P.hU
variable (H : Set (L.RaySet bg y))
public def inner : L.Register bg y where
  active i := {s | ∃ P ∈ H,s=P.sight i}
  edge q := {j | ∃ P ∈ H,∃ i : Fin (n+1),i.val=q ∧
    ∃ (s : Filter (P.β × ℂ)) (hs : s ≤ P.T.flank i 0),L.SingleBorder y bg i false (map (P.X (i.val+1)) s) ∧ j=P.front i s hs}
public def cases (i : Fin (n+1)) : Set (Outward.Traced i ((ι → ℂ)) (α × ℂ)) := {e | ∃ P ∈ H,e=P.trace i}
public def outer : L.Outward bg y := Outward.collect (cases H)
public def register := (outer H).testing (inner H)
variable {H}
lemma front_mem (h : P ∈ H) (s : Filter (P.β × ℂ)) (hs : s ≤ P.T.flank i 0)
    (ht : L.SingleBorder y bg i false (map (P.X (i.val+1)) s)) :
    P.front i s hs ∈ (register H).edge i.val :=
  ⟨.inl ⟨P,h,i,rfl,s,hs,ht,rfl⟩,i,rfl,false,ht⟩
theorem accepted (h : P ∈ H) :
    P.T.Registered P.hc P.hA P.hU P.W P.X (register H) P.tests.trial P.tests.similar :=
  ⟨fun _ => ⟨P,h,rfl⟩,fun i => P.front_mem i h _ (P.T.narrow_flank i 0) ((P.tests.trial i).narrow_single P.hc P.hU)⟩
omit [l.NeBot] in
theorem outward (h : P ∈ H) : P.T.OutwardTest (outer H) P.W P.X :=
  ⟨P.tests.trial,fun _ => .rfl,fun i => ⟨fun x => (P.a,x.2),
    Outward.enters (L:=L) (bg:=bg) (y:=y) (show P.trace i ∈ cases H i from ⟨P,h,rfl⟩)⟩⟩
theorem fewer {K : Set (L.RaySet bg y)} (h : H ⊆ K) : (register H).Fewer (register K) := by
  have he : ∀ i,cases H i ⊆ cases K i := fun _ _ ⟨P,hp,hx⟩ => ⟨P,h hp,hx⟩
  exact Outward.testing_mono (S:=outer K) (R:=outer H) (Outward.collect_mono L bg y (cases K) he)
    ⟨fun _ _ ⟨P,hp,hx⟩ => ⟨P,h hp,hx⟩,fun _ _ ⟨P,hp,hx⟩ => ⟨P,h hp,hx⟩⟩
end RaySet
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.RaySet
section -- module Hilbert16.Flags.FibrePacket
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck (l ×ˢ m) ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable {M : ℝ}
variable {U q R₀ : ℝ} {T : L.Roaming (l ×ˢ m) A R₀ U q 0}
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)
open Moving RealProfile
variable (hU : 2 ≤ U) (K : D.Charges bg A B p ε)
variable (base : (α × β) × ℂ → Point n (ι→ℂ))
variable (he : D.Held bg A B p ε d) (hr : D.Batches bg y d) (h₀ : D.a=Prod.fst)
variable {a : α}
public def OnFibre.packet (f : (OnFibre (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base) a) (ha : ∀ᶠ x in (SProd.sprod m (atTop : Filter ℝ)),(T.fibre a).a x=a) : L.RaySet bg y where
  β := β × ℝ
  m := (SProd.sprod m (atTop : Filter ℝ))
  neBot := inferInstance
  a := a
  A := A
  B := R₀
  U := U
  p := q
  M := M
  drift := some 0
  T := T.fibre a
  same := ha
  X j := focus a ((D.route bg ε base) j)
  input i := focus a (D.raw bg i)
  hc := H.context
  hA := H.ample
  hU := hU
  tests := f
variable {S : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
variable {J : Set (ι→ℂ)}
include H hU
omit [m.NeBot] in
theorem OnFibre.individuals (hf : (OnFibre (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base) a) (hp : ∀ᶠ x in (SProd.sprod m (atTop : Filter ℝ)),∃ f : (OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base) (a,x.1),f.packet H hU base ∈ E')
    (he : ∃ K ⊆ J,(T.fibre a).Endpoints (fun j => focus a ((D.route bg ε base) j)) K) :
    (T.fibre a).TravelsIndividually (fun j => focus a (((D.phase bg ε)) j)) (fun j => focus a ((D.route bg ε base) j)) ((Outward.single S E')).panel J := by
  refine visit_each (T:=T.fibre a) (X:=fun j => focus a ((D.route bg ε base) j)) (W:=fun j => focus a (((D.phase bg ε)) j)) (Q:=(Outward.single S E')) H.context H.ample hU hf.restore
    (fun i => hp.mono fun _ ⟨f,_⟩ => f.track i) (fun i => hp.mono fun _ ⟨f,_⟩ => f.trial i)
    (hp.mono fun _ ⟨f,_⟩ => f.similar) ?_ he
  exact hp.mono fun _ ⟨f,hf⟩ => f.single_registration H hU base hf
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FibrePacket
section -- module Hilbert16.Flags.Intrinsic.MirrorFreeze
noncomputable section
open Function Set Filter Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer
variable {α ι : Type} {l : Filter α} {f : Frame α} {n N : ℕ} {L : Layout f l n}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i j : Fin (n+1)}
  {S : RowFormula n (ι→ℂ)} {F : Point n (ι→ℂ) → ℂ} {z : Point n (ι→ℂ)}
  {r C v : ℝ}
@[simp] lemma lowerPoint_star (i : Fin (n+1)) (z : Point n (ι→ℂ)) :
    lowerPoint i (star z) = star (lowerPoint i z) := by
  refine Prod.ext ?_ rfl
  funext j
  change (if j ≤ i then star (z.1 j) else 0) = star (if j ≤ i then z.1 j else 0)
  split <;> simp
@[simp] lemma compensated_star (j : Fin (n+1)) (s) (z : Point n (ι→ℂ)) :
    compensated j s (star z) = compensated j s z := by
  cases s <;> simp [compensated]
@[simp] lemma jetPrice_star (i : Fin (n+1)) (z : Point n (ι→ℂ)) (t : ℂ) (C) :
    jetPrice i (star z) (conj t) C = jetPrice i z t C := by simp [jetPrice,costHeight]
lemma JetDamped.unstar (h : L.JetDamped i (star z) r v) : L.JetDamped i z r v := by
  cases h with
  | zero => exact .zero
  | cutoff j s hd ha hl hs hb => exact .cutoff j s hd ha hl hs (by rwa [compensated_star] at hb)
lemma Balanced.reflect (h : L.Balanced bg z)
    (hs : ∀ j,L.dep j → bg j (star z.2)=star (bg j z.2)) : L.Balanced bg (star z) := by
  intro j hj
  change conj (z.1 j) = Complex.exp ((∑ k,(L.coeff j k:ℂ)*conj (z.1 k))+bg j (star z.2))
  rw [h j hj,hs j hj,← Complex.exp_conj,map_add,map_sum]
  simp
public def RowFormula.reflect (S : RowFormula n (ι→ℂ)) : RowFormula n (ι→ℂ) :=
  ⟨star ∘ S.live ∘ star,fun z => star ∘ S.frozen (star z) ∘ star⟩
variable [Fintype ι]
lemma jetSize_star (F : Point n (ι→ℂ) → ℂ) (N) (z) :
    jetSize N (star ∘ F ∘ star) z = jetSize N F (star z) := by
  let A : Point n (ι→ℂ) ≃ₗᵢ[ℝ] Point n (ι→ℂ) := starₗᵢ ℝ
  let B : ℂ ≃ₗᵢ[ℝ] ℂ := starₗᵢ ℝ
  unfold jetSize
  refine Finset.sum_congr rfl fun k _ => ?_
  change ‖iteratedFDeriv ℝ k (B ∘ F ∘ A) z‖ = ‖iteratedFDeriv ℝ k F (A z)‖
  rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
theorem FrozenAt.reflect (h : L.FrozenAt bg i F S N r C (star z))
    (hs : ∀ᶠ u in 𝓝 z.2,∀ j,L.dep j → bg j (star u)=star (bg j u)) :
    L.FrozenAt bg i (star ∘ F ∘ star) S.reflect N r C z := by
  let w := lowerPoint i z
  have he : lowerPoint i (star z) = star w := lowerPoint_star i z
  obtain ⟨hr,ht,ha,hv,hg,hd⟩ := h
  rw [he] at hr ht ha hv hg hd
  refine ⟨?_,?_,Complexify.analytic_star ha,congrArg star hv,?_,?_⟩
  · filter_upwards [(continuous_star.tendsto w).eventually hr,(continuous_snd.tendsto w).eventually hs] with u hu hs v hv he
    have hh := congrArg Prod.snd he
    change v.2 = u.2 at hh
    rw [← hh] at hs
    exact congrArg star (hu (star v) (hv.reflect hs) (by rw [lowerPoint_star,he]))
  · let A : Point n (ι→ℂ) ≃ₗᵢ[ℝ] Point n (ι→ℂ) := starₗᵢ ℝ
    let B : ℂ ≃ₗᵢ[ℝ] ℂ := starₗᵢ ℝ
    exact B.contDiff.contDiffAt.comp w (ht.comp w A.contDiff.contDiffAt)
  · rw [RowFormula.reflect,jetSize_star]
    exact hg
  have hx : S.reflect.live - S.reflect.frozen z = star ∘ (S.live-S.frozen (star z)) ∘ star := by
    funext x;exact (star_sub _ _).symm
  rw [hx,jetSize_star]
  exact hd.unstar
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.MirrorFreeze
section -- module Hilbert16.Flags.Intrinsic.Blur
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box
variable (B : Box)
public def blur := map (fun w : B.X × B.X => w.1+w.2) (B.free ×ˢ 𝓝 0)
public def blurred := B.blur ×ˢ 𝓝 B.b
lemma blur_shift {α : Type} {l : Filter α} {x h : α → B.X} (hx : Tendsto x l B.free)
    (hh : Tendsto h l (𝓝 0)) : Tendsto (x+h) l B.blur :=
  tendsto_map.comp (hx.prodMk hh)
lemma free_le_blur : B.free ≤ B.blur := by
  have h := B.blur_shift tendsto_id (tendsto_const_nhds (x:=(0:B.X)))
  exact tendsto_id'.mp (h.congr' (.of_forall fun _ => add_zero _))
lemma ranges_le_blurred : B.ranges ≤ B.blurred := prod_mono B.free_le_blur le_rfl
lemma nearby_le_blurred : B.nearby ≤ B.blurred := by
  intro s hs
  obtain ⟨X,hX,Y,hY,ht⟩ := mem_prod_iff.mp hs
  obtain ⟨Z,hZ,V,hV,h⟩ := mem_prod_iff.mp hX
  refine eventually_bind.mpr ?_
  filter_upwards [tendsto_fst.eventually hZ,tendsto_snd.eventually (eventually_eventually_nhds.mpr hY)] with q hz hy
  have he : Tendsto (fun w : B.X × B.Y => w.1-q.1) (𝓝 q) (𝓝 0) := by
    simpa only [sub_self] using ((continuous_fst.tendsto q).sub_const q.1)
  filter_upwards [he.eventually hV,(continuous_snd.tendsto q).eventually hy] with w hw hu
  refine ht ⟨?_,hu⟩
  have hf : q.1+(w.1-q.1) ∈ X := h (a:=(q.1,w.1-q.1)) ⟨hz,hw⟩
  rwa [add_sub_cancel] at hf
lemma blur_near {s : Set (B.X × B.Y)} (h : s ∈ B.blurred) :
    ∀ᶠ y in 𝓝 B.b,s ∈ B.blur ×ˢ 𝓝 y := by
  obtain ⟨X,hX,Y,hY,hs⟩ := mem_prod_iff.mp h
  exact (eventually_eventually_nhds.mpr hY).mono fun _ h => mem_prod_iff.mpr ⟨X,hX,Y,h,hs⟩
end Hilbert16.Elimination.Box
namespace Hilbert16.Insertion.StateGraph
open Flags Elimination
variable {α X Y : Type} {B : Box} {D : System α} (G : StateGraph D B)
lemma terminal_point (ξ : X → Y) (τ : B.X × B.Y → X) (w) :
    (G.pointAt ξ τ w).1 0 = (G.W.Z (Fin.last D.n) w:ℂ) := by
  change (G.W.Z (Fin.rev 0) w:ℂ) = _
  rw [Fin.rev_zero]
lemma terminal_value (w : B.X × B.Y) :
    G.W.Z (Fin.last D.n) w = G.free w.1 (D.index D.M.zero_free) := by
  change D.node (Fin.last D.n).rev (G.push w) = _
  rw [Fin.rev_last,D.free_node D.M.zero_free]
  rfl
theorem free_blur : Tendsto G.free B.blur D.box.drift := by
  rw [Box.blur,tendsto_map'_iff]
  have ht : Tendsto (G.free ∘ Prod.fst) (B.free ×ˢ 𝓝 (0:B.X)) D.box.free := G.inputs.comp tendsto_fst
  have hu : Tendsto (G.free ∘ Prod.snd) (B.free ×ˢ 𝓝 (0:B.X)) (𝓝 0) := by
    simpa only [map_zero] using (G.free.continuous.tendsto 0).comp
      (show Tendsto Prod.snd (B.free ×ˢ 𝓝 (0:B.X)) _ from tendsto_snd)
  exact (System.add_drift ht hu).congr' (.of_forall fun _ => (map_add _ _ _).symm)
lemma terminal_blur (y : B.Y) : Tendsto (G.W.Z (Fin.last D.n)) (B.blur ×ˢ 𝓝 y) atTop := by
  have ht : Tendsto (fun w : B.X × B.Y => (G.free w.1,G.c)) (B.blur ×ˢ 𝓝 y) (D.box.drift ×ˢ 𝓝 G.c) :=
    (G.free_blur.comp tendsto_fst).prodMk tendsto_const_nhds
  refine ((D.thickScales.grows G.c (Fin.last D.n)).comp ht).congr' (.of_forall fun w => ?_)
  change D.node (Fin.last D.n).rev _ = _
  rw [Fin.rev_last,D.free_node D.M.zero_free,G.terminal_value]
  rfl
lemma horizontal_blur (v : B.X) (y : B.Y) :
    Tendsto (uncurry (horizontal v)) (alongFree B y) (B.blur ×ˢ 𝓝 y) := by
  have ht : Tendsto (fun w : (B.X × B.Y) × ℝ => w.2 • v) (alongFree B y) (𝓝 0) := by
    simpa only [zero_smul] using (show Tendsto Prod.snd (alongFree B y) (𝓝 (0:ℝ)) from tendsto_snd).smul_const v
  exact (B.blur_shift (tendsto_fst.comp tendsto_fst) ht).prodMk (tendsto_snd.comp tendsto_fst)
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.Blur
section -- module Hilbert16.Flags.Intrinsic.Seam
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Elimination
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
public structure Seam (f : B.Scalar) where
  index : Exponent (D.n+1)
  leading : B.Y → ℝ
  regular : AnalyticAt ℝ leading B.b
  nonzero : ¬ leading =ᶠ[𝓝 B.b] 0
  value : B.Scalar
  reads : value =ᶠ[B.nearby] G.W.normalize index f
  analytic : ∀ᶠ x in B.blurred, AnalyticAt ℝ value x
  error : ∀ᶠ x in B.blurred,|value x - leading x.2| ≤ (G.W.Z (Fin.last D.n) x)⁻¹
public def Reports (R : B.GermRing) := ∀ {f}, f ∈ R.full → f =ᶠ[B.nearby] 0 ∨ Nonempty (G.Seam f)
variable {G} {R : B.GermRing} {f : B.Scalar}
lemma Seam.limit (S : G.Seam f) :
    ∀ᶠ y in 𝓝 B.b,Tendsto S.value (B.blur ×ˢ 𝓝 y) (𝓝 (S.leading y)) := by
  filter_upwards [B.blur_near S.error,S.regular.eventually_analyticAt] with y he ha
  have ht : Tendsto (S.value - S.leading ∘ Prod.snd) (B.blur ×ˢ 𝓝 y) (𝓝 0) :=
    squeeze_zero_norm' he (tendsto_inv_atTop_zero.comp (G.terminal_blur y))
  have hh := ht.add (ha.continuousAt.tendsto.comp (show Tendsto Prod.snd (B.blur ×ˢ 𝓝 y) _ from tendsto_snd))
  simpa only [Pi.sub_apply,comp_apply,sub_add_cancel,zero_add] using hh
public def Seam.first (S : G.Seam f) : G.W.First f where
  order := S.index
  coeff := S.leading
  analytic := S.regular
  nonzero := S.nonzero
  limit := by
    filter_upwards [S.limit,Box.ordinary_near (S.reads.filter_mono B.ranges_le_nearby)] with y ht he
    exact (ht.mono_left (prod_mono B.free_le_blur le_rfl)).congr' he
lemma Reports.order (h : G.Reports R) (hf : f ∈ R.full) : f =ᶠ[B.nearby] 0 ∨ Nonempty (G.W.First f) :=
  (h hf).imp_right fun ⟨S⟩ => ⟨S.first⟩
lemma Reports.asymptotic (h : G.Reports R) (hf : f ∈ R.full) : G.W.Asymptotic f := by
  rcases h.order hf with hz|he
  · left
    filter_upwards [Box.ordinary_near (hz.filter_mono B.ranges_le_nearby)] with y hy
    exact tendsto_const_nhds.congr' (hy.mono fun _ hx => hx.symm)
  exact Or.inr he
public structure TraceOnBlur {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : B.X × B.Y → Y) where
  value : B.X × B.Y → Y
  reads : value =ᶠ[B.nearby] f
  analytic : ∀ᶠ x in B.blurred, AnalyticAt ℝ value x
  limit : ∀ᶠ y in 𝓝 B.b, ∃ c,Tendsto value (B.blur ×ˢ 𝓝 y) (𝓝 c)
theorem Reports.trace (h : G.Reports R) (hf : f ∈ R.full) {c : ℝ} (ht : Tendsto f B.ranges (𝓝 c)) :
    Nonempty (TraceOnBlur (B:=B) f) := by
  let u := fun x => f x + (1-c)
  have hu : u ∈ R.full := R.full.add_mem hf (fun k => Box.GermRing.Layer.constants R k _)
  have he : Tendsto u B.ranges (𝓝 1) := by simpa only [add_sub_cancel] using ht.add_const (1-c)
  have : B.ranges.NeBot := B.hits.neBot
  have hn : ¬ Tendsto u B.ranges (𝓝 0) := fun hz => one_ne_zero (tendsto_nhds_unique he hz)
  rcases h hu with hz|⟨⟨S⟩⟩
  · exact (hn (tendsto_const_nhds.congr' (hz.filter_mono B.ranges_le_nearby).symm)).elim
  have hi : S.index = 0 := le_antisymm
    (le_of_not_gt fun hp => hn (S.first.small hp).self_of_nhds) (S.first.nonneg (Box.bounded_of_limit he))
  have hr := S.reads
  rw [hi,Scales.normalize_zero] at hr
  exact ⟨⟨fun x => S.value x - (1-c),hr.mono fun _ he => (congrArg (· - (1-c)) he).trans (add_sub_cancel_right _ _),
    S.analytic.mono fun _ he => he.sub analyticAt_const,S.limit.mono fun _ ht => ⟨_,ht.sub_const _⟩⟩⟩
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.Seam
section -- module Hilbert16.Flags.LineAgreement
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y (n+1)}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {g : Bool → Y → ℂ} {u : Exponent (n+1)} {c : Bool → ℂ}
variable {T W X} [m.NeBot] (h : T.Traversal W X J D) (hv : Tree.Lead J D u g d)
include h hv
theorem Traversal.line_agreement {v : Bool → ℂ → ℂ}
    (ha : ∀ σ,AnalyticAt ℂ (v σ) 0)
    (he : ∀ σ,∀ᶠ x in T.points 0 (T.zone 0),g σ (X 0 x).2 = v σ (T.Z 0 x)⁻¹) :
    v false =ᶠ[𝓝 0] v true := by
  let V := v false - v true
  have har : AnalyticAt ℂ V 0 := (ha false).sub (ha true)
  by_contra! hn
  have hz : ¬∀ᶠ z in 𝓝 0,V z = 0 := by
    intro hz
    exact hn (hz.mono fun z ht => sub_eq_zero.mp ht)
  obtain ⟨k,H,hH,hneq,hr⟩ := har.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
  let b := fun x => (T.Z 0 x)⁻¹
  let F := (-v true) ∘ b
  have hh : T.Regular 0 0 (T.zone 0) F :=
    regular_germ T.primary_inv (.of_forall fun x => (T.primary_hol x).inv (T.primary_ne _)) (ha true).neg
  let c : Bool → ℂ := fun σ => if σ then 0 else H 0
  have hg : ∀ σ,Tendsto (fun x => (g σ (X 0 x).2 + F x)*(T.Z 0 ^ k) x)
      (T.points 0 (T.zone 0)) (𝓝 (c σ)) := by
    intro σ
    cases σ
    · refine (hH.continuousAt.tendsto.comp T.primary_inv).congr' ?_
      filter_upwards [he false,T.primary_inv.eventually hr] with x hx hr
      change H (b x) = (g false (X 0 x).2 + -v true (b x)) * (T.Z 0 x)^k
      rw [hx,← sub_eq_add_neg]
      change H (b x) = V (b x) * (T.Z 0 x)^k
      rw [hr,sub_zero,smul_eq_mul,mul_comm _ (H _),mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (T.primary_ne _)),mul_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he true] with x hx
    simp [c,hx,F,b]
  exact hneq (h.compare hv (T.primary_pow _ hh k) hg).1.symm
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.LineAgreement
section -- module Hilbert16.Flags.RadialUniqueness
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Complexify
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {y : E} {f g : ComplexSpace E → ℂ}
public def radial (y v : E) (t : ℂ) := incline E y + t • incline E v
@[simp] lemma radial_zero (y v : E) : radial y v 0 = incline E y := by simp [radial]
lemma radial_analytic (y v : E) (z : ℂ) : AnalyticAt ℂ (radial y v) z :=
  analyticAt_const.add (analyticAt_id.smul analyticAt_const)
theorem radial_unique (hf : AnalyticAt ℂ f (incline E y)) (hg : AnalyticAt ℂ g (incline E y))
    (he : ∀ v,f ∘ radial y v =ᶠ[𝓝 0] g ∘ radial y v) :
    f =ᶠ[𝓝 (incline E y)] g := by
  have hc : Continuous (fun z : E × ℂ => radial y (z.1-y) z.2) := by unfold radial;fun_prop
  have h : ∀ᶠ x in 𝓝 y, ∀ t ∈ closedBall (0:ℂ) 2,
      AnalyticAt ℂ (f-g) (radial y (x-y) t) := by
    refine Transfer.CompactJet.uniform (closedBall (0:ℂ) 2) (fun t _ => ?_)
    have ht := hc.tendsto (y,t)
    rw [show radial y (y-y) t = incline E y by simp [radial]] at ht
    exact ht.eventually (hf.sub hg).eventually_analyticAt
  have hz : (f-g) ∘ incline E =ᶠ[𝓝 y] 0 := by
    filter_upwards [h] with x hx
    have ha : AnalyticOnNhd ℂ ((f-g) ∘ radial y (x-y)) (closedBall 0 2) :=
      fun t ht => (hx t ht).comp (radial_analytic ..)
    have hb := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall _ _).isPreconnected
      (mem_closedBall_self (by norm_num)) ((he (x-y)).mono fun _ h => sub_eq_zero.mpr h)
      (show (1:ℂ) ∈ closedBall 0 2 by simp)
    simpa only [comp_apply,radial,one_smul,← map_add,add_sub_cancel,Pi.zero_apply] using hb
  exact (uniqueness (hf.sub hg) hz).mono fun _ h => sub_eq_zero.mp h
end Hilbert16.Flags.Complexify
end
end -- module Hilbert16.Flags.RadialUniqueness
section -- module Hilbert16.Flags.RadialTests
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : B.Scalar}
  {D' : Tree D.n Y (D.n+1)} {g : Bool → Y → ℂ} {v : Exponent (D.n+1)} {d : ℕ}
  {O : Set (ComplexSpace B.Y)} {ρ : ComplexSpace B.Y → Y}
public structure Survey {β : Type} (m : Filter β) (J : Set Y) (U : Tree D.n Y (D.n+1)) where
  l : Filter α
  ne : l.NeBot
  L : Layout D.f l D.n
  A : ℝ
  B : ℝ
  U' : ℝ
  p : ℝ
  drift : Option ℝ
  family : L.Moving m A B U' p drift
  W : Fin (D.n+1) → β × ℂ → ℂ
  X : ℕ → β × ℂ → Point D.n Y
  valid : family.Traversal W X J U
public structure RadialTests (ρ : ComplexSpace B.Y → Y) (O : Set (ComplexSpace B.Y))
    (U : Tree D.n Y (D.n+1)) : Prop where
  near : O ∈ 𝓝 (incline B.Y B.b)
  connected : IsPreconnected O
  analytic : AnalyticOnNhd ℂ ρ O
  probes : ∀ w : B.Y,∃ (β : Type) (m : Filter β) (_ : m.NeBot)
    (S : Survey (D:=D) m (ρ '' O) U),∀ᶠ x in S.family.points 0 (S.family.zone 0),
      (S.X 0 x).2 = ρ (radial B.b w (S.family.Z 0 x)⁻¹)
variable (h : RadialTests ρ O D')
include h
lemma RadialTests.legal : D'.Legal (ρ '' O) := by
  obtain ⟨_,_,_,S,_⟩ := h.probes 0
  exact S.valid.legal
theorem RadialTests.agreement (hv : Tree.Lead (ρ '' O) D' v g d)
    (hg : ∀ σ,AnalyticOnNhd ℂ (g σ) (ρ '' O)) : EqOn (g false) (g true) (ρ '' O) := by
  have ha (σ) : AnalyticOnNhd ℂ (g σ ∘ ρ) O := fun y hy =>
    (hg σ _ (mem_image_of_mem ρ hy)).comp (h.analytic y hy)
  have hx := mem_of_mem_nhds h.near
  have hr : g false ∘ ρ =ᶠ[𝓝 (incline B.Y B.b)] g true ∘ ρ := by
    refine radial_unique (ha _ _ hx) (ha _ _ hx) fun w => ?_
    obtain ⟨β,m,hm,S,hs⟩ := h.probes w
    have := S.ne
    exact S.valid.line_agreement (v:=fun σ => (g σ ∘ ρ) ∘ radial B.b w) hv
      (fun σ => (ha σ _ hx).comp_of_eq (radial_analytic _ _ _) (radial_zero _ _))
      (fun σ => hs.mono fun x he => congrArg (g σ) he)
  rintro _ ⟨x,hx',rfl⟩
  exact (ha false).eqOn_of_preconnected_of_eventuallyEq (ha true) h.connected hx hr hx'
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.RadialTests
section -- module Hilbert16.Flags.TraversalNull
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y (n+1)}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {g : Bool → Y → ℂ} {u : Exponent (n+1)} {c : Bool → ℂ}
variable {T W X}
theorem Traversal.null_ray (h : T.Traversal W X J D) (hz : D.Null J)
    (hh : ∀ᶠ x in T.points 0 (T.zone (Fin.last n)), AnalyticAt ℂ (sectionAt x.1 (D.root ∘ X (n+1))) x.2)
    (ht : ∀ᶠ b in m,AnalyticOnNhd ℝ (fun t : ℝ => D.root (X (n+1) (b,t))) (Ici 0)) :
    ∀ᶠ b in m,∀ t : ℝ,0 ≤ t → D.root (X (n+1) (b,t)) = 0 := by
  filter_upwards [h.selections,h.weights.fixed,T.fixed hh,h.travel.1.whole.fixed,ht] with b hp hw hh hg ht
  let R := journey X J D b
  have hv : R.band [] = sectionAt b (D.root ∘ X (n+1)) := by
    ext z
    exact congrFun (reads_journey X J D).root (b,z)
  have ha : ∀ w,R.array w = 0 := fun w => funext fun y => Tree.marked_eq_zero.mpr (hz _ _ y.2)
  have he : ∀ t : ℝ,0 ≤ t → R.band [] t = 0 := hp.zero hw trivial ha (hv.symm ▸ hh)
    (hv.symm ▸ hg.growth) (hv.symm ▸ ht)
  rw [hv] at he
  exact he
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.TraversalNull
section -- module Hilbert16.Flags.RegularNull
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.TestPath
open Expansion Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  {D : L.TestPath a b A B U p drift} {i : Fin (n+1)} {ε : ℝ}
  {Y : Type} [Zero Y] {R : Bands Y} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
open Complex CauchyGreen
lemma Regular.differentiable_last {O : Set ℂ} {G : ℂ → ℂ} (h : D.Regular (Fin.last n) O G) :
    ∀ᶠ z in far O,DifferentiableAt ℂ G z := by
  obtain ⟨ε,_,S,hs,c,_,hh⟩ := h.defects
  filter_upwards [hs,hh,h.smooth] with z hs hh hd
  have he : Gluing.envelope S c z = 0 := Finset.sum_eq_zero fun q hq => by
    have hn : z ∉ q.support := fun hv => (hs q hq hv).last
    simp [Term.bound,hn]
  rw [he,norm_le_zero_iff] at hh
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hd.differentiableAt one_ne_zero,?_⟩
  rw [TrialSegment.direction_eq G z Complex.I,hh,mul_zero,add_zero,smul_eq_mul]
variable (D) (W : Fin (n+1) → ℂ → ℂ) (R)
variable {D W R} (h : D.Selections W R) (hW : D.Weights W)
include h hW
theorem Selections.zero_regular (hv : R.admissible []) (hz : ∀ w,R.array w = 0)
    (hg : D.Regular (Fin.last n) (D.zone (Fin.last n)) (R.band []))
    (hr : AnalyticOnNhd ℝ (fun x : ℝ => R.band [] x) (Ici 0)) :
    ∀ u : ℝ,0 ≤ u → R.band [] u = 0 := by
  obtain ⟨S,X,hS,hhol,hq,hp,hu,hX,hfront,hin⟩ := D.root_setting_smooth (hg.smooth.and hg.differentiable_last) hg.growth
  let H := D.root R hv hg
  have hf : Maximum.FlatRay S.G (D.scale (Fin.last n)) := by
    rw [hS]
    exact h.flat hW H hz
  have he := S.root_zero hhol hq hp hf
    (hu.mono fun _ hu => hu.2.trans (add_le_add_right ((D.band _).δ_small.trans (by norm_num)) _)) hX hfront hin
  have ht : ∀ᶠ u : ℝ in atTop, R.band [] u = 0 := hu.mono fun _ hu => (congrFun hS _).symm.trans (he hu.1)
  exact fun _ hu => Continuation.zero_on_interval isPreconnected_Ici (eventually_ge_atTop 0) hr ht hu
end Hilbert16.Flags.Layout.TestPath
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y (n+1)}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {g : Bool → Y → ℂ} {u : Exponent (n+1)} {c : Bool → ℂ}
variable {T W X}
theorem Traversal.null_real (h : T.Traversal W X J D) (hz : D.Null J)
    (ht : ∀ᶠ b in m,AnalyticOnNhd ℝ (fun t : ℝ => D.root (X (n+1) (b,t))) (Ici 0)) :
    ∀ᶠ b in m,∀ t : ℝ,0 ≤ t → D.root (X (n+1) (b,t)) = 0 := by
  filter_upwards [h.selections,h.weights.fixed,h.travel.1.whole.fixed,ht] with b hp hw hg ht
  let R := journey X J D b
  have hv : R.band [] = sectionAt b (D.root ∘ X (n+1)) := by
    ext z
    exact congrFun (reads_journey X J D).root (b,z)
  have ha : ∀ w,R.array w = 0 := fun w => funext fun y => Tree.marked_eq_zero.mpr (hz _ _ y.2)
  have he : ∀ t : ℝ,0 ≤ t → R.band [] t = 0 := hp.zero_regular hw trivial ha
    (hv.symm ▸ hg) (hv.symm ▸ ht)
  rw [hv] at he
  exact he
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.RegularNull
section -- module Hilbert16.Flags.ReadSeam
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : B.Scalar}
  {D' : Tree D.n Y (D.n+1)} {g : Bool → Y → ℂ} {v : Exponent (D.n+1)} {d : ℕ}
  {O : Set (ComplexSpace B.Y)} {ρ : ComplexSpace B.Y → Y}
public structure ReadSeam (D' : Tree D.n Y (D.n+1)) (ρ : ComplexSpace B.Y → Y) (O : Set (ComplexSpace B.Y))
    (d : ℕ) (u : Exponent (D.n+1)) (a : (B.X × B.Y) → ℂ) where
  S : Survey (D:=D) B.blurred (ρ '' O) D'
  time : (B.X × B.Y) → ℝ
  late : ∀ᶠ x in B.blurred, S.family.stage d x ≤ time x
  nonneg : ∀ᶠ x in B.blurred, 0 ≤ time x
  ord : (B.X × B.Y) × ℂ → ComplexSpace B.Y
  base : Tendsto ord (S.family.points 0 (S.family.zone 0)) (𝓝 (incline B.Y B.b))
  hol : ∀ᶠ x in S.family.points 0 (S.family.zone 0),AnalyticAt ℂ (fun z => ord (x.1,z)) x.2
  ends : ∀ᶠ x in S.family.points 0 (S.family.zone 0),(S.X 0 x).2 = ρ (ord x)
  ordinary : ∀ᶠ x in B.blurred,ord (x,time x) = incline B.Y x.2
  scale : ∀ᶠ x in B.blurred,S.family.Z 0 (x,time x) = ((G.W.Z (Fin.last D.n)) x:ℂ)
  reads : ∀ᶠ x in B.blurred,Moving.surveyed S.W S.X D' u (x,time x) = a x
  ray : ∀ᶠ x in B.blurred,AnalyticOnNhd ℝ (fun t : ℝ => D'.root (S.X (D.n+1) (x,t))) (Ici 0)
variable {G} {a : B.X × B.Y → ℂ} (s : G.ReadSeam D' ρ O d v a)
include s
theorem ReadSeam.null (hz : D'.Null (ρ '' O)) : a =ᶠ[B.blurred] 0 := by
  filter_upwards [s.S.valid.null_real hz s.ray,s.reads,s.nonneg] with x hx hr hn
  rw [← hr,Moving.surveyed,Pi.mul_apply,comp_apply,hx (s.time x) hn,mul_zero,Pi.zero_apply]
theorem ReadSeam.precise (h : RadialTests ρ O D') (hv : Tree.Lead (ρ '' O) D' v g d)
    (hg : ∀ σ,AnalyticOnNhd ℂ (g σ) (ρ '' O)) :
    ∀ᶠ x in B.blurred,‖a x - g true (ρ (incline B.Y x.2))‖ ≤ ((G.W.Z (Fin.last D.n)) x)⁻¹ := by
  have := s.S.ne
  have : B.blurred.NeBot := (B.hits.mono_right B.ranges_le_blurred).neBot
  let u := g true ∘ ρ
  have hb := mem_of_mem_nhds h.near
  have ha : AnalyticAt ℂ u (incline B.Y B.b) := (hg true _ (mem_image_of_mem _ hb)).comp (h.analytic _ hb)
  have hu := Moving.regular_germ s.base s.hol ha.neg
  have he (σ) : ∀ᶠ x in s.S.family.points 0 (s.S.family.zone 0),g σ (s.S.X 0 x).2 = (u ∘ s.ord) x := by
    filter_upwards [s.ends,s.base.eventually h.near] with x hx hy
    rw [hx]
    cases σ
    · exact h.agreement hv hg (mem_image_of_mem _ hy)
    rfl
  have ht := s.S.valid.accurate (F:=u ∘ s.ord) hv hu he s.late
  filter_upwards [ht,s.reads,s.scale,s.ordinary,(G.terminal_blur B.b).eventually_ge_atTop 0] with x ht hr hz he hp
  rw [hr,hz,Complex.norm_real,Real.norm_of_nonneg hp,comp_apply,he] at ht
  exact ht
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.ReadSeam
section -- module Hilbert16.Flags.SeamTests
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : B.Scalar}
  {D' : Tree D.n Y (D.n+1)} {g : Bool → Y → ℂ} {v : Exponent (D.n+1)} {d : ℕ}
  {O : Set (ComplexSpace B.Y)} {ρ : ComplexSpace B.Y → Y}
public structure SeamTests (D' : Tree D.n Y (D.n+1)) (ρ : ComplexSpace B.Y → Y) (O : Set (ComplexSpace B.Y))
    (f : B.Scalar) : Prop where
  radial : RadialTests ρ O D'
  real : ∀ d v,∃ a : B.X × B.Y → ℂ,(∀ᶠ x in B.blurred,AnalyticAt ℝ a x) ∧
    (a =ᶠ[B.nearby] Complex.ofReal ∘ G.W.normalize v f) ∧ Nonempty (G.ReadSeam D' ρ O d v a)
variable {G}
theorem real_of_precise {a : B.X × B.Y → ℂ} {t : B.Y → ℂ}
    (he : ∀ᶠ x in B.nearby,(a x).im = 0)
    (ht : ∀ᶠ x in B.blurred,‖a x - t x.2‖ ≤ ((G.W.Z (Fin.last D.n)) x)⁻¹) :
    ∀ᶠ y in 𝓝 B.b,(t y).im = 0 := by
  filter_upwards [Box.ordinary_near (he.filter_mono B.ranges_le_nearby),B.blur_near ht] with y he ht
  have hs := B.hx.prodMk (tendsto_const_nhds (x:=y))
  have hv := hs.mono_right (prod_mono B.free_le_blur le_rfl)
  have hu : ∀ᶠ i in atTop, ‖a (B.x i,y)-t y‖ ≤ ((G.W.Z (Fin.last D.n)) (B.x i,y))⁻¹ := hv.eventually ht
  have hh := squeeze_zero_norm' hu (tendsto_inv_atTop_zero.comp ((G.terminal_blur y).comp hv))
  have hr : Tendsto (fun i => a (B.x i,y)) atTop (𝓝 (t y)) := by
    simpa only [sub_add_cancel,zero_add] using hh.add_const (t y)
  exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hr)
    (tendsto_const_nhds.congr' ((hs.eventually he).mono fun _ h => h.symm))
variable (h : G.SeamTests D' ρ O f)
include h
theorem SeamTests.null (hz : D'.Null (ρ '' O)) : f =ᶠ[B.nearby] 0 := by
  obtain ⟨a,_,he,⟨S⟩⟩ := h.real 0 0
  rw [Scales.normalize_zero] at he
  filter_upwards [he,(S.null hz).filter_mono B.nearby_le_blurred] with x he hz
  exact Complex.ofReal_eq_zero.mp (he.symm.trans hz)
theorem SeamTests.leading (hv : Tree.Lead (ρ '' O) D' v g d)
    (hg : ∀ σ,AnalyticOnNhd ℂ (g σ) (ρ '' O)) (hne : ∃ x ∈ (ρ '' O),∃ σ,g σ x ≠ 0) :
    ∃ s : G.Seam f,s.index = v ∧ s.leading = (fun x => (g true (ρ (incline B.Y x))).re) := by
  obtain ⟨a,ha,he,⟨s⟩⟩ := h.real d v
  let F := g true ∘ ρ
  let t := F ∘ incline B.Y
  have hb := mem_of_mem_nhds h.radial.near
  have hf : AnalyticOnNhd ℂ F O := fun x hx =>
    (hg true _ (mem_image_of_mem _ hx)).comp (h.radial.analytic _ hx)
  have hu : AnalyticAt ℝ t B.b := ((hf _ hb).restrictScalars (𝕜:=ℝ)).comp ((incline B.Y).analyticAt _)
  have herr := s.precise h.radial hv hg
  have hi : ∀ᶠ y in 𝓝 B.b,(t y).im = 0 :=
    real_of_precise (he.mono fun _ he => congrArg Complex.im he) herr
  have hn : ¬ Complex.re ∘ t =ᶠ[𝓝 B.b] 0 := by
    intro hz
    have ht : t =ᶠ[𝓝 B.b] 0 := (hz.and hi).mono fun _ h => Complex.ext h.1 h.2
    have hf' := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero h.radial.connected hb
      (uniqueness (hf _ hb) ht)
    obtain ⟨_,⟨x,hx,rfl⟩,σ,hσ⟩ := hne
    apply hσ
    cases σ
    · exact (h.radial.agreement hv hg (mem_image_of_mem _ hx)).trans (hf' hx)
    exact hf' hx
  refine ⟨⟨v,Complex.re ∘ t,(Complex.reCLM.analyticAt _).comp hu,hn,Complex.re ∘ a,
    he.mono fun _ he => congrArg Complex.re he,ha.mono fun _ ha => (Complex.reCLM.analyticAt _).comp ha,?_⟩,rfl,rfl⟩
  filter_upwards [herr] with x hx
  exact (Complex.abs_re_le_norm (a x - t x.2)).trans hx
theorem SeamTests.report : f =ᶠ[B.nearby] 0 ∨ Nonempty (G.Seam f) := by
  by_cases hz : D'.Null (ρ '' O)
  · exact .inl (h.null hz)
  obtain ⟨v,g,d,hv,hg,hne⟩ := h.radial.legal.lead hz
  exact .inr ⟨(h.leading hv hg hne).choose⟩
theorem SeamTests.trim (hb : B.BoundedValues f) : D'.Cleared (ρ '' O) 0 := by
  by_cases hz : D'.Null (ρ '' O)
  · exact hz.cleared 0
  obtain ⟨v,g,d,hv,hg,hne⟩ := h.radial.legal.lead hz
  obtain ⟨s,hs,_⟩ := h.leading hv hg hne
  have hn : 0 ≤ v := hs ▸ s.first.nonneg hb
  exact (hv.diagonal (h.radial.agreement hv hg)).cleared.lower hn
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.SeamTests
section -- module Hilbert16.Insertion.StableHeight
noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion
open Flags Elimination
variable {α β : Type} {D : System α}
private def heightTest (k : Filter β) (x y : β → ℝ) :=
  ∀ t : ℕ,Below k x y ∨ (∀ᶠ a in k,Real.exp^[t] (y a) < x a)
private theorem liftHeight {k : Filter β} {x y x' y' : β→ℝ}
    (hx : SameHeight k x x') (hy : SameHeight k y y') (h : heightTest k x' y') : heightTest k x y := by
  intro t
  obtain ⟨a,ha⟩ := hx.2
  obtain ⟨b,hb⟩ := hy.1
  rcases h (a+(t+b)) with h|h
  · exact .inl ((hx.1.trans h).trans hy.2)
  right
  filter_upwards [ha,hb,h] with z ha hb h
  rw [iterate_add_apply,iterate_add_apply] at h
  exact lt_of_not_ge fun he => h.not_ge (ha.trans (Real.exp_monotone.iterate a
    (he.trans (Real.exp_monotone.iterate t hb))))
namespace System.Vicinity
variable {a : β → α} {k : Filter β} [k.NeBot] (U : D.Vicinity (read D.f ∘ a) k)
  (ha : ∀ᶠ z in k,a z ∈ active D.f)
include U ha
theorem heights : D.f.HeightOrder (map a k) := by
  have ht : Tendsto (D.x ∘ U.σ) k (map D.x atTop) := tendsto_map.comp U.far
  have h (i j : Fin (D.n+1)) : heightTest k (D.M.scale i ∘ a) (D.M.scale j ∘ a) := by
    have H := U.motion ha
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hi : D.M.dep i
      · exact liftHeight (H.child hi) ((sameHeight_equivalence k).refl _) (ih _ (D.M.child_lt hi))
      clear ih
      induction j using WellFoundedLT.induction with
      | ind j ij =>
        by_cases hj : D.M.dep j
        · exact liftHeight ((sameHeight_equivalence k).refl _) (H.child hj) (ij _ (D.M.child_lt hj))
        refine liftHeight ⟨(U.free_close hi).below,(U.free_close hi).symm.below⟩
          ⟨(U.free_close hj).below,(U.free_close hj).symm.below⟩ ?_
        intro t
        rcases D.M.heights _ (D.M.index i).2 _ (D.M.index j).2 t with ⟨r,hr⟩|h
        · exact .inl ⟨r,ht.eventually hr⟩
        exact .inr (ht.eventually h)
  intro x hx y hy
  obtain ⟨i,hi⟩ := D.M.index.surjective ⟨x,hx⟩
  obtain ⟨j,hj⟩ := D.M.index.surjective ⟨y,hy⟩
  have hi' : D.M.scale i = x := congrArg Subtype.val hi
  have hj' : D.M.scale j = y := congrArg Subtype.val hj
  rw [← hi',← hj']
  exact h i j
end System.Vicinity
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.StableHeight
section -- module Hilbert16.Insertion.Wide
noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion
open Flags Elimination
variable {α β : Type} {D : System α}
namespace System
variable (D : System α)
public def nearbyAnchor (u : D.box.X) := if h : D.Total then (h (u,D.box.b)).choose else D.x 0
theorem nearby_hit (h : D.Total) (u : D.box.X) :
    D.nearbyAnchor u ∈ active D.f ∧ read D.f (D.nearbyAnchor u) = (u,D.box.b) := by
  rw [nearbyAnchor,dif_pos h]
  exact (h _).choose_spec
public def expandAnchor (p : ((ℕ × D.box.X))) := if D.Total then D.nearbyAnchor (D.box.translate p) else D.x p.1
public def swell := map D.expandAnchor ((SProd.sprod (atTop : Filter ℕ) (𝓝 (0:D.box.X))))
public instance : D.swell.NeBot := (tendsto_map : Tendsto D.expandAnchor ((SProd.sprod (atTop : Filter ℕ) (𝓝 (0:D.box.X)))) _).neBot
theorem expand_active : ∀ᶠ x in ((SProd.sprod (atTop : Filter ℕ) (𝓝 (0:D.box.X)))),D.expandAnchor x ∈ active D.f := by
  by_cases h : D.Total
  · exact .of_forall fun x => by rw [expandAnchor,if_pos h];exact (D.nearby_hit h _).1
  filter_upwards [(tendsto_map.comp tendsto_fst : Tendsto (D.x ∘ Prod.fst) ((SProd.sprod (atTop : Filter ℕ) (𝓝 (0:D.box.X)))) _).eventually (late D.M.valid)] with x hx
  rw [expandAnchor,if_neg h];exact hx
public def expand_vicinity : D.Vicinity (read D.f ∘ D.expandAnchor) ((SProd.sprod (atTop : Filter ℕ) (𝓝 (0:D.box.X)))) where
  σ := Prod.fst
  far := tendsto_fst
  c := D.box.b
  snd := by
    by_cases h : D.Total
    · refine tendsto_const_nhds.congr' (.of_forall fun x => ?_)
      simp only [comp_apply,expandAnchor,if_pos h,(D.nearby_hit h _).2]
    refine (D.box.hy.comp tendsto_fst).congr' (.of_forall fun x => ?_)
    simp only [comp_apply,expandAnchor,if_neg h]
    rfl
  drift := by
    by_cases h : D.Total
    · refine (tendsto_snd : Tendsto Prod.snd ((SProd.sprod (atTop : Filter ℕ) (𝓝 (0:D.box.X)))) _).congr' (.of_forall fun x => ?_)
      simp only [comp_apply,expandAnchor,if_pos h,(D.nearby_hit h _).2,Box.translate,add_sub_cancel_left]
    refine tendsto_const_nhds.congr' (.of_forall fun x => ?_)
    simp only [comp_apply,expandAnchor,if_neg h]
    exact (sub_self _).symm
public def wide : Layout D.f D.swell D.n :=
  (D.expand_vicinity.motion D.expand_active).orderedLayout (D.expand_vicinity.heights D.expand_active)
theorem wide_rule : D.M.SameRule D.wide := ⟨rfl,rfl,rfl⟩
theorem anchor_far (h : D.Total) : Tendsto D.nearbyAnchor D.box.drift D.swell := by
  rw [Box.drift,tendsto_map'_iff]
  exact (tendsto_map : Tendsto D.expandAnchor ((SProd.sprod (atTop : Filter ℕ) (𝓝 (0:D.box.X)))) _).congr' (.of_forall fun x => if_pos h)
theorem anchor_free (h : D.Total) {i} (hi : ¬D.wide.dep i) (u : D.box.X) :
    D.wide.scale i (D.nearbyAnchor u) = u (D.index hi) :=
  congrArg (fun z => z.1 (D.index hi)) (D.nearby_hit h u).2
end System
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Wide
section -- module Hilbert16.Flags.Intrinsic.Folio
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer Complexify
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  (ι : Type) [Fintype ι]
public structure Folio (G : StateGraph D B) (ι : Type) [Fintype ι] where
  y : ι → ℝ
  bg : Fin (D.n+1) → (ι → ℂ) → ℂ
  ρ : ComplexSpace B.Y → ι → ℂ
  analytic : AnalyticAt ℂ ρ (incline B.Y B.b)
  view : B.X × B.Y → Point D.n (ι→ℂ)
  τ : Type
  m : Filter τ
  regs : τ → D.wide.Register bg y
variable {G ι}
namespace Folio
variable (P : G.Folio ι) {q : ℕ} {U V : Tree D.n (ι→ℂ) q}
  {F H : B.X × B.Y → ℂ} {f : B.Scalar}
public abbrev center := P.ρ (incline B.Y B.b)
public structure Fits (U : Tree D.n (ι→ℂ) q) : Prop where
  legal : ∃ O ∈ 𝓝 (incline B.Y B.b),U.Legal (P.ρ '' O)
  checked : ∀ᶠ t in P.m,(P.regs t).panel.Checked U
public def Presented (F : B.X × B.Y → ℂ) := ∃ U : Tree D.n (ι→ℂ) (D.n+1),
  P.Fits U ∧ U.root ∘ P.view =ᶠ[B.nearby] F
lemma Fits.constant (c : ℂ) : P.Fits (Panels.constant D.n (ι→ℂ) c q) := by
  let Q : D.wide.Register P.bg P.y := ⟨fun _ => ∅,fun _ => ∅⟩
  exact ⟨⟨univ,univ_mem,(Panels.Fits.constant (P:=Q.panel) c).legal⟩,
    .of_forall fun _ => (Panels.Fits.constant (J:=univ) c).checked⟩
lemma Presented.constant (c : ℂ) : P.Presented (fun _ => c) :=
  ⟨_,Fits.constant P c,by rw [Panels.constant_root];rfl⟩
variable {P}
lemma Fits.eventually (h : P.Fits U) {J : Set (ι→ℂ)} (hj : U.Legal J) :
    ∀ᶠ t in P.m,(P.regs t).panel.Fits J U :=
  h.checked.mono fun _ ht => ⟨hj,ht⟩
lemma Fits.common {I : Type} [Finite I] {T : I → Tree D.n (ι→ℂ) q} (h : ∀ i,P.Fits (T i)) :
    ∃ O ∈ 𝓝 (incline B.Y B.b),∀ i,(T i).Legal (P.ρ '' O) := by
  choose O hO hT using fun i => (h i).legal
  exact ⟨{x | ∀ i,x ∈ O i},eventually_all.mpr hO,fun i => (hT i).restrict (image_mono (fun _ hx => hx i))⟩
lemma Fits.pair (hu : P.Fits U) (hv : P.Fits V) :
    ∃ O ∈ 𝓝 (incline B.Y B.b),U.Legal (P.ρ '' O) ∧ V.Legal (P.ρ '' O) := by
  obtain ⟨O,ho,hu⟩ := hu.legal
  obtain ⟨R,hr,hv⟩ := hv.legal
  exact ⟨O∩R,inter_mem ho hr,hu.restrict (image_mono inter_subset_left),hv.restrict (image_mono inter_subset_right)⟩
lemma Fits.add (hu : P.Fits U) (hv : P.Fits V) : P.Fits (U.plus V) := by
  obtain ⟨O,ho,ha,hb⟩ := hu.pair hv
  refine ⟨⟨O,ho,Tree.legal_sum _ (by intro i _;cases i <;> assumption)⟩,?_⟩
  filter_upwards [hu.eventually ha,hv.eventually hb] with t hu hv
  exact (hu.plus hv).checked
lemma Fits.mul (hu : P.Fits U) (hv : P.Fits V) : P.Fits (U.product V) := by
  obtain ⟨O,ho,ha,hb⟩ := hu.pair hv
  refine ⟨⟨O,ho,ha.product hb⟩,?_⟩
  filter_upwards [hu.eventually ha,hv.eventually hb] with t hu hv
  exact (hu.product hv).checked
lemma Presented.congr (hf : P.Presented F) (he : F =ᶠ[B.nearby] H) : P.Presented H :=
  ⟨_,hf.choose_spec.1,hf.choose_spec.2.trans he⟩
lemma Presented.add (hf : P.Presented F) (hg : P.Presented H) : P.Presented (F+H) := by
  refine ⟨_,hf.choose_spec.1.add hg.choose_spec.1,?_⟩
  rw [Tree.plus_root];exact hf.choose_spec.2.add hg.choose_spec.2
lemma Presented.mul (hf : P.Presented F) (hg : P.Presented H) : P.Presented (F*H) := by
  refine ⟨_,hf.choose_spec.1.mul hg.choose_spec.1,?_⟩
  rw [Tree.product_root];exact hf.choose_spec.2.mul hg.choose_spec.2
public def algebra (P : G.Folio ι) : B.GermRing where
  ring :=
    { carrier := {f | P.Presented (Complex.ofReal ∘ f)}
      zero_mem' := Presented.constant P 0
      one_mem' := Presented.constant P 1
      neg_mem' := fun hf => ((Presented.constant P (-1)).mul hf).congr (Eventually.of_forall fun _ => by simp)
      add_mem' := fun hf hg => (Presented.add hf hg).congr (Eventually.of_forall fun _ => (Complex.ofReal_add ..).symm)
      mul_mem' := fun hf hg => (Presented.mul hf hg).congr (Eventually.of_forall fun _ => (Complex.ofReal_mul ..).symm) }
  germ := fun hf he => Presented.congr hf (he.fun_comp Complex.ofReal)
  constants := fun c => Presented.constant P c
end Folio
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.Folio
section -- module Hilbert16.Flags.Intrinsic.SeamValue
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Flags
variable {n q d : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
  {U : Tree n Y q} {v : Exponent q} {g : Y → ℂ}
lemma First.pair_lead (h : First J U v g d) (hu : U.Legal J) :
    ∃ G,Lead J U v G d ∧ G true = g ∧ ∀ σ,AnalyticOnNhd ℂ (G σ) J := by
  induction h with
  | pair F _ => exact ⟨F,.pair _,rfl,hu⟩
  | step h _ ih =>
    obtain ⟨G,hG,he,ha⟩ := ih (hu.2 _)
    exact ⟨G,.step h hG,he,ha⟩
end Hilbert16.Transfer.Tree
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : B.Scalar}
  {U : Tree D.n Y (D.n+1)} {O : Set (ComplexSpace B.Y)} {ρ : ComplexSpace B.Y → Y}
theorem SeamTests.central (h : G.SeamTests U ρ O f) (hc : U.Cleared (ρ '' O) 0) :
    Tendsto (Complex.ofReal ∘ f) B.nearby (𝓝 (U.centerValue (ρ (incline B.Y B.b)))) := by
  obtain ⟨d,_,hd⟩ := hc.first_cost
  obtain ⟨g,hg,he,ha⟩ := hd.pair_lead h.radial.legal
  obtain ⟨a,_,hr,⟨S⟩⟩ := h.real d 0
  rw [Scales.normalize_zero] at hr
  have ht := S.precise h.radial hg ha
  let b := incline B.Y B.b
  have hb := mem_of_mem_nhds h.radial.near
  let F := g true ∘ ρ ∘ incline B.Y ∘ Prod.snd (α:=B.X)
  have hl : Tendsto F B.blurred (𝓝 (g true (ρ b))) :=
    (ha true _ (mem_image_of_mem _ hb)).continuousAt.tendsto.comp
      ((h.radial.analytic _ hb).continuousAt.tendsto.comp ((incline B.Y).continuous.continuousAt.tendsto.comp tendsto_snd))
  have hu : Tendsto (a-F) B.blurred (𝓝 0) :=
    squeeze_zero_norm' ht (tendsto_inv_atTop_zero.comp (G.terminal_blur B.b))
  have hv := hu.add hl
  simp only [Pi.sub_apply,sub_add_cancel,zero_add,he] at hv
  exact (hv.mono_left B.nearby_le_blurred).congr' hr
theorem SeamTests.value (h : G.SeamTests U ρ O f) {c : ℝ} (ht : Tendsto f B.ranges (𝓝 c)) :
    U.centerValue (ρ (incline B.Y B.b)) = c := by
  have : B.ranges.NeBot := B.hits.neBot
  exact tendsto_nhds_unique ((h.central (h.trim (Box.bounded_of_limit ht))).mono_left B.ranges_le_nearby)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.SeamValue
section -- module Hilbert16.Flags.Intrinsic.FolioTests
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Elimination Transfer Complexify
variable {α ι : Type} [Fintype ι] {B : Box} {D : System α} {G : StateGraph D B}
  (P : G.Folio ι) {U : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar}
public def Tests := ∀ {U : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar},P.Fits U →
  U.root ∘ P.view =ᶠ[B.nearby] Complex.ofReal ∘ f → ∃ O,G.SeamTests U P.ρ O f
public def Controls := ∀ {U : Tree D.n (ι→ℂ) (D.n+1)} {O : Set (ComplexSpace B.Y)},P.Fits U →
  O ∈ 𝓝 (incline B.Y B.b) → U.Cleared (P.ρ '' O) 0 → ∀ S ∈ 𝓝 (U.centerValue P.center),
    ∀ᶠ t in P.m,(P.regs t).EndsIn (P.ρ '' O) ∧ (P.regs t).Excludes U ∧ (P.regs t).Inside S U
variable {P}
theorem Tests.report (h : P.Tests) (hf : f ∈ P.algebra.ring) :
    f =ᶠ[B.nearby] 0 ∨ Nonempty (G.Seam f) := by
  obtain ⟨U,hu,he⟩ := hf
  exact (h hu he).choose_spec.report
theorem Tests.reports (h : P.Tests) : G.Reports P.algebra :=
  fun hf => h.report (Box.GermRing.mem hf)
theorem Controls.settle (h : P.Controls) (hu : P.Fits U) {O : Set (ComplexSpace B.Y)}
    (ho : O ∈ 𝓝 (incline B.Y B.b)) (hc : U.Cleared (P.ρ '' O) 0) :
    P.Fits U.settle ∧ ∀ S ∈ 𝓝 (U.centerValue P.center),∀ᶠ t in P.m,(P.regs t).Inside S U.settle := by
  obtain ⟨J,hj,ht⟩ := hu.legal
  refine ⟨⟨⟨J,hj,ht.settle⟩,?_⟩,fun S hs => ?_⟩
  · filter_upwards [hu.eventually ht,h hu ho hc univ univ_mem] with t hu hh
    exact (hh.2.1.settle hu hc hh.1).checked
  filter_upwards [h hu ho hc S hs] with t hh
  exact hh.2.2.settle hc hh.1
theorem Tests.bounded (h : P.Tests) (hc : P.Controls) (hf : f ∈ P.algebra.ring) {c : ℝ}
    (ht : Tendsto f B.ranges (𝓝 c)) :
    ∃ U : Tree D.n (ι→ℂ) (D.n+1),P.Fits U ∧ U.Clean ∧
      (U.root ∘ P.view =ᶠ[B.nearby] Complex.ofReal ∘ f) ∧ U.centerValue P.center = c ∧
      ∀ S ∈ 𝓝 (c:ℂ),∀ᶠ t in P.m,(P.regs t).Inside S U := by
  obtain ⟨U,hu,he⟩ := hf
  obtain ⟨O,ho⟩ := h hu he
  have hv : U.centerValue P.center = c := ho.value ht
  obtain ⟨hd,hh⟩ := hc.settle hu ho.radial.near (ho.trim (Box.bounded_of_limit ht))
  rw [hv] at hh
  exact ⟨U.settle,hd,U.settle_clean,he,by rwa [Tree.settle_centerValue],hh⟩
end Hilbert16.Insertion.StateGraph.Folio
end
end -- module Hilbert16.Flags.Intrinsic.FolioTests
section -- module Hilbert16.Flags.Intrinsic.MirrorTree
noncomputable section
open Function Set Filter Topology
open scoped ComplexConjugate
namespace Hilbert16.Transfer.Tree
open Flags Layout
variable {ι : Type} {n q : ℕ} (a b : ℂ)
public def reflectMix : {q : ℕ} → Tree n (ι→ℂ) q → Tree n (ι→ℂ) q
  | 0,.pair F => .pair fun s y => a*F s y+b*conj (F (!s) (star y))
  | _+1,.step F S H => .step (fun x => a*F x+b*conj (F (star x))) S (fun t => reflectMix (H t))
variable (D : Tree n (ι→ℂ) (q+1)) (E : Tree n (ι→ℂ) q)
public abbrev pilot := E.reflectMix (1/2) (1/2)
public abbrev reflected := E.reflectMix 0 1
@[simp] lemma reflectMix_support : (D.reflectMix a b).support = D.support := by cases D;rfl
@[simp] lemma reflectMix_next (t) : (D.reflectMix a b).next t = (D.next t).reflectMix a b := by cases D;rfl
lemma reflectMix_root : (D.reflectMix a b).root = fun x => a*D.root x+b*conj (D.root (star x)) := by cases D;rfl
lemma sign_star (x : Point n (ι→ℂ)) (h : (x.1 0).im ≠ 0) : sign (star x) = !(sign x) := by
  change decide (0 ≤ -(x.1 0).im) = !(decide (0 ≤ (x.1 0).im))
  rcases lt_or_gt_of_ne h with h|h
  · simp [h.le,h.not_ge]
  simp [h.le,h.not_ge]
theorem reflectMix_at (x : Point n (ι→ℂ)) (h : q=0 → (x.1 0).im ≠ 0) :
    (E.reflectMix a b).root x = a*E.root x+b*conj (E.root (star x)) := by
  cases E with
  | step => rfl
  | pair F =>
    change _ = a*F (sign x) x.2+b*conj (F (sign (star x)) (star x.2))
    rw [sign_star _ (h rfl)];rfl
@[simp] theorem reflectMix_zero : (0 : Tree n (ι→ℂ) q).reflectMix a b = 0 := by
  induction q with
  | zero => rw [zero_tip,reflectMix];congr 1;funext _ _;simp
  | succ q ih => rw [zero_step,reflectMix,ih];congr 1;funext _;simp
variable {D E} {J K : Set (ι→ℂ)}
theorem Legal.reflectMix [Fintype ι] (h : E.Legal J) (hK : K ⊆ J) (hs : MapsTo star K J) :
    (E.reflectMix a b).Legal K := by
  induction E with
  | pair F =>
    intro t x hx
    exact (analyticAt_const.mul (h t _ (hK hx))).add
      (analyticAt_const.mul (Complexify.analytic_star (h (!t) _ (hs hx))))
  | step F S H ih =>
    exact ⟨fun t ht => by change (H t).reflectMix a b = 0;rw [h.1 t ht,reflectMix_zero],fun t => ih t (h.2 t)⟩
theorem Clean.reflectMix (h : E.Clean) : (E.reflectMix a b).Clean := by
  induction E with
  | pair F =>
    change F false = F true at h
    change (fun y => a*F false y+b*conj (F true (star y))) = fun y => a*F true y+b*conj (F false (star y))
    rw [h]
  | step F S H ih => exact ⟨h.1,ih 0 h.2⟩
lemma Clean.reflectMix_value (h : E.Clean) :
    (E.reflectMix a b).centerValue = fun x => a*E.centerValue x+b*conj (E.centerValue (star x)) := by
  induction E with
  | pair F =>
    change F false = F true at h
    change (fun x => a*F true x+b*conj (F false (star x))) = _
    rw [h];rfl
  | step F S H ih => exact ih 0 h.2
variable (E)
theorem reflectMix_branch {k : ℕ} (hk : k ≤ q) :
    (E.reflectMix a b).centralBranch k = (E.centralBranch k).reflectMix a b := by
  induction q with
  | zero =>
    have : k=0 := by omega
    subst k;rw [centralBranch_self,centralBranch_self]
  | succ q ih =>
    by_cases he : k=q+1
    · subst k;rw [centralBranch_self,centralBranch_self]
    rw [centralBranch_step _ (by omega),centralBranch_step E (by omega),reflectMix_next]
    exact ih (E.next 0) (by omega)
variable (U : Tree n (ι→ℂ) (n+1)) (i : Fin (n+1))
theorem reflectMix_row : (U.reflectMix a b).centerRow i = fun x =>
    a*U.centerRow i x+b*conj (U.centerRow i (star x)) := by
  rw [← centralBranch_row,reflectMix_branch _ _ _ i.isLt,reflectMix_root,centralBranch_row]
theorem pilot_row (x : Point n (ι→ℂ)) : U.pilot.centerRow i (mirrorSample x) = conj (U.pilot.centerRow i x) := by
  change U.pilot.centerRow i (star x) = _
  rw [pilot,reflectMix_row]
  simp [map_ofNat,add_comm]
theorem pilot_layers (y : ι→ℝ) : RealLayers U.pilot y :=
  .of_forall fun t u i => U.pilot_row i (u,t)
theorem pilot_read (x : Point n (ι→ℂ)) (z : ℝ) (hx : star x=x) (he : U.root x = z) : U.pilot.root x = z := by
  rw [pilot,reflectMix_root]
  simp only [hx,he,Complex.conj_ofReal]
  ring
end Hilbert16.Transfer.Tree
end
end -- module Hilbert16.Flags.Intrinsic.MirrorTree
section -- module Hilbert16.Flags.Intrinsic.MirrorCrossing
noncomputable section
open Function Set Filter Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Junction
open Transfer Expansion
variable {ι : Type} {n q : ℕ} (j : Junction n (ι→ℂ)) (a b : ℂ) (d : ℝ)
  (U : Tree n (ι→ℂ) (q+1))
public def reflect : Junction n (ι→ℂ) where
  ι := j.ι
  l := j.l
  before := star ∘ j.before
  after := star ∘ j.after
  phase := conj ∘ j.phase
  large := j.large
public def strict (q : ℕ) := ∀ᶠ x in j.l,q = 0 → ((j.after x).1 0).im ≠ 0
lemma mix_error (x : j.ι) (hx : q=0 → ((j.after x).1 0).im ≠ 0) :
    Tree.crossingError j.before j.after j.phase (U.reflectMix a b) d x =
    a*Tree.crossingError j.before j.after j.phase U d x +
      b*conj (Tree.crossingError (star ∘ j.before) (star ∘ j.after) (conj ∘ j.phase) U d x) := by
  simp only [Tree.crossingError,Collars.errorAt,comp_apply,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,weight,
    Tree.reflectMix_support,Tree.reflectMix_next,Tree.reflectMix_root,map_sub,map_sum,map_mul,
    ← Complex.exp_conj,Complex.conj_ofReal,Complex.conj_conj]
  simp only [Tree.reflectMix_at _ _ _ _ hx,mul_sub,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  simp only [mul_left_comm _ a,mul_left_comm _ b]
  ring
private lemma weighted {β : Type} {l : Filter β} {V : β → ℝ} {F : β → ℂ} {d : ℝ}
    (c : ℂ) (hf : Expansion.Estimate l V F d) : Expansion.Estimate l V (fun x => c*F x) d := by
  have hc : Expansion.Estimate l V (fun _ => c) 0 := ⟨‖c‖,.of_forall fun x => by
    rw [zero_mul,sub_zero]; linarith [Real.add_one_le_exp ‖c‖]⟩
  have hh := hc.mul hf
  rw [zero_add] at hh
  exact hh
variable {j U}
theorem crosses.reflectMix (h : j.crosses U) (hs : j.reflect.crosses U) (hj : j.strict q) :
    j.crosses (U.reflectMix a b) := by
  refine (Tree.crossing_iff _ _ _).mpr fun d => ?_
  have hf := (Tree.crossing_iff _ _ _).mp h d
  obtain ⟨C,hC⟩ := (Tree.crossing_iff _ _ _).mp hs d
  have hk : Expansion.Estimate j.l (fun x => (j.phase x).re) (fun x =>
      conj (Tree.crossingError (star ∘ j.before) (star ∘ j.after) (conj ∘ j.phase) U d x)) d :=
    ⟨C,hC.mono fun _ hu => by rw [Complex.norm_conj];exact hu⟩
  obtain ⟨D,hD⟩ := (weighted a hf).add (weighted b hk)
  refine ⟨D,?_⟩
  filter_upwards [hD,hj] with x hd hx
  rw [j.mix_error a b d U x hx]
  exact hd
end Hilbert16.Flags.Junction
end
end -- module Hilbert16.Flags.Intrinsic.MirrorCrossing
section -- module Hilbert16.Flags.Intrinsic.MirrorRegister
noncomputable section
open Function Set Filter Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Register
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  (C : L.Register bg y) {U : Tree n (ι→ℂ) q}
public structure Mirrored : Prop where
  fields : ∀ q F,F ∈ C.panel.fields (q+1) → (star ∘ F ∘ star) ∈ C.panel.fields (q+1)
  edges : ∀ q j,j ∈ C.edge q → ∃ p ∈ C.edge q,j.reflect.Refines p
  strict : ∀ q j,j ∈ C.edge q → j.strict q
variable {C}
theorem Mirrored.checked (h : C.Mirrored) (a b : ℂ) (hu : C.panel.Checked U) :
    C.panel.Checked (U.reflectMix a b) := by
  induction q with
  | zero => exact C.fields_zero
  | succ q ih =>
    refine ⟨?_,fun j hj => ?_,fun t => ?_⟩
    · rw [Tree.reflectMix_root]
      let R := C.panel.fields (q+1)
      exact R.add_mem (R.mul_mem (C.panel.scalar _ a) hu.1)
        (R.mul_mem (C.panel.scalar _ b) (h.fields q _ hu.1))
    · obtain ⟨p,hp,hr⟩ := h.edges q j hj
      exact (hu.2.1 j hj).reflectMix a b (hr.crosses (hu.2.1 p hp)) (h.strict q j hj)
    rw [Tree.reflectMix_next]
    exact ih (hu.2.2 t)
end Hilbert16.Flags.Layout.Register
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Elimination Transfer Complexify
variable {α ι : Type} [Fintype ι] {B : Box} {D : System α} {G : StateGraph D B}
  (P : G.Folio ι) {q : ℕ} {U : Tree D.n (ι→ℂ) q} {f : B.Scalar}
public structure Mirrored : Prop where
  terminal : ∀ᶠ z in 𝓝 (incline B.Y B.b),P.ρ (star z)=star (P.ρ z)
  physical : ∀ᶠ x in B.nearby,star (P.view x)=P.view x
  registers : ∀ᶠ t in P.m,(P.regs t).Mirrored
variable {P}
lemma Mirrored.center (h : P.Mirrored) : star P.center = P.center := by
  have he := h.terminal.self_of_nhds
  have hb : star (incline B.Y B.b) = incline B.Y B.b := by ext i;simp [incline]
  rw [hb] at he
  exact he.symm
theorem Fits.reflectMix (hu : P.Fits U) (hm : P.Mirrored) (a b : ℂ) : P.Fits (U.reflectMix a b) := by
  obtain ⟨O,ho,h⟩ := hu.legal
  have ht : Tendsto star (𝓝 (incline B.Y B.b)) (𝓝 (incline B.Y B.b)) := by
    have hb : star (incline B.Y B.b) = incline B.Y B.b := by ext i;simp [incline]
    simpa only [hb] using continuous_star.tendsto (incline B.Y B.b)
  let J := {z | z ∈ O ∧ star z ∈ O ∧ P.ρ (star z)=star (P.ρ z)}
  have hj : J ∈ 𝓝 (incline B.Y B.b) := inter_mem ho (inter_mem (ht ho) hm.terminal)
  refine ⟨⟨J,hj,h.reflectMix a b (image_mono fun _ hz => hz.1) ?_⟩,?_⟩
  · rintro _ ⟨z,hz,rfl⟩;exact ⟨star z,hz.2.1,hz.2.2⟩
  filter_upwards [hm.registers,hu.checked] with t h hu
  exact h.checked a b hu
variable {V : Tree D.n (ι→ℂ) (D.n+1)}
lemma Mirrored.read (hm : P.Mirrored) (h : V.root ∘ P.view =ᶠ[B.nearby] Complex.ofReal ∘ f) :
    V.pilot.root ∘ P.view =ᶠ[B.nearby] Complex.ofReal ∘ f :=
  (hm.physical.and h).mono fun x hx => V.pilot_read _ (f x) hx.1 hx.2
theorem Tests.pilot (h : P.Tests) (hc : P.Controls) (hm : P.Mirrored) (hf : f ∈ P.algebra.ring) {c : ℝ}
    (ht : Tendsto f B.ranges (𝓝 c)) :
    ∃ U : Tree D.n (ι→ℂ) (D.n+1),P.Fits U ∧ U.Clean ∧ RealLayers U P.y ∧
      (U.root ∘ P.view =ᶠ[B.nearby] Complex.ofReal ∘ f) ∧ U.centerValue P.center = c ∧
      ∀ S ∈ 𝓝 (c:ℂ),∀ᶠ t in P.m,(P.regs t).Inside S U := by
  obtain ⟨V,hv,hd,he,_,_⟩ := h.bounded hc hf ht
  have hu : P.Fits V.pilot := hv.reflectMix hm _ _
  have hr := hm.read he
  obtain ⟨O,ho⟩ := h hu hr
  have he := ho.value ht
  refine ⟨V.pilot,hu,hd.reflectMix _ _,V.pilot_layers _,hr,he,fun S hs => ?_⟩
  rw [← he] at hs
  exact (hc hu ho.radial.near (ho.trim (Box.bounded_of_limit ht)) S hs).mono fun _ hh => hh.2.2
end Hilbert16.Insertion.StateGraph.Folio
end
end -- module Hilbert16.Flags.Intrinsic.MirrorRegister
section -- module Hilbert16.Flags.Intrinsic.MirrorSight
noncomputable section
open Function Filter Set Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {F : Point n (ι→ℂ) → ℂ} {i : Fin (n+1)}
namespace Sight
variable (P Q : L.Sight bg y i)
public def mirrored (δ : ℝ) := map (fun x => (star (P.point x),conj (P.place x))) (P.region δ)
public def Reflected := ∀ S ∈ 𝓝[>] (0:ℝ),∀ᶠ δ in 𝓝[>] (0:ℝ),∃ ε ∈ S,P.mirrored δ ≤ Q.inputs ε
variable {P Q}
lemma Reflected.of_mono (h : ∀ᶠ δ in 𝓝[>] (0:ℝ),P.mirrored δ ≤ Q.inputs δ) : P.Reflected Q := by
  intro S hs
  filter_upwards [hs,h] with δ hs h
  exact ⟨δ,hs,h⟩
theorem Reflected.tests (h : P.Reflected Q) (hf : Q.Tests F)
    (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u)) :
    P.Tests (star ∘ F ∘ star) := by
  filter_upwards [h _ hf,P.site] with δ hd hH
  obtain ⟨ε,⟨S,hS⟩,he⟩ := hd
  obtain ⟨H,hH⟩ := hH
  refine ⟨S.reflect,fun N => ?_⟩
  obtain ⟨r,hr,C,hC⟩ := hS N
  let U := {v : Point n (ι→ℂ) × ℂ | L.FrozenAt bg i F S N r (jetPrice i v.1 v.2 C) v.1}
  have ht : ∀ᶠ x in P.region δ,L.FrozenAt bg i F S N r (jetPrice i (star (P.point x)) (conj (P.place x)) C)
      (star (P.point x)) := he (show U ∈ Q.inputs ε from hC)
  refine ⟨r,hr,C,?_⟩
  filter_upwards [ht,hH.base.eventually (eventually_eventually_nhds.mpr hs)] with x hx hu
  rw [jetPrice_star] at hx
  exact hx.reflect hu
end Sight
variable {C : L.Register bg y}
theorem Register.Mirrored.of_raw
    (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u))
    (ha : ∀ i,∀ s ∈ C.active i,∃ p ∈ C.active i,s.Reflected p)
    (he : ∀ q,∀ j ∈ C.edge q,∃ p ∈ C.edge q,j.reflect.Refines p)
    (hj : ∀ j ∈ C.edge 0,∀ᶠ x in j.l,((j.after x).1 0).im ≠ 0) : C.Mirrored := by
  refine ⟨?_,he,?_⟩
  · intro q F hF
    refine C.fields_iff.mpr fun i hi s hs' => ?_
    obtain ⟨p,hp,hr⟩ := ha i s hs'
    exact hr.tests (C.fields_iff.mp hF i hi p hp) hs
  intro q j h
  by_cases hq : q = 0
  · subst q; exact (hj j h).mono fun _ h _ => h
  exact .of_forall fun _ h => (hq h).elim
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.MirrorSight
section -- module Hilbert16.Flags.Intrinsic.MirrorZone
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags
lemma correction_re_conj (z : ℂ) (K : ℝ) :
    (correction K (conj z)).re = (correction K z).re := by
  by_cases h : z.arg = Real.pi
  · rw [conj_eq_iff_im.mpr (arg_eq_pi_iff.mp h).2]
  have he : correction K (conj z) = conj (correction K z) := by
    simp [correction,← exp_conj,log_conj _ h]
  rw [he,conj_re]
namespace Layout
variable {α : Type} {f : Frame α} {l : Filter α} {n : ℕ}
    {L : Layout f l n} {a : α} {b b' : Fin (n+1) → ℂ → ℂ} {s : ℂ} {A B p ε : ℝ}
public structure MirrorMatch (L : Layout f l n) (a : α) (b b' : Fin (n+1) → ℂ → ℂ) (s : ℂ) : Prop where
  reflected : ∀ j,L.dep j → b' j (conj s) = conj (b j s)
  rate : ∀ j,L.rate a b' j s.re = L.rate a b j s.re
namespace MirrorMatch
variable (h : L.MirrorMatch a b b' s) (i : Fin (n+1))
include h
theorem path : L.path a b' i (conj s) = conj (L.path a b i s) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [L.path_rule a b' i (conj s),L.path_rule a b i s,← L.rule_conj]
    exact L.rule_congr (h.reflected i) fun j hj _ => ih j hj
theorem side : (L.sideFn a b' i A p (conj s)).re = (L.sideFn a b i A p s).re := by
  simp only [sideFn,h.path,exp_conj,← map_sum,sub_re,conj_re,correction_re_conj,
    mul_re,ofReal_im,zero_mul,sub_zero]
theorem angle : L.cosine a b' i (conj s) = L.cosine a b i s := by
  simp only [cosine,h.path,conj_im,Real.cos_neg]
theorem sector : L.FirstSector a b' B p i (conj s) ↔ L.FirstSector a b B p i s := by
  simp only [FirstSector,h.path,conj_im,abs_neg,conj_re,h.rate]
theorem collar : conj s ∈ L.goodCollar a b' i ε ↔ s ∈ L.goodCollar a b i ε := by
  simp only [goodCollar,mem_ofPred_eq,h.angle,h.path,conj_im,abs_neg,conj_re,h.rate]
theorem zone : conj s ∈ L.targetZone a b' A B p i ↔ s ∈ L.targetZone a b A B p i := by
  simp only [targetZone,mem_ofPred_eq,h.sector,h.side]
theorem core : conj s ∈ L.targetCore a b' B i ε ↔ s ∈ L.targetCore a b B i ε := by
  simp only [targetCore,mem_ofPred_eq,h.sector,conj_re,h.rate,h.angle]
theorem active : conj s ∈ L.targetActive a b' A B p i ε ↔ s ∈ L.targetActive a b A B p i ε := by
  simp only [targetActive,mem_ofPred_eq,h.zone,h.core]
end MirrorMatch
end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Intrinsic.MirrorZone
section -- module Hilbert16.Flags.Intrinsic.MirrorDeck
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d k : ℕ}
  {L : Layout f l n} {A B M p : ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
public def reflectArg (x : β × ℂ) := (x.1,conj x.2)
namespace Deck
variable {D : L.Deck m ι} (H : D.Data bg y M A B p d k) (i : Fin (n+1))
theorem late.reflectArg : Tendsto reflectArg (late m B) (late m B) := by
  refine late.arrives late.far late.low ?_
  have ht := (late.height (m:=m) (B:=B)).neg
  rw [neg_zero] at ht
  exact ht
include H
theorem Data.mirrorMatch :
    ∀ᶠ x in (late m B),L.MirrorMatch (D.a x.1) ((background bg D.seed) x.1) ((background bg D.seed) x.1) x.2 := by
  filter_upwards [H.draft.symmetric,H.draft.jets.value.eventually H.symmetry] with x hx hs
  refine ⟨fun j hj => ?_,fun _ => rfl⟩
  exact (congrArg (bg j) hx).trans (hs j hj)
theorem Data.reflect_active (δ : ℝ) : Tendsto reflectArg (D.active bg B i A p δ) (D.active bg B i A p δ) := by
  refine tendsto_inf.mpr ⟨late.reflectArg.mono_left inf_le_left,tendsto_principal.mpr ?_⟩
  have hu : ∀ᶠ x in D.active bg B i A p δ,x.2 ∈ L.targetActive (D.a x.1) ((background bg D.seed) x.1) A B p i δ :=
    le_principal_iff.mp inf_le_right
  filter_upwards [H.mirrorMatch.filter_mono inf_le_left,hu] with x hx hu
  exact (hx.active i).mpr hu
theorem Data.reflect_overlap (δ : ℝ) :
    Tendsto reflectArg (D.overlap bg B i A p δ) (D.overlap bg B i A p δ) :=
  tendsto_inf.mpr ⟨(H.reflect_active i δ).mono_left inf_le_left,(H.reflect_active (prev i) δ).mono_left inf_le_right⟩
variable [l.NeBot]
theorem Data.reflect_raw : ∀ᶠ δ in 𝓝[>] (0:ℝ),
    D.raw bg i ∘ reflectArg =ᶠ[D.active bg B i A p δ] star ∘ D.raw bg i := by
  filter_upwards [H.rows.regular i,H.site (i:=i)] with δ hr hz
  obtain ⟨Z,hZ⟩ := hz
  filter_upwards [hr,hZ.base.eventually H.symmetry] with x hr hs
  change L.jointPoint bg (D.a x.1) (conj x.2,D.row i x.1 (conj x.2)) = _
  rw [hr.2]
  exact L.joint_mirror bg _ hs
theorem Data.reflect_sight : (H.sight i).Reflected (H.sight i) := by
  refine Sight.Reflected.of_mono ((H.reflect_raw i).mono fun δ hd => ?_)
  intro S hS
  change ∀ᶠ x in D.active bg B i A p δ,(D.raw bg i x,x.2) ∈ S at hS
  change ∀ᶠ x in D.active bg B i A p δ,(star (D.raw bg i x),conj x.2) ∈ S
  filter_upwards [(H.reflect_active i δ).eventually hS,hd] with x hx hd
  change D.raw bg i (reflectArg x) = star (D.raw bg i x) at hd
  rwa [hd] at hx
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.MirrorDeck
section -- module Hilbert16.Flags.Intrinsic.MirrorBands
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n k : ℕ}
  {L : Layout f l n} {A B U p δ : ℝ} {a : α} {b : Fin (n+1) → ℂ → ℂ} {r : Option ℝ}
  {i : Fin (n+1)} {z : ℂ}
namespace TestPath
variable (D : L.TestPath a b A B U p r)
theorem mirrorMatch (hz : z ∈ D.zone i) : L.MirrorMatch a b b z := by
  have hs := D.zone_sector i hz
  have hv := (le_div_iff₀ (D.rate_pos i hs.1)).mpr hs.2.1
  have hr := (D.shape i).symmetric z.re (by linarith [hs.1]) z.im hv
  rw [point_re_im] at hr
  exact ⟨hr,fun _ => rfl⟩
theorem reflect_zone : conj z ∈ D.zone i ↔ z ∈ D.zone i := by
  simp [zone,CauchyGreen.Band.W,CauchyGreen.widened,CauchyGreen.closedTube]
theorem reflect_core : conj z ∈ D.core i δ ↔ z ∈ D.core i δ := by
  simp [core,CauchyGreen.closedTube]
theorem reflect_margin (hz : z ∈ D.zone i) : D.margin i (conj z) = D.margin i z := by
  simp only [margin,conj_re,(D.mirrorMatch hz).angle]
end TestPath
namespace Moving
variable (T : L.Moving m A B U p r) {O : β → Set ℂ}
theorem reflect_points (h : ∀ᶠ x in T.points k O,conj x.2 ∈ O x.1) :
    Tendsto reflectArg (T.points k O) (T.points k O) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (tendsto_comap.mono_left inf_le_left),tendsto_principal.mpr ?_⟩
  exact (h.and (T.here k O)).mono fun _ hx => ⟨hx.1,hx.2.2⟩
theorem reflect_zone (i : Fin (n+1)) (k : ℕ) :
    Tendsto reflectArg (T.points k (T.zone i)) (T.points k (T.zone i)) :=
  T.reflect_points ((T.here k _).mono fun x hx => (T.D x.1).reflect_zone.mpr hx.1)
theorem reflect_active (i : Fin (n+1)) (k : ℕ) (δ : ℝ) :
    Tendsto reflectArg (T.points k (T.active i δ)) (T.points k (T.active i δ)) := by
  refine T.reflect_points ((T.here k _).mono fun x hx => ?_)
  exact ⟨(T.D x.1).reflect_zone.mpr hx.1.1,fun j hj he => hx.1.2 j hj ((T.D x.1).reflect_core.mp he)⟩
theorem reflect_flank (i : Fin (n+1)) (k : ℕ) : Tendsto reflectArg (T.flank i k) (T.flank i k) := by
  rintro S ⟨ε,he,h⟩
  refine ⟨ε,he,?_⟩
  filter_upwards [(T.reflect_zone i k).eventually h,T.here k (T.zone i)] with x hx hh ht
  exact hx (((T.D x.1).reflect_margin hh.1).trans_lt ht)
theorem reflect_collar [m.NeBot] (i : Fin (n+1)) (k : ℕ) (hδ : δ ∈ Ioc (0:ℝ) 1) :
    Tendsto reflectArg (T.points k (T.collar i δ)) (T.points k (T.collar i δ)) := by
  apply T.reflect_points
  filter_upwards [T.here k _,(T.here k (T.zone i)).filter_mono (T.collar_zone i k hδ)] with x hx hh
  exact (((T.D x.1).mirrorMatch hh.1).collar i).mpr hx.1
theorem reflect_narrow [m.NeBot] (i : Fin (n+1)) (k : ℕ) : Tendsto reflectArg (T.narrow i k) (T.narrow i k) := by
  intro S h
  change ∀ᶠ δ in 𝓝[>] (0:ℝ),S ∈ T.points k (T.collar i δ) at h
  exact (h.and (TestPath.small_parameters one_pos)).mono fun _ hx => T.reflect_collar i k hx.2 hx.1
end Moving
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.MirrorBands
section -- module Hilbert16.Flags.Intrinsic.MirrorTarget
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags
open Complexify
namespace Gaussian.Request
variable {ι β : Type} [Fintype ι] {d : ℕ} {m : Filter β}
  {Q : β → Gaussian.Request ι d} {y : ι → ℝ} {C : ℝ}
public def reflect (Q : Request ι d) : Request ι d :=
  { Q with place := conj Q.place, target := star Q.target }
omit [Fintype ι] in
lemma reflect_taylor (Q : Request ι d) : Q.reflect.taylor = star Q.taylor := by
  funext j
  change _ = conj (Q.taylor j)
  simp only [taylor,reflect,conj_im,map_add,conj_ofReal,map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  simp only [TrialSegment.divided,real_smul,map_mul,conj_ofReal,map_pow,conj_I]
  simp only [ofReal_div,ofReal_pow,ofReal_neg]
  rw [neg_pow,neg_pow Complex.I]
  ring
lemma reflect_close (Q : Request ι d) : Q.reflect.close C ↔ Q.close C := by
  rw [close,reflect_taylor]
  change ‖star Q.target - star Q.taylor‖ ≤ C * |-Q.place.im|^(d+3) ↔ _
  rw [← star_sub,norm_star,abs_neg];rfl
theorem Receding.reflect (h : Receding Q y C m) : Receding (Request.reflect ∘ Q) y C m := by
  have ht := h.height.neg
  rw [neg_zero] at ht
  exact ⟨h.value,h.jets,ht,h.accurate.mono fun _ u => (reflect_close _).mpr u⟩
end Gaussian.Request
namespace Layout.TargetFamily
open Gaussian Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d} {y : ι → ℝ}
public def reflect (P : L.TargetFamily m B (Y:=ι→ℂ)) : L.TargetFamily m B (Y:=ι→ℂ) :=
  ⟨P.anchor,conj ∘ P.place,P.far,P.lower,
    fun x j z => if z.im=0 then P.background x j z else conj (P.background x j (conj z)),star ∘ P.ord⟩
omit [Fintype ι] in
lemma reflect_real (x : β) (j : Fin (n+1)) (t : ℝ) :
    P.reflect.background x j t = P.background x j t := by simp [reflect]
omit [Fintype ι] in
lemma reflect_rate (x : β) (j : Fin (n+1)) (t : ℝ) :
    L.rate (P.anchor x) (P.reflect.background x) j t = L.rate (P.anchor x) (P.background x) j t := by
  have he : L.realPath (P.anchor x) (P.reflect.background x) j = L.realPath (P.anchor x) (P.background x) j :=
    funext fun u => congrArg re (L.path_eq_at (fun j _ => reflect_real x j u) j)
  simp only [rate,he]
variable (h : P.TargetJets bg Q) (ht : Request.Receding Q y C m)
  (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u))
include h ht hs
theorem TargetJets.mirrorMatch :
    ∀ᶠ x in m,L.MirrorMatch (P.anchor x) (P.background x) (P.reflect.background x) (P.place x) := by
  filter_upwards [h.reach,((analytic_lift y).continuousAt.tendsto.comp ht.value).eventually hs] with x hr hs
  refine ⟨fun j hj => ?_,fun j => reflect_rate x j _⟩
  by_cases hz : (P.place x).im = 0
  · have hu : P.place x = ((P.place x).re:ℂ) := Complex.ext rfl hz
    rw [hu,conj_ofReal,reflect_real,← hr.center j hj]
    have he : star (lift (Q x).center) = lift (Q x).center := funext fun i => conj_ofReal _
    specialize hs j hj
    simp only [comp_apply,he] at hs;exact hs
  simp [TargetFamily.reflect,hz]
theorem TargetJets.reflect : P.reflect.TargetJets bg (Request.reflect ∘ Q) := by
  refine ⟨h.pos,h.place.mono (fun _ u => congrArg conj u),h.target.mono (fun _ u => congrArg star u),?_⟩
  filter_upwards [h.reach,h.mirrorMatch ht hs,(ht.target_limit.congr' h.target).eventually hs] with x hx hr hs
  refine ⟨fun j hj => ?_,fun j hj => (hx.center j hj).trans (reflect_real x j _).symm,fun j hj => ?_⟩
  · exact (hs j hj).trans ((congrArg conj (hx.target j hj)).trans (hr.reflected j hj).symm)
  simp only [reflect_real]
  exact hx.speed j hj
end Layout.TargetFamily
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Intrinsic.MirrorTarget
section -- module Hilbert16.Flags.Intrinsic.MirrorBorder
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C p : ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d} {y : ι → ℝ}
  (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u))
namespace TargetFamily
variable (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
include hs h ht
theorem TargetJets.reflect_point : P.reflect.point =ᶠ[m] star ∘ P.point := by
  filter_upwards [h.mirrorMatch ht hs] with x hx
  exact Prod.ext (funext fun i => (congrArg Complex.exp (hx.path i)).trans (exp_conj _)) rfl
theorem TargetJets.reflect_border (i : Fin (n+1)) (side : Bool) :
    P.border p i side ≤ P.reflect.border p i side := by
  have hh := h.mirrorMatch ht hs
  cases side
  · have hk (ε : ℝ) : P.cuff i ε ≤ P.reflect.cuff i ε := by
      apply le_inf inf_le_left
      apply le_principal_iff.mpr
      filter_upwards [hh.filter_mono inf_le_left,le_principal_iff.mp inf_le_right] with x hx he
      exact (hx.collar i).mpr he
    intro S hv
    exact eventually_bind.mpr ((eventually_bind.mp hv).mono fun ε h => hk ε h)
  have hr : P.rim i p ≤ m := P.rim_le ..
  refine le_inf (le_inf hr (le_iInf fun A => le_principal_iff.mpr ?_)) (map_le_iff_le_comap.mp ?_)
  · filter_upwards [P.rim_zone i p A,hh.filter_mono hr] with x he hx
    exact (hx.zone i).mpr he
  refine (P.rim_margin i p).congr' ?_
  filter_upwards [hh.filter_mono hr] with x hx
  exact congrArg₂ (· * ·) (hx.rate i).symm (hx.angle i).symm
end TargetFamily
include hs
theorem sampleBorder_reflect (i : Fin (n+1)) (side : Bool) :
    Tendsto star (L.sampleBorder y bg i side) (L.sampleBorder y bg i side) := by
  intro S hS β m hm d B C p P Q h ht hp
  have hu := hS P.reflect (h.reflect ht hs) ht.reflect hp
  filter_upwards [hu.filter_mono (h.reflect_border hs ht i side),
    (h.reflect_point hs ht).filter_mono (P.border_le p i side)] with x hx he
  rwa [he] at hx
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.MirrorBorder
section -- module Hilbert16.Flags.Intrinsic.MirrorTrace
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags
open Transfer Layout Complexify
variable {α β ι : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n d k : ℕ}
  {L : Layout f l n} {A B M p : ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {i : Fin (n+1)} {e g : Junction n (ι→ℂ)}
public structure Junction.MapsReflection (e g : Junction n (ι→ℂ)) (v : e.ι → g.ι) : Prop where
  goes : Tendsto v e.l g.l
  before : g.before ∘ v =ᶠ[e.l] star ∘ e.before
  after : g.after ∘ v =ᶠ[e.l] star ∘ e.after
  phase : g.phase ∘ v =ᶠ[e.l] conj ∘ e.phase
lemma Junction.MapsReflection.refines {v : e.ι → g.ι} (h : e.MapsReflection g v) : e.reflect.Refines g := by
  intro S hS
  change ∀ᶠ x in g.l,(g.phase x,g.before x,g.after x) ∈ S at hS
  change ∀ᶠ x in e.l,(conj (e.phase x),star (e.before x),star (e.after x)) ∈ S
  filter_upwards [h.goes.eventually hS,h.before,h.after,h.phase] with x hx hb ha hp
  simp only [comp_apply] at hb ha hp
  rwa [hp,hb,ha] at hx
public def TracePoint.reflect (x : TracePoint n (ι→ℂ) (α × ℂ)) : TracePoint n (ι→ℂ) (α × ℂ) :=
  ⟨star x.before,star x.after,reflectArg x.tag⟩
namespace Layout.Outward
variable {K : ∀ i : Fin (n+1),Set (Traced i (ι→ℂ) (α × ℂ))}
public def Traced.Copies (e g : (Traced i (ι→ℂ) (α × ℂ))) :=
  ∃ v : e.j.ι → g.j.ι,e.j.MapsReflection g.j v ∧ g.tag ∘ v =ᶠ[e.j.l] reflectArg ∘ e.tag
theorem reflect_gather (hh : ∀ e ∈ K i,∃ g ∈ K i,e.Copies g) :
    Tendsto TracePoint.reflect (gather K i) (gather K i) := by
  intro S hS
  refine (gathered K).mpr fun e he => ?_
  obtain ⟨g,hg,v,hv,ht⟩ := hh e he
  filter_upwards [hv.goes.eventually ((gathered K).mp hS g hg),hv.before,hv.after,ht] with x hx hb ha ht
  simp only [comp_apply] at hb ha ht
  change TracePoint.mk (g.j.before (v x)) (g.j.after (v x)) (g.tag (v x)) ∈ S at hx
  rw [hb,ha,ht] at hx
  exact hx
variable [Fintype ι] {R : L.Outward bg y}
theorem Projects.reflect (h : R.Projects i e) (hp : Tendsto TracePoint.reflect (R.pool i) (R.pool i))
    (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u)) : R.Projects i e.reflect := by
  obtain ⟨t,ht⟩ := h.2
  refine ⟨h.1.fun_comp conj,reflectArg ∘ t,tendsto_inf.mpr ⟨hp.comp (ht.mono_right inf_le_left),?_⟩⟩
  exact tendsto_comap_iff.mpr ((sampleBorder_reflect hs i true).comp h.arrives)
end Layout.Outward
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Intrinsic.MirrorTrace
end
namespace H16_SM
open scoped Classical Topology
public def m15 : Prop := type_of% @Hilbert16.Flags.Layout.Outward.Projects.reflect
end H16_SM
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := H16CutA → H16_SM.m15
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → H16_SM.m5 → H16_SM.m6 → H16_SM.m7 → H16_SM.m8 → H16_SM.m9 → H16_SM.m10 → H16_SM.m11 → H16_SM.m12 → H16_SM.m13 → H16_SM.m14 → H16_SM.m15 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 (h1 hc)
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
