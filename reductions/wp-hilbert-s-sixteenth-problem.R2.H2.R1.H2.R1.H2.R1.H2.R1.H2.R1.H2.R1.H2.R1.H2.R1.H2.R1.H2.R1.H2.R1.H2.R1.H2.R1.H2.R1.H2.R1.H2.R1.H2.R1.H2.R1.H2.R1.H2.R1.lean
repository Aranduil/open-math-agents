import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); v2[21] wrapped on R_A. -/
section
variable [_ca : H16CutA]
section
open scoped Classical Topology
open Hilbert16 Set Function Topology MeasureTheory
namespace Hilbert16.Elimination.Box
private theorem ranges_le_nearby : ∀ (B : Elimination.Box),LE.le (ranges B) (nearby B) := @H16CutA.t50 _ca
end Hilbert16.Elimination.Box
namespace Hilbert16.Elimination.Scales
private theorem regular_const : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) (c : Real),Regular D fun (x : Prod (Elimination.Box.X B) (Elimination.Box.Y B)) => c := @H16CutA.t133 _ca
end Hilbert16.Elimination.Scales
namespace Hilbert16.Flags.Generated
private theorem exists_wordExpansion : ∀ {K : Type} {E : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype I] [DecidableEq I] (a : E) {f : Space E I K → K},AnalyticAt K f (Prod.mk (a) ((0 : I → K))) → Nonempty (WordExpansion a f) := @H16CutA.t190 _ca
end Hilbert16.Flags.Generated
namespace Hilbert16.Flags.Exponent
private theorem inj {n : ℕ} {x y : Exponent (n + 1)} (h : head x = head y) (k : tail x = tail y) : x = y := by rw [← cons_head_tail x, ← cons_head_tail y, h, k]
end Hilbert16.Flags.Exponent
end
section -- module Hilbert16.Transfer.Layer.Divide
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
variable {p : P} {M N : ℝ} {f g : Space P → ℂ} {a b : ℂ}
open Metric
public def cross (f : Space P → ℂ) (u : P × ℂ) := avg f (u.1,1,u.2)
public def divided (f : Space P → ℂ) := ODE.mean clock 1 (ODE.slope (cross f))
lemma shrink {b : ℂ} (hb : ‖b‖ < 2) (t : Time) : ‖b*clock t‖ < 2 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Slow.norm_time _)).trans_lt hb
namespace Fibre
variable (h : Fibre p M f)
include h
lemma center : avg f (p,0,0) = f (p,0,0) := by
  have hz := Good.unit (a := 0) (b := 0) (by norm_num) (by norm_num)
  have he : read f (p,0,0) = ContinuousMap.const Time (f (p,0,0)) :=
    read_congr (h.spin hz) _ (fun _ => by simp [rotate_apply])
  simp [avg,mean,he,integral_const]
lemma cross_zero : cross f (p,0) = f (p,0,0) := by
  have hi : ∀ᶠ t : ℝ in atTop, avg f (p,↑(Real.exp (-t)),0) = avg f (p,1,0) := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hu (u : Time) : Good (1*Complex.exp (-(t:ℂ)*u)) (0*Complex.exp ((t:ℂ)*u)) := by
      rw [one_mul,zero_mul]
      exact .unit (Slow.phase_le (q := (t:ℂ)) ht u) (by norm_num)
    simpa [flow,right,Complex.ofReal_exp] using h.invariant hu right
  have ht : Tendsto (fun t : ℝ => (↑(Real.exp (-t)):ℂ)) atTop (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have hc := (h.average.hol (Good.unit (a := 0) (b := 0) (by norm_num) (by norm_num))).continuousAt
  have hv := hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds (ht.prodMk_nhds tendsto_const_nhds))
  rw [← h.center]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hi.mono fun _ h => h.symm)) hv
lemma section_hol (hb : ‖b‖ < 2) : AnalyticAt ℂ (cross f) (p,b) :=
  (h.average.hol (.one hb)).comp_of_eq (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
lemma divided_hol (hb : ‖b‖ < 2) : AnalyticAt ℂ (divided f) (p,b) :=
  ODE.mean_hol fun t => slope_hol (h.section_hol (shrink hb t))
lemma divided_eq (hb : ‖b‖ < 2) : b*divided f (p,b) = cross f (p,b)-f (p,0,0) := by
  let F := cross f
  let u := ODE.pull clock (ODE.slope F) (p,b)
  have hd (t : Time) : HasDerivAt (fun s : ℝ => F (p,b*s)) ((b • u) t) (t:ℝ) := by
    have hu := (slope_deriv (h.section_hol (shrink hb t))).comp_of_eq (t:ℝ) ((ofReal_deriv t).const_mul b) rfl
    refine hu.congr_deriv ?_
    simp only [ContinuousMap.smul_apply,u,F,pull_eq (fun t => slope_hol (h.section_hol (shrink hb t))),
      smul_eq_mul,mul_one,mul_comm]
  have ht := integral_FTC hd
  simpa [u,F,divided,ODE.mean,h.cross_zero,smul_eq_mul] using ht
lemma slope_cross (hb : ‖b‖ ≤ 1) : ‖ODE.slope (cross f) (p,b)‖ ≤ 2*M := by
  have he : ‖b‖ < 2 := by linarith
  rw [← (slope_deriv (h.section_hol he)).deriv,show 2*M=M/(1/2) by ring]
  refine Slow.cauchy (by norm_num) fun t ht => ?_
  change dist t b ≤ 1/2 at ht
  rw [dist_eq_norm] at ht
  have ht' : ‖t‖ < 2 := by linarith [norm_sub_norm_le t b]
  exact ⟨(slope_deriv (h.section_hol ht')).differentiableAt,h.average.bound (.one ht')⟩
lemma divided_bound (hb : ‖b‖ < 2) : ‖divided f (p,b)‖ ≤ 2*M := by
  by_cases hs : ‖b‖ ≤ 1
  · refine ODE.mean_bound (fun t => slope_hol (h.section_hol (shrink hb t))) fun t => ?_
    rw [ContinuousMap.one_apply,one_mul]
    apply h.slope_cross
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Slow.norm_time _)).trans hs
  refine (le_mul_of_one_le_left (norm_nonneg _) (le_of_not_ge hs)).trans ?_
  rw [← norm_mul,h.divided_eq hb]
  have he := h.bound (Good.unit (a := 0) (b := 0) (by norm_num) (by norm_num))
  exact (norm_sub_le _ _).trans ((add_le_add (h.average.bound (.one hb)) he).trans_eq (by ring))
lemma divided_sub (k : Fibre p N g) (hb : ‖b‖ < 2) :
    divided (f-g) (p,b) = divided f (p,b)-divided g (p,b) := by
  have he (z : ℂ) (hz : ‖z‖ < 2) (hne : z ≠ 0) :
      divided (f-g) (p,z) = divided f (p,z)-divided g (p,z) := by
    apply mul_left_cancel₀ hne
    rw [mul_sub,(h.sub k).divided_eq hz,h.divided_eq hz,k.divided_eq hz,Pi.sub_apply,
      show cross (f-g) (p,z)=cross f (p,z)-cross g (p,z) from mean_sub (h.spin (.one hz)) (k.spin (.one hz))]
    ring
  rcases ne_or_eq b 0 with hv|rfl
  · exact he b hb hv
  have hf := (slope_deriv ((h.sub k).divided_hol hb)).continuousAt
  have hg := (slope_deriv (h.divided_hol hb)).continuousAt.sub (slope_deriv (k.divided_hol hb)).continuousAt
  apply tendsto_nhds_unique (l := 𝓝[≠] (0:ℂ)) (hf.tendsto.mono_left nhdsWithin_le_nhds)
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [(continuous_norm.continuousAt.eventually_lt continuousAt_const hb).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hn using (he z hz hn).symm
end Fibre
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Divide
section -- module Hilbert16.Transfer.Layer.Region
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
open Slow (tube)
open AnalyticSeries (Bounded)
public abbrev Phase (P : Type) := Space (P × ℂ)
public def box (U : Set P) (r : ℝ) := {w : Phase P | w.1.1 ∈ U ∧ w.1.2 ∈ tube r ∧ Good w.2.1 w.2.2}
lemma good_open : IsOpen {w : ℂ × ℂ | Good w.1 w.2} := by
  have he : {w : ℂ × ℂ | Good w.1 w.2} =
      {w | ‖w.1‖ < 2} ∩ ({w | ‖w.2‖ < 2} ∩ {w | ‖w.1*w.2‖ < 2}) := by
    ext w; exact ⟨fun h => ⟨h.lhs,h.rhs,h.both⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  rw [he]
  exact (isOpen_lt continuous_fst.norm continuous_const).inter
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt (continuous_fst.mul continuous_snd).norm continuous_const))
omit [NormedSpace ℂ P] in
lemma box_open {U : Set P} (ho : IsOpen U) (r) : IsOpen (box U r) :=
  (ho.preimage (continuous_fst.comp continuous_fst)).inter
    (((Slow.tube_open r).preimage (continuous_snd.comp continuous_fst)).inter (good_open.preimage continuous_snd))
public def speed (f : Phase P → ℂ) (w : Phase P) := fderiv ℂ f w ((0,1),0)
public def slice (f : Phase P → ℂ) (w : (P × ℂ) × ℂ) := divided f ((w.1.1,w.2),w.1.2)
public def drift (f : Phase P → ℂ) := ODE.line (slice f)
public def room (p : P) (r M : ℝ) (f : Phase P → ℂ) := ∀ ⦃s⦄, s ∈ tube r → Fibre (p,s) M f
variable {p : P} {M N r : ℝ} {f g : Phase P → ℂ} {s a b : ℂ}
lemma speed_hol {w : Phase P} (h : AnalyticAt ℂ f w) : AnalyticAt ℂ (speed f) w :=
  ((ContinuousLinearMap.apply ℂ ℂ (((0,1),0):Phase P)).analyticAt _).comp h.fderiv
lemma speed_deriv (h : AnalyticAt ℂ f ((p,s),a,b)) :
    HasDerivAt (fun t => f ((p,t),a,b)) (speed f ((p,s),a,b)) s :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt s
    (((hasDerivAt_const s p).prodMk (hasDerivAt_id' s)).prodMk (hasDerivAt_const s (a,b)))
lemma speed_sub {w : Phase P} (h : AnalyticAt ℂ f w) (k : AnalyticAt ℂ g w) :
    speed (f-g) w = speed f w-speed g w := by
  simp [speed,fderiv_sub h.differentiableAt k.differentiableAt]
lemma avg_speed (h : Fibre (p,s) M f) (ht : Good a b) :
    speed (avg f) ((p,s),a,b) = avg (speed f) ((p,s),a,b) := by
  have he : read (speed f) ((p,s),a,b) = fderiv ℂ (read f) ((p,s),a,b) ((0,1),0) := by
    refine read_congr (fun t => speed_hol (h.spin ht t)) _ (fun t => ?_)
    rw [read_deriv (h.spin ht)]
    simp [speed,rotate_apply]
    rfl
  rw [speed,avg,mean_deriv (h.spin ht),avg,mean,he]
lemma room_box {U : Set P} : (∀ p ∈ U, room p r M f) ↔ Bounded (box U r) M f := by
  constructor
  · intro h
    exact ⟨fun _ ht => (h _ ht.1 ht.2.1).hol ht.2.2,fun _ ht => (h _ ht.1 ht.2.1).bound ht.2.2⟩
  exact fun h _ hp _ hs => ⟨fun ht => h.hol _ ⟨hp,hs,ht⟩,fun ht => h.norm _ ⟨hp,hs,ht⟩⟩
namespace room
variable (h : room p r M f)
include h
lemma widen (hm : M ≤ N) : room p r N f :=
  fun _ hs => ⟨(h hs).hol,fun ht => ((h hs).bound ht).trans hm⟩
lemma restrict {d : ℝ} (hd : d ≤ r) : room p d M f := fun _ hs => h (Slow.tube_mono hd hs)
lemma sub (k : room p r N g) : room p r (M+N) (f-g) := fun _ hs => (h hs).sub (k hs)
lemma nonneg (hr : 0 < r) : 0 ≤ M := (h (Slow.tube_zero hr)).nonneg
lemma speeds {c d : ℝ} (hd : 0 < d) (he : c+d ≤ r) : room p c (M/d) (speed f) := by
  intro s hs
  have hv := h (Slow.tube_mono (by linarith) hs)
  refine ⟨fun ht => speed_hol (hv.hol ht),fun ht => ?_⟩
  rw [← (speed_deriv (hv.hol ht)).deriv]
  exact Slow.cauchy hd fun _ hz => ⟨(speed_deriv ((h (Slow.tube_loss he hs hz)).hol ht)).differentiableAt,
    (h (Slow.tube_loss he hs hz)).bound ht⟩
lemma slice_hol (hs : s ∈ tube r) (hb : ‖b‖ < 2) : AnalyticAt ℂ (slice f) ((p,b),s) :=
  ((h hs).divided_hol hb).comp_of_eq
    (((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod (analyticAt_snd.comp analyticAt_fst)) rfl
lemma drift_hol (hs : s ∈ tube r) (hb : ‖b‖ < 2) : AnalyticAt ℂ (drift f) ((p,b),s) :=
  line_hol (fun t => h.slice_hol (Slow.tube_mul_time hs t) hb)
lemma drift_deriv (hs : s ∈ tube r) (hb : ‖b‖ < 2) :
    HasDerivAt (fun s => drift f ((p,b),s)) (divided f ((p,s),b)) s :=
  line_deriv (fun t => h.slice_hol (Slow.tube_mul_time hs t) hb)
lemma drift_bound (hr : r ≤ 1) (hs : s ∈ tube r) (hb : ‖b‖ < 2) : ‖drift f ((p,b),s)‖ ≤ 4*M := by
  have he := line_bound (fun t => h.slice_hol (Slow.tube_mul_time hs t) hb)
    (fun t => (h (Slow.tube_mul_time hs t)).divided_bound hb)
  exact he.trans ((mul_le_mul_of_nonneg_right (Slow.tube_bound hr hs) (mul_nonneg (by norm_num) (h hs).nonneg)).trans_eq (by ring))
lemma drift_sub (k : room p r N g) (hs : s ∈ tube r) (hb : ‖b‖ < 2) :
    drift (f-g) ((p,b),s) = drift f ((p,b),s)-drift g ((p,b),s) := by
  have he : pull clock (slice (f-g)) ((p,b),s) = pull clock (slice f) ((p,b),s)-pull clock (slice g) ((p,b),s) := by
    refine ContinuousMap.ext fun t => ?_
    rw [ContinuousMap.sub_apply,pull_eq (fun t => (h.sub k).slice_hol (Slow.tube_mul_time hs t) hb),
      pull_eq (fun t => h.slice_hol (Slow.tube_mul_time hs t) hb),pull_eq (fun t => k.slice_hol (Slow.tube_mul_time hs t) hb)]
    exact (h (Slow.tube_mul_time hs t)).divided_sub (k (Slow.tube_mul_time hs t)) hb
  simp [drift,line,ODE.mean,he,mul_sub]
end room
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Region
section -- module Hilbert16.Transfer.Layer.Law
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
open Slow (tube)
variable {p : P} {M N r : ℝ} {f g : Phase P → ℂ} {s a b : ℂ}
public structure Law (P : Type) where
  input : P → ℂ
  step : P → ℂ
  vel : P → ℂ
  field : Phase P × ℂ → ℂ
  width : ℝ
  radius : ℝ
  wpos : 0 < width
  wle : width ≤ 1
  rpos : 0 < radius
namespace Law
variable {L : Law P}
public structure Valid (L : Law P) (p : P) : Prop where
  initial : AnalyticAt ℂ L.input p
  analytic : AnalyticAt ℂ L.step p
  current : AnalyticAt ℂ L.vel p
  small : ‖L.input p‖ ≤ L.radius/4
  vmax : ‖L.vel p‖ ≤ 2
  hol : ∀ {s a b z}, s ∈ tube L.width → Good a b → ‖z‖ ≤ L.radius →
    AnalyticAt ℂ L.field (((p,s),a,b),z)
  bound : ∀ {s a b z}, s ∈ tube L.width → Good a b → ‖z‖ ≤ L.radius →
    ‖L.field (((p,s),a,b),z)‖ ≤ L.radius/200
  origin : ∀ {s z}, s ∈ tube L.width → ‖z‖ ≤ L.radius → L.field (((p,s),0,0),z) = 0
  lip : ∀ {s a b z w}, s ∈ tube L.width → Good a b → ‖z‖ ≤ L.radius → ‖w‖ ≤ L.radius →
    ‖L.field (((p,s),a,b),z)-L.field (((p,s),a,b),w)‖ ≤ ‖z-w‖/200
public def feed (L : Law P) (f : Phase P → ℂ) (x : Phase P) := L.field (x,f x)
public def forcing (L : Law P) (f : Phase P → ℂ) (x : Phase P) := L.step x.1.1 * speed f x
public def resonant (L : Law P) (f g : Phase P → ℂ) (x : Phase P) :=
  L.input x.1.1 - solve g ((x.1.1,0),1,x.2.1*x.2.2) + L.vel x.1.1 * drift f ((x.1.1,x.2.1*x.2.2),x.1.2)
public def lift (L : Law P) (f g : Phase P → ℂ) := solve g + L.resonant f g
public def picard (L : Law P) (U f : Phase P → ℂ) := L.lift (L.feed f) (L.feed f-U)
public def next (L : Law P) (U : Phase P → ℂ) := AnalyticSeries.solution (L.picard U)
lemma lift_initial : L.lift f g ((p,0),1,b) = L.input p := by
  simp [lift,resonant,drift,line]
variable (h : L.Valid p) (hr : r ≤ L.width)
include h hr
lemma feed_good (hf : room p r L.radius f) : room p r (L.radius/200) (L.feed f) := by
  intro s hs
  have ht := Slow.tube_mono hr hs
  exact ⟨fun hu => (h.hol ht hu ((hf hs).bound hu)).comp_of_eq (analyticAt_id.prod ((hf hs).hol hu)) rfl,
    fun hu => h.bound ht hu ((hf hs).bound hu)⟩
lemma feed_diff (hf : room p r L.radius f) (hg : room p r L.radius g) (he : room p r M (f-g)) :
    room p r (M/200) (L.feed f-L.feed g) := fun _ hs =>
  ⟨((feed_good h hr hf).sub (feed_good h hr hg) hs).hol,fun hu =>
    (h.lip (Slow.tube_mono hr hs) hu ((hf hs).bound hu) ((hg hs).bound hu)).trans
    (div_le_div_of_nonneg_right ((he hs).bound hu) (by norm_num))⟩
lemma feed_zero (hf : room p r L.radius f) (hs : s ∈ tube r) : L.feed f ((p,s),0,0) = 0 :=
  h.origin (Slow.tube_mono hr hs) ((hf hs).bound (Good.unit (by norm_num) (by norm_num)))
variable (hp : 0 < r) (hf : room p r M f) (hg : room p r N g)
include hp hf hg
lemma resonant_good : room p r (L.radius/4+16*N+8*M) (L.resonant f g) := by
  intro s hs
  have hi := hg (Slow.tube_zero hp)
  constructor
  · intro a b ht
    have he : AnalyticAt ℂ (fun x : Phase P => x.1.1) ((p,s),a,b) := analyticAt_fst.comp analyticAt_fst
    have hv : AnalyticAt ℂ (fun x : Phase P => x.2.1*x.2.2) ((p,s),a,b) :=
      (analyticAt_fst.comp analyticAt_snd).mul (analyticAt_snd.comp analyticAt_snd)
    exact ((h.initial.comp_of_eq he rfl).sub ((hi.inverse.hol ht.base).comp_of_eq
      ((he.prod analyticAt_const).prod (analyticAt_const.prod hv)) rfl)).add
      ((h.current.comp_of_eq he rfl).mul ((hf.drift_hol hs ht.both).comp_of_eq
        ((he.prod hv).prod (analyticAt_snd.comp analyticAt_fst)) rfl))
  intro a b ht
  unfold resonant
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h.small (hi.inverse.bound ht.base))) ?_)
  rw [norm_mul]
  exact (mul_le_mul h.vmax (hf.drift_bound (hr.trans L.wle) hs ht.both) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
lemma lift_good : room p r (L.radius/4+32*N+8*M) (L.lift f g) := by
  intro s hs
  have hi := resonant_good h hr hp hf hg hs
  exact ⟨fun ht => ((hg hs).inverse.hol ht).add (hi.hol ht),
    fun ht => (norm_add_le _ _).trans ((add_le_add ((hg hs).inverse.bound ht) (hi.bound ht)).trans_eq (by ring))⟩
theorem lift_diff {f' g' : Phase P → ℂ} {M' N' d e : ℝ}
    (hf' : room p r M' f') (hg' : room p r N' g') (hu : room p r d (f-f')) (hv : room p r e (g-g')) :
    room p r (32*e+8*d) (L.lift f g - L.lift f' g') := by
  intro s hs
  refine ⟨((lift_good h hr hp hf hg).sub (lift_good h hr hp hf' hg') hs).hol,?_⟩
  intro a b ht
  have hz := Slow.tube_zero hp
  have he : (L.lift f g - L.lift f' g') ((p,s),a,b) =
      (solve (g-g') ((p,s),a,b)-solve (g-g') ((p,0),1,a*b)) + L.vel p*drift (f-f') ((p,a*b),s) := by
    rw [(hg hs).solve_sub (hg' hs) ht,(hg hz).solve_sub (hg' hz) ht.base,hf.drift_sub hf' hs ht.both]
    simp only [lift,resonant,Pi.add_apply,Pi.sub_apply]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_sub_le _ _).trans ((add_le_add ((hv hs).inverse.bound ht) ((hv hz).inverse.bound ht.base)).trans_eq (by ring))
  rw [norm_mul]
  exact (mul_le_mul h.vmax (hu.drift_bound (hr.trans L.wle) hs ht.both) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
end Law
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Law
section -- module Hilbert16.Transfer.Layer.Picard
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
open Slow (tube)
variable {p : P} {M N r : ℝ} {f g : Phase P → ℂ} {s a b : ℂ}
open AnalyticSeries
lemma room.zero (hM : 0 ≤ M) : room p r M 0 := fun _ _ =>
  ⟨fun _ => analyticAt_const,fun _ => by simpa using hM⟩
namespace Law
variable {L : Law P}
variable {U V : Phase P → ℂ}
section Step
variable (h : L.Valid p) (hr : r ≤ L.width) (hp : 0 < r) (hu : room p r (L.radius/200) U)
  (hf : room p r L.radius f)
include h hr hp hu hf
lemma picard_bound : room p r (3*L.radius/4) (L.picard U f) := by
  have hv := feed_good h hr hf
  exact (lift_good h hr hp hv (hv.sub hu)).widen (by linarith [L.rpos])
lemma picard_diff (hv : room p r (L.radius/200) V) (hg : room p r L.radius g)
    (hd : room p r M (f-g)) (he : room p r N (U-V)) :
    room p r (M/2+32*N) (L.picard U f-L.picard V g) := by
  have ha := feed_good h hr hf
  have hb := feed_good h hr hg
  have ht := feed_diff h hr hf hg hd
  have hh := ht.sub he
  rw [sub_sub_sub_comm] at hh
  exact (lift_diff h hr hp ha (ha.sub hu) hb (hb.sub hv) ht hh).widen (by linarith [hd.nonneg hp])
end Step
public structure Region (L : Law P) (A : Set P) (r : ℝ) : Prop where
  pos : 0 < r
  le : r ≤ L.width
  openA : IsOpen A
  good : ∀ p ∈ A, L.Valid p
namespace Region
variable {A : Set P} (H : L.Region A r) (hU : ∀ p ∈ A, room p r (L.radius/200) U)
include H hU
lemma contracts : Contract (L.picard U) (box A r) L.radius := by
  refine ⟨box_open H.openA r,L.rpos.le,?_,?_⟩
  · intro f hf
    exact room_box.mp (fun p hp => (picard_bound (H.good _ hp) H.le H.pos (hU p hp)
      (room_box.mpr hf p hp)).widen (by linarith [L.rpos]))
  intro f g M hf hg _ hd
  apply room_box.mp
  intro p hp
  have hv : room p r 0 (U-U) := by rw [sub_self]; exact room.zero le_rfl
  simpa using picard_diff (H.good _ hp) H.le H.pos (hU p hp) (room_box.mpr hf p hp)
    (hU p hp) (room_box.mpr hg p hp) (room_box.mpr hd p hp) hv
lemma next_bound (hp : p ∈ A) : room p r L.radius (L.next U) :=
  room_box.mpr (H.contracts hU).good p hp
lemma next_fixed (hp : p ∈ A) (hs : s ∈ tube r) (ht : Good a b) :
    L.next U ((p,s),a,b) = L.picard U (L.next U) ((p,s),a,b) :=
  ((H.contracts hU).fixed ⟨hp,hs,ht⟩).symm
lemma next_small (hp : p ∈ A) : room p r (3*L.radius/4) (L.next U) := by
  have hf := H.next_bound hU hp
  have ht := picard_bound (H.good _ hp) H.le H.pos (hU p hp) hf
  exact fun _ hs => ⟨(hf hs).hol,fun hv => by rw [H.next_fixed hU hp hs hv]; exact (ht hs).bound hv⟩
theorem next_diff (hV : ∀ p ∈ A, room p r (L.radius/200) V)
    (hp : p ∈ A) (he : room p r N (U-V)) :
    room p r (64*N) (L.next U-L.next V) := by
  have hu := H.contracts hU
  have hv := H.contracts hV
  have hi (j : ℕ) : room p r (64*N) (iterate (L.picard U) j-iterate (L.picard V) j) := by
    induction j with
    | zero =>
      rw [iterate,iterate,sub_self]
      exact room.zero (mul_nonneg (by norm_num) (he.nonneg H.pos))
    | succ j ih =>
      exact (picard_diff (H.good _ hp) H.le H.pos (hU p hp) (room_box.mpr (hu.bound j) p hp)
        (hV p hp) (room_box.mpr (hv.bound j) p hp) ih he).widen (by linarith)
  intro s hs
  refine ⟨((H.next_bound hU hp).sub (H.next_bound hV hp) hs).hol,?_⟩
  intro a b ht
  have hx : ((p,s),a,b) ∈ box A r := ⟨hp,hs,ht⟩
  exact le_of_tendsto ((hu.limit hx).sub (hv.limit hx)).norm (.of_forall (fun j => (hi j hs).bound ht))
end Region
end Law
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Picard
section -- module Hilbert16.Transfer.Layer.Equation
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
open Slow (tube)
variable {p : P} {M N r : ℝ} {f g : Phase P → ℂ} {s a b : ℂ}
namespace Law
variable {L : Law P}
variable {U : Phase P → ℂ}
lemma resonant_flow (q t : ℂ) :
    L.resonant f g (flow q ((p,s),a,b) t) = L.resonant f g ((p,s),a,b) := by
  have he : (a*Complex.exp (-q*t))*(b*Complex.exp (q*t)) = a*b := by
    rw [mul_mul_mul_comm,← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero,mul_one]
  simp only [resonant,flow,he]
section Lift
variable (h : L.Valid p) (hr : r ≤ L.width) (hp : 0 < r) (hf : room p r M f) (hg : room p r N g)
  (hs : s ∈ tube r) (ht : Good a b)
include h hr hp hf hg hs ht
lemma resonant_lie : lie (L.resonant f g) ((p,s),a,b) = 0 := by
  have hv := (resonant_good h hr hp hf hg hs).hol ht
  have hd := along (q := 1) (x := ((p,s),a,b)) (t := 0) (f := L.resonant f g) (by simpa using hv)
  simp only [resonant_flow,Complex.ofReal_zero,flow_zero,one_mul] at hd
  exact hd.unique (hasDerivAt_const _ _)
lemma lift_lie : lie (L.lift f g) ((p,s),a,b) = g ((p,s),a,b) - avg g ((p,s),a,b) := by
  have ha := ((hg hs).inverse.hol ht).differentiableAt
  have hb := ((resonant_good h hr hp hf hg hs).hol ht).differentiableAt
  rw [lie,lift,fderiv_add ha hb,add_apply,← lie,← lie,(hg hs).solve_lie ht,resonant_lie h hr hp hf hg hs ht,add_zero]
lemma lift_avg : avg (L.lift f g) ((p,s),a,b) = L.resonant f g ((p,s),a,b) := by
  have hi := hg hs
  have he : read (L.lift f g) ((p,s),a,b) =
      read (solve g) ((p,s),a,b) + ContinuousMap.const Time (L.resonant f g ((p,s),a,b)) := by
    refine read_congr ((lift_good h hr hp hf hg hs).spin ht) _ fun t => ?_
    rw [ContinuousMap.add_apply,ContinuousMap.const_apply,read_eq (hi.inverse.spin ht),lift,Pi.add_apply,
      ← flow_rotate,resonant_flow]
  have hv := hi.solve_avg ht
  simp only [avg,mean,one_mul] at hv ⊢
  rw [he,map_add,hv,integral_const,zero_add]
end Lift
namespace Region
variable {A : Set P} (H : L.Region A r) (hU : ∀ p ∈ A, room p r (L.radius/200) U)
  (hp : p ∈ A) (hs : s ∈ tube r) (ht : Good a b)
include H hU hp
lemma next_initial (hb : ‖b‖ < 2) : L.next U ((p,0),1,b) = L.input p := by
  rw [H.next_fixed hU hp (Slow.tube_zero H.pos) (.one hb),picard,lift_initial]
include hs ht
lemma next_lie : lie (L.next U) ((p,s),a,b) = L.feed (L.next U) ((p,s),a,b) - U ((p,s),a,b) -
    (avg (L.feed (L.next U)) ((p,s),a,b) - avg U ((p,s),a,b)) := by
  have hv := H.good _ hp
  have hf := feed_good hv H.le (H.next_bound hU hp)
  have hg := hU p hp
  have he : L.next U =ᶠ[𝓝 ((p,s),a,b)] L.picard U (L.next U) :=
    ((box_open H.openA r).eventually_mem ⟨hp,hs,ht⟩).mono fun w hw => H.next_fixed hU hw.1 hw.2.1 hw.2.2
  rw [lie,he.fderiv_eq,← lie,picard,lift_lie hv H.le H.pos hf (hf.sub hg) hs ht]
  rw [avg,mean_sub ((hf hs).spin ht) ((hg hs).spin ht)]
  rfl
lemma next_avg : avg (L.next U) ((p,s),a,b) = L.resonant (L.feed (L.next U)) (L.feed (L.next U)-U) ((p,s),a,b) := by
  have hv := H.good _ hp
  have hh := H.next_bound hU hp
  have hf := feed_good hv H.le hh
  have hg := hU p hp
  have he : read (L.next U) ((p,s),a,b) = read (L.picard U (L.next U)) ((p,s),a,b) := by
    refine read_congr ((hh hs).spin ht) _ fun t => ?_
    rw [read_eq ((picard_bound hv H.le H.pos hg hh hs).spin ht)]
    exact H.next_fixed hU hp hs (ht.rotate t)
  rw [avg,mean,he]
  exact lift_avg hv H.le H.pos hf (hf.sub hg) hs ht
theorem next_speed : avg (speed (L.next U)) ((p,s),a,b) = L.vel p*divided (L.feed (L.next U)) ((p,s),a*b) := by
  have hf := H.next_bound hU hp
  have hg := feed_good (H.good p hp) H.le hf
  rw [← avg_speed (hf hs) ht]
  have he : (fun s => avg (L.next U) ((p,s),a,b)) =ᶠ[𝓝 s]
      (fun s => L.resonant (L.feed (L.next U)) (L.feed (L.next U)-U) ((p,s),a,b)) :=
    ((Slow.tube_open r).eventually_mem hs).mono fun _ hx => H.next_avg hU hp hx ht
  have hd := ((hg.drift_deriv hs ht.both).const_mul (L.vel p)).const_add
    (L.input p-solve (L.feed (L.next U)-U) ((p,0),1,a*b))
  exact (speed_deriv ((hf hs).average.hol ht)).unique (hd.congr_of_eventuallyEq he)
end Region
end Law
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Equation
section -- module Hilbert16.Transfer.Layer.Series
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
open Slow (tube)
variable {p : P} {M N r : ℝ} {f g : Phase P → ℂ} {s a b : ℂ}
namespace Law
variable {L : Law P}
public def stage (L : Law P) : ℕ → Phase P → ℂ
  | 0 => 0
  | j+1 => L.next (L.forcing (L.stage j))
public def profile (L : Law P) (j : ℕ) := L.stage (j+1)
public def ratio (L : Law P) (p : P) (d : ℝ) := 64*‖L.step p‖/d
public structure Budget (L : Law P) (A : Set P) (d : ℝ) : Prop where
  pos : 0 < d
  openA : IsOpen A
  good : ∀ p ∈ A, L.Valid p
  small : ∀ p ∈ A, 200*‖L.step p‖ ≤ d
lemma forcing_good (h : L.Valid p) {d : ℝ} (hd : 0 < d) (hf : room p (r+d) M f) :
    room p r (‖L.step p‖*(M/d)) (L.forcing f) := by
  have hi := hf.speeds hd le_rfl
  intro s hs
  refine ⟨fun ht => ((h.analytic.comp_of_eq (analyticAt_fst.comp analyticAt_fst) rfl).mul ((hi hs).hol ht)),
    fun ht => ?_⟩
  rw [forcing,norm_mul]
  exact mul_le_mul_of_nonneg_left ((hi hs).bound ht) (norm_nonneg _)
lemma forcing_diff (h : L.Valid p) {d : ℝ} (hd : 0 < d) (hf : room p (r+d) M f) (hg : room p (r+d) M g)
    (hu : room p (r+d) N (f-g)) : room p r (‖L.step p‖*(N/d)) (L.forcing f-L.forcing g) := by
  intro s hs
  refine ⟨((forcing_good h hd hf).sub (forcing_good h hd hg) hs).hol,fun ht => ?_⟩
  have hs' := Slow.tube_mono (le_add_of_nonneg_right hd.le) hs
  rw [Pi.sub_apply,forcing,forcing,← mul_sub,← speed_sub ((hf hs').hol ht) ((hg hs').hol ht)]
  exact (forcing_good h hd hu hs).bound ht
namespace Budget
variable {A : Set P} {d : ℝ} (H : L.Budget A d)
include H
lemma region (hr : 0 < r) (hw : r ≤ L.width) : L.Region A r := ⟨hr,hw,H.openA,H.good⟩
lemma forcing (hp : p ∈ A) (hf : room p (r+d) L.radius f) :
    room p r (L.radius/200) (L.forcing f) := by
  apply (forcing_good (H.good _ hp) H.pos hf).widen
  rw [← mul_div_assoc,div_le_div_iff₀ H.pos (by norm_num)]
  nlinarith only [mul_le_mul_of_nonneg_right (H.small _ hp) L.rpos.le]
theorem stages (j : ℕ) (hr : 0 < r) (he : r+(j:ℝ)*d ≤ L.width) :
    ∀ p ∈ A, room p r L.radius (L.stage j) := by
  induction j generalizing r with
  | zero => exact fun _ _ => room.zero L.rpos.le
  | succ j ih =>
    have hd := H.pos
    have hw : r+d+(j:ℝ)*d ≤ L.width := by push_cast at he; linarith
    have hi := ih (add_pos hr hd) hw
    exact fun _ hp => (H.region hr ((le_add_of_nonneg_right (by positivity)).trans he)).next_bound
      (fun p hp => H.forcing hp (hi p hp)) hp
lemma allowed (j : ℕ) (hr : 0 < r) (he : r+((j:ℝ)+1)*d ≤ L.width) :
    ∀ p ∈ A, room p r (L.radius/200) (L.forcing (L.stage j)) :=
  fun _ hp => H.forcing hp (H.stages j (add_pos hr H.pos) (by linarith) _ hp)
theorem diff (j : ℕ) (hr : 0 < r) (he : r+((j:ℝ)+1)*d ≤ L.width) (hp : p ∈ A) :
    room p r (L.ratio p d^j*L.radius) (L.stage (j+1)-L.stage j) := by
  induction j generalizing r with
  | zero =>
    rw [show L.stage 0 = 0 from rfl,sub_zero,pow_zero,one_mul]
    exact H.stages 1 hr (by simpa using he) p hp
  | succ j ih =>
    have hd := H.pos
    have h' := add_pos hr hd
    have he' : r+d+((j:ℝ)+1)*d ≤ L.width := by push_cast at he; linarith
    have hf := H.stages (j+1) h' (by simpa using he') p hp
    have hg := H.stages j h' (by linarith) p hp
    have hs := H.region hr ((le_add_of_nonneg_right (by positivity)).trans he)
    have he'' := hs.next_diff (H.allowed (j+1) hr he) (H.allowed j hr (by linarith)) hp
      (forcing_diff (H.good _ hp) hd hf hg (ih h' he'))
    rw [show 64*(‖L.step p‖*(L.ratio p d^j*L.radius/d))=L.ratio p d^(j+1)*L.radius by
      rw [pow_succ]; unfold ratio; ring] at he''
    exact he''
end Budget
end Law
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Series
section -- module Hilbert16.Transfer.Layer.Order
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
open Slow (tube)
variable {p : P} {M N r : ℝ} {f g : Phase P → ℂ} {s a b : ℂ}
namespace Law
variable {L : Law P}
public def cost (L : Law P) := 1600/L.width
public def scale (L : Law P) (j : ℕ) (p : P) := L.cost*((j:ℝ)+1)*‖L.step p‖
omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma cost_pos (L : Law P) : 0 < L.cost := div_pos (by norm_num) L.wpos
omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma scale_nonneg (L : Law P) (j : ℕ) (p : P) : 0 ≤ L.scale j p := by
  have := L.cost_pos
  unfold scale
  positivity
public structure Order (L : Law P) (p : P) (j : ℕ) : Prop where
  valid : L.Valid p
  core : ∃ A, p ∈ A ∧ L.Region A (L.width/2) ∧
    ∀ p ∈ A, room p (L.width/2) (L.radius/200) (L.forcing (L.stage j))
  first : room p (L.width/2) L.radius (L.stage j)
  diff : room p (L.width/2) (L.scale j p^j*L.radius) (L.profile j - L.stage j)
  next : room p (L.width/2) (L.scale j p^(j+1)*L.radius) (L.profile (j+1) - L.profile j)
theorem order (h : ∀ᶠ x in 𝓝 p, L.Valid x) {j : ℕ} (hk : L.scale j p ≤ 1) : L.Order p j := by
  have hv := h.self_of_nhds
  let d := L.width/(4*((j:ℝ)+1))
  have hw := L.wpos
  have hd : 0 < d := by unfold d; positivity
  have he : L.scale j p*d = 400*‖L.step p‖ := by unfold scale cost d; field_simp; ring
  have ha : 200*‖L.step p‖ < d := by linarith [mul_le_of_le_one_left hd.le hk]
  have heq : L.ratio p d ≤ L.scale j p := by
    rw [ratio,div_le_iff₀ hd,he]; linarith [norm_nonneg (L.step p)]
  have hr : 0 ≤ L.ratio p d := by unfold ratio; positivity
  have ht := (hv.analytic.continuousAt.norm.const_mul 200).eventually_lt continuousAt_const ha
  obtain ⟨A,hA,ho,hp⟩ := _root_.mem_nhds_iff.mp (h.and ht)
  have H : L.Budget A d := ⟨hd,ho,fun _ hu => (hA hu).1,fun _ hu => (hA hu).2.le⟩
  have hh := half_pos hw
  have ht' : ((j:ℝ)+1)*d = L.width/4 := by unfold d; field_simp
  have hi : L.width/2+((j:ℝ)+1)*d ≤ L.width := by linarith
  have hi' : L.width/2+(((j+1:ℕ):ℝ)+1)*d ≤ L.width := by
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hd.le]
  refine ⟨hv,⟨A,hp,H.region hh (half_le_self hw.le),H.allowed j hh hi⟩,H.stages j hh (by linarith) _ hp,?_,?_⟩
  · exact (H.diff j hh hi hp).widen (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr heq _) L.rpos.le)
  exact (H.diff (j+1) hh hi' hp).widen (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr heq _) L.rpos.le)
namespace Order
variable {j : ℕ} (h : L.Order p j)
include h
lemma small : room p (L.width/2) (3*L.radius/4) (L.profile j) := by
  obtain ⟨A,hp,H,hu⟩ := h.core
  exact H.next_small hu hp
lemma bound : room p (L.width/2) L.radius (L.profile j) :=
  h.small.widen (by linarith [L.rpos])
lemma initial (hb : ‖b‖ < 2) : L.profile j ((p,0),1,b) = L.input p := by
  obtain ⟨A,hp,H,hu⟩ := h.core
  exact H.next_initial hu hp hb
lemma lie_eq (hs : s ∈ tube (L.width/2)) (ht : Good a b) :
    lie (L.profile j) ((p,s),a,b) =
      L.feed (L.profile j) ((p,s),a,b) - avg (L.feed (L.profile j)) ((p,s),a,b) -
      L.step p*(speed (L.stage j) ((p,s),a,b) - avg (speed (L.stage j)) ((p,s),a,b)) := by
  obtain ⟨A,hp,H,hu⟩ := h.core
  have hi := H.next_lie hu hp hs ht
  have he : read (L.forcing (L.stage j)) ((p,s),a,b) = L.step p • read (speed (L.stage j)) ((p,s),a,b) := by
    refine read_congr ((hu _ hp hs).spin ht) _ fun t => ?_
    rw [ContinuousMap.smul_apply,read_eq (fun u => speed_hol ((h.first hs).spin ht u))]
    rfl
  have hv : avg (L.forcing (L.stage j)) ((p,s),a,b) = L.step p*avg (speed (L.stage j)) ((p,s),a,b) := by
    simp [avg,mean,he,smul_eq_mul]
  rw [hv] at hi
  change lie (L.profile j) _ = L.feed (L.profile j) _ - L.step p*speed (L.stage j) _ -
    (avg (L.feed (L.profile j)) _ - _) at hi
  rw [hi]
  ring
lemma drift_eq (hs : s ∈ tube (L.width/2)) (ht : Good a b) :
    avg (speed (L.profile j)) ((p,s),a,b) = L.vel p*divided (L.feed (L.profile j)) ((p,s),a*b) := by
  obtain ⟨A,hp,H,hu⟩ := h.core
  exact H.next_speed hu hp hs ht
end Order
end Law
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Order
section -- module Hilbert16.Transfer.Layer.Residual
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
open Slow (tube)
variable {p : P} {M N r : ℝ} {f g : Phase P → ℂ} {s a b : ℂ}
public def path (p : P) (q : ℂ) (t : ℂ) := flow q ((p,t),1,Complex.exp (-q)) t
omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma path_eq (p : P) (q t : ℂ) : path p q t = ((p,t),Complex.exp (-q*t),Complex.exp (-q*(1-t))) := by
  simp [path,flow,← Complex.exp_add,mul_sub]
omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma path_prod (p : P) (q t : ℂ) : (path p q t).2.1*(path p q t).2.2 = Complex.exp (-q) := by
  rw [path_eq,← Complex.exp_add]
  congr 1
  ring
variable {q : ℂ}
lemma layer_norm (q : ℂ) (t : ℝ) : ‖Complex.exp (-q*(t:ℂ))‖ = Real.exp (-q.re*t) := by
  simp [Complex.norm_exp,Complex.mul_re]
omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma path_unit (hq : 0 ≤ q.re) (t : Time) : ‖(path p q t).2.1‖ ≤ 1 ∧ ‖(path p q t).2.2‖ ≤ 1 := by
  rw [path_eq,show (1:ℂ)-(t:ℝ) = ↑(1-(t:ℝ)) by push_cast; rfl,layer_norm,layer_norm]
  simp only [Real.exp_le_one_iff]
  exact ⟨mul_nonpos_of_nonpos_of_nonneg (by linarith) t.2.1,
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr t.2.2)⟩
omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma path_good (hq : 0 ≤ q.re) (t : Time) : Good (path p q t).2.1 (path p q t).2.2 :=
  .unit (path_unit hq t).1 (path_unit hq t).2
lemma path_deriv {t : ℝ} (hf : AnalyticAt ℂ f (path p q t)) :
    HasDerivAt (fun t : ℝ => f (path p q t)) (speed f (path p q t)+q*lie f (path p q t)) t := by
  have hv : HasDerivAt (path p q) (((0,1),0)+q • dir (path p q t)) (t:ℂ) := by
    refine (((hasDerivAt_const (t:ℂ) p).prodMk (hasDerivAt_id' (t:ℂ))).prodMk
      (((((hasDerivAt_id' (t:ℂ)).const_mul (-q)).cexp).const_mul 1).prodMk
      ((((hasDerivAt_id' (t:ℂ)).const_mul q).cexp).const_mul (Complex.exp (-q))))).congr_deriv ?_
    simp [dir,path,flow,mul_comm,mul_assoc]
  have hd := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt (t:ℂ) hv
  exact (hd.comp_of_eq t (ofReal_deriv t) rfl).congr_deriv (by simp [speed,lie])
namespace Law
variable {L : Law P}
namespace Order
variable {j : ℕ} (h : L.Order p j) (hq : 0 ≤ q.re) (hv : L.vel p = q*Complex.exp (-q))
include h hq hv
lemma drift_path (t : Time) :
    avg (speed (L.profile j)) (path p q t) = q*avg (L.feed (L.profile j)) (path p q t) := by
  have ht := path_good (p := p) hq t
  have hs := Slow.tube_time (half_pos L.wpos) t
  have he := feed_good h.valid (half_le_self L.wpos.le) h.bound hs
  have hi := he.invariant (q := q) (a := 1) (b := Complex.exp (-q)) (fun w => path_good (p := p) hq w) t
  have hd := he.divided_eq ht.both
  rw [feed_zero h.valid (half_le_self L.wpos.le) h.bound hs,sub_zero,path_prod,cross,← hi] at hd
  have hh := h.drift_eq hs ht
  rw [path_prod,hv,mul_assoc,hd] at hh
  exact hh
variable (hi : q*L.step p = 1)
include hi
lemma path_identity (t : Time) :
    HasDerivAt (fun t : ℝ => L.profile j (path p q t))
      (q*L.feed (L.profile j) (path p q t) +
        (speed (L.profile j-L.stage j) (path p q t)-avg (speed (L.profile j-L.stage j)) (path p q t))) (t:ℝ) := by
  let x := path p q t
  have ht := path_good (p := p) hq t
  have hs := Slow.tube_time (half_pos L.wpos) t
  have hf := h.bound hs
  have hg := h.first hs
  have he : lie (L.profile j) x = L.feed (L.profile j) x - avg (L.feed (L.profile j)) x -
      L.step p*(speed (L.stage j) x - avg (speed (L.stage j)) x) := h.lie_eq hs ht
  have hh : read (speed (L.profile j-L.stage j)) x = read (speed (L.profile j)) x - read (speed (L.stage j)) x := by
    refine read_congr (fun u => speed_hol ((h.diff hs).spin ht u)) _ fun u => ?_
    rw [ContinuousMap.sub_apply,read_eq (x := x) (fun u => speed_hol (hf.spin ht u)),
      read_eq (x := x) (fun u => speed_hol (hg.spin ht u))]
    exact speed_sub (hf.spin ht u) (hg.spin ht u)
  have hp : avg (speed (L.profile j-L.stage j)) x = avg (speed (L.profile j)) x - avg (speed (L.stage j)) x := by
    simp only [avg,mean,hh,one_mul,map_sub]
  refine (path_deriv (p := p) (q := q) (t := (t:ℝ)) (hf.hol ht)).congr_deriv ?_
  change speed (L.profile j) x + q*lie (L.profile j) x = q*L.feed (L.profile j) x +
    (speed (L.profile j-L.stage j) x - avg (speed (L.profile j-L.stage j)) x)
  have hv' : avg (speed (L.profile j)) x = q*avg (L.feed (L.profile j)) x := h.drift_path hq hv t
  rw [he,hp,speed_sub (w := x) (hf.hol ht) (hg.hol ht),hv']
  linear_combination (avg (speed (L.stage j)) x-speed (L.stage j) x)*hi
theorem approximate :
    ∃ u : Arc, ‖u‖ ≤ 8*L.radius/L.width*L.scale j p^j ∧
      let f := fun t : ℝ => L.profile j (path p q t)
      f 0 = L.input p ∧ ∀ t : Time, ‖f t‖ ≤ 3*L.radius/4 ∧
        HasDerivAt f (q*L.field (path p q t,f t)+u t) (t:ℝ) := by
  have hd : 0 < L.width/4 := by linarith [L.wpos]
  let F := speed (L.profile j - L.stage j)
  have hf := h.diff.speeds (c := L.width/4) hd (by linarith)
  have hh (t : Time) := hf (Slow.tube_time hd t)
  have he (t : Time) : AnalyticAt ℂ (F-avg F) (path p q t) :=
    ((hh t).sub (hh t).average).hol (path_good hq t)
  let u : Arc := ⟨fun t => (F-avg F) (path p q t),continuous_iff_continuousAt.mpr fun t =>
    (path_deriv (he t)).continuousAt.comp continuous_subtype_val.continuousAt⟩
  have hp := L.rpos
  have hw := L.wpos
  have hk := L.scale_nonneg j p
  refine ⟨u,(ContinuousMap.norm_le _ (by positivity)).mpr (fun t => ?_),?_,fun t =>
    ⟨(h.small (Slow.tube_time (half_pos hw) t)).bound (path_good hq t),h.path_identity hq hv hi t⟩⟩
  · exact (((hh t).sub (hh t).average).bound (path_good hq t)).trans_eq (by ring)
  have hz := (path_good (p := p) hq left).rhs
  simpa [left,path] using h.initial (b := Complex.exp (-q)) (by simpa [left,path] using hz)
end Order
end Law
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Residual
section -- module Hilbert16.Transfer.ODE.Weight
noncomputable section
namespace Hilbert16.Transfer.ODE
open Set Filter Topology MeasureTheory
public structure Weight where
  w : ℝ → ℝ
  cost : ℝ → ℝ
  max : ℝ
  cts : Continuous w
  cont : Continuous cost
  deriv : ∀ t, HasDerivAt w (2*cost t*w t) t
  nonneg : ∀ t : Time, 0 ≤ cost t
  lower : ∀ t : Time, 1 ≤ w t
  upper : ∀ t : Time, w t ≤ max
namespace Weight
variable (H : Weight) {u v : Arc} {t : Time}
lemma pos (t : Time) : 0 < H.w t := zero_lt_one.trans_le (H.lower t)
lemma max_pos : 0 < H.max := (H.pos left).trans_le (H.upper left)
public def large : Arc := ⟨fun t => H.w t,Complex.continuous_ofReal.comp (H.cts.comp continuous_subtype_val)⟩
public def small : Arc := ⟨fun t => (H.w t : ℂ)⁻¹,H.large.continuous.inv₀ (fun t => Complex.ofReal_ne_zero.mpr (H.pos t).ne')⟩
public def up (u : Arc) := H.large * u
public def down (u : Arc) := H.small * u
@[simp] lemma up_sub (u v : Arc) : H.up (u-v) = H.up u-H.up v := mul_sub _ _ _
@[simp] lemma down_sub (u v : Arc) : H.down (u-v) = H.down u-H.down v := mul_sub _ _ _
@[simp] lemma up_zero : H.up 0 = 0 := mul_zero _
@[simp] lemma down_zero : H.down 0 = 0 := mul_zero _
@[simp] lemma up_down (u : Arc) : H.up (H.down u) = u := ContinuousMap.ext fun t =>
  mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (H.pos t).ne') (u t)
@[simp] lemma down_up (u : Arc) : H.down (H.up u) = u := ContinuousMap.ext fun t =>
  inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (H.pos t).ne') (u t)
lemma up_hol (u : Arc) : AnalyticAt ℂ H.up u := analyticAt_const.mul analyticAt_id
lemma down_hol (u : Arc) : AnalyticAt ℂ H.down u := analyticAt_const.mul analyticAt_id
lemma up_val (u : Arc) (t : Time) : ‖H.up u t‖ = H.w t*‖u t‖ := by
  change ‖(H.w t:ℂ)*u t‖ = _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (H.pos t).le]
lemma down_val (u : Arc) (t : Time) : ‖H.down u t‖ = ‖u t‖/H.w t := by
  change ‖(H.w t:ℂ)⁻¹*u t‖ = _
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (H.pos t).le,div_eq_inv_mul]
lemma up_bound (u : Arc) : ‖H.up u‖ ≤ H.max*‖u‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg H.max_pos.le (norm_nonneg _))]
  intro t
  rw [H.up_val]
  exact mul_le_mul (H.upper t) (u.norm_coe_le_norm t) (norm_nonneg _) H.max_pos.le
lemma down_bound (u : Arc) : ‖H.down u‖ ≤ ‖u‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro t
  rw [H.down_val]
  exact (div_le_self (norm_nonneg _) (H.lower t)).trans (u.norm_coe_le_norm t)
theorem half (h : ∀ t : Time, ‖u t‖ ≤ H.cost t * ‖v t‖) :
    ‖H.down (primitive u)‖ ≤ ‖H.down v‖/2 := by
  let C := ‖H.down v‖/2
  let g := fun t => (2*H.cost t*H.w t)*C
  have hc : 0 ≤ C := by unfold C; positivity
  have hg : Continuous g := ((continuous_const.mul H.cont).mul H.cts).mul continuous_const
  have he (t : Time) : ‖u t‖ ≤ g t := by
    have ht := (H.down v).norm_coe_le_norm t
    rw [H.down_val,div_le_iff₀ (H.pos t)] at ht
    exact ((h t).trans (mul_le_mul_of_nonneg_left ht (H.nonneg t))).trans_eq (by unfold g C; ring)
  refine (ContinuousMap.norm_le _ hc).mpr fun t => ?_
  rw [H.down_val,div_le_iff₀ (H.pos t)]
  have ht : ∀ s ∈ Ioc (0:ℝ) t, ‖run u s‖ ≤ g s := by
    intro s hs
    let a : Time := ⟨s,hs.1.le,hs.2.trans t.2.2⟩
    change ‖run u a‖ ≤ g a
    rw [run_eq]
    exact he a
  refine (intervalIntegral.norm_integral_le_of_norm_le t.2.1 (Eventually.of_forall ht)
    (hg.intervalIntegrable _ _)).trans ?_
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := g) (a := 0) (b := (t:ℝ))
    (fun s _ => (H.deriv s).mul_const C) (hg.intervalIntegrable _ _)
  rw [hi]
  exact (sub_le_self _ (mul_nonneg (H.pos left).le hc)).trans_eq (mul_comm _ _)
end Weight
end Hilbert16.Transfer.ODE
end
end -- module Hilbert16.Transfer.ODE.Weight
section -- module Hilbert16.Transfer.ODE.Undamped
noncomputable section
namespace Hilbert16.Transfer.ODE
open Set Filter Topology MeasureTheory
open Metric
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
lemma primitive_bound (u : Arc) : ‖primitive u‖ ≤ ‖u‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro t
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖u‖)
    (fun s _ => u.norm_coe_le_norm _)).trans ?_
  rw [sub_zero,abs_of_nonneg t.2.1]
  exact mul_le_of_le_one_right (norm_nonneg _) t.2.2
@[simp] lemma wave_zero : wave 0 = 1 := by ext t; simp [wave_apply]
public def operator (g : State P → ℂ) (a : P → ℂ) := step g 0 a
omit [NormedSpace ℂ P] in
lemma operator_eq (g : State P → ℂ) (a : P → ℂ) (x : P × Arc) :
    operator g a x = a x.1 • 1 + primitive (velocity g x) := by simp [operator,step,volterra]
public structure Undamped (g : State P → ℂ) (a : P → ℂ) (R : ℝ) (W : Weight) (p : P) : Prop where
  initial : AnalyticAt ℂ a p
  hol : ∀ t : Time, ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ g (p,clock t,z)
  lip : ∀ t : Time, ∀ z w, ‖z‖ ≤ R → ‖w‖ ≤ R →
    ‖g (p,clock t,z)-g (p,clock t,w)‖ ≤ W.cost t*‖z-w‖
public def select (g : State P → ℂ) (a : P → ℂ) (R : ℝ) (p : P) : Arc := by
  classical
  exact if h : ∃ u : Arc, ‖u‖ ≤ R ∧ operator g a (p,u) = u then h.choose else 0
namespace Undamped
variable {g : State P → ℂ} {a : P → ℂ} {R : ℝ} {W : Weight} {p : P} {u v : Arc}
variable (H : Undamped g a R W p)
include H
lemma trace (hu : ‖u‖ ≤ R) (t : Time) : AnalyticAt ℂ g (p,clock t,u t) :=
  H.hol t _ ((u.norm_coe_le_norm t).trans hu)
lemma analytic (hu : ‖u‖ ≤ R) : AnalyticAt ℂ (operator g a) (p,u) :=
  step_analytic analyticAt_const H.initial (H.trace hu)
lemma bound (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖W.down (operator g a (p,u)-operator g a (p,v))‖ ≤ ‖W.down (u-v)‖/2 := by
  rw [operator_eq,operator_eq,add_sub_add_left_eq_sub,← map_sub]
  refine W.half fun t => ?_
  simp only [ContinuousMap.sub_apply,velocity_eq (H.trace hu),velocity_eq (H.trace hv)]
  exact H.lip _ _ _ ((u.norm_coe_le_norm _).trans hu) ((v.norm_coe_le_norm _).trans hv)
theorem compare (hu : ‖u‖ ≤ R) (he : operator g a (p,u) = u) (hv : ‖v‖ ≤ R) :
    ‖u-v‖ ≤ 2*W.max*‖operator g a (p,v)-v‖ := by
  have hk := H.bound hu hv
  rw [he,W.down_sub,W.down_sub] at hk
  have ht := norm_sub_le_norm_sub_add_norm_sub (W.down u) (W.down (operator g a (p,v))) (W.down v)
  have hs : ‖W.down (u-v)‖ ≤ 2*‖operator g a (p,v)-v‖ := by
    have hi := W.down_bound (operator g a (p,v)-v)
    rw [W.down_sub] at hi ⊢
    linarith
  have hh := W.up_bound (W.down (u-v))
  rw [W.up_down] at hh
  exact (hh.trans (mul_le_mul_of_nonneg_left hs W.max_pos.le)).trans_eq (by ring)
theorem select_eq (hu : ‖u‖ ≤ R) (he : operator g a (p,u) = u) : select g a R p = u := by
  have hh : ∃ v : Arc, ‖v‖ ≤ R ∧ operator g a (p,v) = v := ⟨u,hu,he⟩
  rw [select,dif_pos hh]
  simpa [he,sub_eq_zero] using H.compare hh.choose_spec.1 hh.choose_spec.2 hu
lemma arc {f : ℝ → ℂ} {r : Arc} {S : ℝ} (h₀ : f 0 = a p) (hb : ∀ t : Time, ‖f t‖ ≤ S)
    (hS : S ≤ R) (hd : ∀ t : Time, HasDerivAt f (g (p,clock t,f t)+r t) (t:ℝ)) :
    ∃ v : Arc, ‖v‖ ≤ S ∧ ‖operator g a (p,v)-v‖ ≤ ‖r‖ ∧ ∀ t : Time, v t = f t := by
  let v : Arc := ⟨fun t => f t,continuous_iff_continuousAt.mpr fun t =>
    (hd t).continuousAt.comp continuous_subtype_val.continuousAt⟩
  have hv : ‖v‖ ≤ S := (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hb left))).mpr hb
  let w := velocity g (p,v)
  have hh (t : Time) : HasDerivAt f (-(0:ℂ)*f t+(w+r) t) (t:ℝ) := by
    rw [ContinuousMap.add_apply,neg_zero,zero_mul,zero_add,show w t = g (p,clock t,f t) from
      velocity_eq (H.trace (hv.trans hS)) t]
    exact hd t
  have hx : v = operator g a (p,v) + primitive r := by
    have ht : v = a p • wave (-(0:ℂ)) + volterra 0 (w+r) :=
      ContinuousMap.ext fun t => (evolve_unique h₀ hh t).trans (evolve_eq _ _ _ t)
    simpa [operator_eq,volterra,w,add_assoc] using ht
  refine ⟨v,hv,?_,fun _ => rfl⟩
  rw [norm_sub_rev,show v-operator g a (p,v) = primitive r from sub_eq_iff_eq_add'.mpr hx]
  exact primitive_bound r
lemma actual (hu : ‖u‖ ≤ R) (he : operator g a (p,u) = u) :
    ∃ f : ℝ → ℂ, f 0 = a p ∧ ∀ t : Time, f t = u t ∧ HasDerivAt f (g (p,clock t,f t)) (t:ℝ) := by
  let f := evolve 0 (a p) (velocity g (p,u))
  have ht (t : Time) : f t = u t := (evolve_eq _ _ _ t).trans (DFunLike.congr_fun he t)
  refine ⟨f,evolve_zero _ _ _,fun t => ⟨ht t,?_⟩⟩
  simpa [velocity_eq (H.trace hu),← ht t] using evolve_deriv 0 (a p) (velocity g (p,u)) t
end Undamped
end Hilbert16.Transfer.ODE
end
end -- module Hilbert16.Transfer.ODE.Undamped
section -- module Hilbert16.Transfer.ODE.Near
noncomputable section
namespace Hilbert16.Transfer.ODE
open Set Filter Topology MeasureTheory
open Metric
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
variable {g : State P → ℂ} {a : P → ℂ} {R : ℝ} {W : Weight} {p : P} {u v : Arc}
namespace Undamped
public def adjust (W : Weight) (u v : Arc) := u + W.up v
public def centered (g : State P → ℂ) (a : P → ℂ) (W : Weight) (u : Arc) (x : P × Arc) :=
  W.down (operator g a (x.1,adjust W u x.2) - u)
lemma adjust_bound {r : ℝ} (hs : ‖u‖+W.max*r ≤ R) (hv : ‖v‖ ≤ r) : ‖adjust W u v‖ ≤ R :=
  ((norm_add_le _ _).trans (add_le_add_right ((W.up_bound v).trans
    (mul_le_mul_of_nonneg_left hv W.max_pos.le)) _)).trans hs
lemma centered_lip (h : Undamped g a R W p) {r : ℝ} (hs : ‖u‖+W.max*r ≤ R)
    {z w : Arc} (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
    dist (centered g a W u (p,z)) (centered g a W u (p,w)) ≤ dist z w/2 := by
  have hi := h.bound (adjust_bound hs hz) (adjust_bound hs hw)
  rw [show adjust W u z-adjust W u w = W.up (z-w) by simp [adjust],W.down_up] at hi
  simpa [centered,dist_eq_norm] using hi
lemma contraction {U : Set P} (ho : IsOpen U) {r : ℝ} (hr : 0 < r) (hs : ‖u‖+W.max*r ≤ R)
    (h : ∀ p ∈ U, Undamped g a R W p) (he : ∀ p ∈ U, ‖operator g a (p,u)-u‖ < r/2) :
    Contraction (centered g a W u) U r := by
  refine ⟨ho,hr,?_,?_,fun p hp _ _ hx hy => (h p hp).centered_lip hs hx hy⟩
  · rintro ⟨p,v⟩ ⟨hp,hv⟩
    have hh := (h p hp).analytic (adjust_bound hs (mem_closedBall_zero_iff.mp hv))
    have ht : AnalyticAt ℂ (fun x : P × Arc => (x.1,adjust W u x.2)) (p,v) :=
      analyticAt_fst.prod (analyticAt_const.add ((W.up_hol _).comp analyticAt_snd))
    exact (W.down_hol _).comp ((hh.comp_of_eq ht rfl).sub analyticAt_const)
  intro p hp z hz
  let F := fun z => centered g a W u (p,z)
  have hf : ‖F 0‖ < r/2 := by
    simp only [F,centered,adjust,Weight.up_zero,add_zero]
    exact (W.down_bound _).trans_lt (he _ hp)
  have hi := (h p hp).centered_lip hs hz (w := 0) (by simpa using hr.le)
  change dist (F z) (F 0) ≤ dist z 0/2 at hi
  simp only [dist_eq_norm,sub_zero] at hi
  change ‖F z‖ < _
  linarith [norm_sub_norm_le (F z) (F 0)]
theorem near [CompleteSpace P] (h : ∀ᶠ v in 𝓝 p, Undamped g a R W v)
    (he : ‖u‖+2*W.max*‖operator g a (p,u)-u‖ < R) :
    AnalyticAt ℂ (select g a R) p ∧ ‖select g a R p‖ ≤ R ∧ operator g a (p,select g a R p) = select g a R p := by
  have hp := W.max_pos
  have hu : ‖u‖ < R := (le_add_of_nonneg_right (by positivity)).trans_lt he
  let r := (R-‖u‖)/W.max
  have hr : 0 < r := div_pos (sub_pos.mpr hu) hp
  have hs : ‖u‖+W.max*r ≤ R := by unfold r; rw [mul_div_cancel₀ _ hp.ne']; linarith
  have hx : ‖operator g a (p,u)-u‖ < r/2 := by
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (lt_div_iff₀ hp).mpr (by linarith)
  have ht : ContinuousAt (fun p => ‖operator g a (p,u)-u‖) p :=
    (((h.self_of_nhds.analytic hu.le).continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl).sub continuousAt_const).norm
  obtain ⟨U,hU,ho,hp'⟩ := _root_.mem_nhds_iff.mp (h.and (ht.eventually_lt continuousAt_const hx))
  obtain ⟨f,hf,hg⟩ := (contraction ho hr hs (fun _ h => (hU h).1) (fun _ h => (hU h).2)).analytic_solution
  let V := fun x => adjust W u (f x)
  have ha : AnalyticAt ℂ V p := analyticAt_const.add ((W.up_hol _).comp (hf _ hp'))
  have hb (x) (hx : x ∈ U) : ‖V x‖ ≤ R := adjust_bound hs (hg x hx).1.le
  have hk (x) (hx : x ∈ U) : operator g a (x,V x) = V x := by
    have hj := congrArg W.up (hg x hx).2
    rw [centered,W.up_down] at hj
    exact sub_eq_iff_eq_add'.mp hj
  have hi (x) (hx : x ∈ U) : select g a R x = V x := (hU hx).1.select_eq (hb x hx) (hk x hx)
  refine ⟨ha.congr ((ho.eventually_mem hp').mono fun x hx => (hi x hx).symm),?_⟩
  rw [hi _ hp']
  exact ⟨hb _ hp',hk _ hp'⟩
end Undamped
end Hilbert16.Transfer.ODE
end
end -- module Hilbert16.Transfer.ODE.Near
section -- module Hilbert16.Transfer.Layer.Weight
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
open Slow (tube)
variable {p : P} {M N r : ℝ} {f g : Phase P → ℂ} {s a b : ℂ}
lemma small_layers {F : ℂ × ℂ → ℂ} (h : ∀ {a b}, Good a b → AnalyticAt ℂ F (a,b) ∧ ‖F (a,b)‖ ≤ M)
    (h₀ : F (0,0) = 0) (ht : Good a b) : ‖F (a,b)‖ ≤ 2*M*(‖a‖+‖b‖) := by
  let c := ‖a‖+‖b‖
  have hM := (norm_nonneg _).trans (h ht).2
  by_cases hc : c ≤ 1/2
  swap
  · exact (h ht).2.trans (by change M ≤ 2*M*c; nlinarith)
  rcases eq_or_lt_of_le (show 0 ≤ c by unfold c; positivity) with hz|hp
  · have ha : a = 0 := norm_eq_zero.mp (by unfold c at hz; linarith [norm_nonneg a,norm_nonneg b])
    have hb : b = 0 := norm_eq_zero.mp (by unfold c at hz; linarith [norm_nonneg a,norm_nonneg b])
    simp [ha,hb,h₀]
  let y := fun z : ℂ => (z*(a/c),z*(b/c))
  have hi (v z : ℂ) (hv : ‖v‖ ≤ c) (hz : ‖z‖ ≤ 1) : ‖z*(v/c)‖ ≤ 1 := by
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact (mul_le_of_le_one_left (by positivity) hz).trans ((div_le_one hp).mpr hv)
  have hj (z : ℂ) (hz : ‖z‖ ≤ 1) : Good (y z).1 (y z).2 :=
    .unit (hi a z (le_add_of_nonneg_right (norm_nonneg _)) hz) (hi b z (le_add_of_nonneg_left (norm_nonneg _)) hz)
  have hd : Slow.Taylor.Disc (F ∘ y) 1 M := by
    refine ⟨by norm_num,fun z hz => (h (hj z hz)).1.comp_of_eq ?_ rfl,fun z hz => (h (hj z hz)).2⟩
    exact (analyticAt_id.mul analyticAt_const).prod (analyticAt_id.mul analyticAt_const)
  have he : ‖(c:ℂ)‖ = c := by simp [abs_of_pos hp]
  have hu := hd.truncate (z := (c:ℂ)) (by rwa [div_one,he]) 1
  have h' : y c = (a,b) := by
    unfold y
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'),mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
  have h'' : y 0 = (0,0) := by simp [y]
  simpa [Slow.Taylor.expand,Slow.Taylor.term,h',h'',h₀,abs_of_pos hp] using hu
lemma Law.Valid.lip_layers {L : Law P} (h : L.Valid p) (hs : s ∈ tube L.width) (ht : Good a b)
    {z w : ℂ} (hz : ‖z‖ ≤ L.radius) (hw : ‖w‖ ≤ L.radius) :
    ‖L.field (((p,s),a,b),z)-L.field (((p,s),a,b),w)‖ ≤ (‖a‖+‖b‖)*‖z-w‖ := by
  let F := fun x : ℂ × ℂ => L.field (((p,s),x),z)-L.field (((p,s),x),w)
  have hi {a b} (ht : Good a b) : AnalyticAt ℂ F (a,b) ∧ ‖F (a,b)‖ ≤ ‖z-w‖/200 := by
    have hv {z} (hz : ‖z‖ ≤ L.radius) : AnalyticAt ℂ (fun x => L.field (((p,s),x),z)) (a,b) :=
      (h.hol hs ht hz).comp_of_eq ((analyticAt_const.prod analyticAt_id).prod analyticAt_const) rfl
    exact ⟨(hv hz).sub (hv hw),h.lip hs ht hz hw⟩
  have he := small_layers hi (by simp only [F,h.origin hs hz,h.origin hs hw,sub_self]) ht
  exact he.trans (by nlinarith [mul_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_nonneg (z-w))])
public def cost (n r t : ℝ) := n*(Real.exp (-r*t)+Real.exp (-r*(1-t)))
public def multiplier (n r t : ℝ) := Real.exp ((2*n/r)*(1-Real.exp (-r*t)+Real.exp (-r*(1-t))))
public def weight (n r : ℝ) (hn : 0 ≤ n) (hr : 0 < r) : Weight where
  w := multiplier n r
  cost := cost n r
  max := Real.exp (4*n/r)
  cts := by unfold multiplier; fun_prop
  cont := by unfold cost; fun_prop
  deriv t := by
    have h₁ := ((hasDerivAt_id' t).const_mul (-r)).exp
    have h₂ := (((hasDerivAt_id' t).const_sub 1).const_mul (-r)).exp
    refine (((h₁.const_sub 1).add h₂).const_mul (2*n/r)).exp.congr_deriv ?_
    simp only [cost,multiplier,Pi.add_apply]
    field_simp
  nonneg _ := by unfold cost; positivity
  lower t := by
    have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) t.2.1)
    rw [multiplier,Real.one_le_exp_iff]
    exact mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr h) (Real.exp_pos _).le)
  upper t := by
    have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (sub_nonneg.mpr t.2.2))
    rw [multiplier,Real.exp_le_exp,show 4*n/r = (2*n/r)*2 by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-r*(t:ℝ))]) (by positivity)
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Weight
section -- module Hilbert16.Transfer.Layer.Data
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
public abbrev Param (Y : Type) := (Y × ℂ) × ℂ
public def ext (J : Set Y) := J ×ˢ closedBall (0:ℂ) 1
public structure Data (J : Set Y) where
  L : Law (Param Y)
  C : ℝ
  cost_le : L.cost ≤ C
  step : L.step = Prod.snd
  vel : L.vel = fun p => p.1.2
  good : ∀ p ∈ ext J, ∀ w, C*‖w‖ ≤ 1 → ∀ᶠ x in 𝓝 (p,w), L.Valid x
namespace Data
variable {J : Set Y} (D : Data J) {y : Y} {z w : ℂ}
variable {p : Y × ℂ} {q : ℂ}
lemma pos : 0 < D.C := D.L.cost_pos.trans_le D.cost_le
public def read (j : ℕ) (u : Slow.Phase (Y × ℂ)) := D.L.profile j (((u.1.1,u.2),1),u.1.2,1)
lemma scale (j : ℕ) : D.L.scale j (p,w) ≤ D.C*((j:ℝ)+1)*‖w‖ := by
  rw [Law.scale,D.step]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right D.cost_le (by positivity)) (norm_nonneg _)
lemma valid {j : ℕ} (hy : p ∈ ext J) (h : D.C*((j:ℝ)+1)*‖w‖ ≤ 1) : ∀ᶠ x in 𝓝 (p,w), D.L.Valid x := by
  refine D.good _ hy _ (le_trans ?_ h)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right D.pos.le (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    (norm_nonneg _)
lemma profile (j : ℕ) (hy : p ∈ ext J) (hz : ‖z‖ ≤ 1) (hw : D.C*((j:ℝ)+1)*‖w‖ ≤ 1) :
    AnalyticAt ℂ (D.read j) ((p,z),w) ∧ ‖D.read j ((p,z),w)‖ ≤ D.L.radius := by
  have hp := Law.order (D.valid hy hw) ((D.scale j).trans hw)
  have hs := hp.bound (Slow.tube_one (half_pos D.L.wpos))
  have ht : Good z 1 := .unit hz (by norm_num)
  exact ⟨(hs.hol ht).comp_of_eq
    ((((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod analyticAt_const).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_const)) rfl,hs.bound ht⟩
public def family : Slow.Family (ext J) where
  read := D.read
  C := D.C
  M := D.L.radius
  pos := D.pos
  nonneg := D.L.rpos.le
  hol := fun j _ hy _ _ hz hw => (D.profile j hy hz hw).1
  bound := fun j _ hy _ _ hz hw => (D.profile j hy hz hw).2
  decay j p hy z hz := by
    have hc := D.L.cost_pos
    have hs := D.L.rpos
    refine ⟨(D.L.cost*((j:ℝ)+1))^(j+1)*D.L.radius,by positivity,?_⟩
    have hi : Continuous (fun w : ℂ => D.C*((j:ℝ)+1)*‖w‖) := by fun_prop
    filter_upwards [hi.continuousAt.eventually_lt continuousAt_const
      (show D.C*((j:ℝ)+1)*‖(0:ℂ)‖ < 1 by simp)] with w hw
    have ho := Law.order (D.valid hy hw.le) ((D.scale j).trans hw.le)
    have ht := (ho.next (Slow.tube_one (half_pos D.L.wpos))).bound (Good.unit (b := 1) hz (by norm_num))
    rw [Law.scale,D.step,mul_pow] at ht
    exact ht.trans_eq (by ring)
public def arg (u : ℂ × Y) : Param Y := ((u.2,u.1*Complex.exp (-u.1)),u.1⁻¹)
public def velocity (x : State (ℂ × Y)) := x.1.1 * D.L.field (path (arg x.1) x.1.1 x.2.1,x.2.2)
public def input (u : ℂ × Y) := D.L.input (arg u)
public def arc := ODE.select D.velocity D.input D.L.radius
public def endpt (u : ℂ × Y) := D.arc u right
lemma arg_hol (hq : q ≠ 0) : AnalyticAt ℂ arg (q,y) :=
  (analyticAt_snd.prod (analyticAt_fst.mul analyticAt_fst.neg.cexp)).prod (analyticAt_fst.inv hq)
lemma velocity_hol (hq : q ≠ 0) {s z : ℂ} (h : AnalyticAt ℂ D.L.field (path (arg (q,y)) q s,z)) :
    AnalyticAt ℂ D.velocity ((q,y),s,z) := by
  let x : State (ℂ × Y) := ((q,y),s,z)
  have hu : AnalyticAt ℂ (fun v : State (ℂ × Y) => v.1.1) x := analyticAt_fst.comp analyticAt_fst
  have ht : AnalyticAt ℂ (fun v : State (ℂ × Y) => v.2.1) x := analyticAt_fst.comp analyticAt_snd
  have he : AnalyticAt ℂ (fun v : State (ℂ × Y) => path (arg v.1) v.1.1 v.2.1) x := by
    simp only [path_eq]
    exact (((arg_hol (y := y) hq).comp_of_eq analyticAt_fst rfl).prod ht).prod
      ((hu.neg.mul ht).cexp.prod (hu.neg.mul (analyticAt_const.sub ht)).cexp)
  exact hu.mul (h.comp_of_eq (he.prod (analyticAt_snd.comp analyticAt_snd)) rfl)
lemma undamped (h : D.L.Valid (arg (q,y))) {n r : ℝ} (hn : 0 ≤ n) (hr : 0 < r)
    (hl : ‖q‖ ≤ n) (he : r ≤ q.re) :
    Undamped D.velocity D.input D.L.radius (weight n r hn hr) (q,y) := by
  have hq := hr.trans_le he
  have hne : q ≠ 0 := fun hz => by simp [hz] at hq
  refine ⟨h.initial.comp (arg_hol hne),fun t z hz => D.velocity_hol hne
    (h.hol (Slow.tube_time D.L.wpos t) (path_good hq.le t) hz),?_⟩
  intro t z w hz hw
  have hi := h.lip_layers (Slow.tube_time D.L.wpos t) (path_good (p := arg (q,y)) hq.le t) hz hw
  let u := path (arg (q,y)) q t
  have ha : ‖u.2.1‖+‖u.2.2‖ ≤ Real.exp (-r*t) + Real.exp (-r*(1-t)) := by
    simp only [u,path_eq,show (1:ℂ)-(t:ℝ) = ↑(1-(t:ℝ)) by push_cast; rfl,layer_norm]
    gcongr
    · exact t.2.1
    · exact sub_nonneg.mpr t.2.2
  rw [velocity,velocity,← mul_sub,norm_mul]
  exact (mul_le_mul hl hi (norm_nonneg _) hn).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) hn).trans_eq (mul_assoc _ _ _).symm)
end Data
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Data
section -- module Hilbert16.Transfer.Layer.Endpoint
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
namespace Data
variable {J : Set Y} (D : Data J) {y : Y} {z w : ℂ}
variable {q : ℂ}
public def error (q : ℂ) (j : ℕ) := 16*D.L.radius/D.L.width*(1/2:ℝ)^j * Real.exp (16*‖q‖/q.re)
public def localWeight (q : ℂ) (h : 0 < q.re) := weight (2*‖q‖) (q.re/2) (by positivity) (half_pos h)
lemma local_max (h : 0 < q.re) : (localWeight q h).max = Real.exp (16*‖q‖/q.re) := by
  unfold localWeight weight
  dsimp
  congr 1
  ring
lemma local_lip (hq : 0 < q.re) (h : ∀ᶠ v in 𝓝 (arg (q,y)), D.L.Valid v) :
    ∀ᶠ v in 𝓝 (q,y), Undamped D.velocity D.input D.L.radius (localWeight q hq) v := by
  have hn : q ≠ 0 := by intro he; simp [he] at hq
  have hg := (arg_hol (y := y) hn).continuousAt.eventually h
  have hh : ContinuousAt (fun x : ℂ × Y => ‖x.1‖) (q,y) := continuousAt_fst.norm
  have he : ContinuousAt (fun x : ℂ × Y => x.1.re) (q,y) := Complex.continuous_re.continuousAt.comp continuousAt_fst
  filter_upwards [hg,hh.eventually_lt continuousAt_const (show ‖q‖ < 2*‖q‖ by linarith [norm_pos_iff.mpr hn]),
    continuousAt_const.eventually_lt he (half_lt_self hq)] with v hv hl hr
  exact D.undamped hv _ _ hl.le hr.le
public structure Endpoint (D : Data J) (q : ℂ) (y : Y) : Prop where
  pos : 0 < q.re
  valid : D.L.Valid (arg (q,y))
  hol : AnalyticAt ℂ D.arc (q,y)
  bound : ‖D.arc (q,y)‖ ≤ D.L.radius
  fixed : operator D.velocity D.input ((q,y),D.arc (q,y)) = D.arc (q,y)
namespace Endpoint
variable {D} (h : D.Endpoint q y)
include h
lemma lip : Undamped D.velocity D.input D.L.radius (localWeight q h.pos) (q,y) :=
  D.undamped h.valid _ _ (by linarith [norm_nonneg q]) (half_le_self h.pos.le)
lemma analytic : AnalyticAt ℂ D.endpt (q,y) :=
  ((ContinuousMap.evalCLM ℂ right : Arc →L[ℂ] ℂ).analyticAt _).comp h.hol
lemma norm : ‖D.endpt (q,y)‖ ≤ D.L.radius := ((D.arc (q,y)).norm_coe_le_norm _).trans h.bound
theorem actual : ∃ f : ℝ → ℂ, f 0 = D.input (q,y) ∧ f 1 = D.endpt (q,y) ∧ ∀ t : Time,
    ‖f t‖ ≤ D.L.radius ∧ HasDerivAt f (D.velocity ((q,y),clock t,f t)) (t:ℝ) := by
  obtain ⟨f,hf,hd⟩ := h.lip.actual h.bound h.fixed
  exact ⟨f,hf,(hd right).1,fun t => ⟨by rw [(hd t).1]; exact ((D.arc (q,y)).norm_coe_le_norm t).trans h.bound,(hd t).2⟩⟩
theorem eq {f : ℝ → ℂ} (hf : f 0 = D.input (q,y)) (hb : ∀ t : Time, ‖f t‖ ≤ D.L.radius)
    (hd : ∀ t : Time, HasDerivAt f (D.velocity ((q,y),clock t,f t)) (t:ℝ)) :
    D.endpt (q,y) = f 1 := by
  obtain ⟨v,hv,he,hh⟩ := h.lip.arc (r := 0) hf hb le_rfl (by simpa using hd)
  have ht : operator D.velocity D.input ((q,y),v) = v := by simpa [sub_eq_zero] using he
  rw [endpt,arc,h.lip.select_eq hv ht,hh]
  rfl
end Endpoint
theorem estimate [CompleteSpace Y] (hq : 0 < q.re) (hy : y ∈ J) (hz : ‖q*Complex.exp (-q)‖ ≤ 1)
    {j : ℕ} (hs : D.family.scale j*‖q⁻¹‖ ≤ 1/2) (he : D.error q j < D.L.radius/4) :
    D.Endpoint q y ∧
      ‖D.endpt (q,y)-D.read j (((y,q*Complex.exp (-q)),Complex.exp (-q)),q⁻¹)‖ ≤ D.error q j := by
  let p := arg (q,y)
  have hn : q ≠ 0 := by intro h; simp [h] at hq
  have hp : p.1 ∈ ext J := ⟨hy,mem_closedBall_zero_iff.mpr hz⟩
  have hv : ∀ᶠ x in 𝓝 p, D.L.Valid x := D.valid hp (hs.trans (by norm_num))
  have h := D.local_lip hq hv
  have ho : D.L.scale j p ≤ 1/2 := (D.scale j).trans hs
  have hj := Law.order hv (ho.trans (by norm_num))
  have hk : q*D.L.step p = 1 := by rw [D.step]; exact mul_inv_cancel₀ hn
  obtain ⟨u,hu,ha,hd⟩ := hj.approximate hq.le (by rw [D.vel]; rfl) hk
  let W := localWeight q hq
  have hw := W.max_pos
  have hR := D.L.rpos
  have hW := D.L.wpos
  have hR' : 3*D.L.radius/4 ≤ D.L.radius := by linarith
  obtain ⟨v,hv',ht,hf⟩ := h.self_of_nhds.arc (r := u) ha (fun t => (hd t).1) hR' (fun t => (hd t).2)
  have hi : 2*W.max*‖operator D.velocity D.input ((q,y),v)-v‖ ≤ D.error q j := by
    refine (mul_le_mul_of_nonneg_left (ht.trans hu) (by positivity)).trans ?_
    calc
      _ ≤ 2*W.max*(8*D.L.radius/D.L.width*(1/2:ℝ)^j) := by gcongr; exact D.L.scale_nonneg _ _
      _ = _ := by unfold W error; rw [local_max]; ring
  obtain ⟨he',hb',hk'⟩ := Undamped.near (u := v) h (by change ‖v‖+2*W.max*_ < _; linarith)
  refine ⟨⟨hq,hj.valid,he',hb',hk'⟩,?_⟩
  have he'' := (h.self_of_nhds.compare hb' hk' (hv'.trans hR')).trans hi
  have hl := ((D.arc (q,y)-v).norm_coe_le_norm right).trans he''
  rw [ContinuousMap.sub_apply,hf] at hl
  simpa [read,path_eq,right,endpt,p,arg] using hl
end Data
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Endpoint
section -- module Hilbert16.Transfer.Layer.Columns
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
open Slow (Family)
open Slow.Taylor
namespace Columns
variable {J : Set Y} (F : Slow.Family (ext J)) {y : Y} {z w q : ℂ}
public def columns : One.Columns Y :=
  fun v i k y => term (fun z => F.coeff (v-i) k (y,z)) i
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma mem (hy : y ∈ J) (hz : ‖z‖ ≤ 1) : (y,z) ∈ ext J := ⟨hy,mem_closedBall_zero_iff.mpr hz⟩
lemma analytic (v i k : ℕ) : AnalyticOnNhd ℂ (columns F v i k) J := fun _ hy =>
  hol (F.coeff_hol (mem hy (by norm_num)) (v-i) k) i
lemma bound (v i k : ℕ) (hy : y ∈ J) :
    ‖columns F v i k y‖ ≤ Gevrey.major F.pref F.base k := by
  have h : Disc (fun z => F.coeff (v-i) k (y,z)) 1 (Gevrey.major F.pref F.base k) :=
    ⟨by norm_num,fun _ hz => (F.coeff_hol (mem hy hz) _ _).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,
      fun _ hz => F.coeff_bound (mem hy hz) _ _⟩
  simpa [columns] using h.coefficient i
lemma disc (hy : y ∈ J) {k j : ℕ} (hk : k ≤ j) (m : ℕ) :
    Disc (fun u => F.coeff m k (y,u)) 1 (F.M*F.scale j^k) := by
  refine ⟨by norm_num,fun _ hz => (F.coeff_hol (mem hy hz) _ _).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,
    fun _ hz => ?_⟩
  simpa [Family.coeff] using (F.phase (mem hy hz) hk).coefficient m
public def part (j K : ℕ) (y : Y) (q z w : ℂ) := ∑ m ∈ Finset.range (K+1),
  z^m * ∑ k ∈ Finset.range (j+1), expand (fun u => F.coeff m k (y,u)) (K+1-m) (q*z)*w^k
lemma diagonal (f : ℕ → ℕ → ℂ) (n : ℕ) :
    ∑ m ∈ Finset.range n, ∑ i ∈ Finset.range (n-m), f m i =
    ∑ v ∈ Finset.range n, ∑ i ∈ Finset.range (v+1), f (v-i) i := by
  rw [← Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_range_reflect (fun i => f i (v-i))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_cancel,Nat.sub_sub_self (by simpa using hi)]
lemma part_eq (j K : ℕ) (y : Y) (q z w : ℂ) :
    part F j K y q z w = ∑ v ∈ Finset.range (K+1),
      z^v * ∑ i ∈ Finset.range (v+1), q^i * ∑ k ∈ Finset.range (j+1), columns F v i k y * w^k := by
  let A := fun m i => ∑ k ∈ Finset.range (j+1), z^m * (term (fun u => F.coeff m k (y,u)) i * (q*z)^i*w^k)
  have he : part F j K y q z w = ∑ m ∈ Finset.range (K+1), ∑ i ∈ Finset.range (K+1-m), A m i := by
    unfold part expand A
    simp only [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
  rw [he,diagonal]
  simp only [columns,A,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow,show z^v=z^(v-i)*z^i by rw [← pow_add,Nat.sub_add_cancel (by simpa using hi)]]
  ring
theorem frozen {X : Type} (Q : X → ℂ) (u : X → Y) (K : ℕ) (a : ℝ) (x : X) :
    One.rows 1 Q (One.frozen a Q (fun v i k x => columns F v i k (u x))) K x =
      part F ⌊a*‖Q x‖⌋₊ K (u x) (Q x) (Complex.exp (-Q x)) (Q x)⁻¹ := by
  rw [part_eq]
  simp only [One.rows,One.row,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,mul_one,Expansion.weight]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_nat_mul]
  push_cast
  rw [neg_mul,mul_neg]
  simp only [One.frozen,One.Cutoff.frozen,One.Cutoff.term,Gevrey.sum,div_eq_mul_inv,inv_pow]
end Columns
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Columns
section -- module Hilbert16.Transfer.Layer.Truncate
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
open Slow (Family)
open Slow.Taylor
namespace Columns
variable {J : Set Y} (F : Slow.Family (ext J)) {y : Y} {z w q : ℂ}
private lemma power_bound {m K : ℕ} (hm : m ≤ K) :
    ‖z‖^m*‖q*z‖^(K-m) ≤ (1+‖q‖)^K*‖z‖^K := by
  rw [norm_mul,mul_pow,mul_left_comm,← pow_add,Nat.add_sub_of_le hm]
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (by linarith [norm_nonneg q]) (Nat.sub_le _ _))
lemma truncated (hy : y ∈ J) (hq : ‖q*z‖ ≤ 1/2) {j : ℕ} (hw : F.scale j*‖w‖ ≤ 1/2) (K : ℕ) :
    ‖F.sum j K (y,q*z) z w - part F j K y q z w‖ ≤
      4*F.M*((K:ℝ)+1)*(1+‖q‖)^(K+1)*‖z‖^(K+1) := by
  let B := (1+‖q‖)^(K+1)*‖z‖^(K+1)
  have hp := F.nonneg
  have hs := F.scale_pos j
  have hb : 0 ≤ B := by unfold B; positivity
  have ht (m : ℕ) (hm : m ∈ Finset.range (K+1)) (k : ℕ) (hk : k ∈ Finset.range (j+1)) :
      ‖z^m*(F.coeff m k (y,q*z)*w^k)-
        z^m*(expand (fun u => F.coeff m k (y,u)) (K+1-m) (q*z)*w^k)‖ ≤
        2*F.M*B*(1/2:ℝ)^k := by
    have he := (disc F hy (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) m).truncate
      (z := q*z) (by simpa using hq) (K+1-m)
    rw [div_one] at he
    rw [← mul_sub,← sub_mul,norm_mul,norm_mul,norm_pow,norm_pow]
    have hv : ‖z‖^m*‖q*z‖^(K+1-m) ≤ B := power_bound (Finset.mem_range.mp hm).le
    calc
      _ ≤ ‖z‖^m * ((2*(F.M*F.scale j^k)*‖q*z‖^(K+1-m))*‖w‖^k) := by gcongr
      _ = (2*F.M*(‖z‖^m*‖q*z‖^(K+1-m)))*(F.scale j*‖w‖)^k := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  rw [F.sum_eq,part,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range (K+1), 4*F.M*B := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (ht m hm)).trans ?_)
      rw [← Finset.mul_sum]
      have hv : HasSum (fun k : ℕ => (1/2:ℝ)^k) 2 := by
        have h0 := hasSum_geometric_of_norm_lt_one (ξ := (1/2:ℝ)) (by norm_num)
        rwa [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h0
      exact (mul_le_mul_of_nonneg_left ((hv.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq hv.tsum_eq)
        (by positivity)).trans_eq (by ring)
    _ = _ := by simp [B]; ring
theorem approximate (hy : y ∈ J) (hz : ‖z‖ ≤ 1/2) (hq : ‖q*z‖ ≤ 1/2)
    {j : ℕ} (hw : F.scale j*‖w‖ ≤ 1/2) (K : ℕ) :
    ‖F.read j (((y,q*z),z),w)-part F j K y q z w‖ ≤
      2*F.M*(1/2:ℝ)^(j+1)+4*F.M*((K:ℝ)+2)*(1+‖q‖)^(K+1)*‖z‖^(K+1) := by
  have ht := F.approximate (mem hy (hq.trans (by norm_num))) hz hw K
  have hp := F.nonneg
  have hs := F.scale_pos j
  have he : 2*F.M*(F.scale j*‖w‖)^(j+1) ≤ 2*F.M*(1/2:ℝ)^(j+1) := by gcongr
  have h₁ : 1 ≤ (1+‖q‖)^(K+1) := one_le_pow₀ (by linarith [norm_nonneg q])
  have h₂ := le_mul_of_one_le_left (show 0 ≤ 4*F.M*‖z‖^(K+1) by positivity) h₁
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht (truncated F hy hq hw K))).trans
    (by linarith)
end Columns
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Truncate
section -- module Hilbert16.Transfer.Layer.Optimal
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {X : Type} {l : Filter X} {Q : X → ℂ}
lemma small (h : One.Domain l Q) : ∀ᶠ x in l, ‖Complex.exp (-Q x)‖ ≤ 1/2 ∧ ‖Q x*Complex.exp (-Q x)‖ ≤ 1/2 := by
  filter_upwards [h.cone.eventually_ge_atTop 2] with x hx
  have hp := norm_nonneg (Q x)
  have ht : 1 < 2+‖Q x‖ := by linarith
  have he : (2+‖Q x‖)^2 ≤ Real.exp (Q x).re := by
    rw [le_div_iff₀ (Real.log_pos ht)] at hx
    rw [← Real.exp_log (by positivity : 0 < 2+‖Q x‖),← Real.exp_nat_mul,Real.exp_le_exp]
    exact hx
  rw [norm_mul,Complex.norm_exp,Complex.neg_re,Real.exp_neg,← div_eq_mul_inv]
  constructor
  · rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  rw [div_le_iff₀ (Real.exp_pos _)]
  nlinarith
namespace Data
variable {J : Set Y} (D : Data J) {y : Y} {z w : ℂ}
variable {a : ℝ} {q : ℂ}
public def B := 32*D.L.radius/D.L.width
lemma bpos : 0 < D.B := div_pos (mul_pos (by norm_num) D.L.rpos) D.L.wpos
lemma error_bound (ha : 0 < a) (hq : 64/a ≤ q.re) :
    D.error q ⌊a*‖q‖⌋₊ ≤ D.B*Real.exp (-(a/4)*‖q‖) := by
  have hr : 0 < q.re := (by positivity : 0 < 64/a).trans_le hq
  have ht : 16*‖q‖/q.re ≤ a/4*‖q‖ := by
    rw [div_le_iff₀ ha] at hq
    rw [div_le_iff₀ hr]
    nlinarith only [mul_le_mul_of_nonneg_right hq (norm_nonneg q)]
  have he := Slow.half_optimal a ‖q‖
  have hp := D.bpos
  calc
    _ = D.B*((1/2:ℝ)^(⌊a*‖q‖⌋₊+1)*Real.exp (16*‖q‖/q.re)) := by unfold error B; rw [pow_succ]; ring
    _ ≤ D.B*(Real.exp (-a/2*‖q‖)*Real.exp (a/4*‖q‖)) := by gcongr
    _ = _ := by rw [← Real.exp_add,show -a/2*‖q‖+a/4*‖q‖ = -(a/4)*‖q‖ by ring]
variable [CompleteSpace Y] {u : X → Y} (h : One.Domain l Q) (hu : ∀ᶠ x in l, u x ∈ J)
include h hu
theorem optimal (ha : 0 < a) (ha' : a ≤ 1/(4*D.C)) :
    ∀ᶠ x in l, D.Endpoint (Q x) (u x) ∧
      ‖D.endpt (Q x,u x) - D.read ⌊a*‖Q x‖⌋₊ (((u x,Q x*Complex.exp (-Q x)),Complex.exp (-Q x)),(Q x)⁻¹)‖ ≤
      D.B*Real.exp (-(a/4)*‖Q x‖) := by
  have hc : 0 < a/4 := by positivity
  have ht : Tendsto (fun x => D.B*Real.exp (-(a/4)*‖Q x‖)) l (𝓝 0) := by
    simpa only [Function.comp_apply,neg_mul,mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (h.large.const_mul_atTop hc))).const_mul D.B
  filter_upwards [h.real.eventually_ge_atTop (64/a),h.large.eventually_ge_atTop (4*D.C),hu,small h,
    ht.eventually_lt_const (by linarith [D.L.rpos] : 0 < D.L.radius/4)] with x hx hi hy hz hr
  have he := D.error_bound ha hx
  have hs : D.family.scale ⌊a*‖Q x‖⌋₊ * ‖(Q x)⁻¹‖ ≤ 1/2 := by
    rw [norm_inv]; exact Slow.scale_optimal D.pos ha ha' hi
  have hv := D.estimate ((by positivity : 0 < 64/a).trans_le hx) hy (hz.2.trans (by norm_num)) hs (he.trans_lt hr)
  exact ⟨hv.1,hv.2.trans he⟩
theorem eventually_endpoint : ∀ᶠ x in l, D.Endpoint (Q x) (u x) := by
  have hp := D.pos
  exact (D.optimal h hu (by positivity : 0 < 1/(4*D.C)) le_rfl).mono fun _ h => h.1
theorem approximates :
    One.Approximates l 1 Q (fun v i k x => Columns.columns D.family v i k (u x)) (fun x => D.endpt (Q x,u x)) := by
  intro K
  have hp := D.pos
  have hr := D.L.rpos
  have hm := D.bpos
  refine ⟨K+1,?_⟩
  filter_upwards [(eventually_lt_nhds (by positivity : 0 < 1/(4*D.C))).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with a ha ha'
  change 0 < a at ha'
  let C := max (D.B+2*D.L.radius) (4*D.L.radius*((K:ℝ)+2))
  refine ⟨C,a/4,by positivity,?_⟩
  filter_upwards [D.optimal h hu ha' ha.le,h.large.eventually_ge_atTop (4*D.C),hu,small h] with x hx hi hy hz
  simp only [Pi.sub_apply,mul_one,Columns.frozen]
  have hw : D.family.scale ⌊a*‖Q x‖⌋₊ * ‖(Q x)⁻¹‖ ≤ 1/2 := by
    rw [norm_inv]
    exact Slow.scale_optimal hp ha' ha.le hi
  have hv := Columns.approximate D.family hy hz.1 hz.2 hw K
  rw [Complex.norm_exp,Complex.neg_re,← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one,
    show ((K:ℝ)+1)*(-(Q x).re) = -((K:ℝ)+1)*(Q x).re by ring] at hv
  have hk := (Slow.half_optimal a ‖Q x‖).trans (Real.exp_le_exp.mpr
    (show -a/2*‖Q x‖ ≤ -(a/4)*‖Q x‖ by nlinarith [norm_nonneg (Q x)]))
  have h₁ : D.B+2*D.L.radius ≤ C := le_max_left _ _
  have h₂ : 4*D.L.radius*((K:ℝ)+2) ≤ C := le_max_right _ _
  refine ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hx.2 hv)).trans ?_
  simp only [show D.family.M = D.L.radius from rfl]
  linarith only [mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-(a/4)*‖Q x‖)).le,
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (1+‖Q x‖)^(K+1)*Real.exp (-((K:ℝ)+1)*(Q x).re)),
    mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 2*D.L.radius)]
end Data
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Optimal
section -- module Hilbert16.Transfer.Layer.Model
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
namespace Data
variable {J : Set Y} (D : Data J) {y : Y} {z w : ℂ}
open Flags
variable [CompleteSpace Y] {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {bg : Fin (n+1) → Y → ℂ} {r : Fin (n+1)} {c : Fin (n+1) → ℝ} {ρ : ℝ} {a : Y → ℂ}
  (hr : L.dep r) (hc : ∀ j < r, c j ≠ 0 → L.dep j) (hp : 0 < ρ)
  (ha : AnalyticOnNhd ℂ a J) (hb : ∀ j, AnalyticOnNhd ℂ (bg j) J)
public def model : L.Model bg J where
  r := r
  c := c
  γ := 1
  ρ := ρ
  pos := one_pos
  rate := hp
  dep := hr
  support := hc
  a := a
  endpt := D.endpt
  g := Columns.columns D.family
  E := fun _ => D.family.cutoff hp
  background := hb
  affine := ha
  analytic := fun k v _ m => Columns.analytic D.family k v m
  bound := fun k v _ m _ hy => Columns.bound D.family k v m hy
  endpoint u Q h hu := by
    obtain ⟨_,hs,_,hu⟩ := hu
    have ht := hu.mono fun _ hx => hs hx
    exact ⟨⟨D.L.radius,(D.eventually_endpoint h ht).mono fun _ hx => ⟨hx.analytic,hx.norm⟩⟩,
      D.approximates h ht⟩
theorem certified [l.NeBot] : ∃ T : Tree n Y (n+1),
    T.root = (D.model hr hc hp ha hb).value ∧ L.Certified bg J T le_rfl ∧
    ∀ᶠ A in atTop, L.HoloAll A bg J T.root :=
  (D.model hr hc hp ha hb).certified
end Data
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Model
section -- module Hilbert16.Transfer.Layer.Germ
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
public def spine (y : Y) : Set (Phase (Param Y)) :=
  ((({y} ×ˢ closedBall 0 2) ×ˢ {0}) ×ˢ range clock) ×ˢ (closedBall 0 2 ×ˢ closedBall 0 2)
omit [NormedSpace ℂ Y] in
lemma compact_spine (y : Y) : IsCompact (spine y) :=
  (((isCompact_singleton.prod (isCompact_closedBall _ _)).prod isCompact_singleton).prod
    (isCompact_range clock.continuous)).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
omit [NormedSpace ℂ Y] in
lemma near_spine {y₀ : Y} {p : Param Y} {r : ℝ} (hy : dist p.1.1 y₀ ≤ r) (hv : ‖p.1.2‖ ≤ 2)
    (hw : ‖p.2‖ ≤ r) {s a b : ℂ} (hs : s ∈ Slow.tube r) (ht : Good a b) :
    ∃ x ∈ spine y₀, dist ((p,s),a,b) x ≤ r := by
  obtain ⟨t,ht'⟩ := mem_iUnion.mp hs
  refine ⟨((((y₀,p.1.2),0),clock t),a,b),
    ⟨⟨⟨⟨rfl,mem_closedBall_zero_iff.mpr hv⟩,rfl⟩,mem_range_self _⟩,
      mem_closedBall_zero_iff.mpr ht.lhs.le,mem_closedBall_zero_iff.mpr ht.rhs.le⟩,?_⟩
  have hr := (norm_nonneg _).trans hw
  simp only [Prod.dist_eq,dist_self,dist_zero_right,max_le_iff]
  exact ⟨⟨⟨⟨hy,hr⟩,hw⟩,ht'.le⟩,hr⟩
public def origin (x : Phase (Param Y) × ℂ) : Phase (Param Y) × ℂ := ((x.1.1,0,0),x.2)
public structure Germ (y₀ : Y) (W : Phase (Param Y) × ℂ → ℂ) (input : Param Y → ℂ) : Prop where
  initial : ∀ x ∈ spine y₀, AnalyticAt ℂ input x.1.1 ∧ input x.1.1 = 0
  hol : ∀ x ∈ spine y₀, AnalyticAt ℂ W (x,0)
  value : ∀ x ∈ spine y₀, W (x,0) = 0
  slope : ∀ x ∈ spine y₀, ODE.slope W (x,0) = 0
  vanishes : ∀ x ∈ spine y₀, ∀ᶠ w in 𝓝 (x,0), W (origin w) = 0
variable {y₀ : Y} {W : Phase (Param Y) × ℂ → ℂ} {input : Param Y → ℂ} (h : Germ y₀ W input)
include h
lemma Germ.margins : ∃ R > (0:ℝ), ∃ r > (0:ℝ), r ≤ 1 ∧ ∀ x ∈ spine y₀,
    ∀ u, dist u x ≤ r → AnalyticAt ℂ input u.1.1 ∧ ‖input u.1.1‖ ≤ R/4 ∧ ‖W (u,0)‖ ≤ R/400 ∧
      ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ W (u,z) ∧ ‖ODE.slope W (u,z)‖ ≤ 1/400 ∧ W (origin (u,z)) = 0 := by
  have hc : IsCompact (spine y₀ ×ˢ {(0:ℂ)}) := (compact_spine _).prod isCompact_singleton
  have hj (u) (hu : u ∈ spine y₀ ×ˢ {(0:ℂ)}) : ∀ᶠ w in 𝓝 u,
      AnalyticAt ℂ W w ∧ ‖ODE.slope W w‖ ≤ 1/400 ∧ W (origin w) = 0 := by
    rcases u with ⟨x,z⟩
    obtain ⟨hx,rfl⟩ := hu
    have he := h.hol x hx
    have hs : ‖ODE.slope W (x,0)‖ < 1/400 := by rw [h.slope x hx]; norm_num
    exact he.eventually_analyticAt.and
      ((((slope_hol he).continuousAt.norm.eventually_lt continuousAt_const hs).mono (fun _ h => h.le)).and (h.vanishes _ hx))
  obtain ⟨R,hR,hgood⟩ := Slow.compact_margin hc hj
  have hi (x) (hx : x ∈ spine y₀) : ∀ᶠ u in 𝓝 x,
      AnalyticAt ℂ input u.1.1 ∧ ‖input u.1.1‖ ≤ R/4 ∧ ‖W (u,0)‖ ≤ R/400 := by
    obtain ⟨ha,h₀⟩ := h.initial x hx
    have hk : ContinuousAt (fun u : Phase (Param Y) => u.1.1) x := continuousAt_fst.fst
    have hv : ContinuousAt (fun u => W (u,0)) x :=
      (h.hol _ hx).continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
    filter_upwards [hk.eventually ha.eventually_analyticAt,
      (ha.continuousAt.comp_of_eq hk rfl).norm.eventually_lt continuousAt_const (by simp [h₀,hR] : ‖input x.1.1‖ < R/4),
      hv.norm.eventually_lt continuousAt_const (by simp [h.value x hx,hR] : ‖W (x,0)‖ < R/400)]
      with u hu ha hb using ⟨hu,ha.le,hb.le⟩
  obtain ⟨r,hr,ht⟩ := Slow.compact_margin (compact_spine _) hi
  refine ⟨R,hR,min (min r R) 1,lt_min (lt_min hr hR) one_pos,min_le_right _ _,fun x hx u hu => ?_⟩
  have hu' := hu.trans (min_le_left _ _)
  obtain ⟨ha,hb,hc⟩ := ht _ hx _ (hu'.trans (min_le_left _ _))
  exact ⟨ha,hb,hc,fun z hz => hgood (x,0) ⟨hx,rfl⟩ (u,z) (by
    rw [Prod.dist_eq,dist_zero_right]; exact max_le (hu'.trans (min_le_right _ _)) hz)⟩
theorem Germ.exists_data :
    ∃ d > (0:ℝ), ∃ D : Data (ball y₀ d), D.L.field = W ∧ D.L.input = input := by
  obtain ⟨R,hR,r,hr,hr',hm⟩ := h.margins
  let L : Law (Param Y) := ⟨input,Prod.snd,fun p => p.1.2,W,r,R,hr,hr',hR⟩
  let C := max L.cost (2/r)
  have hi (p : Param Y) (hy : dist p.1.1 y₀ ≤ r) (hv : ‖p.1.2‖ ≤ 2) (hw : ‖p.2‖ ≤ r) : L.Valid p := by
    have hz : Good 0 0 := .unit (by norm_num) (by norm_num)
    have hg {s a b} (hs : s ∈ Slow.tube r) (ht : Good a b) :
        AnalyticAt ℂ input p ∧ ‖input p‖ ≤ R/4 ∧ ‖W (((p,s),a,b),0)‖ ≤ R/400 ∧
        ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ W (((p,s),a,b),z) ∧ ‖ODE.slope W (((p,s),a,b),z)‖ ≤ 1/400 ∧
          W (((p,s),0,0),z)=0 := by
      obtain ⟨x,hx,he⟩ := near_spine hy hv hw hs ht
      exact hm _ hx _ he
    have hl {s a b z w} (hs : s ∈ Slow.tube r) (ht : Good a b) (h₁ : ‖z‖ ≤ R) (h₂ : ‖w‖ ≤ R) :
        ‖W (((p,s),a,b),z)-W (((p,s),a,b),w)‖ ≤ (1/400)*‖z-w‖ :=
      Slow.slope_lip (fun z hz => ⟨((hg hs ht).2.2.2 z hz).1,((hg hs ht).2.2.2 z hz).2.1⟩) h₁ h₂
    have h₀ := hg (Slow.tube_zero hr) hz
    refine ⟨h₀.1,analyticAt_snd,analyticAt_snd.comp analyticAt_fst,h₀.2.1,hv,
      fun hs ht he => ((hg hs ht).2.2.2 _ he).1,?_,fun hs he => ((hg hs hz).2.2.2 _ he).2.2,?_⟩
    · intro s a b z hs ht he
      have hk := hl hs ht he (w := 0) (by simpa using hR.le)
      rw [sub_zero] at hk
      change ‖z‖ ≤ R at he
      change ‖W _‖ ≤ R/200
      linarith [(hg hs ht).2.2.1,norm_sub_norm_le (W (((p,s),a,b),z)) (W (((p,s),a,b),0))]
    intro s a b z w hs ht h₁ h₂
    exact (hl hs ht h₁ h₂).trans (by linarith [norm_nonneg (z-w)])
  have ht (u) (hu : u ∈ ext (ball y₀ r)) (w : ℂ) (hw : C*‖w‖ ≤ 1) : ∀ᶠ p in 𝓝 (u,w), L.Valid p := by
    have hv : ‖u.2‖ < 2 := (mem_closedBall_zero_iff.mp hu.2).trans_lt (by norm_num)
    have hw' : ‖w‖ < r := by
      have hk := (mul_le_mul_of_nonneg_right (le_max_right L.cost (2/r)) (norm_nonneg w)).trans hw
      rw [div_mul_eq_mul_div,div_le_one hr] at hk
      linarith
    filter_upwards [continuousAt_fst.fst.eventually (isOpen_ball.eventually_mem hu.1),
      continuousAt_fst.snd.norm.eventually_lt continuousAt_const hv,
      continuousAt_snd.norm.eventually_lt continuousAt_const hw'] with x hx hv hw
    exact hi x hx.le hv.le hw.le
  exact ⟨r,hr,⟨L,C,le_max_left _ _,rfl,rfl,ht⟩,rfl,rfl⟩
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Germ
section -- module Hilbert16.Transfer.Layer.Profiles
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {I : Type} [Fintype I]
public structure Weights (I : Type) where
  endAt : I → Bool
  power : I → ℕ
  nonzero : ∀ i, power i ≠ 0
namespace Weights
variable (T : Weights I) {a : Y → ℂ} {W : (Y × ℂ) × (I → ℂ) × ℂ → ℂ}
  {e : Y → I → ℂ} {y₀ : Y}
public def layers (e : Y → I → ℂ) (x : Phase (Param Y)) (i : I) :=
  e x.1.1.1.1 i * (if T.endAt i then x.2.2 else x.2.1)^T.power i
public def pull (e : Y → I → ℂ) (x : Phase (Param Y) × ℂ) :=
  ((x.1.1.1.1.1,x.1.1.2),T.layers e x.1,x.2)
public def start (a : Y → ℂ) (p : Param Y) := a p.1.1
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I] in
lemma layers_zero (e : Y → I → ℂ) (u : Param Y × ℂ) : T.layers e (u,0,0) = 0 := by
  ext i
  simp [layers,T.nonzero]
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I] in
lemma layers_path (e : Y → I → ℂ) (p : Param Y) (q t : ℂ) (i : I) :
    T.layers e (path p q t) i = e p.1.1 i *
      Complex.exp (-(T.power i:ℂ)*q*(if T.endAt i then 1-t else t)) := by
  rw [layers,path_eq]
  split_ifs <;> rw [← Complex.exp_nat_mul] <;> ring_nf
lemma pull_hol {x : Phase (Param Y) × ℂ} (he : AnalyticAt ℂ e x.1.1.1.1.1) :
    AnalyticAt ℂ (T.pull e) x := by
  have h : AnalyticAt ℂ (fun x : Phase (Param Y) × ℂ => x.1.1.1.1.1) x :=
    analyticAt_fst.comp (analyticAt_fst.comp (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)))
  have hs : AnalyticAt ℂ (fun x : Phase (Param Y) × ℂ => x.1.1.2) x :=
    analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  have ha : AnalyticAt ℂ (fun x : Phase (Param Y) × ℂ => x.1.2) x := analyticAt_snd.comp analyticAt_fst
  refine (h.prod hs).prod ((AnalyticAt.pi (fun i => ?_)).prod analyticAt_snd)
  have hi := ((ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ).analyticAt _).comp (he.comp_of_eq h rfl)
  unfold layers
  split_ifs
  · exact hi.mul ((analyticAt_snd.comp ha).fun_pow _)
  exact hi.mul ((analyticAt_fst.comp ha).fun_pow _)
theorem germ (he : AnalyticAt ℂ e y₀) (he₀ : e y₀ = 0) (ha : AnalyticAt ℂ a y₀) (ha₀ : a y₀ = 0)
    (hw : ∀ t : Time, AnalyticAt ℂ W ((y₀,clock t),0,0))
    (h₀ : ∀ t : Time, ∀ᶠ u in 𝓝 ((y₀,clock t),(0:ℂ)), W (u.1,0,u.2) = 0) :
    Germ y₀ (W ∘ T.pull e) (start a) := by
  have hy {x : Phase (Param Y)} (hx : x ∈ spine y₀) : x.1.1.1.1 = y₀ := hx.1.1.1.1
  have hl {x : Phase (Param Y)} (hx : x ∈ spine y₀) : T.layers e x = 0 := by
    ext i
    simp [layers,hy hx,he₀]
  have hs {x : Phase (Param Y)} (hx : x ∈ spine y₀) : ∃ t : Time, clock t = x.1.2 := hx.1.2
  have hg {x : Phase (Param Y)} (hx : x ∈ spine y₀) : AnalyticAt ℂ (W ∘ T.pull e) (x,0) := by
    obtain ⟨t,ht⟩ := hs hx
    exact (hw t).comp_of_eq (T.pull_hol (x := (x,0)) (by simpa [hy hx] using he)) (by simp [pull,hy hx,hl hx,ht])
  have hv {x : Phase (Param Y)} (hx : x ∈ spine y₀) : (fun z => (W ∘ T.pull e) (x,z)) =ᶠ[𝓝 0] 0 := by
    obtain ⟨t,ht⟩ := hs hx
    have hu : ContinuousAt (fun z : ℂ => ((y₀,clock t),z)) 0 := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hu.eventually (h₀ t)] with z hz
    simpa [pull,hy hx,hl hx,ht] using hz
  refine ⟨?_,fun _ hx => hg hx,fun _ hx => (hv hx).self_of_nhds,?_,?_⟩
  · intro x hx
    exact ⟨ha.comp_of_eq (analyticAt_fst.comp analyticAt_fst) (hy hx),by simp [start,hy hx,ha₀]⟩
  · intro x hx
    rw [← (slope_deriv (hg hx)).deriv,(hv hx).deriv_eq]
    simp
  intro x hx
  obtain ⟨t,ht⟩ := hs hx
  let b := fun w : Phase (Param Y) × ℂ => ((w.1.1.1.1.1,w.1.1.2),w.2)
  have hb : Tendsto b (𝓝 (x,0)) (𝓝 ((y₀,clock t),0)) := by
    have hc : Continuous b := by unfold b; fun_prop
    simpa [b,hy hx,ht] using hc.tendsto (x,0)
  filter_upwards [hb.eventually (h₀ t)] with w hw
  simpa [origin,pull,T.layers_zero,b] using hw
end Weights
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Profiles
section -- module Hilbert16.Interior.LinkGrid
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Transfer
variable {n : ℕ}
theorem common {I : Type} [Fintype I] (r : I → ℝ) (h : ∀ i, Bridge.rational (r i)) (hp : ∀ i, 0 < r i) :
    ∃ s > (0:ℝ), ∃ k : I → ℕ, ∀ i, 0 < k i ∧ r i = k i*s := by
  classical
  choose q hq using h
  let d := ∏ i, (q i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (q i).den_pos
  have hR : (0:ℝ) < d := by exact_mod_cast hd
  have he (i) : ∃ k : ℕ, 0 < k ∧ r i = k*(d:ℝ)⁻¹ := by
    obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
    change d = (q i).den*a at ha
    have hz : r i*d = ((q i).num*(a:ℤ):ℤ) := by
      have h₀ : ((q i).den:ℝ) ≠ 0 := by exact_mod_cast (q i).den_pos.ne'
      rw [hq i,Rat.cast_def,ha,Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ h₀,Int.cast_mul,Int.cast_natCast]
    let j := (q i).num*(a:ℤ)
    have hj : 0 < j := by exact_mod_cast hz ▸ mul_pos (hp i) hR
    refine ⟨j.toNat,by omega,(eq_mul_inv_iff_mul_eq₀ hR.ne').mpr ?_⟩
    rw [hz]
    exact_mod_cast (Int.toNat_of_nonneg hj.le).symm
  choose k hk using he
  exact ⟨(d:ℝ)⁻¹,inv_pos.mpr hR,k,hk⟩
public structure Unit (E : Profile n) where
  s : ℝ
  pos : 0 < s
  k : Fin n → ℕ
  positive : ∀ i, 0 < k i
  rate : ∀ i, E.r i = k i*s
theorem unit {E : Profile n} (h : Bridge.listed E) : Nonempty (Unit E) := by
  obtain ⟨s,hs,k,hk⟩ := common E.r h E.positive
  exact ⟨⟨s,hs,k,fun i => (hk i).1,fun i => (hk i).2⟩⟩
namespace Unit
variable {E : Profile n} (G : Unit E)
public def weights : Layer.Weights (Fin n) := ⟨fun i => !E.endAt i,G.k,fun i => (G.positive i).ne'⟩
theorem path {Y : Type} {v : Y → Fin n → ℂ} {y : Layer.Param Y} {a : Amplitudes n}
    (ha : ∀ i, v y.1.1 i = a i) (L t : ℝ) :
    G.weights.layers v (Layer.path y (↑(G.s*L)) t) = fun i => (E.val a L t i:ℂ) := by
  ext i
  rw [Layer.Weights.layers_path,ha]
  unfold Profile.val layer
  rw [G.rate]
  cases h : E.endAt i <;> simp [weights,h,side,Complex.ofReal_exp,mul_assoc]
end Unit
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkGrid
section -- module Hilbert16.Interior.LinkDamping
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Interior.Links.Relax
open Dulac
variable {Q : Type} {n : ℕ} (B : Damped Q n) (E : Profile n)
public abbrev V := Damped.Independent
public abbrev Point (Q : Type) (n : ℕ) := V Q n × ℝ
public abbrev Coord (Q : Type) (n : ℕ) := Q × Amplitudes n × ℝ
public def force (w : Coord Q n × Plane) :=
  w.1.2.2*(B.f (w.1.1,B.layers.val w.1.2.1 w.1.2.2 w.2.1,w.2.2) - B.f (w.1.1,0,w.2.2))
theorem velocity (hb : B.weighted = false) (x : V Q n) (t z : ℝ) :
    B.F (x,t,z) = -x.2.2.2*z + force B ((x.1,x.2.1,x.2.2.1),t,z) := by
  simp [Damped.F,Damped.encode,Damped.model,Model.field,Model.tensor,Model.reset,hb,Box.drop,force]
public def flip (e : Bool) : Profile n := { E with endAt := fun i => if e then !E.endAt i else E.endAt i }
public def adjust (e : Bool) (a : Amplitudes n) (L : ℝ) : Amplitudes n :=
  fun i => if e then a i*Real.exp (-(E.r i*L)) else a i
theorem flipped (e : Bool) (a : Amplitudes n) (L t : ℝ) :
    (flip E e).val (adjust E e a L) (if e then -L else L) t = E.val a L t := by
  cases e
  · rfl
  funext i
  simp only [Profile.val,flip,adjust,↓reduceIte,layer,mul_assoc,← Real.exp_add]
  cases E.endAt i <;> simp only [Bool.not_true,Bool.not_false,side,Bool.false_eq_true,↓reduceIte] <;>
    congr 2 <;> ring
public def signed (e : Bool) : Model Q n :=
  { B.model with profiles := flip B.layers e, base := fun v => v.2.2.2 }
public def param (e b : Bool) (w : V Q n) : Args Q n :=
  let L := w.2.2.1
  let W := w.2.2.2
  (w.1,adjust B.layers e w.2.1 L,![if e then -L else L, if b then -W else 0, 0,
    if e then -1 else 1, if b then 0 else W])
theorem fields (hb : B.weighted = false) (e b : Bool) (x : V Q n × Plane) :
    (signed B e).field (param B e b x.1,x.2) = B.F x := by
  obtain ⟨y,t,z⟩ := x
  rw [velocity B hb]
  simp [force,param,signed,Damped.model,Model.field,Model.tensor,Model.reset,hb,Box.drop,flipped]
  cases e <;> cases b <;> simp
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]
theorem regular (e : Bool) {K : Set Q} {ρ R : ℝ} (h : B.Regular K ρ R) :
    (signed B e).Regular K ρ R :=
  ⟨fun _ _ => analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd),(B.regular h).2⟩
theorem analytic (e b : Bool) (w : V Q n) : AnalyticAt ℝ (param B e b) w := by
  have hL : AnalyticAt ℝ (fun u : V Q n => u.2.2.1) w := analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have hW : AnalyticAt ℝ (fun u : V Q n => u.2.2.2) w := analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  have hA : AnalyticAt ℝ (fun u : V Q n => u.2.1) w := analyticAt_fst.comp analyticAt_snd
  have ha : AnalyticAt ℝ (fun u : V Q n => adjust B.layers e u.2.1 u.2.2.1) w := by
    cases e
    · exact hA
    exact AnalyticAt.pi fun i => (analyticAt_pi_iff.mp hA i).mul ((analyticAt_const.mul hL).neg.rexp')
  refine analyticAt_fst.prod (ha.prod (analyticAt_pi_iff.mpr ?_))
  intro i
  fin_cases i <;>
    first | exact analyticAt_const | (cases e <;> cases b <;> simp <;>
      first | exact hL | exact hW | exact hL.neg | exact hW.neg | exact analyticAt_const)
theorem signed_solves (hb : B.weighted = false) (e b : Bool) {w : Point Q n}
    {z : ℝ → ℝ} (h : Solves (signed B e).field (param B e b w.1,w.2) z) : Solves B.F w z := by
  refine ⟨h.1,fun t ht => ?_⟩
  obtain ⟨hd,ha⟩ := h.2 _ ht
  refine ⟨hd.congr_deriv (fields B hb e b (w.1,t,z t)),?_⟩
  exact (ha.comp_of_eq (((analytic B e b _).comp analyticAt_fst).prod analyticAt_snd) rfl).congr
    (.of_forall (fields B hb e b))
end Hilbert16.Interior.Links.Relax
end
end -- module Hilbert16.Interior.LinkDamping
section -- module Hilbert16.Interior.LinkLayers
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links
open Transfer
variable {Q Y : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
  (A : RealForm Q Y) {n : ℕ} {E : Profile n} (G : Unit E)
public abbrev Param (Q : Type) (n : ℕ) := Q × (Fin n → ℝ) × ℝ
public abbrev ComplexParam (Y : Type) (n : ℕ) := Y × (Fin n → ℂ) × ℂ
public abbrev Phase (Q : Type) (n : ℕ) := (Q × ℝ) × (Fin n → ℝ) × ℝ
public abbrev Shift (Y : Type) (n : ℕ) := (Y × ℂ) × (Fin n → ℂ) × ℂ
public def param (n : ℕ) : RealForm (Param Q n) (ComplexParam Y n) :=
  A.prod ((RealForm.scalar.pi _).prod RealForm.scalar)
public def phase (n : ℕ) : RealForm (Phase Q n) (Shift Y n) :=
  (A.prod RealForm.scalar).prod ((RealForm.scalar.pi _).prod RealForm.scalar)
public def current (w : Shift (ComplexParam Y n) n) : Shift Y n := ((w.1.1.1,w.1.2),w.2)
public def reset (w : Shift (ComplexParam Y n) n) : Shift Y n := ((w.1.1.1,w.1.2),0,w.2.2)
variable (R : Phase Q n → ℝ)
public def W (w : Shift (ComplexParam Y n) n) :=
  ((phase A n).extension R (current w)-(phase A n).extension R (reset w))/(G.s:ℂ)
public def initial (w : ComplexParam Y n) := w.2.2
public def amplitudes (w : ComplexParam Y n) := w.2.1
theorem germ {p : Q} (h : ∀ t ∈ Time, AnalyticAt ℝ R ((p,t),0,0)) :
    Layer.Germ (A.toC p,0,0) (W A G R ∘ G.weights.pull amplitudes) (Layer.Weights.start initial) := by
  refine G.weights.germ (analyticAt_fst.comp analyticAt_snd) rfl (analyticAt_snd.comp analyticAt_snd) rfl ?_ ?_
  · intro t
    let x : Shift (ComplexParam Y n) n := (((A.toC p,0,0),ODE.clock t),0,0)
    have hg : AnalyticAt ℂ (fun w : Shift (ComplexParam Y n) n => (w.1.1.1,w.1.2)) x :=
      (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)).prod (analyticAt_snd.comp analyticAt_fst)
    have ha := ((phase A n).extended (h t t.2)).1
    have hk : (phase A n).toC ((p,t),0,0) = ((A.toC p,ODE.clock t),0,0) := by
      change ((A.toC p,ODE.clock t),_,_) = _
      simp
    rw [hk] at ha
    exact ((ha.comp_of_eq (hg.prod analyticAt_snd) rfl).sub
      (ha.comp_of_eq (hg.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd))) rfl)).div
        analyticAt_const (by exact_mod_cast G.pos.ne')
  intro t
  exact .of_forall fun _ => by simp [W,current,reset]
public abbrev Data (J : Set (ComplexParam Y n)) := Layer.Data J
theorem data {p : Q} (h : ∀ t ∈ Time, AnalyticAt ℝ R ((p,t),0,0)) :
    ∃ d > (0:ℝ), ∃ D : Data (ball (A.toC p,0,0) d),
      D.L.field = W A G R ∘ G.weights.pull amplitudes ∧ D.L.input = Layer.Weights.start initial :=
  (germ A G R h).exists_data
variable {J : Set (ComplexParam Y n)} {D : Data J}
theorem velocity (he : D.L.field = W A G R ∘ G.weights.pull amplitudes)
    (L : ℝ) (y : Param Q n) (s z : ℝ)
    (h : AnalyticAt ℝ R ((y.1,s),E.val y.2.1 L s,z)) (h₀ : AnalyticAt ℝ R ((y.1,s),0,z)) :
    D.velocity ((↑(G.s*L),(param A n).toC y),s,z) =
      (↑(L*(R ((y.1,s),E.val y.2.1 L s,z)-R ((y.1,s),0,z))):ℂ) := by
  let w := Layer.Data.arg (↑(G.s*L),(param A n).toC y)
  let v := G.weights.pull amplitudes (Layer.path w (↑(G.s*L)) s,z)
  have ht : current v = (phase A n).toC ((y.1,s),E.val y.2.1 L s,z) := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact G.path (fun _ => rfl) L s
  have hz : reset v = (phase A n).toC ((y.1,s),0,z) := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact (map_zero (RealForm.scalar.pi (Fin n)).toC).symm
  rw [Layer.Data.velocity,he]
  change (↑(G.s*L):ℂ) * W A G R v = _
  rw [W,ht,hz,((phase A n).extended h).2,((phase A n).extended h₀).2]
  have hn : (G.s:ℂ) ≠ 0 := by exact_mod_cast G.pos.ne'
  push_cast
  field_simp
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkLayers
section -- module Hilbert16.Interior.LinkEquation
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links
open Transfer
variable {Q Y : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
  (A : RealForm Q Y) {n : ℕ} {E : Profile n} (G : Unit E) (R : Phase Q n → ℝ)
  {J : Set (ComplexParam Y n)} (D : Data J)
theorem real_domain {X : Type} {l : Filter X} {V : X → ℝ} (h : Tendsto V l atTop) :
    One.Domain l (fun x => (V x:ℂ)) := by
  refine One.Domain.build h ?_ zero_lt_one (.of_forall fun x => by simp)
  intro c hc
  refine ⟨Real.log c⁻¹,?_⟩
  filter_upwards [h.eventually_ge_atTop 0] with x hx
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,neg_mul,sub_neg_eq_add,Real.exp_add,
    Real.exp_log (inv_pos.mpr hc),le_inv_mul_iff₀ hc]
  linarith [Real.add_one_le_exp (c*V x)]
omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
theorem uniform [CompleteSpace Y] :
    ∃ N > (0:ℝ), ∀ L > N, ∀ y ∈ J, D.Endpoint (↑(G.s*L)) y := by
  let X := ℝ × J
  let l := Filter.comap (Prod.fst : X → ℝ) atTop
  have hv : Tendsto (fun x : X => G.s*x.1) l atTop := tendsto_comap.const_mul_atTop G.pos
  have h := D.eventually_endpoint (real_domain hv) (u := fun x : X => x.2.val) (.of_forall fun x => x.2.2)
  obtain ⟨U,hU,he⟩ := Filter.mem_comap.mp h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hU
  exact ⟨max N 1,lt_max_of_lt_right zero_lt_one,fun L hL y hy =>
    he (a := (L,⟨y,hy⟩)) (hN L ((le_max_left ..).trans hL.le))⟩
public def pure (E : Profile n) (R : Phase Q n → ℝ) (L : ℝ) (y : Param Q n) (t z : ℝ) :=
  L*(R ((y.1,t),E.val y.2.1 L t,z)-R ((y.1,t),0,z))
theorem agreement (he : D.L.field = W A G R ∘ G.weights.pull amplitudes)
    (hi : D.L.input = Layer.Weights.start initial) {L : ℝ} {y : Param Q n} {z : ℝ → ℝ}
    (h : D.Endpoint (↑(G.s*L)) ((param A n).toC y)) (hz : z 0 = y.2.2)
    (ht : ∀ t ∈ Time, |z t| ≤ D.L.radius ∧ HasDerivAt z (pure E R L y t (z t)) t ∧
      AnalyticAt ℝ R ((y.1,t),E.val y.2.1 L t,z t) ∧ AnalyticAt ℝ R ((y.1,t),0,z t)) :
    D.endpt (↑(G.s*L),(param A n).toC y) = z 1 := by
  refine h.eq (f := fun t => (z t:ℂ)) ?_ ?_ ?_
  · rw [Layer.Data.input,hi,hz]; rfl
  · intro t
    simpa using (ht t t.2).1
  intro t
  obtain ⟨_,hd,h₁,h₀⟩ := ht t t.2
  change HasDerivAt _ (D.velocity ((↑(G.s*L),(param A n).toC y),((t:ℝ):ℂ),↑(z t))) _
  rw [velocity A G R he L y t _ h₁ h₀]
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ hd
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkEquation
section -- module Hilbert16.Interior.LinkModel
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links
open Transfer
variable {Q Y : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
  [CompleteSpace Y] {n : ℕ}
public def coordinates (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    RealForm X (Fin (Module.finrank ℝ X) → ℂ) :=
  (RealForm.scalar.pi _).pull (ContinuousLinearEquiv.ofFinrankEq (by simp))
public structure Passage (A : RealForm Q Y) (E : Profile n) (R : Phase Q n → ℝ) (p : Q) where
  grid : Unit E
  d : ℝ
  D : Data (ball (A.toC p,0,0) d)
  ε : ℝ
  pos : 0 < ε
  inside : ∀ w : Param Q n, dist w (p,0,0) ≤ ε → (param A n).toC w ∈ ball (A.toC p,0,0) d
  regular : ∀ w : Param Q n, dist w (p,0,0) ≤ ε → ∀ t ∈ Time, AnalyticAt ℝ R ((w.1,t),w.2)
  field : D.L.field = W A grid R ∘ grid.weights.pull amplitudes
  input : D.L.input = Layer.Weights.start initial
  small : ε ≤ D.L.radius
  threshold : ℝ
  positive : 0 < threshold
  actual : ∀ L > threshold, ∀ y ∈ ball (A.toC p,0,0) d, D.Endpoint (↑(grid.s*L)) y
variable (A : RealForm Q Y) {E : Profile n} {R : Phase Q n → ℝ} {p : Q}
theorem passage (h : Bridge.listed E) (hr : ∀ t ∈ Time, AnalyticAt ℝ R ((p,t),0,0)) :
    Nonempty (Passage A E R p) := by
  obtain ⟨G⟩ := unit h
  obtain ⟨d,hd,D,hf,hi⟩ := data A G R hr
  obtain ⟨N,hN,he⟩ := uniform G D
  have hc : ∀ᶠ w : Param Q n in 𝓝 (p,0,0), ∀ t ∈ Time, AnalyticAt ℝ R ((w.1,t),w.2) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    exact ((continuousAt_fst.fst.prodMk continuousAt_snd).prodMk continuousAt_fst.snd).eventually
      (hr t ht).eventually_analyticAt
  have hm : (param A n).toC (p,0,0) ∈ ball (A.toC p,0,0) d := by
    change (A.toC p,(RealForm.scalar.pi (Fin n)).toC 0,RealForm.scalar.toC 0) ∈ _
    simpa using hd
  have hb := (param A n).toC.continuous.continuousAt.eventually (isOpen_ball.eventually_mem hm)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hb.and hc)
  let ε := min (r/2) D.L.radius
  have hk : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  exact ⟨⟨G,d,D,ε,lt_min (half_pos hr) D.L.rpos,fun _ h' => (h (h'.trans_lt hk)).1,
    fun _ h' => (h (h'.trans_lt hk)).2,hf,hi,min_le_right _ _,N,hN,he⟩⟩
omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
theorem small_param {y : Param Q n} {d : ℝ} :
    dist y (p,0,0) ≤ d ↔ dist y.1 p ≤ d ∧ ‖y.2.1‖ ≤ d ∧ |y.2.2| ≤ d := by
  simp only [Prod.dist_eq,max_le_iff,dist_zero_right,Real.norm_eq_abs]
variable {A} (H : Passage A E R p)
public def Passage.endpoint (L : ℝ) (y : Param Q n) := H.D.endpt (↑(H.grid.s*L),(param A n).toC y)
omit [CompleteSpace Y] in
theorem Passage.read {L : ℝ} {y : Param Q n} (hL : H.threshold < L) (hy : dist y (p,0,0) ≤ H.ε)
    {z : ℝ → ℝ} (hi : z 0 = y.2.2)
    (he : ∀ t ∈ Time, |z t| ≤ H.ε ∧ HasDerivAt z (pure E R L y t (z t)) t) :
    H.endpoint L y = z 1 := by
  refine agreement A H.grid R H.D H.field H.input (H.actual L hL _ (H.inside _ hy)) hi ?_
  intro t ht
  obtain ⟨hb,hd⟩ := he t ht
  have hh := small_param.mp hy
  have ha := (E.norm_val_le y.2.1 (H.positive.trans hL).le ht).trans hh.2.1
  have hk (a : Amplitudes n) (h : ‖a‖ ≤ H.ε) := H.regular (y.1,a,z t) (small_param.mpr ⟨hh.1,h,hb⟩) t ht
  exact ⟨hb.trans H.small,hd,hk _ ha,hk 0 (by simpa using H.pos.le)⟩
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkModel
section -- module Hilbert16.Interior.LinkAffine
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Elimination Flags
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)
public structure Affine (f : C.box.Scalar) where
  a : Fin (C.n+1) → ℝ
  support : ∀ i, a i ≠ 0 → C.layout.dep i
  u : C.box.Y →L[ℝ] ℝ
  c : ℝ
  equal : ∀ w, f w = (∑ i, a i * C.scales i w)+(u w.2+c)
theorem affine_span {f : (Fin n → ℝ) → ℝ} (h : f ∈ Submodule.span ℝ (↑C.first.nodes : Set _)) :
    Nonempty (Affine C (f ∘ C.back)) := by
  classical
  induction h using Submodule.span_induction with
  | zero => exact ⟨⟨0,by simp,0,0,by simp⟩⟩
  | mem v hv =>
    rcases Finset.mem_union.mp hv with hs|ho
    · have h := C.logged hs
      obtain ⟨i,hi⟩ := C.layout.index.surjective ⟨v,C.layout.valid.dep h⟩
      have he : C.layout.scale i = v := congrArg Subtype.val hi
      refine ⟨⟨Pi.single i 1,fun j hj => ?_,0,0,fun w => ?_⟩⟩
      · have he' : j = i := by by_contra hn; simp [hn] at hj
        subst j
        change C.layout.scale i ∈ C.frame.dependent
        rwa [he]
      simp [Pi.single_apply,ite_mul,Flagged.scales,he]
    obtain ⟨u,c,h⟩ := C.affine (Submodule.subset_span (mem_insert_of_mem _ (C.reached.ordinary ho)))
    exact ⟨⟨0,by simp,u,c,by simpa using h⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨A⟩ := hx
    obtain ⟨B⟩ := hy
    refine ⟨⟨A.a+B.a,fun i hi => ?_,A.u+B.u,A.c+B.c,fun w => ?_⟩⟩
    · by_cases hh : A.a i = 0
      · exact B.support _ (by simpa [hh] using hi)
      exact A.support _ hh
    change (x ∘ C.back) w+(y ∘ C.back) w = _
    simp only [A.equal,B.equal,Pi.add_apply,add_apply,add_mul,Finset.sum_add_distrib]
    ring
  | smul c x _ hx =>
    obtain ⟨A⟩ := hx
    refine ⟨⟨c • A.a,fun i hi => A.support i (fun h => hi (by simp [h])),c • A.u,c*A.c,fun w => ?_⟩⟩
    change c*(x ∘ C.back) w = _
    simp only [A.equal,Pi.smul_apply,smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    ring
theorem affine_linear (q : (Fin n → ℝ) →L[ℝ] ℝ) : Nonempty (Affine C (q ∘ C.back)) := by
  classical
  apply affine_span
  rw [C.initial.span]
  have he : ⇑q = ∑ i : Fin n, q (Pi.single i 1) • (fun x : Fin n → ℝ => x i) := by
    ext x
    nth_rw 1 [← Complexify.sum_basis x]
    rw [map_sum]
    simp only [Finset.sum_apply,Pi.smul_apply,map_smul,smul_eq_mul,mul_comm]
    congr!
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.LinkAffine
section -- module Hilbert16.Interior.LinkClock
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Elimination Flags
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)
public structure Clock (f : C.box.Scalar) where
  a : Fin (C.n+1) → ℝ
  support : ∀ i, a i ≠ 0 → C.layout.dep i
  r : Fin (C.n+1)
  pos : 0 < a r
  u : C.box.Y →L[ℝ] ℝ
  c : ℝ
  equal : ∀ w, f w = a r*C.scales r w + ((∑ i ∈ Finset.Iio r, a i*C.scales i w)+(u w.2+c))
theorem clock_ratio (a : Fin (C.n+1) → ℝ) (r : Fin (C.n+1))
    (u : C.box.Y →L[ℝ] ℝ) (c : ℝ) {f : C.box.Scalar}
    (he : ∀ w, f w = a r*C.scales r w + ((∑ i ∈ Finset.Iio r, a i*C.scales i w)+(u w.2+c))) :
    Tendsto (fun w => f w/C.scales r w) C.box.ranges (𝓝 (a r)) := by
  have hh := C.scales_grow C.box.b r
  have hj : Tendsto (fun w => (u w.2+c)*(C.scales r w)⁻¹) C.box.ranges (𝓝 0) := by
    simpa only [mul_zero,Elimination.Box.ranges,Function.comp_apply] using (((u.continuous.tendsto C.box.b).comp tendsto_snd).add_const c).mul
      (tendsto_inv_atTop_zero.comp hh)
  have hi (i) (h : i ∈ Finset.Iio r) :
      Tendsto (fun w => a i * (C.scales i w / C.scales r w)) C.box.ranges (𝓝 0) := by
    simpa only [mul_zero,Elimination.Box.ranges,Function.comp_apply] using ((C.scales_ordered C.box.b (Finset.mem_Iio.mp h)).tendsto_div_nhds_zero.const_mul (a i))
  have ht := ((tendsto_finsetSum _ hi).add hj).const_add (a r)
  simp only [Finset.sum_const_zero,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hh.eventually_gt_atTop 0] with w hw
  change _ = f w / C.scales r w
  rw [he,add_div,add_div,mul_div_cancel_right₀ _ hw.ne',Finset.sum_div]
  simp only [div_eq_mul_inv,mul_assoc]
variable {C} {f : C.box.Scalar} (H : Clock C f)
include H in
theorem Clock.grows : Tendsto f C.box.ranges atTop := by
  have ht := (clock_ratio C H.a H.r H.u H.c H.equal).eventually_const_lt (half_lt_self H.pos)
  have hr := C.scales_grow C.box.b H.r
  refine tendsto_atTop_mono' C.box.ranges ?_ (hr.const_mul_atTop (half_pos H.pos))
  filter_upwards [ht,hr.eventually_gt_atTop 0] with w hw hs
  exact ((lt_div_iff₀ hs).mp hw).le
variable (C)
theorem linear_clock (q : (Fin n → ℝ) →L[ℝ] ℝ) (hp : ∀ᶠ i in atTop, 0 ≤ q (z (C.σ i))) :
    (∃ (u : C.box.Y →L[ℝ] ℝ) (c : ℝ), ∀ w, q (C.back w) = u w.2+c) ∨ Nonempty (Clock C (q ∘ C.back)) := by
  classical
  obtain ⟨A⟩ := affine_linear C q
  let S := Finset.univ.filter (fun i => A.a i ≠ 0)
  by_cases hs : S.Nonempty
  swap
  · have he (i) : A.a i = 0 := by by_contra h; exact hs ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩⟩
    exact .inl ⟨A.u,A.c,fun w => by simpa [he] using A.equal w⟩
  let r := S.max' hs
  have hn : A.a r ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hs)).2
  have he (w) : (q ∘ C.back) w = A.a r*C.scales r w + ((∑ i ∈ Finset.Iio r,A.a i*C.scales i w)+(A.u w.2+A.c)) := by
    have ht : ∑ i ∈ insert r (Finset.Iio r), A.a i*C.scales i w = ∑ i, A.a i*C.scales i w := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have h : A.a i = 0 := by
        by_contra h
        have hv : i ≤ r := S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
        exact hi (Finset.mem_insert.mpr (hv.eq_or_lt.imp_right Finset.mem_Iio.mpr))
      simp [h]
    rw [A.equal,← ht,Finset.sum_insert (by simp),add_assoc]
  have hh := (clock_ratio C A.a r A.u A.c he).comp C.box.hits
  have hr := ((C.scales_grow C.box.b r).comp C.box.hits).eventually_ge_atTop 0
  have hpos : 0 ≤ A.a r := ge_of_tendsto hh (by
    filter_upwards [C.domain,hp,hr] with i hi hp hr
    change 0 ≤ q (C.back (C.coords (z (C.σ i)))) / _
    rw [C.back_coords hi]
    exact div_nonneg hp hr)
  exact .inr ⟨⟨A.a,A.support,r,lt_of_le_of_ne hpos hn.symm,A.u,A.c,he⟩⟩
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.LinkClock
section -- module Hilbert16.Interior.LinkPieces
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Interior
namespace Bridge
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Elimination.Flagged z} {f : C.box.Scalar}
public def Clock.scale (H : Clock C f) {s : ℝ} (hs : 0 < s) : Clock C (fun w => s*f w) where
  a i := s * H.a i
  support i h := H.support i (right_ne_zero_of_mul h)
  r := H.r
  pos := mul_pos hs H.pos
  u := s • H.u
  c := s * H.c
  equal w := by
    rw [H.equal,mul_add,mul_add,mul_add,Finset.mul_sum]
    simp only [mul_assoc,smul_apply,smul_eq_mul]
end Bridge
namespace Profile
variable {n : ℕ} (E : Profile n)
public def cut (a : Amplitudes n) (L u d : ℝ) (i : Fin n) := E.val a L (if E.endAt i then u else u+d) i
theorem val_cut (a : Amplitudes n) (L u d t : ℝ) :
    E.val (E.cut a L u d) (d*L) t = E.val a L (u+d*t) := by
  funext i
  simp only [val,cut,layer,mul_assoc,← Real.exp_add]
  cases E.endAt i <;> simp only [side,Bool.false_eq_true,↓reduceIte] <;> congr 2 <;> ring
theorem norm_cut (a : Amplitudes n) {L u d : ℝ} (hL : 0 ≤ L) (hu : u ∈ Time) (hd : u+d ∈ Time) :
    ‖E.cut a L u d‖ ≤ ‖a‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr
  intro i
  have h : (if E.endAt i then u else u+d) ∈ Time := by split <;> assumption
  exact (norm_le_pi_norm (E.val a L _) i).trans (E.norm_val_le a hL h)
end Profile
end Hilbert16.Interior
end
end -- module Hilbert16.Interior.LinkPieces
section -- module Hilbert16.Interior.LinkStable
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Stable
open Transfer
variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (A : RealForm P Y) (R : P × Dulac.Plane → ℝ) (p : P)
public def phase := A.prod (RealForm.scalar.prod RealForm.scalar)
public def field (w : Slow.Phase ((Y × ℂ) × ℂ)) :=
  (phase A).extension R (w.1.1.1.1,w.1.2,w.2)
public structure Equation where
  d : ℝ
  D : Slow.Data (ball (A.toC p,(0:ℂ)) d)
  velocity : D.L.field = field A R
  input : D.L.initial = fun w => w.1.2
  ε : ℝ
  pos : 0 < ε
  small : ε ≤ D.L.radius
  inside : ∀ y : P × ℝ, dist y (p,0) ≤ ε → (A.prod RealForm.scalar).toC y ∈ ball (A.toC p,0) d
  regular : ∀ y : P × ℝ, dist y (p,0) ≤ ε → ∀ t ∈ Time, AnalyticAt ℝ R (y.1,t,y.2)
theorem equation (h : ∀ t ∈ Time, AnalyticAt ℝ R (p,t,0)) : Nonempty (Equation A R p) := by
  have ha (t : ODE.Time) : AnalyticAt ℂ (field A R) ((((A.toC p,0),0),ODE.clock t),0) := by
    have hf := ((phase A).extended (h t t.2)).1
    exact hf.comp_of_eq ((analyticAt_fst.comp (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst))).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) (by
        change (A.toC p,ODE.clock t,(0:ℂ)) = (A.toC p,ODE.clock t,(↑(0:ℝ):ℂ))
        rw [Complex.ofReal_zero])
  obtain ⟨d,hd,D,hf,hi⟩ := Slow.exists_data ha (a := fun w => w.1.2)
    (analyticAt_snd.comp analyticAt_fst) rfl
  have hc : ∀ᶠ y : P × ℝ in 𝓝 (p,0), ∀ t ∈ Time, AnalyticAt ℝ R (y.1,t,y.2) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    exact (continuousAt_fst.fst.prodMk (continuousAt_snd.prodMk continuousAt_fst.snd)).eventually
      (h _ ht).eventually_analyticAt
  have hm : (A.prod RealForm.scalar).toC (p,0) ∈ ball (A.toC p,0) d := by
    change (A.toC p,RealForm.scalar.toC 0) ∈ _
    simpa using hd
  have hb := (A.prod RealForm.scalar).toC.continuous.continuousAt.eventually (isOpen_ball.eventually_mem hm)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hb.and hc)
  let ε := min (r/2) D.L.radius
  have hk : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  exact ⟨⟨d,D,hf,hi,ε,lt_min (half_pos hr) D.rpos,min_le_right _ _,fun _ h' => (h (h'.trans_lt hk)).1,
    fun _ h' => (h (h'.trans_lt hk)).2⟩⟩
variable {A R p} [CompleteSpace Y] (H : Equation A R p)
theorem Equation.read {W : ℝ} (hW : H.D.far < W) {y : P} (hy : dist y p ≤ H.ε) {z : ℝ → ℝ}
    (he : ∀ t ∈ Time, |z t| ≤ H.ε ∧ HasDerivAt z (-W*z t + R (y,t,z t)) t) :
    H.D.endpt (↑W,(A.prod RealForm.scalar).toC (y,z 0)) = z 1 := by
  have hm (t) (ht : t ∈ Time) : dist (y,z t) (p,0) ≤ H.ε := by
    simpa [Prod.dist_eq] using And.intro hy (he t ht).1
  refine H.D.endpt_eq (f := fun t => (z t:ℂ)) ⟨hW,H.inside _ (hm 0 ⟨le_rfl,zero_le_one⟩)⟩ ?_ ?_ ?_
  · rw [Slow.Data.input,H.input]; rfl
  · intro t
    simpa using (he t t.2).1.trans H.small
  intro t
  obtain ⟨_,hd⟩ := he t t.2
  refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ hd).congr_deriv ?_
  rw [Slow.Data.velocity,H.velocity]
  change (↑(-W*z t + R (y,t,z t)):ℂ) = -(W:ℂ)*↑(z t)+(phase A).extension R ((phase A).toC (y,t,z t))
  rw [((phase A).extended (H.regular _ (hm _ t.2) _ t.2)).2]
  push_cast
  rfl
end Hilbert16.Interior.Links.Stable
end
end -- module Hilbert16.Interior.LinkStable
section -- module Hilbert16.Interior.LinkDStage
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} {n : ℕ} (B : Damped Q n)
public def cut (u d : ℝ) (x : Coord Q n) : Coord Q n :=
  (x.1,B.layers.cut x.2.1 x.2.2 u d,d*x.2.2)
theorem motion {x : Point Q n} {z : ℝ → ℝ} (hb : B.weighted = false)
    (u d t : ℝ) (hd : HasDerivAt z (B.F (x.1,u+d*t,z (u+d*t))) (u+d*t)) :
    HasDerivAt (fun t => z (u+d*t))
      (-(d*x.1.2.2.2)*z (u+d*t) + force B (cut B u d (x.1.1,x.1.2.1,x.1.2.2.1),t,z (u+d*t))) t := by
  refine (hd.comp t (((hasDerivAt_id' t).const_mul d).const_add u)).congr_deriv ?_
  rw [velocity B hb]
  simp only [force,cut,Profile.val_cut]
  ring
theorem inside {u d : ℝ} (h₀ : u ∈ Time) (h₁ : u+d ∈ Time) (hd : 0 ≤ d) {t : ℝ} (ht : t ∈ Time) :
    u+d*t ∈ Time :=
  ⟨add_nonneg h₀.1 (mul_nonneg hd ht.1),
    (add_le_add_right (mul_le_of_le_one_right hd ht.2) u).trans h₁.2⟩
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {p : Q}
public def L : Point Q n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun := fun x => x.1.2.2.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
public def W : Point Q n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun := fun x => x.1.2.2.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
public def select (M : Point Q n →L[ℝ] ℝ) : Point Q n →L[ℝ] Coord Q n :=
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.fst ℝ _ _))).prod M)
public abbrev space (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (n : ℕ) :=
  Links.param (coordinates Q) n
public abbrev StableLaw (p : Q) := Stable.Equation (space Q n) (force B) (p,0,0)
theorem stable (h : AnalyticAt ℝ B.f (p,0,0)) : Nonempty (StableLaw B p) := by
  apply Stable.equation
  intro t _
  let x : Coord Q n × Dulac.Plane := ((p,0,0),t,0)
  have vp : AnalyticAt ℝ (fun y : Coord Q n × Dulac.Plane => y.1.1) x := analyticAt_fst.comp analyticAt_fst
  have ht : AnalyticAt ℝ (fun y : Coord Q n × Dulac.Plane => y.1.2.2) x := analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hz : AnalyticAt ℝ (fun y : Coord Q n × Dulac.Plane => y.2.2) x := analyticAt_snd.comp analyticAt_snd
  have hv := B.layers.analytic_val (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)) ht (analyticAt_fst.comp analyticAt_snd)
  refine ht.mul ((h.comp_of_eq (vp.prod (hv.prod hz)) ?_).sub
    (h.comp_of_eq (vp.prod (analyticAt_const.prod hz)) rfl))
  suffices B.layers.val 0 0 t = 0 by simp [x,this]
  ext; simp [Profile.val]
theorem stage (H : StableLaw B p) (hb : B.weighted = false) {x : Point Q n}
    (hv : x ∈ valid B.F) (hr : ∀ t ∈ Time, |solution B.F x t| ≤ H.ε) {d u : ℝ}
    (hd : 0 < d) (h₀ : u ∈ Time) (h₁ : u+d ∈ Time) (hW : H.D.far < d*W x)
    (hk : dist (cut B u d (select L x)) (p,0,0) ≤ H.ε) :
    H.D.endpt (↑(d*W x),(space Q n).toC (cut B u d (select L x)),↑(solution B.F x u)) =
      solution B.F x (u+d) := by
  have he := H.read hW hk (z := fun t => solution B.F x (u+d*t)) (fun t ht => by
    have hi := inside h₀ h₁ hd.le ht
    exact ⟨hr _ hi,motion B (x := x) hb u d t ((solves hv).2 _ hi).1⟩)
  simp only [mul_zero,add_zero,mul_one] at he
  exact he
end Hilbert16.Interior.Links.Relax
end
end -- module Hilbert16.Interior.LinkDStage
section -- module Hilbert16.Interior.LinkCut
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} (B : Damped Q n) (u d : ℝ)
public abbrev Z (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q] (n : ℕ) :=
  ComplexParam (Fin (Module.finrank ℝ Q) → ℂ) n
public def rate (i : Fin n) := -B.layers.r i * side (B.layers.endAt i) (if B.layers.endAt i then u else u+d)
public def cutZ (w : Z Q n) : Z Q n := (w.1,fun i => w.2.1 i * Complex.exp ((rate B u d i:ℂ)*w.2.2),d*w.2.2)
theorem cutZ_real (w : Coord Q n) : cutZ B u d ((space Q n).toC w) = (space Q n).toC (cut B u d w) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Complex.ofReal_mul d w.2.2).symm)
  change (w.2.1 i:ℂ) * Complex.exp ((rate B u d i:ℂ) * ↑w.2.2) = ↑(B.layers.cut w.2.1 w.2.2 u d i)
  rw [← Complex.ofReal_mul,← Complex.ofReal_exp,← Complex.ofReal_mul]
  unfold Profile.cut Profile.val layer rate
  congr 3
  ring
omit [FiniteDimensional ℝ Q] in
theorem analytic_cutZ (w : Z Q n) : AnalyticAt ℂ (cutZ B u d) w := by
  have ha : AnalyticAt ℂ (fun z : Z Q n => z.2.1) w := analyticAt_fst.comp analyticAt_snd
  have hL : AnalyticAt ℂ (fun z : Z Q n => z.2.2) w := analyticAt_snd.comp analyticAt_snd
  exact analyticAt_fst.prod ((AnalyticAt.pi fun i => (analyticAt_pi_iff.mp ha i).mul
    (analyticAt_cexp.comp (analyticAt_const.mul hL))).prod (analyticAt_const.mul hL))
theorem continuous_cut : Continuous (cut B u d) := by
  have hc : Continuous (cutZ B u d) := continuous_iff_continuousAt.mpr fun w => (analytic_cutZ B u d w).continuousAt
  have he : cut B u d = (space Q n).re ∘ cutZ B u d ∘ (space Q n).toC := by
    funext w
    simp only [comp_apply,cutZ_real,Transfer.RealForm.left]
  rw [he]
  exact (space Q n).re.continuous.comp (hc.comp (space Q n).toC.continuous)
omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
theorem close_cut {v : Coord Q n} {p : Q} {δ : ℝ} (hd : 0 ≤ d) (h₀ : u ∈ Time) (h₁ : u+d ∈ Time)
    (hL : 0 ≤ v.2.2) (hq : dist v.1 p < δ) (ha : ‖v.2.1‖ < δ) (hb : d*v.2.2 < δ) :
    dist (cut B u d v) (p,0,0) < δ := by
  simp only [cut,Prod.dist_eq,dist_zero_right,Real.norm_eq_abs,max_lt_iff,abs_of_nonneg (mul_nonneg hd hL)]
  exact ⟨hq,(B.layers.norm_cut _ hL h₀ h₁).trans_lt ha,hb⟩
theorem walk {R : ℝ → Prop} {b δ : ℝ} (hd : 0 < δ) (h₀ : R 0)
    (h : ∀ u d : ℝ, 0 < d → u ∈ Time → u+d ∈ Time → d*b < δ → R u → R (u+d)) : R 1 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (b/δ))
  have hs : (0:ℝ) < k := (le_max_left _ _).trans_lt hk
  let a := (k:ℝ)⁻¹
  have ha : 0 < a := inv_pos.mpr hs
  have hm : a*b < δ := by
    rw [show a*b = b/(k:ℝ) by simp [a,div_eq_mul_inv,mul_comm],div_lt_iff₀ hs,mul_comm]
    exact (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hk)
  have he : (k:ℝ)*a = 1 := mul_inv_cancel₀ hs.ne'
  have hi (i : ℕ) (h : i ≤ k) : (i:ℝ)*a ∈ Time :=
    ⟨mul_nonneg (Nat.cast_nonneg _) ha.le,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) ha.le).trans_eq he⟩
  have hj (i : ℕ) (hl : i ≤ k) : R ((i:ℝ)*a) := by
    induction i with
    | zero => simpa using h₀
    | succ i ih =>
      have hh : ((i+1:ℕ):ℝ)*a = i*a+a := by push_cast; ring
      rw [hh]
      exact h _ _ ha (hi i (by omega)) (hh ▸ hi (i+1) hl) hm (ih (by omega))
  exact he ▸ hj k le_rfl
end Hilbert16.Interior.Links.Relax
end
end -- module Hilbert16.Interior.LinkCut
section -- module Hilbert16.Interior.LinkActionSlice
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} (E : Profile n) (up : Bool) (f : KernelArg Q n → ℝ) (p : Q)
public def plane := Transfer.RealForm.scalar.prod Transfer.RealForm.scalar
public abbrev space (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (n : ℕ) :=
  (coordinates Q).prod ((Transfer.RealForm.scalar.pi (Fin n)).prod plane)
public def localG := perturb up f (scale E up (weights E up))
public abbrev LawG := Stable.Equation (space Q n) (localG E up f) (p,0,0)
theorem neutral : Region 0 := ⟨le_rfl,by norm_num⟩
theorem lawG (hf : AnalyticAt ℝ f (p,0,0)) : Nonempty (LawG E up f p) := by
  refine Stable.equation _ _ _ (fun t ht => ?_)
  let x : Ordinary Q n × Plane := ((p,0,0),t,0)
  have hy : AnalyticAt ℝ (fun w : Ordinary Q n × Plane => w.1.2.2) x :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have ht' : AnalyticAt ℝ (fun w : Ordinary Q n × Plane => w.2.1) x := analyticAt_fst.comp analyticAt_snd
  have hw := analytic_scale E up (weights E up) hy neutral (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)) ht' ht
  refine (analyticG up hy neutral ht' ht).mul (difference (analyticAt_fst.comp analyticAt_fst) hw
    (analyticAt_snd.comp analyticAt_snd) ?_ hf)
  simpa [x,scale_zero] using hf
public def partG (u d : ℝ) (x : Point Q n) : Ordinary Q n :=
  (x.1.1,transmit E up (weights E up) x.1.2.1 (Y x) u d,cut (Y x) (base up u d) d)
omit [FiniteDimensional ℝ Q] in
theorem slicedG (x : Point Q n) {r u d t : ℝ} (h : GoodG E up f r x)
    (hu : u ∈ Time) (hd : 0 ≤ d) (hv : u+d ∈ Time) (ht : t ∈ Time) :
    HasDerivAt (fun t => pathG E up f x (u+d*t))
      (-(d*length x.1.2.2)*pathG E up f x (u+d*t) + localG E up f (partG E up u d x,t,pathG E up f x (u+d*t))) t := by
  have hy : Region (Y x) := h.path.strict.region
  have he := (h.path.normalized.2 _ (Relax.inside hu hv hd ht)).1
  refine (he.comp t (((hasDerivAt_id' t).const_mul d).const_add u)).congr_deriv ?_
  simp only [root,localG,perturb,partG,hy.restrictG up hu hd hv ht,
    restrict_profiles E up (weights E up) _ hy hu hd hv ht,target,pack]
  unfold Y
  ring
theorem size_cut {y : Plane} (hy : Region y) {u d ε : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) (he : d*y.1 ≤ ε)
    (hs : |y.2| ≤ ε) : ‖cut y u d‖ ≤ ε := by
  obtain ⟨hp,hh,hv⟩ := hy.cut_size hu hd
  change max |(cut y u d).1| |(cut y u d).2| ≤ ε
  rw [abs_of_nonneg hp]
  exact max_le (hh.trans he) (hv.trans hs)
theorem sample {n : ℕ} (A : ℝ → Amplitudes n) (e : Fin n → Bool) {r u d : ℝ}
    (h : ∀ t ∈ Time, ‖A t‖ ≤ r) (hu : u ∈ Time) (hv : u+d ∈ Time) :
    ‖fun i => A (u+d*start (e i)) i‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (h _ hu))).mpr fun i => ?_
  have ht : u+d*start (e i) ∈ Time := by cases e i <;> simp [start,hu,hv]
  exact (norm_le_pi_norm (A _) i).trans (h _ ht)
variable {p} (H : LawG E up f p)
theorem stageG {x : Point Q n} {u d r : ℝ} (h : GoodG E up f r x) (hr : r ≤ H.ε)
    (hu : u ∈ Time) (hd : 0 ≤ d) (hv : u+d ∈ Time) (hL : H.D.far < d*length x.1.2.2)
    (hp : dist x.1.1 p ≤ H.ε) (he : d*(Y x).1 ≤ H.ε) (hs : |(Y x).2| ≤ H.ε) :
    dist (partG E up u d x,pathG E up f x u) ((p,0,0),0) ≤ H.ε ∧
    H.D.endpt (↑(d*length x.1.2.2),((space Q n).prod Transfer.RealForm.scalar).toC
      (partG E up u d x,pathG E up f x u)) = pathG E up f x (u+d) := by
  have hy : dist (partG E up u d x) (p,0,0) ≤ H.ε := by
    simp only [partG,Prod.dist_eq,max_le_iff,dist_zero_right]
    exact ⟨hp,(sample _ E.endAt h.slow hu hv).trans hr,size_cut h.path.strict.region (base_pos up hu hv) hd he hs⟩
  refine ⟨by simpa only [Prod.dist_eq,max_le_iff,dist_zero_right,Real.norm_eq_abs] using
    And.intro hy ((h.path.bound _ hu).trans hr),?_⟩
  have hh := H.read hL hy (z := fun t => pathG E up f x (u+d*t)) (fun t ht =>
    ⟨(h.path.bound _ (Relax.inside hu hv hd ht)).trans hr,slicedG E up f x h hu hd hv ht⟩)
  simpa only [mul_zero,add_zero,mul_one] using hh
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionSlice
section -- module Hilbert16.Interior.LinkUniformAction
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {Y E : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
public def UniformMap (L : Layout f l n) (y : Y) (F : Point n Y → E) (g : Y → E) :=
  ∀ p : E →L[ℂ] ℂ, L.UniformAction y (p ∘ F) (p ∘ g)
variable {L : Layout f l n} {y : Y} {F G : Point n Y → ℂ} {g u : Y → ℂ}
theorem UniformMap.scalar (h : L.UniformMap y F g) : L.UniformAction y F g :=
  h (ContinuousLinearMap.id ℂ ℂ)
variable [IsScalarTower ℝ ℂ Y]
theorem UniformAction.ordinary (h : AnalyticAt ℂ g y) : L.UniformAction y (g ∘ Prod.snd) g := by
  intro β m _ a q H R hR X _ _ _ _ _ c x hc
  exact JetDisplaced.ordinary (h.comp_of_eq (analyticAt_snd (p := (x,y))) rfl)
variable [ProperSpace Y]
omit [IsScalarTower ℝ ℂ Y] in
theorem UniformAction.toMap (h : L.UniformAction y F g) : L.UniformMap y F g := by
  intro p β m _ a q H R hR X _ _ _ _ _ c x hc
  exact (h R hR hc).toMap p
omit [IsScalarTower ℝ ℂ Y] in
theorem UniformAction.add (h : L.UniformAction y F g) (k : L.UniformAction y G u) :
    L.UniformAction y (F+G) (g+u) := by
  intro β m _ a q H R hR X _ _ _ _ _ c x hc
  exact (h R hR hc).add (k R hR hc)
variable {U V : Point n Y → E} {v w : Y → E}
omit [IsScalarTower ℝ ℂ Y] in
theorem UniformMap.sub (h : L.UniformMap y U v) (k : L.UniformMap y V w) :
    L.UniformMap y (U-V) (v-w) := by
  intro p β m _ a q H R hR X _ _ _ _ _ c x hc
  have hh : H.JetDisplacedMap (liftBG c Y) (x,y) (U ∘ R.project Prod.snd) (v ∘ Prod.snd) := fun t => h t R hR hc
  have hk : H.JetDisplacedMap (liftBG c Y) (x,y) (V ∘ R.project Prod.snd) (w ∘ Prod.snd) := fun t => k t R hR hc
  exact hh.sub hk p
theorem UniformMap.displaced [l.NeBot] (h : L.UniformMap y U v)
    {bg : Fin (n+1) → Y → ℂ} (ha : ∀ i,L.dep i → AnalyticAt ℂ (bg i) y) :
    L.DisplacedMap bg y U v := fun p => UniformAction.displaced (F:=p ∘ U) (g:= p ∘ v) (h p) ha
theorem UniformMap.jetDisplaced [l.NeBot] (h : L.UniformMap y U v)
    {bg : Fin (n+1) → Y → ℂ} (ha : ∀ i,L.dep i → AnalyticAt ℂ (bg i) y) :
    L.JetDisplacedMap bg y U v := fun p => UniformAction.jetDisplaced (F:=p ∘ U) (g:= p ∘ v) (h p) ha
variable {I : Type} [Fintype I] [DecidableEq I] {T : Point n Y → I → ℂ} {t : Y → I → ℂ}
omit [IsScalarTower ℝ ℂ Y] in
theorem UniformMap.pi (h : ∀ i,L.UniformAction y (fun z => T z i) (fun z => t z i)) :
    L.UniformMap y T t := by
  intro p β m _ a q H R hR X _ _ _ _ _ c x hc
  exact JetDisplacedMap.pi (F := T ∘ R.project Prod.snd) (g := t ∘ Prod.snd) (fun i => h i R hR hc) p
omit [IsScalarTower ℝ ℂ Y] in
theorem UniformAction.operation {u : (I → ℂ) → ℂ} (h : ∀ i,L.UniformAction y (fun z => T z i) (fun z => t z i))
    (ha : AnalyticAt ℂ u (t y)) : L.UniformAction y (u ∘ T) (u ∘ t) := by
  intro β m _ a q H R hR X _ _ _ _ _ c x hc
  exact JetDisplaced.operation (F := T ∘ R.project Prod.snd) (g := t ∘ Prod.snd) (fun i => h i R hR hc) ha
variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] {b : E}
    {F : Point n (Y × E) → ℂ} {g : Y × E → ℂ}
theorem UniformAction.freeze (h : L.UniformAction (y,b) F g) :
    L.UniformAction y (fun x => F (append (x,b))) (fun u => g (u,b)) := by
  intro β m _ a q H R hR X _ _ _ _ _ c x hc
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hp : AnalyticAt ℂ (fun u : X × Y => (u.2,b)) (x,y) := analyticAt_snd.prod analyticAt_const
  exact h.jetMapped R hR (fun i hi => (hc i hi).comp_of_eq analyticAt_fst rfl) hp rfl
theorem UniformMap.assign (h : L.UniformMap y U v) (hb : v y = b) (k : L.UniformAction (y,b) F g) :
    L.UniformAction y (F ∘ insertArg U) (g ∘ graphArg v) := by
  intro β m _ a q H R hR X _ _ _ _ _ c x hc
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hh : H.JetDisplacedMap (liftBG c Y) (x,y) (U ∘ R.project Prod.snd) (v ∘ Prod.snd) := fun t => h t R hR hc
  let p := fun z : (X × Y) × E => (z.1.2,z.2)
  have hp : AnalyticAt ℂ p ((x,y),b) := (analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd
  have hd : ∀ i,H.dep i → AnalyticAt ℂ (liftBG (liftBG c Y) E i) ((x,y),b) :=
    fun i hi => (hc i hi).comp_of_eq (analyticAt_fst.comp analyticAt_fst) rfl
  exact hh.assign hb (k.jetMapped R hR hd hp rfl)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Interior.LinkUniformAction
section -- module Hilbert16.Interior.LinkUniformPower
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {g : Frame β} {n q : ℕ}
    {L : Layout f l n} {H : Layout g m q} (R : L.RateMap H)
    (a : Fin (n+1) → ℝ) {r : Fin (n+1)}
public def RateMap.pushCoeff (j : Fin (q+1)) := ∑ i,if R.index i = j then a i else 0
theorem RateMap.push_head (h : Head a r) : Head (R.pushCoeff a) (R.index r) := by
  constructor
  · simp only [pushCoeff,R.inc.injective.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    exact h.1
  intro j hj
  unfold pushCoeff
  refine Finset.sum_eq_zero fun i _ => ?_
  split
  · rename_i he
    exact h.2 i (R.inc.lt_iff_lt.mp (he.symm ▸ hj))
  rfl
theorem RateMap.push_sum (x : Fin (q+1) → ℂ) :
    ∑ j, R.pushCoeff a j • x j = ∑ i, a i • x (R.index i) := by
  simp only [pushCoeff,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem (R.index i) (Finset.mem_univ _)]
  · simp
  exact fun j _ hj => by rw [if_neg hj.symm,zero_smul]
theorem power_last {Y : Type} (x : Point n Y) :
    powerFn (exponent (Fin.last n) a) x = Complex.exp (-∑ i, a i • x.1 i) := by
  change Complex.exp (-∑ i : Fin (n+1), a i.rev • x.1 i.rev) = _
  apply congrArg (fun x => Complex.exp (-x))
  refine Finset.sum_bij (fun i _ => i.rev) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i _ j _ h
    simpa using congrArg Fin.rev h
  exact fun i _ => ⟨i.rev,Finset.mem_univ _,Fin.rev_rev _⟩
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {y : Y}
theorem UniformAction.power {a : Fin (n+1) → ℝ} (h : 0 < exponent (Fin.last n) a) :
    L.UniformAction y (powerFn (exponent (Fin.last n) a)) 0 := by
  intro β m _ f q H R hR X _ _ _ _ _ c x hc
  obtain ⟨u,hu,he⟩ := h
  have ha : Head a u.rev := by
    refine ⟨he,fun j hj => ?_⟩
    have hk : j.rev < u := by simpa using Fin.rev_lt_rev.mpr hj
    have hh := hu j.rev hk
    change 0 = a j.rev.rev at hh
    simpa using hh.symm
  let b := R.pushCoeff a
  have hd : 0 < exponent (Fin.last q) b := exponent_pos (Fin.le_last _) (R.push_head a ha)
  have ht : (powerFn (exponent (Fin.last n) a) ∘ R.project (Prod.snd : X × Y → Y)) =
      powerFn (exponent (Fin.last q) b) := by
    funext w
    simp only [comp_apply,power_last,b,R.push_sum]
    rfl
  rw [ht]
  exact JetDisplaced.power hd
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Interior.LinkUniformPower
section -- module Hilbert16.Interior.LinkDisplaced
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify Transfer
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
public abbrev graph := StateGraph.initial (System.start C) (System.total_start C)
public abbrev bg := (System.start C).complexBG
public abbrev fieldRing := Bridge.universalRing C
public abbrev place := (graph C).pointAt (incline C.box.Y) Prod.snd
public abbrev Ordinary (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :=
  ComplexSpace C.box.Y × ComplexSpace X
public abbrev center (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] : Ordinary C X :=
  (incline C.box.Y C.box.b,0)
public abbrev tags (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] := liftBG (bg C) (ComplexSpace X)
public abbrev FramePoint (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :=
  Transfer.Point C.n (Ordinary C X)
public def eval (w : C.box.X × C.box.Y) (v : X) : FramePoint C X := append (place C w,incline X v)
theorem point (w : C.box.X × C.box.Y) (v : X) :
    eval C w v = (fun i => (C.scales i w:ℂ),incline C.box.Y w.2,incline X v) := by
  refine Prod.ext (funext fun i => ?_) rfl
  change (↑((System.start C).node i.rev.rev w):ℂ) = _
  rw [Fin.rev_rev]
  exact congrArg Complex.ofReal (congrFun (System.start_node C i) w)
theorem environment :
    Tendsto (fun u : (C.box.X × C.box.Y) × X => eval C u.1 u.2)
      (C.box.nearby ×ˢ 𝓝 (0:X)) (C.layout.interiorFilter (tags C X) (center C X)) := by
  have hi := (incline X).continuous.tendsto 0
  rw [map_zero] at hi
  exact (C.layout.interiorFilter_append (bg C) _ (0:ComplexSpace X)).comp
    ((System.physical_initial _ (System.total_start C)).probe.interior.prodMap hi)
public def Displaced (q : (Fin n → ℝ) →L[ℝ] X) (f : X → ℝ) :=
  ∃ F : FramePoint C X → ℂ, ∃ g : Ordinary C X → ℂ,
    C.layout.UniformAction (center C X) F g ∧
    ∀ᶠ w in C.box.nearby, ∀ᶠ v in 𝓝 (0:X),
      AnalyticAt ℝ f (q (C.back w)+v) ∧ F (eval C w v) = f (q (C.back w)+v)
variable {C} {q : (Fin n → ℝ) →L[ℝ] X} {f : X → ℝ}
theorem freeze_value {α : Type} {Y E : Type} {l : Filter α} {f : Flags.Frame α} {m : ℕ}
  {L : Layout f l m} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] {b : E} {bg : Fin (m+1) → Y → ℂ} {y : Y}
  {F : Transfer.Point m (Y × E) → ℂ} {g : Y × E → ℂ}
  (h : L.Displaced (liftBG bg E) (y,b) F g) :
  L.Displaced bg y (fun x => F (append (x,b))) (fun y => g (y,b)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  let r := fun t : Y × Transfer.Point m Y => (t,b)
  have ha : AnalyticAt ℂ r (y,0) := analyticAt_id.prod analyticAt_const
  exact h.input.pull (r := r) ha
theorem tag_hol (i) (_hi : C.layout.dep i) : AnalyticAt ℂ (tags C X i) (center C X) :=
  ((System.start C).analytic_complexBG i _).comp analyticAt_fst
theorem Displaced.mem (h : Displaced C q f) : f ∘ q ∘ C.back ∈ fieldRing C := by
  obtain ⟨F,g,h,he⟩ := h
  have hk : C.layout.UniformAction (incline C.box.Y C.box.b)
      (fun x => F (append (x,0))) (fun y => g (y,0)) := h.freeze
  apply (StateGraph.linked_initial (System.total_start C)).extensible_full
  refine (StateGraph.Extensible.input (G := graph C) hk).congr (he.mono fun w hw => ?_)
  change F (append (place C w,0)) = (f (q (C.back w)):ℂ)
  simpa [eval] using hw.self_of_nhds.2
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkDisplaced
section -- module Hilbert16.Interior.LinkComplex
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify Transfer
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
public def cx (p : X →L[ℝ] Y) : ComplexSpace X →L[ℂ] Y :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (p ((realCoords X).symm (Pi.single i 1)))
theorem cx_eq (p : X →L[ℝ] Y) (u : X) : cx p (incline X u) = p u := by
  unfold cx
  rw [sum_apply]
  let A := p.comp (realCoords X).symm.toContinuousLinearMap
  have h : p u = A (realCoords X u) := by simp [A]
  rw [h]
  nth_rw 1 [← sum_basis (realCoords X u)]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  refine (IsScalarTower.algebraMap_smul ℂ (realCoords X u i) (A (Pi.single i 1))).trans ?_
  congr!
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
    {f : C.box.Scalar} (H : Bridge.Clock C f) (v : X →L[ℝ] ℝ)
public def extra (x : Ordinary C X) : ℂ :=
  extendMap C.box.Y H.u x.1 + H.c + extendMap X v x.2
theorem analytic_extra (x : Ordinary C X) : AnalyticAt ℂ (extra H v) x :=
  ((((extendMap C.box.Y H.u).analyticAt _).comp analyticAt_fst).add analyticAt_const).add
    (((extendMap X v).analyticAt _).comp analyticAt_snd)
public def action (x : FramePoint C X) : ℂ :=
  H.a H.r*x.1 H.r + ((∑ j ∈ Finset.Iio H.r,(H.a j:ℂ)*x.1 j) + extra H v x.2)
theorem action_eq (w : C.box.X × C.box.Y) (u : X) :
    action H v (eval C w u) = (↑(f w + v u):ℂ) := by
  rw [point,H.equal]
  simp only [action,extra,extendMap_eq,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum,add_assoc]
theorem analytic_tags (i) (x : Ordinary C X) : AnalyticAt ℂ (tags C X i) x :=
  ((System.start C).analytic_complexBG i _).comp analyticAt_fst
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkComplex
section -- module Hilbert16.Interior.LinkArg
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify Transfer
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)
  {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
  (q : (Fin n → ℝ) →L[ℝ] X)
public abbrev Env (X : Type) := (C.box.X × C.box.Y) × X
public abbrev near (X : Type) [NormedAddCommGroup X] : Filter (Env C X) := C.box.nearby ×ˢ 𝓝 (0:X)
public def arg (u : Env C X) := q (C.back u.1)+u.2
public abbrev hits (i : ℕ) := q (z (C.σ i))
omit [FiniteDimensional ℝ X] in
theorem limit_hits {W : Type} {l : Filter W} {k : X → W} (h : Tendsto (k ∘ arg C q) (near C X) l) :
    Tendsto (k ∘ hits C q) atTop l := by
  refine (h.comp ((C.box.hits.mono_right C.box.ranges_le_nearby).prodMk tendsto_const_nhds)).congr' ?_
  filter_upwards [C.domain] with i hi
  change k (q (C.back (C.box.atHit i))+0) = _
  rw [C.hit,C.back_coords hi,add_zero]
  rfl
omit [FiniteDimensional ℝ X] in
theorem high (v : X →L[ℝ] ℝ) (H : Bridge.Clock C (v ∘ q ∘ C.back)) :
    Tendsto (v ∘ arg C q) (near C X) atTop := by
  have h : Tendsto (v ∘ q ∘ C.back) C.box.nearby atTop := by
    refine tendsto_atTop.mpr fun b => eventually_bind.mpr ?_
    filter_upwards [H.grows.eventually_gt_atTop b] with w hw
    have hc := v.continuous.continuousAt.comp (q.continuous.continuousAt.comp (C.analytic_back w).continuousAt)
    exact (hc.eventually (Ioi_mem_nhds hw)).mono fun _ h => h.le
  refine tendsto_atTop.mpr fun b => ?_
  have he : ∀ᶠ t in 𝓝 (0:X), -1 < v t := (v.continuous.tendsto 0).eventually_const_lt (by simp)
  filter_upwards [tendsto_fst.eventually (h.eventually_gt_atTop (b+1)),tendsto_snd.eventually he] with u hu ht
  change b ≤ v (q (C.back u.1)+u.2)
  rw [map_add]
  change b+1 < v (q (C.back u.1)) at hu
  linarith
public structure Key (k : X →L[ℝ] Y) (D : RealForm Y Z) where
  value : Y
  map : Ordinary C X → Z
  hol : AnalyticAt ℂ map (center C X)
  starts : map (center C X) = D.toC value
  same : ∀ u : Env C X, map (eval C u.1 u.2).2 = D.toC (k (arg C q u))
  limit : Tendsto (k ∘ arg C q) (near C X) (𝓝 value)
theorem key (k : X →L[ℝ] Y) (D : RealForm Y Z) {M : ℝ}
    (h : ∀ᶠ i in atTop, ‖k (hits C q i)‖ ≤ M) : Nonempty (Key C q k D) := by
  obtain ⟨A,c,he⟩ := Bridge.linear_bounded C (k.comp q) h
  let a := cx (D.toC.comp A)
  let b := cx (D.toC.comp k)
  let K := fun y : Ordinary C X => a y.1 + D.toC c + b y.2
  have hu (w : C.box.Y) (t : X) : K (incline C.box.Y w,incline X t) = D.toC (A w + c + k t) := by
    simp only [K,a,b,cx_eq,ContinuousLinearMap.comp_apply,map_add]
  have ht (u : Env C X) : k (arg C q u) = A u.1.2 + c + k u.2 := by
    rw [arg,map_add,← he]
    rfl
  refine ⟨⟨A C.box.b+c,K,(((a.analyticAt _).comp analyticAt_fst).add analyticAt_const).add
    ((b.analyticAt _).comp analyticAt_snd),?_,fun u => ?_,?_⟩⟩
  · simpa only [map_zero,add_zero] using hu C.box.b 0
  · rw [point,ht]
    exact hu u.1.2 u.2
  have hb : Tendsto Prod.snd C.box.nearby (𝓝 C.box.b) := by
    refine tendsto_def.mpr fun s hs => eventually_bind.mpr ?_
    filter_upwards [tendsto_snd.eventually (eventually_eventually_nhds.mpr hs)] with w hw
    exact continuousAt_snd.eventually hw
  have ha : Tendsto (fun u : Env C X => A u.1.2+c) (near C X) (𝓝 (A C.box.b+c)) :=
    ((A.continuous.tendsto _).comp (hb.comp tendsto_fst)).add_const c
  have hk : Tendsto (fun u : Env C X => k u.2) (near C X) (𝓝 (k 0)) :=
    (k.continuous.tendsto _).comp tendsto_snd
  simpa only [map_zero,add_zero,← ht,Function.comp_def] using ha.add hk
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkArg
section -- module Hilbert16.Interior.LinkChoice
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (q : (Fin n → ℝ) →L[ℝ] X) (v : X →L[ℝ] ℝ)
public def low := ∃ M : ℝ, ∀ᶠ i in atTop, v (hits C q i) ≤ M
theorem growth (h : ∀ᶠ i in atTop, 0 ≤ v (hits C q i)) :
    low C q v ∨ Nonempty (Bridge.Clock C (v ∘ q ∘ C.back)) := by
  rcases Bridge.linear_clock C (v.comp q) h with ⟨A,c,he⟩|hh
  · left
    have ht := (((A.continuous.tendsto _).comp C.box.hy).add_const c).eventually_lt_const
      (lt_add_one (A C.box.b + c))
    refine ⟨A C.box.b+c+1,?_⟩
    filter_upwards [C.domain,ht] with i hi ht
    have hv := he (C.box.atHit i)
    rw [C.hit,C.back_coords hi] at hv
    exact hv.le.trans ht.le
  exact .inr hh
theorem growth_mul {s : ℝ} (hs : 0 < s) (h : ∀ᶠ i in atTop, 0 ≤ v (hits C q i)) :
    low C q v ∨ Nonempty (Bridge.Clock C (⇑(s • v) ∘ q ∘ C.back)) := by
  rcases growth C q (s • v) (h.mono fun _ hi => mul_nonneg hs.le hi) with ⟨M,hm⟩|hh
  · exact .inl ⟨M/s,hm.mono fun _ hi => (le_div_iff₀ hs).mpr (by rw [mul_comm]; exact hi)⟩
  exact .inr hh
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkChoice
section -- module Hilbert16.Interior.LinkReindex
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Model
open Transfer
variable {α : Type} {Y Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {B : Fin (n+1) → Z → ℂ} {J : Set Z} (P : L.Model B J)
  {bg : Fin (n+1) → Y → ℂ} {I : Set Y} {k : Y → Z} {a : Y → ℂ}
  (hb : ∀ i, AnalyticOnNhd ℂ (bg i) I) (ha : AnalyticOnNhd ℂ a I)
  (hk : AnalyticOnNhd ℂ k I) (hm : MapsTo k I J)
public def reindex : L.Model bg I where
  r := P.r
  c := P.c
  γ := P.γ
  ρ := P.ρ
  pos := P.pos
  rate := P.rate
  dep := P.dep
  support := P.support
  a := a
  endpt := fun w => P.endpt (w.1,k w.2)
  g := fun v u m => P.g v u m ∘ k
  E := P.E
  background := hb
  affine := ha
  analytic v u h m t ht := (P.analytic v u h m _ (hm ht)).comp (hk t ht)
  bound v u h m _ ht := P.bound v u h m _ (hm ht)
  endpoint u Q hq h := by
    obtain ⟨K,hK,hc,hr⟩ := h
    have hs : k '' K ⊆ J := by rintro _ ⟨x,hx,rfl⟩; exact hm (hK hx)
    obtain ⟨⟨C,hC⟩,ht⟩ := P.endpoint (k ∘ u) Q hq
      ⟨_,hs,hc.image_of_continuousOn (hk.continuousOn.mono hK),hr.mono fun _ hx => mem_image_of_mem _ hx⟩
    refine ⟨⟨C,?_⟩,ht⟩
    filter_upwards [hC,hr] with t ht hr
    have hu : AnalyticAt ℂ (fun w : ℂ × Y => (w.1,k w.2)) (Q t,u t) :=
      analyticAt_fst.prod ((hk (u t) (hK hr)).comp_of_eq analyticAt_snd rfl)
    exact ⟨ht.1.comp_of_eq hu rfl,ht.2⟩
end Hilbert16.Flags.Layout.Model
end
end -- module Hilbert16.Interior.LinkReindex
section -- module Hilbert16.Interior.LinkSignal
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
public def Signal (J : Set Y) (E : ℂ × Y → ℂ) :=
  ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {f : C.box.Scalar} (H : Bridge.Clock C f),
  ∃ P : C.layout.Model (fun _ _ => 0) J, P.endpt = E ∧ P.r = H.r ∧ P.c = H.a ∧ P.ρ = H.a H.r
variable {J : Set Y} {E : ℂ × Y → ℂ}
theorem layer (D : Transfer.Layer.Data J) : Signal J D.endpt := by
  intro n z C f H
  exact ⟨D.model (H.support _ H.pos.ne') (fun i _ => H.support i) H.pos
    (a := fun _ => 0) analyticOnNhd_const (fun _ => analyticOnNhd_const),rfl,rfl,rfl,rfl⟩
theorem slow (D : Transfer.Slow.Data J) : Signal J D.endpt := by
  intro n z C f H
  exact ⟨D.model (H.support _ H.pos.ne') (fun i _ => H.support i) H.pos
    (a := fun _ => 0) analyticOnNhd_const (fun _ => analyticOnNhd_const),rfl,rfl,rfl,rfl⟩
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {f : C.box.Scalar} (H : Bridge.Clock C f)
    (v : X →L[ℝ] ℝ) {k : Ordinary C X → Y}
theorem Signal.strong (hs : Signal J E) (hk : AnalyticAt ℂ k (center C X))
    (hm : J ∈ 𝓝 (k (center C X))) :
    ∃ g, C.layout.UniformAction (center C X) (fun x => E (action H v x,k x.2)) g := by
  obtain ⟨P,he,hr,hc,hp⟩ := hs H
  let I := {y | AnalyticAt ℂ k y ∧ k y ∈ J}
  have hi : I ∈ 𝓝 (center C X) := hk.eventually_analyticAt.and (hk.continuousAt.eventually hm)
  let A := P.reindex (I := I) (fun i y _ => analytic_tags i y) (fun y _ => analytic_extra H v y)
    (fun _ h => h.1) (fun _ h => h.2)
  have hu : A.value = fun x => E (action H v x,k x.2) := by
    unfold Layout.Model.value Layout.Model.action Layout.Model.charge
    simp only [A,Layout.Model.reindex,he,hr,hc,hp,action]
  exact ⟨_,hu ▸ A.uniformAction hi⟩
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkSignal
section -- module Hilbert16.Interior.LinkDecode
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify Transfer
theorem pair_value {α : Type} {Y Z : Type} {l : Filter α} {f : Flags.Frame α} {m : ℕ}
    {L : Layout f l m} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ ℂ Y] [ProperSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {y : Y}
    {F : Transfer.Point m Y → ℂ} {g : Y → ℂ} {k : Y → Z} {U : Z × ℂ → ℂ}
    (h : L.UniformAction y F g) (hk : AnalyticAt ℂ k y) (hu : AnalyticAt ℂ U (k y,g y)) :
    L.UniformAction y (fun x => U (k x.2,F x)) (fun t => U (k t,g t)) := by
  have hv : AnalyticAt ℂ (fun t : Y × ℂ => U (k t.1,t.2)) (y,g y) :=
    hu.comp_of_eq ((hk.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl
  have hj : L.UniformMap y F g := UniformAction.toMap h
  have hk' : L.UniformAction (y,g y) ((fun t => U (k t.1,t.2)) ∘ Prod.snd) (fun t => U (k t.1,t.2)) :=
    UniformAction.ordinary hv
  intro β l' _ f' n' H R hR X _ _ _ _ _ c x hc
  exact hj.assign rfl hk' R hR hc
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
  {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z]
  {q : (Fin n → ℝ) →L[ℝ] X} {k : X →L[ℝ] Y} {D : RealForm Y Z} (A : Key C q k D)
  {f : X → ℝ} {U : Y × ℝ → ℝ} {S : Set (Y × ℝ)}
  {F : FramePoint C X → ℂ} {g : Ordinary C X → ℂ}
include A in
theorem Key.decode (h : C.layout.UniformAction (center C X) F g)
    (hc : IsClosed S) (ha : AnalyticOnNhd ℝ U S)
    (he : ∀ᶠ u in near C X, let x := arg C q u
      ∃ t : ℝ, (k x,t) ∈ S ∧ F (eval C u.1 u.2) = t ∧ AnalyticAt ℝ f x ∧ f x = U (k x,t)) :
    Displaced C q f := by
  have : C.box.nearby.NeBot := (C.box.hits.mono_right C.box.ranges_le_nearby).neBot
  let b := g (center C X)
  let R := fun u : Env C X => F (eval C u.1 u.2)
  have hr : Tendsto R (near C X) (𝓝 b) := (h.displaced tag_hol).germ.limit.comp (environment C)
  have ht := (Complex.continuous_re.tendsto _).comp hr
  have hb : (b.re:ℂ) = b := tendsto_nhds_unique
    (((Complex.continuous_ofReal.tendsto _).comp ht).congr' (he.mono fun u ⟨t,_,ht,_⟩ => by
      change (↑(R u).re:ℂ) = R u
      rw [show R u = t from ht,Complex.ofReal_re])) hr
  have hs : (A.value,b.re) ∈ S := hc.mem_of_tendsto (A.limit.prodMk_nhds ht) (by
    filter_upwards [he] with u hu
    obtain ⟨t,h₁,h₂,_⟩ := hu
    change (k (arg C q u),(R u).re) ∈ S
    rwa [show R u = t from h₂,Complex.ofReal_re])
  let T := D.prod RealForm.scalar
  have hu := (T.extended (ha _ hs)).1
  change AnalyticAt ℂ _ (D.toC A.value,(b.re:ℂ)) at hu
  rw [← A.starts,hb] at hu
  refine ⟨_,_,pair_value h A.hol hu,?_⟩
  filter_upwards [nested_eventual he] with w hw
  filter_upwards [hw] with v hu
  let u := (w,v)
  obtain ⟨t,hS,he,hf,hU⟩ := hu
  refine ⟨hf,?_⟩
  change T.extension U (A.map (eval C u.1 u.2).2,F (eval C u.1 u.2)) = ↑(f (arg C q u))
  rw [A.same,he,hU]
  exact (T.extended (ha _ hS)).2
theorem Key.one {J : Set Z} {E : ℂ × Z → ℂ} (hs : Signal J E) (v : X →L[ℝ] ℝ)
    (H : Bridge.Clock C (v ∘ q ∘ C.back)) (hj : J ∈ 𝓝 (D.toC A.value))
    (hc : IsClosed S) (ha : AnalyticOnNhd ℝ U S)
    (he : ∀ᶠ u in near C X, let x := arg C q u
      ∃ t : ℝ, (k x,t) ∈ S ∧ E (↑(v x),D.toC (k x)) = t ∧ AnalyticAt ℝ f x ∧ f x = U (k x,t)) :
    Displaced C q f := by
  obtain ⟨g,hg⟩ := hs.strong H v A.hol (A.starts.symm ▸ hj)
  refine A.decode hg hc ha (he.mono fun u hu => ?_)
  dsimp only
  rw [A.same,action_eq]
  simpa only [arg,map_add,Function.comp_apply] using hu
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkDecode
section -- module Hilbert16.Interior.LinkFeed
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {f : C.box.Scalar}
    {J : Set Y} {E : ℂ × Y → ℂ} {F : FramePoint C X → ℂ} {g : Ordinary C X → ℂ}
theorem Signal.feed (h : Signal J E) (H : Bridge.Clock C f) (v : X →L[ℝ] ℝ)
    (hf : C.layout.UniformAction (center C X) F g)
    {k : Ordinary C X × ℂ → Y} (hk : AnalyticAt ℂ k (center C X,g (center C X)))
    (hm : J ∈ 𝓝 (k (center C X,g (center C X)))) :
    ∃ b, C.layout.UniformAction (center C X) (fun x => E (action H v x,k (x.2,F x))) b := by
  obtain ⟨P,he,hr,hc,hp⟩ := h H
  let I := {y | AnalyticAt ℂ k y ∧ k y ∈ J}
  have hi : I ∈ 𝓝 (center C X,g (center C X)) := hk.eventually_analyticAt.and (hk.continuousAt.eventually hm)
  let A := P.reindex (I := I) (bg := liftBG (tags C X) ℂ) (a := extra H v ∘ Prod.fst)
    (fun i y _ => (analytic_tags i y.1).comp analyticAt_fst) (fun y _ => (analytic_extra H v y.1).comp analyticAt_fst)
    (fun _ h => h.1) (fun _ h => h.2)
  have hu : A.value = fun x => E (action H v (below x),k x.2) := by
    unfold Layout.Model.value Layout.Model.action Layout.Model.charge
    simp only [A,Layout.Model.reindex,he,hr,hc,hp,action,below]
    rfl
  have hd : C.layout.UniformAction (center C X,g (center C X)) A.value A.base := A.uniformAction hi
  rw [hu] at hd
  refine ⟨A.base ∘ graphArg g,?_⟩
  intro β l' _ f' n' H' R' hR' X' _ _ _ _ _ c' x' hc'
  exact hf.toMap.assign rfl hd R' hR' hc'
variable (C) (q : (Fin n → ℝ) →L[ℝ] X)
public def Step (s : X → ℝ) :=
  ∃ F : FramePoint C X → ℂ, ∃ g : Ordinary C X → ℂ,
    C.layout.UniformAction (center C X) F g ∧
    ∀ᶠ u in near C X, F (eval C u.1 u.2) = s (arg C q u)
variable {C q} {s t : X → ℝ}
theorem Step.congr (h : Step C q s) (he : s ∘ arg C q =ᶠ[near C X] t ∘ arg C q) : Step C q t := by
  obtain ⟨F,g,h,hh⟩ := h
  exact ⟨F,g,h,(hh.and he).mono fun _ hu => hu.1.trans (congrArg Complex.ofReal hu.2)⟩
theorem Step.done (h : Step C q s) (ha : ∀ᶠ u in near C X, AnalyticAt ℝ s (arg C q u)) :
    Displaced C q s := by
  obtain ⟨F,g,h,he⟩ := h
  exact ⟨F,g,h,nested_eventual (ha.and he)⟩
theorem Step.linear (v : X →L[ℝ] ℝ) {M : ℝ} (h : ∀ᶠ i in atTop, ‖v (hits C q i)‖ ≤ M) : Step C q v := by
  obtain ⟨A⟩ := key C q v Transfer.RealForm.scalar h
  exact ⟨_,_,Flags.Layout.UniformAction.ordinary A.hol,Eventually.of_forall A.same⟩
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkFeed
section -- module Hilbert16.Interior.LinkSteps
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify Transfer
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
  {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z]
  {q : (Fin n → ℝ) →L[ℝ] X} {D : RealForm Y Z} {k : X → Y} {M : Ordinary C X → Z} {y : Y}
  {s t : X → ℝ} {E : ℂ × (Z × ℂ) → ℂ} {J : Set (Z × ℂ)} {S : Set (Y × ℝ)}
theorem Step.center (h : Step C q s) :
    ∃ F : FramePoint C X → ℂ, ∃ g : Ordinary C X → ℂ, ∃ b : ℝ,
      C.layout.UniformAction (Links.center C X) F g ∧ g (Links.center C X) = b ∧
      (∀ᶠ u in near C X, F (eval C u.1 u.2) = s (arg C q u)) ∧
      Tendsto (s ∘ arg C q) (near C X) (𝓝 b) := by
  have : C.box.nearby.NeBot := (C.box.hits.mono_right C.box.ranges_le_nearby).neBot
  obtain ⟨F,g,h,he⟩ := h
  have hr := ((h.displaced tag_hol).germ.limit.comp (environment C)).congr' he
  have hv : Tendsto (s ∘ arg C q) (near C X) (𝓝 (g (Links.center C X)).re) :=
    (Complex.continuous_re.tendsto _).comp hr
  exact ⟨F,g,_,h,tendsto_nhds_unique hr ((Complex.continuous_ofReal.tendsto _).comp hv),he,hv⟩
theorem Step.next (h : Step C q s) (v : X →L[ℝ] ℝ) (H : Bridge.Clock C (v ∘ q ∘ C.back))
    (hs : Signal J E) (hc : IsClosed S) (hj : ∀ u ∈ S, J ∈ 𝓝 ((D.prod RealForm.scalar).toC u))
    (hk : AnalyticAt ℂ M (Links.center C X)) (hy : M (Links.center C X) = D.toC y)
    (hl : Tendsto (k ∘ arg C q) (near C X) (𝓝 y))
    (he : ∀ᶠ u in near C X, let x := arg C q u
      M (eval C u.1 u.2).2 = D.toC (k x) ∧ (k x,s x) ∈ S ∧ E (↑(v x),D.toC (k x),↑(s x)) = t x) :
    Step C q t := by
  have : C.box.nearby.NeBot := (C.box.hits.mono_right C.box.ranges_le_nearby).neBot
  obtain ⟨F,g,b,hg,hb,hF,ht⟩ := h.center
  have hS : (y,b) ∈ S := hc.mem_of_tendsto (hl.prodMk_nhds ht) (he.mono fun _ h => h.2.1)
  let P := fun w : Ordinary C X × ℂ => (M w.1,w.2)
  have hP : AnalyticAt ℂ P (Links.center C X,g (Links.center C X)) :=
    (hk.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  have hJ : J ∈ 𝓝 (P (Links.center C X,g (Links.center C X))) := by
    change J ∈ 𝓝 (M (Links.center C X),g (Links.center C X))
    rw [hy,hb]
    exact hj _ hS
  obtain ⟨l,ha⟩ := hs.feed H v hg hP hJ
  refine ⟨_,_,ha,?_⟩
  filter_upwards [he,hF] with u he hF
  change E (action H v (eval C u.1 u.2),M (eval C u.1 u.2).2,F (eval C u.1 u.2)) = _
  rw [action_eq,he.1,hF]
  simpa only [arg,map_add,comp_apply] using he.2.2
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkSteps
section -- module Hilbert16.Interior.LinkExponential
noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Interior.Links
open Flags Flags.Layout Elimination
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {q : (Fin n → ℝ) →L[ℝ] X} {f : C.box.Scalar} (H : Bridge.Clock C f)
public def exponent := Layout.exponent (Fin.last C.n) (fun i => if i ≤ H.r then H.a i else 0)
theorem exponent_positive : 0 < exponent H := by
  refine Layout.exponent_pos (Fin.le_last H.r) ⟨?_,?_⟩
  · simpa using H.pos
  intro j hj
  simp [hj.not_ge]
theorem power_eq (x : FramePoint C X) : powerFn (exponent H) x =
    Complex.exp (-(H.a H.r*x.1 H.r + ∑ i ∈ Finset.Iio H.r,(H.a i:ℂ)*x.1 i)) := by
  classical
  let a := fun i => if i ≤ H.r then H.a i else 0
  have he : ∑ i : Fin (C.n+1), a i.rev • x.1 i.rev = ∑ i, (a i:ℂ)*x.1 i := by
    refine Finset.sum_bij (fun i _ => i.rev) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => Complex.real_smul)
    · intro i _ j _ h
      simpa using congrArg Fin.rev h
    exact fun i _ => ⟨i.rev,Finset.mem_univ _,Fin.rev_rev _⟩
  have ht : ∑ i, (a i:ℂ)*x.1 i = ∑ i ∈ insert H.r (Finset.Iio H.r),(H.a i:ℂ)*x.1 i := by
    calc
      _ = ∑ i ∈ insert H.r (Finset.Iio H.r),(a i:ℂ)*x.1 i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hv : ¬ i ≤ H.r := fun h => hi (Finset.mem_insert.mpr (h.eq_or_lt.imp_right Finset.mem_Iio.mpr))
        simp [a,hv]
      _ = _ := Finset.sum_congr rfl fun i hi => by
        have h : i ≤ H.r := (Finset.mem_insert.mp hi).elim Eq.le (fun h => (Finset.mem_Iio.mp h).le)
        rw [show a i = H.a i from if_pos h]
  change Complex.exp (-∑ i : Fin (C.n+1), a i.rev • x.1 i.rev) = _
  rw [he,ht,Finset.sum_insert (by simp)]
theorem exponential (v : X →L[ℝ] ℝ) (H : Bridge.Clock C (v ∘ q ∘ C.back)) :
    Step C q (fun x => Real.exp (-v x)) := by
  let U := fun w : ℂ × ℂ => w.2 * Complex.exp (-w.1)
  have ha (w) : AnalyticAt ℂ U w := analyticAt_snd.mul analyticAt_fst.neg.cexp
  have h : C.layout.UniformAction (center C X) (powerFn (exponent H)) 0 :=
    Flags.Layout.UniformAction.power (exponent_positive H)
  refine ⟨_,_,pair_value h (analytic_extra H v _) (ha _),Eventually.of_forall fun w => ?_⟩
  let x := eval C w.1 w.2
  change powerFn (exponent H) x * Complex.exp (-extra H v x.2) = _
  rw [power_eq,← Complex.exp_add,← neg_add,add_assoc]
  change Complex.exp (-(action H v (eval C w.1 w.2))) = _
  rw [action_eq]
  simp only [arg,comp_apply,map_add,Complex.ofReal_exp,Complex.ofReal_neg]
theorem transmission (v : X →L[ℝ] ℝ) (H : Bridge.Clock C (v ∘ q ∘ C.back)) {d : ℝ} (hd : 0 ≤ d) :
    Step C q (fun x => Real.exp (-(d*v x))) := by
  rcases hd.eq_or_lt with rfl|hd
  · exact ⟨_,_,Flags.Layout.UniformAction.ordinary (g := fun _ => 1) analyticAt_const,Eventually.of_forall fun _ => by simp⟩
  exact exponential (d • v) (H.scale hd)
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkExponential
section -- module Hilbert16.Interior.LinkTracked
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Flags Elimination
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
public def Tracked (f : Env C X → ℝ) (b : ℝ) :=
  ∃ F : FramePoint C X → ℂ, ∃ g : Ordinary C X → ℂ, C.layout.UniformAction (center C X) F g ∧
    g (center C X) = b ∧ ∀ᶠ u in near C X, F (eval C u.1 u.2) = f u
namespace Tracked
variable {f g : Env C X → ℝ} {a b : ℝ}
theorem const (a : ℝ) : Tracked (C := C) (X := X) (fun _ => a) a :=
  ⟨_,_,Layout.UniformAction.ordinary (g := fun _ => (a:ℂ)) analyticAt_const,rfl,.of_forall fun _ => rfl⟩
theorem congr (h : Tracked f b) (he : f =ᶠ[near C X] g) : Tracked g b := by
  obtain ⟨F,G,h,hG,hF⟩ := h
  exact ⟨F,G,h,hG,(hF.and he).mono fun _ h => h.1.trans (congrArg Complex.ofReal h.2)⟩
theorem step {q : (Fin n → ℝ) →L[ℝ] X} {s : X → ℝ} (h : Tracked (s ∘ arg C q) a) : Step C q s := by
  obtain ⟨F,G,h,_,hF⟩ := h
  exact ⟨F,G,h,hF⟩
theorem add (h : Tracked f a) (k : Tracked g b) : Tracked (f+g) (a+b) := by
  obtain ⟨F,G,h,hG,hF⟩ := h
  obtain ⟨H,K,k,hK,hH⟩ := k
  refine ⟨F+H,G+K,h.add k,(congrArg₂ (·+·) hG hK).trans (Complex.ofReal_add _ _).symm,?_⟩
  filter_upwards [hF,hH] with x hf hh
  exact (congrArg₂ (·+·) hf hh).trans (Complex.ofReal_add _ _).symm
theorem mul (h : Tracked f a) (k : Tracked g b) : Tracked (f*g) (a*b) := by
  obtain ⟨F,G,h,hG,hF⟩ := h
  obtain ⟨H,K,k,hK,hH⟩ := k
  let V := fun x (i : Bool) => if i then H x else F x
  let W := fun x (i : Bool) => if i then K x else G x
  have hv : ∀ i, C.layout.UniformAction (center C X) (fun x => V x i) (fun x => W x i) := by
    rintro (_|_)
    · exact h
    exact k
  have ht : C.layout.UniformAction (center C X) (F*H) (G*K) :=
    Layout.UniformAction.operation (u := fun x => x false*x true) hv
      ((analyticAt_pi_iff.mp analyticAt_id false).mul (analyticAt_pi_iff.mp analyticAt_id true))
  refine ⟨_,_,ht,by simp only [Pi.mul_apply,hG,hK,Complex.ofReal_mul],?_⟩
  filter_upwards [hF,hH] with x hf hh
  simp only [Pi.mul_apply,hf,hh,Complex.ofReal_mul]
theorem inv (h : Tracked f a) (ha : a ≠ 0) : Tracked f⁻¹ a⁻¹ := by
  obtain ⟨F,G,h,hG,hF⟩ := h
  have hn : G (center C X) ≠ 0 := by rw [hG]; exact_mod_cast ha
  have hi : C.layout.UniformAction (center C X) F⁻¹ G⁻¹ :=
    pair_value (k := id) (U := fun p => p.2⁻¹) h analyticAt_id (analyticAt_snd.inv hn)
  refine ⟨F⁻¹,G⁻¹,hi,(congrArg Inv.inv hG).trans (Complex.ofReal_inv _).symm,?_⟩
  filter_upwards [hF] with x hf
  exact (congrArg Inv.inv hf).trans (Complex.ofReal_inv _).symm
theorem sum {I : Type} (s : Finset I) {f : I → Env C X → ℝ}
    (h : ∀ i ∈ s, Tracked (f i) 0) : Tracked (∑ i ∈ s, f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact const 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simpa only [zero_add] using (h _ (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))
end Tracked
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkTracked
section -- module Hilbert16.Interior.LinkShrinkScale
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Flags Elimination Insertion
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
theorem eval_tags (i) (w : Env C X) :
    tags C X i (eval C w.1 w.2).2 = C.layout.background i (C.back w.1) := by
  rw [point]
  have h := (System.start C).bg_value i (C.back w.1)
  change (System.start C).bg i (C.coords (C.back w.1)).2 = _ at h
  rw [C.coords_back] at h
  exact ((System.start C).complexBG_eq i w.1.2).trans (congrArg Complex.ofReal h)
namespace Tracked
variable {c : Fin (C.n+1) → ℝ} {i j : Fin (C.n+1)}
theorem decay {k : Fin (C.n+1)} (h : Layout.Head c k) {b : Ordinary C X → ℂ}
    (hb : AnalyticAt ℂ b (center C X)) {a : Env C X → ℝ}
    (ha : ∀ w, b (eval C w.1 w.2).2 = a w) :
    Tracked (fun w => Real.exp (-(∑ i,c i*C.scales i w.1)+a w)) 0 := by
  let e := Layout.exponent (Fin.last C.n) c
  have hh : C.layout.UniformAction (center C X) (Layout.powerFn e) 0 :=
    Layout.UniformAction.power (Layout.exponent_pos (Fin.le_last _) h)
  have hu : C.layout.UniformAction (center C X)
      (fun x => Layout.powerFn e x * Complex.exp (b x.2)) (fun t => 0 * Complex.exp (b t)) :=
    pair_value (U := fun p => p.2 * Complex.exp p.1) hh hb (analyticAt_snd.mul analyticAt_fst.cexp)
  refine ⟨_,_,hu,by simp,Eventually.of_forall fun w => ?_⟩
  have he : ∑ i : Fin (C.n+1), c i.rev • (↑(C.scales i.rev w.1):ℂ) = ↑(∑ i,c i*C.scales i w.1) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_bij (fun i _ => i.rev) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i _ j _ h
      simpa using congrArg Fin.rev h
    · exact fun i _ => ⟨i.rev,Finset.mem_univ _,Fin.rev_rev _⟩
    intro i _; rw [Complex.real_smul,Complex.ofReal_mul]
  rw [ha,point]
  change Complex.exp (-∑ i : Fin (C.n+1),c i.rev • (↑(C.scales i.rev w.1):ℂ)) * _ = _
  rw [he,← Complex.exp_add,Complex.ofReal_exp,Complex.ofReal_add,Complex.ofReal_neg]
theorem inverse_scale (hi : C.layout.dep i) : Tracked (fun w : Env C X => (C.scales i w.1)⁻¹) 0 := by
  have he : Layout.Head (C.layout.coeff i) (C.layout.child i) :=
    ⟨C.layout.coeff_pos hi,fun _ h => by_contra fun hn => h.not_ge (C.layout.coeff_le_child hn)⟩
  have ht := decay he (analytic_tags i (center C X)).neg (a := fun w => -C.layout.background i (C.back w.1))
    (fun w => (congrArg Neg.neg (eval_tags i w)).trans (Complex.ofReal_neg _).symm)
  refine ht.congr (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [C.scales_dep hi,← Real.exp_neg,neg_add]
theorem smaller_scale (hi : C.layout.dep i) (hj : C.layout.dep j) (hl : j < i) :
    Tracked (fun w : Env C X => C.scales j w.1/C.scales i w.1) 0 := by
  obtain ⟨k,_,hp,hh⟩ := C.layout.positive_difference hi hj hl
  have he : Layout.Head (C.layout.coeff i-C.layout.coeff j) k :=
    ⟨sub_pos.mpr hp,fun _ h => sub_eq_zero.mpr (hh _ h).symm⟩
  have ht := decay he ((analytic_tags j (center C X)).sub (analytic_tags i _))
    (a := fun w => C.layout.background j (C.back w.1)-C.layout.background i (C.back w.1))
    (fun w => (congrArg₂ (·-·) (eval_tags j w) (eval_tags i w)).trans (Complex.ofReal_sub _ _).symm)
  refine ht.congr (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [C.scales_dep hi,C.scales_dep hj,← Real.exp_sub]
  simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  congr 1
  ring
end Tracked
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkShrinkScale
section -- module Hilbert16.Interior.LinkFraction
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Flags Elimination
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {q : (Fin n → ℝ) →L[ℝ] X} (v : X →L[ℝ] ℝ) (H : Bridge.Clock C (v ∘ q ∘ C.back))
theorem normalized : Tracked (fun w : Env C X => v (arg C q w)/C.scales H.r w.1) (H.a H.r) := by
  have hd := H.support _ H.pos.ne'
  let k (j) (w : Env C X) := H.a j*(C.scales j w.1/C.scales H.r w.1)
  have hs : Tracked (∑ j ∈ Finset.Iio H.r,k j) 0 := by
    refine Tracked.sum _ fun j hj => ?_
    by_cases he : H.a j = 0
    · simpa [k,he] using Tracked.const (C := C) (X := X) 0
    have h := (Tracked.const (H.a j)).mul (Tracked.smaller_scale (X := X) hd (H.support _ he) (Finset.mem_Iio.mp hj))
    rw [mul_zero] at h
    exact h
  let a := fun w : Env C X => H.u w.1.2+H.c+v w.2
  have ha : Tracked a (H.u C.box.b+H.c) := by
    refine ⟨_,_,Layout.UniformAction.ordinary (analytic_extra H v _),?_,Eventually.of_forall fun w => ?_⟩
    · simp [extra,Complexify.extendMap_eq]
    change extra H v (eval C w.1 w.2).2 = _
    rw [point]
    simp only [a,extra,Complexify.extendMap_eq,Complex.ofReal_add]
  have h := (Tracked.const (H.a H.r)).add (hs.add (ha.mul (Tracked.inverse_scale hd)))
  rw [mul_zero,add_zero,add_zero] at h
  refine h.congr (Eventually.of_forall fun w => ?_)
  have hn : C.scales H.r w.1 ≠ 0 := by rw [C.scales_dep hd]; exact Real.exp_ne_zero _
  have he := H.equal w.1
  change v (q (C.back w.1)) = _ at he
  simp only [Pi.add_apply,Pi.mul_apply,Finset.sum_apply,arg,map_add,he,k,a]
  rw [add_div,add_div,add_div,mul_div_cancel_right₀ _ hn,Finset.sum_div]
  simp only [div_eq_mul_inv,mul_assoc]
  ring
include H in
theorem reciprocal : Step C q (fun x => (v x)⁻¹) := by
  have hd := H.support _ H.pos.ne'
  have ht := (Tracked.inverse_scale (X := X) hd).mul ((normalized v H).inv H.pos.ne')
  refine Tracked.step (ht.congr (Eventually.of_forall fun w => ?_))
  have hn : C.scales H.r w.1 ≠ 0 := by rw [C.scales_dep hd]; exact Real.exp_ne_zero _
  change (C.scales H.r w.1)⁻¹*(v (arg C q w)/C.scales H.r w.1)⁻¹ = (v (arg C q w))⁻¹
  rw [inv_div,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
variable (w : X →L[ℝ] ℝ) (K : Bridge.Clock C (w ∘ q ∘ C.back))
theorem fraction (he : K.r ≤ H.r) : Step C q (fun x => w x/v x) := by
  have hd := H.support _ H.pos.ne'
  have hk := K.support _ K.pos.ne'
  have hh (x : Env C X) : C.scales H.r x.1 ≠ 0 := by rw [C.scales_dep hd]; exact Real.exp_ne_zero _
  have ht (x : Env C X) : C.scales K.r x.1 ≠ 0 := by rw [C.scales_dep hk]; exact Real.exp_ne_zero _
  have ha : ∃ a, Tracked (fun x : Env C X => C.scales K.r x.1/C.scales H.r x.1) a := by
    rcases he.eq_or_lt with h|h
    · exact ⟨1,(Tracked.const 1).congr (Eventually.of_forall fun x => by dsimp only; rw [h,div_self (hh x)])⟩
    exact ⟨0,Tracked.smaller_scale hd hk h⟩
  obtain ⟨_,ha⟩ := ha
  have hz := ((normalized w K).mul ha).mul ((normalized v H).inv H.pos.ne')
  refine Tracked.step (hz.congr ?_)
  filter_upwards [(high C q v H).eventually_gt_atTop 0] with x hx
  change 0 < v (arg C q x) at hx
  simp only [comp_apply,Pi.mul_apply,Pi.inv_apply]
  field_simp [hh x,ht x]
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkFraction
section -- module Hilbert16.Interior.LinkFeedMap
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {f : C.box.Scalar}
    {J : Set Y} {E : ℂ × Y → ℂ} {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R] [NormedSpace ℝ R]
    [IsScalarTower ℝ ℂ R] [FiniteDimensional ℂ R] {F : FramePoint C X → R} {g : Ordinary C X → R}
theorem Signal.feedMap (h : Signal J E) (H : Bridge.Clock C f) (v : X →L[ℝ] ℝ)
    (hf : C.layout.UniformMap (center C X) F g)
    {k : Ordinary C X × R → Y} (hk : AnalyticAt ℂ k (center C X,g (center C X)))
    (hm : J ∈ 𝓝 (k (center C X,g (center C X)))) :
    ∃ b, C.layout.UniformAction (center C X) (fun x => E (action H v x,k (x.2,F x))) b := by
  obtain ⟨P,he,hr,hc,hp⟩ := h H
  let I := {y | AnalyticAt ℂ k y ∧ k y ∈ J}
  have hi : I ∈ 𝓝 (center C X,g (center C X)) := hk.eventually_analyticAt.and (hk.continuousAt.eventually hm)
  let A := P.reindex (I := I) (bg := liftBG (tags C X) R) (a := extra H v ∘ Prod.fst)
    (fun i y _ => (analytic_tags i y.1).comp analyticAt_fst) (fun y _ => (analytic_extra H v y.1).comp analyticAt_fst)
    (fun _ h => h.1) (fun _ h => h.2)
  have hu : A.value = fun x => E (action H v (below x),k x.2) := by
    unfold Layout.Model.value Layout.Model.action Layout.Model.charge
    simp only [A,Layout.Model.reindex,he,hr,hc,hp,action,below]
    rfl
  have hd : C.layout.UniformAction (center C X,g (center C X)) A.value A.base := A.uniformAction hi
  rw [hu] at hd
  refine ⟨A.base ∘ graphArg g,?_⟩
  intro β l' _ f' n' H' R' hR' X' _ _ _ _ _ c' x' hc'
  exact hf.assign rfl hd R' hR' hc'
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkFeedMap
section -- module Hilbert16.Interior.LinkPacket
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify Transfer
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)
  {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
  (q : (Fin n → ℝ) →L[ℝ] X) (D : RealForm Y Z)
public def Packet (f : X → Y) :=
  ∃ F : FramePoint C X → Z, ∃ g : Ordinary C X → Z,
    C.layout.UniformMap (center C X) F g ∧
    ∀ᶠ u in near C X, F (eval C u.1 u.2) = D.toC (f (arg C q u))
variable {C q D} {f : X → Y}
theorem Packet.congr {g : X → Y} (h : Packet C q D f)
    (he : f ∘ arg C q =ᶠ[near C X] g ∘ arg C q) : Packet C q D g := by
  obtain ⟨F,G,h,hh⟩ := h
  exact ⟨F,G,h,(hh.and he).mono fun _ h => h.1.trans (congrArg D.toC h.2)⟩
theorem Step.packet {s : X → ℝ} (h : Step C q s) : Packet C q RealForm.scalar s := by
  obtain ⟨F,g,h,he⟩ := h
  exact ⟨F,g,h.toMap,he⟩
theorem Packet.scalar {s : X → ℝ} (h : Packet C q RealForm.scalar s) : Step C q s := by
  obtain ⟨F,g,h,he⟩ := h
  exact ⟨F,g,h.scalar,he⟩
theorem Packet.pi {I : Type} [Fintype I] [DecidableEq I] {s : X → I → ℝ}
    (h : ∀ i, Step C q (fun x => s x i)) : Packet C q (RealForm.scalar.pi I) s := by
  choose F g hf he using h
  exact ⟨fun x i => F i x,fun x i => g i x,UniformMap.pi hf,(eventually_all.mpr he).mono fun _ h => funext h⟩
theorem Key.packet {k : X →L[ℝ] Y} (A : Key C q k D) : Packet C q D k :=
  ⟨A.map ∘ Prod.snd,A.map,fun p => Flags.Layout.UniformAction.ordinary ((p.analyticAt _).comp A.hol),Eventually.of_forall A.same⟩
theorem Packet.linear [FiniteDimensional ℝ Y] (k : X →L[ℝ] Y) {M : ℝ}
    (h : ∀ᶠ i in atTop, ‖k (hits C q i)‖ ≤ M) : Packet C q D k := (key C q k D h).some.packet
variable {Y' Z' : Type} [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup Z'] [NormedSpace ℂ Z'] [NormedSpace ℝ Z'] [IsScalarTower ℝ ℂ Z']
  {D' : RealForm Y' Z'} {f' : X → Y'}
theorem Packet.prod (h : Packet C q D f) (h' : Packet C q D' f') :
    Packet C q (D.prod D') (fun x => (f x,f' x)) := by
  obtain ⟨F,g,ha,he⟩ := h
  obtain ⟨G,k,hb,he'⟩ := h'
  let A := ContinuousLinearMap.inl ℂ Z Z'
  let B := -ContinuousLinearMap.inr ℂ Z Z'
  have h₁ : C.layout.UniformMap (center C X) (A ∘ F) (A ∘ g) := fun p => ha (p.comp A)
  have h₂ : C.layout.UniformMap (center C X) (B ∘ G) (B ∘ k) := fun p => hb (p.comp B)
  refine ⟨_,_,h₁.sub h₂,?_⟩
  filter_upwards [he,he'] with u hu hv
  change (F (eval C u.1 u.2),0) - -(0,G (eval C u.1 u.2)) = _
  rw [hu,hv,sub_neg_eq_add]
  exact Prod.ext (add_zero _) (zero_add _)
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkPacket
section -- module Hilbert16.Interior.LinkPacketEval
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify Transfer
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
  {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℂ Z]
  {q : (Fin n → ℝ) →L[ℝ] X} {D : RealForm Y Z} {f : X → Y} {s : X → ℝ} {S : Set Y}
omit [FiniteDimensional ℝ Y] in
theorem Packet.center (h : Packet C q D f) (hc : IsClosed S) (he : ∀ᶠ u in near C X, f (arg C q u) ∈ S) :
    ∃ F : FramePoint C X → Z, ∃ g : Ordinary C X → Z, ∃ b ∈ S,
      C.layout.UniformMap (Links.center C X) F g ∧ g (Links.center C X) = D.toC b ∧
      (∀ᶠ u in near C X, F (eval C u.1 u.2) = D.toC (f (arg C q u))) ∧
      Tendsto (f ∘ arg C q) (near C X) (𝓝 b) := by
  have : C.box.nearby.NeBot := (C.box.hits.mono_right C.box.ranges_le_nearby).neBot
  obtain ⟨F,g,h,hh⟩ := h
  have hr := ((h.displaced tag_hol).germ.limit.comp (environment C)).congr' hh
  let b := D.re (g (Links.center C X))
  have hv : Tendsto (f ∘ arg C q) (near C X) (𝓝 b) :=
    ((D.re.continuous.tendsto _).comp hr).congr' (Eventually.of_forall fun _ => D.left _)
  exact ⟨F,g,b,hc.mem_of_tendsto hv he,h,tendsto_nhds_unique hr ((D.toC.continuous.tendsto _).comp hv),hh,hv⟩
theorem Packet.eval {U : Y → ℝ} (h : Packet C q D f) (hc : IsClosed S) (ha : AnalyticOnNhd ℝ U S)
    (he : ∀ᶠ u in near C X, f (arg C q u) ∈ S) : Step C q (U ∘ f) := by
  obtain ⟨F,g,b,hb,hg,hc,hF,_⟩ := h.center hc he
  have : CompleteSpace Z := FiniteDimensional.complete ℂ Z
  have ha' : AnalyticAt ℂ (fun w : Ordinary C X × Z => D.extension U w.2) (Links.center C X,D.toC b) :=
    ((D.extended (ha b hb)).1).comp_of_eq analyticAt_snd rfl
  let k := fun w : Ordinary C X × Z => D.extension U w.2
  have h' : C.layout.UniformAction (Links.center C X,D.toC b) (k ∘ Prod.snd) k :=
    Flags.Layout.UniformAction.ordinary ha'
  refine ⟨(k ∘ Prod.snd) ∘ insertArg F,k ∘ graphArg g,hg.assign hc h',?_⟩
  filter_upwards [he,hF] with u hu hf
  change D.extension U (F (Links.eval C u.1 u.2)) = _
  rw [hf]
  exact (D.extended (ha _ hu)).2
theorem Packet.map {U : Y → ℝ} (h : Packet C q D f) (ha : ∀ y, AnalyticAt ℝ U y) : Step C q (U ∘ f) :=
  h.eval isClosed_univ (fun y _ => ha y) (.of_forall fun _ => mem_univ _)
theorem Step.mul {t : X → ℝ} (h : Step C q s) (ht : Step C q t) : Step C q (fun x => s x*t x) :=
  (h.packet.prod ht.packet).map (U := fun w : ℝ × ℝ => w.1*w.2) (fun _ => analyticAt_fst.mul analyticAt_snd)
omit [FiniteDimensional ℝ Y] in
theorem Packet.signal (h : Packet C q D f) (v : X →L[ℝ] ℝ) (H : Bridge.Clock C (v ∘ q ∘ C.back))
    {J : Set Z} {E : ℂ × Z → ℂ} (hs : Signal J E) (hc : IsClosed S) (hj : ∀ y ∈ S, J ∈ 𝓝 (D.toC y))
    (he : ∀ᶠ u in near C X, let x := arg C q u
      f x ∈ S ∧ E (↑(v x),D.toC (f x)) = s x) : Step C q s := by
  obtain ⟨F,g,b,hb,hg,hc,hF,_⟩ := h.center hc (he.mono fun _ h => h.1)
  have : CompleteSpace Z := FiniteDimensional.complete ℂ Z
  obtain ⟨l,ha⟩ := hs.feedMap H v hg (k := Prod.snd) analyticAt_snd (hc.symm ▸ hj b hb)
  refine ⟨_,_,ha,?_⟩
  filter_upwards [he,hF] with u he hF
  rw [action_eq,hF]
  simpa only [arg,map_add,comp_apply] using he.2
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkPacketEval
section -- module Hilbert16.Interior.LinkActionKey
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n : ℕ}
public def lower : Point Q n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  {toFun := fun x => x.1.2.2.1, map_add' := fun _ _ => rfl,map_smul' := fun _ _ => rfl}
public def outer : Point Q n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  {toFun := fun x => x.1.2.2.2.1, map_add' := fun _ _ => rfl,map_smul' := fun _ _ => rfl}
public def L : Point Q n →L[ℝ] ℝ := outer-lower
public def ordinary : Point Q n →L[ℝ] Q := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
public def nearArgs : Point Q n →L[ℝ] Ordinary Q n := LinearMap.toContinuousLinearMap
  {toFun := fun x => (x.1.1,x.1.2.1,x.1.2.2.2.2,x.2),map_add' := fun _ _ => rfl,map_smul' := fun _ _ => rfl}
variable {p : Q} {b e : ℝ} {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n}
public abbrev Keys (C : Elimination.Flagged z) (q : (Fin N → ℝ) →L[ℝ] Point Q n) := Key C q nearArgs (space Q n)
theorem small_args {x : Point Q n} : dist (nearArgs x) (p,0,0) ≤ e ↔
    dist x.1.1 p ≤ e ∧ ‖x.1.2.1‖ ≤ e ∧ |(Y x).2| ≤ e ∧ |x.2| ≤ e := by
  change dist ((x.1.1,x.1.2.1,(Y x).2,x.2) : Ordinary Q n) (p,0,0) ≤ e ↔ _
  simp only [Prod.dist_eq,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs]
public def Hits (C : Elimination.Flagged z) (q : (Fin N → ℝ) →L[ℝ] Point Q n) (p : Q) (b e : ℝ) :=
  ∀ᶠ i in atTop, let x := hits C q i
    dist (nearArgs x) (p,0,0) ≤ e ∧ b ≤ lower x ∧ 0 ≤ L x
theorem Hits.key (h : Hits C q p b e) : ∃ A : Keys C q, dist A.value (p,0,0) ≤ e := by
  have hi : ∀ᶠ i in atTop, ‖nearArgs (hits C q i)‖ ≤ e + ‖((p,0,0) : Ordinary Q n)‖ :=
    h.mono fun _ h => (norm_le_norm_sub_add _ _).trans (add_le_add_left (by rw [← dist_eq_norm]; exact h.1) _)
  obtain ⟨A⟩ := Links.key C q nearArgs (space Q n) hi
  exact ⟨A,le_of_tendsto ((limit_hits C q A.limit).dist tendsto_const_nhds) (h.mono fun _ h => h.1)⟩
theorem Hits.close (h : Hits C q p b e) {r : ℝ} (he : e < r) :
    ∀ᶠ v in near C (Point Q n), dist (nearArgs (arg C q v)) (p,0,0) ≤ r := by
  obtain ⟨A,ha⟩ := h.key
  exact (A.limit.dist tendsto_const_nhds).eventually_le_const (ha.trans_lt he)
theorem Hits.bounded (h : Hits C q p b e) (hb : 0 ≤ b) (hl : low C q L) (hu : low C q lower) :
    ∃ M, ∀ᶠ i in atTop, ‖hits C q i‖ ≤ M := by
  obtain ⟨a,ha⟩ := hl
  obtain ⟨c,hc⟩ := hu
  let M := max (e+‖p‖) (max c (a+c))
  have he : e ≤ M := (le_add_of_nonneg_right (norm_nonneg _)).trans (le_max_left _ _)
  refine ⟨M,?_⟩
  filter_upwards [h,ha,hc] with i hi ha hc
  let x := hits C q i
  obtain ⟨hp,hx,hy,hz⟩ := small_args.mp hi.1
  have hv : ‖x.1.1‖ ≤ M := (norm_le_norm_sub_add _ _).trans
    ((add_le_add_left (by rw [← dist_eq_norm]; exact hp) _).trans (le_max_left _ _))
  have hw : 0 ≤ lower x := hb.trans hi.2.1
  have hh : 0 ≤ outer x := hw.trans (sub_nonneg.mp hi.2.2)
  have hq : outer x ≤ a+c := (sub_le_iff_le_add.mp ha).trans (add_le_add_right hc _)
  change max (max _ (max _ (max |lower x| (max |outer x| _)))) _ ≤ _
  rw [abs_of_nonneg hw,abs_of_nonneg hh]
  exact max_le (max_le hv (max_le (hx.trans he)
    (max_le (hc.trans ((le_max_left _ _).trans (le_max_right _ _)))
      (max_le (hq.trans ((le_max_right _ _).trans (le_max_right _ _))) (hy.trans he))))) (hz.trans he)
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionKey
section -- module Hilbert16.Interior.LinkActionQuick
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} {m n : ℕ} (S : Profile m) (E : Profile n) (β : Amplitudes n)
    (f : KernelArg (Q × Amplitudes m) n → ℝ)
public def localH (x : Phase (Ordinary Q m) n) :=
  let y := x.1.1.2.2
  rateH y x.1.2 * f ((x.1.1.1,scale S true (weights S true) x.1.1.2.1 y x.1.2),
    scale E true β x.2.1 y x.1.2,x.2.2)
public def cutH (x : Wide Q m n) (u d : ℝ) (i : Fin n) := fastH E β x (u+d*start (E.endAt i)) i
theorem shifted (x : Wide Q m n) (u d : ℝ) :
    cutH E β x u d = transmit E true β ((four E).cut x.1.2.1 (length x.1.2.2) u d) (Y x) u d := by
  funext i
  simp only [cutH,fastH,transmit,values,Profile.cut]
  have h (e : Bool) : u+d*start e = if e then u else u+d := by cases e <;> simp [start]
  rw [h]
  rfl
theorem quick_cut (x : Wide Q m n) {u d t : ℝ} (hy : Region (Y x))
    (hu : u ∈ Time) (hd : 0 ≤ d) (hv : u+d ∈ Time) (ht : t ∈ Time) :
    scale E true β ((four E).val (cutH E β x u d) (d*length x.1.2.2) t) (cut (Y x) u d) t =
      fastH E β x (u+d*t) := by
  rw [shifted]
  let L := length x.1.2.2
  let b := (four E).cut x.1.2.1 L u d
  have he : (four E).val (transmit E true β b (Y x) u d) (d*L) t =
      transmit E true β ((four E).val b (d*L) t) (Y x) u d := by
    funext i
    simp only [Profile.val,transmit,values]
    ring
  rw [he,show (four E).val b (d*L) t = _ from (four E).val_cut x.1.2.1 L u d t]
  exact restrict_profiles E true β _ hy hu hd hv ht
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (p : Q)
public abbrev LawH := Passage (space Q m) (four E) (localH S E β f) (p,0,0)
theorem listed_four (h : Bridge.listed E) : Bridge.listed (four E) := by
  intro i
  obtain ⟨a,ha⟩ := h i
  exact ⟨4*a,by simp [four,ha]⟩
theorem lawH (h : Bridge.listed E) (hf : AnalyticAt ℝ f ((p,0),0,0)) : Nonempty (LawH S E β f p) := by
  refine passage _ (listed_four E h) (fun t ht => ?_)
  let P := Phase (Ordinary Q m) n
  let x : P := (((p,0,0),t),0,0)
  have hi : AnalyticAt ℝ (fun w : P => w.1.1) x := analyticAt_fst.comp analyticAt_fst
  have hs : AnalyticAt ℝ (fun w : P => w.1.2) x := analyticAt_snd.comp analyticAt_fst
  have hy := analyticAt_snd.comp (analyticAt_snd.comp hi)
  have ha := analytic_scale S true (weights S true) hy neutral (analyticAt_fst.comp (analyticAt_snd.comp hi)) hs ht
  have hb := analytic_scale E true β hy neutral (analyticAt_fst.comp analyticAt_snd) hs ht
  exact (analyticH hy neutral hs ht).mul
    (hf.comp_of_eq (((analyticAt_fst.comp hi).prod ha).prod (hb.prod (analyticAt_snd.comp analyticAt_snd)))
      (by simp [x,scale_zero]))
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionQuick
section -- module Hilbert16.Interior.LinkActionStage
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {m n : ℕ} (S : Profile m) (E : Profile n) (β : Amplitudes n)
    (f : KernelArg (Q × Amplitudes m) n → ℝ)
public def partH (u d : ℝ) (x : Wide Q m n) : Param (Ordinary Q m) n :=
  ((x.1.1.1,transmit S true (weights S true) x.1.1.2 (Y x) u d,cut (Y x) u d),
    cutH E β x u d,pathH S E β f x u)
theorem slicedH (x : Wide Q m n) {r u d t : ℝ} (h : GoodH S E β f r x)
    (hu : u ∈ Time) (hd : 0 ≤ d) (hv : u+d ∈ Time) (ht : t ∈ Time) :
    HasDerivAt (fun t => pathH S E β f x (u+d*t))
      (pure (four E) (localH S E β f) (d*length x.1.2.2) (partH S E β f u d x) t (pathH S E β f x (u+d*t))) t := by
  have hy : Region (Y x) := h.path.strict.region
  have he := (h.path.normalized.2 _ (Relax.inside hu hv hd ht)).1
  have hs := restrict_profiles S true (weights S true) x.1.1.2 hy hu hd hv ht
  simp only [base,↓reduceIte] at hs
  refine (he.comp t (((hasDerivAt_id' t).const_mul d).const_add u)).congr_deriv ?_
  simp only [layers,localH,pure,partH,hy.restrictH hu.1 hd ht.1,hs,scale_zero,
    quick_cut E β x hy hu hd hv ht,target,pack,fastH]
  unfold Y
  ring
variable [FiniteDimensional ℝ Q] {p : Q} (H : LawH S E β f p)
theorem stageH {x : Wide Q m n} {u d r : ℝ} (h : GoodH S E β f r x) (hr : r ≤ H.ε)
    (hu : u ∈ Time) (hd : 0 ≤ d) (hv : u+d ∈ Time) (hL : H.threshold < d*length x.1.2.2)
    (hp : dist x.1.1.1 p ≤ H.ε) (he : d*(Y x).1 ≤ H.ε) (hs : |(Y x).2| ≤ H.ε) :
    dist (partH S E β f u d x) ((p,0,0),0,0) ≤ H.ε ∧
    H.endpoint (d*length x.1.2.2) (partH S E β f u d x) = pathH S E β f x (u+d) := by
  have hy : dist (partH S E β f u d x) ((p,0,0),0,0) ≤ H.ε := by
    refine small_param.mpr ⟨?_,(sample _ E.endAt h.fast hu hv).trans hr,(h.path.bound _ hu).trans hr⟩
    simp only [partH,Prod.dist_eq,max_le_iff,dist_zero_right]
    exact ⟨hp,(sample _ S.endAt h.slow hu hv).trans hr,size_cut h.path.strict.region hu.1 hd he hs⟩
  refine ⟨hy,?_⟩
  have hh := H.read hL hy (z := fun t => pathH S E β f x (u+d*t)) (by simp [partH])
    (fun t ht => ⟨(h.path.bound _ (Relax.inside hu hv hd ht)).trans hr,slicedH S E β f x h hu hd hv ht⟩)
  simpa only [mul_one] using hh
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionStage
section -- module Hilbert16.Interior.LinkActionTransmit
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z} {q : (Fin N → ℝ) →L[ℝ] X}
  {b : X → Plane} {ε u d : ℝ}
public def strip (ε : ℝ) : Set Plane := {y | 0 ≤ y.1 ∧ |y.2| ≤ ε}
theorem closed_strip : IsClosed (strip ε) := (isClosed_le continuous_const continuous_fst).inter
  (isClosed_le continuous_snd.abs continuous_const)
public structure Relative (C : Elimination.Flagged z) (q : (Fin N → ℝ) →L[ℝ] X) (b : X → Plane) (ε : ℝ) : Prop where
  small : ε < 1/2
  packet : Packet C q plane b
  inside : ∀ᶠ v in near C X, b (arg C q v) ∈ strip ε
namespace Relative
variable (h : Relative C q b ε)
include h
theorem read (v : Plane → ℝ) (hv : ∀ y, Region y → AnalyticAt ℝ v y) : Step C q (v ∘ b) :=
  h.packet.eval closed_strip (fun y hy => hv y ⟨hy.1,hy.2.trans_lt h.small⟩) h.inside
theorem part (hu : 0 ≤ u) : Packet C q plane (fun x => cut (b x) u d) := by
  have ha := h.read (fun y => (cut y u d).1) (fun _ hy => analyticAt_fst.comp (hy.analytic_cut hu))
  have hb := h.read (fun y => (cut y u d).2) (fun _ hy => analyticAt_snd.comp (hy.analytic_cut hu))
  exact ha.packet.prod hb.packet
variable {n : ℕ} (E : Profile n) (up : Bool) (β : Amplitudes n) {a : X → Amplitudes n}
theorem transmit (hu : u ∈ Time) (hv : u+d ∈ Time) (ha : ∀ i, Step C q (fun x => a x i)) :
    Packet C q (Transfer.RealForm.scalar.pi (Fin n)) (fun x => Action.transmit E up β (a x) (b x) u d) := by
  apply Packet.pi
  intro i
  let t := u+d*start (E.endAt i)
  have ht : t ∈ Time := by cases he : E.endAt i <;> simp [t,start,he,hu,hv]
  let v := fun y => power (inner up (E.endAt i)) (β i) y (side up t)
  have hf (y : Plane) (hy : Region y) : AnalyticAt ℝ v y := by
    have hg := analyticAt_pi_iff.mp (analytic_values E up β (y := id) analyticAt_id hy (a := fun _ => 1)
      analyticAt_const (s := fun _ => t) analyticAt_const ht) i
    simpa only [values,id_eq,Pi.one_apply,one_mul] using hg
  exact (ha i).mul (h.read v hf)
theorem fast (v : X →L[ℝ] ℝ) (T : Bridge.Clock C (v ∘ q ∘ C.back)) (hu : u ∈ Time)
    (hv : u+d ∈ Time) (ha : ∀ i, Step C q (fun x => a x i)) :
    Packet C q (Transfer.RealForm.scalar.pi (Fin n))
      (fun x => Action.transmit E true β ((four E).cut (a x) (v x) u d) (b x) u d) := by
  refine h.transmit E true β hu hv fun i => ?_
  let t := if E.endAt i then u else u+d
  have ht : t ∈ Time := by dsimp [t]; split <;> assumption
  let c := (four E).r i*side (E.endAt i) t
  have hc : 0 ≤ c := mul_nonneg ((four E).positive i).le (side_time _ ht).1
  refine ((ha i).mul (transmission v T hc)).congr (.of_forall fun x => ?_)
  change _*Real.exp (-(c*v (arg C q x))) = _*Real.exp (-((four E).r i*v (arg C q x))*side (E.endAt i) t)
  congr 2
  unfold c
  ring
end Relative
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionTransmit
section -- module Hilbert16.Interior.LinkActionSlots
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
open Transfer (RealForm)
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n m N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n} (A : Keys C q)
namespace Keys
include A
theorem coord : Packet C q (coordinates Q) ordinary := by
  have ht := (limit_hits C q A.limit).fst_nhds.norm.eventually_lt_const (lt_add_one ‖A.value.1‖)
  exact Packet.linear (q := q) (ordinary : Point Q n →L[ℝ] Q) (ht.mono fun _ h => h.le)
theorem amp (i : Fin n) : Step C q (fun x => x.1.2.1 i) := A.packet.map (U := fun x : Ordinary Q n => x.2.1 i)
  (fun _ => analyticAt_pi_iff.mp (analyticAt_fst.comp analyticAt_snd) i)
theorem delta : Step C q (fun x => (Y x).2) := A.packet.map (U := fun x : Ordinary Q n => x.2.2.1)
  (fun _ => analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))
theorem initial : Step C q Prod.snd := A.packet.map (U := fun x : Ordinary Q n => x.2.2.2)
  (fun _ => analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))
theorem ratio (h : Step C q (fun x => L x/lower x)) : Packet C q plane Y :=
  h.packet.prod A.delta.packet
public abbrev spaceT (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (n : ℕ) :=
  ((space Q n).prod RealForm.scalar).prod RealForm.scalar
set_option maxHeartbeats 600000 in
theorem full (h : Packet C q plane Y) (hl : Step C q L) : Packet C q (spaceT Q n) target := by
  have ha : Packet C q (RealForm.scalar.pi (Fin n)) (fun x => x.1.2.1) :=
    Packet.pi (fun i => A.amp i)
  have hg := A.coord.prod (ha.prod h)
  have he := (hg.prod hl.packet).prod A.initial.packet
  unfold spaceT space
  exact he.congr (Eventually.of_forall fun _ => rfl)
theorem stageG {ε u d : ℝ} (E : Profile n) (up : Bool) (hr : Relative C q Y ε)
    (hu : u ∈ Time) (hv : u+d ∈ Time) : Packet C q (space Q n) (partG E up u d) := by
  have ha := hr.transmit E up (weights E up) hu hv (a := fun x => x.1.2.1) A.amp
  have hh := hr.part (d := d) (base_pos up hu hv)
  exact A.coord.prod (ha.prod hh)
end Keys
namespace Keys
variable {q : (Fin N → ℝ) →L[ℝ] Wide Q m n} (B : Keys C q)
include B
theorem base : Packet C q (coordinates Q) (fun x => x.1.1.1) := by
  let v : Wide Q m n →L[ℝ] Q := (ContinuousLinearMap.fst ℝ _ _).comp ordinary
  have ht := (limit_hits C q B.limit).fst_nhds.fst_nhds.norm.eventually_lt_const (lt_add_one ‖B.value.1.1‖)
  exact Packet.linear v (ht.mono fun _ h => h.le)
theorem slow (i : Fin m) : Step C q (fun x => x.1.1.2 i) :=
  B.packet.map (U := fun x : Ordinary (Q × Amplitudes m) n => x.1.2 i)
    (fun _ => analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_fst) i)
theorem stageH {ε u d : ℝ} (S : Profile m) (E : Profile n) (β : Amplitudes n)
    {f : KernelArg (Q × Amplitudes m) n → ℝ} (hr : Relative C q Y ε)
    (T : Bridge.Clock C (L ∘ q ∘ C.back)) (hu : u ∈ Time) (hv : u+d ∈ Time)
    (hs : Step C q (fun x => pathH S E β f x u)) :
    Packet C q (param (space Q m) n) (partH S E β f u d) := by
  have ha := hr.transmit S true (weights S true) hu hv (a := fun x => x.1.1.2) B.slow
  have hb : Packet C q (RealForm.scalar.pi (Fin n)) (fun x => cutH E β x u d) :=
    (hr.fast E β L T hu hv (a := fun x => x.1.2.1) B.amp).congr
      (.of_forall fun _ => (shifted E β _ u d).symm)
  exact (B.base.prod (ha.prod (hr.part hu.1))).prod (hb.prod hs.packet)
end Keys
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionSlots
section -- module Hilbert16.Interior.LinkDirections
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify Transfer
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {q : (Fin n → ℝ) →L[ℝ] X} {f : X → ℝ} {F : FramePoint C X → ℂ}
theorem variation (v a y : X) (w : C.box.X × C.box.Y)
    (ha : AnalyticAt ℝ f (a+y)) (hF : AnalyticAt ℂ F (eval C w y))
    (he : ∀ᶠ u in 𝓝 y, F (eval C w u) = f (a+u)) :
    lineDeriv ℂ F (eval C w y) (0,0,incline X v) = (↑(fderiv ℝ f (a+y) v):ℂ) := by
  have hk : HasFDerivAt (eval C w) ((0 : X →L[ℝ] (Fin (C.n+1) → ℂ)).prod
      ((0 : X →L[ℝ] ComplexSpace C.box.Y).prod (incline X))) y :=
    (hasFDerivAt_const (place C w).1 y).prodMk
      ((hasFDerivAt_const (place C w).2 y).prodMk (incline X).hasFDerivAt)
  have hc := (hF.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp y hk
  have ht := (ha.differentiableAt.hasFDerivAt.comp y ((hasFDerivAt_id y).const_add a))
  have hj := hc.unique ((Complex.ofRealCLM.hasFDerivAt.comp y ht).congr_of_eventuallyEq he)
  rw [hF.differentiableAt.lineDeriv_eq_fderiv]
  exact DFunLike.congr_fun hj v
theorem Displaced.diff (h : Displaced C q f) (v : X) : Displaced C q (fun x => fderiv ℝ f x v) := by
  obtain ⟨F,g,h,he⟩ := h
  refine ⟨_,_,h.line (0,0,incline X v),?_⟩
  have hh := nested_eventual ((environment (X := X) C).eventually (h.displaced tag_hol).analytic)
  filter_upwards [he,hh] with w he hh
  filter_upwards [he,hh,eventually_eventually_nhds.mpr he] with y ha hF he
  exact ⟨((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp ha.1.fderiv,
    variation v (q (C.back w)) y w ha.1 hF (he.mono fun _ h => h.2)⟩
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkDirections
section -- module Hilbert16.Interior.LinkRead
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Bridge
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {q : (Fin n → ℝ) →L[ℝ] X} {f : X → ℝ}
open Complexify Transfer in
theorem Displaced.source (h : Displaced C q f) : f ∘ q ∘ C.back ∈ Bridge.sourceRings.ring C := by
  obtain ⟨F,g,h,he⟩ := h
  have hk : C.layout.UniformAction (incline C.box.Y C.box.b)
      (fun x => F (Flags.Layout.append (x,0))) (fun y => g (y,0)) := h.freeze
  refine (StateGraph.Source.input (G := graph C) hk).congr (he.mono fun w hw => ?_)
  change F (Flags.Layout.append (place C w,0)) = (f (q (C.back w)):ℂ)
  simpa [eval] using hw.self_of_nhds.2
theorem Displaced.mobile (h : Displaced C q f) : f ∘ q ∘ C.back ∈ Bridge.mobileRing C :=
  Bridge.source_le_mobile C h.source
theorem Displaced.jet (h : Displaced C q f) (l : List X) : Displaced C q (directions f l) := by
  induction l with
  | nil => exact h
  | cons v l ih => exact ih.diff v
theorem Displaced.read (h : Displaced C q f) (l : List X) : Reads C (directions f l ∘ q ∘ C.back) Bridge.sourceRings := by
  intro p
  refine ((reads.member (R := Bridge.sourceRings) (h.jet l).source).mul (reads.of_regular (C.weights.regular_const (p 1)))).congr
    (Eventually.of_forall fun w => ?_)
  change _ * p 1 = p (directions f l (q (C.back w)))
  rw [← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
  rfl
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkRead
section -- module Hilbert16.Interior.LinkAtLimit
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links
open Elimination Bridge
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℂ Z]
  {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Flagged z} {q : (Fin N → ℝ) →L[ℝ] X} {D : Transfer.RealForm Y Z}
theorem Packet.at_limit {f : X → Y} (h : Packet C q D f) {y : Y} {s : Y → ℝ}
    (hy : Tendsto (f ∘ arg C q) (near C X) (𝓝 y)) (hs : AnalyticAt ℝ s y) : Step C q (s ∘ f) := by
  obtain ⟨r,hr,hg⟩ := Metric.eventually_nhds_iff.mp hs.eventually_analyticAt
  exact h.eval (S := closedBall y (r/2)) isClosed_closedBall
    (fun _ hx => hg ((mem_closedBall.mp hx).trans_lt (half_lt_self hr)))
    (hy.eventually (closedBall_mem_nhds _ (half_pos hr)))
omit [FiniteDimensional ℝ X] in
theorem directions_agree {f g : X → ℝ} {U : Set X} (hu : IsOpen U) (h : EqOn f g U) (l : List X) :
    EqOn (directions f l) (directions g l) U := by
  induction l with
  | nil => exact h
  | cons v l ih =>
    intro x hx
    have he : directions f l =ᶠ[𝓝 x] directions g l := (hu.eventually_mem hx).mono fun _ hw => ih hw
    exact DFunLike.congr_fun he.fderiv_eq v
theorem Displaced.read_on {f g : X → ℝ} {U : Set X} (hf : Displaced C q f)
    (hu : IsOpen U) (h : EqOn f g U) (hv : ∀ᶠ i in atTop, hits C q i ∈ U) (l : List X) :
    Reads C (directions g l ∘ q ∘ C.back) sourceRings := by
  refine (hf.read l).congr (eventually_bind.mpr ?_)
  filter_upwards [C.domain,hv] with i hi hh
  have he : q (C.back (C.box.atHit i)) ∈ U := by rw [C.hit,C.back_coords hi]; exact hh
  exact ((q.continuous.continuousAt.comp (C.analytic_back _).continuousAt).eventually
    (hu.eventually_mem he)).mono fun w hw => directions_agree hu h l hw
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkAtLimit
section -- module Hilbert16.Interior.LinkActionBound
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n : ℕ}
public def flat (y : Ordinary Q n) (a : ℝ) : Target Q n := (((y.1,y.2.1,0,y.2.2.1),a),y.2.2.2)
theorem analytic_target {x : Point Q n} (h : lower x ≠ 0) : AnalyticAt ℝ target x := by
  have hy := (nearArgs : Point Q n →L[ℝ] Ordinary Q n).analyticAt x
  have hl := (L : Point Q n →L[ℝ] ℝ).analyticAt x
  have hp := (lower : Point Q n →L[ℝ] ℝ).analyticAt x
  have he := analyticAt_snd.comp (analyticAt_snd.comp hy)
  have ht := (hl.div hp h).prod (analyticAt_fst.comp he)
  exact (((analyticAt_fst.comp hy).prod ((analyticAt_fst.comp (analyticAt_snd.comp hy)).prod ht)).prod hl).prod
    analyticAt_snd
variable {p : Q} {e b : ℝ} {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n}
    {H : Input Q n × Plane → ℝ}
theorem Hits.compact_length (h : Hits C q p b e) (T : Bridge.Clock C (lower ∘ q ∘ C.back))
    (hl : low C q L) (hf : ∀ y, dist y (p,0,0) ≤ e → ∀ W ≥ (0:ℝ), flat y W ∈ valid H) :
    Displaced C q (endpoint H ∘ target) := by
  obtain ⟨A,ha⟩ := h.key
  obtain ⟨M,hM⟩ := hl
  have hm : ∀ᶠ i in atTop, ‖L (hits C q i)‖ ≤ M := by
    filter_upwards [h,hM] with i hi hb
    rw [Real.norm_eq_abs,abs_of_nonneg hi.2.2]
    exact hb
  obtain ⟨K⟩ := Links.key C q L Transfer.RealForm.scalar hm
  have hk := ge_of_tendsto (limit_hits C q K.limit) (h.mono fun _ h => h.2.2)
  have hi := high C q lower T
  have hv := K.limit.mul (tendsto_inv_atTop_zero.comp hi)
  rw [mul_zero] at hv
  have hz := A.limit.snd_nhds.snd_nhds
  have hg : Tendsto (target ∘ arg C q) (near C (Point Q n)) (𝓝 (flat A.value K.value)) :=
    ((A.limit.fst_nhds.prodMk_nhds (A.limit.snd_nhds.fst_nhds.prodMk_nhds
      (hv.prodMk_nhds hz.fst_nhds))).prodMk_nhds K.limit).prodMk_nhds hz.snd_nhds
  have he := analytic_endpoint (hf _ ha _ hk)
  have hr := K.packet.scalar.mul (reciprocal lower T)
  have hy := A.full (A.ratio hr) K.packet.scalar
  refine (hy.at_limit hg he).done ?_
  filter_upwards [hg.eventually he.eventually_analyticAt,hi.eventually_gt_atTop 0] with x hx hi
  exact hx.comp_of_eq (analytic_target hi.ne') rfl
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionBound
section -- module Hilbert16.Interior.LinkActionRelative
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n m N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n} {p : Q} {b e r : ℝ}
    {F : Additive.Input Q n × Plane → ℝ} {H : Input Q n × Plane → ℝ} {v : Point Q n → ℝ → ℝ}
theorem read_slices (A : Keys C q) {ε : ℝ} (hε : 0 < ε)
    (hy : Packet C q plane Y) (hh : ∀ᶠ w in near C (Point Q n), Path F H v r (arg C q w))
    (hv : ∀ u d, 0 < d → u ∈ Time → u+d ∈ Time →
      (∀ᶠ w in near C (Point Q n), d*(Y (arg C q w)).1 ≤ ε) →
      Step C q (fun x => v x u) → Step C q (fun x => v x (u+d))) :
    Displaced C q (endpoint F) := by
  obtain ⟨_,_,c,_,_,_,_,hc⟩ := hy.center isClosed_univ (.of_forall fun _ => mem_univ _)
  have hs : Step C q (fun x => v x 0) := A.initial.congr (hh.mono fun _ h => h.normalized.1.symm)
  have ht : Step C q (fun x => v x 1) := Relax.walk (R := fun t => Step C q (fun x => v x t))
    (b := c.1) hε hs (fun u d hd h₀ h₁ he => hv u d hd h₀ h₁ ((hc.fst_nhds.const_mul d).eventually_le_const he))
  have he : Step C q (endpoint F) := ht.congr (hh.mono fun _ h => h.finish)
  exact he.done (hh.mono fun _ h => analytic_endpoint h.valid)
set_option maxHeartbeats 600000 in
theorem Hits.relative (h : Hits C q p b e) (hr : e < r) (hs : r < 1/2)
    (T : Bridge.Clock C (lower ∘ q ∘ C.back)) (S : Bridge.Clock C (L ∘ q ∘ C.back))
    (hl : S.r ≤ T.r) : Relative C q Y r := by
  obtain ⟨A,_⟩ := h.key
  have hp : Step C q (fun x => L x/lower x) := Links.fraction (q := q) lower T L S hl
  refine ⟨hs,A.ratio hp,?_⟩
  filter_upwards [h.close hr,(high C q L S).eventually_ge_atTop 0,(high C q lower T).eventually_ge_atTop 0] with w h hL hT
  exact ⟨div_nonneg hL hT,(small_args.mp h).2.2.1⟩
theorem finiteG {E : Profile n} {up : Bool} {f : KernelArg Q n → ℝ} (H : LawG E up f p)
    (h : Hits C q p b e) (he : e < r) (hr : r ≤ H.ε) (hy : Relative C q Y r)
    (T : Bridge.Clock C (L ∘ q ∘ C.back)) (hh : ∀ᶠ w in near C (Point Q n), GoodG E up f r (arg C q w)) :
    Displaced C q (endpoint ((Additive.kernel E up).field f)) := by
  obtain ⟨A,_⟩ := h.key
  refine read_slices A H.pos hy.packet (hh.mono fun _ h => h.path) ?_
  intro u d hd hu hv hy' hz
  have ha := (A.stageG E up hy hu hv).prod hz.packet
  let v : Point Q n →L[ℝ] ℝ := d • L
  have hv' : Bridge.Clock C (v ∘ q ∘ C.back) := T.scale hd
  refine ha.signal v hv' (Links.slow H.D) (S := closedBall ((p,0,0),0) H.ε)
    isClosed_closedBall (fun y hy => isOpen_ball.mem_nhds (H.inside y hy)) ?_
  filter_upwards [hh,(high C q v hv').eventually_gt_atTop H.D.far,hy',h.close he] with x h hv' hy' hq
  have he := small_args.mp hq
  exact stageG E up f H h hr hu hd.le hv hv' (he.1.trans hr) hy' (he.2.2.1.trans hr)
variable {q : (Fin N → ℝ) →L[ℝ] Wide Q m n}
theorem finiteH {S : Profile m} {E : Profile n} {β : Amplitudes n} {f : KernelArg (Q × Amplitudes m) n → ℝ}
    (H : LawH S E β f p) (h : Hits C q (p,0) b e) (he : e < r) (hr : r ≤ H.ε) (hy : Relative C q Y r)
    (T : Bridge.Clock C (L ∘ q ∘ C.back)) (hh : ∀ᶠ w in near C (Wide Q m n), GoodH S E β f r (arg C q w)) :
    Displaced C q (endpoint ((Additive.Annulus.kernel S E β).field f)) := by
  obtain ⟨A,_⟩ := h.key
  refine read_slices A H.pos hy.packet (hh.mono fun _ h => h.path) ?_
  intro u d hd hu hv hy' hz
  have ha := A.stageH S E β hy T hu hv hz
  let v : Wide Q m n →L[ℝ] ℝ := H.grid.s • (d • L)
  have hv' : Bridge.Clock C (v ∘ q ∘ C.back) := (T.scale hd).scale H.grid.pos
  refine ha.signal v hv' (Links.layer H.D) (S := closedBall ((p,0,0),0,0) H.ε)
    isClosed_closedBall (fun y hy => isOpen_ball.mem_nhds (H.inside y hy)) ?_
  filter_upwards [hh,((high C q L T).const_mul_atTop hd).eventually_gt_atTop H.threshold,hy',h.close he]
    with x h hv' hy' hq
  obtain ⟨hp,_,hs,_⟩ := small_args.mp hq
  rw [Prod.dist_eq] at hp
  exact stageH S E β f H h hr hu hd.le hv hv' ((le_of_max_le_left hp).trans hr) hy' (hs.trans hr)
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionRelative
section -- module Hilbert16.Interior.LinkCluster
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Transfer.Cluster.Family
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {I : Type} {M : Letters I} {J : Set Y} (F : Family M J)
    {V : Set X} {k : X → Y} (ho : IsOpen V) (hk : AnalyticOnNhd ℂ k V) (hm : MapsTo k V J)
public def reindex : Family M V where
  A := F.A
  M := F.M
  B := F.B
  g := F.g ∘ k
  u := F.u ∘ k
  openJ := ho
  hg i _ h := (F.hg i _ (hm h)).comp (hk _ h)
  hu _ h := (F.hu _ (hm h)).comp (hk _ h)
  fits _ h := F.fits _ (hm h)
  small _ h := F.small _ (hm h)
theorem reindex_value (c z : ℂ) (y : X) : (F.reindex ho hk hm).endpt ((c,z),y) = F.endpt ((c,z),k y) := rfl
theorem reindex_base (l) (c : ℂ) (y : X) :
    (F.reindex ho hk hm).coefficient l (c,y) = F.coefficient l (c,k y) := rfl
theorem reindex_admits {R : Rates F.A} (h : F.Admits R) : (F.reindex ho hk hm).Admits R :=
  ⟨h.letters,h.positive⟩
end Hilbert16.Transfer.Cluster.Family
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {J : Set Y} {r : Fin (n+1)}
theorem shiftDomain_open (h : IsOpen J) : IsOpen (shiftDomain n J) :=
  (h.preimage continuous_fst).inter (h.preimage (continuous_iff_continuousAt.mpr fun x =>
    (analytic_shiftOrd x).continuousAt))
namespace View
theorem shift (P : L.View bg J r) : L.View (liftBG bg (Point n Y)) (shiftDomain n J) r :=
  ⟨P.dep,fun i _ h => (P.analytic i _ h.1).comp analyticAt_fst⟩
variable {P : L.View bg J r} (A : P.Clock) (ρ : ℝ)
public def Clock.offset (u : Y × Point n Y) := A.high r ρ (u.2.1,shiftOrd u)
theorem Clock.analytic_offset {u : Y × Point n Y} (hu : u ∈ shiftDomain n J) : AnalyticAt ℂ (A.offset ρ) u := by
  have ht (j : Fin (n+1)) : AnalyticAt ℂ (fun p : Y × Point n Y => p.2.1 j) u :=
    ((ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _).comp
      (analyticAt_fst.comp analyticAt_snd)
  exact (analyticAt_const.mul (ht _)).add ((Finset.analyticAt_fun_sum _ fun j _ =>
    analyticAt_const.mul (ht j)).add ((A.analytic _ hu.2).comp (analytic_shiftOrd u)))
public def Clock.shift : P.shift.Clock := ⟨A.c,A.offset ρ,fun _ hu => A.analytic_offset ρ hu,A.dep⟩
theorem Clock.shift_high (x : Point n (Y × Point n Y)) :
    (A.shift ρ).high r ρ x = A.high r ρ (shiftPoint x) := by
  simp only [high,low,Clock.shift,offset,shiftPoint,shiftOrd,below,Prod.fst_add,Prod.snd_add,
    Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring
theorem Clock.shift_low (x : Point n (Y × Point n Y)) :
    (A.shift 0).low r x = A.low r (shiftPoint x) := by
  simpa only [high,Complex.ofReal_zero,zero_mul,zero_add] using A.shift_high 0 x
end View
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Interior.LinkCluster
section -- module Hilbert16.Interior.LinkStrongComparable
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {r : Fin (n+1)}
  {V : L.View bg J r} {I : Type} {M : Cluster.Letters I} {F : Cluster.Family M J}
public def shiftCluster (F : Cluster.Family M J) : Cluster.Family M (shiftDomain n J) :=
  F.reindex (shiftDomain_open F.openJ) (fun x _ => analytic_shiftOrd x) (fun _ h => h.2)
namespace Comparable
variable (P : Comparable V F)
public def shift : Comparable V.shift (shiftCluster F) where
  D := P.D.shift P.ρ
  E := P.E.shift 0
  ρ := P.ρ
  rate := P.rate
  R := P.R
  admits := ⟨P.admits.letters,P.admits.positive⟩
theorem shift_value : P.shift.value = P.value ∘ shiftPoint := by
  funext x
  change F.endpt (((P.E.shift 0).low r x / (P.D.shift P.ρ).high r P.ρ x,
    (P.D.shift P.ρ).high r P.ρ x),shiftOrd x.2) = _
  rw [P.E.shift_low,P.D.shift_high]
  rfl
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [l.NeBot] {y : Y}
theorem strong (hj : J ∈ 𝓝 y) : L.Displaced bg y P.value P.base := by
  obtain ⟨D,hd,hc,hg,hsd⟩ := P.shift.side_family
  exact ⟨D,⟨_,shiftDomain_mem hj,hg.development hsd,hg.clean⟩,EventuallyEq.of_eq (hd.trans P.shift_value),EventuallyEq.of_eq hc⟩
end Comparable
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Interior.LinkStrongComparable
section -- module Hilbert16.Interior.LinkUniformView
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {g : Frame β} {n q : ℕ}
    {L : Layout f l n} {H : Layout g m q} (R : L.RateMap H)
    {Y X : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {bg : Fin (n+1) → Y → ℂ} {c : Fin (q+1) → X → ℂ} {J : Set Y} {K : Set X}
    {r : Fin (n+1)} {V : L.View bg J r} {W : H.View c K (R.index r)}
    {p : X → Y} (hp : AnalyticOnNhd ℂ p K) (hk : MapsTo p K J) {s : Fin (n+1)} (hs : s ≤ r)
public def View.Clock.embed (A : V.Clock) : W.Clock where
  c := R.weights s A.c
  a := A.a ∘ p
  analytic _ hx := (A.analytic _ (hk hx)).comp (hp _ hx)
  dep _ _ h := R.weights_dep (fun j hj => A.dep j (hj.trans_le hs)) h
theorem View.Clock.embed_low (A : V.Clock) (x : Point q X) :
    (A.embed (W := W) R hp hk hs).low (R.index s) x = A.low s (R.project p x) := by
  unfold low
  change (∑ j ∈ Finset.Iio (R.index s), (R.weights s A.c j:ℂ)*x.1 j) + A.a (p x.2) = _
  rw [R.weights_sum]
  rfl
theorem View.Clock.embed_high (A : V.Clock) (t : ℝ) (x : Point q X) :
    (A.embed (W := W) R hp hk hs).high (R.index s) t x = A.high s t (R.project p x) := by
  unfold high
  rw [A.embed_low (W := W) R hp hk hs]
  rfl
public def cleanBG (H : Layout g m q) (c : Fin (q+1) → X → ℂ) (i : Fin (q+1)) : X → ℂ := by
  classical
  exact if H.dep i then c i else 0
omit [NormedAddCommGroup X] [NormedSpace ℂ X] in
lemma cleanBG_dep (i : Fin (q+1)) (h : H.dep i) : cleanBG H c i = c i := by
  simp [cleanBG,h]
theorem analytic_clean {x : X} (hc : ∀ i,H.dep i → AnalyticAt ℂ (c i) x) (i) :
    AnalyticAt ℂ (cleanBG H c i) x := by
  unfold cleanBG
  split
  · exact hc _ ‹_›
  exact analyticAt_const
theorem window_view {x : X} (ht : L.dep r) (hc : ∀ i,H.dep i → AnalyticAt ℂ (c i) x)
    {K : Set X} (hx : K ∈ 𝓝 x) : ∃ I ∈ 𝓝 x, IsOpen I ∧ I ⊆ K ∧ H.View (cleanBG H c) I (R.index r) := by
  let I := interior {x | x ∈ K ∧ ∀ i,AnalyticAt ℂ (cleanBG H c i) x}
  exact ⟨I,interior_mem_nhds.mpr (Filter.Eventually.and hx (eventually_all.mpr
    fun i => (analytic_clean hc i).eventually_analyticAt)),isOpen_interior,fun _ h => (interior_subset h).1,
    R.dep _ ht,fun i _ h => (interior_subset h).2 i⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Interior.LinkUniformView
section -- module Hilbert16.Interior.LinkUniformComparable
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout.Comparable
open Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {r : Fin (n+1)} {y : Y}
  {V : L.View bg J r} {I : Type} {M : Cluster.Letters I} {F : Cluster.Family M J} (P : Comparable V F)
theorem jets [l.NeBot] (hj : J ∈ 𝓝 y) : L.JetDisplaced bg y P.value P.base := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp P.shift.safe
  obtain ⟨D,hd,hc,hg,hs,hf⟩ := P.shift.freezing_family (shiftDomain_open F.openJ) hM
  exact ⟨D,⟨_,shiftDomain_mem hj,hg.development hs,hg.clean,0,M,hf.since 0⟩,
    EventuallyEq.of_eq (hd.trans P.shift_value),EventuallyEq.of_eq hc⟩
theorem uniform (hj : J ∈ 𝓝 y) : L.UniformAction y P.value P.base := by
  intro β m _ a q H R hR X _ _ _ _ _ c x hc
  let d := liftBG c Y
  have h₀ (i) (hi : H.dep i) : AnalyticAt ℂ (d i) (x,y) := (hc i hi).comp_of_eq analyticAt_fst rfl
  obtain ⟨K,hK,ho,hk,W⟩ := window_view R V.dep h₀ ((continuous_snd.tendsto (x,y)).eventually hj)
  have hp : AnalyticOnNhd ℂ (Prod.snd : X × Y → Y) K := fun _ _ => analyticAt_snd
  let D := F.reindex ho hp hk
  let Q : Comparable W D :=
    ⟨P.D.embed R hp hk le_rfl,P.E.embed R hp hk le_rfl,P.ρ,P.rate,P.R,P.admits.letters,P.admits.positive⟩
  have hv : Q.value = P.value ∘ R.project Prod.snd := by
    funext w
    change F.endpt (((P.E.embed (W:=W) R hp hk le_rfl).low (R.index r) w /
      (P.D.embed (W:=W) R hp hk le_rfl).high (R.index r) P.ρ w,
      (P.D.embed (W:=W) R hp hk le_rfl).high (R.index r) P.ρ w),w.2.2) = _
    rw [P.D.embed_high (W:=W) R hp hk le_rfl,P.E.embed_low (W:=W) R hp hk le_rfl]
    rfl
  have h := Q.jets hK
  rw [hv] at h
  exact h.change (.of_forall fun y i hi => congrFun (cleanBG_dep i hi) y)
end Hilbert16.Flags.Layout.Comparable
end
end -- module Hilbert16.Interior.LinkUniformComparable
section -- module Hilbert16.Interior.LinkComparableClock
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Interior.Links
open Flags Flags.Layout Elimination Transfer.Cluster
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {f g : C.box.Scalar} (H : Bridge.Clock C f) (K : Bridge.Clock C g)
  (v w : X →L[ℝ] ℝ) (I : Set (Ordinary C X))
public def slope := K.a K.r / H.a H.r
theorem slope_pos : 0 < slope H K := div_pos K.pos H.pos
theorem view : C.layout.View (tags C X) I H.r := ⟨H.support _ H.pos.ne',fun i x _ => analytic_tags i x⟩
public def principal : (view H I).Clock :=
  ⟨H.a,extra H v,fun x _ => analytic_extra H v x,fun j _ => H.support j⟩
public def secondary : (view H I).Clock where
  c j := K.a j - slope H K * H.a j
  a y := extra K w y - slope H K * extra H v y
  analytic y _ := (analytic_extra K w y).sub (analyticAt_const.mul (analytic_extra H v y))
  dep j _ h := by
    by_cases hk : K.a j = 0
    · exact H.support j (fun he => h (by simp [hk,he]))
    exact K.support j hk
theorem secondary_eq (he : K.r = H.r) (x : FramePoint C X) :
    (secondary H K v w I).low H.r x = action K w x - slope H K * action H v x := by
  have ha : (slope H K:ℂ)*(H.a H.r:ℂ) = (K.a H.r:ℂ) := by
    rw [← Complex.ofReal_mul,slope,div_mul_cancel₀ _ H.pos.ne',he]
  simp only [View.Clock.low,secondary,action,he,Complex.ofReal_sub,Complex.ofReal_mul,sub_mul,
    Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
  linear_combination (x.1 H.r)*ha
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {ι : Type} {M : Letters ι} {J : Set Y} (F : Transfer.Cluster.Family M J)
  {R : Rates F.A} {k : Ordinary C X → Y}
theorem paired_clock (he : K.r = H.r) (hR : F.Admits R)
    (hk : AnalyticAt ℂ k (center C X)) (hj : k (center C X) ∈ J) :
    ∃ a, C.layout.UniformAction (center C X)
      (fun x => F.endpt (((action K w x - slope H K * action H v x)/action H v x,
         action H v x),k x.2)) a := by
  let I := interior {y | AnalyticAt ℂ k y ∧ k y ∈ J}
  have hm : I ∈ 𝓝 (center C X) := interior_mem_nhds.mpr
    (hk.eventually_analyticAt.and (hk.continuousAt.eventually (F.openJ.mem_nhds hj)))
  let D := F.reindex (V := I) isOpen_interior (fun _ h => (interior_subset h).1) (fun _ h => (interior_subset h).2)
  let P : Layout.Comparable (view H I) D :=
    ⟨principal H v I,secondary H K v w I,H.a H.r,H.pos,R,hR.letters,hR.positive⟩
  have hu : P.value = fun x => F.endpt (((action K w x - slope H K * action H v x)/action H v x,
         action H v x),k x.2) := by
    funext x
    change F.endpt (((secondary H K v w I).low H.r x / action H v x,action H v x),k x.2) = _
    exact congrArg (fun a => F.endpt ((a / action H v x,action H v x),k x.2)) (secondary_eq H K v w I he x)
  exact ⟨_,hu ▸ P.uniform hm⟩
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkComparableClock
section -- module Hilbert16.Interior.LinkSlope
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Interior.Links
open Elimination
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {f g : C.box.Scalar}
    (H : Bridge.Clock C f) (K : Bridge.Clock C g)
theorem relative_eq (he : K.r = H.r) : Tendsto (g/f) C.box.ranges (𝓝 (slope H K)) := by
  have ha := Bridge.clock_ratio C K.a K.r K.u K.c K.equal
  have hb := Bridge.clock_ratio C H.a H.r H.u H.c H.equal
  refine (ha.div hb H.pos.ne').congr' ?_
  filter_upwards [(C.scales_grow C.box.b H.r).eventually_gt_atTop 0,H.grows.eventually_gt_atTop 0] with w h₁ h₂
  change (g w/C.scales K.r w)/(f w/C.scales H.r w) = g w/f w
  rw [he]
  field_simp
theorem relative_lt (he : K.r < H.r) : Tendsto (g/f) C.box.ranges (𝓝 0) := by
  have ha := Bridge.clock_ratio C K.a K.r K.u K.c K.equal
  have hb := Bridge.clock_ratio C H.a H.r H.u H.c H.equal
  have hc := (C.scales_ordered C.box.b he).tendsto_div_nhds_zero
  have ht := (ha.div hb H.pos.ne').mul hc
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [(C.scales_grow C.box.b H.r).eventually_gt_atTop 0,
    (C.scales_grow C.box.b K.r).eventually_gt_atTop 0,H.grows.eventually_gt_atTop 0] with w h₁ h₂ h₃
  change (g w/C.scales K.r w)/(f w/C.scales H.r w)*(C.scales K.r w/C.scales H.r w) = g w/f w
  field_simp
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (q : (Fin n → ℝ) →L[ℝ] X) (v w : X →L[ℝ] ℝ) (T : Bridge.Clock C (v ∘ q ∘ C.back))
include T in
theorem relative_near {s : ℝ} (ht : Tendsto ((w ∘ q ∘ C.back)/(v ∘ q ∘ C.back)) C.box.ranges (𝓝 s)) :
    Tendsto (fun x => w (arg C q x)/v (arg C q x)) (near C X) (𝓝 s) := by
  let y := fun x => q (C.back x)
  have hp : ∀ᶠ x in C.box.ranges, v (y x) ≠ 0 := (T.grows.eventually_gt_atTop 0).mono fun _ h => h.ne'
  have hc (x) : ContinuousAt y x := q.continuous.continuousAt.comp (C.analytic_back x).continuousAt
  have hv : Tendsto (fun x => w (y x)/v (y x)) C.box.nearby (𝓝 s) := by
    refine tendsto_def.mpr fun u hu => eventually_bind.mpr ?_
    filter_upwards [ht.eventually (eventually_eventually_nhds.mpr hu),hp] with x hx hp
    exact ((w.continuous.continuousAt.comp (hc x)).div (v.continuous.continuousAt.comp (hc x)) hp).eventually hx
  have h₀ : ∀ᶠ x in C.box.nearby, v (y x) ≠ 0 := by
    refine eventually_bind.mpr ?_
    exact hp.mono fun x h => (v.continuous.continuousAt.comp (hc x)).eventually_ne h
  have hh (a : X →L[ℝ] ℝ) : Tendsto (fun x : Env C X => a x.2 / v (arg C q x)) (near C X) (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,comp_apply] using
      ((a.continuous.tendsto 0).comp tendsto_snd).mul (tendsto_inv_atTop_zero.comp (high C q v T))
  have h := ((hv.comp tendsto_fst).mul ((hh v).const_sub 1)).add (hh w)
  rw [sub_zero,mul_one,add_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_fst.eventually h₀,(high C q v T).eventually_gt_atTop 0] with x h₀ hx
  change w (y x.1) / v (y x.1)*(1-v x.2/v (arg C q x)) + w x.2/v (arg C q x) = _
  change 0 < v (arg C q x) at hx
  field_simp
  simp only [arg,map_add,y]
  ring
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkSlope
section -- module Hilbert16.Interior.LinkScaleId
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ}
    (L : Layout f l n) {b : ℝ} {i j k : Fin (n+1)}
theorem independent_limits (a : Fin (n+1) → ℝ)
    (h : Tendsto (∑ i, a i • L.scale i) l (𝓝 b)) : a = 0 := by
  classical
  let S := Finset.univ.filter (fun i => a i ≠ 0)
  by_cases hs : S.Nonempty
  swap
  · ext i
    by_contra he
    exact hs ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  let k := S.max' hs
  have hk := (Finset.mem_filter.mp (S.max'_mem hs)).2
  have hp := L.grows k
  have ht (i) (_ : i ∈ Finset.univ) :
      Tendsto (fun x => a i*L.scale i x / L.scale k x) l (𝓝 (if i=k then a k else 0)) := by
    by_cases he : i = k
    · subst i
      rw [if_pos rfl]
      refine tendsto_const_nhds.congr' ?_
      exact (hp.eventually_gt_atTop 0).mono fun _ h => (mul_div_cancel_right₀ _ h.ne').symm
    rw [if_neg he]
    by_cases hh : a i = 0
    · simp [hh]
    have ha : i < k := lt_of_le_of_ne (S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)) he
    simpa only [mul_zero,mul_div_assoc] using ((L.order i k).mp ha).tendsto_div_nhds_zero.const_mul (a i)
  have ha := tendsto_finsetSum _ ht
  have hh := h.mul (tendsto_inv_atTop_zero.comp hp)
  simp only [mul_zero,comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← div_eq_mul_inv,Finset.sum_div] at hh
  have he := tendsto_nhds_unique ha hh
  simp at he
  exact (hk he).elim
theorem coeff_mul (hi : L.dep i) (hj : L.dep j) (hk : L.dep k) (hb : 0 < b)
    (h : Tendsto (L.scale j * L.scale k / L.scale i) l (𝓝 b)) :
    L.coeff i - L.coeff j = L.coeff k := by
  have ht : Tendsto (L.anchorLog j + L.anchorLog k - L.anchorLog i) l (𝓝 (Real.log b)) := by
    refine (h.log hb.ne').congr' ?_
    filter_upwards [(L.grows i).eventually_gt_atTop 0,(L.grows j).eventually_gt_atTop 0,
      (L.grows k).eventually_gt_atTop 0] with x hi hj hk
    change Real.log (L.scale j x * L.scale k x / L.scale i x) = _
    rw [Real.log_div (mul_ne_zero hj.ne' hk.ne') hi.ne',Real.log_mul hj.ne' hk.ne']
    rfl
  obtain ⟨a,ha⟩ := L.background_converges i
  obtain ⟨b,hb⟩ := L.background_converges j
  obtain ⟨c,hc⟩ := L.background_converges k
  have he : L.background j + L.background k - L.background i - (L.anchorLog j + L.anchorLog k - L.anchorLog i) =
      ∑ u, (L.coeff i - L.coeff j - L.coeff k) u • L.scale u := by
    simp only [L.relation hi,L.relation hj,L.relation hk,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
    abel
  have hs := ((hb.add hc).sub ha).sub ht
  exact sub_eq_zero.mp (L.independent_limits _ (hs.congr' (.of_eq he)))
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Interior.LinkScaleId
section -- module Hilbert16.Interior.LinkScaleRatio
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Flags Elimination
theorem product_limit {α : Type} {l : Filter α} {v w a : α → ℝ}
    (hv : Tendsto v l atTop) (h : ∀ᶠ x in l, |a x*w x-v x| ≤ 1) :
    Tendsto (a*w/v) l (𝓝 1) := by
  have hh : Tendsto (fun x => (a x*w x-v x)/v x) l (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_inv_atTop_zero.comp hv)
    filter_upwards [h,hv.eventually_gt_atTop 0] with x h hv
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hv]
    exact (div_le_div_of_nonneg_right h hv.le).trans_eq (one_div _)
  have ht := hh.add_const 1
  rw [zero_add] at ht
  refine ht.congr' ((hv.eventually_gt_atTop 0).mono fun x hx => ?_)
  change (a x*w x-v x)/v x+1 = a x*w x/v x
  field_simp
  ring
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {v w b : (Fin n → ℝ) → ℝ}
  (L : Bridge.Clock C (v ∘ C.back)) (W : Bridge.Clock C (w ∘ C.back))
public abbrev samples (C : Flagged z) := Filter.map (z ∘ C.σ) atTop
theorem sample_limit {α : Type} {l : Filter α} {g : (Fin n → ℝ) → α}
    (h : Tendsto (g ∘ C.back) C.box.ranges l) : Tendsto g (samples C) l := by
  refine tendsto_map'_iff.mpr ((h.comp C.box.hits).congr' ?_)
  filter_upwards [C.domain] with i hi
  exact congrArg g (C.back_coords hi)
theorem sample_ratio : Tendsto (v / C.layout.scale L.r) (samples C) (𝓝 (L.a L.r)) :=
  sample_limit (Bridge.clock_ratio C L.a L.r L.u L.c L.equal)
public def Split (C : Flagged z) (r s : Fin (C.n+1)) :=
  ∃ t < r, C.layout.dep t ∧ C.layout.coeff r - C.layout.coeff s = C.layout.coeff t
theorem ratio_split (B : Bridge.Clock C (b ∘ C.back)) (hh : Tendsto (b*w/v) (samples C) (𝓝 1)) :
    Split C L.r W.r := by
  let c := (1*L.a L.r)/(W.a W.r*B.a B.r)
  have hc : 0 < c := div_pos (mul_pos zero_lt_one L.pos) (mul_pos W.pos B.pos)
  have h₁ := C.layout.grows L.r
  have h₂ := C.layout.grows W.r
  have h₃ := C.layout.grows B.r
  have h : Tendsto (C.layout.scale W.r*C.layout.scale B.r/C.layout.scale L.r) (samples C) (𝓝 c) := by
    refine ((hh.mul (sample_ratio L)).div ((sample_ratio W).mul (sample_ratio B)) (mul_pos W.pos B.pos).ne').congr' ?_
    filter_upwards [(sample_limit L.grows).eventually_gt_atTop 0,(sample_limit W.grows).eventually_gt_atTop 0,
      (sample_limit B.grows).eventually_gt_atTop 0,h₁.eventually_gt_atTop 0,h₂.eventually_gt_atTop 0,h₃.eventually_gt_atTop 0]
      with x hL hW hB h₁ h₂ h₃
    simp only [Pi.mul_apply,Pi.div_apply]
    field_simp
  have hb : B.r < L.r := by
    by_contra! he
    have hdiv : Tendsto (C.layout.scale W.r*C.layout.scale B.r/C.layout.scale L.r) (samples C) atTop := by
      refine tendsto_atTop_mono' _ ?_ h₂
      filter_upwards [h₁.eventually_gt_atTop 0,h₂.eventually_ge_atTop 0,C.layout.ordered he] with x h₁ h₂ h₃
      exact (le_div_iff₀ h₁).mpr (mul_le_mul_of_nonneg_left h₃ h₂)
    exact not_tendsto_nhds_of_tendsto_atTop hdiv _ h
  have hj := B.support _ B.pos.ne'
  exact ⟨B.r,hb,hj,C.layout.coeff_mul (L.support _ L.pos.ne') (W.support _ W.pos.ne') hj hc h⟩
public def Proxy (C : Flagged z) (v w : (Fin n → ℝ) → ℝ) :=
  ∃ b : (Fin n → ℝ) →L[ℝ] ℝ, ∀ᶠ x in samples C, 0 ≤ b x ∧ |b x*w x-v x| ≤ 1
theorem Proxy.split (h : Proxy C v w) (hr : W.r < L.r) : Split C L.r W.r := by
  obtain ⟨b,hb⟩ := h
  have hp := product_limit (sample_limit L.grows) (hb.mono fun _ h => h.2)
  rcases Bridge.linear_clock C b (hb.mono fun _ h => h.1) with ⟨a,c,hc⟩|H
  · have ha : Tendsto b (samples C) (𝓝 (a C.box.b+c)) :=
      sample_limit ((((a.continuous.tendsto _).comp tendsto_snd).add_const c).congr' (.of_forall fun x => (hc x).symm))
    have ht : Tendsto (w/v) (samples C) (𝓝 0) := sample_limit (relative_lt L W hr)
    have hz : Tendsto (⇑b*w/v) (samples C) (𝓝 0) := by
      have hh := ha.mul ht
      rw [mul_zero] at hh
      exact hh.congr' (.of_forall fun x => (mul_div_assoc _ _ _).symm)
    exact (one_ne_zero (tendsto_nhds_unique hp hz)).elim
  exact ratio_split L W H.some hp
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkScaleRatio
section -- module Hilbert16.Interior.LinkGate
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Bridge Elimination
variable (a : Atom) (v w : a.A.X →L[ℝ] ℝ)
public abbrev guarded : Atom where
  A := Bridge.space (a.A.X × ℝ × ℝ)
  B := a.B
  box := {x | x.1 ∈ a.box ∧ 0 < x.2.1 ∧ |x.2.1*w x.1-v x.1| < 1 ∧
    0 < x.2.2 ∧ |x.2.2*v x.1-w x.1| < 1}
  openBox := by
    have H (g : a.A.X × ℝ × ℝ → ℝ) (h : Continuous g) (v w : a.A.X →L[ℝ] ℝ) :
        IsOpen {x | 0 < g x ∧ |g x*w x.1-v x.1| < 1} :=
      (isOpen_lt continuous_const h).inter (isOpen_lt
        ((h.mul (w.continuous.comp continuous_fst)).sub (v.continuous.comp continuous_fst)).abs continuous_const)
    have ht := (a.openBox.preimage continuous_fst).inter
      ((H _ continuous_snd.fst v w).inter (H _ continuous_snd.snd w v))
    simpa only [Set.inter_def,mem_preimage,mem_ofPred_eq,and_assoc] using ht
  f x := a.f x.1
  extension := by
    intro x hx
    have h : x.1 ∈ closure a.box := by
      refine closure_minimal (t := Prod.fst ⁻¹' closure a.box) ?_ (isClosed_closure.preimage continuous_fst) hx
      exact fun x h => subset_closure h.1
    exact (a.extension _ h).comp analyticAt_fst
public def WithRatios := ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z) (q : (Fin n → ℝ) →L[ℝ] a.A.X),
  (∀ᶠ i in atTop, q (z (C.σ i)) ∈ a.box) → Proxy C (v ∘ q) (w ∘ q) → Proxy C (w ∘ q) (v ∘ q) →
  ∀ l, Reads C (directions a.f l ∘ q ∘ C.back) Bridge.sourceRings
variable {a v w}
theorem WithRatios.channel (h : WithRatios a v w) : (guarded a v w).Channels Bridge.sourceRings := by
  intro n z C q hi l
  let P := ContinuousLinearMap.fst ℝ a.A.X (ℝ × ℝ)
  let Q := (ContinuousLinearMap.snd ℝ a.A.X (ℝ × ℝ)).comp q
  have hv : Proxy C (v ∘ P.comp q) (w ∘ P.comp q) :=
    ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).comp Q,hi.mono fun _ hh => ⟨hh.2.1.le,hh.2.2.1.le⟩⟩
  have hw : Proxy C (w ∘ P.comp q) (v ∘ P.comp q) :=
    ⟨(ContinuousLinearMap.snd ℝ ℝ ℝ).comp Q,hi.mono fun _ hh => ⟨hh.2.2.2.1.le,hh.2.2.2.2.le⟩⟩
  refine (h C (P.comp q) (hi.mono fun _ hh => hh.1) hv hw (l.map P)).congr ?_
  filter_upwards [inside C q hi] with x hx
  exact (directions_pull P l (x := q (C.back x)) (a.analytic _ hx.1)).symm
theorem WithRatios.code (h : WithRatios a v w) (hp : ∀ x ∈ a.box, 0 < v x ∧ 0 < w x) :
    Code {b | b.Channels Bridge.sourceRings} a.box a.f := by
  have hv : Code {b | b.Channels Bridge.sourceRings} a.box v := Code.linear v
  have hw : Code {b | b.Channels Bridge.sourceRings} a.box w := Code.linear w
  have hf := (Code.linear (ContinuousLinearMap.id ℝ a.A.X)).pair
    ((hv.div hw (fun x hx => (hp x hx).2.ne')).pair (hw.div hv (fun x hx => (hp x hx).1.ne')))
  refine (Code.atom (T := {b | b.Channels Bridge.sourceRings}) (a := guarded a v w) (.transfer h.channel)).comp hf ?_
  intro x hx
  obtain ⟨hs,ht⟩ := hp x hx
  refine ⟨hx,div_pos hs ht,?_,div_pos ht hs,?_⟩
  · change |v x/w x*w x-v x| < 1
    rw [div_mul_cancel₀ _ ht.ne',sub_self,abs_zero]; exact zero_lt_one
  change |w x/v x*v x-w x| < 1
  rw [div_mul_cancel₀ _ hs.ne',sub_self,abs_zero]; exact zero_lt_one
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkGate
section -- module Hilbert16.Interior.LinkLogProxy
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Flags Elimination
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {v : (Fin n → ℝ) → ℝ}
  (L : Bridge.Clock C (v ∘ C.back))
public def Logged (C : Flagged z) (v : (Fin n → ℝ) → ℝ) :=
  ∃ b : (Fin n → ℝ) →L[ℝ] ℝ, ∀ᶠ x in samples C, |Real.exp (b x)-v x| ≤ 1
theorem Logged.support (h : Logged C v) : ∀ i,C.layout.coeff L.r i ≠ 0 → C.layout.dep i := by
  obtain ⟨b,hb⟩ := h
  have hL := sample_limit L.grows
  have hp := product_limit (a:=Real.exp ∘ b) (w:=1) hL (hb.mono fun x hx => by simpa using hx)
  have he : Tendsto (fun x => Real.exp (b x)/C.layout.scale L.r x) (samples C) (𝓝 (L.a L.r)) := by
    have hp := hp.mul (sample_ratio L)
    rw [one_mul] at hp
    refine hp.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with x hx
    change Real.exp (b x)*1/v x*(v x/C.layout.scale L.r x) = _
    rw [mul_one,div_mul_div_cancel₀ hx.ne']
  have hlog : Tendsto (fun x => b x - C.layout.anchorLog L.r x) (samples C) (𝓝 (Real.log (L.a L.r))) := by
    refine (he.log L.pos.ne').congr' ?_
    filter_upwards [(C.layout.grows L.r).eventually_gt_atTop 0] with x hx
    rw [Real.log_div (Real.exp_ne_zero _) hx.ne',Real.log_exp]
    rfl
  obtain ⟨B⟩ := Bridge.affine_linear C b
  have hu : Tendsto (fun x => b x - ∑ i,B.a i*C.layout.scale i x) (samples C) (𝓝 (B.u C.box.b+B.c)) := by
    refine sample_limit ((((B.u.continuous.tendsto _).comp tendsto_snd).add_const B.c).congr' ?_)
    refine .of_forall fun w => ?_
    change _ = (b ∘ C.back) w - ∑ i,B.a i*C.scales i w
    rw [B.equal,add_sub_cancel_left]
    rfl
  obtain ⟨c,hc⟩ := C.layout.background_converges L.r
  have h₁ := ((hlog.add hc).sub hu)
  have h₂ : B.a = C.layout.coeff L.r := by
    apply sub_eq_zero.mp
    refine C.layout.independent_limits _ (h₁.congr' (.of_forall fun x => ?_))
    rw [C.layout.relation (L.support _ L.pos.ne')]
    simp only [Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,sub_mul,Finset.sum_sub_distrib]
    abel
  rw [← h₂]
  exact B.support
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkLogProxy
section -- module Hilbert16.Interior.LinkLogGate
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Bridge Elimination
variable (a : Atom) (v w : a.A.X →L[ℝ] ℝ)
public abbrev marked : Atom where
  A := Bridge.space (a.A.X × ℝ × ℝ)
  B := a.B
  box := {x | x.1 ∈ a.box ∧ |Real.exp x.2.1-v x.1| < 1 ∧ |Real.exp x.2.2-w x.1| < 1}
  openBox := (a.openBox.preimage continuous_fst).inter
    ((isOpen_lt ((Real.continuous_exp.comp continuous_snd.fst).sub (v.continuous.comp continuous_fst)).abs continuous_const).inter
    (isOpen_lt ((Real.continuous_exp.comp continuous_snd.snd).sub (w.continuous.comp continuous_fst)).abs continuous_const))
  f x := a.f x.1
  extension := by
    intro x hx
    have h : x.1 ∈ closure a.box := by
      refine closure_minimal (t := Prod.fst ⁻¹' closure a.box) ?_ (isClosed_closure.preimage continuous_fst) hx
      exact fun x h => subset_closure h.1
    exact (a.extension _ h).comp analyticAt_fst
public def WithLogs := ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z) (q : (Fin n → ℝ) →L[ℝ] a.A.X),
  (∀ᶠ i in atTop, q (z (C.σ i)) ∈ a.box) → Proxy C (v ∘ q) (w ∘ q) →
  Logged C (v ∘ q) → Logged C (w ∘ q) →
  ∀ l, Reads C (directions a.f l ∘ q ∘ C.back) Bridge.sourceRings
variable {a v w}
theorem WithLogs.code (h : WithLogs a v w) (hp : ∀ x ∈ a.box, 0 < v x ∧ 0 < w x) :
    Code {b | b.Channels Bridge.sourceRings} a.box a.f := by
  let P := ContinuousLinearMap.fst ℝ a.A.X (ℝ × ℝ)
  have he : WithRatios (marked a v w) (v.comp P) (w.comp P) := by
    intro n z C q hi hv _ l
    let Q := (ContinuousLinearMap.snd ℝ a.A.X (ℝ × ℝ)).comp q
    have ht : Logged C (v ∘ P.comp q) :=
      ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).comp Q,hi.mono fun _ hh => hh.2.1.le⟩
    have hw : Logged C (w ∘ P.comp q) :=
      ⟨(ContinuousLinearMap.snd ℝ ℝ ℝ).comp Q,hi.mono fun _ hh => hh.2.2.le⟩
    refine (h C (P.comp q) (hi.mono fun _ hh => hh.1) hv ht hw (l.map P)).congr ?_
    filter_upwards [inside C q hi] with x hx
    exact (directions_pull P l (x := q (C.back x)) (a.analytic _ hx.1)).symm
  have hv : Code {b | b.Channels Bridge.sourceRings} a.box v := Code.linear v
  have hw : Code {b | b.Channels Bridge.sourceRings} a.box w := Code.linear w
  have hf := (Code.linear (ContinuousLinearMap.id ℝ a.A.X)).pair
    ((hv.log (fun x hx => (hp x hx).1)).pair (hw.log (fun x hx => (hp x hx).2)))
  refine (he.code fun _ hx => hp _ hx.1).comp hf ?_
  intro x hx
  change x ∈ a.box ∧ |Real.exp (Real.log (v x))-v x| < 1 ∧ |Real.exp (Real.log (w x))-w x| < 1
  simp only [Real.exp_log (hp x hx).1,Real.exp_log (hp x hx).2,sub_self,abs_zero]
  exact ⟨hx,zero_lt_one,zero_lt_one⟩
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkLogGate
section -- module Hilbert16.Interior.LinkActionCases
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Elimination
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n N : ℕ} {z : ℕ → Fin N → ℝ} {C : Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n} {p : Q} {b e r : ℝ}
    {F : Additive.Input Q n × Plane → ℝ} {H : Input Q n × Plane → ℝ}
theorem Hits.floor (h : Hits C q p b e) (hb : 0 < b) :
    ∀ᶠ w in near C (Point Q n), b/2 ≤ lower (arg C q w) := by
  have hv := h.mono fun _ h => h.2.1
  rcases growth C q lower (hv.mono fun _ h => hb.le.trans h) with ⟨M,hM⟩|T
  · obtain ⟨A⟩ := Links.key C q lower Transfer.RealForm.scalar
      ((hv.and hM).mono fun i hi => by rw [Real.norm_eq_abs,abs_of_pos (hb.trans_le hi.1)]; exact hi.2)
    exact A.limit.eventually_const_le ((half_lt_self hb).trans_le (ge_of_tendsto (limit_hits C q A.limit) hv))
  exact (high C q lower T.some).eventually_ge_atTop _
public def Narrow (p : Q) (b r : ℝ) (x : Point Q n) :=
  dist (nearArgs x) (p,0,0) ≤ r ∧ b/2 ≤ lower x ∧ 0 < L x
theorem Hits.narrow (h : Hits C q p b e) (hb : 0 < b) (he : e < r)
    (T : Bridge.Clock C (L ∘ q ∘ C.back)) : ∀ᶠ w in near C (Point Q n), Narrow p b r (arg C q w) :=
  (h.close he).and ((h.floor hb).and (high C q L T |>.eventually_gt_atTop 0))
theorem Narrow.strict {x : Point Q n} (h : Narrow p b r x) (hb : 0 < b) (hr : r < 1/2) :
    Strict x.1.2.2 :=
  ⟨⟨(half_pos hb).trans_le h.2.1,(sub_pos.mp h.2.2).le,(small_args.mp h.1).2.2.1.trans_lt hr⟩,sub_pos.mp h.2.2⟩
public def Ahead (T : Bridge.Clock C (L ∘ q ∘ C.back)) :=
  Logged C (L ∘ q) ∧ Logged C (lower ∘ q) ∧
    (low C q lower ∨ ∃ S : Bridge.Clock C (lower ∘ q ∘ C.back), S.r < T.r ∧ Split C T.r S.r)
public def Beyond (F : Additive.Input Q n × Plane → ℝ) (G : ℝ → Point Q n → Prop) (p : Q) :=
  ∃ R > (0:ℝ), ∃ a > (0:ℝ), ∀ {N : ℕ} {z : ℕ → Fin N → ℝ} (C : Flagged z)
    (q : (Fin N → ℝ) →L[ℝ] Point Q n) {b e r : ℝ}, a ≤ b → e < r → r < R →
    Hits C q p b e → (∀ᶠ w in near C (Point Q n), G r (arg C q w)) →
    ∀ T : Bridge.Clock C (L ∘ q ∘ C.back), Ahead T →
    ∀ l, Bridge.Reads C (Bridge.directions (endpoint F) l ∘ q ∘ C.back) Bridge.sourceRings
public abbrev atom (F : Additive.Input Q n × Plane → ℝ) (D : Domain (Point Q n))
    (h : AnalyticOnNhd ℝ (endpoint F) (closure D.U)) : Bridge.Atom :=
  ⟨Bridge.space _,Bridge.space _,D.U,D.isOpen,endpoint F,h⟩
theorem Hits.divide (h : Hits C q p b e) (hb : 0 < b) (he : e < r) (hr : r < 1/2)
    (hL : Logged C (L ∘ q)) (hw' : Logged C (lower ∘ q))
    (ha : Proxy C (L ∘ q) (lower ∘ q)) (D : Domain (Point Q n))
    (hf : AnalyticOnNhd ℝ (endpoint F) (closure D.U))
    (hh : ∀ᶠ i in atTop, hits C q i ∈ D.U)
    (hs : EqOn (endpoint H ∘ target) (endpoint F) D.U)
    (hy : ∀ y, dist y (p,0,0) ≤ e → ∀ W ≥ (0:ℝ), flat y W ∈ valid H)
    (hk : ∀ _T : Bridge.Clock C (L ∘ q ∘ C.back), Relative C q Y r → Displaced C q (endpoint F))
    (hd : ∀ T : Bridge.Clock C (L ∘ q ∘ C.back), Ahead T →
      ∀ l, Bridge.Reads C (Bridge.directions (endpoint F) l ∘ q ∘ C.back) Bridge.sourceRings) (l : List (Point Q n)) :
    Bridge.Reads C (Bridge.directions (endpoint F) l ∘ q ∘ C.back) Bridge.sourceRings := by
  have ht := growth C q lower (h.mono fun _ h => hb.le.trans h.2.1)
  rcases growth C q L (h.mono fun _ h => h.2.2) with hl|T
  · rcases ht with ht|S
    · obtain ⟨M,hM⟩ := h.bounded hb.le hl ht
      exact Bridge.Atom.bounded_channels (a := atom F D hf) q hh hM l
    exact (h.compact_length S.some hl hy).read_on D.isOpen hs hh l
  let T := T.some
  rcases ht with ht|S
  · exact hd T ⟨hL,hw',.inl ht⟩ l
  let S := S.some
  rcases le_or_gt T.r S.r with hw|hw
  · exact (hk T (h.relative he hr S T hw)).read l
  exact hd T ⟨hL,hw',.inr ⟨S,hw,Proxy.split (v:= L ∘ q) (w:= lower ∘ q) T S ha hw⟩⟩ l
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionCases
section -- module Hilbert16.Interior.LinkGauge
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f : Q × ℝ → ℝ} {p : Q}
public abbrev Site (Q : Type) := (Q × ℝ) × ℝ
public structure Gauge (f : Q × ℝ → ℝ) (p : Q) where
  φ : Site Q → ℝ
  χ : Site Q → ℝ
  forward : AnalyticAt ℝ φ ((p,0),0)
  backward : AnalyticAt ℝ χ ((p,0),0)
  start : ∀ᶠ x in 𝓝 (p,(0:ℝ)), φ ((x.1,0),x.2) = x.2 ∧ χ ((x.1,0),x.2) = x.2
  right : ∀ᶠ x in 𝓝 ((p,(0:ℝ)),(0:ℝ)), φ (x.1,χ x) = x.2
  derivative : ∀ᶠ x in 𝓝 ((p,(0:ℝ)),(0:ℝ)),
    HasDerivAt (fun t => φ ((x.1.1,t),x.2)) (f (x.1.1,φ x)) x.1.2
theorem gauge [CompleteSpace Q] (h : AnalyticAt ℝ f (p,0)) : Nonempty (Gauge f p) := by
  obtain ⟨g,U,hU,δ,hδ,hg⟩ := GermFlow.analytic_local h
  let v := fun w : Site Q => ((w.1.1,w.2),w.1.2)
  let φ := g ∘ v
  let u : Site Q := ((p,0),0)
  have hv : AnalyticAt ℝ v u := ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod
    (analyticAt_snd.comp analyticAt_fst)
  have hp := hg _ (mem_of_mem_nhds hU)
  have ha : AnalyticAt ℝ φ u := (hp.2 0 ⟨neg_neg_of_pos hδ,hδ⟩).1.comp_of_eq hv rfl
  have h₀ : ∀ᶠ w in 𝓝 (p,(0:ℝ)), φ ((w.1,0),w.2) = w.2 := (show ∀ᶠ w in 𝓝 (p,(0:ℝ)), w ∈ U from hU).mono fun w hw => (hg _ hw).1
  have he : (fun z => φ ((p,0),z)) =ᶠ[𝓝 (0:ℝ)] id :=
    (continuousAt_const.prodMk continuousAt_id).eventually h₀
  have hn : Root.slope φ u ≠ 0 := by rw [Root.slope,he.deriv_eq,deriv_id]; exact one_ne_zero
  obtain ⟨χ,hχ,_,hr,hl⟩ := Root.inverse ha hp.1 hn
  refine ⟨⟨φ,χ,ha,hχ,?_,hr,?_⟩⟩
  · have hk : ContinuousAt (fun w : Q × ℝ => ((w.1,(0:ℝ)),w.2)) (p,0) := by fun_prop
    filter_upwards [h₀,hk.eventually hl] with w hw he
    exact ⟨hw,by simpa [hw] using he⟩
  filter_upwards [hv.continuousAt.fst.tendsto.eventually hU,hv.continuousAt.snd.tendsto.eventually
    (Ioo_mem_nhds (neg_neg_of_pos hδ) hδ)] with w hw he
  exact ((hg _ hw).2 _ he).2
namespace Gauge
variable (H : Gauge f p)
public def jac (x : Site Q) := fderiv ℝ H.φ x (0,1)
theorem analytic_jac : AnalyticAt ℝ H.jac ((p,0),0) :=
  ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : Site Q)).analyticAt _).comp H.forward.fderiv
theorem initial_jac : H.jac ((p,0),0) = 1 := by
  have he : (fun z => H.φ ((p,0),z)) =ᶠ[𝓝 (0:ℝ)] id :=
    (continuousAt_const.prodMk continuousAt_id).eventually (H.start.mono fun _ h => h.1)
  have hd := H.forward.differentiableAt.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_const _ (p,(0:ℝ))).prodMk (hasDerivAt_id' _))
  exact hd.unique ((hasDerivAt_id _).congr_of_eventuallyEq he)
public structure Good (x : Site Q) : Prop where
  backward : AnalyticAt ℝ H.χ x
  right : ∀ᶠ y in 𝓝 x, H.φ (y.1,H.χ y) = y.2
  forward : AnalyticAt ℝ H.φ (x.1,H.χ x)
  active : H.jac (x.1,H.χ x) ≠ 0
  derivative : HasDerivAt (fun t => H.φ ((x.1.1,t),H.χ x)) (f (x.1.1,x.2)) x.1.2
theorem near : ∀ᶠ x in 𝓝 ((p,(0:ℝ)),(0:ℝ)), H.Good x := by
  have he : H.χ ((p,0),0) = 0 := H.start.self_of_nhds.2
  have ht := (continuousAt_fst.prodMk H.backward.continuousAt).tendsto
  rw [he] at ht
  have hh := H.analytic_jac.continuousAt.eventually_ne (show H.jac ((p,0),0) ≠ 0 by rw [H.initial_jac]; exact one_ne_zero)
  filter_upwards [H.backward.eventually_analyticAt,eventually_eventually_nhds.mpr H.right,
    ht.eventually H.forward.eventually_analyticAt,ht.eventually hh,ht.eventually H.derivative] with x h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,by simpa [h₂.self_of_nhds] using h₅⟩
end Gauge
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkGauge
section -- module Hilbert16.Interior.LinkGaugeFlow
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links.Gauge
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f : Q × ℝ → ℝ} {p : Q} (H : Gauge f p) {v : Q} {s : ℝ}
public def read (v : Q) (b : ℝ) (z : ℝ → ℝ) (t : ℝ) := H.χ ((v,b*t),z t)
theorem motion (b : ℝ) {z : ℝ → ℝ} {a : ℝ}
    (h : H.Good ((v,b*s),z s)) (hz : HasDerivAt z (b*f (v,z s)+a) s) :
    HasDerivAt (H.read v b z) (a/H.jac ((v,b*s),H.read v b z s)) s := by
  let t := fun u => (v,b*u)
  let w := H.read v b z
  have ht : HasDerivAt t (0,b) s := (hasDerivAt_const _ v).prodMk (by
    simpa using (hasDerivAt_id' s).const_mul b)
  have hw : DifferentiableAt ℝ w s :=
    (h.backward.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq s (ht.prodMk hz) rfl).differentiableAt
  have he : (fun u => H.φ (t u,w u)) =ᶠ[𝓝 s] z := (ht.prodMk hz).continuousAt.eventually h.right
  let m := fderiv ℝ H.φ (t s,w s)
  have h₀ : m ((0,1),0) = f (v,z s) :=
    (h.forward.differentiableAt.hasFDerivAt.comp_hasDerivAt (b*s)
      (((hasDerivAt_const _ v).prodMk (hasDerivAt_id' _)).prodMk (hasDerivAt_const _ (w s)))).unique h.derivative
  have hk : m ((0,b),deriv w s) = b*f (v,z s)+a :=
    (h.forward.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq s (ht.prodMk hw.hasDerivAt) rfl).unique
      (hz.congr_of_eventuallyEq he)
  have hi : (((0,b),deriv w s) : Site Q) = b • ((0,1),0) + deriv w s • (0,1) := by ext <;> simp
  rw [hi,map_add,map_smul,map_smul,h₀,smul_eq_mul,smul_eq_mul] at hk
  exact hw.hasDerivAt.congr_deriv ((eq_div_iff h.active).mpr (add_left_cancel hk))
end Hilbert16.Interior.Links.Gauge
end
end -- module Hilbert16.Interior.LinkGaugeFlow
section -- module Hilbert16.Interior.LinkBox
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Normal
open Transfer
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {n : ℕ} (B : Box Q n) {p : Q}
public abbrev Base (Q : Type) := Q × ℝ × ℝ
public def E : Profile (n+1) :=
  ⟨Fin.cons B.start B.layers.endAt,Fin.cons B.lam B.layers.r,Fin.cases B.pos B.layers.positive⟩
omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem listed (h : Bridge.ordinary B) : Bridge.listed (E B) := Fin.cases h.2 h.1
public def key (x : Model.Point Q n) : Param (Base Q) (n+1) :=
  ((x.1.1,Model.slots 1 x,Model.slots 3 x),Fin.cons (Model.slots 2 x) x.1.2.1,x.2)
public def base (u : Q × ℝ) := if B.weighted then 0 else B.f (u.1,0,u.2)
theorem analytic_base (h : AnalyticAt ℝ B.f (p,0,0)) : AnalyticAt ℝ (base B) (p,0) := by
  unfold base
  split
  · exact analyticAt_const
  exact h.comp_of_eq (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
public def site (u : Phase (Base Q) (n+1)) : Site Q := ((u.1.1.1,u.1.1.2.1*u.1.2),u.2.2)
public def coeff (u : Phase (Base Q) (n+1)) := if B.weighted then u.2.1 0 else u.1.1.2.2
variable (H : Gauge (base B) p)
public def residual (u : Phase (Base Q) (n+1)) :=
  coeff B u * B.f (u.1.1.1,Fin.tail u.2.1,H.φ (site u)) / H.jac (site u)
theorem analytic (h : AnalyticAt ℝ B.f (p,0,0)) (t : ℝ) :
    AnalyticAt ℝ (residual B H) (((p,0,0),t),0,0) := by
  let x : Phase (Base Q) (n+1) := (((p,0,0),t),0,0)
  have hp : AnalyticAt ℝ (fun u : Phase (Base Q) (n+1) => u.1.1) x := analyticAt_fst.comp analyticAt_fst
  have ha : AnalyticAt ℝ (fun u : Phase (Base Q) (n+1) => u.2.1) x := analyticAt_fst.comp analyticAt_snd
  have hs : AnalyticAt ℝ site x := ((analyticAt_fst.comp hp).prod
    ((analyticAt_fst.comp (analyticAt_snd.comp hp)).mul (analyticAt_snd.comp analyticAt_fst))).prod
      (analyticAt_snd.comp analyticAt_snd)
  have hc : AnalyticAt ℝ (coeff B) x := by
    unfold coeff
    split
    · exact analyticAt_pi_iff.mp ha 0
    exact analyticAt_snd.comp (analyticAt_snd.comp hp)
  have he : site x = ((p,0),0) := by simp [site,x]
  have hm : AnalyticAt ℝ (fun u : Phase (Base Q) (n+1) => Fin.tail u.2.1) x :=
    AnalyticAt.pi (fun i => analyticAt_pi_iff.mp ha i.succ)
  have hz : H.φ (site x) = 0 := by rw [he]; exact H.start.self_of_nhds.1
  exact (hc.mul (h.comp_of_eq ((analyticAt_fst.comp hp).prod (hm.prod (H.forward.comp_of_eq hs he)))
    (Prod.ext rfl (Prod.ext rfl hz)))).div (H.analytic_jac.comp_of_eq hs he) (by
      change H.jac (site x) ≠ 0; rw [he,H.initial_jac]; exact one_ne_zero)
theorem equation (x : Model.Point Q n) (t z : ℝ) (h : H.Good ((x.1.1,Model.slots 1 x*t),z)) :
    let v := H.χ ((x.1.1,Model.slots 1 x*t),z)
    (B.model true).field (x.1,t,z) = Model.slots 1 x*base B (x.1.1,z) +
      pure (E B) (residual B H) (Model.slots 0 x) (key x) t v * H.jac ((x.1.1,Model.slots 1 x*t),v) := by
  let a := (E B).val (key x).2.1 (Model.slots 0 x) t
  have ha : a 0 = Model.slots 2 x*Hilbert16.Interior.layer B.start B.lam (Model.slots 0 x) t := rfl
  have hb : Fin.tail a = B.layers.val x.1.2.1 (Model.slots 0 x) t := rfl
  have hc : Fin.tail (0 : Amplitudes (n+1)) = 0 := rfl
  dsimp only [pure,residual,site,coeff]
  change _ = _ + _ * (((if B.weighted then a 0 else Model.slots 3 x) *
      B.f (x.1.1,Fin.tail a,H.φ _) / H.jac _) - ((if B.weighted then 0 else Model.slots 3 x) *
      B.f (x.1.1,Fin.tail (0:Amplitudes (n+1)),H.φ _) / H.jac _)) * H.jac _
  simp only [key,h.right.self_of_nhds,ha,hb,hc]
  rw [← sub_div,mul_assoc,div_mul_cancel₀ _ h.active]
  cases e : B.weighted <;> simp [Box.model,base,Model.field,Model.tensor,Model.reset,Model.slots,Box.drop,e] <;> ring
end Hilbert16.Interior.Links.Normal
end
end -- module Hilbert16.Interior.LinkBox
section -- module Hilbert16.Interior.LinkOrdinary
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Normal
open Transfer
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} (B : Box Q n) {p : Q}
public def keyCLM : Model.Point Q n →L[ℝ] Param (Base Q) (n+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := key
      map_add' x y := by
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        ext i
        exact Fin.cases rfl (fun _ => rfl) i
      map_smul' c x := by
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        ext i
        exact Fin.cases rfl (fun _ => rfl) i }
public def decode (H : Gauge (base B) p) (w : Param (Base Q) (n+1) × ℝ) := H.φ ((w.1.1.1,w.1.1.2.1),w.2)
public abbrev Anchor (p : Q) : Param (Base Q) (n+1) := ((p,0,0),0,0)
public structure Germ (p : Q) where
  H : Gauge (base B) p
  T : Passage (coordinates (Base Q)) (E B) (residual B H) (p,0,0)
  r : ℝ
  pos : 0 < r
  small : r ≤ T.ε
  analytic : AnalyticOnNhd ℝ (decode B H) (closedBall (Anchor p,0) r)
  d : ℝ
  positive : 0 < d
  narrow : d ≤ r
  start : ∀ v ∈ closedBall p d, ∀ z, |z| ≤ d → H.χ ((v,0),z) = z
  good : ∀ w ∈ closedBall ((p,(0:ℝ)),(0:ℝ)) d, H.Good w ∧ |H.χ w| ≤ r
theorem germ (h : AnalyticAt ℝ B.f (p,0,0)) (hr : Bridge.ordinary B) : Nonempty (Germ B p) := by
  obtain ⟨H⟩ := gauge (analytic_base B h)
  obtain ⟨T⟩ := passage (coordinates (Base Q)) (listed B hr) (fun t _ => analytic B H h t)
  have ha : AnalyticAt ℝ (decode B H) (Anchor p,0) := by
    have hg : AnalyticAt ℝ (fun w : Param (Base Q) (n+1) × ℝ => w.1.1) (Anchor p,0) := analyticAt_fst.comp analyticAt_fst
    exact H.forward.comp_of_eq (((analyticAt_fst.comp hg).prod (analyticAt_fst.comp (analyticAt_snd.comp hg))).prod
      analyticAt_snd) rfl
  obtain ⟨q,hq,he⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  let r := min (q/2) T.ε
  have hr : 0 < r := lt_min (half_pos hq) T.pos
  have hi := H.start.self_of_nhds.2
  have hb := H.backward.continuousAt.abs.eventually_lt continuousAt_const (show |H.χ ((p,0),0)| < r by simpa [hi])
  have hc : ∀ᶠ w in 𝓝 ((p,(0:ℝ)),(0:ℝ)), H.χ ((w.1.1,0),w.2) = w.2 :=
    ((show ContinuousAt (fun w : Site Q => (w.1.1,w.2)) ((p,0),0) from
      continuousAt_fst.fst.prodMk continuousAt_snd).eventually H.start).mono fun _ h => h.2
  obtain ⟨a,ha,h⟩ := Metric.eventually_nhds_iff.mp (hc.and (H.near.and hb))
  let d := min (a/2) r
  have hd : 0 < d := lt_min (half_pos ha) hr
  have hj {w} (hw : w ∈ closedBall ((p,(0:ℝ)),(0:ℝ)) d) :=
    h ((mem_closedBall.mp hw).trans_lt ((min_le_left _ _).trans_lt (half_lt_self ha)))
  refine ⟨⟨H,T,r,hr,min_le_right _ _,fun _ hw =>
    he ((mem_closedBall.mp hw).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hq))),
    d,hd,min_le_right _ _,?_,fun _ hw => ⟨(hj hw).2.1,(hj hw).2.2.le⟩⟩⟩
  intro v hv z hz
  refine (hj (w := ((v,0),z)) ?_).1
  simpa [mem_closedBall,Prod.dist_eq,hd.le] using And.intro (mem_closedBall.mp hv) hz
variable {B} (A : Germ B p) {x : Model.Point Q n} {z : ℝ → ℝ}
theorem Germ.endpoint (hL : A.T.threshold < Model.slots 0 x) (hy : dist (key x) (Anchor p) ≤ A.d)
    (hz : Solves (B.model true).field x z) (hb : ∀ t ∈ Time, |z t| ≤ A.d) :
    let s := (A.T.endpoint (Model.slots 0 x) (key x)).re
    |s| ≤ A.r ∧ A.T.endpoint (Model.slots 0 x) (key x) = s ∧
      endpoint (B.model true).field x = decode B A.H (key x,s) := by
  let b := Model.slots 1 x
  let u := x.1.1
  let v := A.H.read u b z
  have hp : dist u p ≤ A.d ∧ |b| ≤ A.d ∧ |Model.slots 3 x| ≤ A.d := by
    simpa [u,b,key,Prod.dist_eq] using (small_param.mp hy).1
  have hg (t) (ht : t ∈ Time) : A.H.Good ((u,b*t),z t) ∧ |v t| ≤ A.r := by
    have hi : |b*t| ≤ A.d := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans hp.2.1
    apply A.good
    simpa [mem_closedBall,Prod.dist_eq] using And.intro (And.intro hp.1 hi) (hb _ ht)
  have hi : v 0 = (key x).2.2 := by
    simp only [v,Gauge.read,mul_zero]
    exact (A.start _ (mem_closedBall.mpr hp.1) _ (hb _ ⟨le_rfl,zero_le_one⟩)).trans hz.1
  have hE := A.T.read hL (hy.trans (A.narrow.trans A.small)) hi (fun t ht => by
    have h := (hg t ht).1
    have he := (hz.2 t ht).1
    rw [equation B A.H x t (z t) h] at he
    refine ⟨(hg t ht).2.trans A.small,?_⟩
    exact (A.H.motion b h he).congr_deriv (mul_div_cancel_right₀ _ h.active))
  have h₁ := hg 1 ⟨zero_le_one,le_rfl⟩
  simp only [hE,Complex.ofReal_re,hz.endpoint,true_and]
  refine ⟨h₁.2,?_⟩
  simpa [decode,key,v,Gauge.read,b,u] using h₁.1.right.self_of_nhds.symm
end Hilbert16.Interior.Links.Normal
end
end -- module Hilbert16.Interior.LinkOrdinary
section -- module Hilbert16.Interior.LinkKit
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} {B : Box Q n} {p : Q}
theorem small_box {ok : KernelArg Q n → Prop} (h : ∀ᶠ w in 𝓝 (p,0,0), ok w) {d : ℝ} (hd : 0 < d) :
    ∃ (O : Domain Q) (K : Set Q) (ρ : ℝ), p ∈ O.U ∧ Bridge.Margins O ∧ O.U ⊆ K ∧ IsCompact K ∧
      K ⊆ closedBall p d ∧ 0 < ρ ∧ ρ ≤ d ∧
      ∀ w ∈ K ×ˢ closedBall 0 ρ ×ˢ Icc (-ρ) ρ, ok w := by
  have he : ∀ᶠ w : KernelArg Q n in 𝓝 (p,0,0), w.1 ∈ closedBall p d ∧ w.2.2 ≤ d :=
    ((continuousAt_fst (p := ((p,0,0) : KernelArg Q n))).tendsto.eventually (closedBall_mem_nhds p hd)).and
      ((continuousAt_snd.snd.tendsto.eventually_lt_const hd).mono fun _ h => h.le)
  obtain ⟨O,K,ρ,ho,hm,hs,hk,hρ,hh⟩ := Bridge.near_box (h.and he)
  have hv (v : Q) (hv : v ∈ K) := (hh (v,0,ρ) ⟨hv,mem_closedBall_self hρ.le,neg_le_self hρ.le,le_rfl⟩).2
  exact ⟨O,K,ρ,ho,hm,hs,hk,fun _ hv' => (hv _ hv').1,hρ,(hv _ (hs ho)).2,fun w hw => (hh w hw).1⟩
namespace Normal
variable (A : Germ B p) {O : Domain Q} {K : Set Q} {ρ : ℝ}
public structure Fits (G : B.Kit O K ρ ρ) : Prop where
  compact : IsCompact K
  sub : K ⊆ closedBall p A.d
  small : ρ ≤ A.d
theorem fit (h : AnalyticAt ℝ B.f (p,0,0)) :
    ∃ O K ρ, ∃ G : B.Kit O K ρ ρ, p ∈ O.U ∧ Bridge.Margins O ∧ Fits A G := by
  obtain ⟨O,K,ρ,ho,hm,hs,hk,hp,hr,hd,hf⟩ := small_box h.eventually_analyticAt A.positive
  obtain ⟨G⟩ := B.kit O hk hs hr hr hf
  exact ⟨O,K,ρ,G,ho,hm,hk,hp,hd⟩
variable {A} {G : B.Kit O K ρ ρ} (h : Fits A G)
  {x : Model.Point Q n} {b : Bool}
include h in
theorem Fits.key (hx : x ∈ (G.domain b).U) : dist (Normal.key x) (Anchor p) ≤ A.d := by
  obtain ⟨hx,h₃,_⟩ := (G.mem_domain _ _).mp hx
  obtain ⟨hv,ha,_,_,_,h₁,h₂,hz⟩ := Model.domain_sub O G.subset G.pos hx
  have hd := G.small.trans h.small
  refine small_param.mpr ⟨?_,?_,hz.trans hd⟩
  · simpa [Normal.key,Prod.dist_eq] using And.intro (mem_closedBall.mp (h.sub hv)) (And.intro (h₁.trans hd) (h₃.le.trans hd))
  refine (pi_norm_le_iff_of_nonneg A.positive.le).mpr (Fin.cases ?_ (fun i => ?_))
  · exact h₂.trans hd
  exact (norm_le_pi_norm x.1.2.1 i).trans (ha.trans hd)
include h in
theorem Fits.endpoint (hx : x ∈ (G.domain true).U) (hL : A.T.threshold < Model.slots 0 x) :
    let s := (A.T.endpoint (Model.slots 0 x) (Normal.key x)).re
    |s| ≤ A.r ∧ A.T.endpoint (Model.slots 0 x) (Normal.key x) = s ∧
      Interior.endpoint (B.model true).field x = decode B A.H (Normal.key x,s) := by
  have he := Model.domain_sub O G.subset G.pos hx.1.1
  exact A.endpoint hL (h.key hx) (solves (G.solves _ he)) (fun t ht => (G.room true _ he _ ht).le.trans h.small)
end Normal
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkKit
section -- module Hilbert16.Interior.LinkWideBox
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {m n : ℕ} {f : KernelArg (Q × Amplitudes m) n → ℝ} {p : Q} {e : ℝ}
theorem small_envelope (E : Profile n) (h : AnalyticAt ℝ f ((p,0),0,0)) (he : 0 < e) :
    ∃ d > (0:ℝ), d < e ∧ Nonempty (Envelope f (TwoClock.working (closedBall p d) d) d d E) := by
  obtain ⟨r,hr,hf⟩ := Metric.eventually_nhds_iff.mp h.eventually_analyticAt
  let d := min (r/2) (e/2)
  have hd : 0 < d := lt_min (half_pos hr) (half_pos he)
  have hh : d < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  refine ⟨d,hd,(min_le_right _ _).trans_lt (half_lt_self he),
    Envelope.construct E ((isCompact_closedBall ..).prod (isCompact_closedBall ..)) hd hd ?_⟩
  rintro x ⟨⟨hx,ha⟩,hb,hz⟩
  apply hf
  simp only [Prod.dist_eq,max_lt_iff,dist_zero_right,Real.norm_eq_abs]
  exact ⟨⟨(mem_closedBall.mp hx).trans_lt hh,(mem_closedBall_zero_iff.mp ha).trans_lt hh⟩,
    (mem_closedBall_zero_iff.mp hb).trans_lt hh,(abs_le.mpr hz).trans_lt hh⟩
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkWideBox
section -- module Hilbert16.Interior.LinkActionReady
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Elimination
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} {p : Q} {b e d r : ℝ} {F : Additive.Input Q n × Plane → ℝ}
    {H : Input Q n × Plane → ℝ} {G : ℝ → Point Q n → Prop}
theorem ready (hb : 0 < b) (he : e < d) (hd : d ≤ r) (hr : r < 1/2) (D : Domain (Point Q n))
    (hf : AnalyticOnNhd ℝ (endpoint F) (closure D.U))
    (hi : ∀ x ∈ D.U, dist (nearArgs x) (p,0,0) ≤ e ∧ b ≤ lower x ∧ 0 < L x)
    (hh : ∀ x, Narrow p b d x → G r x)
    (hs : ∀ x, G r x → endpoint H (target x) = endpoint F x)
    (hy : ∀ y, dist y (p,0,0) ≤ e → ∀ W ≥ (0:ℝ), flat y W ∈ valid H)
    (hk : ∀ {N : ℕ} {z : ℕ → Fin N → ℝ} (C : Flagged z) (q : (Fin N → ℝ) →L[ℝ] Point Q n),
      Hits C q p b e → (∀ᶠ w in near C (Point Q n), G r (arg C q w)) →
      ∀ _T : Bridge.Clock C (L ∘ q ∘ C.back), Relative C q Y r → Displaced C q (endpoint F))
    (ha : ∀ {N : ℕ} {z : ℕ → Fin N → ℝ} (C : Flagged z) (q : (Fin N → ℝ) →L[ℝ] Point Q n),
      Hits C q p b e → (∀ᶠ w in near C (Point Q n), G r (arg C q w)) →
      ∀ T : Bridge.Clock C (L ∘ q ∘ C.back), Ahead T →
      ∀ l, Bridge.Reads C (Bridge.directions (endpoint F) l ∘ q ∘ C.back) Bridge.sourceRings) :
    Bridge.Code {a | a.Channels Bridge.sourceRings} D.U (endpoint F) := by
  have ht x (hx : x ∈ D.U) := hi x hx
  have hv : EqOn (endpoint H ∘ target) (endpoint F) D.U := fun x hx =>
    hs _ (hh _ ⟨(ht x hx).1.trans he.le,(half_lt_self hb).le.trans (ht x hx).2.1,(ht x hx).2.2⟩)
  refine WithLogs.code (a := atom F D hf) (v := L) (w := lower) ?_
    (fun x hx => ⟨(ht x hx).2.2,hb.trans_le (ht x hx).2.1⟩)
  intro N z C q hx hw hL hq l
  have hm : Hits C q p b e := hx.mono fun _ hx => ⟨(ht _ hx).1,(ht _ hx).2.1,(ht _ hx).2.2.le⟩
  have hu (T : Bridge.Clock C (L ∘ q ∘ C.back)) := (hm.narrow hb he T).mono fun _ h => hh _ h
  exact hm.divide hb (he.trans_le hd) hr hL hq hw D hf hx hv hy (fun T => hk C q hm (hu T) T)
    (fun T => ha C q hm (hu T) T) l
theorem cap_le (a : Amplitudes n) {c : ℝ} (hc : 0 ≤ c) : c/Real.exp ‖a‖ ≤ c :=
  div_le_self hc (Real.one_le_exp (norm_nonneg _))
theorem root_envelope (E : Profile n) {f : KernelArg Q n → ℝ} (h : AnalyticAt ℝ f (p,0,0)) (he : 0 < e) :
    ∃ d > (0:ℝ), d < e ∧ Nonempty (Envelope f (closedBall p d) d d E) := by
  obtain ⟨r,hr,hf⟩ := Metric.eventually_nhds_iff.mp h.eventually_analyticAt
  let d := min (r/2) (e/2)
  have hd : 0 < d := lt_min (half_pos hr) (half_pos he)
  have hh : d < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  refine ⟨d,hd,(min_le_right _ _).trans_lt (half_lt_self he),Envelope.construct E (isCompact_closedBall ..) hd hd ?_⟩
  rintro x ⟨hx,ha,hz⟩
  apply hf
  simp only [Prod.dist_eq,max_lt_iff,dist_zero_right,Real.norm_eq_abs]
  exact ⟨(mem_closedBall.mp hx).trans_lt hh,(mem_closedBall_zero_iff.mp ha).trans_lt hh,(abs_le.mpr hz).trans_lt hh⟩
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionReady
section -- module Hilbert16.Interior.LinkActionSupplyG
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} {p : Q}
public abbrev BeyondG (E : Profile n) (up : Bool) (f : KernelArg Q n → ℝ) (p : Q) :=
  Beyond ((Additive.kernel E up).field f) (GoodG E up f) p
theorem supplyG (B : Box Q n) (up : Bool) (hf : AnalyticAt ℝ B.f (p,0,0))
    (hb : BeyondG B.layers up B.f p) :
    ∃ O K ρ, ∃ A : Additive.Kit B O K ρ ρ, p ∈ O.U ∧ Bridge.Margins O ∧
      Bridge.Code {a | a.Channels Bridge.sourceRings} A.domain.U (endpoint ((Additive.kernel B.layers up).field B.f)) := by
  obtain ⟨R,hR,b,hb,hFar⟩ := hb
  let E := B.layers
  obtain ⟨H⟩ := lawG E up B.f p hf
  obtain ⟨r,hr,hr',⟨G⟩⟩ := root_envelope E hf (lt_min hR (lt_min H.pos (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨hR,hH,hs⟩ : r < R ∧ r < H.ε ∧ r < 1/2 := by simpa only [lt_min_iff] using hr'
  let d := Additive.cap E G.cap
  have hd : d ≤ G.cap := cap_le E.r G.pos.le
  have hv := hd.trans G.small
  obtain ⟨e,he,he',⟨M⟩⟩ := root_envelope E hf (show 0 < d from div_pos G.pos (Real.exp_pos _))
  have he'':= he'.trans_le hv
  obtain ⟨O,hp,hO,hK⟩ := Bridge.inner_domain (closedBall_mem_nhds p he)
  let A : Additive.Kit B O (closedBall p e) e e := ⟨M,hK,b,e,hb.le,he,(he''.trans hs).le⟩
  let a := Bridge.largeAtom A isClosed_closedBall hb (he''.trans hs) up
  refine ⟨O,_,_,A,hp,hO,ready (G := GoodG E up B.f) (p := p) (H := root E up B.f)
    hb he' hv hs A.domain a.extension ?_ ?_ (fun _ h => h.path.same) ?_ ?_ ?_⟩
  · intro x hx
    obtain ⟨ho,ha,hc,hz⟩ := (Additive.mem_inputBox _ A.positive A.G.pos _).mp hx
    obtain ⟨hl,hu,hw⟩ := (Additive.mem_domain _ _ A.pos.le).mp hc
    exact ⟨small_args.mpr ⟨mem_closedBall.mp (hK ho),ha.le.trans ((cap_le E.r M.pos.le).trans M.small),
      hw.le,hz.le.trans M.small⟩,hl.le,sub_pos.mpr hu⟩
  · intro x hx
    obtain ⟨hq,ha,_,hz⟩ := small_args.mp hx.1
    exact goodG E up G (hx.strict hb (hv.trans_lt hs)) (mem_closedBall.mpr (hq.trans hv)) ha (hz.trans hd)
  · intro y hy W hw
    simp only [Prod.dist_eq,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hy
    exact flatG G (hy.2.2.1.trans_lt (he''.trans hs)) hw (mem_closedBall.mpr (hy.1.trans he''.le))
      (hy.2.1.trans he''.le) (hy.2.2.2.trans he''.le)
  · exact fun _ _ h hg T hy => finiteG H h he'' hH.le hy T hg
  exact fun C q h hg => hFar C q le_rfl he'' hR h hg
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionSupplyG
section -- module Hilbert16.Interior.LinkActionSupplyH
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {m n : ℕ} {p : Q} (S : Profile m) (E : Profile n) (β : Amplitudes n)
public abbrev BeyondH (f : KernelArg (Q × Amplitudes m) n → ℝ) (p : Q) :=
  Beyond ((Additive.Annulus.kernel S E β).field f) (GoodH S E β f) (p,0)
theorem supplyH {f : KernelArg (Q × Amplitudes m) n → ℝ} (hE : Bridge.listed E)
    (hf : AnalyticAt ℝ f ((p,0),0,0)) (hb : BeyondH S E β f p) :
    ∃ O : Domain Q, ∃ K d ρ, ∃ G : Additive.Annulus.Kit f K d ρ ρ S E β, ∃ δ,
      p ∈ O.U ∧ Bridge.Margins O ∧ O.U ⊆ K ∧ 0 < δ ∧ δ < 1/2 ∧
      Bridge.Code {a | a.Channels Bridge.sourceRings} (G.dom O δ).U
        (endpoint ((Additive.Annulus.kernel S E β).field f)) := by
  obtain ⟨R,hR,a,ha,hFar⟩ := hb
  obtain ⟨c,hc,hc'⟩ := Additive.threshold E β
  let b := max a (2*c)
  have hb : 0 < b := ha.trans_le (le_max_left _ _)
  have hB : c ≤ b/2 := by dsimp only [b]; linarith [le_max_right a (2*c)]
  have slope v (hv : b/2 ≤ v) i := (hc' i).trans (mul_le_mul_of_nonneg_right (hB.trans hv) (E.positive i).le)
  obtain ⟨H⟩ := lawH S E β f p hE hf
  obtain ⟨r,hr,hr',⟨G⟩⟩ := small_envelope E hf (lt_min hR (lt_min H.pos (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨hR,hH,hs⟩ : r < R ∧ r < H.ε ∧ r < 1/2 := by simpa only [lt_min_iff] using hr'
  let d := min (r/Real.exp ‖S.r‖) (G.cap/Real.exp ‖β‖)
  have hd : d ≤ G.cap := (min_le_right _ _).trans (cap_le β G.pos.le)
  have hd' : 0 < d := lt_min (div_pos hr (Real.exp_pos _)) (div_pos G.pos (Real.exp_pos _))
  have hv := hd.trans G.small
  obtain ⟨e,he,he',⟨M⟩⟩ := small_envelope E hf hd'
  have he'' := he'.trans_le hv
  obtain ⟨O,hp,hO,hK⟩ := Bridge.inner_domain (closedBall_mem_nhds p he)
  let A : Additive.Annulus.Kit f (closedBall p e) e e e S E β := ⟨M,he,b,hb,slope b (half_lt_self hb).le⟩
  let t := Bridge.annulusAtom A isClosed_closedBall hK he (he''.trans hs)
  refine ⟨O,_,_,_,A,e,hp,hO,hK,he,he''.trans hs,ready (G := GoodH S E β f) (p := (p,0)) (H := layers S E β f)
    hb he' hv hs (A.dom O e) t.extension ?_ ?_ (fun _ h => h.path.same) ?_ ?_ ?_⟩
  · intro x hx
    obtain ⟨ho,ha,hf,hc,hz⟩ := (A.mem_dom O e x).mp hx
    obtain ⟨hl,hu,hw⟩ := (Additive.mem_domain _ _ he.le).mp hc
    refine ⟨small_args.mpr ⟨?_,hf.le.trans ((cap_le β M.pos.le).trans M.small),hw.le,hz.le.trans M.small⟩,hl.le,sub_pos.mpr hu⟩
    rw [Prod.dist_eq,dist_zero_right]
    exact max_le (mem_closedBall.mp (hK ho)) (ha.le.trans (cap_le S.r he.le))
  · intro x hx
    obtain ⟨hq,ha,_,hz⟩ := small_args.mp hx.1
    rw [Prod.dist_eq,dist_zero_right,max_le_iff] at hq
    refine goodH S E β G (sub_pos.mp hx.2.2)
      ⟨(hx.strict hb (hv.trans_lt hs)).toCorner,mem_closedBall.mpr (hq.1.trans hv),?_,?_,slope _ hx.2.1⟩ (hz.trans hd)
    · exact (le_div_iff₀ (Real.exp_pos _)).mp (hq.2.trans (min_le_left _ _))
    exact (le_div_iff₀ (Real.exp_pos _)).mp (ha.trans (min_le_right _ _))
  · intro y hy W hw
    simp only [Prod.dist_eq,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hy
    exact flatH G (hy.2.2.1.trans_lt (he''.trans hs)) hw (mem_closedBall.mpr (hy.1.1.trans he''.le))
      (hy.1.2.trans he''.le) (hy.2.1.trans (he'.le.trans hd)) (hy.2.2.2.trans (he'.le.trans hd))
  · exact fun _ _ h hg T hy => finiteH H h he'' hH.le hy T hg
  exact fun C q h hg => hFar C q (le_max_left _ _) he'' hR h hg
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionSupplyH
section -- module Hilbert16.Interior.LinkTrim
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links
open Bridge
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {n : ℕ} (B : Box Q n) (b : Bool)
theorem substitute {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : P × Dulac.Plane → ℝ}
    (v : P → P) (h : ∀ u, AnalyticAt ℝ v u) (he : ∀ x, F (v x.1,x.2) = F x)
    {w : P × ℝ} (hw : (v w.1,w.2) ∈ valid F) : w ∈ valid F ∧ endpoint F w = endpoint F (v w.1,w.2) := by
  let z := solution F (v w.1,w.2)
  have hz := solves hw
  have hd : Solves F w z := by
    refine ⟨hz.1,fun t ht => ?_⟩
    obtain ⟨hd,ha⟩ := hz.2 _ ht
    refine ⟨hd.congr_deriv (he (w.1,t,z t)),?_⟩
    exact (ha.comp_of_eq (((h _).comp analyticAt_fst).prod analyticAt_snd) rfl).congr (.of_forall he)
  exact ⟨⟨z,hd⟩,hd.endpoint⟩
public def trim (v : Args Q n) : Args Q n := (v.1,v.2.1,fun i => if i = 4 then 1 else v.2.2 i)
public def freeze (x : Model.Point Q n) := (trim x.1,x.2)
theorem analytic_trim (v : Args Q n) : AnalyticAt ℝ trim v := by
  have ha : AnalyticAt ℝ (fun w : Args Q n => w.2.2) v := analyticAt_snd.comp analyticAt_snd
  refine analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod (AnalyticAt.pi fun i => ?_))
  split
  · exact analyticAt_const
  exact analyticAt_pi_iff.mp ha i
omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem same (v : Args Q n × Dulac.Plane) : (B.model b).field (trim v.1,v.2) = (B.model b).field v := by
  simp [Model.field,Model.tensor,Box.model,trim]
variable [FiniteDimensional ℝ Q] {B} {O : Domain Q} {K : Set Q} {ρ R : ℝ} (G : B.Kit O K ρ R)
theorem formula_freeze : Formula (univ : Set (Model.Point Q n)) freeze := by
  have h : Formula (univ : Set (Model.Point Q n)) (fun x => (trim x.1).2.2) := by
    apply Code.pi
    intro i
    unfold trim
    dsimp only
    split
    · exact Code.const _
    exact Code.first.snd.snd.proj i
  exact (Code.first.fst.pair (Code.first.snd.fst.pair h)).pair Code.second
public def smallDom := (G.domain b).restrict (fun x => 2-Model.slots 4 x) (fun _ _ => analyticAt_const.sub (Model.analytic_slots 4 _))
omit [FiniteDimensional ℝ Q] in
theorem maps_freeze : MapsTo freeze (G.domain b).U (smallDom b G).U := by
  intro x hx
  obtain ⟨hm,hg,hb⟩ := (G.mem_domain b x).mp hx
  have hh := (Model.mem_domain O G.pos _).mp hm
  refine ⟨(G.mem_domain b _).mpr ⟨(Model.mem_domain O G.pos _).mpr ?_,hg,hb⟩,?_⟩
  · exact ⟨hh.1,hh.2.1,hh.2.2.1,zero_lt_one,hh.2.2.2.2⟩
  change 0 < (2:ℝ)-1
  norm_num
public abbrev trimmed (hk : IsClosed K) : Atom :=
  ⟨space _,space ℝ,(smallDom b G).U,(smallDom b G).isOpen,endpoint (B.model b).field,
    (boxAtom G hk b).extension.mono (closure_mono inter_subset_left)⟩
theorem release {T : Set Atom} (hk : IsClosed K) (h : Allowed T (trimmed b G hk)) :
    Code T (G.domain b).U (endpoint (B.model b).field) := by
  have hf := (formula_freeze (Q := Q) (n := n)).widen (empty_subset T)
  have he := (Code.atom h).comp (hf.mono (subset_univ _)) (maps_freeze b G)
  refine he.congr (G.domain b).isOpen (fun w hw => ?_)
  have hv := (maps_freeze b G hw).1
  exact (substitute trim analytic_trim (same B b) (G.solves b (Model.domain_sub O G.subset G.pos hv.1.1))).2.symm
end Hilbert16.Interior.Links
end
end -- module Hilbert16.Interior.LinkTrim
section -- module Hilbert16.Interior.LinkRadius
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Normal
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} {B : Box Q n} {p : Q} {O : Domain Q} {K : Set Q} {ρ R : ℝ}
    (G : B.Kit O K ρ R) {d : ℝ} {x : Model.Point Q n} {b : Bool}
public def slot (i : Fin 5) : Model.Point Q n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun := Model.slots i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
theorem bounded_key (hd : 0 ≤ d) : dist (key x) (Anchor p) ≤ d ↔ dist x.1.1 p ≤ d ∧ ‖x.1.2.1‖ ≤ d ∧
    |Model.slots 1 x| ≤ d ∧ |Model.slots 2 x| ≤ d ∧ |Model.slots 3 x| ≤ d ∧ |x.2| ≤ d := by
  unfold Anchor
  simp only [key,Prod.dist_eq,max_le_iff,dist_zero_right,Real.norm_eq_abs,pi_norm_le_iff_of_nonneg hd,
    Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  tauto
omit [FiniteDimensional ℝ Q] in
theorem key_close (hs : K ⊆ closedBall p d) (hd : ρ ≤ d) (hx : x ∈ (G.domain b).U) :
    dist (key x) (Anchor p) ≤ d := by
  obtain ⟨hx,h₃,_⟩ := (G.mem_domain _ _).mp hx
  obtain ⟨hv,ha,_,_,_,h₁,h₂,hz⟩ := Model.domain_sub O G.subset G.pos hx
  have hv' := G.small.trans hd
  exact (bounded_key (G.pos.le.trans hv')).mpr ⟨mem_closedBall.mp (hs hv),ha.trans hv',h₁.trans hv',
    h₂.trans hv',h₃.le.trans hv',hz.trans hv'⟩
omit [FiniteDimensional ℝ Q] in
theorem in_domain (hs : closedBall p d ⊆ O.U) (hd : d < G.cap)
    (hk : dist (key x) (Anchor p) ≤ d) (hL : 1 < Model.slots 0 x) : freeze x ∈ (G.domain true).U := by
  obtain ⟨hv,ha,h₁,h₂,h₃,hz⟩ := (bounded_key (dist_nonneg.trans hk)).mp hk
  refine (G.mem_domain _ _).mpr ⟨(Model.mem_domain O G.pos _).mpr ?_,h₃.trans_lt hd,?_⟩
  · exact ⟨hs (mem_closedBall.mpr hv),ha.trans_lt hd,zero_lt_one.trans hL,zero_lt_one,
      ((h₃.trans_lt hd).trans_le G.one).trans one_lt_two,h₁.trans_lt hd,h₂.trans_lt hd,hz.trans_lt hd⟩
  change 0 < Model.slots 0 x - 1/2
  linarith
omit [FiniteDimensional ℝ Q] in
theorem bounded_input {M N : ℝ} (hM : ∀ u ∈ K, ‖u‖ ≤ M)
    (hx : x ∈ (smallDom b G).U) (hL : Model.slots 0 x ≤ N) :
    ‖x‖ ≤ max M (max N 2) := by
  have hw : Model.slots 4 x < 2 := sub_pos.mp hx.2
  let c := max M (max N 2)
  have h₂ : 2 ≤ c := (le_max_right N 2).trans (le_max_right _ _)
  have hc : G.cap ≤ c := G.one.trans ((show (1:ℝ) ≤ 2 by norm_num).trans h₂)
  obtain ⟨hv,ha,hl,hw',h₃,h₁,h₂',hz⟩ := Model.domain_sub O G.subset G.pos hx.1.1.1
  simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs]
  refine ⟨⟨(hM _ hv).trans (le_max_left _ _),ha.trans hc,?_⟩,hz.trans hc⟩
  apply (pi_norm_le_iff_of_nonneg (G.pos.le.trans hc)).mpr
  intro i
  change |Model.slots i x| ≤ c
  fin_cases i
  · change |Model.slots 0 x| ≤ c
    rw [abs_of_nonneg hl]
    exact (hL.trans (le_max_left _ _)).trans (le_max_right _ _)
  · exact h₁.trans hc
  · exact h₂'.trans hc
  · exact h₃.trans h₂
  · change |Model.slots 4 x| ≤ c
    rw [abs_of_nonneg hw']
    exact hw.le.trans h₂
end Hilbert16.Interior.Links.Normal
end
end -- module Hilbert16.Interior.LinkRadius
section -- module Hilbert16.Interior.LinkFront
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Normal
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} {B : Box Q n} {p : Q} {O : Domain Q} {K : Set Q} {ρ : ℝ}
    {G : B.Kit O K ρ ρ} {A : Germ B p} (h : Fits A G)
    {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Model.Point Q n}
public def Germ.length (A : Germ B p) : Model.Point Q n →L[ℝ] ℝ := A.T.grid.s • slot 0
include h in
theorem front (H : Bridge.Clock C (A.length ∘ q ∘ C.back)) {d : ℝ}
    (hs : closedBall p d ⊆ O.U) (hd : d < G.cap)
    (hk : ∀ᶠ i in atTop, dist (key (hits C q i)) (Anchor p) ≤ d/2) (hp : 0 < d) :
    Displaced C q (endpoint (B.model true).field) := by
  let k := keyCLM (Q := Q) (n := n)
  let D := param (coordinates (Base Q)) (n+1)
  have hb : ∀ᶠ i in atTop, ‖k (hits C q i)‖ ≤ d/2 + ‖Anchor (n := n) p‖ := by
    filter_upwards [hk] with i hi
    rw [dist_eq_norm] at hi
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_left hi _)
  obtain ⟨Y⟩ := Links.key C q k D hb
  have hy : dist Y.value (Anchor p) ≤ d/2 :=
    le_of_tendsto ((limit_hits C q Y.limit).dist tendsto_const_nhds) hk
  have hv : d ≤ A.d := hd.le.trans (G.small.trans h.small)
  have hm := A.T.inside Y.value (hy.trans ((half_le_self hp.le).trans ((hv.trans A.narrow).trans A.small)))
  refine Y.one (Links.layer A.T.D) A.length H (isOpen_ball.mem_nhds hm) isClosed_closedBall A.analytic ?_
  have hu := (Y.limit.dist tendsto_const_nhds).eventually_lt_const (hy.trans_lt (half_lt_self hp))
  have hr := (high C q A.length H).eventually_gt_atTop (A.T.grid.s * max 1 A.T.threshold)
  filter_upwards [hu,hr] with u hu hr
  let x := arg C q u
  change dist (key x) (Anchor p) < d at hu
  have hl : max 1 A.T.threshold < Model.slots 0 x := (mul_lt_mul_iff_right₀ A.T.grid.pos).mp hr
  have hf := in_domain G hs hd hu.le ((le_max_left _ _).trans_lt hl)
  have he := h.endpoint hf ((le_max_right _ _).trans_lt hl)
  have ht := substitute trim analytic_trim (same B true) (w := x)
    (G.solves true (Model.domain_sub O G.subset G.pos hf.1.1))
  let s := (A.T.endpoint (Model.slots 0 x) (key x)).re
  change |s| ≤ A.r ∧ A.T.endpoint (Model.slots 0 x) (key x) = s ∧
    endpoint (B.model true).field (freeze x) = decode B A.H (key x,s) at he
  refine ⟨s,?_,he.2.1,analytic_endpoint ht.1,ht.2.trans he.2.2⟩
  change dist (key x,s) (Anchor p,0) ≤ A.r
  rw [Prod.dist_eq,max_le_iff,dist_zero_right,Real.norm_eq_abs]
  exact ⟨hu.le.trans (hv.trans A.narrow),he.1⟩
end Hilbert16.Interior.Links.Normal
end
end -- module Hilbert16.Interior.LinkFront
section -- module Hilbert16.Interior.LinkRegular
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Normal
open Bridge
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} {B : Box Q n} {p : Q} {O U : Domain Q} {K J : Set Q} {ρ δ : ℝ}
    {G : B.Kit O K ρ ρ} {A : Germ B p} {T : B.Kit U J δ δ}
theorem channels (h : Fits A G) {d : ℝ} (hs : closedBall p d ⊆ O.U) (hd : d < G.cap)
    (hp : 0 < d) (hk : IsCompact J) (hj : J ⊆ closedBall p (d/2)) (hδ : δ ≤ d/2) (b : Bool) :
    (trimmed b T hk.isClosed).Channels Bridge.sourceRings := by
  intro N z C q hi l
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  have hv (hl : low C q (slot 0)) := show Reads C (directions (trimmed b T hk.isClosed).f l ∘ q ∘ C.back) Bridge.sourceRings from by
    obtain ⟨S,hS⟩ := hl
    exact Atom.bounded_channels q hi ((hi.and hS).mono fun _ ⟨ha,hb⟩ => bounded_input T hM ha hb) l
  cases b
  · refine hv ⟨2,hi.mono fun i h => ?_⟩
    exact (sub_pos.mp ((T.mem_domain _ _).mp h.1).2.2).le
  have h₀ : ∀ᶠ i in atTop, 0 ≤ slot 0 (hits C q i) :=
    hi.mono fun _ hi => (Model.domain_sub U T.subset T.pos hi.1.1.1).2.2.1
  rcases growth_mul C q (slot 0) A.T.grid.pos h₀ with hl|H
  · exact hv hl
  exact (front (q := q) h H.some hs hd (hi.mono fun _ h => key_close T hj hδ h.1) hp).read l
theorem supply (h : AnalyticAt ℝ B.f (p,0,0)) (hr : ordinary B) :
    ∃ O K ρ, ∃ G : B.Kit O K ρ ρ, p ∈ O.U ∧ Margins O ∧ boxAtoms {a | a.Channels Bridge.sourceRings} G := by
  obtain ⟨A⟩ := germ B h hr
  obtain ⟨O,K,ρ,G,ho,_,hf⟩ := fit A h
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (O.isOpen.mem_nhds ho)
  let d := min ε G.cap / 2
  have hp : 0 < d := half_pos (lt_min hε G.pos)
  have hd := half_lt_self (lt_min hε G.pos)
  have hs : closedBall p d ⊆ O.U := (closedBall_subset_ball (hd.trans_le (min_le_left _ _))).trans he
  obtain ⟨U,J,δ,hu,hm,hs',hk,hj,hpos,hδ,hf'⟩ := small_box h.eventually_analyticAt (half_pos hp)
  obtain ⟨T⟩ := B.kit U hk hs' hpos hpos hf'
  exact ⟨U,J,δ,T,hu,hm,fun b => release b T hk.isClosed
    (.transfer (channels hf hs (hd.trans_le (min_le_right _ _)) hp hk hj hδ b))⟩
end Hilbert16.Interior.Links.Normal
end
end -- module Hilbert16.Interior.LinkRegular
section -- module Hilbert16.Interior.LinkSignedBox
noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} {n : ℕ} (B : Damped Q n) {K : Set Q} {ρ r δ : ℝ}
public def collar (K : Set Q) (δ : ℝ) : Set (Point Q n) :=
  {x | x.1.1 ∈ K ∧ ‖x.1.2.1‖ ≤ δ ∧ -δ ≤ x.1.2.2.1 ∧ -δ ≤ x.1.2.2.2 ∧ |x.2| ≤ δ}
theorem thin (E : Profile n) (hd : 0 < δ) : ∃ d > (0:ℝ), d ≤ δ ∧
    ∀ a : Amplitudes n, ‖a‖ ≤ d → ∀ L : ℝ, |L| ≤ d → ‖adjust E true a L‖ ≤ δ := by
  let f := fun w : Amplitudes n × ℝ => adjust E true w.1 w.2
  have ha : Continuous f := continuous_pi (fun i =>
    ((continuous_apply i).comp continuous_fst).mul (Real.continuous_exp.comp (continuous_const.mul continuous_snd).neg))
  have he : f (0,0) = 0 := by ext; simp [f,adjust]
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (ha.norm.continuousAt.eventually_lt continuousAt_const
    (show ‖f (0,0)‖ < δ by simpa [he]))
  refine ⟨min (r/2) δ,lt_min (half_pos hr) hd,min_le_right _ _,fun a ha L hL => ?_⟩
  have hu : dist (a,L) (0,0) < r := by
    rw [Prod.dist_eq,dist_zero_right,dist_zero_right,Real.norm_eq_abs]
    exact (max_le ha hL).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))
  exact (h hu).le
theorem reach (hd : 0 < δ) :
    ∃ d > (0:ℝ), d ≤ δ ∧ ∀ x ∈ collar (n := n) K d, ∃ e b, (param B e b x.1,x.2) ∈ Model.corner K δ := by
  obtain ⟨d,hp,hle,he⟩ := thin B.layers hd
  refine ⟨d,hp,hle,fun x ⟨hx,ha,hL,hW,hz⟩ => ?_⟩
  obtain ⟨e,he',h₀,h₃⟩ : ∃ e : Bool, ‖adjust B.layers e x.1.2.1 x.1.2.2.1‖ ≤ δ ∧
      0 ≤ (if e then -x.1.2.2.1 else x.1.2.2.1) ∧ |if e then (-1:ℝ) else 1| ≤ 2 := by
    rcases le_total 0 x.1.2.2.1 with hh|hh
    · exact ⟨false,ha.trans hle,hh,by norm_num⟩
    exact ⟨true,he _ ha _ (abs_le.mpr ⟨hL,hh.trans hp.le⟩),neg_nonneg.mpr hh,by norm_num⟩
  obtain ⟨b,h₄,h₁⟩ : ∃ b : Bool, 0 ≤ (if b then 0 else x.1.2.2.2) ∧ |if b then -x.1.2.2.2 else 0| ≤ δ := by
    rcases le_total 0 x.1.2.2.2 with hh|hh
    · exact ⟨false,hh,by simpa using hd.le⟩
    refine ⟨true,le_rfl,?_⟩
    simpa only [↓reduceIte,abs_neg] using (abs_le.mpr ⟨hW,hh.trans hp.le⟩).trans hle
  exact ⟨e,b,hx,he',h₀,h₄,h₃,h₁,show |(0:ℝ)| ≤ δ by simpa using hd.le,hz.trans hle⟩
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
public def Safe (K : Set Q) (d r : ℝ) :=
  ∀ x ∈ collar K d, x ∈ valid B.F ∧ ∀ t ∈ Time, |solution B.F x t| ≤ r
theorem room (hb : B.weighted = false) (hK : IsCompact K) (hρ : 0 < ρ) (hr : 0 < r)
    (h : B.Regular K ρ r) : ∃ d > (0:ℝ), d ≤ ρ ∧ Safe B K d r := by
  choose s hs hsmall hh using fun e => (signed B e).box hK hρ hr (regular B e h)
  let c := min (s true) (s false)
  have he (e) : c ≤ s e := by cases e; exact min_le_right _ _; exact min_le_left _ _
  obtain ⟨d,hd,hle,hreach⟩ := reach (K := K) B (lt_min (hs true) (hs false))
  refine ⟨d,hd,hle.trans ((he true).trans (hsmall true)),fun x hx => ?_⟩
  obtain ⟨e,b,hb'⟩ := hreach _ hx
  obtain ⟨hv,ht,_⟩ := hh e _ (corner_mono K (he e) hb')
  have hm := signed_solves B hb e b (w := x) (solves hv)
  have he : x ∈ valid B.F := ⟨_,hm⟩
  refine ⟨he,fun t h => ?_⟩
  rw [(solves he).unique hm h]
  exact (ht _ h).le
end Hilbert16.Interior.Links.Relax
end
end -- module Hilbert16.Interior.LinkSignedBox
section -- module Hilbert16.Interior.LinkDShrink
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} {B : Damped Q n} {p : Q}
theorem small_root (h : AnalyticAt ℝ B.f (p,0,0)) (hu : AnalyticAt ℝ B.unit (p,0)) (hp : 0 < B.unit (p,0))
    {d : ℝ} (hd : 0 < d) :
    ∃ O K ρ, ∃ _G : B.Kit O K ρ ρ, p ∈ O.U ∧ Bridge.Margins O ∧ IsCompact K ∧ K ⊆ closedBall p d ∧ ρ ≤ d := by
  have ht : ContinuousAt (fun w : KernelArg Q n => (w.1,w.2.1)) (p,0,0) := by fun_prop
  obtain ⟨O,K,ρ,ho,hm,hs,hk,hh,hρ,hd,ha⟩ := small_box (h.eventually_analyticAt.and
    (ht.tendsto.eventually (hu.eventually_analyticAt.and (hu.continuousAt (Ioi_mem_nhds hp))))) hd
  have hi (v) (hv : v ∈ K ×ˢ closedBall (0:Amplitudes n) ρ) :=
    (ha (v.1,v.2,0) ⟨hv.1,hv.2,neg_nonpos.mpr hρ.le,hρ.le⟩).2
  obtain ⟨G⟩ := B.kit O hk hs hρ hρ
    ⟨fun w hw => (ha w hw).1,fun v hv => (hi v hv).1,fun v hv => (hi v hv).2.le⟩
  exact ⟨O,K,ρ,G,ho,hm,hk,hh,hd⟩
theorem collar_near (hb : B.weighted = false) (h : AnalyticAt ℝ B.f (p,0,0))
    (hu : AnalyticAt ℝ B.unit (p,0)) (hp : 0 < B.unit (p,0)) {r : ℝ} (hr : 0 < r) :
    ∃ d > (0:ℝ), d ≤ r ∧ Safe B (closedBall p d) d r := by
  obtain ⟨O,K,ρ,G,ho,_,hc,_,hρ⟩ := small_root h hu hp hr
  have hv := G.pos.trans_le G.small
  obtain ⟨δ,hδ,hs,ht⟩ := room B hb hc hv hv G.regular
  obtain ⟨ε,hε,hO⟩ := Metric.mem_nhds_iff.mp (O.isOpen.mem_nhds ho)
  let d := min (ε/2) δ
  have hd : d ≤ δ := min_le_right _ _
  have hk := ((closedBall_subset_ball ((min_le_left (ε/2) δ).trans_lt (half_lt_self hε))).trans hO).trans G.subset
  refine ⟨d,lt_min (half_pos hε) hδ,hd.trans (hs.trans hρ),fun x ⟨hx,ha,hL,hW,hz⟩ => ?_⟩
  obtain ⟨he,hf⟩ := ht x ⟨hk hx,ha.trans hd,(neg_le_neg hd).trans hL,(neg_le_neg hd).trans hW,hz.trans hd⟩
  exact ⟨he,fun t h => (hf t h).trans hρ⟩
end Hilbert16.Interior.Links.Relax
end
end -- module Hilbert16.Interior.LinkDShrink
section -- module Hilbert16.Interior.LinkStableRead
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} (B : Damped Q n) {p : Q} (H : StableLaw B p)
    {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n}
public def state (u : ℝ) (x : Point Q n) := solution B.F x u
public def Good (r : ℝ) (x : Point Q n) := x ∈ valid B.F ∧ ∀ t ∈ Time, |state B t x| ≤ r
theorem begin_step {r : ℝ} (h : ∀ᶠ u in near C (Point Q n), Good B r (arg C q u)) :
    Step C q (state B 0) := by
  let v := ContinuousLinearMap.snd ℝ (V Q n) ℝ
  have hv : v ∘ arg C q =ᶠ[near C (Point Q n)] state B 0 ∘ arg C q := h.mono fun _ hu => (solves hu.1).1.symm
  have hc : ∀ᶠ i in atTop, ‖v (hits C q i)‖ ≤ r := by
    have ht := (C.box.hits.mono_right C.box.ranges_le_nearby).prodMk
      (tendsto_const_nhds (x := (0 : Point Q n)))
    filter_upwards [C.domain,ht.eventually h] with i hi hh
    change Good B r (q (C.back (C.box.atHit i))+0) at hh
    rw [C.hit,C.back_coords hi,add_zero] at hh
    change |(q (z (C.σ i))).2| ≤ r
    rw [← (solves hh.1).1]
    exact hh.2 0 ⟨le_rfl,zero_le_one⟩
  exact (Step.linear v hc).congr hv
theorem end_step {r : ℝ} (h : ∀ᶠ u in near C (Point Q n), Good B r (arg C q u))
    (hh : Step C q (state B 1)) : Displaced C q (endpoint B.F) :=
  hh.done (h.mono fun _ hu => analytic_endpoint hu.1)
theorem high_damping (hb : B.weighted = false) (A : Key C q (select L) (space Q n))
    (T : Bridge.Clock C (W ∘ q ∘ C.back)) (hL : 0 ≤ A.value.2.2)
    (hp : dist A.value.1 p < H.ε) (ha : ‖A.value.2.1‖ < H.ε)
    (h : ∀ᶠ u in near C (Point Q n), Good B H.ε (arg C q u)) : Displaced C q (endpoint B.F) := by
  refine end_step B h (walk (R := fun u => Step C q (state B u)) (b := A.value.2.2) H.pos (begin_step B h) ?_)
  intro u d hd h₀ h₁ hl hs
  let k := cut B u d ∘ select L
  let M := cutZ B u d ∘ A.map
  let y := cut B u d A.value
  have hh : Tendsto (k ∘ arg C q) (near C (Point Q n)) (𝓝 y) := (continuous_cut B u d).continuousAt.tendsto.comp A.limit
  have hc : dist y (p,0,0) < H.ε := close_cut B u d hd.le h₀ h₁ hL hp ha hl
  have hj := (hh.dist tendsto_const_nhds).eventually_lt_const hc
  have hk : AnalyticAt ℂ M (center C (Point Q n)) := (analytic_cutZ B u d _).comp A.hol
  have he : M (center C (Point Q n)) = (space Q n).toC y := by
    simp only [M,comp_apply,A.starts,cutZ_real,y]
  let v : Point Q n →L[ℝ] ℝ := d • W
  have hv : Bridge.Clock C (v ∘ q ∘ C.back) := T.scale hd
  have hw := (high C q v hv).eventually_gt_atTop H.D.far
  refine hs.next v hv (slow H.D) (S := closedBall ((p,0,0),0) H.ε) isClosed_closedBall
    (fun w hw => isOpen_ball.mem_nhds (H.inside w hw)) hk he hh ?_
  filter_upwards [h,hj,hw] with w h hj hw
  refine ⟨?_,?_,stage B H hb h.1 h.2 hd h₀ h₁ hw hj.le⟩
  · simp only [M,k,comp_apply,A.same,cutZ_real]
  change dist (k (arg C q w),state B u (arg C q w)) ((p,0,0),0) ≤ H.ε
  rw [Prod.dist_eq,max_le_iff,dist_zero_right,Real.norm_eq_abs]
  exact ⟨hj.le,h.2 _ h₀⟩
end Hilbert16.Interior.Links.Relax
end
end -- module Hilbert16.Interior.LinkStableRead
section -- module Hilbert16.Interior.LinkRelay
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} {B : Damped Q n} {p : Q} {d : ℝ} {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n}
public def keyMap : Point Q n →L[ℝ] Coord Q n := select (ContinuousLinearMap.snd ℝ _ _)
public def Hits (C : Elimination.Flagged z) (q : (Fin N → ℝ) →L[ℝ] Point Q n) (p : Q) (d : ℝ) :=
  ∀ᶠ i in atTop, let x := hits C q i
    dist (keyMap x) (p,0,0) ≤ d ∧ 0 ≤ L x ∧ 0 ≤ W x
theorem model_hits {O : Domain Q} {K : Set Q} {ρ : ℝ} (G : B.Kit O K ρ ρ)
    (hb : B.weighted = false) (hk : K ⊆ closedBall p d) (hr : ρ ≤ d)
    (h : ∀ᶠ i in atTop, hits C q i ∈ (G.domain Domain.whole).U) : Hits C q p d := by
  filter_upwards [h] with i hi
  obtain ⟨hx,ha,hL,hW,_,_,_,hz⟩ := Model.domain_sub O G.subset G.pos ((G.mem_domain _ _).mp hi).1
  refine ⟨small_param.mpr ⟨mem_closedBall.mp (hk hx),ha.trans (G.small.trans hr),hz.trans (G.small.trans hr)⟩,hL,?_⟩
  change 0 ≤ (hits C q i).1.2.2.2
  simpa [Damped.encode,Model.slots,hb] using hW
theorem Hits.key (h : Hits C q p d) : ∃ A : Key C q keyMap (space Q n), dist A.value (p,0,0) ≤ d := by
  have hi : ∀ᶠ i in atTop, ‖keyMap (hits C q i)‖ ≤ d + ‖((p,0,0) : Coord Q n)‖ := by
    filter_upwards [h] with i hi
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_left (by rw [← dist_eq_norm]; exact hi.1) _)
  obtain ⟨A⟩ := Links.key C q keyMap (space Q n) hi
  exact ⟨A,le_of_tendsto ((limit_hits C q A.limit).dist tendsto_const_nhds) (h.mono fun _ h => h.1)⟩
public def Low (C : Elimination.Flagged z) (q : (Fin N → ℝ) →L[ℝ] Point Q n) (v : Point Q n →L[ℝ] ℝ) (p : Q) (d : ℝ) :=
  ∃ A : Key C q (select v) (space Q n), dist A.value.1 p ≤ d ∧ ‖A.value.2.1‖ ≤ d ∧ 0 ≤ A.value.2.2
theorem Hits.low (h : Hits C q p d) (v : Point Q n →L[ℝ] ℝ)
    (hv : ∀ᶠ i in atTop, 0 ≤ v (hits C q i)) (hl : Links.low C q v) : Low C q v p d := by
  obtain ⟨M,hM⟩ := hl
  have hh : ∀ᶠ i in atTop, ‖select v (hits C q i)‖ ≤ max (d+‖p‖) (max d M) := by
    filter_upwards [h,hv,hM] with i hi hv hM
    obtain ⟨hp,ha,_⟩ := small_param.mp hi.1
    rw [dist_eq_norm] at hp
    have ht := (norm_le_norm_sub_add _ _).trans (add_le_add_left hp ‖p‖)
    change max _ (max _ |v (hits C q i)|) ≤ _
    rw [abs_of_nonneg hv]
    exact max_le_max ht (max_le_max ha hM)
  obtain ⟨A⟩ := Links.key C q (select v) (space Q n) hh
  have hi := limit_hits C q A.limit
  exact ⟨A,le_of_tendsto (hi.fst_nhds.dist tendsto_const_nhds) (h.mono fun _ h => (small_param.mp h.1).1),
    le_of_tendsto hi.snd_nhds.fst_nhds.norm (h.mono fun _ h => (small_param.mp h.1).2.1),
    ge_of_tendsto hi.snd_nhds.snd_nhds hv⟩
theorem Hits.positive (h : Hits C q p d) {e : ℝ} (he : 0 < e) (v : Point Q n →L[ℝ] ℝ)
    (hv : ∀ᶠ i in atTop, 0 ≤ v (hits C q i)) : ∀ᶠ u in near C (Point Q n), -e ≤ v (arg C q u) := by
  rcases growth C q v hv with hl|hh
  · obtain ⟨A,_,_,ha⟩ := h.low v hv hl
    exact (A.limit.snd_nhds.snd_nhds.eventually_const_lt ((neg_lt_zero.mpr he).trans_le ha)).mono fun _ h => h.le
  exact (high C q v hh.some).eventually_ge_atTop _
theorem Hits.good (h : Hits C q p d) {e r : ℝ} (he : 0 < e) (hd : d < e) (hr : Safe B (closedBall p e) e r) :
    ∀ᶠ u in near C (Point Q n), Good B r (arg C q u) := by
  obtain ⟨A,ha⟩ := h.key
  have ht := (A.limit.dist tendsto_const_nhds).eventually_lt_const (ha.trans_lt hd)
  filter_upwards [ht,h.positive he L (h.mono fun _ h => h.2.1),h.positive he W (h.mono fun _ h => h.2.2)] with u hu hL hW
  obtain ⟨hp,ha,hz⟩ := small_param.mp hu.le
  exact hr _ ⟨mem_closedBall.mpr hp,ha,hL,hW,hz⟩
end Hilbert16.Interior.Links.Relax
end
end -- module Hilbert16.Interior.LinkRelay
section -- module Hilbert16.Interior.LinkWing
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} (B : Damped Q n) {p : Q}
public abbrev parameter := (coordinates Q).prod Transfer.RealForm.scalar
public def residual (w : Phase (Q × ℝ) n) :=
  let b := w.1.1.2*w.1.2
  Real.exp b * B.f (w.1.1.1,w.2.1,Real.exp (-b)*w.2.2)
public abbrev Wing (p : Q) := Passage (parameter (Q := Q)) B.layers (residual B) (p,0)
theorem wing (h : AnalyticAt ℝ B.f (p,0,0)) (hr : Bridge.listed B.layers) : Nonempty (Wing B p) := by
  refine passage parameter hr (fun t _ => ?_)
  let x : Phase (Q × ℝ) n := (((p,0),t),0,0)
  have hp : AnalyticAt ℝ (fun w : Phase (Q × ℝ) n => w.1.1) x := analyticAt_fst.comp analyticAt_fst
  have hb := (analyticAt_snd.comp hp).mul (analyticAt_snd.comp analyticAt_fst)
  refine hb.rexp'.mul (h.comp_of_eq ((analyticAt_fst.comp hp).prod ((analyticAt_fst.comp analyticAt_snd).prod
    (hb.neg.rexp'.mul (analyticAt_snd.comp analyticAt_snd)))) ?_)
  simp [x]
public def data (u d : ℝ) (x : Point Q n) : Param (Q × ℝ) n :=
  ((x.1.1,d*W x),B.layers.cut x.1.2.1 (L x) u d,state B u x)
public def damped (u d : ℝ) (x : Point Q n) (t : ℝ) :=
  Real.exp (d*W x*t)*solution B.F x (u+d*t)
theorem factor_motion (hb : B.weighted = false) {x : Point Q n} (hv : x ∈ valid B.F)
    (u d t : ℝ) (ht : u+d*t ∈ Time) :
    HasDerivAt (damped B u d x)
      (pure B.layers (residual B) (d*L x) (data B u d x) t (damped B u d x t)) t := by
  have h := motion B (x := x) hb u d t ((solves hv).2 _ ht).1
  refine ((((hasDerivAt_id' t).const_mul (d*W x)).exp).mul h).congr_deriv ?_
  have he (a b : ℝ) : Real.exp (-a)*(Real.exp a*b) = b := by
    rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  simp only [pure,residual,data,damped,force,cut,he]
  rw [show x.1.2.2.2 = W x from rfl,show x.1.2.2.1 = L x from rfl]
  ring
public def roomSize (H : Wing B p) := H.ε / Real.exp H.ε
theorem roomSize_pos (H : Wing B p) : 0 < roomSize B H := div_pos H.pos (Real.exp_pos _)
theorem roomSize_le (H : Wing B p) : roomSize B H ≤ H.ε := div_le_self H.pos.le (Real.one_le_exp H.pos.le)
theorem wing_stage (H : Wing B p) (hb : B.weighted = false) {x : Point Q n}
    (h : Good B (roomSize B H) x) {d u : ℝ} (hd : 0 < d) (h₀ : u ∈ Time) (h₁ : u+d ∈ Time)
    (hW : |d*W x| ≤ H.ε) (hL : H.threshold < d*L x) (hp : dist x.1.1 p ≤ H.ε) (ha : ‖x.1.2.1‖ ≤ H.ε) :
    dist (data B u d x) ((p,0),0,0) ≤ H.ε ∧
    H.endpoint (d*L x) (data B u d x) = ↑(Real.exp (d*W x)*state B (u+d) x) := by
  have hp' : dist (data B u d x) ((p,0),0,0) ≤ H.ε := small_param.mpr
    ⟨by simpa [data,Prod.dist_eq] using And.intro hp hW,
      (B.layers.norm_cut _ (pos_of_mul_pos_right (H.positive.trans hL) hd.le).le h₀ h₁).trans ha,
      (h.2 _ h₀).trans (roomSize_le B H)⟩
  refine ⟨hp',?_⟩
  have hi : damped B u d x 0 = (data B u d x).2.2 := by simp [damped,data,state]
  have he (t) (ht : t ∈ Time) : |damped B u d x t| ≤ H.ε := by
    have hk := (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hW) ht.1).trans
      (mul_le_of_le_one_right H.pos.le ht.2)
    have hr := (le_div_iff₀ (Real.exp_pos H.ε)).mp (h.2 _ (inside h₀ h₁ hd.le ht))
    rw [damped,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk) (abs_nonneg _)).trans hr
  have hv := H.read hL hp' hi (fun t ht => ⟨he _ ht,factor_motion B hb h.1 u d t (inside h₀ h₁ hd.le ht)⟩)
  simpa only [damped,mul_one,state] using hv
end Hilbert16.Interior.Links.Relax
end
end -- module Hilbert16.Interior.LinkWing
section -- module Hilbert16.Interior.LinkWingRead
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} (B : Damped Q n) {p : Q} (H : Wing B p)
    {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n}
theorem cut_packet (A : Key C q (select W) (space Q n)) (T : Bridge.Clock C (L ∘ q ∘ C.back))
    {u d : ℝ} (h₀ : u ∈ Time) (h₁ : u+d ∈ Time) (hs : Step C q (state B u)) :
    Packet C q (Links.param (parameter (Q := Q)) n) (data B u d) := by
  have h := A.packet
  let v := (ContinuousLinearMap.fst ℝ Q (Amplitudes n × ℝ)).comp (select W)
  have hv := ((limit_hits C q A.limit).fst_nhds.norm).eventually_lt_const (lt_add_one ‖A.value.1‖)
  have hb : Packet C q (coordinates Q) v := Packet.linear v (hv.mono fun _ h => h.le)
  have hw : Step C q (fun x => d*W x) := h.map (U := fun x : Coord Q n => d*x.2.2)
    (fun _ => analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd))
  have ha : Packet C q (Transfer.RealForm.scalar.pi (Fin n))
      (fun x => B.layers.cut x.1.2.1 (L x) u d) := by
    apply Packet.pi
    intro i
    have hx : Step C q (fun x => x.1.2.1 i) := h.map (U := fun x : Coord Q n => x.2.1 i)
      (fun _ => analyticAt_pi_iff.mp (analyticAt_fst.comp analyticAt_snd) i)
    let t := if B.layers.endAt i then u else u+d
    have ht : 0 ≤ side (B.layers.endAt i) t := by
      cases he : B.layers.endAt i <;> simp [side,t,he,h₀.1,h₁.2]
    have he := transmission (q := q) L T (mul_nonneg (B.layers.positive i).le ht)
    refine (hx.mul he).congr (Eventually.of_forall fun w => ?_)
    let x := arg C q w
    change _*Real.exp (-(B.layers.r i*side (B.layers.endAt i) t*L x)) =
      _*Real.exp (-(B.layers.r i*L x)*side (B.layers.endAt i) t)
    congr 2
    ring
  exact (hb.prod hw.packet).prod (ha.prod hs.packet)
theorem high_length (hb : B.weighted = false) (A : Key C q (select W) (space Q n))
    (T : Bridge.Clock C (L ∘ q ∘ C.back))
    (hp : dist A.value.1 p < H.ε) (ha : ‖A.value.2.1‖ < H.ε)
    (h : ∀ᶠ u in near C (Point Q n), Good B (roomSize B H) (arg C q u)) : Displaced C q (endpoint B.F) := by
  refine end_step B h (walk (R := fun u => Step C q (state B u)) (b := |A.value.2.2|) H.pos (begin_step B h) ?_)
  intro u d hd h₀ h₁ hl hs
  have hg := cut_packet B A T h₀ h₁ hs
  let v : Point Q n →L[ℝ] ℝ := H.grid.s • (d • L)
  have hv : Bridge.Clock C (v ∘ q ∘ C.back) := (T.scale hd).scale H.grid.pos
  have hL := ((high C q L T).const_mul_atTop hd).eventually_gt_atTop H.threshold
  have hp := (A.limit.fst_nhds.dist tendsto_const_nhds).eventually_lt_const hp
  have ha := (A.limit.snd_nhds.fst_nhds.norm).eventually_lt_const ha
  have hw := (A.limit.snd_nhds.snd_nhds.const_mul d).abs.eventually_lt_const
    (show |d*A.value.2.2| < H.ε by simpa only [abs_mul,abs_of_pos hd] using hl)
  have ht : Step C q (fun x => Real.exp (d*W x)*state B (u+d) x) := by
    refine hg.signal v hv (Links.layer H.D) (S := closedBall ((p,0),0,0) H.ε)
      isClosed_closedBall (fun y hy => isOpen_ball.mem_nhds (H.inside y hy)) ?_
    filter_upwards [h,hL,hp,ha,hw] with w h hL hp ha hw
    exact wing_stage B H hb h hd h₀ h₁ hw.le hL hp.le ha.le
  have he : Step C q (fun x => Real.exp (-(d*W x))) :=
    A.packet.map (U := fun x : Coord Q n => Real.exp (-(d*x.2.2)))
      (fun _ => (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)).neg.rexp')
  refine (he.mul ht).congr (Eventually.of_forall fun w => ?_)
  simp only [comp_apply,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
end Hilbert16.Interior.Links.Relax
end
end -- module Hilbert16.Interior.LinkWingRead
section -- module Hilbert16.Interior.LinkBoth
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {n : ℕ} {B : Damped Q n} {p : Q} {d : ℝ} {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
  {q : (Fin N → ℝ) →L[ℝ] Point Q n}
theorem Hits.mono {e : ℝ} (h : Hits C q p d) (he : d ≤ e) : Hits C q p e :=
  Filter.Eventually.mono h fun _ h => ⟨h.1.trans he,h.2⟩
omit [FiniteDimensional ℝ Q] in
theorem Good.mono {e : ℝ} {x : Point Q n} (h : Good B d x) (he : d ≤ e) : Good B e x :=
  ⟨h.1,fun t ht => (h.2 t ht).trans he⟩
theorem Hits.bounded (h : Hits C q p d) (hl : Links.low C q L) (hw : Links.low C q W) :
    ∃ M, ∀ᶠ i in atTop, ‖hits C q i‖ ≤ M := by
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,hb⟩ := hw
  refine ⟨max (d+‖p‖) (max a b),?_⟩
  filter_upwards [h,ha,hb] with i h ha hb
  obtain ⟨hp,hc,hz⟩ := small_param.mp h.1
  rw [dist_eq_norm] at hp
  have ht := (norm_le_norm_sub_add _ _).trans (add_le_add_left hp ‖p‖)
  have hd := (le_add_of_nonneg_right (norm_nonneg p) (a := d)).trans (le_max_left _ (max a b))
  change max (max _ (max _ (max |L (hits C q i)| |W (hits C q i)|))) _ ≤ _
  rw [abs_of_nonneg h.2.1,abs_of_nonneg h.2.2]
  exact max_le (max_le (ht.trans (le_max_left _ _)) (max_le (hc.trans hd)
    ((max_le_max ha hb).trans (le_max_right _ _)))) (hz.trans hd)
public def Both (B : Damped Q n) (p : Q) :=
  ∃ e > (0:ℝ), ∀ {N : ℕ} {z : ℕ → Fin N → ℝ} (C : Elimination.Flagged z)
    (q : (Fin N → ℝ) →L[ℝ] Point Q n), Hits C q p e →
    (∀ᶠ u in near C (Point Q n), Good B e (arg C q u)) →
    Proxy C (L ∘ q) (W ∘ q) → Proxy C (W ∘ q) (L ∘ q) →
    Bridge.Clock C (L ∘ q ∘ C.back) → Bridge.Clock C (W ∘ q ∘ C.back) →
    ∀ l, Bridge.Reads C (Bridge.directions (endpoint B.F) l ∘ q ∘ C.back) Bridge.sourceRings
theorem supply (hb : B.weighted = false) (hr : Bridge.ordinary B.toBox)
    (h : AnalyticAt ℝ B.f (p,0,0)) (hu : AnalyticAt ℝ B.unit (p,0)) (hp : 0 < B.unit (p,0))
    (hh : Both B p) :
    ∃ O K ρ, ∃ G : B.Kit O K ρ ρ, p ∈ O.U ∧ Bridge.Margins O ∧
      Bridge.Code {a | a.Channels Bridge.sourceRings} (G.domain Domain.whole).U (endpoint B.F) := by
  obtain ⟨e,he,hh⟩ := hh
  obtain ⟨H⟩ := stable B h
  obtain ⟨G⟩ := wing B h hr.1
  let r := min e (min H.ε (roomSize B G))
  have hr : 0 < r := lt_min he (lt_min H.pos (roomSize_pos B G))
  have he : r ≤ e := min_le_left _ _
  have hH : r ≤ H.ε := (min_le_right _ _).trans (min_le_left _ _)
  have hG : r ≤ roomSize B G := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨d,hd,hs,hK⟩ := collar_near hb h hu hp hr
  obtain ⟨O,K,ρ,T,ho,hm,hc,hp,hρ⟩ := small_root h hu hp (half_pos hd)
  let a := Bridge.rootAtom T hc.isClosed Domain.whole
  have hpos (x : Point Q n) (hx : x ∈ a.box) : 0 < L x ∧ 0 < W x := by
    obtain ⟨_,_,hL,hW,_⟩ := (Model.mem_domain O T.pos _).mp ((T.mem_domain _ _).mp hx).1
    refine ⟨hL,?_⟩
    change 0 < x.1.2.2.2
    simpa [Damped.encode,Model.slots,hb] using hW
  refine ⟨O,K,ρ,T,ho,hm,WithRatios.code (a := a) (v := L) (w := W) ?_ hpos⟩
  intro N z C q hi hv₁ hv₂ l
  have hf := model_hits T hb hp hρ hi
  have hd' := (half_lt_self hd).trans_le hs
  have hR := hf.good hd (half_lt_self hd) hK
  have hl : ∀ᶠ i in atTop, 0 ≤ L (hits C q i) := Filter.Eventually.mono hf fun _ hi => hi.2.1
  have hw : ∀ᶠ i in atTop, 0 ≤ W (hits C q i) := Filter.Eventually.mono hf fun _ hi => hi.2.2
  rcases growth C q L hl with h₁|h₁ <;> rcases growth C q W hw with h₂|h₂
  · obtain ⟨M,hM⟩ := hf.bounded h₁ h₂
    exact Bridge.Atom.bounded_channels q hi hM l
  · obtain ⟨A,hp,ha,ht⟩ := hf.low L hl h₁
    have hv := hd'.trans_le hH
    exact (high_damping B H hb A h₂.some ht (hp.trans_lt hv) (ha.trans_lt hv)
      (hR.mono fun _ h => h.mono hH)).read l
  · obtain ⟨A,hp,ha,_⟩ := hf.low W hw h₂
    have hv := (hd'.trans_le hG).trans_le (roomSize_le B G)
    exact (high_length B G hb A h₁.some (hp.trans_lt hv) (ha.trans_lt hv)
      (hR.mono fun _ h => h.mono hG)).read l
  exact hh C q (hf.mono (hd'.le.trans he)) (hR.mono fun _ h => h.mono he) hv₁ hv₂ h₁.some h₂.some l
end Hilbert16.Interior.Links.Relax
end
end -- module Hilbert16.Interior.LinkBoth
section -- module Hilbert16.Interior.LinkDual
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links.Dual
open Transfer.Cluster
public structure Profile (I : Type) where
  live : Set I
  damp : Charge
  left : I → Bool
  ω : I → Charge
public def rate (a : Charge) (d : ℝ) := a.1+a.2*d
public def shift (d : ℝ) (a : Charge) : Charge := (rate a d,a.2)
theorem value_shift (a : Charge) (d s : ℝ) : value (shift d a) (↑(s-d)) = (rate a s : ℂ) := by
  unfold value shift rate
  push_cast
  ring
theorem height_shift (a : Charge) (d s : ℝ) : height (↑(s-d)) (shift d a) = rate a s := by
  change (value (shift d a) (↑(s-d))).re = _
  rw [value_shift,Complex.ofReal_re]
variable {I : Type} (P : Profile I)
public def active := some '' P.live
public def degree : Option I → ℕ | none => 1 | some _ => 0
public def letters (d : ℝ) : Letters (Option I) where
  damp := shift d P.damp
  left | none => 0 | some i => if P.left i then shift d (P.ω i) else 0
  right | none => 0 | some i => if P.left i then 0 else shift d (P.ω i)
  degree := degree
public structure Margin (s A : ℝ) : Prop where
  damp : 0 ≤ rate P.damp s
  sign : ∀ i, 0 ≤ rate (P.ω i) s
  speed : ∀ i ∈ P.live, 2*A ≤ rate (P.ω i) s
theorem fast {s A : ℝ} (h : Margin P s A) (d : ℝ) :
    (letters P d).Fast (active P) (height (↑(s-d))) A := by
  constructor
  · simpa only [letters,height_shift] using h.damp
  · rintro (_|i)
    · simp [letters]
    cases he : P.left i <;> simp only [letters,he,Bool.false_eq_true,↓reduceIte,height_shift,map_zero,le_refl,h.sign]
  · rintro (_|i)
    · simp [letters]
    cases he : P.left i <;> simp only [letters,he,Bool.false_eq_true,↓reduceIte,height_shift,map_zero,le_refl,h.sign]
  rintro _ ⟨i,hi,rfl⟩
  cases he : P.left i <;> simpa only [letters,he,Bool.false_eq_true,↓reduceIte,height_shift,map_zero,
    zero_add,add_zero] using h.speed i hi
public structure Principal (d A : ℝ) : Prop where
  damp : P.damp ≠ 0 → 0 < rate P.damp d
  speed : ∀ i, 0 < rate (P.ω i) d
  fast : ∀ i ∈ P.live, 4*A ≤ rate (P.ω i) d
variable {P} {A d : ℝ}
theorem Principal.margin (h : Principal P d A) : Margin P d (2*A) :=
  ⟨by by_cases hz : P.damp = 0; simp [hz,rate]; exact (h.damp hz).le,
    fun i => (h.speed i).le,fun i hi => by linarith [h.fast i hi]⟩
theorem Principal.rates [Finite I] (h : Principal P d A) (hA : 0 < A) :
    ∃ R : Rates A, (letters P d).Generators R.S := by
  apply Letters.rates _ hA
  · exact fun he => h.damp (fun hz => he (by simp [letters,shift,rate,hz]))
  · rintro (_|i)
    · simp [letters]
    cases he : P.left i <;> simp [letters,he,shift,h.speed i]
  rintro (_|i)
  · simp [letters]
  cases he : P.left i <;> simp [letters,he,shift,h.speed i]
theorem Principal.near [Finite I] (h : Principal P d A) (hA : 0 < A) :
    ∀ᶠ s in 𝓝 d, Margin P s A := by
  have hc (a : Charge) : Continuous (rate a) := continuous_const.add (continuous_const.mul continuous_id)
  have hd : ∀ᶠ s in 𝓝 d, 0 ≤ rate P.damp s := by
    by_cases hz : P.damp = 0
    · exact .of_forall fun _ => by simp [hz,rate]
    exact ((hc _).continuousAt.tendsto.eventually_const_lt (h.damp hz)).mono fun _ ht => ht.le
  have hs := eventually_all.mpr fun i => (hc _).continuousAt.tendsto.eventually_const_lt (h.speed i)
  have hf : ∀ᶠ s in 𝓝 d, ∀ i ∈ P.live, 2*A < rate (P.ω i) s := by
    refine (Set.toFinite _).eventually_all.mpr fun i hi => (hc _).continuousAt.tendsto.eventually_const_lt ?_
    linarith [h.fast i hi]
  filter_upwards [hd,hs,hf] with s hd hs hf
  exact ⟨hd,fun i => (hs i).le,fun i hi => (hf i hi).le⟩
end Hilbert16.Interior.Links.Dual
end
end -- module Hilbert16.Interior.LinkDual
section -- module Hilbert16.Interior.LinkClusterInput
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Dual
open Transfer Transfer.Cluster
variable {I Q Y : Type} [Fintype I] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (D : RealForm Q Y)
public abbrev RealKey (Q I : Type) := Q × (I → ℝ) × ℝ
public abbrev ComplexKey (Y I : Type) := Y × (I → ℂ) × ℂ
public def form (I : Type) [Fintype I] : RealForm (RealKey Q I) (ComplexKey Y I) :=
  D.prod ((RealForm.scalar.pi _).prod RealForm.scalar)
variable (R : RealKey Q I → ℝ) (p : Q)
public def unpack (x : ComplexKey Y I × (Option I → ℂ)) : ComplexKey Y I :=
  (x.1.1,x.2 ∘ some,x.2 none)
public def carrier := (form D I).extension R ∘ unpack
public def center : ComplexKey Y I := (D.toC p,0,0)
public abbrev Taylor := Flags.Generated.WordExpansion (center D (I := I) p) (carrier D R)
theorem taylor [FiniteDimensional ℝ Q] (h : AnalyticAt ℝ R (p,0,0)) : Nonempty (Taylor D R p) := by
  classical
  apply Flags.Generated.exists_wordExpansion
  let y : ComplexKey Y I × (Option I → ℂ) := (center D p,0)
  have hi (i) : AnalyticAt ℂ (fun w : ComplexKey Y I × (Option I → ℂ) => w.2 i) y :=
    analyticAt_pi_iff.mp analyticAt_snd i
  have ha : AnalyticAt ℂ unpack y :=
    (analyticAt_fst.comp analyticAt_fst).prod ((AnalyticAt.pi fun i => hi (some i)).prod (hi none))
  refine ((form D I).extended h).1.comp_of_eq ha ?_
  change (D.toC p,0,0) = (D.toC p,(RealForm.scalar.pi I).toC 0,RealForm.scalar.toC 0)
  simp
variable {D R p} (T : Taylor D R p) (P : Profile I) {A : ℝ} (hA : 0 < A)
public def scale := T.span / Real.exp 3
theorem scale_pos : 0 < scale T := div_pos T.span_pos (Real.exp_pos _)
theorem scale_small : scale T*Real.exp 2 < T.span := by
  rw [scale,div_mul_eq_mul_div,div_lt_iff₀ (Real.exp_pos _)]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) T.span_pos
public def amplitudes (y : ComplexKey Y I) : Option I → ℂ
  | none => scale T
  | some i => y.2.1 i
public def input (d : ℝ) : Input (letters P d) (active P) (center D p) (carrier D R) where
  T := T
  A := A
  M := margin A
  D := (scale T:ℂ)⁻¹
  pos := hA
  large := le_rfl
  g := amplitudes T
  u y := y.2.2/(scale T:ℂ)
  hu := (analyticAt_snd.comp analyticAt_snd).div analyticAt_const (by exact_mod_cast (scale_pos T).ne')
  u₀ := by simp [center]
  hg := by
    rintro (_|i)
    · exact analyticAt_const
    exact analyticAt_pi_iff.mp (analyticAt_fst.comp analyticAt_snd) i
  g₀ := by
    rintro (_|i)
    · simpa [amplitudes,letters,degree,abs_of_pos (scale_pos T)] using scale_small T
    simpa [amplitudes,center] using T.span_pos
  fast := by rintro _ ⟨i,_,rfl⟩; rfl
theorem domain_eq (d : ℝ) : (input T P hA d).domain = (input T P hA 0).domain := by
  unfold Input.domain
  congr 1
  ext y
  exact ⟨fun h => ⟨h.mem,h.hu,h.small,h.hg,h.amp,h.fast⟩,fun h => ⟨h.mem,h.hu,h.small,h.hg,h.amp,h.fast⟩⟩
theorem admitted {d : ℝ} (h : Principal P d A) :
    ∃ R, (input T P hA d).family.Admits R := by
  obtain ⟨S,hS⟩ := h.rates hA
  refine ⟨S,(input T P hA d).admits hS ?_⟩
  have hh := fast P h.margin d
  rw [sub_self,Complex.ofReal_zero] at hh
  exact hh
end Hilbert16.Interior.Links.Dual
end
end -- module Hilbert16.Interior.LinkClusterInput
section -- module Hilbert16.Interior.LinkDualValue
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Dual
open Transfer Transfer.Cluster
variable {I Q Y : Type} [Fintype I] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    {D : RealForm Q Y} {R : RealKey Q I → ℝ} {p : Q}
    (T : Taylor D R p) (P : Profile I) {A : ℝ} (hA : 0 < A)
public def rates (a : I → ℝ) (s L t : ℝ) (i : I) :=
  a i * Hilbert16.Interior.layer (P.left i) (rate (P.ω i) s) L t
open scoped Classical in
public def drop (x : I → ℝ) (i : I) := if i ∈ P.live then 0 else x i
public def values (a : I → ℝ) (z : ℝ) : Option I → ℂ
  | none => z
  | some i => a i
omit [Fintype I] in
theorem erased (a : I → ℝ) (z : ℝ) : Letters.erase (active P) (values a z) = values (drop P a) z := by
  classical
  funext i
  cases i with
  | none => simp [Letters.erase,active,values]
  | some i => by_cases h : i ∈ P.live <;> simp [Letters.erase,active,values,drop,h]
theorem carrier_real [FiniteDimensional ℝ Q] (y : RealKey Q I) (a : I → ℝ) (z : ℝ) (ha : AnalyticAt ℝ R (y.1,a,z)) :
    carrier D R ((form D I).toC y,values a z) = R (y.1,a,z) :=
  ((form D I).extended ha).2
theorem profile_value (e : Bool) (a : Charge) (d s L t : ℝ) :
    Complex.exp (-value (if e then shift d a else 0) (↑(s-d))*(L*t)) *
    Complex.exp (-value (if e then 0 else shift d a) (↑(s-d))*(L-L*t)) = Hilbert16.Interior.layer e (rate a s) L t := by
  have hv (u) : value 0 u = 0 := by simp [value]
  cases e <;> simp only [Bool.false_eq_true,↓reduceIte,hv,value_shift,neg_zero,zero_mul,Complex.exp_zero,
    one_mul,mul_one] <;> simp only [Hilbert16.Interior.layer,side,Bool.false_eq_true,↓reduceIte,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_one] <;> congr 1 <;> ring
theorem state_real (y : RealKey Q I) (d s L t z : ℝ) :
    (input T P hA d).state ((↑(s-d),↑L),(form D I).toC y) (L*t) (↑(z/scale T)) =
      values (rates P y.2.1 s L t) z := by
  funext i
  cases i with
  | none =>
    have ht : (scale T:ℂ) ≠ 0 := by exact_mod_cast (scale_pos T).ne'
    simp [Input.state,input,Letters.profiles,Mode.letter,letters,degree,amplitudes,values,value,ht,
      mul_div_cancel₀]
  | some i =>
    simp only [Input.state,input,Letters.profiles,Mode.letter,letters,degree,amplitudes,values,rates,pow_zero,
      mul_one,mul_assoc,profile_value,Complex.ofReal_mul]
    rfl
theorem small_rates {s L t : ℝ} (hs : Margin P s A) (hL : 0 ≤ L) (ht : t ∈ Time) (a : I → ℝ) :
    ‖rates P a s L t‖ ≤ ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs,rates,abs_mul,abs_of_pos (layer_positive ..)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (layer_le_one _ (hs.sign i) hL ht)).trans (norm_le_pi_norm a i)
theorem small_drop (a : I → ℝ) : ‖drop P a‖ ≤ ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  unfold drop
  split
  · simpa only [norm_zero] using norm_nonneg a
  exact norm_le_pi_norm a i
end Hilbert16.Interior.Links.Dual
end
end -- module Hilbert16.Interior.LinkDualValue
section -- module Hilbert16.Transfer.Residue.Filling
noncomputable section
namespace Hilbert16.Transfer.Slow.Taylor
open Set Filter Topology Metric
variable {f : ℂ → ℂ} {r M : ℝ} {z : ℂ}
public def fill (f : ℂ → ℂ) := Function.update f 0 (limUnder (𝓝[≠] (0:ℂ)) f)
lemma fill_eq (hz : z ≠ 0) : fill f z = f z := Function.update_of_ne hz _ _
lemma disc_fill (hr : 0 < r)
    (h : ∀ z, z ≠ 0 → ‖z‖ ≤ r → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ M) : Disc (fill f) r M := by
  have he (z : ℂ) (hz : z ∈ ball 0 r \ {0}) := h z hz.2 (mem_ball_zero_iff.mp hz.1).le
  have ht : DifferentiableOn ℂ (fill f) (ball 0 r) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ hr)
      (fun _ hz => (he _ hz).1.differentiableAt.differentiableWithinAt)
      ⟨M,by rintro _ ⟨z,hz,rfl⟩; exact (he z hz).2⟩
  have ha := ht.analyticAt (ball_mem_nhds 0 hr)
  refine ⟨hr,fun z hz => ?_,fun z hz => ?_⟩
  · by_cases hh : z=0
    · rwa [hh]
    exact (h _ hh hz).1.congr ((eventually_ne_nhds hh).mono fun w hw => (fill_eq hw).symm)
  by_cases hh : z=0
  · subst z
    refine le_of_tendsto (ha.continuousAt.norm.tendsto.mono_left (show 𝓝[≠] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr),self_mem_nhdsWithin] with u hu hu'
    exact (fill_eq hu') ▸ (he u ⟨hu,hu'⟩).2
  rw [fill_eq hh]; exact (h z hh hz).2
lemma Disc.globally (h : Disc f r M) (hz : ‖f z‖ ≤ M) (n : ℕ) :
    ‖f z - expand f n z‖ ≤ 2*M*(4*(‖z‖/r))^n := by
  let t := ‖z‖/r
  have hp := h.nonneg
  have ht : 0 ≤ t := div_nonneg (norm_nonneg _) h.pos.le
  have hi (k) : t^k ≤ (4*t)^k := pow_le_pow_left₀ ht (by linarith) k
  by_cases he : t ≤ 1/2
  · exact (h.truncate he n).trans (mul_le_mul_of_nonneg_left (hi n) (by positivity))
  have hh : 2 ≤ 4*t := by linarith
  change _ ≤ 2*M*(4*t)^n
  induction n with
  | zero => simp only [expand,Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,mul_one]; linarith
  | succ n ih =>
    rw [show expand f (n+1) z = expand f n z + term f n*z^n from Finset.sum_range_succ _ _,sub_add_eq_sub_sub]
    have he' : ‖term f n*z^n‖ ≤ M*(4*t)^n := by
      rw [norm_mul,norm_pow]
      calc
        _ ≤ M/r^n*‖z‖^n := mul_le_mul_of_nonneg_right (h.coefficient n) (by positivity)
        _ = M*t^n := by unfold t; rw [div_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hi n) hp
    refine ((norm_sub_le _ _).trans (add_le_add ih he')).trans ?_
    rw [pow_succ]
    have := mul_nonneg hp (pow_nonneg (by linarith : 0 ≤ 4*t) n)
    linarith [mul_le_mul_of_nonneg_left hh this]
end Hilbert16.Transfer.Slow.Taylor
end
end -- module Hilbert16.Transfer.Residue.Filling
section -- module Hilbert16.Transfer.Residue.Principal
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}
open PowerSeries
public def regular (u : Charge) (c : ℂ) (a : Charge) := u = a ∨ value a c ≠ value u c
public def factor (u : Charge) (c : ℂ) (a : Charge) : PowerSeries ℂ :=
  if u = a then 1 else X * (X + C (value a c-value u c))⁻¹
public def series (u : Charge) (c : ℂ) (l : List Charge) := (l.map (factor u c)).prod
public def part (u : Charge) (n : ℕ) (c : ℂ) (l : List Charge) :=
  if n < l.length then coeff (l.length-(n+1)) (series u c l) else 0
lemma fac (ha : regular u c a) : factor u c a * (X+C (value a c-value u c)) = X := by
  unfold factor
  split
  · rename_i he; simp [he]
  rename_i he
  rw [mul_assoc,PowerSeries.inv_mul_cancel, mul_one]
  simpa using sub_ne_zero.mpr (ha.resolve_left he)
lemma split_fac (ha : regular u c a) (hb : regular u c b) :
    C (value b c-value a c)*series u c (a::b::l) = X*(series u c (a::l)-series u c (b::l)) := by
  rw [show C (value b c-value a c) = (X+C (value b c-value u c))-(X+C (value a c-value u c)) by
    simp only [map_sub]; ring]
  simp only [series,List.map_cons,List.prod_cons]
  linear_combination factor u c a * (l.map (factor u c)).prod * fac hb -
    factor u c b * (l.map (factor u c)).prod * fac ha
lemma perm (h : l.Perm k) (u n c) : part u n c l = part u n c k := by
  simp only [part,h.length_eq,series,(h.map (factor u c)).prod_eq]
theorem delete (ha : regular u c a) (hb : regular u c b) (l : List Charge) (n : ℕ) :
    (value b c-value a c)*part u n c (a::b::l) = part u n c (a::l)-part u n c (b::l) := by
  simp only [part,List.length_cons]
  by_cases h : n < l.length + 1
  · rw [if_pos (Nat.lt_succ_of_lt h),if_pos h,if_pos h,← coeff_C_mul,split_fac ha hb,
      show l.length+1+1-(n+1)=(l.length+1-(n+1))+1 by omega,coeff_succ_X_mul,map_sub]
  by_cases e : n < l.length + 1 + 1
  · rw [if_pos e,if_neg h,if_neg h,← coeff_C_mul,split_fac ha hb,
      show l.length+1+1-(n+1)=0 by omega,coeff_zero_X_mul,sub_zero]
  simp [h,e]
lemma divisible (hu : u ∉ l) : (X:PowerSeries ℂ)^l.length ∣ series u c l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons,not_or] at hu
    rw [List.length_cons,pow_succ']
    exact mul_dvd_mul (show X ∣ factor u c a by simp [factor,hu.1]) (ih hu.2)
lemma absent (hu : u ∉ l) (n c) : part u n c l=0 := by
  unfold part
  split
  · obtain ⟨r,hr⟩ := divisible (c := c) hu
    rw [hr,coeff_X_pow_mul']
    simp [show ¬ l.length ≤ l.length-(n+1) by omega]
  rfl
lemma repeated (u a : Charge) (n m : ℕ) (c : ℂ) :
    part u n c (List.replicate (m+1) a) = if u=a ∧ n=m then 1 else 0 := by
  by_cases h : u=a
  swap
  · simp [h,absent (show u ∉ List.replicate (m+1) a by simp [h])]
  subst a
  have he : series u c (List.replicate (m+1) u) = 1 := by simp [series,factor]
  simp only [part,List.length_replicate,he,coeff_one,true_and]
  split_ifs <;> first | rfl | omega
end Residue
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Principal
section -- module Hilbert16.Transfer.Residue.Cost
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}
variable {A : ℝ}
open Rates (order)
public def Spread (A : ℝ) (c : ℂ) (l : List Charge) :=
  ∀ b k, (b::k).Subperm l → ∃ a ∈ b::k, A*k.length ≤ ‖value a c‖
lemma Spread.mono (h : Spread A c l) (hk : k.Subperm l) : Spread A c k :=
  fun _ _ ht => h _ _ (ht.trans hk)
public structure Cost (A : ℝ) where
  N : ℕ
  bonus : ℝ
  pos : 0 < A
  count : 0 < N
  large : 1 ≤ bonus
namespace Cost
variable (G : Cost A)
public def price (n : ℕ) := margin A * (if n < G.N then G.bonus else 1)
public def norming (n : ℕ) := G.bonus^(min n G.N) * (margin A^n/n.factorial)
public def constant := G.bonus^G.N
lemma one : 1 ≤ G.constant := one_le_pow₀ G.large
lemma base (n) : margin A^n/n.factorial ≤ G.norming n :=
  le_mul_of_one_le_left (div_nonneg (pow_nonneg (margin_pos _).le _) (by positivity)) (one_le_pow₀ G.large)
lemma upper {M : ℝ} (hM : margin A ≤ M) (n) : G.norming n ≤ G.constant*(M^n/n.factorial) := by
  have hA := margin_pos A
  have hp := G.large
  unfold norming constant
  gcongr
  exact min_le_right _ _
lemma positive (n) : 0 < G.norming n := by
  have := margin_pos A
  exact (lt_of_lt_of_le (by positivity) (G.base n))
lemma step (n : ℕ) : G.norming (n+1) = G.norming n * G.price n / ((n:ℝ)+1) := by
  simp only [norming,price,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  split_ifs with h
  · rw [min_eq_left (by omega),min_eq_left h.le,pow_succ,← div_div]
    ring
  rw [min_eq_right (by omega),min_eq_right (by omega),← div_div]
  ring
public def Safe (u : Charge) (c : ℂ) (l : List Charge) :=
  ‖value u c‖ ≤ A*G.N/2 ∧ ∀ b ∈ l, b ≠ u → 2*G.N ≤ ‖value b c-value u c‖ * margin A * G.bonus
variable {G}
lemma Safe.mono (h : G.Safe u c l) (hk : k.Subperm l) : G.Safe u c k :=
  ⟨h.1,fun _ ht => h.2 _ (hk.subset ht)⟩
lemma Safe.ne (h : G.Safe u c l) (hb : b ∈ l) (he : b ≠ u) : value b c ≠ value u c := by
  intro hf
  have ht := h.2 _ hb he
  rw [hf,sub_self,norm_zero,zero_mul,zero_mul] at ht
  linarith [show (0:ℝ) < G.N from Nat.cast_pos.mpr G.count]
lemma Safe.reg (h : G.Safe u c l) (hb : b ∈ l) : regular u c b := by
  by_cases he : b=u
  · exact Or.inl he.symm
  exact Or.inr (h.ne hb he)
public structure Pair (G : Cost A) (u : Charge) (c : ℂ) (l : List Charge) where
  b : Charge
  tail : List Charge
  perm : l.Perm (u::b::tail)
  gap : 2*((tail.length:ℝ)+1) ≤ ‖value b c-value u c‖*G.price tail.length
lemma Safe.pair (h : G.Safe u c l) (hs : Spread A c l) (hu : u ∈ l) (hm : ∃ b ∈ l, b ≠ u) :
    Nonempty (G.Pair u c l) := by
  have hA := G.pos
  by_cases he : order l ≤ G.N
  · obtain ⟨b,hb,hv⟩ := hm
    obtain ⟨k,hk⟩ := separate hu hb hv
    have ht : k.length < G.N := by unfold order at he; rw [hk.length_eq] at he; simp only [List.length_cons] at he; omega
    refine ⟨⟨b,k,hk,?_⟩⟩
    rw [price,if_pos ht,← mul_assoc]
    have hv' : (k.length:ℝ)+1 ≤ G.N := by exact_mod_cast ht
    linarith [h.2 _ hb hv]
  have hn := Nat.lt_of_not_ge he
  obtain ⟨a,v,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hu)
  obtain ⟨b,hb,hv⟩ := hs _ _ (.refl _)
  change G.N < v.length at hn
  have ht : A*G.N < A*v.length := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hn) hA
  have hg : A*v.length/2 < ‖value b c-value u c‖ := by
    linarith [h.1,norm_sub_norm_le (value b c) (value u c)]
  have he : b ≠ u := by rintro rfl; simp only [sub_self,norm_zero] at hg; exact hg.not_ge (by positivity)
  obtain ⟨k,hk⟩ := separate hu hb he
  have hi : v.length=k.length+1 := by simpa using hk.length_eq
  refine ⟨⟨b,k,hk,?_⟩⟩
  rw [price,if_neg (by omega),mul_one]
  calc
    _ = A*v.length/2*(4/A) := by rw [hi,Nat.cast_add,Nat.cast_one]; field_simp; ring
    _ ≤ ‖value b c-value u c‖*margin A := mul_le_mul hg.le (le_max_right _ _) (by positivity) (norm_nonneg _)
end Cost
end Residue
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Cost
section -- module Hilbert16.Transfer.Residue.Project
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}
variable {A : ℝ} {G : Cost A}
open Rates (order)
namespace Cost.Pair
variable (p : G.Pair u c l)
lemma left : (u::p.tail).Subperm l :=
  (List.Sublist.cons_cons _ (List.sublist_cons_self _ _)).subperm.trans p.perm.symm.subperm
lemma right : (p.b::p.tail).Subperm l := List.subperm_cons_self.trans p.perm.symm.subperm
lemma short (a : Charge) : (a::p.tail).length < l.length := by
  rw [p.perm.length_eq]; simp
public def den (d : ℂ) := value p.b d-value u d
lemma nonzero : p.den c ≠ 0 := by
  intro he
  have ht := p.gap
  change 2*((p.tail.length:ℝ)+1) ≤ ‖p.den c‖*_ at ht
  rw [he,norm_zero,zero_mul] at ht
  linarith [Nat.cast_nonneg (α := ℝ) p.tail.length]
lemma bound {f : List Charge → ℂ} {C : ℝ}
    (ha : ‖f (u::p.tail)‖ ≤ C*G.norming p.tail.length)
    (hb : ‖f (p.b::p.tail)‖ ≤ C*G.norming p.tail.length)
    (he : p.den c*f l = f (u::p.tail)-f (p.b::p.tail)) :
    ‖f l‖ ≤ C*G.norming (order l) := by
  have ht : ‖p.den c‖ * ‖f l‖ ≤ 2*(C*G.norming p.tail.length) := by
    rw [← norm_mul,he,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add ha hb)
  have hv := p.gap
  change 2*((p.tail.length:ℝ)+1) ≤ ‖p.den c‖*_ at hv
  have hp : 0 ≤ G.price p.tail.length := by
    unfold price
    have := margin_pos A
    have := G.large
    split_ifs <;> positivity
  rw [show order l = p.tail.length+1 by unfold order; rw [p.perm.length_eq]; rfl,
    G.step,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ht hp,mul_le_mul_of_nonneg_right hv (norm_nonneg (f l))]
lemma proj {d : ℂ} (h : p.den d ≠ 0) :
    p.den d * part u n d l = part u n d (u::p.tail)-part u n d (p.b::p.tail) := by
  rw [Residue.perm p.perm]
  exact Residue.delete (Or.inl rfl) (Or.inr (sub_ne_zero.mp h)) _ _
lemma analytic (ha : AnalyticAt ℂ (fun d => part u n d (u::p.tail)) c)
    (hb : AnalyticAt ℂ (fun d => part u n d (p.b::p.tail)) c) : AnalyticAt ℂ (fun d => part u n d l) c := by
  have hd : AnalyticAt ℂ p.den c := (analytic_value p.b _).sub (analytic_value u _)
  refine ((ha.sub hb).div hd p.nonzero).congr ?_
  filter_upwards [hd.continuousAt.eventually_ne p.nonzero] with d he
  exact (div_eq_iff he).mpr ((p.proj he).symm.trans (mul_comm _ _))
end Cost.Pair
lemma copies (hu : u ∈ l) (hm : ¬ ∃ b ∈ l, b ≠ u) : ∃ m, l = List.replicate (m+1) u := by
  have ht := List.length_pos_of_ne_nil (List.ne_nil_of_mem hu)
  refine ⟨l.length-1,?_⟩
  rw [Nat.sub_add_cancel ht]
  exact List.eq_replicate_length.mpr (by push Not at hm; exact hm)
public def Cost.Enough (G : Cost A) (u : Charge) (c : ℂ) (l : List Charge) :=
  ∀ k, k.Subperm l → u ∈ k → (∃ b ∈ k, b ≠ u) → Nonempty (G.Pair u c k)
lemma Cost.Enough.mono (h : G.Enough u c l) (hk : k.Subperm l) : G.Enough u c k :=
  fun _ ht => h _ (ht.trans hk)
theorem Cost.Enough.project (h : G.Enough u c l) (n : ℕ) :
    AnalyticAt ℂ (fun c => part u n c l) c ∧ ‖part u n c l‖ ≤ n.factorial*G.norming (order l) := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    have hp := G.positive (order l)
    by_cases hi : u ∈ l
    swap
    · simp only [absent hi,norm_zero]
      exact ⟨analyticAt_const,by positivity⟩
    by_cases hm : ∃ b ∈ l, b ≠ u
    · let p := (h l (.refl _) hi hm).some
      obtain ⟨ha,ha'⟩ := ih _ (p.short _) (h.mono p.left)
      obtain ⟨hb,hb'⟩ := ih _ (p.short _) (h.mono p.right)
      exact ⟨p.analytic ha hb,p.bound ha' hb' (p.proj p.nonzero)⟩
    obtain ⟨m,rfl⟩ := copies hi hm
    simp only [Residue.repeated,true_and]
    refine ⟨analyticAt_const,?_⟩
    split_ifs with he
    · subst m
      simp only [norm_one,order,List.length_replicate,Nat.add_sub_cancel]
      have ht : 0 < (n.factorial:ℝ) := by positivity
      have hb := mul_le_mul_of_nonneg_left (G.base n) ht.le
      rw [mul_div_cancel₀ _ ht.ne'] at hb
      exact (one_le_pow₀ (margin_ge A)).trans hb
    rw [norm_zero]; positivity
theorem Cost.project (h : G.Safe u c l) (hv : Spread A c l) (n : ℕ) :
    AnalyticAt ℂ (fun c => part u n c l) c ∧ ‖part u n c l‖ ≤ n.factorial*G.norming (order l) :=
  Cost.Enough.project (fun _ hk => (h.mono hk).pair (hv.mono hk)) n
end Residue
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Project
section -- module Hilbert16.Transfer.Residue.Error
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}
variable {A : ℝ} {G : Cost A}
open Rates (order)
public abbrev Node := Charge × ℕ
public def basis (s : Node) := List.replicate (s.2+1) s.1
public def term (c z : ℂ) (l : List Charge) (s : Node) := part s.1 s.2 c l * kernel (basis s) (c,z)
public def error (S : Finset Node) (c z : ℂ) (l : List Charge) := kernel l (c,z) - ∑ s ∈ S, term c z l s
variable {S : Finset Node} {T d : ℝ}
lemma completed (s : Node) (hs : s ∈ S) : error S c z (basis s) = 0 := by
  unfold error
  rw [Finset.sum_eq_single_of_mem s hs]
  · simp [term,basis,Residue.repeated]
  intro v _ hv
  rw [term,basis,Residue.repeated,if_neg (by rintro ⟨h,h'⟩; exact hv (Prod.ext h h')),zero_mul]
lemma omitted (s : Node) (hs : s ∉ S) : error S c z (basis s) = kernel (basis s) (c,z) := by
  unfold error
  rw [Finset.sum_eq_zero,sub_zero]
  intro v hv
  rw [term,basis,Residue.repeated,if_neg (by rintro ⟨h,h'⟩; exact hs (Prod.ext h h' ▸ hv)),zero_mul]
public structure Select (G : Cost A) (S : Finset Node) (c z : ℂ) (d : ℝ) (l : List Charge) : Prop where
  safe : ∀ s ∈ S, G.Safe s.1 c l
  all : ∀ s, (basis s).Subperm l → total s.1 c z < d → s ∈ S
lemma Select.mono (h : Select G S c z d l) (hk : k.Subperm l) : Select G S c z d k :=
  ⟨fun _ hv => (h.safe _ hv).mono hk,fun _ hv => h.all _ (hv.trans hk)⟩
lemma Cost.Pair.remove (p : G.Pair u c l) (h : Select G S c z d l) :
    p.den c*error S c z l = error S c z (u::p.tail) - error S c z (p.b::p.tail) := by
  have hk : p.den c*kernel l (c,z) = kernel (u::p.tail) (c,z)-kernel (p.b::p.tail) (c,z) := by
    rw [Cluster.perm p.perm]
    exact Cluster.delete _ _ _ _ _
  have he : p.den c*(∑ s ∈ S, term c z l s) =
      (∑ s ∈ S, term c z (u::p.tail) s) - (∑ s ∈ S, term c z (p.b::p.tail) s) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hv := h.safe s hs
    have ha := hv.reg (p.left.subset List.mem_cons_self)
    have hb := hv.reg (p.right.subset List.mem_cons_self)
    rw [term,Residue.perm p.perm,← mul_assoc,Cost.Pair.den,Residue.delete ha hb,sub_mul]
    rfl
  unfold error
  rw [mul_sub,hk,he]
  ring
lemma bound_kernel (G : Cost A) (h : Cone c z A T l) (hd : ∀ a ∈ l, d ≤ total a c z) :
    ‖kernel l (c,z)‖ ≤ Real.exp (-d/2)*G.norming (order l) := by
  cases l with
  | nil => rw [kernel,Pi.zero_apply,norm_zero]; exact mul_nonneg (Real.exp_pos _).le (G.positive _).le
  | cons a l =>
    have ht := h.factorial hd
    rw [mul_div_assoc] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (G.base _) (Real.exp_pos _).le)
theorem Select.error_bound (h : Select G S c z d l) (ht : Cone c z A T l) :
    ‖error S c z l‖ ≤ Real.exp (-d/2)*G.norming (order l) := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    by_cases hm : ∃ s ∈ S, s.1 ∈ l
    swap
    · unfold error
      rw [Finset.sum_eq_zero,sub_zero]
      · refine bound_kernel G ht fun a ha => le_of_not_gt fun he => ?_
        exact hm ⟨(a,0),h.all (a,0) (List.singleton_sublist.mpr ha).subperm he,ha⟩
      intro s hs
      rw [term,absent (fun h => hm ⟨s,hs,h⟩),zero_mul]
    obtain ⟨s,hs,ha⟩ := hm
    by_cases hm : ∃ b ∈ l, b ≠ s.1
    · let p := ((h.safe _ hs).pair ht.spread ha hm).some
      exact p.bound (ih _ (p.short _) (h.mono p.left) (ht.restrict p.left))
        (ih _ (p.short _) (h.mono p.right) (ht.restrict p.right)) (p.remove h)
    obtain ⟨m,he⟩ := copies ha hm
    change l=basis (s.1,m) at he
    subst l
    by_cases hi : (s.1,m) ∈ S
    · rw [completed _ hi,norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (G.positive _).le
    rw [omitted _ hi]
    refine bound_kernel G ht fun a ha => ?_
    have he : a=s.1 := List.eq_of_mem_replicate ha
    rw [he]
    exact le_of_not_gt fun he => hi (h.all _ (.refl _) he)
end Residue
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Error
section -- module Hilbert16.Transfer.Residue.Family
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}
public def poleTerm (s : Node) (w : List I) (u : ℂ × Y) := F.amp w u.2 * part s.1 s.2 u.1 (L.costs w)
public def pole (s : Node) (u : ℂ × Y) := ∑' w, F.poleTerm s w u
public def keep (S : Finset Node) (x : (ℂ × ℂ) × Y) :=
  ∑ s ∈ S, F.pole s (x.1.1,x.2)*kernel (basis s) x.1
public def Protected (G : Cost F.A) (a : Charge) (c : ℂ) := ∀ w : List I,
  G.Safe a c (L.costs w) ∧ Spread F.A c (L.costs w)
lemma scale (G : Cost F.A) (hy : y ∈ J) (w : List I) {C : ℝ} (hC : 0 ≤ C) {v : ℂ}
    (hv : ‖v‖ ≤ C*G.norming (Rates.order (L.costs w))) :
    ‖F.amp w y * v‖ ≤ (C*G.constant)*F.B.weightOf w := by
  have he : Rates.order (L.costs w) = w.length := by simp [Rates.order,Letters.costs]
  have hp := G.one
  rw [he] at hv
  rw [norm_mul]
  calc
    _ ≤ ‖F.amp w y‖*(C*(G.constant*(F.M^w.length/w.length.factorial))) :=
      mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left (G.upper F.B.large _) hC)) (norm_nonneg _)
    _ = (C*G.constant)*(‖F.amp w y‖*(F.M^w.length/w.length.factorial)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (F.amp_bound hy w) (by positivity)
lemma cone_term {T : ℝ} (hy : y ∈ J) (w : List I) (ht : Cone c z F.A T (L.costs w)) :
    ‖F.amp w y*kernel (L.costs w) (c,z)‖ ≤ F.B.weightOf w := by
  have he := ht.factorial (d := 0) (fun a ha => (mul_nonneg ht.axis (norm_nonneg _)).trans (ht.angle a ha))
  have hi : ‖kernel (L.costs w) (c,z)‖ ≤ margin F.A ^ w.length / w.length.factorial := by
    simpa [Letters.costs] using he
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (hi.trans ?_) (norm_nonneg _)).trans (F.amp_bound hy w)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (margin_pos _).le F.B.large _) (by positivity)
theorem cone_analytic {D : Set (ℂ × ℂ)} (ho : IsOpen D)
    (hc : ∀ x ∈ D, ∃ T, ∀ w, Cone x.1 x.2 F.A T (L.costs w)) :
    AnalyticOnNhd ℂ F.endpt (D ×ˢ J) := by
  have eq : F.endpt = fun x => ∑' w, F.amp w x.2*kernel (L.costs w) x.1 := funext F.eq_sum
  rw [eq]
  refine AnalyticSeries.on_open (ho.prod F.openJ) F.B.summable
    (fun w x hx => ((F.amp_hol hx.2 w).comp analyticAt_snd).mul ((entire _ _).comp analyticAt_fst)) ?_
  intro w x hx
  obtain ⟨_,ht⟩ := hc _ hx.1
  exact F.cone_term hx.2 w (ht w)
variable {F} {G : Cost F.A} {S : Finset Node}
lemma Protected.term (h : F.Protected G s.1 c) (hy : y ∈ J) (w : List I) :
    AnalyticAt ℂ (F.poleTerm s w) (c,y) ∧
      ‖F.poleTerm s w (c,y)‖ ≤ (s.2.factorial*G.constant)*F.B.weightOf w := by
  obtain ⟨ha,he⟩ := Cost.project (h w).1 (h w).2 s.2
  exact ⟨((F.amp_hol hy w).comp_of_eq (x := (c,y)) analyticAt_snd rfl).mul (ha.comp_of_eq analyticAt_fst rfl),
    F.scale G hy w (by positivity) he⟩
theorem Protected.sums (h : F.Protected G s.1 c) (hy : y ∈ J) :
    HasSum (fun w => F.poleTerm s w (c,y)) (F.pole s (c,y)) :=
  ((F.B.summable.mul_left _).of_norm_bounded fun w => (h.term hy w).2).hasSum
theorem Protected.bound (h : F.Protected G s.1 c) (hy : y ∈ J) :
    ‖F.pole s (c,y)‖ ≤ s.2.factorial*G.constant*∑' w,F.B.weightOf w :=
  (h.sums hy).norm_le_of_bounded (F.B.summable.hasSum.mul_left _) fun w => (h.term hy w).2
theorem analytic_pole (h : ∀ᶠ u in 𝓝 c, F.Protected G s.1 u) (hy : y ∈ J) :
    AnalyticAt ℂ (F.pole s) (c,y) := by
  obtain ⟨D,hD,ho,hc⟩ := mem_nhds_iff.mp h
  have ha : AnalyticOnNhd ℂ (F.pole s) (D ×ˢ J) := AnalyticSeries.on_open (ho.prod F.openJ)
    (F.B.summable.mul_left (s.2.factorial*G.constant))
    (fun w _ hp => ((hD hp.1).term hp.2 w).1) (fun w _ hp => ((hD hp.1).term hp.2 w).2)
  exact ha _ ⟨hc,hy⟩
theorem residue_estimate {d T : ℝ} (hy : y ∈ J) (ht : ∀ w, Cone c z F.A T (L.costs w))
    (h : ∀ w, Select G S c z d (L.costs w)) : ‖F.endpt ((c,z),y)-F.keep S ((c,z),y)‖ ≤
      (G.constant*∑' w,F.B.weightOf w)*Real.exp (-d/2) := by
  have he := (F.B.summable.of_norm_bounded fun w => F.cone_term hy w (ht w)).hasSum
  rw [← F.eq_sum ((c,z),y)] at he
  have hp (s) (hs : s ∈ S) : F.Protected G s.1 c := fun w => ⟨(h w).safe _ hs,(ht w).spread⟩
  have ha : HasSum (fun w => ∑ s ∈ S, F.poleTerm s w (c,y)*kernel (basis s) (c,z)) (F.keep S ((c,z),y)) :=
    hasSum_sum (fun s hs => ((hp _ hs).sums hy).mul_right (kernel (basis s) (c,z)))
  have hh : HasSum (fun w => F.amp w y * error S c z (L.costs w)) (F.endpt ((c,z),y)-F.keep S ((c,z),y)) := by
    simpa only [error,mul_sub,Finset.mul_sum,poleTerm,Residue.term,mul_assoc] using he.sub ha
  have hu (w) := F.scale G hy w (Real.exp_pos _).le ((h w).error_bound (ht w))
  exact (hh.norm_le_of_bounded (F.B.summable.hasSum.mul_left _) hu).trans_eq (by ring)
end Family
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Family
section -- module Hilbert16.Transfer.Residue.Grid
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}
public structure Grid where
  ω : ℝ
  K : ℝ
  pos : 0 < ω
  one : 1 ≤ K
namespace Grid
variable (R : Grid)
public def shift (a : Charge) := a.2 + R.K*a.1
public def charge (i j : ℕ) : Charge := (R.ω*i,R.ω*j - R.K*(R.ω*i))
@[simp] lemma shift_charge (i j) : R.shift (R.charge i j) = R.ω*j := by simp [shift,charge]
public def S : AddSubmonoid Charge where
  carrier := {a | ∃ i j, a=R.charge i j}
  zero_mem' := ⟨0,0,by ext <;> simp [charge]⟩
  add_mem' := by
    rintro _ _ ⟨i,j,rfl⟩ ⟨k,m,rfl⟩
    exact ⟨i+k,j+m,by ext <;> simp [charge] <;> ring⟩
lemma kpos : 0 < R.K := zero_lt_one.trans_le R.one
lemma positive (ha : a ∈ R.S) : 0 ≤ a.1 ∧ 0 ≤ R.shift a := by
  obtain ⟨i,j,rfl⟩ := ha
  rw [shift_charge]
  exact ⟨mul_nonneg R.pos.le (Nat.cast_nonneg _),mul_nonneg R.pos.le (Nat.cast_nonneg _)⟩
lemma finite (H B : ℝ) : {a ∈ R.S | a.1 ≤ H ∧ R.shift a ≤ B}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (H/R.ω)
  obtain ⟨M,hM⟩ := exists_nat_gt (B/R.ω)
  refine ((finite_Iio N).image2 R.charge (finite_Iio M)).subset ?_
  rintro _ ⟨⟨i,j,rfl⟩,hi,hj⟩
  change R.ω*i ≤ H at hi
  rw [R.shift_charge] at hj
  exact ⟨i,Nat.cast_lt.mp (((le_div_iff₀ R.pos).mpr (by rwa [mul_comm])).trans_lt hN),
    j,Nat.cast_lt.mp (((le_div_iff₀ R.pos).mpr (by rwa [mul_comm])).trans_lt hM),rfl⟩
lemma discrete {i j : ℕ} (h : i ≠ j) : R.ω ≤ |R.ω*i-R.ω*j| := by
  rw [← mul_sub,abs_mul,abs_of_pos R.pos]
  apply le_mul_of_one_le_right R.pos.le
  rcases lt_or_gt_of_ne h with h|h
  · have hi : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith [neg_le_abs ((i:ℝ)-j)]
  have hi : (j:ℝ)+1 ≤ i := by exact_mod_cast h
  linarith [le_abs_self ((i:ℝ)-j)]
lemma distance (ha : a ∈ R.S) (hb : b ∈ R.S) (hne : a ≠ b) :
    R.ω ≤ |a.1-b.1| ∨ (a.1=b.1 ∧ R.ω ≤ |a.2-b.2|) := by
  obtain ⟨i,j,rfl⟩ := ha
  obtain ⟨s,t,rfl⟩ := hb
  by_cases he : i=s
  · subst s
    have ht : j ≠ t := by rintro rfl; exact hne rfl
    exact Or.inr ⟨rfl,by simpa [charge] using R.discrete ht⟩
  exact Or.inl (R.discrete he)
lemma across (a b : Charge) (c : ℂ) :
    |a.1-b.1| * |c.im| ≤ ‖value a c-value b c‖*‖c‖ := by
  have ht := Complex.abs_im_le_norm ((starRingEnd ℂ (value a c-value b c))*c)
  rw [norm_mul,Complex.norm_conj] at ht
  refine le_trans ?_ ht
  rw [← abs_mul]
  apply le_of_eq
  congr 1
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,
    value,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re]
  ring
lemma gap (ha : a ∈ R.S) (hb : b ∈ R.S) (hne : a ≠ b) (hc : ‖c‖ ≤ 1) :
    R.ω*|c.im| ≤ ‖value a c-value b c‖ := by
  rcases R.distance ha hb hne with h|⟨he,h⟩
  · exact ((mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (across a b c)).trans
      (mul_le_of_le_one_right (norm_nonneg _) hc)
  rw [← value_sub,value,Prod.fst_sub,Prod.snd_sub,he,sub_self,Complex.ofReal_zero,zero_add,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul h (Complex.abs_im_le_norm c) (abs_nonneg _) (abs_nonneg _)
end Grid
end Residue
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Grid
section -- module Hilbert16.Transfer.Residue.Zone
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}
namespace Grid
variable {A T : ℝ} (R : Grid)
public def Good (c : ℂ) := R.K*‖c‖ < 1/8 ∧ -‖c‖/8 < c.re
public def Zone (A T : ℝ) (c z : ℂ) := R.Good c ∧ 0 < T ∧ 4*T < z.re ∧
  T*‖c‖ < (c*z).re ∧ R.K*(c*z).re < z.re/4 ∧ ‖z‖ < Real.exp (T*A/4)
lemma open_good : IsOpen {c | R.Good c} :=
  (isOpen_lt (continuous_const.mul continuous_norm) continuous_const).inter
    (isOpen_lt (continuous_norm.neg.div_const _) Complex.continuous_re)
lemma open_zone (A T : ℝ) : IsOpen {w : ℂ × ℂ | R.Zone A T w.1 w.2} := by
  have hr : Continuous (fun w : ℂ × ℂ => w.2.re) := Complex.continuous_re.comp continuous_snd
  have hs : Continuous (fun w : ℂ × ℂ => (w.1*w.2).re) :=
    Complex.continuous_re.comp (continuous_fst.mul continuous_snd)
  exact (R.open_good.preimage continuous_fst).inter ((show IsOpen {_w : ℂ × ℂ | 0 < T} from isOpen_const).inter
    ((isOpen_lt continuous_const hr).inter ((isOpen_lt (continuous_const.mul continuous_fst.norm) hs).inter
      ((isOpen_lt (continuous_const.mul hs) (hr.div_const _)).inter (isOpen_lt continuous_snd.norm continuous_const)))))
lemma re (a : Charge) (c z : ℂ) :
    total a c z = a.1*(z.re-R.K*(c*z).re)+R.shift a*(c*z).re := by
  rw [total,value,add_mul,mul_assoc,Complex.add_re,Complex.mul_re,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,shift]
  ring
variable {R}
lemma Good.one (h : R.Good c) : ‖c‖ ≤ 1 := by
  linarith [h.1,mul_le_mul_of_nonneg_right R.one (norm_nonneg c)]
lemma Good.shape (h : R.Good c) (ha : a ∈ R.S) :
    a.1/2 ≤ ‖value a c‖ ∧ ‖value a c‖ ≤ 2*a.1+R.shift a * ‖c‖ := by
  obtain ⟨hp,hq⟩ := R.positive ha
  let X := (a.1:ℂ)
  let Y := (R.shift a:ℂ)*c
  have hx : ‖X‖ = a.1 := by simp [X,abs_of_nonneg hp]
  have hy : ‖Y‖ = R.shift a * ‖c‖ := by simp [Y,abs_of_nonneg hq]
  have hv : ‖X+Y-value a c‖ ≤ a.1/8 := by
    rw [show X+Y-value a c = X*(R.K:ℂ)*c by simp only [X,Y,shift,value,Complex.ofReal_add,Complex.ofReal_mul]; ring,
      norm_mul,norm_mul,hx,Complex.norm_real,Real.norm_of_nonneg R.kpos.le]
    linarith only [mul_le_mul_of_nonneg_left h.1.le hp]
  have ht : a.1 - R.shift a*‖c‖/8 ≤ ‖X+Y‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm (X+Y)))
    simp only [X,Y,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    linarith only [mul_le_mul_of_nonneg_left h.2.le hq]
  have hh := norm_sub_norm_le Y (-X)
  rw [sub_neg_eq_add,add_comm Y X,norm_neg,hy,hx] at hh
  have hi := norm_sub_norm_le (X+Y) (value a c)
  have hj := norm_sub_norm_le (value a c) (X+Y)
  rw [norm_sub_rev] at hj
  constructor <;> linarith [norm_add_le X Y]
variable {L : Letters I}
lemma Good.spread (h : R.Good c) (hs : L.Generators R.S) (hp : L.Positive (height 0) (2*A)) (w : List I) :
    Spread A c (L.costs w) := by
  intro a k hk
  obtain ⟨u,hu,he⟩ := hp.spread w a k hk
  change 2*A*k.length ≤ (value u 0).re at he
  simp only [value,mul_zero,add_zero,Complex.ofReal_re] at he
  exact ⟨u,hu,by linarith [(h.shape (hs.costs w _ (hk.subset hu))).1]⟩
variable (h : R.Zone A T c z)
include h
lemma Zone.first : 0 < z.re := by linarith [h.2.1,h.2.2.1]
lemma Zone.second : 0 < (c*z).re := (mul_nonneg h.2.1.le (norm_nonneg _)).trans_lt h.2.2.2.1
lemma Zone.lower (ha : a ∈ R.S) : a.1*z.re/2 + R.shift a*(c*z).re ≤ total a c z := by
  rw [R.re]
  have hi := mul_le_mul_of_nonneg_left (show z.re/2 ≤ z.re-R.K*(c*z).re by linarith [h.first,h.2.2.2.2.1])
    (R.positive ha).1
  linarith
lemma Zone.angle (ha : a ∈ R.S) : T*‖value a c‖ ≤ total a c z := by
  obtain ⟨hp,hq⟩ := R.positive ha
  linarith [h.lower ha,mul_le_mul_of_nonneg_left (h.1.shape ha).2 h.2.1.le,
    mul_le_mul_of_nonneg_left h.2.2.2.1.le hq,mul_le_mul_of_nonneg_left h.2.2.1.le hp]
theorem Zone.cone (hA : 0 < A) (hs : L.Generators R.S) (hp : L.Positive (height 0) (2*A)) (w : List I) :
    Cone c z A T (L.costs w) :=
  ⟨hA,h.2.1.le,h.2.2.2.2.2.le.trans (le_mul_of_one_le_left (Real.exp_pos _).le (margin_ge _)),
    fun _ hu => h.angle (hs.costs _ _ hu),h.1.spread hs hp w⟩
end Grid
end Residue
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Zone
section -- module Hilbert16.Transfer.Residue.Select
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}
namespace Grid
variable {A T : ℝ} (R : Grid)
variable {H B : ℝ}
public def nodes (A H B : ℝ) := {s : Node | s.1 ∈ R.S ∧ s.1.1 ≤ H ∧ R.shift s.1 ≤ B ∧ 2*A*s.2 ≤ s.1.1}
lemma finite_nodes (hA : 0 < A) (H B : ℝ) : (R.nodes A H B).Finite := by
  obtain ⟨m,hm⟩ := exists_nat_gt (H/(2*A))
  refine ((R.finite H B).prod (finite_Iio m)).subset ?_
  rintro ⟨a,n⟩ ⟨ha,hb,hc,hd⟩
  have ht : (n:ℝ) ≤ H/(2*A) := (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hd.trans hb)
  exact ⟨⟨ha,hb,hc⟩,Nat.cast_lt.mp (ht.trans_lt hm)⟩
public def cut (hA : 0 < A) (H B : ℝ) := (R.finite_nodes hA H B).toFinset
@[simp] lemma mem_cut (hA : 0 < A) (H B s) : s ∈ R.cut hA H B ↔ s ∈ R.nodes A H B :=
  Set.Finite.mem_toFinset _
public def cost (hA : 0 < A) (n : ℕ) (δ : ℝ) : Cost A where
  N := n+1
  bonus := max 1 (2*(n+1)/(R.ω*δ))
  pos := hA
  count := Nat.succ_pos _
  large := le_max_left _ _
lemma distance_cost (hA : 0 < A) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hc : R.Good c)
    (hv : δ ≤ |c.im|) (ha : a ∈ R.S) (hb : b ∈ R.S) (hne : a ≠ b) :
    2*(R.cost hA n δ).N ≤ ‖value a c-value b c‖ * margin A * (R.cost hA n δ).bonus := by
  have hp := mul_pos R.pos hδ
  have hg := (mul_le_mul_of_nonneg_left hv R.pos.le).trans (R.gap ha hb hne hc.one)
  have he := (div_le_iff₀ hp).mp (le_max_right 1 (2*((n:ℝ)+1)/(R.ω*δ)))
  change 2*((n+1:ℕ):ℝ) ≤ _
  rw [Nat.cast_add,Nat.cast_one]
  refine he.trans ?_
  rw [mul_comm (max _ _)]
  exact mul_le_mul_of_nonneg_right (hg.trans (le_mul_of_one_le_right (norm_nonneg _) (margin_ge A)))
    (zero_le_one.trans (le_max_left _ _))
variable {R} {L : Letters I}
lemma multiplicity (hp : L.Positive (height 0) (2*A)) {w : List I} {s : Node}
    (hs : (basis s).Subperm (L.costs w)) : 2*A*s.2 ≤ s.1.1 := by
  rw [basis,List.replicate_succ] at hs
  obtain ⟨a,ha,ht⟩ := hp.spread w _ _ hs
  have he : a = s.1 := List.eq_of_mem_replicate (n := s.2+1) (by simpa only [List.replicate_succ] using ha)
  change _ ≤ (value a 0).re at ht
  simpa [value,he] using ht
lemma Good.safe (hc : R.Good c) (hA : 0 < A) {δ : ℝ} (hδ : 0 < δ) (hv : δ ≤ |c.im|)
    (ha : a ∈ R.S) (hu : ‖value a c‖ ≤ A*(n+1)/2) (hl : ∀ b ∈ l, b ∈ R.S) :
    (R.cost hA n δ).Safe a c l := by
  exact ⟨by simpa [cost] using hu,fun b hb he => R.distance_cost hA n hδ hc hv (hl _ hb) ha he⟩
theorem Zone.select (hz : R.Zone A T c z) (hA : 0 < A) {δ : ℝ} (hδ : 0 < δ) (hv : δ ≤ |c.im|)
    (hn : 2*H+1 ≤ A*(n+1)/2) (hb : B*‖c‖ ≤ 1) (he : H*z.re/2 ≤ B*(c*z).re)
    (hs : L.Generators R.S) (hp : L.Positive (height 0) (2*A)) (w : List I) :
    Select (R.cost hA n δ) (R.cut hA H B) c z (H*z.re/2) (L.costs w) := by
  constructor
  · intro s ht
    obtain ⟨h₀,h₁,h₂,_⟩ := (R.mem_cut _ _ _ _).mp ht
    refine hz.1.safe hA hδ hv h₀ ?_ (hs.costs w)
    linarith [(hz.1.shape h₀).2,mul_le_mul_of_nonneg_right h₂ (norm_nonneg c)]
  intro s ht hd
  have ha := hs.costs w s.1 (ht.subset (by simp [basis]))
  have hm := hz.lower ha
  obtain ⟨hi,hj⟩ := R.positive ha
  refine (R.mem_cut _ _ _ _).mpr ⟨ha,?_,?_,multiplicity hp ht⟩
  · apply le_of_mul_le_mul_right _ hz.first
    linarith [mul_nonneg hj hz.second.le]
  apply le_of_mul_le_mul_right _ hz.second
  linarith [mul_nonneg hi hz.first.le]
end Grid
end Residue
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Select
section -- module Hilbert16.Transfer.Residue.Model
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}
public structure Small (R : Grid) : Prop where
  rates : L.Generators R.S
  fast : L.Positive (height 0) (2*F.A)
namespace Small
variable {F} {R : Grid} (h : F.Small R) {T H B δ : ℝ} {n : ℕ}
include h
lemma endpoint (hz : R.Zone F.A T c z) (hy : y ∈ J) :
    AnalyticAt ℂ F.endpt ((c,z),y) ∧ ‖F.endpt ((c,z),y)‖ ≤ ∑' w, F.B.weightOf w := by
  have hf := F.cone_analytic (R.open_zone F.A T) (fun _ ht => ⟨T,ht.cone F.B.pos h.rates h.fast⟩)
  have ha := fun w => F.cone_term hy w (hz.cone F.B.pos h.rates h.fast w)
  refine ⟨hf _ ⟨hz,hy⟩,?_⟩
  rw [F.eq_sum]
  exact (F.B.summable.of_norm_bounded ha).hasSum.norm_le_of_bounded F.B.summable.hasSum ha
lemma protect (hc : R.Good c) (hδ : 0 < δ) (hv : δ ≤ |c.im|) (ha : a ∈ R.S)
    (he : ‖value a c‖ ≤ F.A*(n+1)/2) : F.Protected (R.cost F.B.pos n δ) a c :=
  fun w => ⟨hc.safe F.B.pos hδ hv ha he (h.rates.costs w),hc.spread h.rates h.fast w⟩
theorem analytic (hc : R.Good c) (hv : c.im ≠ 0) (ha : s.1 ∈ R.S) (hy : y ∈ J) :
    AnalyticAt ℂ (F.pole s) (c,y) := by
  let δ := |c.im|/2
  have hd : 0 < δ := half_pos (abs_pos.mpr hv)
  have ht := F.B.pos
  obtain ⟨n,hn⟩ := exists_nat_gt (2*‖value s.1 c‖/F.A)
  rw [div_lt_iff₀ ht] at hn
  have he : ‖value s.1 c‖ < F.A*(n+1)/2 := by linarith
  refine analytic_pole (G := R.cost ht n δ) ?_ hy
  filter_upwards [R.open_good.eventually_mem hc,
    continuousAt_const.eventually_lt Complex.continuous_im.continuousAt.abs (half_lt_self (abs_pos.mpr hv)),
    (analytic_value s.1 c).continuousAt.norm.eventually_lt continuousAt_const he] with u hu hi hu'
  exact h.protect hu hd hi.le ha hu'.le
theorem estimate (hz : R.Zone F.A T c z) (hy : y ∈ J) (hδ : 0 < δ) (hv : δ ≤ |c.im|)
    (hn : 2*H+1 ≤ F.A*(n+1)/2) (hb : B*‖c‖ ≤ 1) (he : H*z.re/2 ≤ B*(c*z).re) :
    ‖F.endpt ((c,z),y) - F.keep (R.cut F.B.pos H B) ((c,z),y)‖ ≤
      ((R.cost F.B.pos n δ).constant*∑' w,F.B.weightOf w)*Real.exp (-H*z.re/4) := by
  have hn' := hz.select F.B.pos hδ hv hn hb he h.rates h.fast
  convert residue_estimate hy (hz.cone F.B.pos h.rates h.fast) hn' using 2
  congr 1
  ring
end Small
end Family
lemma Input.small [Fintype I] {Q : Set I} {p : Y} {f : Y × (I → ℂ) → ℂ}
    (H : Input L Q p f) {R : Residue.Grid} (hg : L.Generators R.S) (hp : L.Fast Q (height 0) (2*H.A)) :
    H.family.Small R := ⟨hg.raise _ _,hp.raise _ _⟩
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Model
section -- module Hilbert16.Transfer.Residue.Origin
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}
variable {A : ℝ} {G : Cost A}
open Rates (order)
public def free (hA : 0 < A) : Cost A := ⟨1,1,hA,Nat.zero_lt_succ _,le_rfl⟩
@[simp] lemma free_constant (hA : 0 < A) : (free hA).constant = 1 := by simp [Cost.constant,free]
lemma Spread.origin (h : Spread A c l) (hA : 0 < A) (h₀ : 0 ∈ l) : (free hA).Safe 0 c l := by
  refine ⟨by simp [free]; positivity,fun b hb hne => ?_⟩
  obtain ⟨k,hk⟩ := separate h₀ hb hne
  have hp : ([0,b] : List Charge).Subperm l := ((List.sublist_append_left [0,b] k).subperm).trans hk.symm.subperm
  obtain ⟨u,hu,he⟩ := h 0 [b] hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  have ht : A ≤ ‖value b c‖ := by
    rcases hu with rfl|rfl
    · simp at he; linarith
    simpa using he
  have hv : 4/A ≤ margin A := le_max_right _ _
  rw [div_le_iff₀ hA] at hv
  simp only [free,Nat.cast_one,mul_one,value_zero,sub_zero]
  linarith [mul_le_mul_of_nonneg_right ht (margin_pos A).le]
lemma Spread.simple (h : Spread A c l) (hA : 0 < A) (he : (basis (0,n)).Subperm l) : n = 0 := by
  rw [basis,List.replicate_succ] at he
  obtain ⟨u,hu,hv⟩ := h _ _ he
  have hz : u=0 := List.eq_of_mem_replicate (n := n+1) (by simpa only [List.replicate_succ] using hu)
  simp only [hz,List.length_replicate,value_zero,norm_zero] at hv
  by_contra hn
  have hi : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  exact (mul_pos hA hi).not_ge hv
lemma Spread.project (h : Spread A c l) (hA : 0 < A) :
    AnalyticAt ℂ (fun c => part 0 0 c l) c ∧ ‖part 0 0 c l‖ ≤ (free hA).norming (order l) := by
  by_cases h₀ : 0 ∈ l
  · simpa using Cost.project (h.origin hA h₀) h 0
  simp only [absent h₀,norm_zero]
  exact ⟨analyticAt_const,((free hA).positive _).le⟩
lemma origin_estimate {T d : ℝ} (h : Cone c z A T l) (hg : ∀ b ∈ l, b ≠ 0 → d ≤ total b c z) :
    ‖kernel l (c,z) - part 0 0 c l‖ ≤ Real.exp (-d/2)*(free h.pos).norming (order l) := by
  by_cases h₀ : 0 ∈ l
  swap
  · rw [absent h₀,sub_zero]
    exact bound_kernel _ h fun b hb => hg _ hb (by rintro rfl; exact h₀ hb)
  have ht : Spread A c l := h.spread
  have hv : Select (free h.pos) {(0,0)} c z d l := by
    refine ⟨?_,?_⟩
    · simp only [Finset.mem_singleton,forall_eq]
      exact ht.origin h.pos h₀
    rintro ⟨a,n⟩ ha hd
    have he : a=0 := by_contra fun hh => (hg a (ha.subset (by simp [basis])) hh).not_gt hd
    subst a
    simp [ht.simple h.pos ha]
  simpa [error,term,basis] using hv.error_bound h
lemma Grid.Zone.next {T : ℝ} {R : Grid} (h : R.Zone A T c z) (ha : a ∈ R.S) (hne : a ≠ 0) :
    R.ω*(c*z).re ≤ total a c z := by
  have hp := h.lower ha
  have hv := h.first
  have hu := h.second
  obtain ⟨hi,hj⟩ := R.positive ha
  rcases R.distance ha R.S.zero_mem hne with h₁|⟨h₁,h₂⟩
  · simp only [Prod.fst_zero,sub_zero,abs_of_nonneg hi] at h₁
    have h₀ : (c*z).re ≤ z.re/2 := by
      linarith [h.2.2.2.2.1,mul_le_mul_of_nonneg_right R.one hu.le]
    linarith [mul_nonneg hj hu.le,mul_le_mul h₁ h₀ hu.le hi]
  change a.1=0 at h₁
  have he : R.shift a=a.2 := by simp [Grid.shift,h₁]
  simp only [Prod.snd_zero,sub_zero,← he,abs_of_nonneg hj] at h₂
  linarith [mul_le_mul_of_nonneg_right h₂ hu.le,mul_nonneg hi hv.le]
end Residue
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Origin
section -- module Hilbert16.Transfer.Residue.Limit
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}
public def zeroth (y : Y) := F.pole (0,0) (0,y)
namespace Small
variable {F} {R : Grid} (h : F.Small R) {T : ℝ}
include h
lemma center_spread (w : List I) : Spread F.A 0 (L.costs w) := by
  intro b k hk
  obtain ⟨a,ha,he⟩ := h.fast.spread w b k hk
  change 2*F.A*k.length ≤ (value a 0).re at he
  exact ⟨a,ha,by linarith [(le_abs_self _).trans (Complex.abs_re_le_norm (value a 0)),norm_nonneg (value a 0)]⟩
omit h in
lemma center_term (w : List I) (hs : Spread F.A c (L.costs w)) (hy : y ∈ J) :
    AnalyticAt ℂ (F.poleTerm (0,0) w) (c,y) ∧ ‖F.poleTerm (0,0) w (c,y)‖ ≤ F.B.weightOf w := by
  obtain ⟨ha,he⟩ := hs.project F.B.pos
  refine ⟨((F.amp_hol hy w).comp_of_eq (x := (c,y)) analyticAt_snd rfl).mul (ha.comp_of_eq analyticAt_fst rfl),?_⟩
  have ht := F.scale (free F.B.pos) hy w zero_le_one (he.trans_eq (one_mul _).symm)
  simpa [poleTerm] using ht
theorem zeroth_hol : AnalyticOnNhd ℂ F.zeroth J := by
  refine AnalyticSeries.on_open F.openJ F.B.summable ?_ ?_
  · exact fun w _ hy => (center_term w (h.center_spread w) hy).1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  exact fun w _ hy => (center_term w (h.center_spread w) hy).2
theorem near (hz : R.Zone F.A T c z) (hy : y ∈ J) :
    ‖F.endpt ((c,z),y)-F.pole (0,0) (c,y)‖ ≤ (∑' w,F.B.weightOf w)*Real.exp (-R.ω*(c*z).re/2) := by
  have ht := hz.cone F.B.pos h.rates h.fast
  have he := (F.B.summable.of_norm_bounded fun w => F.cone_term hy w (ht w)).hasSum
  rw [← F.eq_sum ((c,z),y)] at he
  have hp := (F.B.summable.of_norm_bounded fun w => (center_term w (ht w).spread hy).2).hasSum
  let C := Real.exp (-(R.ω*(c*z).re)/2)
  have hu (w : List I) : ‖F.amp w y*kernel (L.costs w) (c,z)-F.poleTerm (0,0) w (c,y)‖ ≤ C*F.B.weightOf w := by
    have hv := origin_estimate (ht w) (fun b hb => hz.next (h.rates.costs w _ hb))
    have ha := F.scale (free F.B.pos) hy w (Real.exp_pos _).le hv
    simpa only [poleTerm,mul_sub,free_constant,mul_one] using ha
  have ha := (he.sub hp).norm_le_of_bounded (F.B.summable.hasSum.mul_left C) hu
  exact ha.trans_eq (by rw [neg_mul,mul_comm C])
theorem limit {X : Type} {l : Filter X} {C Z : X → ℂ} {u : X → Y} (hy : y ∈ J)
    (ho : Tendsto u l (𝓝 y)) (hc : Tendsto C l (𝓝 0)) (hw : Tendsto (fun x => (C x*Z x).re) l atTop)
    (hz : ∀ᶠ x in l, ∃ T, R.Zone F.A T (C x) (Z x)) :
    Tendsto (fun x => F.endpt ((C x,Z x),u x)) l (𝓝 (F.zeroth y)) := by
  have hu := ho.eventually (F.openJ.mem_nhds hy)
  have hs : Tendsto (fun x => F.pole (0,0) (C x,u x)) l (𝓝 (F.zeroth y)) := by
    refine tendsto_tsum_of_dominated_convergence F.B.summable ?_ ?_
    · exact fun w => (center_term w (h.center_spread w) hy).1.continuousAt.tendsto.comp (hc.prodMk_nhds ho)
    filter_upwards [hu,hz] with x hx he w
    exact (center_term w (he.choose_spec.1.spread h.rates h.fast w) hx).2
  have hd : Tendsto (fun x => F.endpt ((C x,Z x),u x)-F.pole (0,0) (C x,u x)) l (𝓝 0) := by
    have hv := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hw.const_mul_atTop (half_pos R.pos)))).const_mul (∑' w,F.B.weightOf w)
    rw [mul_zero] at hv
    refine squeeze_zero_norm' ?_ hv
    filter_upwards [hu,hz] with x hx he
    exact (h.near he.choose_spec hx).trans_eq (by dsimp; congr 2; ring)
  simpa only [sub_add_cancel,zero_add] using hd.add hs
end Small
end Family
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Limit
section -- module Hilbert16.Transfer.Residue.Extend
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}
namespace Grid
variable {A T : ℝ} (R : Grid)
public def costMore (hA : 0 < A) (n m : ℕ) (δ : ℝ) : Cost A where
  N := n+m+1
  bonus := max (δ⁻¹) (R.cost hA n δ).bonus
  pos := hA
  count := Nat.succ_pos _
  large := (R.cost hA n δ).large.trans (le_max_right _ _)
variable {R} {L : Letters I} {δ : ℝ} {m : ℕ}
lemma Good.guard (hc : R.Good c) (hA : 0 < A) (hd : 0 < δ) (hv : δ ≤ |c.im|)
    (hs : L.Generators R.S) (hp : L.Positive (height 0) (2*A)) (w : List I)
    (hu : u ∈ R.S) (he : u.1 ≤ A*(n+1)) (hh : ‖value u c‖ ≤ A*((n:ℝ)+m+1)/2) :
    (R.costMore hA n m δ).Enough u c (L.costs w) := by
  let G := R.costMore hA n m δ
  have hG : G.N=n+m+1 := rfl
  have hbpos := zero_lt_one.trans_le G.large
  have he₁ : (R.cost hA n δ).bonus ≤ G.bonus := le_max_right _ _
  have he₂ : δ⁻¹ ≤ G.bonus := le_max_left _ _
  change G.Enough u c _
  intro l hl hu' hm
  obtain ⟨a,v,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hu')
  by_cases h : v.length ≤ n+1
  · obtain ⟨b,hb,hb'⟩ := hm
    obtain ⟨k,hk⟩ := separate hu' hb hb'
    have hi : v.length=k.length+1 := by simpa using hk.length_eq
    refine ⟨⟨b,k,hk,?_⟩⟩
    rw [Cost.price,if_pos (by omega),← mul_assoc]
    have ha := R.distance_cost hA n hd hc hv (hs.costs w b (hl.subset hb)) hu hb'
    have ht : (k.length:ℝ)+1 ≤ (R.cost hA n δ).N := by
      change _ ≤ ((n+1:ℕ):ℝ)
      rw [hi] at h
      exact_mod_cast h
    exact ((mul_le_mul_of_nonneg_left ht (by norm_num)).trans ha).trans
      (mul_le_mul_of_nonneg_left he₁ (mul_nonneg (norm_nonneg _) (margin_pos _).le))
  obtain ⟨b,hb,hb'⟩ := hp.spread w a v hl
  change 2*A*v.length ≤ (value b 0).re at hb'
  simp only [value,mul_zero,add_zero,Complex.ofReal_re] at hb'
  have hi : (n:ℝ)+1 < v.length := by exact_mod_cast (Nat.lt_of_not_ge h)
  have hq : A*v.length < b.1-u.1 := by linarith only [he,hb',mul_lt_mul_of_pos_left hi hA]
  have hv' : 0 ≤ A*v.length := by positivity
  obtain ⟨k,hk⟩ := separate hu' hb (show b ≠ u by rintro rfl; linarith)
  have hlen : v.length=k.length+1 := by simpa using hk.length_eq
  refine ⟨⟨b,k,hk,?_⟩⟩
  let X := ‖value b c-value u c‖
  have hx : 0 ≤ X := norm_nonneg _
  have hg : A*v.length/2 ≤ X*(if k.length < G.N then G.bonus else 1) := by
    split_ifs with hg
    · have ht := across b u c
      rw [abs_of_pos (hv'.trans_lt hq)] at ht
      have h' : (A*v.length)*δ ≤ X := ((mul_le_mul hq.le hv hd.le (hv'.trans_lt hq).le).trans ht).trans
        (mul_le_of_le_one_right hx hc.one)
      have hv'' : A*v.length ≤ X*δ⁻¹ := (le_div_iff₀ hd).mpr h'
      linarith [mul_le_mul_of_nonneg_left he₂ hx]
    rw [mul_one]
    have ht : (n:ℝ)+m+1 ≤ v.length := by exact_mod_cast (show n+m+1 ≤ v.length by omega)
    have hs' := (hc.shape (hs.costs w _ (hl.subset hb))).1
    unfold X
    linarith [norm_sub_norm_le (value b c) (value u c),mul_le_mul_of_nonneg_left ht hA.le]
  have ht := mul_le_mul hg (le_max_right 1 (4/A)) (by positivity) ((by positivity : 0 ≤ A*v.length/2).trans hg)
  calc
    _ = A*v.length/2 * (4/A) := by rw [hlen,Nat.cast_add,Nat.cast_one]; field_simp; ring
    _ ≤ _ := ht.trans_eq (by unfold Cost.price X margin; ring)
end Grid
end Residue
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Extend
section -- module Hilbert16.Transfer.Residue.Growth
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}
namespace Small
variable {F} {R : Grid} (h : F.Small R) {H B T δ : ℝ} {n i j m : ℕ}
include h
public def scale (_h : F.Small R) (n : ℕ) (δ : ℝ) := (R.costMore F.B.pos n 0 δ).bonus
public def factor (n : ℕ) (δ : ℝ) := h.scale n δ^(n+2)*(∑' w,F.B.weightOf w)
public def price (n : ℕ) (δ : ℝ) (c : ℂ) := 2*‖c‖/F.A*Real.log (h.scale n δ)
public def piece (_h : F.Small R) (i m j : ℕ) (x : ℂ × Y) := F.pole (R.charge i j,m) x / m.factorial
lemma scale_one : 1 ≤ h.scale n δ := (R.costMore F.B.pos _ _ _).large
lemma factor_pos : 0 ≤ h.factor n δ := mul_nonneg (pow_nonneg (zero_le_one.trans h.scale_one) _) (tsum_nonneg F.B.wpos)
lemma price_pos : 0 ≤ h.price n δ c :=
  mul_nonneg (div_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) F.B.pos.le) (Real.log_nonneg h.scale_one)
lemma guard_bound (hc : R.Good c) (hd : 0 < δ) (hv : δ ≤ |c.im|) (ha : a ∈ R.S)
    (hn : 4*a.1 ≤ F.A*(n+1)) :
    ∃ G : Cost F.A, (∀ w, G.Enough a c (L.costs w)) ∧
      G.constant ≤ h.scale n δ^(n+2)*Real.exp (h.price n δ c*R.shift a) := by
  have hp := F.B.pos
  have he := R.positive ha
  let q := 2*‖c‖/F.A * R.shift a
  have hq : 0 ≤ q := mul_nonneg (by positivity) he.2
  let m := ⌈q⌉₊
  have hm := Nat.le_ceil q
  have hm' := (Nat.ceil_lt_add_one hq).le
  change q ≤ (m:ℝ) at hm
  change (m:ℝ) ≤ q+1 at hm'
  have hg : ‖value a c‖ ≤ F.A*((n:ℝ)+m+1)/2 := by
    unfold q at hm
    rw [div_mul_eq_mul_div,div_le_iff₀ hp] at hm
    linarith [(hc.shape ha).2]
  refine ⟨R.costMore hp n m δ,fun w => hc.guard hp hd hv h.rates h.fast w ha (by linarith [he.1]) hg,?_⟩
  let B := h.scale n δ
  have h₁ := h.scale_one (n := n) (δ := δ)
  change B^(n+m+1) ≤ B^(n+2)*_
  have hx : h.price n δ c * R.shift a = q * Real.log B := by unfold price q B; ring
  rw [hx,← Real.exp_log (zero_lt_one.trans_le h₁ : 0 < B),Real.log_exp,← Real.exp_nat_mul,
    ← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hm' (Real.log_nonneg h₁)]
lemma bound (hc : R.Good c) (hd : 0 < δ) (hv : δ ≤ |c.im|) (hy : y ∈ J) (ha : a ∈ R.S)
    (hn : 4*a.1 ≤ F.A*(n+1)) (m : ℕ) :
    ‖F.pole (a,m) (c,y)‖ ≤ m.factorial*h.factor n δ*Real.exp (h.price n δ c*R.shift a) := by
  obtain ⟨G,hG,hg⟩ := h.guard_bound hc hd hv ha hn
  have he (w : List I) : ‖F.poleTerm (a,m) w (c,y)‖ ≤ (m.factorial*G.constant)*F.B.weightOf w :=
    F.scale G hy w (by positivity) ((hG w).project m).2
  have hf := (F.B.summable.mul_left _).of_norm_bounded he
  refine (hf.hasSum.norm_le_of_bounded (F.B.summable.hasSum.mul_left _) he).trans ?_
  unfold factor
  calc
    _ ≤ (m.factorial * (h.scale n δ^(n+2)*Real.exp (h.price n δ c*R.shift a))) * (∑' w,F.B.weightOf w) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity)) (tsum_nonneg F.B.wpos)
    _ = _ := by ring
theorem piece_bound (hc : R.Good c) (hd : 0 < δ) (hv : δ ≤ |c.im|) (hy : y ∈ J)
    (hn : 4*(R.ω*i) ≤ F.A*(n+1)) (m j : ℕ) :
    ‖h.piece i m j (c,y)‖ ≤ h.factor n δ*Real.exp (R.ω*h.price n δ c)^j := by
  have hh := h.bound hc hd hv hy (show R.charge i j ∈ R.S from ⟨i,j,rfl⟩) hn m
  rw [R.shift_charge,show h.price n δ c*(R.ω*j)=(j:ℝ)*(R.ω*h.price n δ c) by ring,Real.exp_nat_mul] at hh
  rw [piece,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  exact hh.trans_eq (by ring)
end Small
end Family
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Growth
section -- module Hilbert16.Transfer.Residue.Packet
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}
namespace Small
variable {F} {R : Grid} (h : F.Small R) {H B T δ : ℝ} {n i j m : ℕ}
include h
public def damping (_h : F.Small R) (z : ℂ) := Complex.exp (-(R.ω:ℂ)*z)
public def entry (i m j : ℕ) (x : (ℂ × ℂ) × Y) := h.piece i m j (x.1.1,x.2)*x.1.2^j
public def packet (i m : ℕ) (x : (ℂ × ℂ) × Y) := ∑' j,h.entry i m j x
public def ratio (n : ℕ) (δ : ℝ) (x : ℂ × ℂ) := Real.exp (R.ω*h.price n δ x.1)*‖x.2‖
public def field (n : ℕ) (δ : ℝ) :=
  {x : ℂ × ℂ | R.Good x.1 ∧ δ < |x.1.im| ∧ h.ratio n δ x < 1/2}
lemma field_open : IsOpen (h.field n δ) := by
  have hr : Continuous (h.ratio n δ) := by unfold ratio price; fun_prop
  exact (R.open_good.preimage continuous_fst).inter ((isOpen_lt continuous_const
    (Complex.continuous_im.comp continuous_fst).abs).inter (isOpen_lt hr continuous_const))
variable (hd : 0 < δ) (hn : 4*(R.ω*i) ≤ F.A*(n+1))
include hd hn
variable {x : (ℂ × ℂ) × Y}
lemma entry_bound (hx : x ∈ h.field n δ ×ˢ J) (m j : ℕ) :
    ‖h.entry i m j x‖ ≤ h.factor n δ * h.ratio n δ x.1 ^ j := by
  rw [entry,norm_mul,norm_pow,ratio,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.piece_bound hx.1.1 hd hx.1.2.1.le hx.2 hn m j) (by positivity)
omit hn in
lemma entry_hol (hx : x ∈ h.field n δ ×ˢ J) (i m j : ℕ) : AnalyticAt ℂ (h.entry i m j) x := by
  have ha := h.analytic (s := (R.charge i j,m)) hx.1.1 (abs_pos.mp (hd.trans hx.1.2.1)) ⟨_,_,rfl⟩ hx.2
  exact (((ha.comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl).div_const).mul
    ((analyticAt_snd.comp analyticAt_fst).pow j))
lemma entry_half (hx : x ∈ h.field n δ ×ˢ J) (m j : ℕ) :
    ‖h.entry i m j x‖ ≤ h.factor n δ * (1/2:ℝ)^j := by
  have he : 0 ≤ h.ratio n δ x.1 := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  exact (h.entry_bound hd hn hx m j).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hx.1.2.2.le j) h.factor_pos)
theorem packet_hol (m : ℕ) : AnalyticOnNhd ℂ (h.packet i m) (h.field n δ ×ˢ J) :=
  AnalyticSeries.on_open (h.field_open.prod F.openJ)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _)
    (fun j _ hx => h.entry_hol hd hx i m j) (fun j _ hx => h.entry_half hd hn hx m j)
theorem tail (hx : x ∈ h.field n δ ×ˢ J) (m N : ℕ) :
    ‖h.packet i m x - ∑ j ∈ Finset.range N, h.entry i m j x‖ ≤
      2*h.factor n δ * h.ratio n δ x.1^N := by
  let d := h.ratio n δ x.1
  have he : 0 ≤ d := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have ht := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hu := (ht.summable.mul_left _).of_norm_bounded (h.entry_half hd hn hx m)
  rw [packet,← hu.sum_add_tsum_nat_add N,add_sub_cancel_left]
  have hb (j) : ‖h.entry i m (j+N) x‖ ≤ (h.factor n δ*d^N)*(1/2:ℝ)^j := by
    refine (h.entry_bound hd hn hx m _).trans ?_
    change h.factor n δ*d^(j+N) ≤ _
    rw [add_comm j N,pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hx.1.2.2.le _) (mul_nonneg h.factor_pos (pow_nonneg he _))
  have hv := ((summable_nat_add_iff N).mpr hu).hasSum.norm_le_of_bounded (ht.mul_left _) hb
  exact hv.trans_eq (by unfold d; ring)
end Small
end Family
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Packet
section -- module Hilbert16.Transfer.Residue.Angle
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}
namespace Grid
variable {A T : ℝ} (R : Grid)
public def vertical (c : ℂ) := ‖c‖ / 2 ≤ |c.im|
public def sector (c : ℂ) (l : List Charge) (u : Charge) :=
  ∀ a ∈ l, u ∈ l → |a.1-u.1|/2 ≤ ‖value a c-value u c‖
lemma vertical.sector (h : vertical c) (hc : c ≠ 0) (l u) : sector c l u := by
  intro a _ _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hc)
  calc
    _ = |a.1-u.1| * (‖c‖/2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (across a u c)
lemma narrow {X : ℝ} (hl : ∀ a ∈ l, a ∈ R.S) (hb : ∀ a ∈ l, |a.2| ≤ X)
    (he : 4*X*‖c‖ ≤ R.ω) (u) : sector c l u := by
  intro a ha hu
  by_cases h : a.1=u.1
  · simp [h]
  have hr := (R.distance (hl a ha) (hl u hu) (by rintro rfl; exact h rfl)).resolve_right (fun hh => h hh.1)
  have ht : |a.2-u.2| ≤ 2*X := by linarith [abs_sub a.2 u.2,hb a ha,hb u hu]
  have hv := norm_sub_le (value a c-value u c) (((a.2-u.2:ℝ):ℂ)*c)
  have hw : value a c-value u c-((a.2-u.2:ℝ):ℂ)*c = (a.1-u.1:ℝ) := by
    simp only [value,Complex.ofReal_sub]; ring
  rw [hw,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hv
  linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg c)]
public def factor (n : ℕ) := max 1 (4*n/R.ω)
public def regularCost (hA : 0 < A) (n : ℕ) (c : ℂ) : Cost A where
  N := max 1 n
  bonus := max 1 (4*n/(R.ω*‖c‖))
  pos := hA
  count := by omega
  large := le_max_left _ _
lemma regularCost_bound (hA : 0 < A) (hc : c ≠ 0) (h : ‖c‖ ≤ 1) (n : ℕ) :
    ‖c‖^n * (R.regularCost hA n c).constant ≤ R.factor n ^ n := by
  cases n with
  | zero => simp [Cost.constant,regularCost]
  | succ n =>
    have hnc := norm_pos_iff.mpr hc
    change _ * _ ^ max 1 (n+1) ≤ _
    rw [max_eq_right (by omega),← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg hnc.le (zero_le_one.trans (R.regularCost hA (n+1) c).large))
    unfold regularCost factor
    dsimp only
    rw [mul_max_of_nonneg _ _ hnc.le,mul_one]
    apply max_le_max h
    have hw := R.pos
    exact le_of_eq (by field_simp)
lemma guardAngle {L : Letters I} (hA : 0 < A)
    (hs : L.Generators R.S) (hp : L.Positive (height 0) (2*A)) (w : List I)
    (hc : c ≠ 0) (hno : ‖c‖ ≤ 1) (hv : sector c (L.costs w) u) (he : u.1 ≤ A*n) :
    (R.regularCost hA n c).Enough u c (L.costs w) := by
  let G := R.regularCost hA n c
  have hG : n ≤ G.N := le_max_right _ _
  have hc' := norm_pos_iff.mpr hc
  have ht := mul_pos R.pos hc'
  change G.Enough u c _
  intro l hl hu hm
  obtain ⟨a,v,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hu)
  by_cases h : v.length ≤ n
  · obtain ⟨b,hb,hb'⟩ := hm
    obtain ⟨k,hk⟩ := separate hu hb hb'
    have hi : v.length=k.length+1 := by simpa using hk.length_eq
    have hv' := hv b (hl.subset hb) (hl.subset hu)
    have hg : R.ω*‖c‖/2 ≤ ‖value b c-value u c‖ := by
      rcases R.distance (hs.costs w b (hl.subset hb)) (hs.costs w u (hl.subset hu)) hb' with hh|⟨hh,hh'⟩
      · linarith [mul_le_of_le_one_right R.pos.le hno]
      rw [← value_sub,value,Prod.fst_sub,Prod.snd_sub,hh,sub_self,Complex.ofReal_zero,zero_add,
        norm_mul,Complex.norm_real,Real.norm_eq_abs]
      linarith [mul_le_mul_of_nonneg_right hh' hc'.le]
    refine ⟨⟨b,k,hk,?_⟩⟩
    have hu' : (k.length:ℝ)+1 ≤ n := by rw [hi] at h; exact_mod_cast h
    rw [Cost.price,if_pos (by omega)]
    calc
      _ ≤ 2*(n:ℝ) := by linarith
      _ = (R.ω*‖c‖/2)*(4*n/(R.ω*‖c‖)) := by have := R.pos; field_simp; ring
      _ ≤ _ := mul_le_mul hg ((le_max_right _ _).trans (le_mul_of_one_le_left
        (zero_le_one.trans G.large) (margin_ge A))) (by positivity) (norm_nonneg _)
  obtain ⟨b,hb,hb'⟩ := hp.spread w a v hl
  change 2*A*v.length ≤ (value b 0).re at hb'
  simp only [value,mul_zero,add_zero,Complex.ofReal_re] at hb'
  have hi : (n:ℝ) < v.length := by exact_mod_cast (Nat.lt_of_not_ge h)
  have hq : A*v.length < b.1-u.1 := by linarith only [he,hb',mul_lt_mul_of_pos_left hi hA]
  have hv' : 0 ≤ A*v.length := by positivity
  obtain ⟨k,hk⟩ := separate hu hb (show b ≠ u by rintro rfl; linarith)
  have hlen : v.length=k.length+1 := by simpa using hk.length_eq
  refine ⟨⟨b,k,hk,?_⟩⟩
  have hg := hv b (hl.subset hb) (hl.subset hu)
  rw [abs_of_pos (hv'.trans_lt hq)] at hg
  have hp' : 4/A ≤ G.price k.length := by
    refine (le_max_right 1 _).trans (le_mul_of_one_le_right (margin_pos A).le ?_)
    split_ifs
    · exact G.large
    exact le_rfl
  calc
    _ = A*v.length/2 * (4/A) := by rw [hlen,Nat.cast_add,Nat.cast_one]; field_simp; ring
    _ ≤ _ := mul_le_mul (by linarith) hp' (by positivity) (norm_nonneg _)
end Grid
end Residue
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Angle
section -- module Hilbert16.Transfer.Residue.Width
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
namespace Letters
variable (L : Letters I)
public def load (i : I) := |(L.left i).2| + |(L.right i).2| + L.degree i * |L.damp.2|
public def mass (w : List I) := 1 + |L.damp.2| + (w.map L.load).sum
lemma load_pos (i : I) : 0 ≤ L.load i := by unfold load; positivity
@[simp] lemma mass_cons (i : I) (w : List I) : L.mass (i::w) = L.load i + L.mass w := by
  simp only [mass,List.map_cons,List.sum_cons]; ring
lemma mass_ge (w : List I) : 1 ≤ L.mass w := by
  induction w with
  | nil => simp [mass]
  | cons i w ih => rw [mass_cons]; linarith [L.load_pos i]
lemma head_load (w : List I) : |(L.charge w).2| + L.order w * |L.damp.2| ≤ L.mass w := by
  induction w with
  | nil => simp [charge,order,mass]
  | cons i w ih =>
    rw [charge_cons,Prod.snd_add,mass_cons,load]
    have ht : (L.order (i::w):ℝ) ≤ (L.order w:ℝ)+L.degree i := by
      exact_mod_cast (show L.order (i::w) ≤ L.order w+L.degree i by rw [order]; omega)
    linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg L.damp.2),abs_add_le (L.left i).2 (L.charge w).2,
      abs_nonneg (L.right i).2]
lemma lead_load (w : List I) : |(L.lead w).2| ≤ L.mass w := by
  change |L.order w • L.damp.2 + (L.charge w).2| ≤ _
  rw [nsmul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),add_comm]
  exact L.head_load w
lemma costs_mass (w : List I) : ∀ a ∈ L.costs w, |a.2| ≤ L.mass w := by
  induction w with
  | nil => simpa [costs,rest] using L.lead_load []
  | cons i w ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hh
    · exact L.lead_load (i::w)
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hh
    rw [mass_cons,Prod.snd_add,load]
    linarith [abs_add_le b.2 (L.right i).2,ih b hb,abs_nonneg (L.left i).2,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (L.degree i)) (abs_nonneg L.damp.2)]
end Letters
namespace Residue.Grid
variable (R : Grid) (L : Letters I) (w : List I)
public def unit := min 1 (R.ω/4)
lemma unit_pos : 0 < R.unit := lt_min zero_lt_one (by have := R.pos; positivity)
public def disc := R.unit / L.mass w
lemma disc_pos : 0 < R.disc L w := div_pos R.unit_pos (zero_lt_one.trans_le (L.mass_ge w))
lemma disc_le : R.disc L w ≤ 1 := (div_le_one (zero_lt_one.trans_le (L.mass_ge w))).mpr
  ((min_le_left _ _).trans (L.mass_ge w))
lemma sector_disc (h : L.Generators R.S) (hc : ‖c‖ ≤ R.disc L w) (u) : sector c (L.costs w) u := by
  have hb := ((le_div_iff₀ (zero_lt_one.trans_le (L.mass_ge w))).mp hc).trans (min_le_right _ _)
  exact R.narrow (h.costs w) (L.costs_mass w) (by linarith) u
end Residue.Grid
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Width
section -- module Hilbert16.Transfer.Residue.Summand
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}
namespace Small
variable {F} {R : Grid} (h : F.Small R) {H B T δ : ℝ} {n i j m : ℕ}
include h
open Slow
public def massBound (_h : F.Small R) (n : ℕ) (w : List I) := R.factor n ^ n * (F.M^w.length/w.length.factorial)
public def atom (_h : F.Small R) (n i m j : ℕ) (w : List I) (c : ℂ) :=
  c^n * part (R.charge i j) m c (L.costs w) / m.factorial
lemma massBound_pos (n : ℕ) (w : List I) : 0 < h.massBound n w := by
  have hr : 0 < R.factor n := zero_lt_one.trans_le (le_max_left _ _)
  have hm := (margin_pos _).trans_le F.B.large
  unfold massBound
  positivity
variable (hi : R.ω*i ≤ F.A*n)
include hi
lemma atom_bound (m j : ℕ) (w : List I) (hc : c ≠ 0) (ho : ‖c‖ ≤ 1)
    (he : Grid.sector c (L.costs w) (R.charge i j)) :
    AnalyticAt ℂ (h.atom n i m j w) c ∧ ‖h.atom n i m j w c‖ ≤ h.massBound n w := by
  let G := R.regularCost F.B.pos n c
  obtain ⟨ha,hb⟩ := (R.guardAngle F.B.pos h.rates h.fast w hc ho he hi).project m
  refine ⟨((analyticAt_id.pow _).mul ha).div_const,?_⟩
  have ht : 0 < (m.factorial:ℝ) := by positivity
  have hm := (margin_pos _).trans_le F.B.large
  rw [atom,norm_div,norm_mul,norm_pow,Complex.norm_natCast]
  rw [show Rates.order (L.costs w) = w.length by simp [Rates.order,Letters.costs]] at hb
  calc
    _ ≤ ‖c‖^n * (m.factorial * G.norming w.length) / m.factorial :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) ht.le
    _ = ‖c‖^n * G.norming w.length := by field_simp
    _ ≤ ‖c‖^n * (G.constant*(F.M^w.length/w.length.factorial)) :=
      mul_le_mul_of_nonneg_left (G.upper F.B.large _) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (R.regularCost_bound F.B.pos hc ho _) (by positivity)
public def filled (n i m j : ℕ) (w : List I) := Taylor.fill (h.atom n i m j w)
lemma filled_disc (m j : ℕ) (w : List I) :
    Taylor.Disc (h.filled n i m j w) (R.disc L w) (h.massBound n w) :=
  Taylor.disc_fill (R.disc_pos L w) fun _ hc hz =>
    h.atom_bound hi _ _ _ hc (hz.trans (R.disc_le L w)) (R.sector_disc L w h.rates hz _)
lemma filled_vertical (m j : ℕ) (w : List I) (hc : c ≠ 0) (ho : ‖c‖ ≤ 1) (hv : Grid.vertical c) :
    ‖h.filled n i m j w c‖ ≤ h.massBound n w := by
  rw [filled,Taylor.fill_eq hc]
  exact (h.atom_bound hi _ _ _ hc ho (hv.sector hc _ _)).2
lemma filled_weight (hy : y ∈ J) (m j : ℕ) (w : List I) (hc : c ≠ 0) (ho : ‖c‖ ≤ 1) (hv : Grid.vertical c) :
    ‖F.amp w y*h.filled n i m j w c‖ ≤ R.factor n^n * F.B.weightOf w := by
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (h.filled_vertical hi _ _ _ hc ho hv) (norm_nonneg _)).trans ?_
  rw [massBound,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (F.amp_bound hy w) (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
theorem filled_sum (hy : y ∈ J) (m j : ℕ) (hc : c ≠ 0) (ho : ‖c‖ ≤ 1) (hv : Grid.vertical c) :
    HasSum (fun w => F.amp w y*h.filled n i m j w c) (c^n*h.piece i m j (c,y)) := by
  have ht := (F.B.summable.mul_left _).of_norm_bounded fun w => h.filled_weight hi hy m j w hc ho hv
  have eq (w) : F.amp w y*h.filled n i m j w c = c^n*F.poleTerm (R.charge i j,m) w (c,y)/m.factorial := by
    rw [filled,Taylor.fill_eq hc,atom,poleTerm]; ring
  simpa only [eq,piece,pole,tsum_div_const,tsum_mul_left,mul_div_assoc] using ht.hasSum
end Small
end Family
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Summand
section -- module Hilbert16.Transfer.Residue.Moment
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Letters
variable (L : Letters I) (g : I → ℂ) (e : ℝ)
public def boost (i : I) := g i * (Real.exp (e*L.load i):ℂ)
lemma norm_boost (i : I) : ‖L.boost g e i‖ = ‖g i‖*Real.exp (e*L.load i) := by
  simp only [boost,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
lemma coeff_boost (w : List I) : ‖L.coeff (L.boost g e) w‖ = ‖L.coeff g w‖*Real.exp (e*(w.map L.load).sum) := by
  induction w with
  | nil => simp [coeff]
  | cons i w ih =>
    simp only [coeff,norm_mul,norm_boost,ih,List.map_cons,List.sum_cons,mul_add,Real.exp_add]; ring
lemma prod_boost (w : List I) : ‖(w.map (L.boost g e)).prod‖ = ‖(w.map g).prod‖*Real.exp (e*(w.map L.load).sum) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons,norm_mul,norm_boost,ih,List.sum_cons,mul_add,Real.exp_add]; ring
lemma lift_load {Q : Set I} (w : Active Q) : (L.lift Q).load w ≤ (w.val.map L.load).sum := by
  have ht (v : List I) :
      |(v.map L.left).sum.2| + |(v.map L.right).sum.2| + (v.map L.degree).sum * |L.damp.2| ≤ (v.map L.load).sum := by
    induction v with
    | nil => simp
    | cons i v ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,Prod.snd_add,load]
      linarith [abs_add_le (L.left i).2 (v.map L.left).sum.2,abs_add_le (L.right i).2 (v.map L.right).sum.2]
  exact ht w.val
end Letters
namespace Family
variable (F : Family L J) {y : Y}
public def restrict (V : Set Y) (h : IsOpen V) (hs : V ⊆ J) : Family L V :=
  ⟨F.A,F.M,F.B,F.g,F.u,h,fun i => (F.hg i).mono hs,F.hu.mono hs,fun y hy => F.fits y (hs hy),fun y hy => F.small y (hs hy)⟩
public structure Reach (e : ℝ) : Prop where
  pos : 0 < e
  fits : ∀ y ∈ J, F.B.Fits (L.boost (F.g y) e)
variable {F} {e : ℝ}
lemma Reach.amp (h : F.Reach e) (hy : y ∈ J) (w : List I) :
    ‖F.amp w y‖ * (F.M^w.length/w.length.factorial) * Real.exp (e*L.mass w) ≤
      Real.exp (e*(1+|L.damp.2|)) * F.B.weightOf w := by
  have hp := F.B.mpos
  have hv := F.B.bound (h.fits y hy) w
  have hu : ‖F.amp w y‖ ≤ ‖L.coeff (F.g y) w‖ := by
    rw [Family.amp,norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (F.small _ hy))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by positivity)) (Real.exp_pos _).le).trans ?_
  rw [Letters.coeff_boost] at hv
  rw [Letters.mass,mul_add,Real.exp_add]
  convert mul_le_mul_of_nonneg_left hv (Real.exp_pos (e*(1+|L.damp.2|))).le using 1; ring
lemma Reach.moment (h : F.Reach e) (hy : y ∈ J) (w : List I) (d : ℕ) :
    ‖F.amp w y‖ * (F.M^w.length/w.length.factorial) * L.mass w^d ≤
      (Real.exp (e*(1+|L.damp.2|)) * (d.factorial/e^d)) * F.B.weightOf w := by
  have hp := F.B.mpos
  have he := h.pos
  have ht := Real.pow_div_factorial_le_exp (e*L.mass w) (mul_nonneg he.le (zero_le_one.trans (L.mass_ge w))) d
  have hv : L.mass w^d ≤ Real.exp (e*L.mass w) * (d.factorial/e^d) := by
    rw [← mul_div_assoc,le_div_iff₀ (pow_pos he _),mul_comm]
    rw [mul_pow,div_le_iff₀ (by positivity)] at ht
    exact ht
  calc
    _ ≤ ‖F.amp w y‖ * (F.M^w.length/w.length.factorial) * (Real.exp (e*L.mass w) * (d.factorial/e^d)) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ ≤ _ := by rw [← mul_assoc,mul_right_comm (Real.exp _)]; exact mul_le_mul_of_nonneg_right (h.amp hy _) (by positivity)
end Family
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Moment
section -- module Hilbert16.Transfer.Residue.Reach
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Input
open Letters
variable [Fintype I] {Q : Set I} {p : Y} {f : Y × (I → ℂ) → ℂ} (H : Input L Q p f) {y : Y} {e : ℝ}
public def price (i : I) (x : ℝ × Y) := ‖L.boost (H.g x.2) x.1 i‖*Real.exp (2*L.degree i)
lemma nearby : ∀ᶠ x in 𝓝 ((0:ℝ),p), (∀ i, H.price i x ≤ H.T.span) ∧
    ∀ i ∈ Q, H.price i x ≤ H.rate*H.T.span := by
  have hc (i) : ContinuousAt (H.price i) (0,p) := by
    have hu := (H.hg i).continuousAt
    unfold price
    simp only [norm_boost]
    fun_prop
  have eq (i) : H.price i (0,p) = ‖H.g p i‖*Real.exp (2*L.degree i) := by simp [price,norm_boost]
  apply Filter.Eventually.and
  · exact eventually_all.mpr fun i => ((hc i).eventually_lt continuousAt_const (by rw [eq]; exact H.g₀ i)).mono fun _ h => h.le
  refine (Set.toFinite Q).eventually_all.mpr fun i hi => ?_
  have ha : H.price i (0,p) < H.rate*H.T.span := by
    rw [eq,H.fast i hi,norm_zero,zero_mul]; exact mul_pos H.rpos H.T.span_pos
  exact ((hc i).eventually_lt continuousAt_const ha).mono fun _ h => h.le
lemma fit_boost (hy : H.Good y) (he : 0 < e) (ha : ∀ i, H.price i (e,y) ≤ H.T.span)
    (hb : ∀ i ∈ Q, H.price i (e,y) ≤ H.rate*H.T.span) :
    H.budget.Fits ((L.lift Q).boost (H.terms y) e) := by
  intro w
  have ht := H.T.majorant y hy.mem w.val
  have hv := factors_active (L.boost (H.g y) e) L H.T.span_pos.le H.rpos.le ha hb w
  have hp := H.mpos
  have hr := H.rpos
  have hd : Real.exp (e*(L.lift Q).load w) ≤ Real.exp (e*(w.val.map L.load).sum) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (L.lift_load w) he.le)
  rw [norm_boost,terms,norm_mul,norm_mul]
  calc
    _ ≤ (‖H.D‖*H.M*‖H.T.coeff w.val y‖) * (‖(w.val.map (L.boost (H.g y) e)).prod‖*Real.exp (2*(w.val.map L.degree).sum)) := by
      rw [prod_boost]
      have hk := mul_le_mul_of_nonneg_left hd (show 0 ≤ (‖H.D‖*H.M*‖H.T.coeff w.val y‖) *
        ‖(w.val.map (H.g y)).prod‖*Real.exp (2*(w.val.map L.degree).sum) by positivity)
      calc
        _ = ‖H.D‖ * H.M * ‖H.T.coeff w.val y‖ * ‖(w.val.map (H.g y)).prod‖ * Real.exp (2 * (w.val.map L.degree).sum) * Real.exp (e * (L.lift Q).load w) := by
          rw [show (L.lift Q).degree w = (w.val.map L.degree).sum from rfl]; ring
        _ ≤ _ := hk
        _ = _ := by ring
    _ ≤ (‖H.D‖*H.M*‖H.T.coeff w.val y‖)*(H.rate*H.T.span^w.val.length) := by gcongr
    _ = (H.rate*‖H.D‖*H.M)*(‖H.T.coeff w.val y‖*H.T.span^w.val.length) := by ring
    _ ≤ (H.rate*‖H.D‖*H.M)*H.T.bound w.val := by gcongr
    _ = _ := by unfold budget cost; ring
theorem reach : ∃ (e : ℝ) (V : Set Y) (ho : IsOpen V) (hs : V ⊆ H.domain),
    p ∈ V ∧ (H.family.restrict V ho hs).Reach e := by
  obtain ⟨s,hs,t,ht,h⟩ := mem_nhds_prod_iff.mp H.nearby
  obtain ⟨e,he,he'⟩ := ((show ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ s from mem_nhdsWithin_of_mem_nhds hs).and self_mem_nhdsWithin).exists
  let V := interior t ∩ H.domain
  refine ⟨e,V,isOpen_interior.inter isOpen_interior,inter_subset_right,⟨mem_interior_iff_mem_nhds.mpr ht,H.mem_domain⟩,he',?_⟩
  intro y hy
  obtain ⟨ha,hb⟩ := h (show (e,y) ∈ s ×ˢ t from ⟨he,interior_subset hy.1⟩)
  exact H.fit_boost (interior_subset hy.2) he' ha hb
end Input
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Reach
section -- module Hilbert16.Interior.LinkDualEquation
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Dual
open Transfer Transfer.Cluster
variable {I Q Y : Type} [Fintype I] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (D : RealForm Q Y) (P : Profile I) (R : RealKey Q I → ℝ) (p : Q) (A : ℝ)
public structure Equation where
  T : Taylor D R p
  positive : 0 < A
  ε : ℝ
  pos : 0 < ε
  small : ε ≤ scale T
  inside : ∀ y : RealKey Q I, dist y (p,0,0) ≤ ε → ∀ d, (form D I).toC y ∈ (input T P positive d).domain
  regular : AnalyticOnNhd ℝ R (closedBall (p,0,0) ε)
  reserve : ∃ (e : ℝ) (V : Set _) (ho : IsOpen V) (hs : V ⊆ (input T P positive 0).domain),
    ((input T P positive 0).family.restrict V ho hs).Reach e ∧
      MapsTo (form D I).toC (closedBall (p,0,0) ε) V
theorem equation (hA : 0 < A) (h : AnalyticAt ℝ R (p,0,0)) : Nonempty (Equation D P R p A) := by
  obtain ⟨T⟩ := taylor D R p h
  have hk : (form D I).toC (p,0,0) = center D (I := I) p := by
    change (D.toC p,(RealForm.scalar.pi I).toC 0,RealForm.scalar.toC 0) = _
    simp [center]
  let B := input T P hA 0
  obtain ⟨e,V,ho,hs,hp,ha⟩ := B.reach
  have hi : ∀ᶠ y in 𝓝 (p,0,0), (form D I).toC y ∈ V :=
    ((form D I).toC.continuous.tendsto _).eventually (ho.mem_nhds (hk.symm ▸ hp))
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (hi.and h.eventually_analyticAt)
  let ε := min (r/2) (scale T)
  have hh : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  refine ⟨⟨T,hA,ε,lt_min (half_pos hr) (scale_pos T),min_le_right _ _,fun y hy d => ?_,
    fun _ hy => (he ((mem_closedBall.mp hy).trans_lt hh)).2,
    e,V,ho,hs,ha,fun _ hy => (he ((mem_closedBall.mp hy).trans_lt hh)).1⟩⟩
  rw [domain_eq]
  exact hs (he (hy.trans_lt hh)).1
public def field (y : RealKey Q I) (s L t z : ℝ) :=
  let a := rates P y.2.1 s L t
  L * (R (y.1,a,z) - R (y.1,drop P a,z) - rate P.damp s*z)
variable {D P R p A} (H : Equation D P R p A)
public abbrev Equation.model (d : ℝ) := input H.T P H.positive d
theorem Equation.read (d : ℝ) {s L : ℝ} (hm : Margin P s A) (hL : 0 < L)
    {y : RealKey Q I} (hy : dist y (p,0,0) ≤ H.ε) {z : ℝ → ℝ} (hi : z 0 = y.2.2)
    (h : ∀ t ∈ Time, |z t| ≤ H.ε ∧ HasDerivAt z (field P R y s L t (z t)) t) :
    (H.model d).family.endpt ((↑(s-d),↑L),(form D I).toC y) = ↑(z 1 / scale H.T) := by
  refine (H.model d).normalized (interior_subset (H.inside y hy d)) (fast P hm d) hL
    (v := fun t => (↑(z t / scale H.T):ℂ)) ?_ ?_ ?_
  · rw [hi,Complex.ofReal_div]; rfl
  · intro t
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (scale_pos H.T),div_le_one (scale_pos H.T)]
    exact (h t t.2).1.trans H.small
  intro t
  obtain ⟨hb,hd⟩ := h t t.2
  have ha (a : I → ℝ) (h : ‖a‖ ≤ ‖y.2.1‖) : AnalyticAt ℝ R (y.1,a,z t) := by
    apply H.regular
    simp only [mem_closedBall,Prod.dist_eq,dist_zero_right,max_le_iff,Real.norm_eq_abs] at hy ⊢
    exact ⟨hy.1,h.trans hy.2.1,hb⟩
  have hv := small_rates P hm hL.le t.2 y.2.1
  let a := rates P y.2.1 s L t
  dsimp only
  rw [state_real,erased,carrier_real y _ _ (ha _ hv),carrier_real y _ _ (ha _ ((small_drop P a).trans hv))]
  refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ (hd.div_const (scale H.T))).congr_deriv ?_
  change ↑(field P R y s L t (z t) / scale H.T) = (L:ℂ)*
    ((scale H.T:ℂ)⁻¹*(↑(R (y.1,a,z t))-↑(R (y.1,drop P a,z t))) - value (shift d P.damp) (↑(s-d)) * ↑(z t/scale H.T))
  rw [value_shift]
  unfold field a
  push_cast
  ring
end Hilbert16.Interior.Links.Dual
end
end -- module Hilbert16.Interior.LinkDualEquation
section -- module Hilbert16.Interior.LinkPairedLaw
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Dual
open Transfer Transfer.Cluster
variable {I Q Y : Type} [Fintype I] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
    {D : RealForm Q Y} {P : Profile I} {R : RealKey Q I → ℝ} {p : Q} {A : ℝ}
    (H : Equation D P R p A)
    {m : ℕ} {z : ℕ → Fin m → ℝ} {C : Elimination.Flagged z}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {q : (Fin m → ℝ) →L[ℝ] X} {k : X →L[ℝ] RealKey Q I} (T : Key C q k (form D I))
    {v w : X →L[ℝ] ℝ} (L : Bridge.Clock C (v ∘ q ∘ C.back)) (W : Bridge.Clock C (w ∘ q ∘ C.back))
    {f : X → ℝ}
public def Actual (ε : ℝ) (P : Profile I) (R : RealKey Q I → ℝ) (y : RealKey Q I) (s ℓ b : ℝ) :=
  ∃ u : ℝ → ℝ, u 0 = y.2.2 ∧ u 1 = b ∧ ∀ t ∈ Time, |u t| ≤ ε ∧ HasDerivAt u (field P R y s ℓ t (u t)) t
theorem Equation.paired (hr : W.r = L.r) (hd : Principal P (slope L W) A)
    (hy : dist T.value (p,0,0) < H.ε)
    (he : ∀ᶠ y in near C X, let x := arg C q y
      AnalyticAt ℝ f x ∧ Actual H.ε P R (k x) (w x/v x) (v x) (f x)) :
    Displaced C q f := by
  let d := slope L W
  let F := (H.model d).family
  obtain ⟨M,hM⟩ := admitted H.T P H.positive hd
  have hj := H.inside _ hy.le d
  obtain ⟨g,hg⟩ := paired_clock L W v w F hr hM T.hol (T.starts.symm ▸ hj)
  have hu := (relative_near q v w L (relative_eq L W hr)).eventually (hd.near H.positive)
  have ht : Step C q (fun x => f x / scale H.T) := by
    refine ⟨_,_,hg,?_⟩
    filter_upwards [hu,(high C q v L).eventually_gt_atTop 0,(T.limit.dist tendsto_const_nhds).eventually_lt_const hy,he]
      with y hu hv hy he
    let x := arg C q y
    obtain ⟨u,hi,h₁,h₀⟩ := he.2
    change 0 < v x at hv
    have hh := H.read d hu hv hy.le hi h₀
    rw [h₁] at hh
    rw [action_eq,action_eq,T.same]
    simp only [comp_apply,← map_add]
    change F.endpt (((↑(w x)-(d:ℂ)*↑(v x))/↑(v x),↑(v x)),(form D I).toC (k x)) = _
    have hval : ((↑(w x)-(d:ℂ)*↑(v x))/↑(v x):ℂ) = ↑(w x/v x-d) := by
      have hv' : (v x:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
      push_cast
      field_simp
    rw [hval]
    exact hh
  have h := ht.packet.map (U := fun y : ℝ => y*scale H.T) (fun _ => analyticAt_id.mul analyticAt_const)
  have hf : Step C q f := h.congr (.of_forall fun _ => div_mul_cancel₀ _ (scale_pos H.T).ne')
  exact hf.done (he.mono fun _ h => h.1)
end Hilbert16.Interior.Links.Dual
end
end -- module Hilbert16.Interior.LinkPairedLaw
section -- module Hilbert16.Interior.LinkDProfile
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} {n : ℕ} (B : Damped Q n)
public def profile : Dual.Profile (Fin n) := ⟨univ,(0,1),B.layers.endAt,fun i => (B.layers.r i,0)⟩
public def rateFloor (G : Unit B.layers) := G.s/4
theorem principal (G : Unit B.layers) {d : ℝ} (hd : 0 < d) :
    Dual.Principal (profile B) d (rateFloor B G) := by
  refine ⟨fun _ => by simpa [Dual.rate,profile] using hd,fun i => by
    simpa [Dual.rate,profile] using B.layers.positive i,fun i _ => ?_⟩
  have ht : (1:ℝ) ≤ G.k i := by exact_mod_cast G.positive i
  simp only [Dual.rate,profile,rateFloor,zero_mul,add_zero,G.rate]
  linarith [mul_le_mul_of_nonneg_right ht G.pos.le]
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
theorem coupled (hb : B.weighted = false) {x : Point Q n} (hL : L x ≠ 0) (t z : ℝ) :
    B.F (x.1,t,z) = Dual.field (profile B) B.f (keyMap x) (W x/L x) (L x) t z := by
  have hv : Dual.rates (profile B) (keyMap x).2.1 (W x/L x) (L x) t =
      B.layers.val x.1.2.1 (L x) t := by
    ext i; simp only [Dual.rates,Dual.rate,profile,zero_mul,add_zero,Profile.val]; rfl
  have hd (a) : Dual.drop (profile B) a = 0 := by ext; simp [Dual.drop,profile]
  rw [velocity B hb,Dual.field,hv,hd]
  simp only [force,profile,Dual.rate,zero_add,one_mul]
  change -W x*z + L x*(B.f (x.1.1,B.layers.val x.1.2.1 (L x) t,z) - B.f (x.1.1,0,z)) =
    L x*(B.f (x.1.1,B.layers.val x.1.2.1 (L x) t,z) - B.f (x.1.1,0,z) - W x/L x*z)
  field_simp
  ring
public abbrev Joint (G : Unit B.layers) (p : Q) := Dual.Equation (coordinates Q) (profile B) B.f p (rateFloor B G)
theorem joint (G : Unit B.layers) {p : Q} (h : AnalyticAt ℝ B.f (p,0,0)) : Nonempty (Joint B G p) :=
  Dual.equation _ _ _ _ _ (div_pos G.pos (by norm_num)) h
theorem actual (hb : B.weighted = false) {x : Point Q n} (hL : L x ≠ 0) {ε : ℝ} (h : Good B ε x) :
    AnalyticAt ℝ (endpoint B.F) x ∧
      Dual.Actual ε (profile B) B.f (keyMap x) (W x/L x) (L x) (endpoint B.F x) := by
  refine ⟨analytic_endpoint h.1,solution B.F x,(solves h.1).1,rfl,fun t ht => ?_⟩
  rw [← coupled B hb hL]
  exact ⟨h.2 _ ht,((solves h.1).2 _ ht).1⟩
variable {m : ℕ} {z : ℕ → Fin m → ℝ} {C : Elimination.Flagged z}
    {q : (Fin m → ℝ) →L[ℝ] Point Q n} (T : Bridge.Clock C (L ∘ q ∘ C.back))
    (S : Bridge.Clock C (W ∘ q ∘ C.back)) {p : Q} {G : Unit B.layers} (H : Joint B G p)
theorem comparable (hb : B.weighted = false) (hr : S.r = T.r) {d : ℝ} (he : Hits C q p d) (hd : d < H.ε)
    (h : ∀ᶠ u in near C (Point Q n), Good B H.ε (arg C q u)) : Displaced C q (endpoint B.F) := by
  obtain ⟨K,hk⟩ := he.key
  refine H.paired K T S hr (principal B G (slope_pos T S)) (hk.trans_lt hd) ?_
  filter_upwards [h,(high C q L T).eventually_gt_atTop 0] with x hx hl
  exact actual B hb hl.ne' hx
end Hilbert16.Interior.Links.Relax
end
end -- module Hilbert16.Interior.LinkDProfile
section -- module Hilbert16.Transfer.Slopes.Direction
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace View
variable {r s j : Fin (n+1)} (P : L.View bg J r) {V : Set (Point n Y)}
namespace Clock
public structure Shape (ρ M C : ℝ) (w : ℂ) : Prop where
  pos : 0 < ρ
  size : 0 < M
  phase : 0 < C
  lo : ρ/2*M ≤ ‖w‖
  hi : ‖w‖ ≤ 2*ρ*M
  lower : ρ/2*(M*C) ≤ w.re
  upper : w.re ≤ 2*ρ*(M*C)
variable {ρ σ M C N d : ℝ} {z w : ℂ}
lemma Shape.first (h : Shape ρ M C z) : 0 < z.re :=
  (mul_pos (half_pos h.pos) (mul_pos h.size h.phase)).trans_le h.lower
lemma Shape.norm_pos (h : Shape ρ M C z) : 0 < ‖z‖ := (mul_pos (half_pos h.pos) h.size).trans_le h.lo
lemma Shape.ne (h : Shape ρ M C z) : z ≠ 0 := norm_pos_iff.mp h.norm_pos
lemma Shape.direction (h : Shape ρ M C z) : C/4 ≤ z.re/‖z‖ ∧ z.re/‖z‖ ≤ 4*C := by
  rw [le_div_iff₀ h.norm_pos,div_le_iff₀ h.norm_pos]
  constructor
  · linarith only [h.lower,mul_le_mul_of_nonneg_right h.hi h.phase.le]
  linarith only [h.upper,mul_le_mul_of_nonneg_right h.lo h.phase.le]
lemma Shape.angle {H : ℝ} (hz : Shape ρ M C z) (hw : Shape σ N d w) (hH : 0 ≤ H)
    (he : 16*H*C ≤ d) : H*z.re*‖w/z‖ ≤ w.re := by
  have ht : H*(z.re/‖z‖) ≤ w.re/‖w‖ := by
    linarith only [mul_le_mul_of_nonneg_left hz.direction.2 hH,he,hw.direction.1]
  rw [le_div_iff₀ hw.norm_pos] at ht
  rw [norm_div]
  calc
    _ = H * (z.re / ‖z‖) * ‖w‖ := by ring
    _ ≤ _ := ht
variable {P} (D : P.Clock) {β : Type} {m : Filter β} [m.NeBot]
  {T : L.Moving m A B U p} {ord : β × ℂ → Y}
lemma shape (h : T.Inputs bg J K ord) (hs : s ≤ r) (hA : 0 < A) (hρ : 0 < ρ)
    (hm : D.mass/A < ρ/2) :
    ∀ᶠ x in T.points 0 (T.zone s), Shape ρ (T.modulus s x) (T.cosine s x) (T.eval ord (D.high s ρ) x) := by
  obtain ⟨R,hR⟩ := D.bounded (s := s) h
  have hd : (∑ j ∈ Finset.Iio s, |D.c j|)/A < ρ/2 :=
    (div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iio_subset_Iio hs)
      (fun _ _ _ => abs_nonneg _)) hA.le).trans_lt hm
  have ha := T.action_shape D.c hρ (T.sectors 0 s) hR
  have hb := T.layer_buffer D.c hA s 0
  have hv := (T.re_large s 0).const_mul_atTop (sub_pos.mpr hd)
  filter_upwards [ha,hb,hR,hv.eventually_ge_atTop R,(T.re_large s 0).eventually_gt_atTop 0] with x ha hb hr hv ht
  have hu : 0 < T.modulus s x := Real.exp_pos _
  have hh := T.radial s x
  have hp : 0 < T.cosine s x := pos_of_mul_pos_right (hh ▸ ht) hu.le
  have he : (T.eval ord (D.high s ρ) x).re = ρ*T.re s x + (T.layer D.c (Finset.Iio s) x).re + (D.a (ord x)).re :=
    T.action_re D.c s ρ (D.a ∘ ord) x
  have h₀ := abs_le.mp ((Complex.abs_re_le_norm _).trans hr)
  have h₁ := abs_le.mp hb
  refine ⟨hρ,hu,hp,ha.1,ha.2,?_,?_⟩ <;> rw [← hh,he] <;> linarith [h₀.1,h₀.2,h₁.1,h₁.2,mul_pos hρ ht]
end Clock
end View
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Slopes.Direction
section -- module Hilbert16.Transfer.Freeze.Shape
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.View.Clock
open Transfer Moving
variable {α β Y : Type} {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {i q t r : Fin (n+1)} {B' δ M η e : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {V : L.View bg J r} (D : V.Clock)
variable (h : T.Inputs bg J K ord) (hi : t ≤ i) (e : ℝ) {ρ : ℝ}
include h hi
lemma halo_high_tends : Tendsto (fun v => D.high t ρ v.2 / T.Z t v.1) (T.halo ord i e) (𝓝 (ρ:ℂ)) := by
  have hp := (T.halo_zone ord i e).mono_right (T.zone_le hi 0)
  have hr := (T.re_large t 0).comp hp
  have hz : Tendsto (fun v => ‖T.Z t v.1‖) (T.halo ord i e) atTop :=
    tendsto_atTop_mono' _ (.of_forall fun _ => (le_abs_self _).trans (Complex.abs_re_le_norm _)) hr
  have hg : Tendsto (fun v => (D.high t ρ v.2 - T.eval ord (D.high t ρ) v.1) / T.Z t v.1)
      (T.halo ord i e) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_div]
    exact (D.high_gap h hi ρ e).norm.div_atTop hz
  have hu := hg.add ((D.high_tends (s := t) (ρ := ρ) h).comp hp)
  simpa only [zero_add,comp_apply,sub_div,sub_add_cancel] using hu
lemma halo_shape (hs : t ≤ r) (hA : 0 < A) (hρ : 0 < ρ) (hm : D.mass/A < ρ/2) :
    ∀ᶠ v in T.halo ord i e,Shape ρ (T.modulus t v.1) (T.cosine t v.1) (D.high t ρ v.2) := by
  have hp := (T.halo_zone ord i e).mono_right (T.zone_le hi 0)
  have ht := (D.halo_high_tends h hi e (ρ := ρ)).norm
  rw [Complex.norm_real,Real.norm_of_nonneg hρ.le] at ht
  obtain ⟨R,hR⟩ := D.bounded (s := t) h
  have hd : (∑ j ∈ Finset.Iio t, |D.c j|)/A < ρ/2 :=
    (div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iio_subset_Iio hs)
      (fun _ _ _ => abs_nonneg _)) hA.le).trans_lt hm
  have hv := (T.re_large t 0).const_mul_atTop (sub_pos.mpr hd)
  filter_upwards [ht.eventually (Icc_mem_nhds (half_lt_self hρ) (show ρ < 2*ρ by linarith)),
    hp.eventually (T.layer_buffer D.c hA t 0),hp.eventually hR,hp.eventually (hv.eventually_ge_atTop (R+1)),
    hp.eventually ((T.re_large t 0).eventually_gt_atTop 0),D.high_halo h hi ρ e]
    with v ha hb hr hv ht hq
  have hu : 0 < T.modulus t v.1 := Real.exp_pos _
  have hh := T.radial t v.1
  have hp : 0 < T.cosine t v.1 := pos_of_mul_pos_right (hh ▸ ht) hu.le
  rw [norm_div,← T.modulus_eq,le_div_iff₀ hu,div_le_iff₀ hu] at ha
  have he : (T.eval ord (D.high t ρ) v.1).re = ρ*T.re t v.1 + (T.layer D.c (Finset.Iio t) v.1).re + (D.a (ord v.1)).re :=
    T.action_re D.c t ρ (D.a ∘ ord) v.1
  have h₀ := abs_le.mp ((Complex.abs_re_le_norm _).trans hr)
  have h₁ := abs_le.mp hb
  have h₂ := abs_le.mp ((Complex.abs_re_le_norm _).trans hq.2)
  rw [Complex.sub_re,he] at h₂
  refine ⟨hρ,hu,hp,ha.1,ha.2,?_,?_⟩ <;> rw [← hh] <;>
    linarith [h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,mul_pos hρ ht]
end Hilbert16.Flags.Layout.View.Clock
end
end -- module Hilbert16.Transfer.Freeze.Shape
section -- module Hilbert16.Transfer.Freeze.Pole
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Transfer.AnalyticSeries
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  {f : E → ℂ} {x y : E} {r M : ℝ}
lemma Bound.change (h : Bound f x r M) (hr : 0 < r) (hy : dist y x ≤ r/2) :
    ‖f y - f x‖ ≤ (M/(r/2))*dist y x := by
  let s := closedBall x (r/2)
  have hh (u : E) (hu : u ∈ s) : Bound f u (r/2) M := by
    have ht : closedBall u (r/2) ⊆ closedBall x r := by
      intro z hz
      change dist u x ≤ r/2 at hu
      change dist z u ≤ r/2 at hz
      exact (dist_triangle z u x).trans (by linarith)
    exact ⟨fun z hz => h.hol _ (ht hz),fun z hz => h.norm _ (ht hz)⟩
  have hd (u : E) (hu : u ∈ s) : DifferentiableAt ℂ f u := ((hh u hu).hol u (mem_closedBall_self (half_pos hr).le)).differentiableAt
  rw [dist_eq_norm]
  exact (convex_closedBall x (r/2)).norm_image_sub_le_of_norm_fderiv_le hd
    (fun u hu => (hh u hu).first (half_pos hr)) (mem_closedBall_self (half_pos hr).le) hy
lemma Bound.exp_change {X D : ℝ} (h : Bound f x r 1) (hX : 1 ≤ X) (hD : 0 ≤ D)
    (hr : Real.exp (-X) ≤ r) (hy : dist y x ≤ Real.exp (-((D+3)*X))) :
    ‖f y-f x‖ ≤ Real.exp (-(D*X)) := by
  have hp := (Real.exp_pos _).trans_le hr
  have ht : 2*dist y x ≤ Real.exp (-X)*Real.exp (-(D*X)) := by
    refine (mul_le_mul (show 2 ≤ Real.exp X by linarith [Real.add_one_le_exp X]) hy dist_nonneg (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]; linarith
  have ha := ht.trans (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le)
  have hb : Real.exp (-(D*X)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hD (zero_le_one.trans hX)))
  have hc : dist y x ≤ r/2 := by linarith [mul_le_mul_of_nonneg_left hb hp.le]
  refine (h.change hp hc).trans ?_
  rw [one_div_mul_eq_div,div_le_iff₀ (half_pos hp)]
  linarith
end Hilbert16.Transfer.AnalyticSeries
namespace Hilbert16.Flags.Layout.Moving
open Transfer AnalyticSeries
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {ord : β × ℂ → Y} {i : Fin (n+1)} {e C D : ℝ} {bg : Fin (n+1) → Y → ℂ}
  {F G : Point n Y → ℂ}
public def pressure (i : Fin (n+1)) (x : β × ℂ) := 1+T.re i x+costHeight i x.2
lemma pressure_lower (i : Fin (n+1)) (x : β × ℂ) : 1+T.re i x ≤ T.pressure i x :=
  le_add_of_nonneg_right (costHeight_nonneg _ _)
lemma pressure_pos (i : Fin (n+1)) (e : ℝ) :
    ∀ᶠ x in T.points 0 (T.active i e),0 ≤ T.re i x ∧ 1 ≤ T.pressure i x := by
  filter_upwards [((T.re_large i 0).eventually_ge_atTop 0).filter_mono (T.active_zone i e 0)] with x hx
  exact ⟨hx,(le_add_of_nonneg_right hx).trans (T.pressure_lower _ _)⟩
variable {T}
lemma PoleSmall.pressure {v : β × ℂ → ℝ} (h : T.PoleSmall i v) (hi : i < Fin.last n)
    (he : e ∈ Ioc (0:ℝ) 1) : ∃ D ≥ (0:ℝ),∀ᶠ x in T.points 0 (T.active i e),|v x| ≤ Real.exp (D*T.pressure i x) := by
  obtain ⟨N,h⟩ := h
  refine ⟨N+1,by positivity,?_⟩
  filter_upwards [(h 1 one_pos).filter_mono (T.active_annulus i 0 he),
    (T.here 0 (T.annulus i)).filter_mono (T.active_annulus i 0 he),T.pressure_pos i e] with x hx hv ht
  have hn : |x.2.im| ≠ 0 := by
    have hm := hv.1.2 _ hi
    change 1/4 ≤ |x.2.im| * _ at hm
    intro hz;rw [hz,zero_mul] at hm; norm_num at hm
  have hh : 1 ≤ |x.2.im|^N * Real.exp (N*costHeight i x.2) := by
    rw [costHeight,if_neg hi.ne,Real.exp_nat_mul,Real.exp_log (by positivity),← mul_pow]
    refine one_le_pow₀ ?_
    rw [mul_add,mul_one,mul_inv_cancel₀ hn]
    linarith [abs_nonneg x.2.im]
  refine (spend_height (abs_nonneg _) hh hx).trans (Real.exp_le_exp.mpr ?_)
  unfold Moving.pressure
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) ht.1,costHeight_nonneg i x.2]
variable (T) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
theorem freeze_priced (hr : ∀ z,L.Balanced bg z → F z = G (lowerPoint i z)) (hD : 0 ≤ D)
    (hh : ∀ᶠ x in T.points 0 (T.active i e),Bound G (lowerPoint i (T.point ord x))
      (Real.exp (-(D*T.pressure i x))) (Real.exp (C*T.pressure i x))) (N : ℕ) :
    ∃ r > 0,∃ E,∀ᶠ x in T.points 0 (T.active i e),
      L.FrozenAt bg i F (.holo G) N r (jetPrice i (T.point ord x) x.2 E) (T.point ord x) := by
  refine ⟨1,one_pos,|(N:ℝ)+1|+N*(N+1+D)+C,?_⟩
  filter_upwards [hh,T.pressure_pos i e] with x hb hp
  have ha := hb.hol _ (mem_closedBall_self (Real.exp_pos _).le)
  refine ⟨.of_forall fun _ w hw he => (hr w hw).trans (congrArg G he),ha.restrictScalars.contDiffAt,ha,rfl,?_,?_⟩
  · rw [jetPrice_mul (z := T.point ord x) hp.1]
    exact hb.exp_sum hD hp.2 le_rfl N
  change L.JetDamped _ _ _ (jetSize N (G-G) _)
  rw [sub_self]
  simpa [jetSize] using JetDamped.zero (L := L) (i := i) (z := T.point ord x) (r := 1)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Freeze.Pole
section -- module Hilbert16.Transfer.Residue.Rows
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}
namespace Small
variable {F} {R : Grid} (h : F.Small R) {H B T δ : ℝ} {n i j m : ℕ}
include h
public def degrees (_h : F.Small R) (i : ℕ) := Finset.range (⌊R.ω*i/(2*F.A)⌋₊+1)
lemma mem_degrees : m ∈ h.degrees i ↔ 2*F.A*m ≤ R.ω*i := by
  have hp := F.B.pos
  have hr := R.pos
  rw [degrees,Finset.mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (by positivity),
    le_div_iff₀ (by positivity),mul_comm (m:ℝ)]
lemma grouped (N B : ℕ) (f : Node → ℂ) :
    ∑ s ∈ R.cut F.B.pos (R.ω*N) (R.ω*B), f s =
      ∑ i ∈ Finset.range (N+1), ∑ m ∈ h.degrees i, ∑ j ∈ Finset.range (B+1), f (R.charge i j,m) := by
  let s := Finset.range (N+1)
  let t := fun i => (h.degrees i).product (Finset.range (B+1))
  let u : (Σ _ : ℕ, ℕ × ℕ) → Node := fun x => (R.charge x.1 x.2.2,x.2.1)
  have ha : ∀ x ∈ s.sigma t, u x ∈ R.cut F.B.pos (R.ω*N) (R.ω*B) := by
    rintro ⟨i,m,j⟩ he
    obtain ⟨hi,hm,hj⟩ := (show i ≤ N ∧ m ∈ h.degrees i ∧ j ≤ B by simpa [s,t] using he)
    exact (R.mem_cut _ _ _ _).mpr ⟨⟨_,_,rfl⟩,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) R.pos.le,
      by simpa [u] using mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) R.pos.le,h.mem_degrees.mp hm⟩
  have hi : Function.Injective u := by
    rintro ⟨i,m,j⟩ ⟨k,n,l⟩ he
    have e : R.charge i j = R.charge k l := congrArg Prod.fst he
    have e' : m=n := congrArg Prod.snd he
    have hj := congrArg R.shift e
    rw [R.shift_charge,R.shift_charge] at hj
    have hx : i=k := Nat.cast_injective (mul_left_cancel₀ R.pos.ne' (congrArg Prod.fst e))
    have hy : j=l := Nat.cast_injective (mul_left_cancel₀ R.pos.ne' hj)
    rw [hx,hy,e']
  have he : R.cut F.B.pos (R.ω*N) (R.ω*B) = (s.sigma t).image u := by
    ext ⟨a,m⟩
    rw [Finset.mem_image]
    constructor
    · intro hm
      obtain ⟨⟨i,j,rfl⟩,h₁,h₂,h₃⟩ := (R.mem_cut _ _ _ _).mp hm
      rw [R.shift_charge] at h₂
      have hi : i ≤ N := Nat.cast_le.mp (le_of_mul_le_mul_left h₁ R.pos)
      have hj : j ≤ B := Nat.cast_le.mp (le_of_mul_le_mul_left h₂ R.pos)
      have hm' : m ∈ h.degrees i := h.mem_degrees.mpr h₃
      exact ⟨⟨i,m,j⟩,by simp [s,t,hi,hj,hm'],rfl⟩
    rintro ⟨x,hx,h'⟩
    rw [← h']
    exact ha x hx
  rw [he,Finset.sum_image hi.injOn,Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_product _ _ _
public def prefactor (_h : F.Small R) (i m : ℕ) (c z : ℂ) := Complex.exp (-value (R.charge i 0) c*z)*z^m
lemma read_entry (i m j : ℕ) (c z : ℂ) (y : Y) :
    F.pole (R.charge i j,m) (c,y)*kernel (basis (R.charge i j,m)) (c,z) =
      h.prefactor i m c z*h.entry i m j ((c,h.damping (c*z)),y) := by
  have ht : Complex.exp (-value (R.charge i j) c*z) =
      Complex.exp (-value (R.charge i 0) c*z)*h.damping (c*z)^j := by
    rw [damping,← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    simp only [Grid.charge,value,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,Nat.cast_zero,Complex.ofReal_zero]
    ring
  rw [basis,Cluster.repeated,ht]
  unfold prefactor entry piece
  ring
theorem read (N B : ℕ) (c z : ℂ) (y : Y) :
    F.keep (R.cut F.B.pos (R.ω*N) (R.ω*B)) ((c,z),y) =
      ∑ i ∈ Finset.range (N+1), ∑ m ∈ h.degrees i, h.prefactor i m c z *
        ∑ j ∈ Finset.range (B+1), h.entry i m j ((c,h.damping (c*z)),y) := by
  rw [keep,h.grouped]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => h.read_entry i m j c z y
end Small
end Family
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Rows
section -- module Hilbert16.Transfer.Residue.Reserve
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}
namespace Small
variable {F} {R : Grid} (h : F.Small R) {H B T δ : ℝ} {n i j m : ℕ}
include h
lemma norm_damping (w) : ‖h.damping w‖ = Real.exp (-R.ω*w.re) := by
  simp [damping,Complex.norm_exp,Complex.mul_re]
public structure Reserve (n : ℕ) (δ : ℝ) (c w : ℂ) : Prop where
  good : R.Good c
  pos : 0 < δ
  angle : δ < |c.im|
  size : 4 ≤ R.ω*w.re
  affordable : h.price n δ c ≤ w.re/2
lemma polynomial (n : ℕ) : ∃ C ≥ (1:ℝ), ∀ z : ℂ, ‖z‖ ≠ 0 →
    h.scale n (2*‖z‖)⁻¹ ≤ C*(2+‖z‖) := by
  let C := 2+4*((n:ℝ)+1)/R.ω
  have hp := R.pos
  have hc : 2 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,by linarith,fun z hz => ?_⟩
  unfold scale Grid.costMore
  refine max_le ?_ (max_le ?_ ?_)
  · rw [inv_inv]; linarith [mul_le_mul_of_nonneg_right hc (norm_nonneg z)]
  · linarith [mul_le_mul_of_nonneg_right hc (norm_nonneg z),norm_nonneg z]
  rw [show 2*((n:ℝ)+1)/(R.ω*(2*‖z‖)⁻¹)=(C-2)*‖z‖ by unfold C; field_simp; ring]
  linarith [norm_nonneg z]
variable {h} {w : ℂ} (hr : h.Reserve n δ c w)
include hr
lemma Reserve.bound : h.ratio n δ (c,h.damping w) ≤ Real.exp (-R.ω*w.re/2) := by
  rw [ratio,h.norm_damping,← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hr.affordable R.pos.le]
lemma Reserve.mem : (c,h.damping w) ∈ h.field n δ := by
  refine ⟨hr.good,hr.angle,hr.bound.trans_lt ?_⟩
  rw [neg_mul,neg_div,Real.exp_neg,← one_div,one_div_lt_one_div (Real.exp_pos _) two_pos]
  linarith [Real.add_one_le_exp (R.ω*w.re/2),hr.size]
lemma Reserve.tail (hy : y ∈ J) (hn : 4*(R.ω*i) ≤ F.A*(n+1)) (m N : ℕ) :
    ‖h.packet i m ((c,h.damping w),y) - ∑ j ∈ Finset.range N, h.entry i m j ((c,h.damping w),y)‖ ≤
      2*h.factor n δ * Real.exp (-(N:ℝ)*R.ω*w.re/2) := by
  have he := h.tail hr.pos hn (x := ((c,h.damping w),y)) ⟨hr.mem,hy⟩ m N
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two h.factor_pos))
  have hp : 0 ≤ h.ratio n δ (c,h.damping w) := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  refine (pow_le_pow_left₀ hp hr.bound N).trans_eq ?_
  rw [← Real.exp_nat_mul]; congr 1; ring
end Small
end Family
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Reserve
section -- module Hilbert16.Transfer.Residue.Front
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}
namespace Grid
variable {A T : ℝ} (R : Grid)
public def limited (hA : 0 < A) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) : Cost A :=
  if hm : m=0 then free hA else ⟨m,B,hA,Nat.pos_of_ne_zero hm,hB⟩
lemma limited_value (hA : 0 < A) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    (limited hA m B hB).constant = B^m := by
  unfold limited
  split
  next h => simp [h]
  rfl
lemma limited_price (hA : 0 < A) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) (k : ℕ) :
    (limited hA m B hB).price k = margin A * (if k < m then B else 1) := by
  unfold limited
  split
  next h => simp [h,Cost.price,free]
  rfl
variable {R} {L : Letters I} {δ B : ℝ} {m : ℕ}
lemma Good.guard_zero (hc : R.Good c) (hA : 0 < A) (hd : 0 < δ) (hv : δ ≤ |c.im|)
    (hs : L.Generators R.S) (hp : L.Positive (height 0) (2*A)) (w : List I)
    (hu : u.1 = 0) (hh : ‖value u c‖ ≤ A*((m:ℝ)+1)/2) (hB : 1 ≤ B) (he : δ⁻¹ ≤ B) :
    (limited hA m B hB).Enough u c (L.costs w) := by
  intro l hl hu' hm
  obtain ⟨a,v,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hu')
  have hlen : 0 < v.length := by
    obtain ⟨b,hb,hb'⟩ := hm
    obtain ⟨k,hk⟩ := separate hu' hb hb'
    have hi : v.length=k.length+1 := by simpa using hk.length_eq
    omega
  obtain ⟨b,hb,hb'⟩ := hp.spread w a v hl
  change 2*A*v.length ≤ (value b 0).re at hb'
  simp only [value,mul_zero,add_zero,Complex.ofReal_re] at hb'
  have hq : 0 < A*v.length := by positivity
  have ht : A*v.length < b.1-u.1 := by linarith
  obtain ⟨k,hk⟩ := separate hu' hb (show b ≠ u by rintro rfl; linarith)
  have hlen : v.length=k.length+1 := by simpa using hk.length_eq
  refine ⟨⟨b,k,hk,?_⟩⟩
  let X := ‖value b c-value u c‖
  have hx : 0 ≤ X := norm_nonneg _
  have hg : A*v.length/2 ≤ X*(if k.length < m then B else 1) := by
    split_ifs with hj
    · have ha := across b u c
      rw [abs_of_pos (hq.trans ht)] at ha
      have h' : (A*v.length)*δ ≤ X := ((mul_le_mul ht.le hv hd.le (hq.trans ht).le).trans ha).trans
        (mul_le_of_le_one_right hx hc.one)
      have hv' : A*v.length ≤ X*δ⁻¹ := (le_div_iff₀ hd).mpr h'
      linarith [mul_le_mul_of_nonneg_left he hx]
    rw [mul_one]
    have hi : (m:ℝ)+1 ≤ v.length := by exact_mod_cast (show m+1 ≤ v.length by omega)
    have hs' := (hc.shape (hs.costs w _ (hl.subset hb))).1
    unfold X
    linarith [norm_sub_norm_le (value b c) (value u c),mul_le_mul_of_nonneg_left hi hA.le]
  have hj := mul_le_mul hg (le_max_right 1 (4/A)) (by positivity) ((by positivity : 0 ≤ A*v.length/2).trans hg)
  calc
    _ = A*v.length/2 * (4/A) := by rw [hlen,Nat.cast_add,Nat.cast_one]; field_simp; ring
    _ ≤ _ := hj.trans_eq (by rw [limited_price]; unfold X margin; ring)
end Grid
end Residue
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Front
section -- module Hilbert16.Transfer.Residue.First
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}
namespace Small
variable {F} {R : Grid} (h : F.Small R) {H B T δ : ℝ} {n i j m : ℕ}
include h
lemma front_bound (hc : R.Good c) (hd : 0 < δ) (hv : δ ≤ |c.im|) (hy : y ∈ J) (j n : ℕ) :
    ‖h.piece 0 0 j (c,y)‖ ≤ (∑' w,F.B.weightOf w)*Real.exp (R.ω*h.price n δ c)^j := by
  have hp := F.B.pos
  have hw := R.pos
  let a := R.charge 0 j
  let q := 2*‖c‖/F.A*(R.ω*j)
  let m := ⌊q⌋₊
  have hq : 0 ≤ q := by unfold q; positivity
  have he : a.1=0 := by simp [a,Grid.charge]
  have ht : ‖value a c‖ ≤ F.A*((m:ℝ)+1)/2 := by
    have hu : q < (m:ℝ)+1 := Nat.lt_floor_add_one q
    unfold q at hu
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp] at hu
    have hk := (hc.shape (show a ∈ R.S from ⟨_,_,rfl⟩)).2
    rw [he,show R.shift a = R.ω*j from R.shift_charge _ _] at hk
    linarith
  let B := h.scale n δ
  have hB : 1 ≤ B := h.scale_one
  let G := Grid.limited hp m B hB
  have hh (w : List I) : G.Enough a c (L.costs w) :=
    hc.guard_zero hp hd hv h.rates h.fast w he ht hB (le_max_left _ _)
  have hg : G.constant ≤ Real.exp (R.ω*h.price n δ c)^j := by
    rw [show G.constant=B^m from Grid.limited_value _ _ _ _,← Real.exp_log (zero_lt_one.trans_le hB),
      ← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp]
    change (m:ℝ)*Real.log B ≤ (j:ℝ)*(R.ω*(2*‖c‖/F.A*Real.log B))
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le hq) (Real.log_nonneg hB)).trans_eq (by unfold q; ring)
  have hb (w : List I) : ‖F.poleTerm (a,0) w (c,y)‖ ≤ G.constant*F.B.weightOf w := by
    simpa [poleTerm] using F.scale G hy w (by positivity) ((hh w).project 0).2
  have hf := (F.B.summable.mul_left _).of_norm_bounded hb
  have hb' := hf.hasSum.norm_le_of_bounded (F.B.summable.hasSum.mul_left _) hb
  simp only [piece,Nat.factorial_zero,Nat.cast_one,div_one]
  exact hb'.trans ((mul_le_mul_of_nonneg_right hg (tsum_nonneg F.B.wpos)).trans_eq (mul_comm _ _))
variable {h} {w : ℂ} (hr : h.Reserve n δ c w)
include hr
lemma Reserve.front (hy : y ∈ J) :
    ‖h.packet 0 0 ((c,h.damping w),y) - F.pole (0,0) (c,y)‖ ≤
      2*(∑' q,F.B.weightOf q)*Real.exp (-R.ω*w.re/2) := by
  let K := ∑' q,F.B.weightOf q
  let d := h.ratio n δ (c,h.damping w)
  have hd : 0 ≤ d := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hk : 0 ≤ K := tsum_nonneg F.B.wpos
  let x := ((c,h.damping w),y)
  have he (j : ℕ) : ‖h.entry 0 0 j x‖ ≤ K*d^j := by
    rw [entry,norm_mul,norm_pow,show d = Real.exp (R.ω*h.price n δ c)*‖h.damping w‖ from rfl,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.front_bound hr.good hr.pos hr.angle.le hy j n) (by positivity)
  have ht := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hu := (ht.summable.mul_left K).of_norm_bounded fun j => (he j).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hr.mem.2.2.le j) hk)
  have hv : h.entry 0 0 0 x = F.pole (0,0) (c,y) := by simp [entry,piece,x,Grid.charge,Prod.mk_zero_zero]
  change ‖h.packet 0 0 x-_‖ ≤ _
  rw [packet,← hu.sum_add_tsum_nat_add 1,Finset.sum_range_one,hv,add_sub_cancel_left]
  have hb (j : ℕ) : ‖h.entry 0 0 (j+1) x‖ ≤ (K*d)*(1/2:ℝ)^j := by
    refine (he _).trans ?_
    rw [pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hr.mem.2.2.le j) (mul_nonneg hk hd)
  have hs := ((summable_nat_add_iff 1).mpr hu).hasSum.norm_le_of_bounded (ht.mul_left _) hb
  refine hs.trans ?_
  change K*d*(1-1/2)⁻¹ ≤ 2*K*_
  rw [show (1-1/2:ℝ)⁻¹ = 2 by norm_num]
  linarith only [mul_le_mul_of_nonneg_left (show d ≤ _ from hr.bound) hk]
end Small
end Family
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.First
section -- module Hilbert16.Transfer.Residue.Leading
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}
namespace Small
variable {F} {R : Grid} (h : F.Small R) {H B T δ : ℝ} {n i j m : ℕ}
include h
variable {X : Type} {l' : Filter X} {C Z : X → ℂ} {u : X → Y}
  (hy : y ∈ J) (ho : Tendsto u l' (𝓝 y)) (hc : Tendsto C l' (𝓝 0))
include hy ho hc
lemma origin_limit (hz : ∀ᶠ x in l', R.Good (C x)) :
    Tendsto (fun x => F.pole (0,0) (C x,u x)) l' (𝓝 (F.zeroth y)) := by
  refine tendsto_tsum_of_dominated_convergence F.B.summable ?_ ?_
  · exact fun w => (center_term w (h.center_spread w) hy).1.continuousAt.tendsto.comp (hc.prodMk_nhds ho)
  filter_upwards [ho.eventually (F.openJ.mem_nhds hy),hz] with x hx he w
  exact (center_term w (he.spread h.rates h.fast w) hx).2
theorem leading_limit (hw : Tendsto (fun x => (Z x).re) l' atTop)
    (hz : ∀ᶠ x in l', ∃ δ : ℝ, h.Reserve n δ (C x) (Z x)) :
    Tendsto (fun x => h.packet 0 0 ((C x,h.damping (Z x)),u x)) l' (𝓝 (F.zeroth y)) := by
  have hs := h.origin_limit hy ho hc (hz.mono fun _ he => he.choose_spec.good)
  have hd : Tendsto (fun x => h.packet 0 0 ((C x,h.damping (Z x)),u x)-F.pole (0,0) (C x,u x)) l' (𝓝 0) := by
    have hv := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hw.const_mul_atTop (half_pos R.pos)))).const_mul (2*(∑' w,F.B.weightOf w))
    rw [mul_zero] at hv
    refine squeeze_zero_norm' ?_ hv
    filter_upwards [ho.eventually (F.openJ.mem_nhds hy),hz] with x hx he
    exact (he.choose_spec.front hx).trans_eq (by dsimp; congr 2; ring)
  simpa only [sub_add_cancel,zero_add] using hd.add hs
end Small
end Family
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Leading
section -- module Hilbert16.Transfer.Residue.Jet
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}
namespace Small
variable {F} {R : Grid} (h : F.Small R) {H B T δ : ℝ} {n i j m : ℕ}
include h
open Slow
variable {e : ℝ}
public def mult (_h : F.Small R) (n : ℕ) (e : ℝ) := R.factor n^n * Real.exp (e*(1+|L.damp.2|))
public def speed (_h : F.Small R) (e : ℝ) := 4/(R.unit * e)
public def total (n : ℕ) (e : ℝ) := h.mult n e * ∑' w,F.B.weightOf w
lemma mult_pos (n) (e) : 0 < h.mult n e :=
  mul_pos (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _) (Real.exp_pos _)
lemma total_pos (n) (e) : 0 ≤ h.total n e := mul_nonneg (h.mult_pos n e).le (tsum_nonneg F.B.wpos)
public def jetWord (n i m j d : ℕ) (w : List I) (y : Y) := F.amp w y * Taylor.term (h.filled n i m j w) d
public def jet (n i m j d : ℕ) (y : Y) := ∑' w,h.jetWord n i m j d w y
variable (he : F.Reach e)
include he
lemma speed_pos : 0 < h.speed e := div_pos (by norm_num) (mul_pos R.unit_pos he.pos)
lemma cost_jet (hy : y ∈ J) (n d : ℕ) (w : List I) :
    ‖F.amp w y‖ * h.massBound n w * (4 / R.disc L w)^d ≤
      Gevrey.major (h.mult n e) (h.speed e) d * F.B.weightOf w := by
  have hp : 0 ≤ R.factor n := zero_le_one.trans (le_max_left _ _)
  have hr := R.unit_pos
  have ht := mul_le_mul_of_nonneg_left (he.moment hy w d) (show 0 ≤ R.factor n^n * (4/R.unit)^d by positivity)
  unfold massBound Grid.disc Gevrey.major mult speed
  rw [div_div_eq_mul_div]
  calc
    _ = R.factor n ^ n * (4 / R.unit) ^ d * (‖F.amp w y‖ * (F.M ^ w.length / ↑w.length.factorial) * L.mass w ^ d) := by simp only [div_pow,mul_pow]; ring
    _ ≤ _ := ht
    _ = _ := by simp only [div_pow,mul_pow]; ring
variable (hi : R.ω*i ≤ F.A*n)
include hi
lemma jetWord_bound (hy : y ∈ J) (m j d : ℕ) (w : List I) :
    ‖h.jetWord n i m j d w y‖ ≤ Gevrey.major (h.mult n e) (h.speed e) d * F.B.weightOf w := by
  have hp := h.massBound_pos n w
  have hr := R.disc_pos L w
  rw [jetWord,norm_mul]
  refine (mul_le_mul_of_nonneg_left ((h.filled_disc hi m j w).coefficient d) (norm_nonneg _)).trans ?_
  refine le_trans ?_ (h.cost_jet he hy n d w)
  rw [div_pow,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))
lemma jet_sum (hy : y ∈ J) (m j d : ℕ) :
    HasSum (fun w => h.jetWord n i m j d w y) (h.jet n i m j d y) :=
  ((F.B.summable.mul_left _).of_norm_bounded (h.jetWord_bound he hi hy m j d)).hasSum
lemma jet_bound (hy : y ∈ J) (m j d : ℕ) : ‖h.jet n i m j d y‖ ≤ Gevrey.major (h.total n e) (h.speed e) d := by
  refine ((h.jet_sum he hi hy m j d).norm_le_of_bounded (F.B.summable.hasSum.mul_left _) (h.jetWord_bound he hi hy m j d)).trans_eq ?_
  unfold Gevrey.major total; ring
lemma jet_hol (m j d : ℕ) : AnalyticOnNhd ℂ (h.jet n i m j d) J :=
  AnalyticSeries.on_open F.openJ (F.B.summable.mul_left _)
    (fun w _ hy => (F.amp_hol hy w).mul analyticAt_const) (fun w _ hy => h.jetWord_bound he hi hy m j d w)
theorem jet_error (hy : y ∈ J) (m j d : ℕ) (hc : c ≠ 0) (ho : ‖c‖ ≤ 1) (hv : Grid.vertical c) :
    ‖c^n*h.piece i m j (c,y) - ∑ k ∈ Finset.range d,h.jet n i m j k y*c^k‖ ≤
      Gevrey.major (2*h.total n e) (h.speed e*‖c‖) d := by
  have ha := (h.filled_sum hi hy m j hc ho hv).sub
    (hasSum_sum (s := Finset.range d) (fun k _ => (h.jet_sum he hi hy m j k).mul_right (c^k)))
  refine (ha.norm_le_of_bounded (F.B.summable.hasSum.mul_left (Gevrey.major (2*h.mult n e) (h.speed e*‖c‖) d)) ?_).trans_eq ?_
  · intro w
    have hb := (h.filled_disc hi m j w).globally (h.filled_vertical hi m j w hc ho hv) d
    simp only [jetWord,mul_assoc,← Finset.mul_sum,← mul_sub,norm_mul]
    refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ?_
    have hu := mul_le_mul_of_nonneg_right (h.cost_jet he hy n d w) (show 0 ≤ 2*‖c‖^d by positivity)
    convert hu using 1 <;> simp only [Gevrey.major,mul_pow,div_pow] <;> ring
  unfold Gevrey.major total; ring
end Small
end Family
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Jet
section -- module Hilbert16.Transfer.Residue.Series
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
open scoped Classical
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}
namespace Small
variable {F} {R : Grid} (h : F.Small R) {H B T δ : ℝ} {n i j m : ℕ}
include h
open Slow Metric
variable {e : ℝ} {D : ℂ}
public def jetEntry (n i m d j : ℕ) (x : ℂ × Y) := h.jet n i m j d x.2 * x.1^j
public def jetPacket (n i m d : ℕ) (x : ℂ × Y) := ∑' j,h.jetEntry n i m d j x
omit h in
private lemma geometric : HasSum (fun j : ℕ => (1/2:ℝ)^j) 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
  norm_num
omit h in
private lemma damp_bound {C : ℝ} {a : ℂ} (hD : ‖D‖ ≤ 1/2) (ha : ‖a‖ ≤ C) (j : ℕ) :
    ‖a*D^j‖ ≤ C*(1/2:ℝ)^j := by
  rw [norm_mul,norm_pow]
  exact mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) hD _) (by positivity) ((norm_nonneg _).trans ha)
variable (he : F.Reach e) (hi : R.ω*i ≤ F.A*n)
include he hi
lemma jetPacket_sum (hy : y ∈ J) (hD : ‖D‖ ≤ 1/2) (m d : ℕ) :
    HasSum (fun j => h.jetEntry n i m d j (D,y)) (h.jetPacket n i m d (D,y)) :=
  ((geometric.summable.mul_left _).of_norm_bounded (fun j => damp_bound hD (h.jet_bound he hi hy m j d) j)).hasSum
lemma jetPacket_hol (m d : ℕ) :
    AnalyticOnNhd ℂ (h.jetPacket n i m d) (ball 0 (1/2) ×ˢ J) :=
  AnalyticSeries.on_open (isOpen_ball.prod F.openJ) (geometric.summable.mul_left _)
    (fun j _ hx => ((h.jet_hol he hi m j d _ hx.2).comp_of_eq analyticAt_snd rfl).mul (analyticAt_fst.pow j))
    (fun j _ hx => damp_bound (mem_ball_zero_iff.mp hx.1).le (h.jet_bound he hi hx.2 m j d) j)
lemma jetPacket_bound (hy : y ∈ J) (hD : ‖D‖ ≤ 1/2) (m d : ℕ) :
    ‖h.jetPacket n i m d (D,y)‖ ≤ Gevrey.major (2*h.total n e) (h.speed e) d := by
  refine ((h.jetPacket_sum he hi hy hD m d).norm_le_of_bounded (geometric.mul_left _)
    (fun j => damp_bound hD (h.jet_bound he hi hy m j d) j)).trans_eq ?_
  unfold Gevrey.major; ring
variable (hy : y ∈ J) (hD : ‖D‖ ≤ 1/2) (hc : c ≠ 0) (ho : ‖c‖ ≤ 1) (hv : Grid.vertical c)
include hy hD hc ho hv
lemma packet_sum (m : ℕ) :
    HasSum (fun j => c^n*h.entry i m j ((c,D),y)) (c^n*h.packet i m ((c,D),y)) := by
  have hh (j) : ‖c^n*h.entry i m j ((c,D),y)‖ ≤ (2*h.total n e)*(1/2:ℝ)^j := by
    have ha := h.jet_error he hi hy m j 0 hc ho hv
    simp only [Finset.range_zero,Finset.sum_empty,sub_zero,Gevrey.major,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one] at ha
    rw [entry,← mul_assoc]
    exact damp_bound hD ha j
  simpa only [packet,tsum_mul_left] using ((geometric.summable.mul_left _).of_norm_bounded hh).hasSum
theorem packet_error (m d : ℕ) :
    ‖c^n*h.packet i m ((c,D),y) - ∑ k ∈ Finset.range d,h.jetPacket n i m k (D,y)*c^k‖ ≤
      Gevrey.major (4*h.total n e) (h.speed e*‖c‖) d := by
  have ha := (h.packet_sum he hi hy hD hc ho hv m).sub
    (hasSum_sum (s := Finset.range d) (fun k _ => (h.jetPacket_sum he hi hy hD m k).mul_right (c^k)))
  refine (ha.norm_le_of_bounded (geometric.mul_left (Gevrey.major (2*h.total n e) (h.speed e*‖c‖) d)) ?_).trans_eq ?_
  · intro j
    have ht := damp_bound hD (h.jet_error he hi hy m j d hc ho hv) j
    rw [sub_mul,Finset.sum_mul] at ht
    simpa only [entry,jetEntry,mul_assoc,mul_comm,mul_left_comm] using ht
  unfold Gevrey.major; ring
end Small
end Family
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Residue.Series
section -- module Hilbert16.Transfer.Slopes.Model
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
public structure SmallSlope {r : Fin (n+1)} (V : L.View bg J r) {I : Type} {M : Cluster.Letters I}
    (F : Cluster.Family M J) where
  s : Fin (n+1)
  lt : s < r
  dep : L.dep s
  D : V.Clock
  E : V.Clock
  ρ : ℝ
  σ : ℝ
  rate : 0 < ρ
  slow : 0 < σ
  R : Cluster.Residue.Grid
  admits : F.Small R
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
public def Q := P.D.high r P.ρ
public def W := P.E.high P.s P.σ
public def slope (x : Point n Y) := P.W x/P.Q x
public def coords (x : Point n Y) := ((P.slope x,P.Q x),x.2)
public def value := F.endpt ∘ P.coords
public def Safe (A : ℝ) := 0 < A ∧ P.D.mass/A < P.ρ/2 ∧ P.E.mass/A < P.σ/2 ∧ 16*P.σ*P.R.K < A*P.ρ
lemma safe : ∀ᶠ A in atTop, P.Safe A := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (P.D.mass/(P.ρ/2)),
    eventually_gt_atTop (P.E.mass/(P.σ/2)),eventually_gt_atTop (16*P.σ*P.R.K/P.ρ)] with A hA hD hE h
  rw [div_lt_iff₀ (half_pos P.rate)] at hD
  rw [div_lt_iff₀ (half_pos P.slow)] at hE
  exact ⟨hA,(div_lt_iff₀ hA).mpr (by rwa [mul_comm]),(div_lt_iff₀ hA).mpr (by rwa [mul_comm]),
    (div_lt_iff₀ P.rate).mp h⟩
public def unit (x : Point n Y) := (P.W x/x.1 P.s)/(P.Q x/x.1 r)
public def ratio (x : Point n Y) := x.1 P.s/x.1 r
lemma factor (x : Point n Y) (hs : x.1 P.s ≠ 0) (hr : x.1 r ≠ 0) :
    P.slope x=P.unit x*P.ratio x := by
  unfold slope unit ratio
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  calc
    _ = P.W x*(P.Q x)⁻¹ * ((x.1 P.s)⁻¹*x.1 P.s)*(x.1 r*(x.1 r)⁻¹) := by simp [hs,hr]
    _ = _ := by ring
omit [m.NeBot] in
lemma factor_at (x : β × ℂ) : T.eval ord P.slope x=T.eval ord P.unit x*T.eval ord P.ratio x :=
  P.factor _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
omit [m.NeBot] in
lemma ratio_zero : Tendsto (T.eval ord P.ratio) (T.points 0 (T.zone r)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [(T.modulus_order P.lt (half_pos he) 0).filter_mono (T.sectors 0 r)] with x hx
  change dist (T.Z P.s x/T.Z r x) 0 < _
  rw [dist_zero_right,norm_div,← T.modulus_eq,← T.modulus_eq]
  exact ((div_le_iff₀ (show 0 < T.modulus r x from Real.exp_pos _)).mpr hx).trans_lt (half_lt_self he)
variable (h : T.Inputs bg J K ord)
include h
lemma normalized : Tendsto (T.eval ord P.unit) (T.points 0 (T.zone r)) (𝓝 ((P.σ/P.ρ:ℝ):ℂ)) := by
  have ht := (P.E.high_tends (ρ := P.σ) (s := P.s) h).mono_left (T.zone_le P.lt.le 0)
  rw [Complex.ofReal_div]
  exact ht.div (P.D.high_tends (ρ := P.ρ) (s := r) h) (by simp [P.rate.ne'])
lemma small : Tendsto (T.eval ord P.slope) (T.points 0 (T.zone r)) (𝓝 0) := by
  have ht := (P.normalized h).mul (P.ratio_zero (T := T) (ord := ord))
  rw [mul_zero] at ht
  exact ht.congr' (.of_forall fun _ => (P.factor_at _).symm)
lemma good : ∀ᶠ x in T.points 0 (T.zone r), P.R.Good (T.eval ord P.slope x) := by
  have ht := P.normalized h
  have hu := div_pos P.slow P.rate
  have he := (Complex.continuous_re.continuousAt.tendsto.comp ht).eventually_const_lt hu
  have hd := (Complex.continuous_im.continuousAt.abs.tendsto.comp ht).eventually_lt (ht.norm.div_const 8)
    (by simp only [Complex.ofReal_im,abs_zero,Complex.norm_real,Real.norm_of_nonneg hu.le]; exact div_pos hu (by norm_num))
  have ha := ((P.small h).norm.const_mul P.R.K).eventually_lt_const (by simp : P.R.K*‖(0:ℂ)‖ < 1/8)
  filter_upwards [ha,he,hd,(T.tilt_pos P.lt 0).filter_mono (T.sectors 0 r)] with x ha he hd hv
  refine ⟨ha,?_⟩
  let u := T.eval ord P.unit x
  let v := T.eval ord P.ratio x
  change 0 < u.re at he
  change |u.im| < ‖u‖/8 at hd
  change 0 ≤ v.re at hv
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr (div_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
  rw [P.factor_at]
  change -‖u*v‖/8 < (u*v).re
  rw [norm_mul,Complex.mul_re]
  have hi := (le_abs_self (u.im*v.im)).trans_eq (abs_mul _ _)
  linarith [mul_nonneg he.le hv,mul_lt_mul_of_pos_right hd hv',
    mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm v) (abs_nonneg u.im)]
end SmallSlope
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Slopes.Model
section -- module Hilbert16.Transfer.Slopes.Region
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
variable (h : T.Inputs bg J K ord) (hs : P.Safe A)
include h hs
lemma largeShape : ∀ᶠ x in T.points 0 (T.zone r),
    View.Clock.Shape P.ρ (T.modulus r x) (T.cosine r x) (T.eval ord P.Q x) :=
  P.D.shape h le_rfl hs.1 P.rate hs.2.1
lemma slowShape : ∀ᶠ x in T.points 0 (T.zone r),
    View.Clock.Shape P.σ (T.modulus P.s x) (T.cosine P.s x) (T.eval ord P.W x) :=
  (P.E.shape h P.lt.le hs.1 P.slow hs.2.2.1).filter_mono (T.zone_le P.lt.le 0)
lemma lower : ∀ᶠ x in T.points 0 (T.zone r), P.ρ/2*T.re r x ≤ (T.eval ord P.Q x).re :=
  (P.largeShape h hs).mono (fun x ht => by rw [T.radial]; exact ht.lower)
lemma diverges : Tendsto (fun x => (T.eval ord P.Q x).re) (T.points 0 (T.zone r)) atTop :=
  tendsto_atTop_mono' _ (P.lower h hs) ((T.re_large r 0).const_mul_atTop (half_pos P.rate))
lemma delayed : Tendsto (fun x => (T.eval ord P.W x).re) (T.points 0 (T.zone r)) atTop := by
  refine tendsto_atTop_mono' _ ?_ (((T.re_large P.s 0).mono_left (T.zone_le P.lt.le 0)).const_mul_atTop (half_pos P.slow))
  filter_upwards [P.slowShape h hs] with x ht
  rw [T.radial]
  exact ht.lower
lemma spread : ∀ᶠ x in T.points 0 (T.zone r), P.R.K*(T.eval ord P.W x).re < (T.eval ord P.Q x).re/4 := by
  have hn : ∀ᶠ x in T.points 0 (T.zone r), ∀ j ∈ Finset.Iio r, 0 ≤ T.re j x :=
    (eventually_all_finset _).mpr fun j hj =>
      ((T.re_large _ _).eventually_ge_atTop 0).filter_mono (T.zone_le (Finset.mem_Iio.mp hj).le 0)
  filter_upwards [P.lower h hs,P.slowShape h hs,T.buffer _ _,hn] with x ht hw hb hn
  have he : A*T.re P.s x ≤ T.re r x :=
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum hn (Finset.mem_Iio.mpr P.lt)) hs.1.le).trans hb
  have hh := hw.upper
  rw [← T.radial] at hh
  have hv : 0 < T.re P.s x := by rw [T.radial]; exact mul_pos hw.size hw.phase
  linarith only [ht,mul_lt_mul_of_pos_right hs.2.2.2 hv,mul_le_mul_of_nonneg_left he P.rate.le,
    mul_le_mul_of_nonneg_left hh P.R.kpos.le]
lemma domain : One.Domain (T.points 0 (T.zone r)) (T.eval ord P.Q) :=
  P.D.high_domain h hs.1 (hs.2.1.trans (half_lt_self P.rate))
lemma ratio_mul : ∀ᶠ x in T.points 0 (T.zone r), T.eval ord P.slope x*T.eval ord P.Q x = T.eval ord P.W x :=
  (P.largeShape h hs).mono fun _ ht => div_mul_cancel₀ _ ht.ne
theorem region : ∀ᶠ x in T.points 0 (T.zone r),
    P.R.Zone F.A ((T.eval ord P.Q x).re/32) (T.eval ord P.slope x) (T.eval ord P.Q x) := by
  have hp := F.B.pos
  filter_upwards [P.largeShape h hs,P.slowShape h hs,P.spread h hs,
    (T.cosine_order P.lt 0).filter_mono (T.sectors 0 _),P.good h,
    (P.domain h hs).cone.eventually_gt_atTop (128/F.A),P.ratio_mul h hs] with x hv hw he ht hc hd hm
  let z := T.eval ord P.Q x
  have hh := hv.angle hw (H := 1/16) (by norm_num) (by linarith [ht.2])
  change 1/16*z.re*‖T.eval ord P.slope x‖ ≤ _ at hh
  refine ⟨hc,by linarith [hv.first],by linarith [hv.first],?_,by rwa [hm],?_⟩
  · rw [hm]; linarith [hw.first]
  change ‖z‖ < Real.exp (z.re/32*F.A/4)
  change 128/F.A < z.re/Real.log (2+‖z‖) at hd
  rw [div_lt_div_iff₀ hp (Real.log_pos (by linarith [norm_nonneg z]))] at hd
  have ha := Real.exp_lt_exp.mpr (show Real.log (2+‖z‖)<z.re/32*F.A/4 by linarith)
  rw [Real.exp_log (by positivity)] at ha
  linarith
variable {edge : Filter (β × ℂ)} (he : T.Border r edge)
include he
theorem turn (H : ℝ) (hH : 0 ≤ H) : ∀ᶠ x in edge,
    H*(T.eval ord P.Q x).re*‖T.eval ord P.slope x‖ ≤ (T.eval ord P.W x).re := by
  have ht := he.zone
  filter_upwards [(P.largeShape h hs).filter_mono ht,(P.slowShape h hs).filter_mono ht,
    he.turn P.lt (16*H)] with x hv hw hd
  exact hv.angle hw hH hd
theorem transverse : ∀ᶠ x in edge,
    1 ≤ |(T.eval ord P.slope x).im| * ‖T.eval ord P.Q x‖ := by
  have ht := he.zone
  filter_upwards [P.turn h hs he 2 (by norm_num), (P.ratio_mul h hs).filter_mono ht,
    ((P.delayed h hs).eventually_ge_atTop 2).filter_mono ht,(P.largeShape h hs).filter_mono ht] with x h₁ h₂ h₃ h₄
  let z := T.eval ord P.Q x
  let c := T.eval ord P.slope x
  have hv := (neg_le_abs (c.im*z.im)).trans_eq (abs_mul _ _)
  have hw := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Complex.abs_re_le_norm c)) h₄.first.le
  have hh := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (abs_nonneg c.im)
  rw [← h₂,Complex.mul_re] at h₁ h₃
  dsimp only [z,c] at hv hw hh
  linarith only [hv,hw,hh,h₁,h₃]
end SmallSlope
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Slopes.Region
end
namespace H16_SM
open scoped Classical Topology
public def m22 : Prop := type_of% @Hilbert16.Flags.Layout.View.Clock.Shape.norm_pos
end H16_SM
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := H16CutA → H16_SM.m22
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → H16_SM.m5 → H16_SM.m6 → H16_SM.m7 → H16_SM.m8 → H16_SM.m9 → H16_SM.m10 → H16_SM.m11 → H16_SM.m12 → H16_SM.m13 → H16_SM.m14 → H16_SM.m15 → H16_SM.m16 → H16_SM.m17 → H16_SM.m18 → H16_SM.m19 → H16_SM.m20 → H16_SM.m21 → H16_SM.m22 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 => h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 (h1 hc)
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
