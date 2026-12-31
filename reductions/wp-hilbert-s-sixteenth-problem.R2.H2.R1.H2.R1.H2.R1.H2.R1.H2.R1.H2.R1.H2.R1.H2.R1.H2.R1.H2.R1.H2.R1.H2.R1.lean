import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); v2[13] wrapped on R_A. -/
section
variable [_ca : H16CutA]
section
open scoped Classical Topology
open Hilbert16 Set Function Topology MeasureTheory
namespace Hilbert16.Flags
private theorem disc_in_window : ∀ {B : Real} {z : Complex},LE.le (Neg.neg B) (Complex.re z) → LE.le (abs (Complex.im z)) (1 / 2 : Real) → LE.le (Metric.closedBall z (1 / 4 : Real)) (window B) := @H16CutA.t406 _ca
private theorem iteratedDeriv_line : ∀ {f : Complex → Complex} {s : Real → Complex} {e : Complex} {v : Real},(∀ (t : Real),HasDerivAt s e t) → AnalyticAt Complex f (s v) → ∀ (k : Nat),Eq (iteratedDeriv k (comp f s) v) (HMul.hMul (HPow.hPow e k) (iteratedDeriv k f (s v))) := @H16CutA.t409 _ca
@[simp] private theorem point_zero : ∀ (u : Real),Eq (point u (0 : Real)) (Complex.ofReal u) := @H16CutA.t413 _ca
private theorem slab_width : ∀ {β : Type} {g : Filter β} {w : β → Real},Filter.Eventually (fun (p : Prod β Real) => LE.le (abs (Prod.snd p)) (w (Prod.fst p))) (slab g w) := @H16CutA.t416 _ca
end Hilbert16.Flags
namespace Hilbert16.Flags.Layout
private theorem extent_pos : ∀ (M : Real),LT.lt (0 : Real) (extent M) := @H16CutA.t338 _ca
private theorem forward_estimate : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {i r : Fin (HAdd.hAdd n (1 : Nat))} [Filter.NeBot l] (B M C : Real) (k : Nat),LE.le i r → Exists fun (K : Real) => And (LT.lt (0 : Real) K) (∀ (ε : Real),GT.gt ε (0 : Real) → Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex),Holo L B M b → ∀ (s : Complex),Membership.mem (angularStrip L a b r B C) s → Flags.Estimate (path L a b i) s (realPath L a b i (Complex.re s)) (rate L a b i (Complex.re s)) k K ε) l) := @H16CutA.t342 _ca
private theorem forward_smooth : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) (B M : Real),Ray.Smooth (forward L B M) := @H16CutA.t345 _ca
private theorem holomorphic_strip : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) [Filter.NeBot l] (B M C : Real) (i : Fin (HAdd.hAdd n (1 : Nat))),Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex),Holo L B M b → ∀ (u : Real),LE.le (Neg.neg B) u → ∀ (v : Real),LE.le (abs v) (HDiv.hDiv C (rate L a b i u)) → And (Membership.mem (Flags.window B) (Flags.point u v)) (And (LT.lt (0 : Real) (Complex.re (path L a b i (Flags.point u v)))) (∀ (j : Fin (HAdd.hAdd n (1 : Nat))),LE.le j i → AnalyticAt Complex (path L a b j) (Flags.point u v)))) l := @H16CutA.t348 _ca
private theorem packets_iff : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {B M : Real} {P : Packet L B M → Prop},Iff (Filter.Eventually (fun (p : Packet L B M) => P p) (packets L B M)) (Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex) (h : Holo L B M b) (u : Real) (hu : LE.le (Neg.neg B) u),P { fst := a,snd := { fst := ⟨b,h⟩,snd := ⟨u,hu⟩ } }) l) := @H16CutA.t350 _ca
private theorem path_conj : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {s : Complex} (a : α),(∀ (i : Fin (HAdd.hAdd n (1 : Nat))),dep L i → Eq (b i (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (b i s))) → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Eq (path L a b i (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (path L a b i s)) := @H16CutA.t354 _ca
private theorem rule_conj : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) (a : α) (i : Fin (HAdd.hAdd n (1 : Nat))) (b s : Complex) (F : Fin (HAdd.hAdd n (1 : Nat)) → Complex),Eq (rule L a i (DFunLike.coe (starRingEnd Complex) b) (DFunLike.coe (starRingEnd Complex) s) (comp (DFunLike.coe (starRingEnd Complex)) F)) (DFunLike.coe (starRingEnd Complex) (rule L a i b s F)) := @H16CutA.t355 _ca
private theorem slab_of_defect : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {B W K : Real} {i : Fin (HAdd.hAdd n (1 : Nat))},LT.lt (0 : Real) W → LE.le (0 : Real) K → LE.le (HMul.hMul (HMul.hMul (HMul.hMul Maximum.correctionConstant K) (Real.exp (HAdd.hAdd B (1 : Real)))) (HAdd.hAdd (1 : Real) (HMul.hMul (2 : Real) (HAdd.hAdd W (1 : Real))))) (1 / 2 : Real) → (∀ (u : Real),LE.le (Neg.neg B) u → LT.lt (0 : Real) (rate L a b (prev i) u)) → (∀ (z : Complex),LE.le (Neg.neg B) (Complex.re z) → LE.le (HMul.hMul (HMul.hMul (4 : Real) (abs (Complex.im z))) (rate L a b (prev i) (Complex.re z))) (1 : Real) → LE.le (abs (Complex.im (path L a b (prev i) z))) (1 / 2 : Real)) → (∀ (u : Real),LE.le (Neg.neg (HAdd.hAdd B (1 : Real))) u → And (LE.le (1 : Real) (rate L a b i u)) (ContinuousAt (rate L a b i) u)) → (∀ (z : Complex),Membership.mem (angularStrip L a b i (HAdd.hAdd B (1 : Real)) (HAdd.hAdd W (1 : Real))) z → And (ContDiffAt Real (1 : WithTop ENat) (path L a b i) z) (LE.le (Norm.norm (CauchyGreen.dbar (path L a b i) z)) (HMul.hMul K (Real.exp (Neg.neg (Complex.re z)))))) → (∀ (z : Complex),Membership.mem (angularStrip L a b i B W) z → And (LE.le (abs (HSub.hSub (Complex.re (path L a b i z)) (realPath L a b i (Complex.re z)))) (1 / 2 : Real)) (LE.le (abs (HSub.hSub (Complex.im (path L a b i z)) (HMul.hMul (Complex.im z) (rate L a b i (Complex.re z))))) (1 / 2 : Real))) → Exists fun (ψ : Complex → Complex) => SlabData L a b i (Flags.envelope (Neg.neg B) (rate L a b (prev i))) ψ (Neg.neg B) W := @H16CutA.t357 _ca
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout.Fixed
private theorem pos : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {M : Real} {L : Flags.Layout f l n},Flags.Layout.Fixed L M → LT.lt (0 : Real) M := @H16CutA.t222 _ca
end Hilbert16.Flags.Layout.Fixed
namespace Hilbert16.Flags.Layout.Ray.Smooth
private theorem D_grows : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g},Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Filter.Tendsto (Flags.Layout.Ray.D R i) g Filter.atTop := @H16CutA.t281 _ca
private theorem angular : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Flags.Layout.Ray.Angular R w i := @H16CutA.t285 _ca
private theorem rates : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g},Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Layout.Ray.Rates R i := @H16CutA.t295 _ca
private theorem width : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → ∀ (C : Real) (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Width g (fun (a : β) => HDiv.hDiv C (Flags.Layout.Ray.D R i a)) (Flags.Layout.Ray.D R i) := @H16CutA.t304 _ca
end Hilbert16.Flags.Layout.Ray.Smooth
namespace Hilbert16.Flags.Layout.ShapeGeometry
private theorem at_height : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real},Flags.Layout.ShapeGeometry L a b i B C A K ε → ∀ {u : Real},LE.le (Neg.neg B) u → Flags.SideSegment (Flags.Layout.phase L a b i u) (Flags.Layout.sideRe L a b i A K u) C (Flags.Layout.rate L a b i u) ε := @H16CutA.t319 _ca
end Hilbert16.Flags.Layout.ShapeGeometry
namespace Hilbert16.Flags.Vertical
private theorem angle_error : ∀ {β : Type} {g : Filter β} {w x d : β → Real} {F : Flags.VPath β},Flags.Vertical g w F x d → Flags.Width g w d → Filter.Tendsto (fun (p : Prod β Real) => HSub.hSub (Complex.im (Flags.sample F p)) (HMul.hMul (Prod.snd p) (d (Prod.fst p)))) (Flags.slab g w) (nhds (0 : Real)) := @H16CutA.t392 _ca
private theorem real_error : ∀ {β : Type} {g : Filter β} {w : β → Real} {F : Flags.VPath β} {x d : β → Real},Flags.Vertical g w F x d → (Asymptotics.IsBigO g (HMul.hMul w d) fun (x : β) => (1 : Real)) → Filter.Tendsto (fun (p : Prod β Real) => HSub.hSub (Complex.re (Flags.sample F p)) (x (Prod.fst p))) (Flags.slab g w) (nhds (0 : Real)) := @H16CutA.t398 _ca
end Hilbert16.Flags.Vertical
namespace Hilbert16.Flags.Exponent
private theorem inj {n : ℕ} {x y : Exponent (n + 1)} (h : head x = head y) (k : tail x = tail y) : x = y := by rw [← cons_head_tail x, ← cons_head_tail y, h, k]
end Hilbert16.Flags.Exponent
end
section -- module Hilbert16.Flags.Drifting.Envelope
noncomputable section
open Filter Function Set Complex Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ}
  {i : Fin (n+1)} {B A K : ℝ} {z : ℂ}
namespace BandScope
variable (h : L.BandScope a b i B A K)
include h
lemma closure_envelope : closure (envelope (-B) (L.rate a b i)) ⊆ L.angularStrip a b i (B+1) 2 := by
  let c := fun u => 2/L.rate a b i (max (-(B+1)) u)
  have hc : Continuous c := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    have ht := le_max_left (-(B+1)) u
    exact continuousAt_const.div ((h.rate _ ht).continuousAt.comp
      (continuous_const.max continuous_id).continuousAt) (by linarith [h.large ht])
  have hg : L.angularStrip a b i (B+1) 2 = {z | -(B+1) ≤ z.re} ∩ {z | |z.im| ≤ c z.re} := by
    ext z
    change (_ ∧ _) ↔ (_ ∧ _)
    refine and_congr_right fun hz => ?_
    simp only [mem_ofPred_eq,c,max_eq_right hz]
  refine closure_minimal envelope_closed ?_
  rw [hg]
  exact (isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_im.abs (hc.comp continuous_re))
lemma symmetric_values (hz : z ∈ L.angularStrip a b i (B+1) 2) :
    |(L.path a b i z).im| = L.phase a b i z.re |z.im| ∧
    (L.sideFn a b i A K z).re = L.sideRe a b i A K z.re |z.im| := by
  have hv := (h.interval z.re hz.1).turn.angle_nonneg ⟨abs_nonneg _,hz.2⟩
  rcases le_total 0 z.im with he|he
  · simp only [abs_of_nonneg he,phase,sideRe,point_re_im] at hv ⊢
    exact ⟨abs_of_nonneg hv,True.intro⟩
  obtain ⟨hf,hs⟩ := h.symm z hz
  simp only [abs_of_nonpos he,phase,sideRe,point_neg,point_re_im,hf,hs,conj_im,conj_re] at hv ⊢
  exact ⟨abs_of_nonpos (neg_nonneg.mp hv),True.intro⟩
lemma sector (hz : z ∈ L.angularStrip a b i (B+1) 2) (ht : 0 ≤ (L.sideFn a b i A K z).re) :
    |(L.path a b i z).im| < Real.pi/2 ∧ |z.im| < 2/L.rate a b i z.re := by
  have hi := h.interval z.re hz.1
  obtain ⟨hp,hs⟩ := h.symmetric_values hz
  rw [hs] at ht
  have hlt : |z.im| < sideHeight (L.sideRe a b i A K z.re) + 8/L.velocity a b i z.re :=
    lt_of_not_ge fun he => by linarith [hi.above_margin he hz.2]
  have hv := hlt.trans hi.clearance.2
  exact ⟨hp.trans_lt ((hi.turn.compare rightAngle_mem ⟨abs_nonneg _,hz.2⟩).2.mpr hv),
    hv.trans hi.good_right.2.2.2⟩
lemma thick_lower
    (hz : z ∈ CauchyGreen.closedTube (-B) (L.sideLevel a b i A K + thickness (L.velocity a b i))) :
    -24 ≤ (L.sideFn a b i A K z).re := by
  obtain ⟨henv,_,_⟩ := (h.geometry le_rfl).thick_sector hz
  rw [(h.symmetric_values (envelope_closed henv)).2]
  exact (h.interval _ (by linarith [hz.1])).thick_lower (abs_nonneg _) hz.2
end BandScope
variable (L i B) (W Y : ℝ) {p q : ℝ}
theorem drift_buffer [l.NeBot] (hW : 2 ≤ W) (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) :
    ∀ᶠ a in l, ∀ b, L.Drifting a b (B+1) W Y →
      ∀ z ∈ CauchyGreen.closedTube (-B) (L.sideLevel a b i A p + thickness (L.velocity a b i)),
        8 ≤ (L.sideFn a b i A q z).re := by
  let R := L.driftRay (B+1) W Y
  have h := L.drift_smooth (B+1) W Y
  have hw := h.width 2 i
  have hb := (L.drift_cover (B := B+1) (Y := Y) hW i).controlled i
  have hg := h.outer_gain hw hb q 32 (sub_pos.mpr hq)
  have hm := L.driftPackets_iff.mp (slab_iff.mp (eventually_inf_principal.mp hg))
  filter_upwards [L.drift_scope i B W Y q hW hA,hm] with a hf hm b hb z hz
  have hf := hf b hb p ⟨hp,hq.le⟩
  obtain ⟨henv,harg,_⟩ := (hf.geometry le_rfl).thick_sector hz
  have he : |(L.path a b i (point z.re z.im)).im| ≤ Real.pi/2 := by simpa using harg
  have ht := hm b hb _ (envelope_closed henv).1 z.im henv.2.le he p ⟨hp,hq.le⟩ q ⟨by linarith,le_rfl⟩ A A le_rfl
  change 32 + (L.sideFn a b i A p (point z.re z.im)).re ≤ (L.sideFn a b i A q (point z.re z.im)).re at ht
  rw [point_re_im] at ht
  linarith [hf.thick_lower hz]
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.Envelope
section -- module Hilbert16.Flags.Drifting.Mask
noncomputable section
open Filter Function Set Complex Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
  (i : Fin (n+1)) (B A q : ℝ)
public def leftMask (B : ℝ) (z : ℂ) : ℝ := 2*(z.re+B)+3/2
public def flank (z : ℂ) := (L.sideFn a b i A q z).re
public abbrev bandOuter := envelope (-B) (L.rate a b i)
public def bandInner := {z ∈ L.bandOuter a b i B | 1 < leftMask B z ∧ 1 < L.flank a b i A q z}
public def bandMask := CauchyGreen.cutoff (L.bandOuter a b i B) (leftMask B) (L.flank a b i A q)
lemma smooth_leftMask (k : ℕ) : ContDiff ℝ k (leftMask B) :=
  (contDiff_const.mul (reCLM.contDiff.add contDiff_const)).add contDiff_const
namespace BandScope
variable {L a b i B A q} (h : L.BandScope a b i B A q) {z : ℂ}
include h
lemma flank_regular (hz : z ∈ L.angularStrip a b i (B+1) 2) :
    ContDiffAt ℝ 1 (L.flank a b i A q) z :=
  reCLM.contDiff.contDiffAt.comp z ((h.regular z hz).2.of_le (by norm_num))
lemma inner_open : IsOpen (L.bandInner a b i B A q) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have hg := (h.geometry le_rfl).env_open
  exact (hg.eventually_mem hz.1).and (((smooth_leftMask B 1).continuous.continuousAt.eventually
    (lt_mem_nhds hz.2.1)).and ((h.flank_regular (envelope_closed hz.1)).continuousAt.eventually
    (lt_mem_nhds hz.2.2)))
lemma mask_support : tsupport (L.bandMask a b i B A q) ⊆ L.bandOuter a b i B := by
  have hg := (h.geometry le_rfl).env_open
  refine CauchyGreen.cutoff_support hg (smooth_leftMask B 1).continuous.continuousOn
    (fun z hz => (h.flank_regular (h.closure_envelope hz)).continuousAt.continuousWithinAt) ?_
  intro z hz
  rw [hg.frontier_eq] at hz
  rcases lt_or_ge (leftMask B z) 0 with hl|hl
  · exact .inl hl
  right
  refine lt_of_not_ge fun hs => hz.2 ⟨?_,(h.sector (h.closure_envelope hz.1) hs).2⟩
  unfold leftMask at hl
  linarith
lemma mask_smooth : ContDiff ℝ 1 (L.bandMask a b i B A q) :=
  CauchyGreen.cutoff_smooth (h.geometry le_rfl).env_open (smooth_leftMask B 1).contDiffOn
    (fun _ hz => (h.flank_regular (envelope_closed hz)).contDiffWithinAt) h.mask_support
lemma mask_symm (z : ℂ) : L.bandMask a b i B A q (conjCLE z) = L.bandMask a b i B A q z := by
  refine CauchyGreen.cutoff_conj BandGeometry.env_sym (fun _ _ => rfl) ?_ z
  intro w hw
  exact (congrArg Complex.re (h.symm w (envelope_closed hw)).2).trans (conj_re _)
lemma mask_vanish (hz : z ∈ L.bandOuter a b i B) (hs : L.flank a b i A q z < 0) :
    L.bandMask a b i B A q =ᶠ[𝓝 z] 0 := by
  filter_upwards [(h.geometry le_rfl).env_open.mem_nhds hz,
    (h.flank_regular (envelope_closed hz)).continuousAt.eventually (gt_mem_nhds hs)] with w hw hs
  rw [bandMask,CauchyGreen.cutoff_eq hw,Real.smoothTransition.zero_of_nonpos hs.le,mul_zero,Pi.zero_apply]
omit h in
lemma mask_one (hz : z ∈ L.bandInner a b i B A q) : L.bandMask a b i B A q z = 1 :=
  CauchyGreen.cutoff_eq_one hz.1 hz.2.1.le hz.2.2.le
variable {p : ℝ}
lemma thick_inner {t : ℝ} (ht : 1 < t)
    (hg : ∀ z ∈ CauchyGreen.closedTube (-B) (L.sideLevel a b i A q + thickness (L.velocity a b i)),
      t ≤ (L.sideFn a b i A p z).re) :
    CauchyGreen.closedTube (-B) (L.sideLevel a b i A q + thickness (L.velocity a b i)) ⊆
      L.bandInner a b i B A p := by
  intro z hz
  exact ⟨((h.geometry le_rfl).thick_sector hz).1,by unfold leftMask; linarith [hz.1],ht.trans_le (hg z hz)⟩
end BandScope
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.Mask
section -- module Hilbert16.Flags.Drifting.MaskBound
noncomputable section
open Filter Set Topology
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i : Fin (n+1)} {a : α} {b : Fin (n+1) → ℂ → ℂ} {z : ℂ} {A B q : ℝ}
private lemma left_gradient (B : ℝ) (z : ℂ) : ‖fderiv ℝ (leftMask B) z‖ ≤ 2 := by
  have he := (((Complex.reCLM.hasFDerivAt (x := z)).add_const B).const_mul 2).add_const (3/2)
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
  rw [show fderiv ℝ (leftMask B) z = _ from he.fderiv]
  change ‖2*w.re‖ ≤ 2*‖w‖
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm w) (by norm_num)
lemma BandScope.flank_gradient (h : L.BandScope a b i B A q) (hz : z ∈ L.bandOuter a b i B) :
    ‖fderiv ℝ (L.flank a b i A q) z‖ ≤ jetNorm (L.sideFn a b i A q) z := by
  have he := Complex.reCLM.hasFDerivAt.comp z ((h.regular z (envelope_closed hz)).2.differentiableAt (by norm_num)).hasFDerivAt
  refine le_trans ?_ (deriv_le_jetNorm _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  rw [show fderiv ℝ (L.flank a b i A q) z = _ from he.fderiv]
  exact (Complex.abs_re_le_norm _).trans ((fderiv ℝ (L.sideFn a b i A q) z).le_opNorm w)
theorem mask_bound (L : Layout f l n) : ∃ C ≥ 0,
    ∀ {a b i B A q}, L.BandScope a b i B A q → ∀ z ∈ L.bandOuter a b i B, ∀ H : ℝ,
      2 ≤ H → jetNorm (L.sideFn a b i A q) z ≤ H →
      ∀ k ≤ 1, ‖iteratedFDeriv ℝ k (L.bandMask a b i B A q) z‖ ≤ C*H^2 := by
  obtain ⟨C,hC,hh⟩ := cutoff_derivatives 1
  refine ⟨C,hC,?_⟩
  intro a b i B A q h z hz H hH he
  refine hh (h.geometry le_rfl).env_open hz (smooth_leftMask B 1).contDiffOn
    (fun _ hw => (h.flank_regular (envelope_closed hw)).contDiffWithinAt) (by linarith) ?_ ?_
  · intro j h₁ h₂
    rw [le_antisymm h₂ h₁,norm_iteratedFDeriv_one]
    exact (left_gradient B z).trans hH
  intro j h₁ h₂
  rw [le_antisymm h₂ h₁,norm_iteratedFDeriv_one]
  exact (h.flank_gradient hz).trans he
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.MaskBound
section -- module Hilbert16.Flags.Drifting.Product
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} {a : α} {b : Fin (n+1) → ℂ → ℂ} {z : ℂ} {A B U p q r : ℝ} {k : ℕ}
lemma JetProfile.survives (h : L.JetProfile a b i A p q k z) {J : ℝ}
    (hd : L.DriftDecay a b A B U q r) (hg : L.DefectReserve a b A B U r J i)
    (hk : (k:ℝ) ≤ J) (hz : L.FirstSector a b B 2 i z)
    (hs : 0 ≤ (L.sideFn a b i A q z).re) (ht : 0 ≤ L.realPath a b i z.re)
    (o : {j // j ≤ i} ⊕ Option Bool) :
    let F := L.objectAt a b i A p q o
    L.Damped a b A B U (r/2) i z (dbar F z) ∧
      jetNorm (dbar F) z ≤ Real.exp (-(J*L.realPath a b i z.re)) := by
  let F := L.objectAt a b i A p q o
  have he : jetNorm (dbar F) z ≤ Real.exp (J*L.realPath a b i z.re)*‖(L.baseJet b i z : ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ L.baseJet b i z from L.biggest_nonneg _ _)]
    refine (h o).error.trans (mul_le_mul_of_nonneg_right ?_ (L.biggest_nonneg _ _))
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk ht)
  have hh := hg z hz _ (hd.base hz hs)
  have heq : ‖(jetNorm (dbar F) z : ℂ)‖ = jetNorm (dbar F) z := by
    rw [Complex.norm_real,Real.norm_of_nonneg (jetNorm_nonneg _ _)]
  exact ⟨(hh _ ((val_le_jetNorm _ _).trans he)).1,heq.symm.le.trans (hh _ (heq.le.trans he)).2⟩
public def productCost (k : ℕ) : ℝ := 2*((k:ℝ)+1)+2
lemma absorb_product {C K F u : ℝ} (hK : 0 < K) (hC : C/K ≤ Real.exp F) (hu : u ≤ F) (k : ℕ) :
    C*(Real.exp F ^ (k+1))^2 * Real.exp (-(productCost k*F)) ≤ K*Real.exp (-u) := by
  have hc := (div_le_iff₀ hK).mp hC
  calc
    _ ≤ Real.exp F*K * (Real.exp F ^ (k+1))^2 * Real.exp (-(productCost k*F)) := by gcongr
    _ = K*Real.exp (-F) := by
      rw [mul_comm (Real.exp F) K, mul_assoc K, mul_assoc K,← pow_mul,← Real.exp_nat_mul,
        ← Real.exp_add,← Real.exp_add]
      unfold productCost
      push_cast
      ring_nf
    _ ≤ _ := by gcongr
public def DensityBound (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1))
    (B A q K : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ z ∈ L.bandOuter a b i B, ∃ X Y : ℝ, X*Y ≤ K*Real.exp (-z.re) ∧
    (∀ k ≤ 1, ‖iteratedFDeriv ℝ k (L.bandMask a b i B A q) z‖ ≤ X) ∧
    (∀ k ≤ 1, ‖iteratedFDeriv ℝ k (dbar F) z‖ ≤ Y)
lemma mask_product {K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (h : L.BandScope a b i B A q)
    (hd : L.DriftDecay a b A (B+1) U q r)
    (hg : L.DefectReserve a b A (B+1) U r (productCost k) i)
    (hprof : ∀ z ∈ L.angularStrip a b i (B+1) 2,L.JetProfile a b i A p q k z)
    (hlarge : ∀ u, -(B+1) ≤ u → max (max 2 (C/K)) u ≤ L.realPath a b i u)
    (hm : ∀ z ∈ L.bandOuter a b i B, ∀ H : ℝ, 2 ≤ H → jetNorm (L.sideFn a b i A q) z ≤ H →
      ∀ k ≤ 1, ‖iteratedFDeriv ℝ k (L.bandMask a b i B A q) z‖ ≤ C*H^2)
    (o : {j // j ≤ i} ⊕ Option Bool) :
    L.DensityBound a b i B A q K (L.objectAt a b i A p q o) := by
  intro z hz
  let F := L.objectAt a b i A p q o
  let x := L.realPath a b i z.re
  let t := Real.exp x
  rcases lt_or_ge (L.flank a b i A q z) 0 with hs|hs
  · refine ⟨0,jetNorm (dbar F) z,by rw [zero_mul]; positivity,?_,iterated_le_jetNorm _ _⟩
    intro j _
    rw [((h.mask_vanish hz hs).iteratedFDeriv ℝ j).eq_of_nhds]
    simp
  have hz' := envelope_closed hz
  have hv : L.FirstSector a b (B+1) 2 i z :=
    ⟨hz'.1,(le_div_iff₀ (h.interval _ hz'.1).turn.rate).mp hz'.2,(h.sector hz' hs).1.le⟩
  obtain ⟨hh,hu⟩ := max_le_iff.mp (hlarge _ hv.1)
  obtain ⟨ht,hc⟩ := max_le_iff.mp hh
  have he : x ≤ t := by linarith [Real.add_one_le_exp x]
  have ht' := ht.trans he
  have hh := hprof _ hz'
  have hp := (hh.survives hd hg (by unfold productCost; linarith [Nat.cast_nonneg (α := ℝ) k])
    hv hs (by linarith) o).2
  have hb : jetNorm (L.sideFn a b i A q) z ≤ t^(k+1) :=
    (hh (.inr (some false))).regular.trans (pow_le_pow_right₀ (by linarith) (by omega))
  refine ⟨C*(t^(k+1))^2,jetNorm (dbar F) z,?_,
    hm z hz _ (ht'.trans (le_self_pow₀ (by linarith) (by omega))) hb,iterated_le_jetNorm _ _⟩
  exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans (absorb_product hK (hc.trans he) hu k)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.Product
section -- module Hilbert16.Flags.Drifting.Shield
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} {a : α} {b : Fin (n+1) → ℂ → ℂ} {z : ℂ} {A B U p q r M K W Y : ℝ}
public structure Shield (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (A B U p q r K : ℝ) (i : Fin (n+1)) : Prop where
  inner : L.BandScope a b i B A p
  outer : L.BandScope a b i B A q
  buffer : closedTube (-B) (L.sideLevel a b i A p + thickness (L.velocity a b i)) ⊆ L.bandInner a b i B A q
  scale : L.DensityBound a b i B A q K (Complex.exp ∘ L.path a b i)
  side : L.DensityBound a b i B A q K (L.sideFn a b i A p)
  defect : 0 < r → ∀ z,L.FirstSector a b B 2 i z → 0 ≤ (L.sideFn a b i A q z).re →
    ∀ j ≤ i,L.Damped a b A B U (r/2) i z (dbar (L.path a b j) z)
theorem Fixed.drift_shield [l.NeBot] (H : L.Fixed M)
    (hA : M ≤ A) (hp : 2 ≤ p) (hq : p < q) (hU : q ≤ U) (hW : 2 ≤ W)
    (hr : 0 < r) (hK : 0 < K) (i : Fin (n+1)) :
    ∀ᶠ a in l,∀ b,L.Drifting a b (B+1) W Y → L.DriftDecay a b A (B+1) U q r →
      L.Shield a b A B U p q r K i := by
  obtain ⟨k,hk⟩ := L.drift_profile (A := A) i (B+1) W Y hW (by linarith : 0 ≤ p) (by linarith : 0 ≤ q)
  have hk' : (k:ℝ) ≤ productCost k := by unfold productCost; linarith [Nat.cast_nonneg (α := ℝ) k]
  have he := H.drift_reserve (B := B+1) (Y := Y) hA (hp.trans (hq.le.trans hU)) hW hr
    ((Nat.cast_nonneg k).trans hk') i
  obtain ⟨C,hC,hmask⟩ := L.mask_bound
  let R := L.driftRay (B+1) W Y
  have hl := L.driftPackets_iff.mp (((R.grows i).1.eventually_ge_atTop (max 2 (C/K))).and (R.slow_floor i))
  have ha := H.pos.le.trans hA
  filter_upwards [L.drift_scope i B W Y U hW ha,L.drift_buffer i B W Y hW ha hp hq,he,hk,hl]
    with a hg hb he hk hl b hh hd
  have hi := hg b hh p ⟨hp,hq.le.trans hU⟩
  have ho := hg b hh q ⟨hp.trans hq.le,hU⟩
  have hb := hi.thick_inner (by norm_num : (1:ℝ)<8) (hb b hh)
  have hl' (u) (hu : -(B+1) ≤ u) : max (max 2 (C/K)) u ≤ L.realPath a b i u := by
    obtain ⟨hg,he⟩ := hl b hh u hu
    refine max_le hg ?_
    exact (show u ≤ Real.exp u by linarith [Real.add_one_le_exp u]).trans he
  have hf := mask_product hK hC ho hd (he b hh) (hk b hh) hl' (hmask ho)
  refine ⟨hi,ho,hb,hf (.inr none),hf (.inr (some true)),?_⟩
  intro _ z hz hs j hj
  have hz' : L.FirstSector a b (B+1) 2 i z := ⟨by linarith [hz.1],hz.2⟩
  have hm := hk b hh z ⟨hz'.1,(le_div_iff₀ (ho.interval _ hz'.1).turn.rate).mpr hz.2.1⟩
  have hx : 0 ≤ L.realPath a b i z.re := le_trans (by norm_num : (0:ℝ)≤2)
    ((le_max_left 2 _).trans ((le_max_left _ _).trans (hl' _ hz'.1)))
  exact (hm.survives hd (he b hh) hk' hz' hs hx (.inl ⟨j,hj⟩)).1.backstep hz.1
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.Shield
section -- module Hilbert16.Flags.Drifting.Adjust
noncomputable section
open Filter Function Set Complex Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p q r K : ℝ}
public def AdjustmentCost (B K : ℝ) : Prop := (2+1/Real.pi)*(2*K)*Real.exp (B+1) ≤ 1/4
theorem BandScope.adjust {F : ℂ → ℂ} (h : L.BandScope a b i B A q)
    (hK : 0 ≤ K) (hs : AdjustmentCost B K)
    (hf : ∀ z ∈ L.bandOuter a b i B, ContDiffAt ℝ 2 F z)
    (hg : ∀ z ∈ L.bandOuter a b i B,F (conj z) = conj (F z))
    (he : L.DensityBound a b i B A q K F) :
    Nonempty (Adjustment (L.bandOuter a b i B) (L.bandInner a b i B A q) 1 F (1/4)) := by
  have ho := h.geometry le_rfl
  have hΩ : ∀ z ∈ L.bandOuter a b i B, -(B+1) < z.re ∧ |z.im| < 1/2 :=
    fun z hz => ⟨by linarith [hz.1],ho.env_width z hz⟩
  obtain ⟨P,_⟩ := adjustment_of_defects (n := 1) (δ := 1/4) zero_le_one hK
    ho.env_open h.inner_open (fun _ hz => hz.1) hΩ
    (fun z hz => (hf z hz).contDiffWithinAt) h.mask_smooth h.mask_support
    (fun _ hz => BandScope.mask_one hz) h.mask_symm hg he (by simpa only [AdjustmentCost,pow_one,neg_neg] using hs)
  exact ⟨P⟩
public structure DriftBand (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (i : Fin (n+1)) (A B p q : ℝ) (P : Band) : Prop where
  log : P.f = L.path a b i
  side : P.L = L.sideFn a b i A p
  outer : P.O = envelope (-B) (L.rate a b i)
  inner : P.D = L.bandInner a b i B A q
  left : P.b = -B
  level : P.v = L.sideLevel a b i A p
  sector : ∀ z ∈ P.W,L.FirstSector a b B 2 i z
  buffer : ∀ z ∈ P.W,0 ≤ (L.sideFn a b i A q z).re
theorem Shield.band (h : L.Shield a b A B U p q r K i)
    (hK : 0 ≤ K) (hs : AdjustmentCost B K) :
    ∃ P,L.DriftBand a b i A B p q P := by
  have hg := h.inner.geometry le_rfl
  obtain ⟨X⟩ := h.outer.adjust hK hs (fun z hz => (hg.hf z hz).cexp)
    (fun z hz => by rw [(hg.sym z hz).1,exp_conj]) h.scale
  obtain ⟨Y⟩ := h.outer.adjust hK hs hg.hL (fun z hz => (hg.sym z hz).2) h.side
  have hi := h.inner.geometry (m := 1) (by omega)
  let P := hi.band le_rfl hi.env_open h.outer.inner_open (fun _ hz => hz.1)
    Subset.rfl BandGeometry.env_sym h.buffer ⟨by norm_num,le_rfl⟩ X Y
  refine ⟨P,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro z hz
    obtain ⟨ho,ha,_⟩ := hi.thick_sector (hi.widen le_rfl hz)
    have hr := (hi.segment _ hz.1).turn.rate
    exact ⟨hz.1,(le_div_iff₀ hr).mp ho.2.le,ha⟩
  intro z hz
  exact zero_le_one.trans (h.buffer (hi.widen le_rfl hz)).2.2.le
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.Adjust
section -- module Hilbert16.Flags.Drifting.Proxy
noncomputable section
open Filter Function Set Topology Asymptotics
open scoped Classical
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i : Fin (n+1)} {a : α} {b : Fin (n+1) → ℂ → ℂ} {z : ℂ} {B W Y K : ℝ}
public def WideDecay (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) (B W Y : ℝ) : Prop :=
  ∀ i z, z ∈ L.angularStrip a b i B W → L.baseError b i z ≤ Y * |z.im|^3
private lemma cubic {u v D C E : ℝ} (hK : 0 < K) (hC : 0 < C) (hW : 0 < W) (hD : 1 ≤ D)
    (he : Real.exp u ≤ 2*D) (hv : |v| ≤ W/D) (ht : E ≤ C*D*|v|^3)
    (h : max (2*C*W^3/K) (4*C*W^3) ≤ D) : E ≤ K*Real.exp (-u) ∧ E ≤ D/4 := by
  have hd : 0 < D := by linarith
  have hh : E ≤ C*W^3/D^2 := calc
    _ ≤ C*D*|v|^3 := ht
    _ ≤ C*D*(W/D)^3 := by gcongr
    _ = _ := by field_simp
  have h₁ := (div_le_iff₀ hK).mp (le_trans (le_max_left _ _) h)
  have h₂ := (le_max_right _ _).trans h
  constructor
  · rw [Real.exp_neg,← div_eq_mul_inv]
    refine (hh.trans ?_).trans (div_le_div_of_nonneg_left hK.le (Real.exp_pos _) he)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hd.le]
  refine hh.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hD) hd.le,h₂]
public structure WideBounds (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (i : Fin (n+1)) (K : ℝ) (z : ℂ) : Prop where
  smooth : ContDiffAt ℝ 2 (L.path a b i) z
  defect : ‖dbar (L.path a b i) z‖ ≤ K*Real.exp (-z.re)
  slope : ‖fderiv ℝ (L.path a b i) z‖ ≤ 2*L.rate a b i z.re
  real : |(L.path a b i z).re-L.realPath a b i z.re| ≤ 1/4
  imag : |(L.path a b i z).im-z.im*L.rate a b i z.re| ≤ 1/4
theorem drift_wide [l.NeBot] (L : Layout f l n) (B W Y : ℝ) (hK : 0 < K) (i : Fin (n+1)) :
    ∀ᶠ a in l, ∀ b, L.Drifting a b B W Y → L.WideDecay a b B W Y →
      ∀ z ∈ L.angularStrip a b i B W,L.WideBounds a b i K z := by
  let R := L.driftRay B W Y
  let w := R.strip i W
  have h : R.SmoothSlab w i := L.driftSmoothSlab le_rfl i
  obtain ⟨C,hC,he⟩ := h.defect_bound
  let c := C*max 1 Y
  have hc : 0 < c := mul_pos hC (lt_max_of_lt_left zero_lt_one)
  have hv := (h.smooth.angular _ h.width h.controlled).value
  have hr := (hv.real_error h.width).abs.eventually_le_const (show |(0:ℝ)| < 1/4 by norm_num)
  have hi := (hv.angle_error h.width).abs.eventually_le_const (show |(0:ℝ)| < 1/4 by norm_num)
  have hh : ∀ᶠ p in slab (L.driftPackets B W Y) w,
      L.WideDecay (R.anchor p.1) (R.test p.1) B W Y → L.WideBounds (R.anchor p.1) (R.test p.1) i K (R.site p) := by
    filter_upwards [slab_width,he,h.vertical_bound,h.regular,hr,hi,slab_fst.eventually (R.slow_floor i),
      slab_fst.eventually (h.smooth.rates i).logRate.lower,slab_fst.eventually
        ((h.smooth.D_grows i).eventually_ge_atTop (max 1 (max (2*c*W^3/K) (4*c*W^3))))] with p hs he h₁ hp hr hi hf hd ht hx
    obtain ⟨hd₁,ht⟩ := max_le_iff.mp ht
    have hu : R.site p ∈ L.angularStrip (R.anchor p.1) (R.test p.1) i B W := by
      simp only [angularStrip,closedRegion,mem_ofPred_eq,Ray.site,point_im,point_re]
      exact ⟨p.1.2.2.2,hs⟩
    have hh := hx i _ hu
    rw [Ray.site,point_im] at hh
    have hbar : ‖R.defect i p‖ ≤ c*R.D i p.1*|p.2|^3 := calc
      _ ≤ _ := he
      _ ≤ C*R.D i p.1*(max 1 Y * |p.2|^3) :=
        mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))
          (mul_nonneg hC.le (by linarith))
      _ = _ := by unfold c; ring
    obtain ⟨h₂,h₃⟩ := cubic (u := R.height p.1) hK hc p.1.2.1.2.positive hd₁ (by linarith) hs hbar ht
    have hnorm : ‖fderiv ℝ (R.logPath i p) (R.site p)‖ ≤ 2*R.D i p.1 := by
      unfold Ray.defect at h₃
      linarith [opNorm_vertical (R.logPath i p) (R.site p)]
    refine ⟨hp i le_rfl,?_,?_,?_,?_⟩ <;> simp only [Ray.site,point_im,point_re]
    · exact h₂
    · exact hnorm
    · exact hr
    exact hi
  filter_upwards [L.driftPackets_iff.mp (slab_iff.mp hh)] with a hh b hb hd z hz
  have hu := hh b hb _ hz.1 _ hz.2 hd
  change L.WideBounds a b i K (point z.re z.im) at hu
  rwa [point_re_im] at hu
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.Proxy
section -- module Hilbert16.Flags.Drifting.Motion
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i : Fin (n+1)} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p q r K M W : ℝ}
public def ProxyCost (B M K : ℝ) : Prop :=
  Maximum.correctionConstant*K*Real.exp (B+1)*(1+2*(extent M+1)) ≤ 1/2
lemma choose_cost (B M : ℝ) : ∃ K > 0,AdjustmentCost B K ∧ ProxyCost B M K := by
  let s := (2+1/Real.pi)*2*Real.exp (B+1)
  let t := Maximum.correctionConstant*Real.exp (B+1)*(1+2*(extent M+1))
  let v := max 1 (max s t)
  have hv : 0 < v := lt_max_of_lt_left zero_lt_one
  let K := 1/(4*v)
  have hp : 0 < K := by unfold K; positivity
  have hh : v*K = 1/4 := by unfold K; field_simp
  have h (x) (hx : x ≤ v) := (mul_le_mul_of_nonneg_right hx hp.le).trans_eq hh
  refine ⟨K,hp,?_,?_⟩
  · unfold AdjustmentCost
    calc
      _ = s*K := by unfold s; ring
      _ ≤ _ := h _ ((le_max_left ..).trans (le_max_right ..))
  unfold ProxyCost
  calc
    _ = t*K := by unfold t; ring
    _ ≤ _ := (h _ ((le_max_right ..).trans (le_max_right ..))).trans (by norm_num)
lemma Shield.motion {P : Fin (n+1) → Band}
    (h : ∀ i,L.Shield a b A B U p q r K i) (hP : ∀ i,L.DriftBand a b i A B p q (P i))
    (hv : ∀ i z, z ∈ L.angularStrip a b i (B+1) W → L.WideBounds a b i K z)
    (hW : max 2 (extent M+1) ≤ W) (hK : 0 ≤ K) (hc : ProxyCost B M K)
    (hq : q ∈ Icc 2 U) (hr : r ∈ Icc (0:ℝ) 1) (i : Fin (n+1)) :
    L.MotionData a b M A B U p (P i) (P (prev i)) i (r/2) := by
  have hg j := (h j).inner
  have hD j u (hu : -(B+1) ≤ u) := (hg j).large hu
  obtain ⟨hw,hw'⟩ := max_le_iff.mp hW
  have hm j {C : ℝ} (hc : C ≤ W) (z : ℂ) (hu : -(B+1) ≤ z.re)
      (hh : |z.im| ≤ C/L.rate a b j z.re) : L.WideBounds a b j K z :=
    hv j z ⟨hu,hh.trans (div_le_div_of_nonneg_right hc (by linarith [hD j _ hu]))⟩
  refine ⟨(hg i).shape,(hP i).sector,?_,?_,fun z hz => ⟨q,hq,(hP i).buffer z hz⟩,
    ⟨div_nonneg hr.1 (by norm_num),(half_le_self hr.1).trans hr.2⟩,
    fun hr z hz => (h i).defect (by linarith) z ((hP i).sector z hz) ((hP i).buffer z hz)⟩
  · rw [(hP _).outer]
    refine slab_of_defect (extent_pos M) hK hc (fun u hu => ((hg _).shape.at_height hu).turn.rate)
      ?_ (fun u hu => ⟨by linarith [hD i u hu],((hg i).rate u hu).continuousAt⟩) ?_ ?_
    · intro z hu hz
      have hp := ((hg (prev i)).shape.at_height hu).turn.rate
      have he := (hm (prev i) hw z (by linarith) ((le_div_iff₀ hp).mpr (by linarith))).imag
      have ht := abs_sub_abs_le_abs_sub (L.path a b (prev i) z).im (z.im*L.rate a b (prev i) z.re)
      rw [abs_mul,abs_of_pos hp] at ht
      linarith
    · intro z hz
      have he := hm i hw' z hz.1 hz.2
      exact ⟨he.smooth.of_le (by norm_num),he.defect⟩
    intro z hz
    have he := hm i (show extent M ≤ W by linarith) z (by linarith [hz.1]) hz.2
    exact ⟨by linarith [he.real],by linarith [he.imag]⟩
  intro z hz v he
  have ht := (fderiv ℝ (L.path a b i) z).le_opNorm v
  rw [he,mul_one] at ht
  exact ht.trans (hm i hw z (by linarith [hz.1]) hz.2).slope
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.Motion
section -- module Hilbert16.Flags.Drifting.Dynamic
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {M A U p q r W : ℝ} {N : ℕ}
theorem Fixed.dynamic (H : L.Fixed M) (B Y : ℝ)
    (hA : M ≤ A) (hW : max 2 (extent M+1) ≤ W)
    (hp : 2 ≤ p) (hq : p < q) (hU : q ≤ U) (hr : r ∈ Ioc (0:ℝ) 1) (hN : U+1 < (N:ℝ)) :
    ∀ᶠ a in l,∀ b,L.Drifting a b (B+1) W Y → L.WideDecay a b (B+1) W Y →
      L.DriftDecay a b A (B+1) U q r → ∃ D : L.Dynamic a b A B U p (r/2), D.M = M ∧ D.N = N := by
  classical
  obtain ⟨K,hK,hcost,hproxy⟩ := choose_cost B M
  have hW' := (le_max_left _ _).trans hW
  have ht : ∀ᶠ a in l, ∀ i : Fin (n+1), i ≠ 0 → ∀ b, L.Drifting a b B W Y → L.Along a b M A B 2 U 1 N i 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i = 0
    · exact Eventually.of_forall fun _ h => (h hi).elim
    exact (H.drift_along hi hW' hA hN one_pos).mono fun _ hh _ => hh
  filter_upwards [ht,L.drift_rates B W Y,eventually_all.mpr (H.drift_strip (B := B) (Y := Y) hW' hA hN one_pos),
    eventually_all.mpr (L.drift_wide (B+1) W Y hK),
    eventually_all.mpr (H.drift_shield (B := B) (Y := Y) hA hp hq hU hW' hr.1 hK)]
      with a ht hr' hs hw hd b hb he hg
  have hb' := hb.restrict (show B ≤ B+1 by linarith)
  have h i := hd i b hb hg
  choose P hP using fun i => (h i).band hK.le hcost
  refine ⟨⟨M,N,H,hA,⟨hp,hq.le.trans hU⟩,hN,fun i u hu => (hr' b hb' u hu i).1,
    fun i j hj u hu => (hr' b hb' u hu i).2 _ hj,fun i hi => ht i hi b hb',
    fun i u hu => L.path_real _ (hb'.real ((sub_lt_self _ one_pos).trans_le hu)) i,
    P,fun i => (hP i).log,fun i => (hP i).side,fun i => (hP i).outer,fun i => (hP i).left,
    fun i => (hP i).level,?_,Shield.motion h hP (fun i => hw i b hb he) hW hK.le hproxy
      ⟨hp.trans hq.le,hU⟩ ⟨hr.1.le,hr.2⟩⟩,rfl,rfl⟩
  intro i z hz
  have hu := (h i).inner.shape.at_height hz.1
  have hv := hs i b hb' _ hz.1 _ ((le_div_iff₀ hu.turn.rate).mpr hz.2.1) (by
    simpa only [phase,point_re_im] using hz.2.2)
  simpa only [sideRe,point_re_im] using hv
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.Dynamic
section -- module Hilbert16.Flags.MasterDensity
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} {a : α} {b : Fin (n+1) → ℂ → ℂ} {z : ℂ} {A B U p q r : ℝ} {k : ℕ}
public def ThinDrift (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) (A B q C : ℝ) : Prop :=
  ∀ i z,z ∈ L.targetZone a b A B q i → L.baseJet b i z ≤ Real.exp (-(C*L.realPath a b i z.re))
lemma JetProfile.thin (h : L.JetProfile a b i A p q k z) {C : ℝ}
    (hd : L.ThinDrift a b A B q C) (hz : z ∈ L.targetZone a b A B q i)
    (hk : k+productCost k ≤ C) (ht : 0 ≤ L.realPath a b i z.re)
    (o : {j // j ≤ i} ⊕ Option Bool) :
    jetNorm (dbar (L.objectAt a b i A p q o)) z ≤ Real.exp (-(productCost k*L.realPath a b i z.re)) := by
  refine (h o).error.trans ((mul_le_mul_of_nonneg_left (hd i z hz) (by positivity)).trans ?_)
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hk ht]
lemma thin_product {D K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (h : L.BandScope a b i B A q)
    (hd : L.ThinDrift a b A (B+1) q D) (hk : k+productCost k ≤ D)
    (hprof : ∀ z ∈ L.angularStrip a b i (B+1) 2,L.JetProfile a b i A p q k z)
    (hlarge : ∀ u, -(B+1) ≤ u → max (max 2 (C/K)) u ≤ L.realPath a b i u)
    (hm : ∀ z ∈ L.bandOuter a b i B, ∀ H : ℝ, 2 ≤ H → jetNorm (L.sideFn a b i A q) z ≤ H →
      ∀ k ≤ 1, ‖iteratedFDeriv ℝ k (L.bandMask a b i B A q) z‖ ≤ C*H^2)
    (o : {j // j ≤ i} ⊕ Option Bool) :
    L.DensityBound a b i B A q K (L.objectAt a b i A p q o) := by
  intro z hz
  let F := L.objectAt a b i A p q o
  let x := L.realPath a b i z.re
  let t := Real.exp x
  rcases lt_or_ge (L.flank a b i A q z) 0 with hs|hs
  · refine ⟨0,jetNorm (dbar F) z,by rw [zero_mul]; positivity,?_,iterated_le_jetNorm _ _⟩
    intro j _
    rw [((h.mask_vanish hz hs).iteratedFDeriv ℝ j).eq_of_nhds]
    simp
  have hz' := envelope_closed hz
  have hv : L.FirstSector a b (B+1) 2 i z :=
    ⟨hz'.1,(le_div_iff₀ (h.interval _ hz'.1).turn.rate).mp hz'.2,(h.sector hz' hs).1.le⟩
  obtain ⟨hh,hu⟩ := max_le_iff.mp (hlarge _ hv.1)
  obtain ⟨ht,hc⟩ := max_le_iff.mp hh
  have he : x ≤ t := by linarith [Real.add_one_le_exp x]
  have ht' := ht.trans he
  have hh := hprof _ hz'
  have hp := hh.thin hd ⟨hv,hs⟩ hk (by linarith) o
  have hb : jetNorm (L.sideFn a b i A q) z ≤ t^(k+1) :=
    (hh (.inr (some false))).regular.trans (pow_le_pow_right₀ (by linarith) (by omega))
  refine ⟨C*(t^(k+1))^2,jetNorm (dbar F) z,?_,
    hm z hz _ (ht'.trans (le_self_pow₀ (by linarith) (by omega))) hb,iterated_le_jetNorm _ _⟩
  exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans (absorb_product hK (hc.trans he) hu k)
variable {M W Y K : ℝ}
theorem Fixed.master_density [l.NeBot] (H : L.Fixed M)
    (hA : M ≤ A) (hp : 2 ≤ p) (hq : p < q) (hU : q ≤ U) (hW : 2 ≤ W)
    (hK : 0 < K) (i : Fin (n+1)) :
    ∀ᶠ D in atTop,∀ᶠ a in l,∀ b,L.Drifting a b (B+1) W Y → L.ThinDrift a b A (B+1) q D →
      L.BandScope a b i B A p ∧ L.BandScope a b i B A q ∧
      closedTube (-B) (L.sideLevel a b i A p + thickness (L.velocity a b i)) ⊆ L.bandInner a b i B A q ∧
      L.DensityBound a b i B A q K (Complex.exp ∘ L.path a b i) ∧
      L.DensityBound a b i B A q K (L.sideFn a b i A p) := by
  obtain ⟨k,hk⟩ := L.drift_profile (A := A) i (B+1) W Y hW (by linarith : 0 ≤ p) (by linarith : 0 ≤ q)
  filter_upwards [eventually_ge_atTop ((k:ℝ)+productCost k)] with D hD
  obtain ⟨C,hC,hmask⟩ := L.mask_bound
  let R := L.driftRay (B+1) W Y
  have hl := L.driftPackets_iff.mp (((R.grows i).1.eventually_ge_atTop (max 2 (C/K))).and (R.slow_floor i))
  have ha := H.pos.le.trans hA
  filter_upwards [L.drift_scope i B W Y U hW ha,L.drift_buffer i B W Y hW ha hp hq,hk,hl]
    with a hg hb hk hl b hh hd
  have hi := hg b hh p ⟨hp,hq.le.trans hU⟩
  have ho := hg b hh q ⟨hp.trans hq.le,hU⟩
  have hb := hi.thick_inner (by norm_num : (1:ℝ)<8) (hb b hh)
  have hl' (u) (hu : -(B+1) ≤ u) : max (max 2 (C/K)) u ≤ L.realPath a b i u := by
    obtain ⟨hg,he⟩ := hl b hh u hu
    refine max_le hg ?_
    exact (show u ≤ Real.exp u by linarith [Real.add_one_le_exp u]).trans he
  have hf := thin_product hK hC ho hd hD (hk b hh) hl' (hmask ho)
  exact ⟨hi,ho,hb,hf (.inr none),hf (.inr (some true))⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.MasterDensity
section -- module Hilbert16.Flags.Taper
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
    (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (ε : ℝ) (z : ℂ)
public def taperValue := Real.smoothTransition (L.cosine a b i z/(ε*|z.im|)-1)
public def taper := if |z.im| * L.rate a b i z.re ≤ 2 then
  if z.im = 0 then 1 else L.taperValue a b i ε z else (0:ℝ)
lemma taper_range : L.taper a b i ε z ∈ Icc 0 1 := by
  unfold taper
  split
  · split
    · exact ⟨zero_le_one,le_rfl⟩
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  exact ⟨le_rfl,zero_le_one⟩
variable {L a b i ε z} {B : ℝ}
public structure TaperAt (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (i : Fin (n+1)) (ε B : ℝ) (z : ℂ) : Prop where
  outside : z ∉ L.targetCore a b B i (ε/4) → L.taper a b i ε =ᶠ[𝓝 z] 0
  inside : z ∈ L.targetCore a b B i (5*ε) → L.taper a b i ε =ᶠ[𝓝 z] 1
  belt : ¬ L.taper a b i ε =ᶠ[𝓝 z] 0 → ¬ L.taper a b i ε =ᶠ[𝓝 z] 1 →
    1/4 ≤ |z.im| * L.rate a b i z.re ∧ L.taper a b i ε =ᶠ[𝓝 z] L.taperValue a b i ε
theorem taper_at (hu : -B ≤ z.re) (he : ε ∈ Ioc (0:ℝ) 1) (hΛ : 4 ≤ (L.rate a b i) z.re)
    (hr : ContinuousAt (L.rate a b i) z.re)
    (hz : |z.im| * (L.rate a b i) z.re ≤ 2 → ContinuousAt (L.path a b i) z ∧ |((L.path a b i) z).im-z.im*(L.rate a b i) z.re| ≤ 1/4) :
    L.TaperAt a b i ε B z := by
  have hp : 0 < (L.rate a b i) z.re := by linarith
  have hc : ContinuousAt (fun t : ℂ => |t.im| * (L.rate a b i) t.re) z := continuous_im.continuousAt.abs.mul (hr.comp continuous_re.continuousAt)
  rcases le_or_gt (|z.im| * (L.rate a b i) z.re) 2 with hw|hw
  swap
  · have h₀ : (L.taper a b i ε) =ᶠ[𝓝 z] 0 := by
      filter_upwards [hc.tendsto.eventually_const_lt hw] with w hh
      rw [taper,if_neg hh.not_ge];rfl
    exact ⟨fun _ => h₀,fun hx => (hw.not_ge hx.1.2.1).elim,fun h => (h h₀).elim⟩
  obtain ⟨ha,hb⟩ := hz hw
  have ht := abs_abs_sub_abs_le_abs_sub ((L.path a b i) z).im (z.im*(L.rate a b i) z.re)
  rw [abs_mul,abs_of_pos hp] at ht
  obtain ⟨hl,hh⟩ := abs_le.mp (ht.trans hb)
  have hu' : |((L.path a b i) z).im| < Real.pi+Real.pi/2 := by linarith [Real.pi_gt_three]
  have hcos : ContinuousAt (L.cosine a b i) z := Real.continuous_cos.continuousAt.comp (continuous_im.continuousAt.comp ha)
  have hval : ContinuousAt (fun t : ℂ => ε*|t.im|) z := continuousAt_const.mul continuous_im.continuousAt.abs
  have hsmall (hs : |z.im| * (L.rate a b i) z.re ≤ 1/4) : 1/2 ≤ (L.cosine a b i) z := by
    unfold cosine
    rw [← Real.cos_abs,← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
  have hleft (hs : (L.cosine a b i) z < ε*|z.im|) : (L.taper a b i ε) =ᶠ[𝓝 z] 0 := by
    have him : z.im ≠ 0 := by
      intro h
      have hu := hsmall (by rw [h,abs_zero,zero_mul];norm_num)
      rw [h,abs_zero,mul_zero] at hs
      linarith
    filter_upwards [continuous_im.continuousAt.eventually_ne him,hcos.eventually_lt hval hs] with t ht hs
    unfold taper
    split
    · exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one (mul_pos he.1 (abs_pos.mpr ht))).mpr hs.le))
    rfl
  have hpos (hs : 0 < (L.cosine a b i) z) : |((L.path a b i) z).im| < Real.pi/2 := by
    by_contra! ht
    have hh := Real.cos_nonpos_of_pi_div_two_le_of_le ht hu'.le
    rw [Real.cos_abs] at hh
    exact hs.not_ge hh
  have hwide (hs : 0 < (L.cosine a b i) z) : |z.im| * (L.rate a b i) z.re < 2 := by linarith [hpos hs,Real.pi_lt_d4]
  have hright (hs : 2*(ε*|z.im|) < (L.cosine a b i) z) : (L.taper a b i ε) =ᶠ[𝓝 z] 1 := by
    have ht := hwide ((show 0 ≤ 2*(ε*|z.im|) from mul_nonneg (by norm_num) (mul_nonneg he.1.le (abs_nonneg _))).trans_lt hs)
    filter_upwards [hc.tendsto.eventually_lt_const ht,(continuousAt_const.mul hval).eventually_lt hcos hs] with w hw hs
    rw [taper,if_pos hw.le]
    split
    · rfl
    rename_i h
    refine Real.smoothTransition.one_of_one_le ?_
    have hh := (le_div_iff₀ (mul_pos he.1 (abs_pos.mpr h))).mpr hs.le
    linarith
  have hcore (hs : ε*|z.im| ≤ (L.cosine a b i) z) : z ∈ L.targetCore a b B i (ε/4) := by
    have hm : ε/4 ≤ (L.rate a b i) z.re * (L.cosine a b i) z := by
      rcases le_or_gt (|z.im| * (L.rate a b i) z.re) (1/4) with hu|hu
      · nlinarith only [he.2,hΛ,mul_le_mul_of_nonneg_left (hsmall hu) hp.le]
      linarith only [mul_le_mul_of_nonneg_left hu.le he.1.le,mul_le_mul_of_nonneg_left hs hp.le]
    have hc := pos_of_mul_pos_right ((div_pos he.1 (by norm_num)).trans_le hm) hp.le
    exact ⟨⟨hu,hw,(hpos hc).le⟩,hm⟩
  refine ⟨fun h => hleft (lt_of_not_ge fun t => h (hcore t)),fun h => hright ?_,fun h₀ h₁ => ?_⟩
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [mul_le_mul_of_nonneg_left hw he.1.le,he.1,h.2]
  have hs := hcore (le_of_not_gt fun t => h₀ (hleft t))
  have ht : 1/4 ≤ |z.im| * (L.rate a b i) z.re := by
    apply le_of_not_gt
    intro hu
    refine h₁ (hright ?_)
    apply lt_of_mul_lt_mul_left _ hp.le
    nlinarith only [mul_le_mul_of_nonneg_left hu.le he.1.le,he.2,hΛ,mul_le_mul_of_nonneg_left (hsmall hu.le) hp.le]
  have him : z.im ≠ 0 := by intro h;rw [h,abs_zero,zero_mul] at ht;norm_num at ht
  refine ⟨ht,?_⟩
  have hw := hwide (pos_of_mul_pos_right ((div_pos he.1 (by norm_num)).trans_le hs.2) hp.le)
  filter_upwards [continuous_im.continuousAt.eventually_ne him,hc.tendsto.eventually_lt_const hw] with w ht hw
  rw [taper,if_pos hw.le,if_neg ht]
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Taper
section -- module Hilbert16.Flags.TaperCover
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
    (a : α) (b : Fin (n+1) → ℂ → ℂ) (ε A B p : ℝ) (z : ℂ)
public def gates (i : Fin (n+1)) := L.taper a b i ε
public structure Tapers : Prop where
  gates : ∀ i,L.TaperAt a b i ε B z
  within : ∀ i,z ∈ L.targetCore a b B i (ε/4) → z ∈ L.targetZone a b A B p i
  nested : ∀ i j,i < j → z ∈ L.targetZone a b A B p j → z ∈ L.targetCore a b B i (5*ε)
variable {L a b ε A B p z} {i j : Fin (n+1)}
variable (h : L.Tapers a b ε A B p z) (s : Fin (n+1) → ℂ → ℂ) (g : ℂ → ℂ)
include h
namespace Tapers
lemma out (hx : (L.gates a b ε) i =ᶠ[𝓝 z] 0) : z ∉ (L.targetCore a b B) i (5*ε) := fun hz =>
  zero_ne_one (hx.eq_of_nhds.symm.trans ((h.gates i).inside hz).eq_of_nhds : (0:ℝ)=1)
lemma enters (hx : ¬(L.gates a b ε) i =ᶠ[𝓝 z] 0) : z ∈ (L.targetCore a b B) i (ε/4) := by_contra fun hz => hx ((h.gates i).outside hz)
lemma lower (hz : z ∈ (L.targetZone a b A B p) j) (hi : i < j) : (L.gates a b ε) i =ᶠ[𝓝 z] 1 := (h.gates i).inside (h.nested i j hi hz)
lemma highest (hm : Highest (L.gates a b ε) z i) : z ∈ (L.targetCore a b B) i (ε/4) ∧ z ∈ (L.targetActive a b A B p) i (5*ε) :=
  ⟨h.enters hm.1,h.within _ (h.enters hm.1),fun _ hj => h.out (hm.2 _ hj)⟩
lemma child (hz : z ∈ (L.targetActive a b A B p) i (5*ε)) (hi : i ≠ 0) (hc : ¬(L.gates a b ε) i =ᶠ[𝓝 z] 1) :
    z ∈ (L.targetActive a b A B p) (prev i) (5*ε) := by
  have hu := h.lower hz.1 (prev_lt hi)
  have hv : ¬(L.gates a b ε) (prev i) =ᶠ[𝓝 z] 0 := fun h => one_ne_zero (hu.eq_of_nhds.symm.trans h.eq_of_nhds : (1:ℝ)=0)
  refine ⟨h.within _ (h.enters hv),fun j hj => ?_⟩
  have hj' : i ≤ j := by change i.val-1 < j.val at hj;change i.val ≤ j.val;omega
  rcases hj'.eq_or_lt with rfl|hj
  · exact fun he => hc ((h.gates _).inside he)
  exact hz.2 j hj
lemma highest_belt (hm : Highest (L.gates a b ε) z i) (hc : ¬(L.gates a b ε) i =ᶠ[𝓝 z] 1) :
    z ∈ (L.targetActive a b A B p) i (5*ε) ∧ (i ≠ 0 → z ∈ (L.targetActive a b A B p) (prev i) (5*ε)) ∧
    L.rate a b i z.re * L.cosine a b i z ∈ Ico (ε/4) (5*ε) ∧
    1/4 ≤ |z.im| * L.rate a b i z.re ∧ (L.gates a b ε) i =ᶠ[𝓝 z] L.taperValue a b i ε := by
  obtain ⟨hr,hs⟩ := h.highest hm
  exact ⟨hs,fun hi => h.child hs hi hc,⟨hr.2,lt_of_not_ge fun ht => hc ((h.gates _).inside ⟨hr.1,ht⟩)⟩,(h.gates _).belt hm.1 hc⟩
lemma mixture_at (hm : Highest (L.gates a b ε) z i) {u : ℕ} (hu : u ≤ i.val) :
    fullBlend (L.gates a b ε) s g u =ᶠ[𝓝 z] mixture ((L.gates a b ε) i) (s i) (lowerField s g i) :=
  hm.between s g u hu (fun hi => h.lower (h.highest hm).2.1 (prev_lt hi))
lemma own (hz : z ∈ (L.targetActive a b A B p) i (ε/4)) : fullBlend (L.gates a b ε) s g (i.val+1) =ᶠ[𝓝 z] s i :=
  fullBlend_own _ _ (fun j hj => (h.gates j).outside (hz.2 j hj))
lemma active (hz : z ∈ (L.targetZone a b A B p) i) (hm : ∀ j,i < j → (L.gates a b ε) j =ᶠ[𝓝 z] 0) : z ∈ (L.targetActive a b A B p) i (5*ε) :=
  ⟨hz,fun j hj => h.out (hm j hj)⟩
lemma gap (hz : z ∈ (L.targetZone a b A B p) i) (hi : i ≠ 0) :
    fullBlend (L.gates a b ε) s g 0 =ᶠ[𝓝 z] fullBlend (L.gates a b ε) s g (i.val+1) ∨
    z ∈ (L.targetActive a b A B p) i (5*ε) ∧ z ∈ (L.targetActive a b A B p) (prev i) (5*ε) ∧ fullBlend (L.gates a b ε) s g (i.val+1) =ᶠ[𝓝 z] s i ∧
      fullBlend (L.gates a b ε) s g 0 =ᶠ[𝓝 z] mixture ((L.gates a b ε) i) (s i) (s (prev i)) := by
  by_cases hh : ∀ j,i < j → (L.gates a b ε) j =ᶠ[𝓝 z] 0
  · have hu := fullBlend_own s g hh
    have he := fullBlend_stop (L.gates a b ε) s g 0 (Nat.zero_le _) i.isLt hh
    by_cases hc : (L.gates a b ε) i =ᶠ[𝓝 z] 1
    · exact Or.inl (he.trans ((stageBlend_one _ _ _ _ _ hc).trans hu.symm))
    right
    have ha := h.active hz hh
    refine ⟨ha,h.child ha hi hc,hu,?_⟩
    rw [stageBlend_next _ _ _ _ _ (Nat.zero_le _)] at he
    have ht := stageBlend_one (L.gates a b ε) s g 0 (prev i) (h.lower hz (prev_lt hi))
    have hi' : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi
    rw [show (prev i).val + 1 = i.val by change i.val-1+1 = _;omega] at ht
    filter_upwards [he,ht] with w he ht
    rw [he,mixture,mixture,ht]
  left
  obtain h₀|⟨j,hj⟩ := highest_cases (L.gates a b ε) z
  · exact (hh fun k _ => h₀ k).elim
  have ht : i < j := lt_of_not_ge fun h => hh fun k hk => hj.2 _ (h.trans_lt hk)
  exact (h.mixture_at s g hj (Nat.zero_le _)).trans (h.mixture_at s g hj ht).symm
end Tapers
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.TaperCover
section -- module Hilbert16.Flags.StageSelection
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
    (a : α) (b : Fin (n+1) → ℂ → ℂ) (ε A B p : ℝ) (z : ℂ)
variable {L a b ε A B p z} {i j : Fin (n+1)}
variable (h : L.Tapers a b ε A B p z) (s : Fin (n+1) → ℂ → ℂ) (g : ℂ → ℂ)
variable {u : ℕ}
public def Protected (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) (A B p : ℝ) (u : ℕ) (z : ℂ) :=
  u = 0 ∨ ∃ i : Fin (n+1),u = i.val+1 ∧ z ∈ L.targetZone a b A B p i
lemma mixture_near {F G : ℂ → ℂ} {q : ℂ → ℝ} {M : ℝ} {t : ℂ} (hq : q z ∈ Icc 0 1)
    (hF : ‖F z-t‖ ≤ M) (hG : ‖G z-t‖ ≤ M) : ‖mixture q F G z-t‖ ≤ M := by
  have he : mixture q F G z - t = (1-q z) • (G z - t) + q z • (F z-t) := by
    unfold mixture;module
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hq.2),Real.norm_of_nonneg hq.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hG (sub_nonneg.mpr hq.2))
    (mul_le_mul_of_nonneg_left hF hq.1)).trans_eq (by ring)
include h
lemma Tapers.cases (hu : L.Protected a b A B p u z) :
    (u = 0 ∧ (∀ i,(L.gates a b ε) i =ᶠ[𝓝 z] 0) ∧ fullBlend (L.gates a b ε) s g u =ᶠ[𝓝 z] g) ∨
    (∃ i,z ∈ (L.targetActive a b A B p) i (5*ε) ∧ (u = i.val+1 ∨ Highest (L.gates a b ε) z i ∧ (L.gates a b ε) i =ᶠ[𝓝 z] 1) ∧ fullBlend (L.gates a b ε) s g u =ᶠ[𝓝 z] s i) ∨
    (∃ i,u ≤ i.val ∧ Highest (L.gates a b ε) z i ∧ ¬(L.gates a b ε) i =ᶠ[𝓝 z] 1 ∧
       fullBlend (L.gates a b ε) s g u =ᶠ[𝓝 z] mixture ((L.gates a b ε) i) (s i) (lowerField s g i)) := by
  by_cases hbig : ∀ j,u ≤ j.val → (L.gates a b ε) j =ᶠ[𝓝 z] 0
  · rcases hu with rfl|⟨i,rfl,hi⟩
    · exact Or.inl ⟨rfl,fun _ => hbig _ (Nat.zero_le _),fullBlend_stop _ _ _ _ le_rfl (Nat.zero_le _) hbig⟩
    exact Or.inr (Or.inl ⟨i,h.active hi hbig,Or.inl rfl,fullBlend_own s g hbig⟩)
  obtain h₀|⟨j,hj⟩ := highest_cases (L.gates a b ε) z
  · exact (hbig fun k _ => h₀ k).elim
  have ht : u ≤ j.val := le_of_not_gt fun h => hbig fun k hk => hj.2 _ (h.trans_le hk)
  by_cases hs : (L.gates a b ε) j =ᶠ[𝓝 z] 1
  · exact Or.inr (Or.inl ⟨j,(h.highest hj).2,Or.inr ⟨hj,hs⟩,hj.inner _ _ _ (ht.trans (Nat.le_succ _)) hs⟩)
  exact Or.inr (Or.inr ⟨j,ht,hj,hs,h.mixture_at s g hj ht⟩)
theorem Tapers.near {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ i,z ∈ (L.targetActive a b A B p) i (5*ε) → ‖s i z-g z‖ ≤ M) (hu : L.Protected a b A B p u z) :
    ‖fullBlend (L.gates a b ε) s g u z - g z‖ ≤ M := by
  obtain ⟨_,_,he⟩|⟨i,hi,_,he⟩|⟨i,_,hi,ht,he⟩ := h.cases s g hu
  · rw [he.eq_of_nhds,sub_self,norm_zero];exact hM
  · rw [he.eq_of_nhds];exact hs i hi
  rw [he.eq_of_nhds]
  have hm := h.highest_belt hi ht
  refine mixture_near (L.taper_range a b i ε z) (hs i hm.1) ?_
  unfold lowerField
  split
  · rw [sub_self,norm_zero];exact hM
  exact hs _ (hm.2.1 ‹i ≠ 0›)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.StageSelection
section -- module Hilbert16.Flags.MirrorLayer
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags
theorem nearestZero.reflect {s t : ℂ → ℂ} {r : ℝ} (hz : ‖nearestZero s‖ ≤ r) (he : s (nearestZero s) = 0)
    (hu : ∀ v,‖v‖ ≤ r → s v = 0 → v = nearestZero s)
    (hr : ∀ v,‖v‖ ≤ r → t (conj v) = conj (s v)) : nearestZero t = conj (nearestZero s) := by
  refine nearestZero_eq (r:=r) (by rwa [norm_conj]) (by rw [hr _ hz,he,map_zero]) ?_
  intro v hv hh
  have hv' : ‖conj v‖ ≤ r := by rwa [norm_conj]
  have hj := hr _ hv'
  rw [conj_conj,hh] at hj
  have hu := hu _ hv' (by simpa using congrArg conj hj.symm)
  rw [← hu,conj_conj]
namespace BandRoot
variable {H : ℂ × ℂ → ℂ} {d : ℕ} {z : ℂ}
lemma seed_reflect (h : AnalyticAt ℝ (along H) z.re) : seed H d (conj z) = conj (seed H d z) := by
  have ht (k : ℕ) : conj (iteratedDeriv k (along H) z.re) = iteratedDeriv k (along H) z.re := by
    apply conj_eq_iff_im.mpr
    have he : iteratedDeriv k (imCLM ∘ along H) z.re = (iteratedDeriv k (along H) z.re).im := by
      rw [iteratedDeriv_eq_iteratedFDeriv,imCLM.iteratedFDeriv_comp_left (h.contDiffAt (n:=k)) le_rfl]
      rfl
    rw [← he,show imCLM ∘ along H = 0 by funext t;rfl]
    simp
  rw [seed,seed,map_add,map_sum,conj_re,conj_im,show conj (along H z.re) = along H z.re from conj_ofReal _]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  simp only [TrialSegment.divided,real_smul,map_mul,conj_ofReal,map_pow,conj_I,ht]
  simp only [ofReal_div,ofReal_pow,ofReal_neg]
  rw [neg_pow,neg_pow Complex.I]
  ring
end BandRoot
namespace Layout
open Complexify Transfer
variable {α ι : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (bg : Fin (n+1) → (ι→ℂ) → ℂ) (a : α) {z : ℂ} {t : ι→ℂ}
public def mirrorSample (x : Point n (ι→ℂ)) : Point n (ι→ℂ) := (conj ∘ x.1,conj ∘ x.2)
public def RealLayers (U : Tree n (ι→ℂ) (n+1)) (y : ι→ℝ) :=
  ∀ᶠ t in 𝓝 (lift y),∀ u i,U.centerRow i (mirrorSample (u,t)) = conj (U.centerRow i (u,t))
lemma joint_mirror (hs : ∀ j,L.dep j → bg j (conj ∘ t) = conj (bg j t)) :
    L.jointPoint bg a (conj z,conj ∘ t) = mirrorSample (L.jointPoint bg a (z,t)) := by
  let b := fun j (_:ℂ) => bg j t
  let c := fun j (_:ℂ) => bg j (conj ∘ t)
  have hd (i) : L.path a c i (conj z) = conj (L.path a b i z) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [L.path_rule a c,L.path_rule a b,← L.rule_conj]
      exact L.rule_congr (hs _) (fun j hj _ => ih j hj)
  refine Prod.ext (funext fun i => ?_) rfl
  change Complex.exp (L.jointPath a bg i _) = conj (Complex.exp (L.jointPath a bg i _))
  change Complex.exp (L.path a c i (conj z)) = conj (Complex.exp (L.path a b i z))
  rw [hd,Complex.exp_conj]
lemma move_reflect (q : ι→ℂ) (w : ι→ℝ) (s : ℂ) :
    (conj ∘ q)+(conj s) • lift w = conj ∘ (q+s • lift w) := by
  ext j;simp [Complexify.lift]
end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.MirrorLayer
section -- module Hilbert16.Flags.ForwardArc
noncomputable section
open Function Filter Set Topology Complex Metric
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {φ : β → ℂ → ι → ℂ}
public structure ForwardArc (m : Filter β) (B : ℝ) (y : ι → ℝ) (φ : β → ℂ → ι → ℂ) : Prop where
  analytic : ∀ᶠ x in m,∀ z ∈ window B,AnalyticAt ℂ (φ x) z
  reflection : ∀ᶠ x in m,∀ z ∈ window B,φ x (conj z) = conj ∘ φ x z
  small : ∃ A : β → ℝ,Tendsto A m (𝓝 0) ∧ ∀ᶠ x in m,∀ z ∈ window B,‖φ x z - lift y‖ ≤ A x
namespace ForwardArc
variable (h : ForwardArc m B y φ)
include h
lemma reindex {γ : Type} {k : Filter γ} {s : γ → β} (hs : Tendsto s k m) : ForwardArc k B y (φ ∘ s) := by
  obtain ⟨A,ht,hb⟩ := h.small
  exact ⟨hs.eventually h.analytic,hs.eventually h.reflection,A ∘ s,ht.comp hs,hs.eventually hb⟩
lemma limit {z : β → ℂ} (hz : ∀ᶠ x in m,z x ∈ window B) :
    Tendsto (fun x => φ x (z x)) m (𝓝 (lift y)) := by
  obtain ⟨A,ht,hb⟩ := h.small
  exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ((hb.and hz).mono fun x h => h.1 _ h.2) ht)
lemma real : ∀ᶠ x in m,∀ u : ℝ,-B-1 < u → lift (retract (φ x u)) = φ x u := by
  filter_upwards [h.reflection] with x hx u hu
  have he := hx (u:ℂ) ⟨hu,by simp⟩
  rw [conj_ofReal] at he
  funext i
  exact conj_eq_iff_re.mp (congrFun he.symm i)
variable {a : β → α} {u : β → ℝ} (ha : Tendsto a m l) (hu : ∀ᶠ x in m,-B ≤ u x)
include hu
lemma recedes : Tendsto (fun x => retract (φ x (u x))) m (𝓝 y) := by
  have hq : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
  exact hq.continuousAt.tendsto.comp (h.limit (hu.mono fun _ h => ⟨by simpa using (sub_one_lt (-B)).trans_le h,by simp⟩))
public def centers (L : Layout f l n) (ha : Tendsto a m l) (hu : ∀ᶠ x in m,-B ≤ u x) : L.ArcCenters m B y :=
  ⟨a,ha,u,hu,_,h.recedes hu⟩
lemma cauchy (k : ℕ) (hk : 0 < k) : Tendsto (fun x => iteratedDeriv k (φ x) (u x:ℂ)) m (𝓝 0) := by
  obtain ⟨A,ht,hb⟩ := h.small
  have hq := (ht.const_mul (k.factorial:ℝ)).div_const ((1/4:ℝ)^k)
  rw [mul_zero,zero_div] at hq
  refine squeeze_zero_norm' ?_ hq
  filter_upwards [hu,h.analytic,hb] with x hx ha hb
  have hz := disc_in_window (z:=(u x:ℂ)) hx (by simp)
  let F := fun t => lift y-φ x t
  have hd : DifferentiableOn ℂ F (window B) := fun z h => (analyticAt_const.sub (ha z h)).differentiableAt.differentiableWithinAt
  have hs : ∀ z ∈ sphere (u x:ℂ) (1/4),‖F z‖ ≤ A x := fun z h => (norm_sub_rev _ _).trans_le (hb z (hz (sphere_subset_closedBall h)))
  have := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num) (hd.diffContOnCl_ball hz) hs
  unfold F at this
  rw [iteratedDeriv_const_sub hk,iteratedDeriv_neg,norm_neg] at this
  exact this
include ha in
theorem equipped (L : Layout f l n) : (h.centers L ha hu).Data φ ∧ (h.centers L ha hu).Around φ := by
  obtain ⟨A,ht,hb⟩ := h.small
  have he : ∀ᶠ x in m,-B-1 < u x := hu.mono fun _ hx => lt_of_lt_of_le (by linarith) hx
  refine ⟨⟨?_,?_,?_,h.cauchy hu⟩,1/4,by norm_num,1+‖lift y‖,by positivity,?_⟩
  · filter_upwards [he,h.analytic] with x hx hg
    exact hg (u x:ℂ) ⟨hx,by simp⟩
  · filter_upwards [he,h.real] with x hx hg
    exact (eventually_gt_nhds hx).mono fun t ht => hg t ht
  · filter_upwards [he,h.real] with x hx hg
    exact (hg _ hx).symm
  filter_upwards [hu,h.analytic,hb,ht.eventually_le_const one_pos] with x hx ha hb ht z hz
  have hZ := disc_in_window (z:=(u x:ℂ)) hx (by simp) hz
  refine ⟨ha _ hZ,?_⟩
  linarith [norm_sub_norm_le (φ x z) (lift y),hb _ hZ]
end ForwardArc
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ForwardArc
section -- module Hilbert16.Flags.SlowLine
noncomputable section
open Function Filter Set Topology Complex Metric
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (y w : ι → ℝ) (a : α)
public def inverseLeast (t : ℂ) := Complex.exp (-((L.slow 0 a:ℂ)*Complex.exp t))
public def probeLine (t : ℂ) := lift y+(L.inverseLeast a t) • lift w
lemma inverseLeast_eq (b : Fin (n+1) → ℂ → ℂ) (t : ℂ) :
    L.inverseLeast a t = (Complex.exp (L.path a b 0 t))⁻¹ := by
  rw [path_rule,rule,if_neg L.zero_free,if_pos rfl,inverseLeast,Complex.exp_neg]
lemma inverseLeast_bound {B : ℝ} {z : ℂ} (hz : z ∈ window B) (ha : 0 ≤ L.slow 0 a) :
    ‖L.inverseLeast a z‖ ≤ Real.exp (-(L.slow 0 a*(Real.exp (-B-1)/2))) := by
  rw [inverseLeast,Complex.norm_exp,Complex.neg_re,Complex.mul_re,ofReal_im,ofReal_re,zero_mul,sub_zero,
    Real.exp_le_exp,neg_le_neg_iff,Complex.exp_re]
  apply mul_le_mul_of_nonneg_left _ ha
  have hc := Real.one_sub_sq_div_two_le_cos (x:=z.im)
  have hx := abs_lt.mp hz.2
  have hu : 1/2 ≤ Real.cos z.im := by nlinarith [hx.1,hx.2]
  rw [div_eq_mul_one_div]
  exact mul_le_mul (Real.exp_le_exp.mpr hz.1.le) hu (by norm_num) (Real.exp_pos _).le
theorem probeLine_forward [l.NeBot] (B : ℝ) : ForwardArc l B y (L.probeLine y w) := by
  have h := (L.slow_grows L.zero_free)
  have ht := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (h.atTop_mul_const (half_pos (Real.exp_pos (-B-1)))))).mul_const ‖lift w‖
  rw [zero_mul] at ht
  refine ⟨.of_forall fun a z _ => ?_,.of_forall fun a z _ => ?_,_,ht,?_⟩
  · unfold probeLine inverseLeast;fun_prop
  · ext i;simp only [probeLine,inverseLeast,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complexify.lift,comp_apply,map_add,map_mul,
        map_neg,← Complex.exp_conj,conj_ofReal]
  filter_upwards [h.eventually_ge_atTop 0] with a ha z hz
  rw [probeLine,add_sub_cancel_left,norm_smul]
  exact mul_le_mul_of_nonneg_right (L.inverseLeast_bound a hz ha) (norm_nonneg _)
lemma ForwardArc.stationary {a : β → ι → ℝ} (h : Tendsto a m (𝓝 y)) (B : ℝ) :
    ForwardArc m B y (fun x _ => lift (a x)) := by
  have ht := (((analytic_lift y).continuousAt.tendsto.comp h).sub_const (lift y)).norm
  rw [sub_self,norm_zero] at ht
  exact ⟨.of_forall fun _ _ _ => analyticAt_const,.of_forall fun x _ _ => funext fun j => (conj_ofReal _).symm,
    _,ht,.of_forall fun _ _ _ => le_rfl⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SlowLine
section -- module Hilbert16.Flags.GradedJets
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags
variable {β E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : Filter β} {z : β → ℂ} {A B : β → ℝ} {N : ℕ} {f g : β → ℂ → E}
public structure GradedJets (m : Filter β) (A : β → ℝ) (N : ℕ) (f : β → ℂ → E) (z : β → ℂ) : Prop where
  smooth : ∀ᶠ x in m,ContDiffAt ℝ N (f x) (z x)
  large : ∀ᶠ x in m,1 ≤ A x
  bound : ∃ C ≥ (1:ℝ),∀ᶠ x in m,∀ k,0 < k → k ≤ N → ‖iteratedFDeriv ℝ k (f x) (z x)‖ ≤ C*(A x)^k
namespace GradedJets
lemma combine (h : ∀ᶠ x in m,ContDiffAt ℝ N (f x) (z x)) (ha : ∀ᶠ x in m,1 ≤ A x)
    (ht : ∀ k,0 < k → k ≤ N → ∃ C : ℝ,∀ᶠ x in m,‖iteratedFDeriv ℝ k (f x) (z x)‖ ≤ C*(A x)^k) :
    GradedJets m A N f z := by
  have hh : ∀ k : Fin N,∃ C : ℝ,∀ᶠ x in m,‖iteratedFDeriv ℝ (k.val+1) (f x) (z x)‖ ≤ C*(A x)^(k.val+1) :=
    fun k => ht _ (by omega) k.isLt
  choose c hc using hh
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨h,ha,max 1 C,le_max_left _ _,?_⟩
  filter_upwards [eventually_all.mpr hc,ha] with x hx ha k hk hk'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact (hx ⟨k,hk'⟩).trans (mul_le_mul_of_nonneg_right ((hC (mem_range_self _)).trans (le_max_right _ _)) (by positivity))
lemma of_receding {y : E} (h : RecedingJets m y N f z) (ha : ∀ᶠ x in m,1 ≤ A x) : GradedJets m A N f z := by
  refine combine h.smooth ha fun k hk hN => ⟨1,?_⟩
  filter_upwards [(h.jets k hk hN).eventually_le_const one_pos,ha] with x hx ha
  rw [one_mul];exact hx.trans (one_le_pow₀ ha)
lemma congr (h : GradedJets m A N f z) (he : ∀ᶠ x in m,f x =ᶠ[𝓝 (z x)] g x) : GradedJets m A N g z := by
  obtain ⟨C,hC,hh⟩ := h.bound
  refine ⟨(he.and h.smooth).mono fun _ h => h.2.congr_of_eventuallyEq h.1.symm,h.large,C,hC,?_⟩
  filter_upwards [he,hh] with x he hh k hk hN
  rw [← (he.iteratedFDeriv ℝ k).eq_of_nhds];exact hh k hk hN
lemma add (h : GradedJets m A N f z) (t : GradedJets m A N g z) : GradedJets m A N (f+g) z := by
  obtain ⟨C,hC,hh⟩ := h.bound
  obtain ⟨D,hD,ht⟩ := t.bound
  refine ⟨(h.smooth.and t.smooth).mono (fun _ h => h.1.add h.2),h.large,C+D,by linarith,?_⟩
  filter_upwards [h.smooth,t.smooth,hh,ht] with x hx hy hh ht k hk hN
  rw [Pi.add_apply,iteratedFDeriv_add_apply (hx.of_le (by exact_mod_cast hN)) (hy.of_le (by exact_mod_cast hN)),add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hh _ hk hN) (ht _ hk hN))
lemma zero (ha : ∀ᶠ x in m,1 ≤ A x) : GradedJets m A N (0 : β → ℂ → E) z := by
  refine ⟨.of_forall fun _ => contDiffAt_const,ha,1,le_rfl,?_⟩
  filter_upwards [ha] with x hx k hk hN
  simp only [Pi.zero_apply,iteratedFDeriv_zero,norm_zero,one_mul]
  positivity
lemma sum {I : Type} (s : Finset I) {F : I → β → ℂ → E} (ha : ∀ᶠ x in m,1 ≤ A x)
    (h : ∀ i ∈ s,GradedJets m A N (F i) z) : GradedJets m A N (∑ i ∈ s,F i) z := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty];exact zero ha
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))
lemma cost (h : GradedJets m A N f z) {H : β → ℝ} {g : E → F}
    (hb : ∀ᶠ x in m,1 ≤ B x) (hg : ∀ᶠ x in m,ContDiffAt ℝ N g (f x (z x)))
    (hu : ∀ᶠ x in m,∀ j ≤ N,‖iteratedFDeriv ℝ j g (f x (z x))‖ ≤ H x)
    (he : ∀ k,0 < k → k ≤ N → ∃ K,∀ᶠ x in m,H x * (A x)^k ≤ K * (B x)^k) :
    GradedJets m B N (fun x => g ∘ f x) z := by
  obtain ⟨C,hC,hh⟩ := h.bound
  refine combine ((h.smooth.and hg).mono fun _ h => h.2.comp _ h.1) hb fun k hk hN => ?_
  obtain ⟨K,hK⟩ := he _ hk hN
  refine ⟨(k.factorial:ℝ)*C^k*K,?_⟩
  filter_upwards [h.smooth,h.large,hg,hu,hh,hK] with x hx ha hg hu hh hK
  have ht (j) (hj : 1 ≤ j) (hj' : j ≤ k) : ‖iteratedFDeriv ℝ j (f x) (z x)‖ ≤ (C*A x)^j := by
    rw [mul_pow]
    exact (hh j hj (hj'.trans hN)).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by omega)) (by positivity))
  refine (Transfer.Gevrey.jet_comp hx hg hN ht (fun j hj => hu j (hj.trans hN))).trans ?_
  rw [mul_pow,show (k.factorial:ℝ)*H x*(C^k*A x^k) = (k.factorial:ℝ)*C^k*(H x*A x^k) by ring,mul_assoc ((k.factorial:ℝ)*C^k)]
  exact mul_le_mul_of_nonneg_left hK (by positivity)
lemma linear (h : GradedJets m A N f z) (P : E →L[ℝ] F) : GradedJets m A N (fun x => P ∘ f x) z := by
  obtain ⟨C,hC,hh⟩ := h.bound
  refine combine (h.smooth.mono fun _ h => P.contDiff.contDiffAt.comp _ h) h.large fun k hk hN => ⟨‖P‖*C,?_⟩
  filter_upwards [h.smooth,hh] with x hx hh
  rw [mul_assoc]
  exact (P.norm_iteratedFDeriv_comp_left hx (by exact_mod_cast hN)).trans
    (mul_le_mul_of_nonneg_left (hh _ hk hN) (norm_nonneg _))
end GradedJets
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.GradedJets
section -- module Hilbert16.Flags.GradedOps
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags
variable {β E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : Filter β} {z : β → ℂ} {A B : β → ℝ} {N : ℕ} {f g : β → ℂ → E}
namespace GradedJets
variable (h : GradedJets m A N f z)
include h
lemma compact {K : Set E} {g : E → F} (hK : IsCompact K)
    (hg : ∀ u ∈ K,ContDiffAt ℝ N g u) (ht : ∀ᶠ x in m,f x (z x) ∈ K) :
    GradedJets m A N (fun x => g ∘ f x) z := by
  let H := fun y => ∑ j ∈ Finset.range (N+1),‖iteratedFDeriv ℝ j g y‖
  have hh : ContinuousOn H K := continuousOn_finsetSum _ fun j hj y hy =>
    ((hg y hy).continuousAt_iteratedFDeriv (by exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).norm.continuousWithinAt
  obtain ⟨B,hB⟩ := hK.bddAbove_image hh
  refine h.cost (H:=fun _ => B) h.large (ht.mono fun _ hx => hg _ hx) ?_ (fun _ _ _ => ⟨B,.of_forall fun _ => le_rfl⟩)
  filter_upwards [ht] with x ht j hj
  exact (Finset.single_le_sum (f:=fun k => ‖iteratedFDeriv ℝ k g (f x (z x))‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))).trans (hB (mem_image_of_mem H ht))
lemma dilate {p : β → ℝ} (hz : ∀ᶠ x in m,1 ≤ B x)
    (hk : ∀ k,0 < k → k ≤ N → ∃ K,∀ᶠ x in m,|p x| * (A x)^k ≤ K*(B x)^k) :
    GradedJets m B N (fun x => p x • f x) z := by
  obtain ⟨C,hC,hh⟩ := h.bound
  refine combine (h.smooth.mono fun x hx => hx.const_smul (p x)) hz fun k hk' hN => ?_
  obtain ⟨K,hK⟩ := hk _ hk' hN
  refine ⟨C*K,?_⟩
  filter_upwards [h.smooth,hh,hK] with x hx hh hK
  rw [iteratedFDeriv_const_smul_apply (hx.of_le (by exact_mod_cast hN)),norm_smul,Real.norm_eq_abs,mul_assoc]
  calc
    _ ≤ |p x| * (C*(A x)^k) := mul_le_mul_of_nonneg_left (hh k hk' hN) (abs_nonneg _)
    _ = C*(|p x| * (A x)^k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hK (zero_le_one.trans hC)
lemma adjust_center {p : β → ℝ} (hp : ∀ᶠ x in m,1 ≤ p x) (ha : ∀ᶠ x in m,A x ≤ 8*p x^3) :
    GradedJets m (fun x => p x^4) N (fun x => p x • f x) z := by
  refine h.dilate (hp.mono fun _ hx => one_le_pow₀ hx) fun k hk _ => ⟨8^k,?_⟩
  filter_upwards [hp,ha,h.large] with x hp ha hh
  rw [abs_of_pos (zero_lt_one.trans_le hp)]
  calc
    _ ≤ p x^k*(8*p x^3)^k := mul_le_mul (le_self_pow₀ hp (by omega))
      (pow_le_pow_left₀ (by linarith) ha _) (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow,← mul_pow];congr 1;ring
lemma pair {g : β → ℂ → F} (hg : GradedJets m A N g z) :
    GradedJets m A N (fun x u => (f x u,g x u)) z := by
  let a := ContinuousLinearMap.inl ℝ E F
  let b := ContinuousLinearMap.inr ℝ E F
  refine ((h.linear a).add (hg.linear b)).congr (.of_forall fun x => .of_forall fun t => ?_)
  change (f x t,0) + (0,g x t) = _
  simp
end GradedJets
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.GradedOps
section -- module Hilbert16.Flags.BlendJet
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags
open Transfer Layout CauchyGreen
variable {N : ℕ} {f g h : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ} {A B C : ℝ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public structure JetCap (N : ℕ) (f : ℂ → E) (z : ℂ) (M : ℝ) : Prop where
  smooth : ContDiffAt ℝ N f z
  size : ∀ k ≤ N,‖iteratedFDeriv ℝ k f z‖ ≤ M
namespace JetCap
lemma le0 {f : ℂ → E} (h : JetCap N f z A) : 0 ≤ A := (norm_nonneg _).trans (h.size N le_rfl)
lemma vanish (h : 0 ≤ A) : JetCap N (0 : ℂ → E) z A :=
  ⟨contDiffAt_const,fun _ _ => by simp only [iteratedFDeriv_zero,Pi.zero_apply,norm_zero];exact h⟩
lemma weaken {f : ℂ → E} (h : JetCap N f z A) (hB : A ≤ B) : JetCap N f z B :=
  ⟨h.smooth,fun k hk => (h.size k hk).trans hB⟩
lemma congr {f g : ℂ → E} (h : JetCap N f z A) (he : f =ᶠ[𝓝 z] g) : JetCap N g z A :=
  ⟨h.smooth.congr_of_eventuallyEq he.symm,fun k hk => by rw [← (he.iteratedFDeriv ℝ k).eq_of_nhds];exact h.size k hk⟩
lemma sub (a : JetCap N f z A) (b : JetCap N g z B) : JetCap N (f-g) z (A+B) := by
  refine ⟨a.smooth.sub b.smooth,fun k hk => ?_⟩
  rw [iteratedFDeriv_sub_apply (a.smooth.of_le (by exact_mod_cast hk)) (b.smooth.of_le (by exact_mod_cast hk))]
  exact (norm_sub_le _ _).trans (add_le_add (a.size k hk) (b.size k hk))
lemma add (a : JetCap N f z A) (b : JetCap N g z B) : JetCap N (f+g) z (A+B) := by
  refine ⟨a.smooth.add b.smooth,fun k hk => ?_⟩
  rw [iteratedFDeriv_add_apply (a.smooth.of_le (by exact_mod_cast hk)) (b.smooth.of_le (by exact_mod_cast hk))]
  exact (norm_add_le _ _).trans (add_le_add (a.size k hk) (b.size k hk))
lemma multiply (a : JetCap N u z A) (b : JetCap N f z B) : JetCap N (fun t => u t • f t) z (2^N*A*B) := by
  refine ⟨a.smooth.smul b.smooth,fun k hk => ?_⟩
  have hb (j : ℕ) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j (ofReal ∘ u) z‖ ≤ A := by
    have hh := ofRealCLM.norm_iteratedFDeriv_comp_left a.smooth (by exact_mod_cast (hj.trans hk))
    rw [Complex.ofRealCLM_norm,one_mul] at hh
    exact hh.trans (a.size _ (hj.trans hk))
  have ha := Gevrey.jet_mul (ofRealCLM.contDiff.contDiffAt.comp _ a.smooth) b.smooth hk hb (fun j hj => b.size _ (hj.trans hk))
  exact ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) a.le0) b.le0)
lemma mix (a : JetCap N u z C) (b : JetCap N (f-h) z B) (c : JetCap N (g-h) z B) :
    JetCap N (mixture u f g - h) z (B+2^N*C*(B+B)) := by
  refine (c.add (a.multiply (b.sub c))).congr (.of_forall fun w => ?_)
  simp only [mixture,Pi.add_apply,Pi.sub_apply,sub_sub_sub_cancel_right];abel
lemma defect (h : JetCap 2 f z A) : jetNorm (dbar f) z ≤ 2*A := by
  rw [two_mul]
  exact (Layout.dbar_size h.smooth).trans (add_le_add (h.size _ one_le_two) (h.size _ le_rfl))
lemma mix_defect (a : JetCap 2 u z A) (b : JetCap 2 (f-g) z B) (hg : ContDiffAt ℝ 2 g z) :
    jetNorm (dbar (mixture u f g)) z ≤ jetNorm (dbar g) z + 8*A*B := by
  have hm := a.multiply b
  refine (dbar_jet_add hg hm.smooth).trans (add_le_add_right (hm.defect.trans_eq ?_) _)
  ring
end JetCap
variable {β : Type} {m : Filter β} {f : β → ℂ → E} {z : β → ℂ} {A : β → ℝ}
lemma GradedJets.cap (h : GradedJets m A N f z) (hb : ∀ᶠ x in m,‖f x (z x)‖ ≤ 1) :
    ∃ C ≥ (1:ℝ),∀ᶠ x in m,JetCap N (f x) (z x) (C*(A x)^N) := by
  obtain ⟨C,hC,hh⟩ := h.bound
  refine ⟨C,hC,?_⟩
  filter_upwards [h.smooth,h.large,hh,hb] with x hx ha hh hb
  refine ⟨hx,fun k hk => ?_⟩
  rcases k.eq_zero_or_pos with rfl|hu
  · rw [norm_iteratedFDeriv_zero]
    exact hb.trans (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ ha))
  exact (hh k hu hk).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha hk) (zero_le_one.trans hC))
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.BlendJet
section -- module Hilbert16.Flags.ScaleGrade
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {m : Filter β} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {B : ℝ} {P : L.TargetFamily m B (Y:=Y)} {bg : Fin (n+1) → Y → ℂ} {K : Set Y}
  (S : P.Attains bg K) {i j : Fin (n+1)} {N : ℕ}
public def grade (P : L.TargetFamily m B (Y:=Y)) (i : Fin (n+1)) (x : β) := (P.speed i x)^3
public def fieldAt (P : L.TargetFamily m B (Y:=Y)) (i : Fin (n+1)) (x : β) := L.path (P.anchor x) (P.background x) i
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] in
lemma ForwardBounds.grade {t : Fin (n+1)} (h : P.ForwardBounds t) (i : Fin (n+1)) : ∀ᶠ x in m,1 ≤ P.grade i x :=
  ((h.grows i).eventually_ge_atTop 1).mono fun _ h => one_le_pow₀ h
include S in
theorem Attains.free_grade (hi : ¬L.dep i) (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2) (N : ℕ) :
    GradedJets m (P.grade i) N (P.fieldAt i) P.place := by
  obtain ⟨M,hM⟩ := S.control B
  have hE (k : ℕ) : ∃ K > 0,∀ᶠ x in m,Flags.Estimate (P.fieldAt i x) (P.place x)
      (L.realPath (P.anchor x) (S.test x) i (P.place x).re) (P.speed i x) k K 1 := by
    obtain ⟨K,hK,hh⟩ := P.front_estimate M 2 k (le_refl i)
    refine ⟨K,hK,?_⟩
    filter_upwards [hM,(hh 1 one_pos),P.lower,hw,S.rates,(S.grows i).eventually_gt_atTop 0]
      with x hm hx hu hw hr hD
    have hz : P.place x ∈ L.angularStrip (P.anchor x) (S.test x) i B 2 :=
      ⟨hu,by simp only [hr,le_div_iff₀ hD];exact hw⟩
    have hh := hx _ hm hz
    rw [hr,show L.path (P.anchor x) (S.test x) i = P.fieldAt i x from
      funext fun _ => L.free_path_independent _ _ _ _ hi] at hh
    exact hh
  obtain ⟨_,_,hh⟩ := hE 0
  refine GradedJets.combine (hh.mono fun _ h => h.analytic.restrictScalars.contDiffAt) ((S.forward_bounds hw).grade i) fun k hk _ => ?_
  obtain ⟨C,hC,hb⟩ := hE k
  refine ⟨C*2^(3*k),?_⟩
  filter_upwards [hb] with x hb
  let y := L.realPath (P.anchor x) (S.test x) i (P.place x).re
  have hy : 1 ≤ y := hb.large
  calc
    _ ≤ C*y*Real.log y^(2*k) := (ExpJets.real_complex hb.analytic k).trans hb.jet_bound
    _ ≤ C*y*y^(2*k) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hy)
      (Real.log_le_self (by positivity)) _) (by positivity)
    _ ≤ C*(2*P.speed i x)^(3*k) := by
      rw [mul_assoc,← pow_succ']
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hy (by omega)).trans
        (pow_le_pow_left₀ (by positivity) (by linarith [hb.speed]) _)) hC.le
    _ = _ := by rw [mul_pow,grade,← pow_mul,mul_assoc]
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] in
lemma ForwardBounds.cexp_grade (h : P.ForwardBounds i) (hi : L.dep i) (hj : L.coeff i j ≠ 0)
    (he : GradedJets m (P.grade j) N (P.fieldAt j) P.place) :
    GradedJets m (P.grade i) N (fun x => Complex.exp ∘ P.fieldAt j x) P.place := by
  have hji := ((L.coeff_le_child hj).trans_lt (L.child_lt hi)).le
  obtain ⟨D,hd⟩ := ((h.size j hji).norm_left.mul (Asymptotics.isBigO_refl (P.speed j) m) |>.trans (h.chain i j hi hj)).bound
  let X := fun x => ‖Complex.exp (P.path j x)‖
  refine he.cost (H:=X) (h.grade i) (.of_forall fun _ => (analyticAt_cexp.restrictScalars (𝕜:=ℝ)).contDiffAt)
    (.of_forall fun x k _ => ?_) fun k hk _ => ⟨D,?_⟩
  · refine (ExpJets.real_complex analyticAt_cexp k).trans_eq ?_
    rw [iteratedDeriv_eq_iterate,Complex.iter_deriv_exp]
    rfl
  filter_upwards [hd,h.sorted j hji,(h.grows j).eventually_ge_atTop 1] with x hd hu hx
  have hX : X x * P.speed j x ≤ D*P.speed i x := by
    simpa only [Pi.mul_apply,comp_apply,norm_mul,norm_norm,Real.norm_of_nonneg (zero_le_one.trans hx),
      Real.norm_of_nonneg (zero_le_one.trans (hx.trans hu))] using hd
  have hD := (mul_nonneg (show 0 ≤ X x from norm_nonneg _) (zero_le_one.trans hx)).trans hX
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 3*k ≠ 0)
  change X x*(P.speed j x ^ 3)^k ≤ D*(P.speed i x ^3)^k
  rw [← pow_mul,← pow_mul,hs,pow_succ',pow_succ',← mul_assoc,← mul_assoc]
  exact mul_le_mul hX (pow_le_pow_left₀ (by positivity) hu _) (by positivity) hD
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.ScaleGrade
section -- module Hilbert16.Flags.PathGrade
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {m : Filter β} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {B : ℝ} {P : L.TargetFamily m B (Y:=Y)} {bg : Fin (n+1) → Y → ℂ} {K : Set Y}
  (S : P.Attains bg K) {i j : Fin (n+1)} {N : ℕ}
include S in
theorem Attains.path_grade {y : Y}
    (h : ∀ i,L.dep i → RecedingJets m (bg i y) N (fun x => P.background x i) P.place)
    (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2) :
    GradedJets m (P.grade i) N (P.fieldAt i) P.place := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : L.dep i
    swap
    · exact S.free_grade hi hw N
    have hf := S.forward_bounds hw
    let H := fun j x z => (L.coeff i j:ℂ)*Complex.exp (P.fieldAt j x z)
    have he : P.fieldAt i = (∑ j,H j) + fun x => P.background x i := by
      funext x z
      simp only [Pi.add_apply,Finset.sum_apply,H,fieldAt]
      rw [L.path_rule,rule,if_pos hi]
    rw [he]
    refine (GradedJets.sum _ (hf.grade i) (fun j _ => ?_)).add (GradedJets.of_receding (h i hi) (hf.grade i))
    by_cases hj : L.coeff i j = 0
    · rw [show H j = 0 by funext x z;simp [H,hj]]
      exact GradedJets.zero (hf.grade i)
    have hj' := (L.coeff_le_child hj).trans_lt (L.child_lt hi)
    have hz : ∀ᶠ x in m,|(P.place x).im| * P.speed j x ≤ 2 := by
      filter_upwards [hw,hf.sorted j hj'.le] with x hw hv
      exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans hw
    exact (hf.cexp_grade hi hj (ih j hj' hz)).linear (DiscEstimate.gradient (L.coeff i j))
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.PathGrade
section -- module Hilbert16.Flags.DiscRates
noncomputable section
open Function Set Filter Topology Complex Metric
namespace Hilbert16.Flags.DiscEstimate
variable {F : ℂ → ℂ} {z : ℂ} {r M K : ℝ}
lemma DiscData.weaken {N : ℕ} (h : DiscData N F z M) (hk : M ≤ K) : DiscData N F z K :=
  ⟨h.smooth,h.value.trans hk,fun j hj => (h.defect j hj).trans hk⟩
theorem derivative_radius (N : ℕ) : ∃ C ≥ (0:ℝ),∀ {F : ℂ → ℂ} {z : ℂ} {r M : ℝ},r ∈ Ioc 0 1 →
    (∀ w,dist w z ≤ r → DiscData N F w M) →
    ‖iteratedFDeriv ℝ N F z‖ ≤ C*M/r^N := by
  obtain ⟨D,hD,hh⟩ := disc_derivatives
  let K := 2*(N:ℝ)+1
  have hk : 1 ≤ K := by unfold K; linarith
  have hk' : 0 < K := zero_lt_one.trans_le hk
  refine ⟨(D*K)^N,by positivity,?_⟩
  intro F z r M hr h
  have hq : r/K ∈ Ioc (0:ℝ) 1 := ⟨div_pos hr.1 hk',(div_le_self hr.1.le hk).trans hr.2⟩
  have hu : 2*N*(r/K) ≤ r := by
    rw [← mul_div_assoc,div_le_iff₀ hk',mul_comm r]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.1.le
  have he := hh N hq (fun w hw => h w (hw.trans hu))
  rw [div_div_eq_mul_div,div_pow,div_mul_eq_mul_div] at he
  exact he
theorem derivative_rate (N k q : ℕ) : ∃ C ≥ (0:ℝ),∀ {F : ℂ → ℂ} {z : ℂ} {v : ℝ},|v| ∈ Ioc 0 1 →
    (∀ w,dist w z ≤ |v|^k → DiscData N F w (2*(2*|v|)^(q+k*N))) →
    ‖iteratedFDeriv ℝ N F z‖ ≤ C*|v|^q := by
  obtain ⟨C,hC,hh⟩ := derivative_radius N
  refine ⟨(C*2)*2^(q+k*N),by positivity,?_⟩
  intro F z v hv h
  have hr : |v|^k ∈ Ioc (0:ℝ) 1 := ⟨pow_pos hv.1 _,pow_le_one₀ hv.1.le hv.2⟩
  refine (hh hr h).trans_eq ?_
  rw [div_eq_iff (pow_ne_zero _ hr.1.ne'),mul_pow,pow_add |v|,pow_mul]
  ring
end Hilbert16.Flags.DiscEstimate
namespace Hilbert16.Flags
variable {β : Type} {m : Filter β} {v : β → ℝ}
public def depthRadius (v : β → ℝ) (k : ℕ) (x : β) := |v x|^k
lemma depth_decay (hv : Tendsto v m (𝓝 0)) {k : ℕ} (hk : 0 < k) : Tendsto (depthRadius v k) m (𝓝 0) := by
  have h := hv.abs.pow k
  rw [abs_zero,zero_pow hk.ne'] at h;exact h
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.DiscRates
section -- module Hilbert16.Flags.LayerThick
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+4 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
include hg hs hp hi ha hb hv hM hA h₂ hd hf hk
theorem Data.thick_jets : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N q : ℕ,N+(q+(k+3)*N) ≤ d+3 →
    ∃ C ≥ (0:ℝ),∀ᶠ x in (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,v x ≠ 0 → ‖iteratedFDeriv ℝ N (((P.adjustment bg w φ U) i (d+2)) x) ((P.atHeight v) x)‖ ≤ C*|v x|^q := by
  have hr := depth_decay hv (by omega : 0 < k+3)
  let u := depthRadius v (k+3)
  let t := im ∘ (Prod.snd : β × ℂ → ℂ)
  let W := surround m (P.atHeight v) u
  let G := ha.disc hb v hr
  have hV : Tendsto t W (𝓝 0) := surround.height hr (hv.congr' (.of_forall fun _ => (point_im _ _).symm))
  have hZ := ha.disc_place hb v hr
  obtain ⟨h₁,h₃⟩ := ha.in_disc hb v hr
  let Y := G.scene bg ((P.provision bg w U.root φ (d+2)) ∘ Prod.fst) t
  have hu := h₁.layer_data hg hs hp hi h₃ hV hM hA (by linarith : 2 ≤ p+1)
    (by linarith : p+1+3 ≤ (d:ℝ)) hf (i:=i)
  obtain ⟨ε,hε,hu⟩ := ((TestPath.small_parameters one_pos).and hu).exists
  have hsmall := hv.abs.eventually_le_const (by simp : |(0:ℝ)| < 1)
  have hw : ∀ᶠ x in m,u x ≤ |((P.atHeight v) x).im| := by
    filter_upwards [hsmall] with x hx
    rw [atHeight,point_im]
    exact (pow_le_pow_of_le_one (abs_nonneg _) hx (by omega : 1 ≤ k+3)).trans_eq (pow_one _)
  filter_upwards [TestPath.small_parameters (half_pos hε.1)] with δ hδ N q hq
  have hW : surround ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) (P.atHeight v) u ≤ W := surround.mono_base TargetFamily.part_le
  have ht : surround ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) (P.atHeight v) u ≤ Y.part A (p+1) i ε :=
    ha.surround_active (R:=1) hg hs hp.outer.profile hi hb hv hr (by omega : 0 < d+2)
      (.of_forall fun _ => (one_mul _).ge)
      hp.outer.pos h₂ (lt_add_one _) hk hδ.1.le (hδ.2.trans_lt (half_lt_self hε.1)) i
  obtain ⟨C,hC,hh⟩ := DiscEstimate.derivative_rate N (k+3) q
  refine ⟨C,hC,?_⟩
  have hD := (hu N (q+(k+3)*N) hq).filter_mono ht
  rw [hZ] at hD
  filter_upwards [surround.every.mp hD,surround.every.mp ((surround.double hw).filter_mono hW),
    hsmall.filter_mono TargetFamily.part_le] with x hx he hs hv
  refine hh ⟨abs_pos.mpr hv,hs⟩ fun w hw => (hx w hw).weaken ?_
  have hh := he w hw
  rw [atHeight,point_im] at hh
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hh _) (by norm_num)
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.LayerThick
section -- module Hilbert16.Flags.LayerRecedes
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+4 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
include hg hs hp hi ha hb hv hM hA h₂ hd
lemma Data.layer_on_axis {δ : ℝ} (he : δ ∈ Ioc (0:ℝ) 1) (N : ℕ) :
    ∀ᶠ x in (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,v x = 0 → ‖iteratedFDeriv ℝ N (((P.layerShift bg w φ U) i (d+2)) x) ((P.atHeight v) x)‖ ≤ ‖iteratedDeriv N (along ((P.equation bg w U.root φ) x)) ((P.atHeight v) x).re‖ := by
  have h₀ : (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ ≤ m := TargetFamily.part_le
  rcases (Fin.le_last i).eq_or_lt with rfl|hj
  · obtain ⟨g,hh⟩ := ha.branch hg hs hp.outer.profile hi
    filter_upwards [ha.last_layer hg hs hp hi hb hv h₂ (by linarith : p+3 ≤ (d:ℝ)) δ,
      (Corrects.agrees hg hs hp.outer.profile ha hh).filter_mono h₀] with x hx hh he
    have hpoint : (P.atHeight v) x = P.u x := by rw [atHeight,he,point_zero]
    have hS := hx.2
    rw [P.layerShift_last,hpoint] at hS ⊢
    rw [ofReal_re,← (hh.agreesAt (d+2)).iteratedDeriv_eq,
      iteratedDeriv_line (s:=ofReal) (e:=1) (fun _ => ofRealCLM.hasDerivAt) hS,one_pow,one_mul]
    exact ExpJets.real_complex hS _
  obtain ⟨⟨Q,C,hr,hQ⟩,_⟩ := ha.regionsAt hg hs hp.outer.profile hi hb hv (d+2) (by omega)
  filter_upwards [hQ.active_height hr hg hs hM hA h₂ he hj] with x hx hu
  exact (hx ((point_im _ _).trans hu)).elim
include hf hk in
theorem Data.layer_recedes : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,N+(1+(k+3)*N) ≤ d+3 → RecedingJets ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) 0 N ((P.layerShift bg w φ U) i (d+2)) (P.atHeight v) := by
  have hd' : p+3 ≤ (d:ℝ) := by linarith
  filter_upwards [TestPath.small_parameters one_pos,ha.thick_jets hg hs hp hi hb hv hM hA h₂ hd hf hk (i:=i),
    ha.layer_data hg hs hp hi hb hv hM hA h₂ hd' hf (i:=i)] with δ hδ ht hD N hN
  have h₀ : (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ ≤ m := TargetFamily.part_le
  let g := fun x => seed ((P.equation bg w U.root φ) x) (d+2)
  have hg' : RecedingJets ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) 0 N g (P.atHeight v) := (ha.seed_recedes hg hs hp.outer.profile hi hv N (d+2)).mono h₀
  have hreg := ((hD N 1 (by omega)).mono fun _ h => h.smooth.of_le (m:=N) (by exact_mod_cast Nat.le_succ N))
  have hu : Tendsto (fun x => ((P.adjustment bg w φ U) i (d+2)) x ((P.atHeight v) x)) ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) (𝓝 0) := by
    have hd := (hv.abs.const_mul 2).mono_left h₀
    rw [abs_zero,mul_zero] at hd
    exact squeeze_zero_norm' ((hD 0 1 (by omega)).mono fun _ h => by simpa only [pow_one] using h.value) hd
  have hs' := hg'.value.add hu
  rw [zero_add] at hs'
  refine ⟨(hg'.smooth.and hreg).mono (fun _ h => h.1.add h.2),hs',fun j hj hj' => ?_⟩
  obtain ⟨C,hC,hh⟩ := ht j 1 ((Nat.add_le_add hj' (Nat.add_le_add_left (Nat.mul_le_mul_left _ hj') 1)).trans hN)
  have he := (((ha.vertical hg hs hp.outer.profile hi hv).coeff j).norm.mono_left h₀).add
    ((hg'.jets j hj hj').add ((hv.abs.const_mul C).mono_left h₀))
  simp only [norm_zero,abs_zero,mul_zero,add_zero] at he
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hh,hg'.smooth,hreg,ha.layer_on_axis hg hs hp hi hb hv hM hA h₂ hd hδ j] with x hh hg hb hz
  by_cases hx : v x = 0
  · exact (hz hx).trans (le_add_of_nonneg_right (by positivity))
  have hh := hh hx
  rw [pow_one] at hh
  change ‖iteratedFDeriv ℝ j (g x + ((P.adjustment bg w φ U) i (d+2)) x) ((P.atHeight v) x)‖ ≤ _
  rw [iteratedFDeriv_add_apply (hg.of_le (by exact_mod_cast hj')) (hb.of_le (by exact_mod_cast hj'))]
  exact ((norm_add_le _ _).trans (add_le_add_right hh _)).trans (le_add_of_nonneg_left (norm_nonneg _))
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.LayerRecedes
section -- module Hilbert16.Flags.TaperSeed
noncomputable section
open Function Set Filter Topology Metric Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p ε : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {J K : Set (ι → ℂ)}
lemma Tested.taper_nesting [m.NeBot] (S : P.Tested bg J K 0 A U p) (he : ε ∈ Ioc (0:ℝ) (1/5)) :
    ∀ᶠ x in m,(∀ i,L.TaperAt (P.anchor x) (P.background x) i ε B (P.place x)) →
      L.Tapers (P.anchor x) (P.background x) ε A B p (P.place x) := by
  let T := S.family
  have he' : ε/4 ∈ Ioc (0:ℝ) 1 := ⟨by linarith [he.1],by linarith [he.2]⟩
  have he'' : 5*ε ∈ Ioc (0:ℝ) 1 := ⟨by linarith [he.1],by linarith [he.2]⟩
  have ht := eventually_all.mpr fun i => T.every.mp ((T.here _ _).filter_mono (T.core_zone i 0 he'))
  filter_upwards [S.same,S.stage,P.lower,ht] with x hx hl hp ht h
  let D := T.D x
  let u := P.place x
  have hu := (T.back _ _).le.trans hl
  have hc (i) {t : ℝ} (het : t ∈ Ioc (0:ℝ) 1) : u ∈ D.core i t ↔ u ∈ L.targetCore (P.anchor x) (P.background x) B i t := by
    rw [hx.2.1.core D hu i het,hx.1]
    exact ⟨fun h => ⟨⟨hp,h.1.2⟩,h.2⟩,fun h => ⟨⟨hu,h.1.2⟩,h.2⟩⟩
  have hz (i) : u ∈ D.zone i ↔ u ∈ L.targetZone (P.anchor x) (P.background x) A B p i := by
    rw [hx.2.1.zone D hu i,hx.1]
    exact ⟨fun h => ⟨⟨hp,h.1.2⟩,h.2⟩,fun h => ⟨⟨hu,h.1.2⟩,h.2⟩⟩
  refine ⟨h,fun i hi => (hz i).mp (ht i u ((hc i he').mpr hi) hl).1,fun i j hij hi => ?_⟩
  exact (hc i he'').mp (D.core_antitone ⟨one_pos,le_rfl⟩ he'' he''.2
    (D.core_nested hij (D.zone_sector j ((hz j).mpr hi))))
end Hilbert16.Flags.Layout.TargetFamily
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable {P bg w F φ} {v : β → ℝ} {d : ℕ}
  {c : ℝ} [l.NeBot] {W₀ : Filter (Point n (ι → ℂ))}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.PivotProfile y bg (lift w) F c W₀) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hv : Tendsto v m (𝓝 0))
variable (hb : P.Around φ) {A M p ε : ℝ} (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p)
  (hd : 0 < d) (he : ε ∈ Ioc (0:ℝ) (1/5))
include hg hs hp hi ha hb hv hd he
lemma Data.taper_at_seed (i : Fin (n+1)) : ∀ᶠ x in m,L.TaperAt (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w F φ d) v)) x) i ε B ((P.atHeight v) x) := by
  obtain ⟨⟨Q,C,hr,hQ⟩,hX⟩ := ha.regionsAt hg hs hp hi hb hv d hd
  obtain ⟨S⟩ := hQ.attains hr hg hs univ_mem
  obtain ⟨M,hM⟩ := S.control B
  obtain ⟨R,_,hR⟩ := L.forward_estimate B M 2 1 (le_refl i)
  have hψ := ha.provision_recedes hg hs hp hi hv hb 1 d
  have h₀ := near_background hg hψ.value
  have ht := P.far.eventually (L.holomorphic_strip B M 2 i)
  filter_upwards [P.far.eventually (hR (1/8) (by norm_num)),((P.scene bg (P.provision bg w F φ d) v)).lower,hX,S.rates,S.matchAt,hM,
    (S.grows i).eventually_ge_atTop 4,h₀,ht] with x hx hl hh hr hS hm h₁ h₀ ht
  refine taper_at hl ⟨he.1,by linarith [he.2]⟩ h₁ (by rw [show ((P.atHeight v) x).re = _ from point_re _ _];exact hh.2 i) fun hw => ?_
  have hs' : L.rate (P.a x) (S.test x) i (((P.scene bg (P.provision bg w F φ d) v)).place x).re = ((P.scene bg (P.provision bg w F φ d) v)).speed i x := hr i
  have hh' : ((P.scene bg (P.provision bg w F φ d) v)).place x ∈ L.angularStrip (P.a x) (S.test x) i B 2 :=
    ⟨hl,by change _ ≤ 2/L.rate (P.a x) (S.test x) i (((P.scene bg (P.provision bg w F φ d) v)).place x).re; rw [hs',le_div_iff₀ (show 0 < ((P.scene bg (P.provision bg w F φ d) v)).speed i x by linarith)];exact hw⟩
  have hi := (hx _ hm _ hh').phase_error
  rw [hS.1.path,hs'] at hi
  refine ⟨?_,hi.trans ((mul_le_mul_of_nonneg_left hw (by norm_num)).trans_eq (by norm_num))⟩
  change ContinuousAt (L.path (P.a x) (fun i => bg i ∘ (P.provision bg w F φ d) x) i) ((P.atHeight v) x)
  rw [joint_path_comp]
  have hA := (ht _ hm _ hl _ hh'.2).2.2
  rw [point_re_im] at hA
  have hj := L.jointPath_analytic (i:=i) (fun k _ => h₀ k) (fun k hk _ => hA k hk)
  exact hj.continuousAt.comp_of_eq (continuousAt_id.prodMk hh.1) rfl
include hM hA h₂ in
theorem Data.tapers : ∀ᶠ x in m,L.Tapers (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w F φ d) v)) x) ε A B p ((P.atHeight v) x) := by
  rcases m.eq_or_neBot with hm|hm
  · simp [hm]
  obtain ⟨⟨Q,C,hr,hQ⟩,_⟩ := ha.regionsAt hg hs hp hi hb hv d hd
  obtain ⟨_,T,_⟩ := hQ.fixedTest hr hg hs hM hA univ_mem 0 h₂
  filter_upwards [T.taper_nesting he,eventually_all.mpr (ha.taper_at_seed hg hs hp hi hv hb hd he)] with x hx hg
  exact hx hg
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.TaperSeed
section -- module Hilbert16.Flags.StageRoot
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot Expansion Metric
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
public def switches (ε : ℝ) (x : β) :=
  L.gates (P.a x) (fun j => bg j ∘ P.provision bg w U.root φ d x) ε
public def switched (ε : ℝ) (u : ℕ) (x : β) := fullBlend (P.switches bg w φ U d ε x)
  (fun i => P.layerShift bg w φ U i d x) (seed (P.equation bg w U.root φ x) d) u
public def joined (ε : ℝ) (u : ℕ) (x : β) := prolong (φ x) (lift w) (P.switched bg w φ U d ε u x)
lemma taper_width : Tendsto (fun t : ℝ => 5*t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h := (tendsto_id.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).const_mul 5
    rw [mul_zero] at h;exact h
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_pos (by norm_num : (0:ℝ)<5) ht
variable {P bg w F φ U i d} {v : β → ℝ} {V : Tree n (ι → ℂ) (n+1)}
  {c A p M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+3 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
include hg hs hp hi ha hb hv hM hA h₂ hd hf
theorem Data.switched_near : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in m,∀ u,L.Protected (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p u ((P.atHeight v) x) →
    ‖((P.switched bg w φ U (d+2))) ε u x ((P.atHeight v) x) - ((fun x => seed ((P.equation bg w U.root φ) x) (d+2))) x ((P.atHeight v) x)‖ ≤ |v x|^(d+3) := by
  have ht := taper_width.eventually (eventually_all.mpr (ha.all_layers hg hs hp hi hb hv hM hA h₂ hd hf))
  filter_upwards [ht,TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε ht he
  filter_upwards [ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) he,
    eventually_all.mpr fun j => eventually_inf_principal.mp (ht j)] with x hx ht u hu
  refine hx.near (fun i => (P.layerShift bg w φ U) i (d+2) x) (((fun x => seed ((P.equation bg w U.root φ) x) (d+2))) x) (by positivity) (fun j hj => ?_) hu
  have hh := (ht j hj).1
  simp only [TargetFamily.discSize,scene,atHeight,point_im] at hh
  rw [layerShift,add_sub_cancel_left]
  exact hh
omit hf hd in
theorem Data.switched_own {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) (i : Fin (n+1)) :
    ∀ᶠ x in ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).part A p i (ε/4),((P.switched bg w φ U (d+2))) ε (i.val+1) x =ᶠ[𝓝 ((P.atHeight v) x)] (P.layerShift bg w φ U) i (d+2) x := by
  refine eventually_inf_principal.mpr ?_
  filter_upwards [ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) he] with x h hi
  exact h.own _ _ hi
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.StageRoot
section -- module Hilbert16.Flags.TaperGrade
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags
variable {β E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : Filter β} {z : β → ℂ} {A B : β → ℝ} {N : ℕ} {f g : β → ℂ → E}
namespace GradedJets
lemma fixed (P : ℂ →L[ℝ] E) (ha : ∀ᶠ x in m,1 ≤ A x) : GradedJets m A N (fun _ => ⇑P) z := by
  refine combine (.of_forall fun _ => P.contDiff.contDiffAt) ha fun k hk _ => ⟨‖P‖,?_⟩
  filter_upwards [ha] with x ha
  apply le_trans _ (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ ha))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ P = (fun _ => P) from funext fun _ => P.fderiv]
  rcases k.eq_zero_or_pos with rfl|hk
  · rw [norm_iteratedFDeriv_zero]
  rw [iteratedFDeriv_const_of_ne hk.ne',Pi.zero_apply,norm_zero];exact norm_nonneg _
public def transition (ε : ℝ) (p : ℝ × ℝ) := Real.smoothTransition (p.2/(ε*|p.1|)-1)
variable {θ : β → ℂ → ℂ} {ε : ℝ} (he : 0 < ε)
include he in
lemma taper (h : GradedJets m A N θ z)
    (hb : ∀ᶠ x in m,|(z x).im| ∈ Ioc 0 1 ∧ A x ≤ 8*(((fun x => |Complex.im (z x)|⁻¹)) x)^3 ∧
      |(θ x (z x)).im| ≤ Real.pi/2 ∧ ((fun x => |Complex.im (z x)|⁻¹)) x*((fun x t => Real.cos (Complex.im (θ x t)))) x (z x) ∈ Icc 0 (20*ε)) :
    GradedJets m (fun x => (((fun x => |Complex.im (z x)|⁻¹)) x)^4) N (fun x t => Real.smoothTransition (((fun x t => Real.cos (Complex.im (θ x t)))) x t/(ε*|t.im|)-1)) z := by
  have hh : GradedJets m A N ((fun x t => Real.cos (Complex.im (θ x t)))) z :=
    (h.linear imCLM).compact isCompact_Icc (fun _ _ => Real.contDiff_cos.contDiffAt)
      (hb.mono fun _ h => abs_le.mp h.2.2.1)
  have hp : ∀ᶠ x in m,1 ≤ ((fun x => |Complex.im (z x)|⁻¹)) x := hb.mono fun _ h => (one_le_inv₀ h.1.1).mpr h.1.2
  have ha : ∀ᶠ x in m,A x ≤ 8*(((fun x => |Complex.im (z x)|⁻¹)) x)^3 := hb.mono fun _ h => h.2.1
  have hG := ((fixed (N:=N) (z:=z) imCLM h.large).adjust_center hp ha).pair (hh.adjust_center hp ha)
  let K := ({-1,1} : Set ℝ) ×ˢ Icc 0 (20*ε)
  have hK : IsCompact K := (isCompact_singleton.insert _).prod isCompact_Icc
  have hS (p) (hp : p ∈ K) : ContDiffAt ℝ N (transition ε) p := by
    have he' : p.1 ≠ 0 := by rcases hp.1 with h|h <;> simp only [Set.mem_singleton_iff] at * <;> rw [h] <;> norm_num
    exact Real.smoothTransition.contDiff.contDiffAt.comp _ ((contDiffAt_snd.div
      (contDiffAt_const.mul (contDiffAt_fst.abs he')) (mul_ne_zero he.ne' (abs_ne_zero.mpr he'))).sub contDiffAt_const)
  have ht : ∀ᶠ x in m,(((fun x => |Complex.im (z x)|⁻¹)) x*(z x).im,((fun x => |Complex.im (z x)|⁻¹)) x*((fun x t => Real.cos (Complex.im (θ x t)))) x (z x)) ∈ K := by
    filter_upwards [hb] with x hx
    refine ⟨?_,hx.2.2.2⟩
    rcases lt_or_gt_of_ne (abs_pos.mp hx.1.1) with he|he
    · left;change |(z x).im|⁻¹*(z x).im = -1
      rw [abs_of_neg he,inv_neg,neg_mul,inv_mul_cancel₀ he.ne]
    right;change |(z x).im|⁻¹*(z x).im = 1
    rw [abs_of_pos he,inv_mul_cancel₀ he.ne']
  refine (hG.compact hK hS ht).congr ?_
  filter_upwards [hp] with x hx
  refine .of_forall fun w => ?_
  change Real.smoothTransition ((((fun x => |Complex.im (z x)|⁻¹)) x*((fun x t => Real.cos (Complex.im (θ x t)))) x w)/(ε*|((fun x => |Complex.im (z x)|⁻¹)) x*w.im|)-1) = _
  rw [abs_mul,abs_of_pos (zero_lt_one.trans_le hx),mul_left_comm ε,mul_div_mul_left _ _ (by linarith : ((fun x => |Complex.im (z x)|⁻¹)) x ≠ 0)]
end GradedJets
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.TaperGrade
section -- module Hilbert16.Flags.JunctionGrade
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {m : Filter β} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {B : ℝ} {P : L.TargetFamily m B (Y:=Y)} {bg : Fin (n+1) → Y → ℂ} {K : Set Y}
  (S : P.Attains bg K) {i j : Fin (n+1)} {N : ℕ}
variable {A p ε : ℝ}
public def belt (P : L.TargetFamily m B (Y:=Y)) (i : Fin (n+1)) (ε : ℝ) :=
  m ⊓ 𝓟 {x | Highest (L.gates (P.anchor x) (P.background x) ε) (P.place x) i ∧
    ¬ L.gates (P.anchor x) (P.background x) ε i =ᶠ[𝓝 (P.place x)] 1}
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] in
lemma belt_le : P.belt i ε ≤ m := inf_le_left
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] in
lemma belt_here : ∀ᶠ x in P.belt i ε,Highest (((fun x => L.gates (P.anchor x) (P.background x) ε)) x) (P.place x) i ∧ ¬((fun x => L.gates (P.anchor x) (P.background x) ε)) x i =ᶠ[𝓝 (P.place x)] 1 :=
  eventually_inf_principal.mpr (.of_forall fun _ h => h)
variable (h : ∀ᶠ x in m,L.Tapers (P.anchor x) (P.background x) ε A B p (P.place x))
include h
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] in
lemma belt_prop : ∀ᶠ x in P.belt i ε,
    P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p i (5*ε) ∧
    (i ≠ 0 → P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p (prev i) (5*ε)) ∧
    P.speed i x * Real.cos (P.path i x).im ∈ Ico (ε/4) (5*ε) ∧
    1/4 ≤ |(P.place x).im| * P.speed i x ∧ ((fun x => L.gates (P.anchor x) (P.background x) ε)) x i =ᶠ[𝓝 (P.place x)] L.taperValue (P.anchor x) (P.background x) i ε := by
  filter_upwards [h.filter_mono belt_le,belt_here] with x hx ht
  exact hx.highest_belt ht.1 ht.2
include S in
theorem Attains.junction_grade {y : Y} (he : 0 < ε)
    (hg : ∀ i,L.dep i → RecedingJets m (bg i y) N (fun x => P.background x i) P.place) :
    GradedJets (P.belt i ε) (fun x => (((fun x => |Complex.im (P.place x)|⁻¹)) x)^4) N (fun x => ((fun x => L.gates (P.anchor x) (P.background x) ε)) x i) P.place := by
  have hh := belt_prop (i:=i) h
  have hm : Tendsto id (P.belt i ε) m := tendsto_id.mono_left belt_le
  have hw : ∀ᶠ x in P.belt i ε,|(P.place x).im| * P.speed i x ≤ 2 := hh.mono fun _ h => h.1.1.1.2.1
  have hG : GradedJets (P.belt i ε) (P.grade i) N (P.fieldAt i) P.place :=
    (S.reindex hm).path_grade (i:=i) (fun j hj => (hg j hj).mono belt_le) hw
  refine (hG.taper he ?_).congr (hh.mono fun _ h => h.2.2.2.2.symm)
  filter_upwards [hh,hw,((S.grows i).eventually_ge_atTop 2).filter_mono belt_le] with x hx hw hu
  let t := |(P.place x).im|
  let D := P.speed i x
  let C := Real.cos (P.path i x).im
  have hb : 1/4 ≤ t*D := hx.2.2.2.1
  have hD : 0 < D := by linarith
  have ht : 0 < t := pos_of_mul_pos_left ((by norm_num : (0:ℝ)<1/4).trans_le hb) hD.le
  have ht' : t ≤ 1 := by nlinarith only [hw,mul_le_mul_of_nonneg_left hu ht.le]
  have hc : 0 ≤ C := (pos_of_mul_pos_right ((div_pos he (by norm_num)).trans_le hx.2.2.1.1) hD.le).le
  have hq : D ≤ 2*t⁻¹ := (le_div_iff₀ ht).mpr (by rw [mul_comm];exact hw)
  have hq' : t⁻¹ ≤ 4*D := by rw [← one_div,div_le_iff₀ ht];linarith
  change t ∈ Ioc 0 1 ∧ D^3 ≤ 8*(t⁻¹)^3 ∧ |(P.path i x).im| ≤ Real.pi/2 ∧ t⁻¹*C ∈ Icc 0 (20*ε)
  refine ⟨⟨ht,ht'⟩,(pow_le_pow_left₀ hD.le hq _).trans_eq (by ring),hx.1.1.1.2.2,by positivity,?_⟩
  have hh : D*C < 5*ε := hx.2.2.1.2
  linarith only [mul_le_mul_of_nonneg_right hq' hc,hh]
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.JunctionGrade
section -- module Hilbert16.Flags.ThickCap
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+4 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
include hg hs hp hi ha hb hv hM hA h₂ hd hf hk
theorem Data.thick_cap : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N q : ℕ,N+(q+1+(k+3)*N) ≤ d+3 →
    ∀ᶠ x in (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,v x ≠ 0 → JetCap N ((P.layerShift bg w φ U) i (d+2) x-((fun x => seed ((P.equation bg w U.root φ) x) (d+2))) x) ((P.atHeight v) x) (|v x|^q) := by
  have hd' : p+3 ≤ (d:ℝ) := by linarith
  filter_upwards [ha.thick_jets hg hs hp hi hb hv hM hA h₂ hd hf hk (i:=i),
    ha.layer_data hg hs hp hi hb hv hM hA h₂ hd' hf (i:=i)] with δ ht hs N q hq
  have hj : ∀ᶠ x in (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,∀ j ∈ Finset.Iic N,v x ≠ 0 →
      ‖iteratedFDeriv ℝ j ((P.adjustment bg w φ U) i (d+2) x) ((P.atHeight v) x)‖ ≤ |v x|^q := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    have hj := Finset.mem_Iic.mp hj
    obtain ⟨C,hC,hh⟩ := ht j (q+1) ((Nat.add_le_add hj (Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _)).trans hq)
    filter_upwards [hh,((hv.abs.const_mul C).eventually_le_const (by simp : C*|(0:ℝ)| < 1)).filter_mono TargetFamily.part_le]
      with x hh hu he
    refine (hh he).trans ?_
    rw [pow_succ',← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (one_mul _)
  filter_upwards [hs N 0 (by omega),hj] with x hs hj hv
  rw [show (P.layerShift bg w φ U) i (d+2) x-((fun x => seed ((P.equation bg w U.root φ) x) (d+2))) x = (P.adjustment bg w φ U) i (d+2) x by funext u;simp [layerShift]]
  exact ⟨hs.smooth.of_le (by exact_mod_cast Nat.le_succ N),fun _ h => hj _ (Finset.mem_Iic.mpr h) hv⟩
omit hd hf hk in
lemma Data.gate_cap {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) (N : ℕ) :
    ∀ᶠ x in ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).belt i ε,JetCap N ((P.switches bg w φ U (d+2)) ε x i) ((P.atHeight v) x) ((|v x|^(4*N+1))⁻¹) := by
  have hh := ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) he
  obtain ⟨⟨Q,C,hr,hQ⟩,_⟩ := ha.regionsAt hg hs hp.outer.profile hi hb hv (d+2) (by omega)
  obtain ⟨S⟩ := hQ.attains hr hg hs univ_mem
  have ht := S.junction_grade (i:=i) (y:=lift y) hh he.1
    (fun j hj => ha.provision_bg hg hs hp.outer.profile hi hv hb N (d+2) hj)
  obtain ⟨D,hD,hd⟩ := ht.cap (.of_forall fun x => by
    have h := L.taper_range (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) i ε ((P.atHeight v) x)
    exact (Real.norm_of_nonneg h.1).trans_le h.2)
  filter_upwards [hd,TargetFamily.belt_prop (i:=i) hh,
    ((hv.abs.const_mul D).eventually_le_const (by simp : D*|(0:ℝ)| < 1)).filter_mono TargetFamily.belt_le] with x hx hh hu
  have hv : 0 < |v x| := by
    apply abs_pos.mpr
    intro he
    have ht := hh.2.2.2.1
    rw [show (((P.scene bg (P.provision bg w U.root φ (d+2)) v)).place x).im = v x from point_im _ _,he,abs_zero,zero_mul] at ht
    linarith
  refine hx.weaken ?_
  change D*((|((P.atHeight v) x).im|⁻¹)^4)^N ≤ _
  rw [atHeight,point_im,← pow_mul,inv_pow,pow_succ,mul_inv_rev]
  exact mul_le_mul_of_nonneg_right (by rw [← one_div,le_div_iff₀ hv];exact hu) (by positivity)
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.ThickCap
section -- module Hilbert16.Flags.StageCap
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
    {a : α} {b : Fin (n+1) → ℂ → ℂ} {ε A B p : ℝ} {z : ℂ}
lemma Tapers.axis (h : L.Tapers a b ε A B p z) (hz : z.im = 0) (s : Fin (n+1) → ℂ → ℂ) (g : ℂ → ℂ) :
    z ∈ L.targetActive a b A B p (Fin.last n) (5*ε) ∧
      ∀ u,fullBlend (L.gates a b ε) s g u =ᶠ[𝓝 z] s (Fin.last n) := by
  have hh : Highest (L.gates a b ε) z (Fin.last n) := by
    refine ⟨fun he => ?_,fun _ ht => (ht.not_ge (Fin.le_last _)).elim⟩
    have hu := he.eq_of_nhds
    simp [Layout.gates,taper,hz] at hu
  have ho : L.gates a b ε (Fin.last n) =ᶠ[𝓝 z] 1 := by
    by_contra he
    have hu := (h.highest_belt hh he).2.2.2.1
    rw [hz,abs_zero,zero_mul] at hu
    linarith
  exact ⟨(h.highest hh).2,fun u => stageBlend_one _ _ _ u _ ho⟩
lemma Tapers.cap (h : L.Tapers a b ε A B p z) {s : Fin (n+1) → ℂ → ℂ} {g : ℂ → ℂ}
    {r : ℝ} {u N j q : ℕ} (hr : r ∈ Ioc 0 1) (hu : L.Protected a b A B p u z)
    (hs : ∀ i,z ∈ L.targetActive a b A B p i (5*ε) → JetCap N (s i-g) z (r^(q+j)))
    (hd : ∀ i,Highest (L.gates a b ε) z i → ¬L.gates a b ε i =ᶠ[𝓝 z] 1 →
      JetCap N (L.gates a b ε i) z (r^j)⁻¹) :
    JetCap N (fullBlend (L.gates a b ε) s g u-g) z ((1+2^(N+1))*r^q) := by
  have h₀ : 0 < r := hr.1
  have he : r^(q+j) ≤ r^q := pow_le_pow_of_le_one hr.1.le hr.2 (by omega)
  obtain ⟨_,_,hw⟩|⟨i,hi,_,hw⟩|⟨i,_,hi,ht,hw⟩ := h.cases s g hu
  · refine (JetCap.vanish (by positivity)).congr ?_
    filter_upwards [hw] with w hw
    simp [hw]
  · exact ((hs i hi).congr (hw.symm.sub .rfl)).weaken (he.trans (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right (by positivity))))
  have hb := h.highest_belt hi ht
  have hc : JetCap N (lowerField s g i-g) z (r^(q+j)) := by
    unfold lowerField
    split
    · rw [sub_self];exact JetCap.vanish (by positivity)
    exact hs _ (hb.2.1 ‹i ≠ 0›)
  refine (((hd i hi ht).mix (hs i hb.1) hc).congr (hw.symm.sub .rfl)).weaken ?_
  have hcost : (r^j)⁻¹*r^(q+j) = r^q := by rw [Nat.add_comm,pow_add,inv_mul_cancel_left₀ (by positivity)]
  rw [pow_succ]
  calc
    _ = r^(q+j) + 2^N*2*((r^j)⁻¹*r^(q+j)) := by ring
    _ ≤ _ := by rw [hcost,add_mul,one_mul];exact add_le_add_left he _
end Hilbert16.Flags.Layout
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+4 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
include hg hs hp hi ha hb hv hM hA h₂ hd hf hk
theorem Data.switched_cap : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ N q : ℕ,N+(q+(4*N+1)+1+(k+3)*N) ≤ d+3 →
    ∀ᶠ x in m,∀ u,L.Protected (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p u ((P.atHeight v) x) → v x ≠ 0 →
      JetCap N (((P.switched bg w φ U (d+2))) ε u x-((fun x => seed ((P.equation bg w U.root φ) x) (d+2))) x) ((P.atHeight v) x) ((1+2^(N+1))*|v x|^q) := by
  have ht := taper_width.eventually (eventually_all.mpr fun i => ha.thick_cap hg hs hp hi hb hv hM hA h₂ hd hf hk (i:=i))
  filter_upwards [ht,TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε ht he N q hq
  have hgate := eventually_all.mpr fun i => eventually_inf_principal.mp (ha.gate_cap hg hs hp hi hb hv hM hA h₂ (d:=d) (i:=i) he N)
  have hrow := eventually_all.mpr fun i => eventually_inf_principal.mp (ht i N (q+(4*N+1)) hq)
  filter_upwards [ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) he,
    hrow,hgate,hv.abs.eventually_le_const (by simp : |(0:ℝ)| < 1)] with x hx hrow hgate hs u hu hv
  exact hx.cap (j:=4*N+1) ⟨abs_pos.mpr hv,hs⟩ hu (fun i hi => hrow i hi hv) (fun i hi ht => hgate i ⟨hi,ht⟩)
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.StageCap
section -- module Hilbert16.Flags.StageRecedes
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags
variable {β E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : Filter β} {z : β → ℂ} {u : E} {f g : β → ℂ → E} {N : ℕ}
lemma RecedingJets.congr (h : RecedingJets m u N f z) (he : ∀ᶠ x in m,f x =ᶠ[𝓝 (z x)] g x) :
    RecedingJets m u N g z :=
  ⟨(h.smooth.and he).mono (fun _ hh => hh.1.congr_of_eventuallyEq hh.2.symm),
    h.value.congr' (he.mono fun _ hh => hh.eq_of_nhds),
    fun k hk ht => (h.jets k hk ht).congr' (he.mono fun _ hh => congrArg norm (hh.iteratedFDeriv ℝ k).eq_of_nhds)⟩
lemma RecedingJets.of_cap {A : β → ℝ} (h : Tendsto A m (𝓝 0)) (hg : ∀ᶠ x in m,JetCap N (f x) (z x) (A x)) :
    RecedingJets m 0 N f z := by
  refine ⟨hg.mono (fun _ h => h.smooth),squeeze_zero_norm' ?_ h,
    fun k _ ht => squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hg.mono fun _ h => h.size k ht) h⟩
  filter_upwards [hg] with x hx
  simpa only [norm_iteratedFDeriv_zero] using hx.size 0 (Nat.zero_le _)
lemma RecedingJets.partition {s : Set β}
    (h : RecedingJets (m ⊓ 𝓟 s) u N f z) (hh : RecedingJets (m ⊓ 𝓟 sᶜ) u N f z) :
    RecedingJets m u N f z := by
  have he (t : β → Prop) (h : ∀ᶠ x in m ⊓ 𝓟 s,t x) (g : ∀ᶠ x in m ⊓ 𝓟 sᶜ,t x) : ∀ᶠ x in m,t x := by
    filter_upwards [eventually_inf_principal.mp h,eventually_inf_principal.mp g] with x h g
    exact (em (x ∈ s)).elim h g
  exact ⟨he _ h.smooth hh.smooth,fun _ hs => he _ (h.value hs) (hh.value hs),
    fun k hk ht _ hs => he _ (h.jets k hk ht hs) (hh.jets k hk ht hs)⟩
end Hilbert16.Flags
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+4 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
include hg hs hp hi ha hb hv hM hA h₂ hd hf hk
theorem Data.switched_recedes : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ N,N+(1+(4*N+1)+1+(k+3)*N) ≤ d+3 →
    ∀ (u : ℕ) (s : Filter β),s ≤ m → (∀ᶠ x in s,L.Protected (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p u ((P.atHeight v) x)) →
      RecedingJets s 0 N (((P.switched bg w φ U (d+2))) ε u) (P.atHeight v) := by
  have ht := taper_width.eventually (ha.layer_recedes hg hs hp hi hb hv hM hA h₂ hd hf hk (i:=Fin.last n))
  filter_upwards [ht,TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5),
    ha.switched_cap hg hs hp hi hb hv hM hA h₂ hd hf hk] with ε ht he hc N hN u s hsm hu
  let r₀ := s ⊓ 𝓟 {x | v x = 0}
  let r₁ := s ⊓ 𝓟 {x | v x ≠ 0}
  have h₀ : r₀ ≤ m := inf_le_left.trans hsm
  have h₁ : r₁ ≤ m := inf_le_left.trans hsm
  have hh := ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) he
  refine RecedingJets.partition (s:={x | v x = 0}) ?_ ?_
  · have he : ∀ᶠ x in r₀,(P.atHeight v) x ∈ L.targetActive (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p (Fin.last n) (5*ε) ∧
        ((P.switched bg w φ U (d+2))) ε u x =ᶠ[𝓝 ((P.atHeight v) x)] (P.layerShift bg w φ U) (Fin.last n) (d+2) x := by
      refine eventually_inf_principal.mpr ?_
      filter_upwards [hh.filter_mono hsm] with x hh hv
      have hd := hh.axis ((point_im _ _).trans hv) (fun i => (P.layerShift bg w φ U) i (d+2) x) (((fun x => seed ((P.equation bg w U.root φ) x) (d+2))) x)
      exact ⟨hd.1,hd.2 u⟩
    exact ((ht N (by omega)).mono (le_inf h₀ (le_principal_iff.mpr (he.mono fun _ h => h.1)))).congr
      (he.mono fun _ h => h.2.symm)
  have hV := ((hv.abs.const_mul (1+2^(N+1))).mono_left h₁)
  rw [abs_zero,mul_zero] at hV
  have hD : RecedingJets r₁ 0 N (((P.switched bg w φ U (d+2))) ε u-((fun x => seed ((P.equation bg w U.root φ) x) (d+2)))) (P.atHeight v) := by
    refine RecedingJets.of_cap hV (eventually_inf_principal.mpr ?_)
    filter_upwards [(hc N 1 hN).filter_mono hsm,hu] with x hx hu hv
    simpa only [Pi.sub_apply,pow_one] using hx u hu hv
  have hs := hD.add ((ha.seed_recedes hg hs hp.outer.profile hi hv N (d+2)).mono h₁)
  rw [zero_add,sub_add_cancel] at hs
  exact hs
theorem Data.joined_recedes : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ N,N+(1+(4*N+1)+1+(k+3)*N) ≤ d+3 →
    ∀ (u : ℕ) (s : Filter β),s ≤ m → (∀ᶠ x in s,L.Protected (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p u ((P.atHeight v) x)) →
      RecedingJets s (lift y) N (P.joined bg w φ U (d+2) ε u) (P.atHeight v) := by
  filter_upwards [ha.switched_recedes hg hs hp hi hb hv hM hA h₂ hd hf hk] with ε hh N hN u s hsm hu
  let J := fun t : ℂ => t • lift w
  have hJ : ContDiffAt ℝ N J 0 := by unfold J;fun_prop
  have hV := ((ha.original_jets hv hb N).mono hsm).add ((hh N hN u s hsm hu).comp hJ)
  rw [show J 0 = 0 by simp [J],add_zero] at hV
  exact hV
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.StageRecedes
section -- module Hilbert16.Flags.StageAxis
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+4 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
include hg hs hp hi ha hb hM hA h₂ hd
lemma Data.switched_axis {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) :
    ∀ᶠ x in m,∀ u,AnalyticAt ℂ (((P.switched bg w φ U (d+2))) ε u x) (P.u x:ℂ) ∧
      ((P.switched bg w φ U (d+2))) ε u x ∘ ofReal =ᶠ[𝓝 (P.u x)] along ((P.equation bg w U.root φ) x) := by
  let v' := fun _ : β => (0:ℝ)
  have hV : Tendsto v' m (𝓝 0) := tendsto_const_nhds
  obtain ⟨g,hg'⟩ := ha.branch hg hs hp.outer.profile hi
  have ht := ha.tapers hg hs hp.outer.profile hi hV hb hM hA h₂ (by omega : 0 < d+2) he
  have hL := ha.last_layer hg hs hp hi hb hV h₂ (by linarith : p+3 ≤ (d:ℝ)) (5*ε)
  filter_upwards [ht,eventually_inf_principal.mp hL,Corrects.agrees hg hs hp.outer.profile ha hg'] with x ht hL hh u
  have hx : P.atHeight v' x = (P.u x:ℂ) := point_zero _
  have hu := ht.axis (point_im _ 0) (fun i => (P.layerShift bg w φ U) i (d+2) x) (((fun x => seed ((P.equation bg w U.root φ) x) (d+2))) x)
  have he : ((P.switched bg w φ U (d+2))) ε u x =ᶠ[𝓝 (P.atHeight v' x)] (P.layerShift bg w φ U) (Fin.last n) (d+2) x := hu.2 u
  have hl := (hL hu.1).2
  rw [hx] at he hl
  refine ⟨hl.congr he.symm,?_⟩
  rw [P.layerShift_last] at he
  exact (he.comp_tendsto continuous_ofReal.continuousAt.tendsto).trans (hh.agreesAt _)
lemma Data.joined_axis {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) :
    ∀ᶠ x in m,∀ u,AnalyticAt ℂ ((P.joined bg w φ U (d+2)) ε u x) (P.u x:ℂ) ∧
      (P.joined bg w φ U (d+2)) ε u x ∘ ofReal =ᶠ[𝓝 (P.u x)] (P.provision bg w U.root φ (d+2)) x ∘ ofReal := by
  filter_upwards [ha.switched_axis hg hs hp hi hb hM hA h₂ hd he,ha.analytic] with x hh ht u
  refine ⟨ht.add ((hh u).1.smul analyticAt_const),?_⟩
  filter_upwards [(hh u).2] with t h
  unfold joined provision
  simp only [comp_apply,prolong,seed_axis]
  exact congrArg (fun τ => φ x t + τ • lift w) h
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.StageAxis
section -- module Hilbert16.Flags.StageSample
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+4 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
include hg hs hp hi ha hb hv h₂ hd
lemma Data.sampled_seed : ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).Sampling bg y d := by
  obtain ⟨⟨Q,C,hq,ht⟩,_⟩ := ha.regionsAt hg hs hp.outer.profile hi hb hv (d+2) (by omega)
  have h : 0 < d := by exact_mod_cast (show (0:ℝ) < (d:ℝ) by linarith [h₂])
  exact ⟨_,_,hq.drop.drop,(ht.drop (by omega)).drop h⟩
include hM hA h₂ hf
theorem Data.sampled_stages : ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ (u : ℕ) (s : Filter β) (hs₀ : Tendsto id s m),(∀ᶠ x in s,L.Protected (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p u ((P.atHeight v) x)) →
      ((((fun ε u => P.scene bg ((P.joined bg w φ U (d+2)) ε u) v)) ε u).reindex hs₀).Sampling bg y d ∧ (((P.scene bg (P.provision bg w U.root φ (d+2)) v)).reindex hs₀).Shift ((((fun ε u => P.scene bg ((P.joined bg w φ U (d+2)) ε u) v)) ε u).reindex hs₀) d := by
  have hX := ha.sampled_seed hg hs hp hi hb hv h₂ hd
  filter_upwards [TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5),
    ha.switched_near hg hs hp hi hb hv hM hA h₂ (by linarith : p+3 ≤ (d:ℝ)) hf] with ε he hc u s hm hu
  refine (hX.reindex hm).retarget hg rfl rfl (.of_forall fun _ _ _ => rfl) ?_ ?_
  · filter_upwards [hm.eventually (ha.joined_axis hg hs hp hi hb hM hA h₂ hd he)] with x hx j _
    change bg j ∘ (P.joined bg w φ U (d+2)) ε u x ∘ ofReal =ᶠ[𝓝 (((P.atHeight v) x).re)] bg j ∘ (P.provision bg w U.root φ (d+2)) x ∘ ofReal
    rw [atHeight,point_re]
    exact (hx u).2.fun_comp (bg j)
  refine IsBigO.of_bound ‖lift w‖ ?_
  filter_upwards [hm.eventually hc,hu] with x hx hu
  change ‖(φ x ((P.atHeight v) x) + ((P.switched bg w φ U (d+2))) ε u x ((P.atHeight v) x) • lift w) - (φ x ((P.atHeight v) x) + ((fun x => seed ((P.equation bg w U.root φ) x) (d+2))) x ((P.atHeight v) x) • lift w)‖ ≤ ‖lift w‖ * ‖|((P.atHeight v) x).im|^(d+3)‖
  rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_of_nonneg (by positivity),show ((P.atHeight v) x).im = v x from point_im _ _,mul_comm]
  exact mul_le_mul_of_nonneg_left (hx u hu) (norm_nonneg _)
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.StageSample
section -- module Hilbert16.Flags.PilotStrip
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
lemma zero_rate_eq (L : Layout f l n) (a : α) (b c : Fin (n+1) → ℂ → ℂ) : L.rate a b 0 = L.rate a c 0 := by
  have he : L.realPath a b 0 = L.realPath a c 0 := funext fun t => congrArg re (L.free_path_independent _ _ _ _ L.zero_free)
  unfold rate;rw [he]
public structure Pilot (L : Layout f l n) (m : Filter β) (B : ℝ) (y : ι→ℝ) where
  a : β → α
  far : Tendsto a m l
  φ : β → ℂ → ι → ℂ
  forward : ForwardArc m B y φ
namespace Pilot
variable (P : L.Pilot m B y) (W : ℝ)
public def strip (x : β) := {z : ℂ | -B ≤ z.re ∧ |z.im| * L.rate (P.a x) (fun _ _ => 0) 0 z.re ≤ W}
public def points := comap Prod.fst m ⊓ 𝓟 {x : β × ℂ | x.2 ∈ P.strip W x.1}
lemma base : Tendsto Prod.fst (P.points W) m := tendsto_comap.mono_left inf_le_left
lemma here : ∀ᶠ p in P.points W,p.2 ∈ P.strip W p.1 := le_principal_iff.mp inf_le_right
lemma every {q : β × ℂ → Prop} : (∀ᶠ p in P.points W,q p) ↔ ∀ᶠ x in m,∀ z ∈ P.strip W x,q (x,z) := by
  rw [points,eventually_inf_principal,eventually_comap]
  exact ⟨fun h => h.mono fun x hx t ht => hx (x,t) rfl ht,fun h => h.mono fun x hx p hp ht => by
    rcases p with ⟨y,t⟩;cases hp;exact hx t ht⟩
lemma lower : ∀ᶠ x in P.points W,-B ≤ x.2.re := (P.here W).mono fun _ h => h.1
public def sweep := (P.forward.reindex (P.base W)).centers L (P.far.comp (P.base W)) (P.lower W)
public def center := P.forward.centers L P.far (u:=fun _ => -B) (.of_forall fun _ => le_rfl)
lemma equipped : (P.sweep W).Data (P.φ ∘ Prod.fst) ∧ (P.sweep W).Around (P.φ ∘ Prod.fst) :=
  (P.forward.reindex (P.base W)).equipped _ _ _
lemma target : (P.sweep W).atHeight (im ∘ Prod.snd) = Prod.snd := funext fun x => point_re_im x.2
lemma speed [l.NeBot] : Tendsto (fun x : β × ℂ => L.rate (P.a x.1) (fun _ _ => 0) 0 x.2.re) (P.points W) atTop := by
  have h₀ : L.Holo B 0 (fun _ _ => 0) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  refine tendsto_atTop.mpr fun C => ?_
  have ha := L.packets_iff.mp (((L.forward_smooth B 0).D_grows 0).eventually_ge_atTop C)
  filter_upwards [(P.far.comp (P.base W)).eventually ha,P.lower W] with x ha hx
  exact ha _ h₀ _ hx
theorem height [l.NeBot] : Tendsto (im ∘ (Prod.snd : β × ℂ → ℂ)) (P.points W) (𝓝 0) := by
  have hg := P.speed W
  have hh := hg.const_div_atTop W
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [P.here W,hg.eventually_gt_atTop 0] with x hx hg
  exact (le_div_iff₀ hg).mpr hx.2
lemma window [l.NeBot] : ∀ᶠ x in P.points W,x.2 ∈ Flags.window B := by
  filter_upwards [(P.height W).abs.eventually_lt_const (by simp : |(0:ℝ)| < 1),P.lower W] with x h hh
  exact ⟨by linarith,h⟩
variable (bg : Fin (n+1) → (ι→ℂ) → ℂ) (w : ι → ℝ) (F : Tree n (ι→ℂ) (n+1)) (d : ℕ) (ε : ℝ) (u : ℕ)
public def input := P.center.joined bg w P.φ F (d+2) ε u
public def background (x : β) (i : Fin (n+1)) := bg i ∘ P.input bg w F d ε u x
public def stages := (P.sweep W).scene bg (P.input bg w F d ε u ∘ Prod.fst) (im ∘ Prod.snd)
public def draft := P.center.provision bg w F.root P.φ (d+2)
public def original := (P.sweep W).scene bg (P.draft bg w F d ∘ Prod.fst) (im ∘ Prod.snd)
lemma stage_place : (P.stages W bg w F d ε u).place = Prod.snd := P.target W
lemma original_place : (P.original W bg w F d).place = Prod.snd := P.target W
lemma stage_background : (P.stages W bg w F d ε u).background = P.background bg w F d ε u ∘ Prod.fst := rfl
lemma stage_input : (P.sweep W).joined bg w (P.φ ∘ Prod.fst) F (d+2) ε u = P.input bg w F d ε u ∘ Prod.fst := rfl
end Pilot
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.PilotStrip
section -- module Hilbert16.Flags.StageGap
noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β ι : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B A p δ : ℝ} {P : L.TargetFamily m B (Y:=ι→ℂ)} {i : Fin (n+1)} {R : β → Prop}
lemma of_overlap (h : ∀ᶠ x in P.overlap A p i δ,R x) :
    ∀ᶠ x in m,P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p i δ →
      P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p (prev i) δ → R x := by
  apply eventually_inf_principal.mp
  apply eventually_inf_principal.mp
  exact h.filter_mono (le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right))
end Hilbert16.Flags.Layout.TargetFamily
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+4 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
variable (hG : L.FlankGaps bg (lift y) U A) (hj : i ≠ 0)
open Expansion
include hg hs hp hi ha hb hv hM hA h₂ hd hf hG hj
theorem Data.switched_gap :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),Decays ((m ⊓ 𝓟 (Set.ofPred fun x => (P.atHeight v) x ∈ L.targetZone (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p i))) (height i ∘ (((fun ε u => P.scene bg ((P.joined bg w φ U (d+2)) ε u) v)) ε (i.val+1)).point)
      (fun x => ((P.switched bg w φ U (d+2))) ε 0 x ((P.atHeight v) x)-((P.switched bg w φ U (d+2))) ε (i.val+1) x ((P.atHeight v) x)) := by
  obtain ⟨t,ht,hh⟩ := ha.layer_gap hg hs hp hi hb hv hM hA h₂ (by linarith : p+3 ≤ (d:ℝ)) hf hG hj
  filter_upwards [taper_width.eventually hh,TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hh he
  obtain ⟨C,hC⟩ := hh
  refine ⟨t,ht,C,eventually_inf_principal.mpr ?_⟩
  filter_upwards [ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) he,
    TargetFamily.of_overlap hC] with x ht hC hx
  let s := fun j => (P.layerShift bg w φ U) j (d+2) x
  obtain he|⟨h₁,h₂,he,hb⟩ := ht.gap s (((fun x => seed ((P.equation bg w U.root φ) x) (d+2))) x) hx hj
  · have he : ((P.switched bg w φ U (d+2))) ε 0 x ((P.atHeight v) x) = ((P.switched bg w φ U (d+2))) ε (i.val+1) x ((P.atHeight v) x) := he.eq_of_nhds
    rw [he,sub_self,norm_zero];positivity
  have he : ((P.switched bg w φ U (d+2))) ε (i.val+1) x ((P.atHeight v) x) = s i ((P.atHeight v) x) := he.eq_of_nhds
  have hb : ((P.switched bg w φ U (d+2))) ε 0 x ((P.atHeight v) x) = mixture ((P.switches bg w φ U (d+2)) ε x i) (s i) (s (prev i)) ((P.atHeight v) x) := hb.eq_of_nhds
  have hZ : (((fun ε u => P.scene bg ((P.joined bg w φ U (d+2)) ε u) v)) ε (i.val+1)).point x = L.trialPoint bg (lift w) (((P.scene bg (P.provision bg w U.root φ (d+2)) v)).point x) ((P.adjustment bg w φ U) i (d+2) x ((P.atHeight v) x)) :=
    (P.scene_layer bg w φ U i (d+2) v (((P.switched bg w φ U (d+2))) ε (i.val+1)) x he).trans (P.scene_trial bg w φ U i (d+2) v x)
  rw [he,hb,comp_apply,hZ]
  apply mixture_near (L.taper_range (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) i ε ((P.atHeight v) x))
  · rw [sub_self,norm_zero];positivity
  rw [norm_sub_rev]
  exact hC h₁ h₂
theorem Data.protected_gap :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),(((fun ε u => P.scene bg ((P.joined bg w φ U (d+2)) ε u) v)) ε (i.val+1)).TinyMove (((fun ε u => P.scene bg ((P.joined bg w φ U (d+2)) ε u) v)) ε 0) ((m ⊓ 𝓟 (Set.ofPred fun x => (P.atHeight v) x ∈ L.targetZone (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p i))) i ∧ (((fun ε u => P.scene bg ((P.joined bg w φ U (d+2)) ε u) v)) ε (i.val+1)).CoordinateBudget ((m ⊓ 𝓟 (Set.ofPred fun x => (P.atHeight v) x ∈ L.targetZone (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p i))) i := by
  have hz : ∀ᶠ x in ((m ⊓ 𝓟 (Set.ofPred fun x => (P.atHeight v) x ∈ L.targetZone (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p i))),(P.atHeight v) x ∈ L.targetZone (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p i := eventually_inf_principal.mpr (.of_forall fun _ h => h)
  have h₀ : Tendsto id ((m ⊓ 𝓟 (Set.ofPred fun x => (P.atHeight v) x ∈ L.targetZone (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p i))) m := tendsto_id.mono_left inf_le_left
  have hx := ha.sampled_seed hg hs hp hi hb hv h₂ hd
  obtain ⟨S⟩ := (hx.reindex h₀).attains hg hs
  filter_upwards [ha.switched_gap hg hs hp hi hb hv hM hA h₂ hd hf hG hj,
    ha.sampled_stages hg hs hp hi hb hv hM hA h₂ hd hf] with ε ht ha
  obtain ⟨⟨Q,C,hq,hQ⟩,hU⟩ := ha (i.val+1) ((m ⊓ 𝓟 (Set.ofPred fun x => (P.atHeight v) x ∈ L.targetZone (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p i))) h₀ (hz.mono fun _ h => Or.inr ⟨i,rfl,h⟩)
  obtain ⟨⟨R,D,hr,hR⟩,_⟩ := ha 0 ((m ⊓ 𝓟 (Set.ofPred fun x => (P.atHeight v) x ∈ L.targetZone (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p i))) h₀ (.of_forall fun _ => Or.inl rfl)
  have hy := hU.zone S hp.outer.pos h₂ (lt_add_one _) (by linarith : p ≤ (d:ℝ)) hz
  have hb := hQ.budget_zone hq hg hs hM hA (by linarith : 2 ≤ p+1) (hy.mono fun _ h => h.1)
  exact ⟨scene_tiny hg (hq.target_limit.congr' hQ.target) (hr.target_limit.congr' hR.target) ht,hb.large,hb.growth⟩
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.StageGap
section -- module Hilbert16.Flags.ArcPolicy
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
variable {bg : Fin (n+1) → (ι→ℂ) → ℂ} {w : ι → ℝ} {F : Tree n (ι→ℂ) (n+1)} {d : ℕ} {A M p W : ℝ}
public structure ArcPolicy (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (y w : ι → ℝ) (F : Tree n (ι→ℂ) (n+1)) (M A : ℝ) : Prop where
  fixed : L.Fixed M
  enough : M ≤ A
  analytic : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y)
  conj_bg : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z)
  pivot : ∃ E : Tree n (ι→ℂ) (n+1),∃ c : ℝ,L.RowPivot y bg w F E c A
  real_in : L.incoming y bg F.root
  freeze : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (F.centerRow i) S
  gap : L.FlankGaps bg (lift y) F A
  reflection : RealLayers F y
public structure ArcReserve (p : ℝ) (d : ℕ) : Prop where
  low : 2 ≤ p
  room : p+4 ≤ (d:ℝ)
  jets : ∃ k : ℕ,p ≤ (k:ℝ) ∧ 2+(3+(4*2+1)+1+(k+3)*2) ≤ d+3
theorem arc_reserves (h : 2 ≤ p) : ∀ᶠ d : ℕ in atTop,ArcReserve p d := by
  obtain ⟨k,hk⟩ := exists_nat_gt p
  filter_upwards [eventually_ge_atTop (2+(3+(4*2+1)+1+(k+3)*2))] with d hd
  have h₁ : (k:ℝ)+4 ≤ d := by exact_mod_cast (show k+4 ≤ d by omega)
  exact ⟨h,by linarith,k,hk.le,by omega⟩
lemma ArcReserve.smaller {q : ℝ} (h : ArcReserve p d) (h₂ : 2 ≤ q) (hp : q ≤ p) : ArcReserve q d :=
  ⟨h₂,by linarith [h.room],let ⟨k,hk,hd⟩ := h.jets; ⟨k,hp.trans hk,hd⟩⟩
namespace Pilot
variable [l.NeBot] (P : L.Pilot m B y) (W : ℝ) (H : L.ArcPolicy bg y w F M A) (hr : ArcReserve p d)
include H hr
lemma sampled : ((P.original W bg w F d)).Sampling bg y d := by
  obtain ⟨_,_,hp⟩ := H.pivot
  exact (P.equipped W).1.sampled_seed H.analytic H.conj_bg hp H.real_in (P.equipped W).2 (P.height W) hr.low hr.room
public def protectedAt (P : L.Pilot m B y) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (w : ι → ℝ)
    (F : Tree n (ι→ℂ) (n+1)) (d : ℕ) (A p : ℝ) (u : ℕ) (x : β × ℂ) :=
  L.Protected (P.a x.1) (fun j => bg j ∘ P.draft bg w F d x.1) A B p u x.2
lemma sampled_stages : ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ (u : ℕ) (s : Filter (β × ℂ)) (hs₀ : Tendsto id s (P.points W)),(∀ᶠ x in s,P.protectedAt bg w F d A p u x) →
      (((P.stages W bg w F d) ε u).reindex hs₀).Sampling bg y d ∧ (((P.original W bg w F d)).reindex hs₀).Shift (((P.stages W bg w F d) ε u).reindex hs₀) d := by
  obtain ⟨_,_,hp⟩ := H.pivot
  have ht := (P.equipped W).1.sampled_stages H.analytic H.conj_bg hp H.real_in (P.equipped W).2 (P.height W)
    H.fixed H.enough hr.low hr.room H.freeze
  rw [P.target W] at ht
  exact ht
lemma master_sample : ∀ᶠ ε in 𝓝[>] (0:ℝ),((P.stages W bg w F d) ε 0).Sampling bg y d ∧ ((P.original W bg w F d)).Shift ((P.stages W bg w F d) ε 0) d := by
  filter_upwards [P.sampled_stages W H hr] with ε ht
  exact ht 0 (P.points W) tendsto_id (.of_forall fun _ => Or.inl rfl)
end Pilot
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ArcPolicy
section -- module Hilbert16.Flags.DepthPower
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.TargetFamily
open Transfer
variable {α β Y : Type} {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} (P : L.TargetFamily m B (Y:=Y)) (i : Fin (n+1)) (x : β)
variable {P i x} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] {bg : Fin (n+1) → Y → ℂ}
  {K : Set Y} (S : P.Attains bg K)
  (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2)
include S hw
theorem Attains.depth_absorb (C : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x in m,1/4 ≤ |(P.place x).im| * P.speed i x →
      C / |(P.place x).im|^k ≤ Real.exp (t*P.depthCost i x) := by
  let A := |C| * 4^k
  filter_upwards [S.speed_cap i,(S.grows i).eventually_gt_atTop 0,S.depth_pays hw (A/t) (2*k)] with x hx hs he hb
  let u := |(P.place x).im|
  have hu : 0 < u := pos_of_mul_pos_left ((by norm_num : (0:ℝ)<1/4).trans_le hb) hs.le
  have hd : u⁻¹ ≤ 4*P.rayValue i x^2 := by
    rw [← one_div,div_le_iff₀ hu]
    nlinarith only [hb,mul_le_mul_of_nonneg_left hx hu.le]
  calc
    _ = C*u⁻¹^k := by rw [inv_pow,div_eq_mul_inv]
    _ ≤ |C| * (4*P.rayValue i x^2)^k := mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) hd _) (by positivity) (abs_nonneg _)
    _ = t * (A/t * P.rayValue i x^(2*k)) := by rw [mul_pow,← pow_mul,← mul_assoc t,mul_div_cancel₀ _ ht.ne',← mul_assoc]
    _ ≤ t * P.depthCost i x := mul_le_mul_of_nonneg_left he ht.le
    _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
theorem Attains.depth_grows : Tendsto (P.depthCost i) m atTop := by
  refine tendsto_atTop.mpr fun C => ?_
  simpa only [pow_zero,mul_one] using S.depth_pays hw C 0
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.DepthPower
section -- module Hilbert16.Flags.Deck
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
public structure Deck (L : Layout f l n) (m : Filter β) (ι : Type) where
  a : β → α
  far : Tendsto a m l
  seed : β → ℂ → ι → ℂ
  row : Fin (n+1) → β → ℂ → ι → ℂ
namespace Deck
public def late (m : Filter β) (B : ℝ) : Filter (β × ℂ) :=
  comap Prod.fst m ⊓ 𝓟 {x | -B ≤ x.2.re} ⊓ comap (im ∘ Prod.snd) (𝓝 0)
lemma late.far : Tendsto Prod.fst (late m B) m := tendsto_comap.mono_left (inf_le_left.trans inf_le_left)
lemma late.low : ∀ᶠ x in late m B,-B ≤ x.2.re := le_principal_iff.mp (inf_le_left.trans inf_le_right)
lemma late.height : Tendsto (im ∘ Prod.snd) (late m B) (𝓝 0) := tendsto_comap.mono_left inf_le_right
lemma late.arrives {s : Filter γ} {a : γ → β} {t : γ → ℂ} (ha : Tendsto a s m)
    (ht : ∀ᶠ x in s,-B ≤ (t x).re) (hv : Tendsto (im ∘ t) s (𝓝 0)) :
    Tendsto (fun x => (a x,t x)) s (late m B) :=
  le_inf (le_inf (tendsto_comap_iff.mpr ha) (tendsto_principal.mpr ht)) (tendsto_comap_iff.mpr hv)
lemma late.axis : Tendsto (fun x : β × ℂ => (x.1,(x.2.re:ℂ))) (late m B) (late m B) :=
  late.arrives late.far late.low tendsto_const_nhds
public structure SeamJets (m : Filter β) (B : ℝ) (y : ι→ℝ) (top : β→ℂ→ι→ℂ) : Prop where
  regular : ∀ᶠ x in late m B,AnalyticAt ℂ (top x.1) x.2.re ∧
    ∀ᶠ t:ℝ in 𝓝 x.2.re,lift (retract (top x.1 t)) = top x.1 t
  limit : Tendsto (fun x => top x.1 x.2.re) (late m B) (𝓝 (lift y))
  jets : ∀ k:ℕ,0 < k → Tendsto (fun x => iteratedDeriv k (top x.1) (x.2.re:ℂ)) (late m B) (𝓝 0)
variable (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (B : ℝ)
  (u : β → ℂ → ι→ℂ) (i : Fin (n+1))
public def background (x : β) (j : Fin (n+1)) := bg j ∘ u x
public def scene : L.TargetFamily (late m B) B (Y:=ι→ℂ) :=
  ⟨D.a ∘ Prod.fst,Prod.snd,Or.inl (D.far.comp late.far),late.low,background bg u ∘ Prod.fst,uncurry u⟩
public def point (x : β × ℂ) := L.jointPoint bg (D.a x.1) (x.2,u x.1 x.2)
public def sample := D.scene bg B D.seed
public def raw := D.point bg (D.row i)
public def echoRow (x : β) (z : ℂ) := if z.im=0 then D.seed x z else D.row i x z
public def echo := D.scene bg B (D.echoRow i)
public def gates (ε : ℝ) (x : β) := L.gates (D.a x) (background bg D.seed x) ε
public def component (j : ι) (x : β) (t : ℂ) := u x t j
public def shift (ε : ℝ) (k : ℕ) (x : β) (t : ℂ) (j : ι) := fullBlend (D.gates bg ε x)
  (fun i => component (D.row i) j x) (component D.seed j x) k t
public def stage (ε : ℝ) (k : ℕ) := D.scene bg B (D.shift bg ε k)
omit [Fintype ι] in
lemma scene_point (x : β × ℂ) : (D.scene bg B u).point x = D.point bg u x :=
  Prod.ext (funext fun _ => congrArg Complex.exp (L.jointPath_at (fun _ _ => rfl) _).symm) rfl
public def active (A p : ℝ) := (D.sample bg B).part A p i
public def overlap (A p : ℝ) := (D.sample bg B).overlap A p i
public def protectedAt (A p : ℝ) (k : ℕ) (x : β × ℂ) :=
  L.Protected (D.a x.1) (background bg D.seed x.1) A B p k x.2
variable (y : ι→ℝ) (d : ℕ) (A p : ℝ)
public structure Draft (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (B : ℝ) (y : ι→ℝ) (d : ℕ) : Prop where
  jets : RecedingJets (late m B) (lift y) 3 (D.seed ∘ Prod.fst) Prod.snd
  sampling : (D.sample bg B).Sampling bg y d
  symmetric : ∀ᶠ x in late m B,D.seed x.1 (conj x.2) = conj ∘ D.seed x.1 x.2
  defect : ∀ j,∃ C,∀ᶠ x in late m B,defectSize 2 (component D.seed j x.1) x.2 ≤ C*|x.2.im|^d
public structure Rows (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (B A p : ℝ) (d : ℕ) : Prop where
  axis : ∀ᶠ x in late m B,AnalyticAt ℂ (D.row (Fin.last n) x.1) x.2.re ∧
    D.row (Fin.last n) x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] D.seed x.1 ∘ ofReal
  near : ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),∃ C,∀ᶠ x in D.active bg B i A p δ,‖D.row i x.1 x.2-D.seed x.1 x.2‖ ≤ C*|x.2.im|^(d+3)
  regular : ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in D.active bg B i A p δ,ContDiffAt ℝ 3 (D.row i x.1) x.2 ∧
    D.row i x.1 (conj x.2) = conj ∘ D.row i x.1 x.2
  defect : ∀ i j,∀ᶠ δ in 𝓝[>] (0:ℝ),∃ t>0,∀ᶠ x in D.active bg B i A p δ,
    L.JetDamped i (D.raw bg i x) t (defectSize 2 (component (D.row i) j x.1) x.2)
  gap : ∀ i,i ≠ 0 → ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ t>0,∃ C,∀ᶠ x in D.overlap bg B i A p δ,
    ‖D.row i x.1 x.2-D.row (prev i) x.1 x.2‖ ≤ Real.exp (C-t*height i (D.raw bg i x))
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Deck
section -- module Hilbert16.Flags.DeckSeed
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
variable {g : β→ℂ→ι→ℂ} {x : β→ℂ} {N : ℕ} {t : ι→ℂ}
lemma RecedingJets.pi (h : ∀ j,RecedingJets m (t j) N (fun a z => g a z j) x) :
    RecedingJets m t N g x := by
  have hs := eventually_all.mpr fun j => (h j).smooth
  refine ⟨hs.mono fun _ hx => contDiffAt_pi.mpr hx,tendsto_pi_nhds.mpr fun j => (h j).value,fun k hk he => ?_⟩
  refine tendsto_order.mpr ⟨fun _ hu => .of_forall fun _ => hu.trans_le (norm_nonneg _),fun ε hε => ?_⟩
  filter_upwards [hs,eventually_all.mpr fun j => ((h j).jets k hk he).eventually_le_const (half_pos hε)] with a ha hb
  exact (Layout.jetSize.vector _ ha he (half_pos hε).le hb).trans_lt (half_lt_self hε)
namespace Layout.Deck
public def traceAxis (φ : ℂ→ι→ℂ) (j : ι) (u : ℝ) : ℂ := φ u j
public def predict (d : ℕ) (φ : ℂ→ι→ℂ) (z : ℂ) (j : ι) := Vertical.field (traceAxis φ j) (d+2) z
variable {φ : ℂ→ι→ℂ} {u : ℝ} (d : ℕ) (j : ι)
lemma traceAxis.analytic (h : AnalyticAt ℂ φ u) : AnalyticAt ℝ (traceAxis φ j) u :=
  ((((ContinuousLinearMap.proj j : (ι→ℂ) →L[ℂ] ℂ).analyticAt _).comp h).restrictScalars.comp (ofRealCLM.analyticAt u))
lemma traceAxis.jet (h : AnalyticAt ℂ φ u) (k : ℕ) :
    iteratedDeriv k (traceAxis φ j) u = iteratedDeriv k φ (u:ℂ) j := by
  have ht : AnalyticAt ℂ (fun z => φ z j) u := ((ContinuousLinearMap.proj j : (ι→ℂ) →L[ℂ] ℂ).analyticAt _).comp h
  change iteratedDeriv k ((fun z => φ z j) ∘ ofReal) u = _
  rw [iteratedDeriv_line (s:=ofReal) (e:=1) (fun _ => ofRealCLM.hasDerivAt) ht,one_pow,one_mul,coordinate_jet h]
omit [Fintype ι] in
lemma predict_eq (φ : ℂ→ι→ℂ) (z : ℂ) : predict d φ z j = φ z.re j +
    ∑ k : Fin (d+2),TrialSegment.divided (k.val+1) z.im • (Complex.I^(k.val+1) * iteratedDeriv (k.val+1) (traceAxis φ j) z.re) := by
  rw [predict,Vertical.field,Finset.sum_apply,Finset.sum_range_succ',add_comm,← Fin.sum_univ_eq_sum_range]
  simp only [Vertical.term,iteratedDeriv_zero,pow_zero,one_mul,TrialSegment.divided,Nat.factorial_zero,Nat.cast_one,div_one,one_smul]
  rfl
omit [Fintype ι] in
lemma predict_axis (φ : ℂ→ι→ℂ) (u : ℝ) : predict d φ u = φ u := by
  funext j
  simp [predict_eq,TrialSegment.divided]
variable (h : SeamJets m B y g)
include h in
lemma SeamJets.channel : Vertical.Recedes (fun x : β × ℂ => fun t => -lift y j + traceAxis (g x.1) j t) Prod.snd (late m B) := by
  refine ⟨h.regular.mono fun _ a => analyticAt_const.add (traceAxis.analytic j a.1),fun k => ?_,late.height⟩
  cases k with
  | zero =>
    have hu := (tendsto_pi_nhds.mp h.limit j).const_add (-lift y j)
    rw [neg_add_cancel] at hu
    simpa only [iteratedDeriv_zero,traceAxis] using hu
  | succ k =>
    refine (tendsto_pi_nhds.mp (h.jets (k+1) (by omega)) j).congr' ?_
    filter_upwards [h.regular] with a ha
    rw [iteratedDeriv_const_add (by omega),traceAxis.jet j ha.1]
omit [Fintype ι] in
lemma predict_centered (φ : ℂ→ι→ℂ) (c : ℂ) :
    (fun z => predict d φ z j) = fun z => c + Vertical.field (fun t => -c+traceAxis φ j t) (d+2) z := by
  funext z
  rw [predict_eq,Vertical.field,Finset.sum_apply,Finset.sum_range_succ',← Fin.sum_univ_eq_sum_range]
  have he (k : ℕ) : iteratedDeriv (k+1) (fun t => -c + traceAxis φ j t) z.re = iteratedDeriv (k+1) (traceAxis φ j) z.re :=
    iteratedDeriv_const_add (Nat.succ_pos _) _
  simp only [Vertical.term,he,iteratedDeriv_zero,pow_zero,one_mul,TrialSegment.divided,Nat.factorial_zero,Nat.cast_one,div_one,one_smul]
  unfold traceAxis
  abel
include h in
lemma SeamJets.recede (N : ℕ) : RecedingJets (late m B) (lift y) N (fun x => predict d (g x.1)) Prod.snd := by
  refine RecedingJets.pi fun j => ?_
  have hj := h.channel j
  let F := fun x : β × ℂ => Vertical.field (fun t => -lift y j + traceAxis (g x.1) j t) (d+2)
  have hu : RecedingJets (late m B) 0 N F Prod.snd := by
    refine ⟨hj.real.mono fun _ a => (Vertical.analytic _ _ _ a).contDiffAt,tendsto_zero_iff_norm_tendsto_zero.mpr ?_,fun k _ _ => hj.jets k _⟩
    simpa only [norm_iteratedFDeriv_zero] using hj.jets 0 (d+2)
  have hv := hu.comp (G:=fun t => lift y j + t) (contDiffAt_const.add contDiffAt_id)
  rw [add_zero] at hv
  exact hv.congr (.of_forall fun x => Filter.Eventually.of_forall fun z => (congrFun (predict_centered d j (g x.1) (lift y j)) z).symm)
include h in
lemma SeamJets.defect : ∀ᶠ x in (late m B),defectSize 2 (fun z => predict d (g x.1) z j) x.2 ≤ 3*|x.2.im|^d := by
  have hj := h.channel j
  have ha := (eventually_all_finset (Finset.range 3)).mpr fun k hk =>
    (hj.defects k (d+2) d (by have := Finset.mem_range.mp hk;omega)).bound zero_lt_one
  filter_upwards [ha] with x hx
  rw [predict_centered _ _ _ (lift y j),defectSize]
  have he (F : ℂ → ℂ) : CauchyGreen.dbar (fun z => lift y j+F z) = CauchyGreen.dbar F := by
    funext z;rw [CauchyGreen.dbar,CauchyGreen.dbar,fderiv_const_add]
  rw [he]
  apply le_trans (Finset.sum_le_sum (g:=fun _ => |x.2.im|^d) ?_) (by simp)
  intro k hk
  simpa only [abs_norm,one_mul,Real.norm_eq_abs,abs_pow,abs_abs] using hx k hk
end Layout.Deck
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.DeckSeed
section -- module Hilbert16.Flags.DeckDraft
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
variable (d : ℕ) (φ : ℂ→ι→ℂ) (z : ℂ)
public def ask : Gaussian.Request ι d := ⟨z,predict d φ z,retract (φ z.re),fun k => retract (iteratedDeriv (k.val+1) φ (z.re:ℂ))⟩
lemma ask_exact (ha : AnalyticAt ℂ φ z.re) (hr : ∀ᶠ t:ℝ in 𝓝 z.re,lift (retract (φ t)) = φ t) :
    (ask d φ z).taylor = predict d φ z := by
  funext j
  rw [predict_eq,Gaussian.Request.taylor]
  have h₀ := congrFun hr.self_of_nhds j
  change lift (retract (φ z.re)) j + _ = _
  rw [h₀]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [traceAxis.jet j ha]
  exact congrArg (fun a => TrialSegment.divided (k.val+1) z.im • (Complex.I^(k.val+1)*a))
    (congrFun (living_jet ha hr _) j)
lemma predict_reflect (ha : AnalyticAt ℂ φ z.re) (hr : ∀ᶠ t:ℝ in 𝓝 z.re,lift (retract (φ t)) = φ t) :
    predict d φ (conj z) = conj ∘ predict d φ z := by
  rw [← ask_exact d φ z ha hr,← ask_exact d φ (conj z) ha hr]
  funext j
  simp only [comp_apply,Gaussian.Request.taylor,ask,conj_re,conj_im,map_add,conj_ofReal,map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  simp only [TrialSegment.divided,real_smul,map_mul,conj_ofReal,map_pow,conj_I]
  simp only [ofReal_div,ofReal_pow,ofReal_neg]
  rw [neg_pow,neg_pow Complex.I]
  ring
variable {g : β→ℂ→ι→ℂ} (h : SeamJets m B y g)
include h
lemma SeamJets.receding : Gaussian.Request.Receding ((fun x : β × ℂ => ask d (g (Prod.fst x)) (Prod.snd x))) y 0 (late m B) := by
  have ht : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
  refine ⟨ht.continuousAt.tendsto.comp h.limit,tendsto_pi_nhds.mpr fun k => ?_,late.height,?_⟩
  · exact ht.continuousAt.tendsto.comp (h.jets (k.val+1) (by omega))
  filter_upwards [h.regular] with x hx
  unfold Gaussian.Request.close
  rw [ask_exact _ _ _ hx.1 hx.2,show (((fun x : β × ℂ => ask d (g (Prod.fst x)) (Prod.snd x))) x).target = predict d (g x.1) x.2 from rfl,sub_self,norm_zero,zero_mul]
variable {d}
theorem SeamJets.draft (hd : 0 < d) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
    (he : D.seed = fun x => predict d (g x)) : D.Draft bg B y d := by
  refine ⟨by rw [he];exact h.recede d 3,?_,by rw [he];exact h.regular.mono fun _ u => predict_reflect _ _ _ u.1 u.2,?_⟩
  · refine ⟨((fun x : β × ℂ => ask d (g (Prod.fst x)) (Prod.snd x))),0,h.receding d,hd,.of_forall fun _ => rfl,.of_forall fun x => (congrFun (congrFun he x.1) x.2).symm,?_⟩
    have ha : ∀ᶠ x in (late m B),∀ j,L.dep j → AnalyticAt ℂ (bg j) (g x.1 x.2.re) := by
      exact ArcCenters.near_background hg h.limit
    filter_upwards [h.regular,ha] with x hx ha
    have h₀ : lift (((fun x : β × ℂ => ask d (g (Prod.fst x)) (Prod.snd x))) x).center = g x.1 x.2.re := hx.2.self_of_nhds
    have h₁ : lift ((((fun x : β × ℂ => ask d (g (Prod.fst x)) (Prod.snd x))) x).jets 0) = deriv (g x.1) (x.2.re:ℂ) := by
      change Complexify.lift (retract (iteratedDeriv 1 _ _)) = _
      rw [living_jet hx.1 hx.2,iteratedDeriv_one]
    have he' (j) : (fun t:ℝ => ((D.sample bg B)).background x j t) = (bg j ∘ g x.1) ∘ ofReal := by
      funext t
      change bg j (D.seed x.1 t) = bg j (g x.1 t)
      simp only [he,predict_axis]
    rw [h₀,h₁]
    refine ⟨fun _ _ => rfl,fun j _ => (congrFun (he' j) x.2.re).symm,fun j hj => ?_⟩
    rw [he']
    exact ((ha j hj).differentiableAt.hasFDerivAt.comp_hasDerivAt _ hx.1.differentiableAt.hasDerivAt).comp_ofReal
  rw [he]
  exact fun j => ⟨3,h.defect d j⟩
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckDraft
section -- module Hilbert16.Flags.SeamContact
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
namespace Deck
variable {φ ψ ξ : ℂ → ι → ℂ} {z : ℂ} {a : ℝ} {d k : ℕ}
public structure Contact (k : ℕ) (φ ψ : ℂ → ((ι → ℂ))) (a : ℝ) : Prop where
  left : AnalyticAt ℂ φ a
  right : AnalyticAt ℂ ψ a
  agrees : ∀ j ≤ k,iteratedDeriv j φ (a:ℂ) = iteratedDeriv j ψ (a:ℂ)
namespace Contact
theorem base (h : Contact k φ ψ a) : φ a = ψ a := by simpa using h.agrees 0 (by omega)
theorem symm (h : Contact k φ ψ a) : Contact k ψ φ a := ⟨h.right,h.left,fun j hj => (h.agrees j hj).symm⟩
theorem trans (h : Contact k φ ψ a) (g : Contact k ψ ξ a) : Contact k φ ξ a :=
  ⟨h.left,g.right,fun j hj => (h.agrees j hj).trans (g.agrees j hj)⟩
theorem axis (hφ : AnalyticAt ℂ φ a) (hψ : AnalyticAt ℂ ψ a)
    (he : φ ∘ Complex.ofReal =ᶠ[𝓝 a] ψ ∘ Complex.ofReal) : Contact k φ ψ a := by
  refine ⟨hφ,hψ,fun j _ => funext fun i => ?_⟩
  have hh : traceAxis φ i =ᶠ[𝓝 a] traceAxis ψ i := he.fun_comp (fun w => w i)
  rw [← traceAxis.jet i hφ,← traceAxis.jet i hψ,hh.iteratedDeriv_eq]
theorem forecast (h : Contact k φ ψ z.re) (hd : d+2 ≤ k) : predict d φ z = predict d ψ z := by
  funext i;rw [predict_eq,predict_eq,h.base]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [traceAxis.jet i h.left,traceAxis.jet i h.right,h.agrees _ (by omega : j.val+1 ≤ k)]
theorem scalar (h : Contact k φ ψ a) {H : ℂ × (ι→ℂ) → ℂ} (ht : AnalyticAt ℂ H ((a:ℂ),ψ a))
    {j : ℕ} (hj : j ≤ k) :
    iteratedDeriv j (fun z => H (z,φ z)) (a:ℂ) = iteratedDeriv j (fun z => H (z,ψ z)) (a:ℂ) := by
  by_cases he : j=0
  · subst j;simp [h.base]
  have hc := DiscEstimate.arc_contact h.left h.right ht (Nat.pos_of_ne_zero he) (fun t h' => h.agrees t (h'.le.trans hj))
  rw [h.agrees j hj,sub_self,← Prod.zero_eq_mk,map_zero,sub_eq_zero] at hc
  exact hc
theorem through (h : Contact k φ ψ a) {H : ℂ × (ι→ℂ) → (ι→ℂ)} (ht : AnalyticAt ℂ H ((a:ℂ),ψ a)) :
    Contact k (fun z => H (z,φ z)) (fun z => H (z,ψ z)) a := by
  have hφ : AnalyticAt ℂ (fun z => H (z,φ z)) a := ht.comp_of_eq (analyticAt_id.prod h.left) (by simp [h.base])
  have hψ : AnalyticAt ℂ (fun z => H (z,ψ z)) a := ht.comp_of_eq (analyticAt_id.prod h.right) rfl
  refine ⟨hφ,hψ,fun j hj => funext fun i => ?_⟩
  let π := (ContinuousLinearMap.proj i : ((ι → ℂ)) →L[ℂ] ℂ)
  rw [← DiscEstimate.project_jet hφ,← DiscEstimate.project_jet hψ]
  exact h.scalar ((π.analyticAt _).comp ht) hj
end Contact
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SeamContact
section -- module Hilbert16.Flags.SeamRequest
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
namespace Deck
variable {φ ψ ξ : ℂ → ι → ℂ} {z : ℂ} {a : ℝ} {d k : ℕ}
public def request (d : ℕ) (φ : ℂ → ((ι → ℂ))) (z : ℂ) (b : ((ι → ℂ))) : Gaussian.Request ι d :=
  { ask d φ z with target := b }
variable {b : ι→ℂ} {C : ℝ}
theorem request_close (ha : AnalyticAt ℂ φ z.re) (hr : ∀ᶠ t : ℝ in 𝓝 z.re,lift (retract (φ t)) = φ t)
    (hc : ‖b-predict d φ z‖ ≤ C*|z.im|^(d+3)) : ((request d φ z b)).close C := by
  change ‖b-(ask d φ z).taylor‖ ≤ _
  rwa [ask_exact _ _ _ ha hr]
theorem request_contact (ha : AnalyticAt ℂ φ z.re) (hr : ∀ᶠ t : ℝ in 𝓝 z.re,lift (retract (φ t)) = φ t) :
    Contact d (((request d φ z b)).path y 1 0) φ z.re := by
  refine ⟨((request d φ z b)).analytic _ _ _ _,ha,fun j hj => ?_⟩
  cases j with
  | zero =>
    rw [iteratedDeriv_zero,iteratedDeriv_zero]
    exact (((request d φ z b)).first _ _).trans hr.self_of_nhds
  | succ k =>
    rw [Gaussian.Request.complexJet]
    exact (((request d φ z b)).jet y 1 one_ne_zero ⟨k,hj⟩).trans (living_jet ha hr _)
public def predictFrom (k : ℕ) (φ g : ℂ → ((ι → ℂ))) (z : ℂ) := g z+(predict k φ z-predict k g z)
theorem Contact.hit (h : Contact d φ ψ z.re) (hd : k+2 ≤ d) : predictFrom k φ ψ z = ψ z := by
  rw [predictFrom,h.forecast hd,sub_self,add_zero]
theorem request_restored (ha : AnalyticAt ℂ φ z.re) (hr : ∀ᶠ t : ℝ in 𝓝 z.re,lift (retract (φ t)) = φ t)
    (hc : ‖b-predict d φ z‖ ≤ C*|z.im|^(d+3)) (hd : k+2 ≤ d)
    {H : ℂ × (ι→ℂ) → (ι→ℂ)} (hH : AnalyticAt ℂ H ((z.re:ℂ),φ z.re))
    (he : ∀ᶠ t : ℝ in 𝓝 z.re,H (t,φ t) = φ t) :
    let U := ((request d φ z b)).path y 1 0
    let R := fun t => H (t,U t)
    Contact d R φ z.re ∧ predictFrom k R U z = b := by
  have h := request_contact (y:=y) (d:=d) (b:=b) ha hr
  have hu := h.through hH
  have ht := hu.trans (.axis hu.right ha he)
  exact ⟨ht,((ht.trans h.symm).hit hd).trans (((request d φ z b)).hits _ _ one_ne_zero (request_close ha hr hc))⟩
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SeamRequest
section -- module Hilbert16.Flags.ContactFamily
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
namespace Deck
variable {φ ψ ξ : ℂ → ι → ℂ} {z : ℂ} {a : ℝ} {d k : ℕ}
variable {g : β → ℂ → ι → ℂ} {q : β → ℂ} {b : β → ι→ℂ} {C : ℝ}
public structure Seeded (m : Filter β) (y : ι→ℝ) (d : ℕ) (g : β → ℂ → ((ι → ℂ))) (q : β → ℂ) (b : β → ((ι → ℂ))) : Prop where
  regular : ∀ᶠ x in m,AnalyticAt ℂ (g x) (q x).re ∧ ∀ᶠ u : ℝ in 𝓝 (q x).re,lift (retract (g x u)) = g x u
  value : Tendsto (fun x => g x (q x).re) m (𝓝 (lift y))
  jets : ∀ k,0 < k → k ≤ d+2 → Tendsto (fun x => iteratedDeriv k (g x) ((q x).re:ℂ)) m (𝓝 0)
  height : Tendsto (Complex.im ∘ q) m (𝓝 0)
  accurate : ∃ C,∀ᶠ x in m,‖b x-predict d (g x) (q x)‖ ≤ C*|(q x).im|^(d+3)
variable (h : Seeded m y d g q b)
include h
theorem Seeded.recedes : ∃ C,Gaussian.Request.Receding ((fun x => request d (g x) (q x) (b x))) y C m := by
  obtain ⟨C,hC⟩ := h.accurate
  have ht : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
  refine ⟨C,ht.continuousAt.tendsto.comp h.value,tendsto_pi_nhds.mpr fun j => ?_,h.height,?_⟩
  · exact ht.continuousAt.tendsto.comp (h.jets (j.val+1) (by omega) (by omega))
  filter_upwards [hC,h.regular] with x hc ha
  exact request_close ha.1 ha.2 hc
theorem Seeded.comp {κ : Type} {l' : Filter κ} {v : κ → β} (hv : Tendsto v l' m) :
    Seeded l' y d (g ∘ v) (q ∘ v) (b ∘ v) :=
  ⟨hv.eventually h.regular,h.value.comp hv,fun k hk hu => (h.jets k hk hu).comp hv,h.height.comp hv,
    h.accurate.imp fun _ ha => hv.eventually ha⟩
theorem Seeded.move {w : β → ι→ℂ} (he : ∀ᶠ x in m,‖w x-b x‖ ≤ C*|(q x).im|^(d+3)) :
    Seeded m y d g q w := by
  obtain ⟨C',hc⟩ := h.accurate
  refine ⟨h.regular,h.value,h.jets,h.height,C+C',?_⟩
  filter_upwards [he,hc] with x he hc
  rw [add_mul]
  have ht := dist_triangle (w x) (b x) (predict d (g x) (q x))
  simp only [dist_eq_norm] at ht
  exact ht.trans (add_le_add he hc)
theorem Seeded.disc {R : β → ℝ} (hr : ∀ᶠ x in m,R x ≤ C*|(q x).im|^(d+3)) (v : ((ι → ℂ))) :
    Seeded (discs m R) y d (g ∘ Prod.fst) (q ∘ Prod.fst) (fun x => b x.1+x.2 • v) := by
  apply (h.comp discs.base).move (C:=C*‖v‖)
  filter_upwards [discs.width,discs.base.eventually hr] with x hx hr
  rw [comp_apply,comp_apply,add_sub_cancel_left,norm_smul,mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (hx.trans hr) (norm_nonneg _)
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ContactFamily
section -- module Hilbert16.Flags.ProfilePredict
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
namespace Deck
variable {φ ψ ξ : ℂ → ι → ℂ} {z : ℂ} {a : ℝ} {d k : ℕ}
variable {P : Profile n ι}
theorem jet_offset (h : AnalyticAt ℂ φ a)
    (he : ∀ᶠ x : ℝ in 𝓝 a,φ x ∈ P.offsets) (k : ℕ) : iteratedDeriv k φ (a:ℂ) ∈ P.offsets := by
  induction k generalizing φ with
  | zero => simpa using he.self_of_nhds
  | succ k ih =>
    rw [iteratedDeriv_succ']
    apply ih h.deriv
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually h.eventually_analyticAt,
      eventually_eventually_nhds.mpr he] with x hx he
    have hd : HasDerivAt (φ ∘ Complex.ofReal) (deriv φ (x:ℂ)) x :=
      (hx.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt
    exact Profile.deriv_offset hd he
theorem predict_jets (h : AnalyticAt ℂ φ z.re) (d : ℕ) : predict d φ z = φ z.re +
    ∑ j : Fin (d+2),((TrialSegment.divided (j.val+1) z.im:ℂ)*Complex.I^(j.val+1)) • iteratedDeriv (j.val+1) φ (z.re:ℂ) := by
  funext i
  simp only [predict_eq,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Complex.real_smul,traceAxis.jet i h,mul_assoc]
theorem predict_sub (h : AnalyticAt ℂ φ z.re) (g : AnalyticAt ℂ ψ z.re) (d : ℕ) :
    predict d (φ-ψ) z = predict d φ z-predict d ψ z := by
  rw [predict_jets (h.sub g),predict_jets h,predict_jets g]
  have he (k) : iteratedDeriv k (φ-ψ) (z.re:ℂ) = iteratedDeriv k φ (z.re:ℂ)-iteratedDeriv k ψ (z.re:ℂ) :=
    iteratedDeriv_sub h.contDiffAt g.contDiffAt
  simp only [Pi.sub_apply,he,smul_sub,Finset.sum_sub_distrib]
  abel
theorem predict_offset (h : AnalyticAt ℂ φ z.re) (he : ∀ᶠ x : ℝ in 𝓝 z.re,φ x ∈ P.offsets) (d : ℕ) :
    predict d φ z ∈ P.offsets := by
  obtain ⟨S,hS⟩ := P.offset_subspace
  have hg (k) : iteratedDeriv k φ (z.re:ℂ) ∈ S := by
    have ht := jet_offset h he k
    rwa [← hS] at ht
  rw [predict_jets h,← hS]
  refine S.add_mem (by simpa only [iteratedDeriv_zero] using hg 0) (S.sum_mem fun j _ => ?_)
  exact S.smul_mem _ (hg _)
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfilePredict
section -- module Hilbert16.Flags.ContactDrop
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
namespace Deck
variable {φ ψ ξ : ℂ → ι → ℂ} {z : ℂ} {a : ℝ} {d k : ℕ}
variable {g : β → ℂ → ι → ℂ} {q : β → ℂ} {b : β → ι→ℂ}
open Gaussian
theorem Seeded.drop (h : Seeded m y (d+1) g q b) : Seeded m y d g q b := by
  obtain ⟨C,hC⟩ := h.recedes
  refine ⟨h.regular,h.value,fun k hk hu => h.jets k hk (by omega),h.height,|C|+1,?_⟩
  filter_upwards [h.regular,hC.drop.accurate] with x hx ha
  change ‖b x-(ask d (g x) (q x)).taylor‖ ≤ _ at ha
  rwa [ask_exact _ _ _ hx.1 hx.2] at ha
theorem Seeded.lower (h : Seeded m y d g q b) (hd : k ≤ d) : Seeded m y k g q b := by
  induction d with
  | zero => have he : k=0 := by omega
            rwa [he]
  | succ d ih =>
    by_cases he : k=d+1
    · rwa [he]
    exact ih h.drop (by omega)
theorem predictFrom_offset {P : Profile n ι} (h : AnalyticAt ℂ φ z.re) (h' : AnalyticAt ℂ ψ z.re)
    (he : ∀ᶠ x : ℝ in 𝓝 z.re,φ x-ψ x ∈ P.offsets) (d : ℕ) :
    predictFrom d φ ψ z-ψ z ∈ P.offsets := by
  rw [predictFrom,add_sub_cancel_left,← predict_sub h h']
  exact predict_offset (h.sub h') he d
omit [Fintype ι] in
theorem predictFrom_axis (φ ψ : ℂ → ((ι → ℂ))) (d : ℕ) (u : ℝ) : predictFrom d φ ψ u = φ u := by
  rw [predictFrom,predict_axis,predict_axis,add_sub_cancel]
omit [Fintype ι] in
theorem predictFrom_error (φ ψ : ℂ → ((ι → ℂ))) (d : ℕ) (z : ℂ) :
    predictFrom d φ ψ z-predict d φ z = ψ z-predict d ψ z := by
  unfold predictFrom;abel
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ContactDrop
section -- module Hilbert16.Flags.ProfileMask
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
variable {w : Point n (ι→ℂ)} {r : ℝ}
public def SameInput (L : Layout f l n) (u w : (Point n (ι → ℂ))) :=
  u.2 = w.2 ∧ ∀ j,¬L.dep j → u.1 j = w.1 j
omit [Fintype ι] in
theorem SameInput.root (h : SameInput L u w) : P.Root L bg q u b = P.Root L bg q w b := by
  unfold Root;rw [h.1,point_eq h.2 b]
theorem SameInput.restore (h : SameInput L u w) : (P.restore L bg q) u = (P.restore L bg q) w := by
  have he (a : ((ι → ℂ))) : P.Root L bg q u a = P.Root L bg q w a := h.root
  simp only [Profile.restore,he,h.1]
theorem SameInput.capture (h : SameInput L u w) (hu : P.Capture L bg q u r) : P.Capture L bg q w r := by
  let g := fun x => x+(u-w)
  have hg : Tendsto g (𝓝 w) (𝓝 u) := by simpa [g] using (tendsto_id (x:=𝓝 w)).add_const (u-w)
  have he (x : (Point n (ι → ℂ))) : SameInput L (g x) x := by
    refine ⟨?_,fun j hj => ?_⟩
    · change x.2+(u.2-w.2) = x.2;rw [h.1,sub_self,add_zero]
    change x.1 j+(u.1 j-w.1 j)=x.1 j;rw [h.2 j hj,sub_self,add_zero]
  have hh (x : (Point n (ι → ℂ))) : (P.restore L bg q) (g x) = (P.restore L bg q) x := (he x).restore
  refine ⟨?_,?_,?_⟩
  · change Tendsto (P.restore L bg q) (𝓝 w) (𝓝 ((P.restore L bg q) w))
    rw [← h.restore]
    exact (hu.continuous.tendsto.comp hg).congr' (.of_forall hh)
  · filter_upwards [hg.eventually hu.near] with x hx
    rwa [hh,(he x).root] at hx
  filter_upwards [hg.eventually hu.unique] with x hx b hb hr
  rw [← (he x).root] at hr
  rw [← (he x).1] at hb
  exact (hx b hb hr).trans (hh x)
omit [Fintype ι] in
theorem joint_shift (a : α) (z : ℂ) (b v : ((ι → ℂ))) (c : ℂ) :
    SameInput L (lowerPoint i (L.jointPoint bg a (z,b+c • v))) (shift v (lowerPoint i (L.jointPoint bg a (z,b))) c) := by
  refine ⟨rfl,fun j hj => ?_⟩
  simp only [shift,lowerPoint,jointPoint,L.jointPath_free hj (fun _ _ => 0),comp_apply]
theorem joint_arc (a : α) (z : ℂ) (b v : ((ι → ℂ))) (c : ℂ) :
    P.arc L bg i v (L.jointPoint bg a (z,b)) c =
      L.jointPoint bg a (z,P.restore L bg (i.val+1) (lowerPoint i (L.jointPoint bg a (z,b+c • v)))) := by
  rw [arc,point,L.joint_rebuild,← (joint_shift a z b v c).restore]
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileMask
section -- module Hilbert16.Flags.ProfileOrigin
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
public structure Origin (P : Profile n ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι → ℝ)
    (T : L.TargetFamily m B (Y:=ι→ℂ)) (φ : β → ℂ → ((ι → ℂ))) (d : ℕ) : Prop where
  far : Tendsto T.anchor m l
  trace : ∀ᶠ x in m,∀ᶠ t : ℝ in 𝓝 (T.place x).re,P.solves (n+1) (L.jointPoint bg (T.anchor x) (t,φ x t))
  seed : Seeded m y d φ T.place T.ord
  target : T.TargetJets bg (fun x => request d (φ x) (T.place x) (T.ord x))
theorem Origin.previous (h : (P.step v D).Origin bg y T φ d) : P.Origin bg y T φ d :=
  ⟨h.far,h.trace.mono fun _ ha => ha.mono fun _ h => h.1,h.seed,h.target⟩
theorem Origin.equation (h : (P.step v D).Origin bg y T φ d) :
    ∀ᶠ x in m,∀ᶠ t : ℝ in 𝓝 (T.place x).re,D.root (L.jointPoint bg (T.anchor x) (t,φ x t)) = 0 := by
  filter_upwards [h.trace] with x hx
  filter_upwards [hx] with t ht
  simpa only [Tree.centralBranch_self] using ht.2
theorem Origin.lower (h : P.Origin bg y T φ d) (hk : 0 < k) (hd : k ≤ d) : P.Origin bg y T φ k :=
  ⟨h.far,h.trace,h.seed.lower hd,hk,.of_forall fun _ => rfl,.of_forall fun _ => rfl,h.target.reach⟩
theorem Origin.disc {r : β → ℝ} {C : ℝ} (h : P.Origin bg y T φ d)
    (hr : ∀ᶠ x in m,r x ≤ C*|(T.place x).im|^(d+3)) (v : ((ι → ℂ))) :
    P.Origin bg y (T.sweep bg v r) (φ ∘ Prod.fst) d :=
  ⟨h.far.comp discs.base,discs.base.eventually h.trace,h.seed.disc hr v,h.target.sweep v hr⟩
public def proposed (bg : Fin (n+1) → (ι→ℂ) → ℂ) (T : L.TargetFamily m B (Y:=ι→ℂ)) (x : β) :=
  L.jointPoint bg (T.anchor x) (T.place x,T.ord x)
public def regained (P : Profile n ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (T : L.TargetFamily m B (Y:=ι→ℂ))
    (i : Fin (n+1)) (x : β) :=
  L.jointPoint bg (T.anchor x) (T.place x,P.restore L bg (i.val+1) (lowerPoint i (proposed bg T x)))
theorem regained_zero (v : ((ι → ℂ))) (x : β) : P.arc L bg i v (proposed bg T x) 0 = P.regained bg T i x := by
  rw [proposed,joint_arc,zero_smul,add_zero];rfl
theorem regained_disc (v : ((ι → ℂ))) (r : β → ℝ) :
    uncurry (fun x => P.arc L bg i v (proposed bg T x)) = P.regained bg (T.sweep bg v r) i :=
  funext fun _ => joint_arc ..
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileOrigin
section -- module Hilbert16.Flags.ProfileUnique
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
variable {r R S : ℝ} {g : Point n (ι→ℂ) → ℂ}
theorem Capture.unique_step {F : ((ι → ℂ)) →L[ℂ] ℂ}
    (hf : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (hr : ‖F‖*r ≤ R) (hs : r+R*‖v‖ ≤ S)
    (hc : ∀ c,‖c‖ ≤ R → P.Capture L bg q (shift v u c) S)
    (hk : ∀ᶠ x in 𝓝 u,∀ c,‖c‖ ≤ R → (Profile.pivot L bg q D v (P.restore L bg q)) (x,c) = 0 → c = g x) :
    ∀ᶠ x in 𝓝 u,∀ a,‖a-x.2‖ ≤ r → (P.step v D).Root L bg q x a → a = (P.restore L bg q) (shift v x (g x)) := by
  have ht : ∀ᶠ x in 𝓝 u,∀ c ∈ Metric.closedBall (0:ℂ) R,
      ∀ a,‖a-(shift v x c).2‖ ≤ S → P.Root L bg q (shift v x c) a → a = (P.restore L bg q) (shift v x c) := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro c he
    exact (shift_analytic v (u,c)).continuousAt.eventually (hc c (mem_closedBall_zero_iff.mp he)).unique
  filter_upwards [ht,hk] with x ht hk a ha h
  let c := F (a-x.2)
  have he : ‖c‖ ≤ R := (F.le_opNorm_of_le ha).trans hr
  have hu : ‖a-(shift v x c).2‖ ≤ S := by
    change ‖a-(x.2+c • v)‖ ≤ S
    rw [← sub_sub]
    refine (norm_sub_le ..).trans ((add_le_add ha ?_).trans hs)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
  have hd : P.Root L bg q (shift v x c) a := by
    refine ⟨?_,h.2.1⟩
    change a-(x.2+c • v) ∈ P.offsets
    rw [← sub_sub];exact hf _ h.1
  have ha' := ht c (mem_closedBall_zero_iff.mpr he) a hu hd
  have hz : (Profile.pivot L bg q D v (P.restore L bg q)) (x,c) = 0 := by unfold Profile.pivot;rw [← ha'];exact h.2.2
  rwa [hk c he hz] at ha'
theorem Capture.install {F : ((ι → ℂ)) →L[ℂ] ℂ}
    (hf : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (hr : ‖F‖*r ≤ R) (hs : r+R*‖v‖ ≤ S)
    (hc : ∀ c,‖c‖ ≤ R → P.Capture L bg q (shift v u c) S)
    (hk : ∀ᶠ x in 𝓝 u,∀ c,‖c‖ ≤ R → (Profile.pivot L bg q D v (P.restore L bg q)) (x,c) = 0 → c = g x)
    (hg : ContinuousAt g u) (he : ‖g u‖ ≤ R) (hz : ∀ᶠ x in 𝓝 u,(Profile.pivot L bg q D v (P.restore L bg q)) (x,g x) = 0)
    (hd : ‖(P.restore L bg q) (shift v u (g u))-u.2‖ < r) :
    ((P.step v D).restore L bg q =ᶠ[𝓝 u] fun x => (P.restore L bg q) (shift v x (g x))) ∧ (P.step v D).Capture L bg q u r := by
  have h := hc _ he
  have ht : ContinuousAt (fun x => shift v x (g x)) u :=
    (shift_analytic v (u,g u)).continuousAt.comp_of_eq (continuousAt_id.prodMk hg) rfl
  refine capture_of_bound (h.continuous.comp_of_eq ht rfl) hd ?_ (unique_step hf hr hs hc hk)
  filter_upwards [ht.eventually h.near,hz] with x hh hz
  exact hh.step hz
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileUnique
section -- module Hilbert16.Flags.ProfileBall
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Implicit
variable {r R S : ℝ} {g : Point n (ι→ℂ) → ℂ}
theorem Capture.ball {F : ((ι → ℂ)) →L[ℂ] ℂ} {c : ℂ}
    (hf : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (hr : ‖F‖*r ≤ R) (hs : r+R*‖v‖ ≤ S)
    (hc : ∀ t,‖t‖ ≤ R → P.Capture L bg q (shift v u t) S ∧ ContinuousAt (Profile.pivot L bg q D v (P.restore L bg q)) (u,t))
    (hb : ‖c‖ ≤ R) (hz : (Profile.pivot L bg q D v (P.restore L bg q)) (u,c) = 0) (he : ∀ t,‖t‖ ≤ R → (Profile.pivot L bg q D v (P.restore L bg q)) (u,t) = 0 → t = c)
    (hk : ContDiffAt ℝ 1 (Profile.pivot L bg q D v (P.restore L bg q)) (u,c)) (hi : IsUnit (ds (Profile.pivot L bg q D v (P.restore L bg q)) (u,c)))
    (hd : ‖(P.restore L bg q) (shift v u c)-u.2‖ < r) :
    (P.step v D).restore L bg q u = (P.restore L bg q) (shift v u c) ∧ (P.step v D).Capture L bg q u r := by
  obtain ⟨e,he'⟩ := hi
  have hu : ((fderiv ℝ (Profile.pivot L bg q D v (P.restore L bg q)) (u,c)).comp (ContinuousLinearMap.inr ℝ (Point n (ι → ℂ)) ℂ)).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofUnit e,he'⟩
  let g := hk.implicitFunction one_ne_zero hu
  have hg : g u = c := hk.implicitFunction_apply_self one_ne_zero hu
  have ht : ∀ᶠ x in 𝓝 u,∀ t ∈ Metric.closedBall (0:ℂ) R,(Profile.pivot L bg q D v (P.restore L bg q)) (x,t) = 0 → t = g x := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro t ht
    rw [mem_closedBall_zero_iff] at ht
    by_cases h : t = c
    · subst t
      filter_upwards [hk.eventually_apply_eq_iff_implicitFunction one_ne_zero hu] with a ha h
      exact (ha.mp (h.trans hz.symm)).symm
    filter_upwards [(hc t ht).2.tendsto.eventually_ne (mt (he t ht) h)] with a ha h₀
    exact (ha h₀).elim
  obtain ⟨he₁,he₂⟩ := Capture.install (g:=g) hf hr hs (fun t ht => (hc t ht).1)
    (ht.mono fun _ ht t ha => ht t (mem_closedBall_zero_iff.mpr ha))
    (hk.contDiffAt_implicitFunction one_ne_zero hu).continuousAt (by rwa [hg])
    ((hk.eventually_apply_implicitFunction one_ne_zero hu).mono fun _ he => he.trans hz) (by rwa [hg])
  exact ⟨by simpa only [hg] using he₁.eq_of_nhds,he₂⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileBall
section -- module Hilbert16.Flags.ProfilePull
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Implicit
variable {z : β → Point n (ι→ℂ)} {t : β → ℂ} {H : Site L i z t m}
    {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
variable {κ : Type} {e : Filter κ} {a : κ → β} {w : κ → Point n (ι→ℂ)} {u' : κ → ℂ}
    (ha : Tendsto a e m) (hw : z ∘ a =ᶠ[e] w) (hu : t ∘ a =ᶠ[e] u')
include ha hw hu
omit [Fintype ι] in
theorem reindex_site (H : Site L i z t m) : Site L i w u' e := by
  constructor
  · apply (H.large.comp ha).congr'
    filter_upwards [hw,hu] with b hb hu
    change z (a b) = _ at hb
    change t (a b) = _ at hu
    simp only [comp_apply,Response.cost,hb,hu]
  intro C
  filter_upwards [hw,hu,ha.eventually (H.cover C)] with b hb hu hh
  exact hb ▸ hu ▸ hh
theorem reindex_active (h : Active H bg c) : Active (reindex_site ha hw hu H) bg c := by
  refine ⟨?_,fun j hj => ?_,(h.base.comp ha).congr' (hw.fun_comp Prod.snd),h.analytic⟩
  · filter_upwards [hw,ha.eventually h.exacts] with b hb hh;exact hb ▸ hh
  obtain ⟨C,hc⟩ := h.scales j hj
  refine ⟨C,?_⟩
  filter_upwards [hw,hu,ha.eventually hc] with b hb hu hh
  change ‖(z (a b)).1 j‖ ≤ Real.exp (C*(1+((z (a b)).1 i).re+costHeight i (t (a b)))) at hh
  change ‖(w b).1 j‖ ≤ Real.exp (C*(1+((w b).1 i).re+costHeight i (u' b)))
  exact hb ▸ hu ▸ hh
theorem reindex_samples {F : Point n (ι→ℂ) → ℂ} (hf : samples L i z t bg F S m) : samples L i w u' bg F S e := by
  intro N
  obtain ⟨r,hr,C,h⟩ := hf N
  refine ⟨r,hr,C,?_⟩
  filter_upwards [hw,hu,ha.eventually h] with b hb hu hh
  exact hb ▸ hu ▸ hh
theorem Guarded.reindex (hg : P.Guarded L bg i z t m) : P.Guarded L bg i w u' e := by
  refine Each.mono hg ?_
  rintro Q d E ⟨⟨F,hF⟩,j,W,hW⟩
  refine ⟨⟨F,reindex_samples ha hw hu hF⟩,j,W,?_⟩
  filter_upwards [hw,ha.eventually hW] with b hb hh
  exact hb ▸ hh
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfilePull
section -- module Hilbert16.Flags.ProfileRegular
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Implicit
variable {z : β → Point n (ι→ℂ)} {t : β → ℂ} {H : Site L i z t m}
    {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
theorem Healthy.arc_zero (hp : P.Healthy bg H) (h : Active H bg c) (v : ((ι → ℂ))) :
    ∀ᶠ a in m,P.arc L bg i v (z a) 0 = z a := by
  filter_upwards [hp.localRoot,h.exacts] with a ha he
  rw [arc,show shift v (lowerPoint i (z a)) 0 = lowerPoint i (z a) by simp [shift],ha.base]
  exact he.fixed
theorem Healthy.captured_zero (hp : P.Healthy bg H) (v : ((ι → ℂ))) :
    P.Captured L bg i v z (Filter.map (fun a => (a,(0:ℂ))) m) := by
  change ∀ᶠ a in m,∃ r,P.Capture L bg (i.val+1) (shift v (lowerPoint i (z a)) 0) r
  filter_upwards [hp.localRoot] with a ha
  rw [show shift v (lowerPoint i (z a)) 0 = lowerPoint i (z a) by simp [shift]]
  exact ⟨0,ha.capture⟩
theorem Guarded.healthy (hg : P.Guarded L bg i z t m) (h : Active H bg c)
    (hs : ∀ᶠ a in m,P.solves (i.val+1) (z a)) : P.Healthy bg H := by
  induction P generalizing β with
  | empty => exact Healthy.empty h
  | step P v D ih =>
    obtain ⟨hg,⟨S,hS⟩,d,W,hW⟩ := hg
    have ht : ∀ᶠ a in m,P.solves (i.val+1) (z a) := hs.mono fun _ h => h.1
    have hp := ih hg h ht
    let g := fun a : β => (a,(0:ℂ))
    let e := Filter.map g m
    let γ := fun a => P.arc L bg i v (z a)
    have hf : Tendsto Prod.fst e m := by
      change Tendsto _ (Filter.map g m) m
      rw [tendsto_map'_iff];exact tendsto_id
    have he : z ∘ Prod.fst =ᶠ[e] uncurry γ := (hp.arc_zero h v).mono fun _ h => h.symm
    let J := reindex_site hf he (u':=t ∘ Prod.fst) .rfl H
    have hJ : Active J bg c := reindex_active hf he .rfl h
    have hg' := Guarded.reindex hf he (u':=t ∘ Prod.fst) .rfl hg
    have hs' := reindex_samples hf he (u':=t ∘ Prod.fst) .rfl hS
    have ht' : ∀ᶠ a in e,P.solves (i.val+1) (uncurry γ a) := by
      filter_upwards [hf.eventually ht,he] with a ha he;rw [← he];exact ha
    have hp' := ih hg' hJ ht'
    have hu := (hp.captured_zero v).jacobian hp' hJ hg' hs'
    have hc : ∀ᶠ a in e,P.slope L bg v D i (uncurry γ a) ∈ W.domain := by
      filter_upwards [hf.eventually hW,he] with a ha he;rw [← he];exact ha.1
    have hv := (tendsto_map : Tendsto g m e).eventually (W.apply hc hu)
    exact hp.advance h hS (hs.mono fun _ h => h.2) (hv.mono fun _ h => h.2.1)
      (ExpBound.bounded H.large (hv.mono fun _ h => h.2.2))
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileRegular
section -- module Hilbert16.Flags.ScalarBall
noncomputable section
open Function Filter Set Topology Metric
open scoped NNReal
namespace Hilbert16.Flags.discs
variable {K : ℂ → ℂ} {A : ℂ →L[ℝ] ℂ} {R : ℝ}
theorem bounded_solve (h : Implicit.Trial K A (1/2) (closedBall 0 R))
    (hr : 2*‖A (K 0)‖ ≤ R) :
    ‖nearestZero K‖ ≤ 2*‖A (K 0)‖ ∧ K (nearestZero K) = 0 ∧
      ∀ t,‖t‖ ≤ R → K t = 0 → t = nearestZero K := by
  have he : ‖A (K 0)‖ ≤ (1-((1/2:ℝ≥0):ℝ))*(2*‖A (K 0)‖) := by
    change _ ≤ (1-1/2)*_;linarith
  obtain ⟨t,ht,hz,hu⟩ := h.solve (by positivity) (closedBall_subset_closedBall hr) he
  have ht' := mem_closedBall_zero_iff.mp ht
  have hu' : ∀ w,‖w‖ ≤ R → K w = 0 → w = t := fun w hw => hu w (mem_closedBall_zero_iff.mpr hw)
  rw [nearestZero_eq (ht'.trans hr) hz hu']
  exact ⟨ht',hz,hu'⟩
end Hilbert16.Flags.discs
end
end -- module Hilbert16.Flags.ScalarBall
section -- module Hilbert16.Flags.ProfileSearch
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Spectrum Grade GraphTangent Implicit
variable {κ : Type} {e : Filter (κ × ℂ)} {γ : κ → ℂ → Point n (ι→ℂ)}
    {t Z : κ × ℂ → ℂ} {H : Site L i (uncurry γ) t e} {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
variable {a : κ → Point n (ι→ℂ)} {r : κ × ℂ → ℝ}
variable {J : Site L i (uncurry (fun x => P.arc L bg i v (a x))) t e}
variable {p₀ : ℂ} {W : DiscEstimate.Window p₀}
    {μ : Filter κ} {R S₁ r₁ : κ → ℝ}
variable {H₀ : Site L i (uncurry (fun x => P.arc L bg i v (a x))) t (discs μ R)}
theorem Captured.healthy (hr : P.Captured L bg i v a e) (h : Active J bg c) (hg : P.Guarded L bg i (uncurry ((fun x => P.arc L bg i v (a x)))) t e) :
    P.Healthy bg J := hg.healthy h ((hr.solves h hg).mono fun _ h => h.self_of_nhds)
theorem Captured.search (hr : P.Captured L bg i v a (discs μ R)) (h : Active H₀ bg c)
    (hg : P.Guarded L bg i (uncurry ((fun x => P.arc L bg i v (a x)))) t (discs μ R)) (hf : samples L i (uncurry ((fun x => P.arc L bg i v (a x)))) t bg (Tree.root (D.centralBranch (i.val+1))) S (discs μ R))
    (hw : ∀ᶠ x in (discs μ R),P.slope L bg v D i ((uncurry ((fun x => P.arc L bg i v (a x)))) x) ∈ W.domain) :
    ∀ᶠ x in μ,Trial (((fun x w => (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((lowerPoint i ∘ a)) x,w))) x) (DiscEstimate.gradient p₀⁻¹) (1/2) (Metric.closedBall 0 (R x)) ∧
      ∀ w,‖w‖ ≤ R x → ContDiffAt ℝ 1 (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((lowerPoint i ∘ a)) x,w) ∧ IsUnit (ds (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((lowerPoint i ∘ a)) x,w)) := by
  have hp := hr.healthy h hg
  have he := W.apply hw (hr.jacobian hp h hg hf)
  have hi : Injective ((DiscEstimate.gradient p₀⁻¹)) := fun _ _ h => mul_left_cancel₀ (inv_ne_zero W.unit) h
  filter_upwards [discs.every.mp ((hr.pivot_smooth hp h hf 1).and he)] with x hx
  have hd (w : ℂ) (hw : ‖w‖ ≤ R x) : HasFDerivAt (((fun x w => (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((lowerPoint i ∘ a)) x,w))) x) (ds (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((lowerPoint i ∘ a)) x,w)) w :=
    ((hx w hw).1.differentiableAt (by simp)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right _ _)
  refine ⟨⟨by norm_num,hi,convex_closedBall _ _,fun w hw => (hd w (mem_closedBall_zero_iff.mp hw)).differentiableAt,?_⟩,
    fun w hw => ⟨(hx w hw).1,(hx w hw).2.2.1⟩⟩
  intro w hw
  have he := mem_closedBall_zero_iff.mp hw
  rw [(hd w he).fderiv];exact (hx w he).2.1
theorem capture_extend {F : ((ι → ℂ)) →L[ℂ] ℂ}
    (hF : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (hr : ∀ᶠ x in (discs μ R),P.Capture L bg (i.val+1) (shift v (((fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))) x) x.2) (S₁ x.1))
    (h : Active H₀ bg c) (hg : P.Guarded L bg i (uncurry ((fun x => P.arc L bg i v (a x)))) t (discs μ R)) (hf : samples L i (uncurry ((fun x => P.arc L bg i v (a x)))) t bg (Tree.root (D.centralBranch (i.val+1))) S (discs μ R))
    (hw : ∀ᶠ x in (discs μ R),P.slope L bg v D i ((uncurry ((fun x => P.arc L bg i v (a x)))) x) ∈ W.domain)
    (hb : ∀ᶠ x in μ,‖F‖*r₁ x ≤ R x ∧ r₁ x+R x*‖v‖ ≤ S₁ x)
    (hz : ∀ᶠ x in μ,2*‖(DiscEstimate.gradient p₀⁻¹) (((fun x w => (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((lowerPoint i ∘ a)) x,w))) x 0)‖ ≤ R x)
    (hd : ∀ᶠ x in μ,∀ w,‖w‖ ≤ 2*‖(DiscEstimate.gradient p₀⁻¹) (((fun x w => (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((lowerPoint i ∘ a)) x,w))) x 0)‖ → ‖(((fun x => P.arc L bg i v (a x))) x w).2-(a x).2‖ < r₁ x) :
    ∀ᶠ x in μ,(P.step v D).Capture L bg (i.val+1) (((lowerPoint i ∘ a)) x) (r₁ x) ∧
      (P.step v D).restore L bg (i.val+1) (((lowerPoint i ∘ a)) x) = (((fun x => P.arc L bg i v (a x))) x (((fun x => nearestZero (((fun x w => (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((lowerPoint i ∘ a)) x,w))) x))) x)).2 ∧ ‖((fun x => nearestZero (((fun x w => (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((lowerPoint i ∘ a)) x,w))) x))) x‖ ≤ 2*‖(DiscEstimate.gradient p₀⁻¹) (((fun x w => (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((lowerPoint i ∘ a)) x,w))) x 0)‖ := by
  have hc : P.Captured L bg i v a (discs μ R) := hr.mono fun _ h => ⟨_,h⟩
  filter_upwards [hc.search h hg hf hw,discs.every.mp hr,hb,hz,hd] with x hx hr hb hz hd
  obtain ⟨hn,he,hu⟩ := discs.bounded_solve hx.1 hz
  have hh := hn.trans hz
  obtain ⟨h₁,h₂⟩ := Capture.ball (u:=((lowerPoint i ∘ a)) x) hF hb.1 hb.2 (fun t ht => ⟨hr t ht,(hx.2 t ht).1.continuousAt⟩)
    hh he hu (hx.2 _ hh).1 (hx.2 _ hh).2 (hd _ hn)
  exact ⟨h₂,h₁,hn⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileSearch
section -- module Hilbert16.Flags.ProfileRadius
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Spectrum Grade GraphTangent Implicit
variable {κ : Type} {e : Filter (κ × ℂ)} {γ : κ → ℂ → Point n (ι→ℂ)}
    {t Z : κ × ℂ → ℂ} {H : Site L i (uncurry γ) t e} {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
variable {a : κ → Point n (ι→ℂ)} {r : κ × ℂ → ℝ}
variable {J : Site L i (uncurry (fun x => P.arc L bg i v (a x))) t e}
variable {p₀ : ℂ} {W : DiscEstimate.Window p₀}
    {μ : Filter κ} {R S₁ r₁ : κ → ℝ}
variable {H₀ : Site L i (uncurry (fun x => P.arc L bg i v (a x))) t (discs μ R)}
variable {C : ℝ} {err mov : κ → ℝ}
theorem capture_radius {F : ((ι → ℂ)) →L[ℂ] ℂ}
    (hF : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (hr : ∀ᶠ x in (discs μ R),P.Capture L bg (i.val+1) (shift v (((fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))) x) x.2) (S₁ x.1))
    (h : Active H₀ bg c) (hg : P.Guarded L bg i (uncurry ((fun x => P.arc L bg i v (a x)))) t (discs μ R)) (hf : samples L i (uncurry ((fun x => P.arc L bg i v (a x)))) t bg (Tree.root (D.centralBranch (i.val+1))) S (discs μ R))
    (hw : ∀ᶠ x in (discs μ R),P.slope L bg v D i ((uncurry ((fun x => P.arc L bg i v (a x)))) x) ∈ W.domain)
    (hC : 0 ≤ C) (hv : ∀ᶠ x in (discs μ R),‖P.speed L bg i v ((uncurry ((fun x => P.arc L bg i v (a x)))) x)‖ ≤ C)
    (hb : ∀ᶠ x in μ,‖F‖*r₁ x ≤ R x ∧ r₁ x+R x*‖v‖ ≤ S₁ x)
    (hR : ∀ᶠ x in μ,0 ≤ R x)
    (hz : ∀ᶠ x in μ,2*‖(DiscEstimate.gradient p₀⁻¹) ((Tree.root (D.centralBranch (i.val+1))) (((fun x => P.arc L bg i v (a x))) x 0))‖ ≤ err x ∧ err x ≤ R x)
    (hs : ∀ᶠ x in μ,‖(((fun x => P.arc L bg i v (a x))) x 0).2-(a x).2‖ ≤ mov x ∧ mov x + 2*(C+1)*err x < r₁ x) :
    ∀ᶠ x in μ,(P.step v D).Capture L bg (i.val+1) (((lowerPoint i ∘ a)) x) (r₁ x) ∧
      ‖(P.step v D).restore L bg (i.val+1) (((lowerPoint i ∘ a)) x)-(a x).2‖ ≤ mov x + 2*(C+1)*err x := by
  have hc : P.Captured L bg i v a (discs μ R) := hr.mono fun _ h => ⟨_,h⟩
  have hp := hc.healthy h hg
  have ht : ∀ᶠ x in μ,2*‖(DiscEstimate.gradient p₀⁻¹) (((fun x w => (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((lowerPoint i ∘ a)) x,w))) x 0)‖ ≤ err x ∧ err x ≤ R x := by
    filter_upwards [discs.every.mp (hc.pivot_reads h hf),hR,hz] with x hh hR hz
    have he : (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((lowerPoint i ∘ a)) x,0) = (Tree.root (D.centralBranch (i.val+1))) (((fun x => P.arc L bg i v (a x))) x 0) := (hh 0 (by simpa using hR)).eq_of_nhds
    rw [he];exact hz
  have hd : ∀ᶠ x in μ,∀ w,‖w‖ ≤ 2*‖(DiscEstimate.gradient p₀⁻¹) (((fun x w => (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((lowerPoint i ∘ a)) x,w))) x 0)‖ → ‖(((fun x => P.arc L bg i v (a x))) x w).2-(a x).2‖ ≤ mov x + 2*(C+1)*err x := by
    filter_upwards [hc.lipschitz hp h hg hC hv,hR,ht,hs] with x hh hR ht hs w hw
    have he := hw.trans ht.1
    have hu := hh 0 w (by simpa using hR) (he.trans ht.2)
    rw [sub_zero] at hu
    have hk := hu.trans (mul_le_mul_of_nonneg_left he (by positivity))
    have hm := dist_triangle (((fun x => P.arc L bg i v (a x))) x w).2 (((fun x => P.arc L bg i v (a x))) x 0).2 (a x).2
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at hm
    linarith only [hm,hs.1,hk]
  have hx := capture_extend hF hr h hg hf hw hb (ht.mono fun _ h => h.1.trans h.2)
    ((hd.and hs).mono fun _ h w hw => (h.1 w hw).trans_lt h.2.2)
  filter_upwards [hx,hd] with x hx hd
  rw [hx.2.1];exact ⟨hx.1,hd _ hx.2.2⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileRadius
section -- module Hilbert16.Flags.JointAccuracy
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {δ : ℝ}
public def Accurate (P : Profile n ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (T : L.TargetFamily m B (Y:=ι→ℂ)) (i : Fin (n+1)) (r k : ℕ) (x : β) :=
  P.Capture L bg (i.val+1) (lowerPoint i (proposed bg T x)) (T.heightPow r x) ∧
    ‖(P.regained bg T i x).2-T.ord x‖ ≤ T.heightPow k x
public def Inspected (P : Profile n ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (T : L.TargetFamily m B (Y:=ι→ℂ)) (i : Fin (n+1)) (v : ((ι → ℂ))) (D : Tree n ((ι → ℂ)) (n+1)) (y : ι→ℝ) (e : Filter β) :=
  (∃ H : Site L i (P.regained bg T i) T.place e,Active H bg (lift y)) ∧
    (P.step v D).Guarded L bg i (P.regained bg T i) T.place e ∧
    ∃ C ≥ (0:ℝ),∀ᶠ x in e,‖P.speed L bg i v (P.regained bg T i x)‖ ≤ C
public def Restorable (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (y : ι→ℝ) (A p : ℝ) (r : ℕ) (bounds : ℝ → ℝ := id) :=
  ∀ k : ℕ,∃ d > 0,∀ {β : Type} {m : Filter β} {B : ℝ} (T : L.TargetFamily m (bounds B) (Y:=ι→ℂ))
    (φ : β → ℂ → ((ι → ℂ))),P.Origin bg y T φ d → ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∀ᶠ x in T.part A p i δ,P.Accurate bg T i r k x
public def Revisits (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (y : ι→ℝ) (A p : ℝ) (v : ((ι → ℂ))) (D : Tree n ((ι → ℂ)) (n+1)) (bounds : ℝ → ℝ := id) :=
  ∃ d > 0,∀ {β : Type} {m : Filter β} {B : ℝ} (T : L.TargetFamily m (bounds B) (Y:=ι→ℂ))
    (φ : β → ℂ → ((ι → ℂ))),P.Origin bg y T φ d → ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
      P.Inspected bg T i v D y (T.part A p i δ)
public def Residual (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (y : ι→ℝ) (A p : ℝ) (v : ((ι → ℂ))) (D : Tree n ((ι → ℂ)) (n+1)) (bounds : ℝ → ℝ := id) :=
  ∀ k : ℕ,∃ d > 0,∀ {β : Type} {m : Filter β} {B : ℝ} (T : L.TargetFamily m (bounds B) (Y:=ι→ℂ))
    (φ : β → ℂ → ((ι → ℂ))),(P.step v D).Origin bg y T φ d → ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∀ᶠ x in T.part A p i δ,‖(D.centralBranch (i.val+1)).root (P.regained bg T i x)‖ ≤ T.heightPow k x
theorem empty_accuracy (x : β) : (Profile.empty : Profile n ι).Accurate bg T i r k x := by
  refine ⟨Capture.empty,?_⟩
  have hh := (Section.empty (L:=L) (bg:=bg) (q:=i.val+1) (u:=lowerPoint i (proposed bg T x))).canonical.eq_of_nhds
  change ‖Profile.empty.restore L bg (i.val+1) _-T.ord x‖ ≤ _
  rw [hh];change ‖T.ord x-T.ord x‖ ≤ _
  rw [sub_self,norm_zero];exact pow_nonneg (abs_nonneg _) _
theorem empty_restorable {bounds : ℝ → ℝ} : (Profile.empty : Profile n ι).Restorable L bg y A p r bounds :=
  fun _ => ⟨1,one_pos,fun _ _ _ _ => .of_forall fun _ => .of_forall empty_accuracy⟩
theorem Inspected.mono {e e' : Filter β} (h : P.Inspected bg T i v D y e) (he : e' ≤ e) :
    P.Inspected bg T i v D y e' := by
  obtain ⟨⟨H,hh⟩,hg,C,hC,hs⟩ := h
  have ht : Tendsto id e' e := tendsto_id.mono_left he
  exact ⟨⟨_,reindex_active ht .rfl .rfl hh⟩,Guarded.reindex ht .rfl .rfl hg,C,hC,hs.filter_mono he⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.JointAccuracy
section -- module Hilbert16.Flags.JointAxis
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {e : Filter β}
theorem Accurate.solves {H : Site L i (P.regained bg T i) T.place e}
    (ha : ∀ᶠ x in e,P.Accurate bg T i r k x)
    (hh : Active H bg (lift y)) (hg : P.Guarded L bg i (P.regained bg T i) T.place e) :
    ∀ᶠ x in e,P.solves (i.val+1) ((P.regained bg T i) x) := by
  filter_upwards [ha,hh.exacts,hg.agree] with x ha hh he
  have hz := ha.1.near.self_of_nhds
  have hb : point L bg ((proposed bg T) x) ((P.regained bg T i) x).2 = (P.regained bg T i) x := L.joint_rebuild ..
  have h₁ := lower_point L bg ((proposed bg T) x) ((P.regained bg T i) x).2 i
  rw [hb] at h₁
  exact (he.self_of_nhds _ _ (L.rebuild_balanced bg _) hh h₁ rfl).mp hz.2
omit [Fintype ι] in
theorem height_zero {x : β} (hx : (T.place x).im = 0) (d : ℕ) : (T.heightPow) d x = 0 := by
  simp [heightPow,hx]
theorem accurate_axis (hw : P.Inspected bg T i v D y e)
    (ha : ∀ᶠ x in e,P.Accurate bg T i r d x)
    (hz : ∀ᶠ x in e,‖(Tree.root (D.centralBranch (i.val+1))) ((P.regained bg T i) x)‖ ≤ (T.heightPow) d x)
    (ht : ∀ᶠ x in e,(T.place x).im = 0) :
    ∀ᶠ x in e,(P.step v D).Accurate bg T i s k x := by
  obtain ⟨⟨H,hh⟩,hg,-⟩ := hw
  have hs : ∀ᶠ x in e,(P.step v D).solves (i.val+1) ((P.regained bg T i) x) := by
    filter_upwards [Accurate.solves ha hh hg.1,hz,ht] with x hs hz ht
    rw [height_zero ht d] at hz
    exact ⟨hs,norm_le_zero_iff.mp hz⟩
  filter_upwards [(hg.healthy hh hs).localRoot,ha,ht] with x hs ha ht
  have he : ((P.regained bg T i) x).2 = T.ord x := sub_eq_zero.mp (norm_le_zero_iff.mp (ha.2.trans_eq (height_zero ht d)))
  have hb : (P.regained bg T i) x = (proposed bg T) x := congrArg (fun b => L.jointPoint bg (T.anchor x) (T.place x,b)) he
  rw [hb] at hs
  unfold Accurate
  rw [height_zero ht s,height_zero ht k]
  exact ⟨hs.capture,norm_le_zero_iff.mpr (sub_eq_zero.mpr hs.base)⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.JointAxis
section -- module Hilbert16.Flags.JointScale
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {e : Filter β}
omit [Fintype ι] in
theorem height_gain (hh : Tendsto (Complex.im ∘ T.place) e (𝓝 0))
    (hn : ∀ᶠ x in e,(T.place x).im ≠ 0) (hrs : r < s) (C : ℝ) :
    ∀ᶠ x in e,C * (T.heightPow) s x < (T.heightPow) r x := by
  have ht : Tendsto (fun x => C*|(T.place x).im|^(s-r)) e (𝓝 0) := by
    simpa [zero_pow (by omega : s-r ≠ 0)] using (hh.abs.pow (s-r)).const_mul C
  filter_upwards [ht.eventually_lt_const zero_lt_one,hn] with x hx hn
  have hp : 0 < (T.heightPow) r x := pow_pos (abs_pos.mpr hn) _
  rw [show (T.heightPow) s x = |(T.place x).im|^(s-r)*(T.heightPow) r x by unfold heightPow; rw [← pow_add];congr 1;omega,
    ← mul_assoc]
  exact (mul_lt_mul_of_pos_right hx hp).trans_eq (one_mul _)
omit [Fintype ι] in
theorem height_reserve (hh : Tendsto (Complex.im ∘ T.place) e (𝓝 0))
    (hn : ∀ᶠ x in e,(T.place x).im ≠ 0) (hrs : r < s) (C F : ℝ) :
    ∀ᶠ x in e,F*(T.heightPow) (s+1) x ≤ (T.heightPow) s x ∧ (T.heightPow) (s+1) x + (T.heightPow) s x*C ≤ (T.heightPow) r x := by
  filter_upwards [height_gain hh hn (Nat.lt_succ_self s) F,
    height_gain hh hn (Nat.lt_succ_self s) 1,height_gain hh hn hrs (1+C)] with x hx ht hk
  exact ⟨hx.le,by nlinarith only [ht,hk]⟩
theorem inspected_disc (h : P.Inspected bg (T.sweep bg v ((T.heightPow) s)) i v D y (discs e ((T.heightPow) s))) :
    (∃ H : Site L i ((uncurry (fun x => P.arc L bg i v ((proposed bg T) x)))) (T.place ∘ Prod.fst) (discs e ((T.heightPow) s)),Active H bg (lift y)) ∧
    (P.step v D).Guarded L bg i ((uncurry (fun x => P.arc L bg i v ((proposed bg T) x)))) (T.place ∘ Prod.fst) (discs e ((T.heightPow) s)) ∧
    ∃ C ≥ (0:ℝ),∀ᶠ x in discs e ((T.heightPow) s),‖P.speed L bg i v (((uncurry (fun x => P.arc L bg i v ((proposed bg T) x)))) x)‖ ≤ C := by
  rw [regained_disc (T:=T) v ((T.heightPow) s)]
  exact h
theorem accurate_disc
    (h : ∀ᶠ x in discs e ((T.heightPow) s),P.Accurate bg (T.sweep bg v ((T.heightPow) s)) i r k x) :
    ∀ᶠ x in discs e ((T.heightPow) s),P.Capture L bg (i.val+1)
      (shift v (lowerPoint i ((proposed bg T) x.1)) x.2) ((T.heightPow) r x.1) := by
  filter_upwards [h] with x hx
  exact (joint_shift (T.anchor x.1) (T.place x.1) (T.ord x.1) v x.2).capture hx.1
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.JointScale
section -- module Hilbert16.Flags.JointSearch
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {e : Filter β}
open Implicit
theorem accurate_search (hrs : r < s) (hd : s+1 < d) (hk : k < d)
    (hh : Tendsto (Complex.im ∘ T.place) e (𝓝 0)) (hn : ∀ᶠ x in e,(T.place x).im ≠ 0)
    (hw : P.Inspected bg ((T.sweep bg v ((T.heightPow) s))) i v D y ((discs e ((T.heightPow) s))))
    (hr : ∀ᶠ x in ((discs e ((T.heightPow) s))),P.Accurate bg ((T.sweep bg v ((T.heightPow) s))) i r 0 x)
    {r' : ℕ} (ha : ∀ᶠ x in e,P.Accurate bg T i r' d x)
    (hz : ∀ᶠ x in e,‖(Tree.root (D.centralBranch (i.val+1))) ((P.regained bg T i) x)‖ ≤ (T.heightPow) d x) :
    ∀ᶠ x in e,(P.step v D).Accurate bg T i (s+1) k x := by
  obtain ⟨⟨H,h⟩,⟨hg,⟨S,hS⟩,c,W,hW⟩,C,hC,hv⟩ := inspected_disc hw
  obtain ⟨F,hF⟩ := P.offset_split v D
  let J := DiscEstimate.gradient c⁻¹
  let K := 2*‖J‖
  let V := 1+2*(C+1)*K
  have he (x : β) : (T.heightPow) d x+2*(C+1)*(K*(T.heightPow) d x) = V*(T.heightPow) d x := by dsimp only [V];ring
  have he₁ : ∀ᶠ x in e,2*‖J ((Tree.root (D.centralBranch (i.val+1))) (P.arc L bg i v ((proposed bg T) x) 0))‖ ≤ K*(T.heightPow) d x ∧ K*(T.heightPow) d x ≤ (T.heightPow) s x := by
    filter_upwards [hz,height_gain hh hn (Nat.lt_trans (Nat.lt_succ_self s) hd) K] with x hz ht
    rw [regained_zero]
    refine ⟨?_,ht.le⟩
    dsimp only [K];rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((J.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))) (by norm_num)
  have he₂ : ∀ᶠ x in e,‖(P.arc L bg i v ((proposed bg T) x) 0).2-((proposed bg T) x).2‖ ≤ (T.heightPow) d x ∧
      (T.heightPow) d x+2*(C+1)*(K*(T.heightPow) d x) < (T.heightPow) (s+1) x := by
    filter_upwards [ha,height_gain hh hn hd V] with x ha ht
    rw [regained_zero,he];exact ⟨ha.2,ht⟩
  have hm := capture_radius (a:=(proposed bg T)) (err:=fun x => K*(T.heightPow) d x) (S₁:=(T.heightPow) r) (r₁:=(T.heightPow) (s+1))
    hF (accurate_disc hr) h hg hS (hW.mono fun _ h => h.1) hC hv
    (height_reserve hh hn hrs ‖v‖ ‖F‖) (.of_forall fun _ => pow_nonneg (abs_nonneg _) _) he₁ he₂
  filter_upwards [hm,height_gain hh hn hk V] with x hm ht
  exact ⟨hm.1,hm.2.trans ((he x).le.trans ht.le)⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.JointSearch
section -- module Hilbert16.Flags.JointCombine
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {e : Filter β}
theorem accurate_region (hrs : r < s) (hd : s+1 < d) (hk : k < d)
    (hh : Tendsto (Complex.im ∘ T.place) e (𝓝 0))
    (hw : P.Inspected bg ((T.sweep bg v ((T.heightPow) s))) i v D y ((discs e ((T.heightPow) s))))
    (hr : ∀ᶠ x in ((discs e ((T.heightPow) s))),P.Accurate bg ((T.sweep bg v ((T.heightPow) s))) i r 0 x)
    (hu : P.Inspected bg T i v D y e)
    {r' : ℕ} (ha : ∀ᶠ x in e,P.Accurate bg T i r' d x)
    (hz : ∀ᶠ x in e,‖(Tree.root (D.centralBranch (i.val+1))) ((P.regained bg T i) x)‖ ≤ (T.heightPow) d x) :
    ∀ᶠ x in e,(P.step v D).Accurate bg T i (s+1) k x := by
  let E := {x | (T.place x).im = 0}
  have h₁ : ∀ᶠ x in e ⊓ 𝓟 E,(P.step v D).Accurate bg T i (s+1) k x :=
    accurate_axis (hu.mono inf_le_left) (ha.filter_mono inf_le_left) (hz.filter_mono inf_le_left)
      (eventually_inf_principal.mpr (.of_forall fun _ h => h))
  have h₂ : ∀ᶠ x in e ⊓ 𝓟 Eᶜ,(P.step v D).Accurate bg T i (s+1) k x :=
    accurate_search hrs hd hk (hh.mono_left inf_le_left)
      (eventually_inf_principal.mpr (.of_forall fun _ h => h))
      (hw.mono (discs.mono_base inf_le_left)) (hr.filter_mono (discs.mono_base inf_le_left))
      (ha.filter_mono inf_le_left) (hz.filter_mono inf_le_left)
  filter_upwards [eventually_inf_principal.mp h₁,eventually_inf_principal.mp h₂] with x h₁ h₂
  by_cases he : x ∈ E
  · exact h₁ he
  · exact h₂ he
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.JointCombine
section -- module Hilbert16.Flags.JointDiscs
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {e : Filter β}
open scoped ComplexConjugate
variable [l.NeBot] (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
include hg hs in
theorem Origin.discs_le (h : P.Origin bg y T φ s)
    (hA : 0 ≤ A) (hp : 2 ≤ p) (hps : p ≤ (s:ℝ)) (he : 0 < U) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),discs (T.part A p i δ) ((T.heightPow) s) ≤ (((T.sweep bg v ((T.heightPow) s)))).part A (p+1) i U := by
  obtain ⟨C,hC⟩ := h.seed.recedes
  have hm : ∀ᶠ x in m,(T.heightPow) s x ≤ 1*|(request s (φ x) (T.place x) (T.ord x)).place.im|^(s+3) :=
    .of_forall fun _ => by rw [one_mul];exact le_rfl
  filter_upwards [TestPath.small_parameters (half_pos he)] with δ hδ
  exact h.target.part_discs hC hg hs v hm hA hp (lt_add_one p) hps hδ.1.le (hδ.2.trans_lt (half_lt_self he))
include hg hs in
theorem Restorable.discs {bounds : ℝ → ℝ} (hr : P.Restorable L bg y A (p+1) r bounds)
    (hj : P.Revisits L bg y A (p+1) v D bounds) (hA : 0 ≤ A) (hp : 2 ≤ p) :
    ∃ s > r,∀ {β : Type} {m : Filter β} {B : ℝ} (T : L.TargetFamily m (bounds B) (Y:=ι→ℂ))
      (φ : β → ℂ → ((ι → ℂ))),P.Origin bg y T φ s → ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
        let E := Flags.discs (T.part A p i δ) (T.heightPow s)
        let Z := T.sweep bg v (T.heightPow s)
        P.Inspected bg Z i v D y E ∧ (∀ᶠ x in E,P.Accurate bg Z i r 0 x) := by
  obtain ⟨a,ha,ha'⟩ := hr 0
  obtain ⟨b,hb,hb'⟩ := hj
  obtain ⟨w,hw⟩ := exists_nat_gt p
  let s := a+b+w+r+1
  have hps : p ≤ (s:ℝ) := hw.le.trans (Nat.cast_le.mpr (by omega))
  refine ⟨s,by omega,?_⟩
  intro β m B T φ h i
  have hh := h.disc (C:=1) (r:=T.heightPow s) (.of_forall fun _ => by rw [one_mul];exact le_rfl) v
  have h₁ := ha' _ _ (hh.lower ha (by omega)) i
  have h₂ := hb' _ _ (hh.lower hb (by omega)) i
  obtain ⟨ε,hε,h₁,h₂⟩ := ((TestPath.small_parameters one_pos).and (h₁.and h₂)).exists
  filter_upwards [h.discs_le (i:=i) (v:=v) hg hs hA hp hps hε.1] with δ hδ
  exact ⟨h₂.mono hδ,h₁.filter_mono hδ⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.JointDiscs
section -- module Hilbert16.Flags.JointExtend
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
open scoped ComplexConjugate
variable [l.NeBot] (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
include hg hs
theorem Restorable.extend {bounds : ℝ → ℝ} {r t : ℕ}
    (ha : P.Restorable L bg y A p t bounds) (hr : P.Restorable L bg y A (p+1) r bounds)
    (hj : P.Revisits L bg y A (p+1) v D bounds) (hi : P.Revisits L bg y A p v D bounds)
    (hz : P.Residual L bg y A p v D bounds) (hA : 0 ≤ A) (hp : 2 ≤ p) :
    ∃ s,(P.step v D).Restorable L bg y A p s bounds := by
  obtain ⟨s,hrs,hu⟩ := hr.discs hg hs hj hA hp
  obtain ⟨j,hj,hJ⟩ := hi
  refine ⟨s+1,fun k => ?_⟩
  let b := s+2+k
  obtain ⟨a,ha,hA'⟩ := ha b
  obtain ⟨c,hc,hC⟩ := hz b
  refine ⟨s+a+c+j,by omega,?_⟩
  intro β m B T φ h i
  have hm := h.previous
  filter_upwards [hu T φ (hm.lower (by omega) (by omega)) i,
    hJ T φ (hm.lower hj (by omega)) i,hA' T φ (hm.lower ha (by omega)) i,
    hC T φ (h.lower hc (by omega)) i] with δ hu hj ha hz
  exact accurate_region hrs (by omega : s+1 < b) (by omega : k < b)
    (hm.seed.height.mono_left part_le) hu.1 hu.2 hj ha hz
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.JointExtend
section -- module Hilbert16.Flags.JointLift
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {e : Filter β}
variable {F : (ι→ℂ) →L[ℂ] ℂ}
public def chosen (P : Profile n ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (T : L.TargetFamily m B (Y:=ι→ℂ)) (F : ((ι → ℂ)) →L[ℂ] ℂ) (i : Fin (n+1)) (x : β) :=
  F ((P.regained bg T i x).2-T.ord x)
public def Lifted (P : Profile n ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (T : L.TargetFamily m B (Y:=ι→ℂ)) (v : ((ι → ℂ))) (D : Tree n ((ι → ℂ)) (n+1))
    (F : ((ι → ℂ)) →L[ℂ] ℂ) (i : Fin (n+1)) (s : ℕ) (x : β) :=
  let t := (P.step v D).chosen bg T F i x
  ‖t‖ ≤ T.heightPow s x ∧ P.arc L bg i v (proposed bg T x) t = (P.step v D).regained bg T i x ∧
    pivot L bg (i.val+1) D v (P.restore L bg (i.val+1)) (lowerPoint i (proposed bg T x),t) = 0
theorem lift_at {x : β}
    (hF : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (ha : (P.step v D).Accurate bg T i k d x)
    (hr : ∀ w,‖w‖ ≤ (T.heightPow) s x → P.Capture L bg (i.val+1) (shift v (lowerPoint i ((proposed bg T) x)) w) ((T.heightPow) r x))
    (ht : ‖F‖ * (T.heightPow) d x ≤ (T.heightPow) s x) (hb : (1+‖F‖*‖v‖)*(T.heightPow) d x ≤ (T.heightPow) r x) :
    P.Lifted bg T v D F i s x := by
  let u := lowerPoint i ((proposed bg T) x)
  let b := (((regained (P.step v D) bg T i)) x).2
  have hd : ‖((chosen (P.step v D) bg T F i)) x‖ ≤ ‖F‖ * (T.heightPow) d x :=
    (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left ha.2 (norm_nonneg _))
  have hi := ha.1.here
  have hx : b-(shift v u (((chosen (P.step v D) bg T F i)) x)).2 = b-T.ord x-((chosen (P.step v D) bg T F i)) x • v := by change b - (_+_) = _;rw [sub_add_eq_sub_sub];rfl
  have hp : P.Root L bg (i.val+1) (shift v u (((chosen (P.step v D) bg T F i)) x)) b := by
    constructor
    · rw [hx]
      exact hF _ hi.1
    · exact hi.2.1
  have hc : ‖b-(shift v u (((chosen (P.step v D) bg T F i)) x)).2‖ ≤ (T.heightPow) r x := by
    rw [hx]
    apply (norm_sub_le ..).trans
    rw [norm_smul]
    calc
      _ ≤ (T.heightPow) d x + (‖F‖ * (T.heightPow) d x)*‖v‖ := add_le_add ha.2 (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
      _ = (1+‖F‖*‖v‖)*(T.heightPow) d x := by ring
      _ ≤ _ := hb
  have he := ((hr _ (hd.trans ht)).unique.self_of_nhds _ hc hp).symm
  refine ⟨hd.trans ht,?_,?_⟩
  · rw [arc,he]
    exact L.joint_rebuild ..
  · change (Tree.root (D.centralBranch (i.val+1))) (point L bg u (P.restore L bg (i.val+1) (shift v u (((chosen (P.step v D) bg T F i)) x)))) = 0
    rw [he]
    exact hi.2.2
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.JointLift
section -- module Hilbert16.Flags.JointLifted
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {e : Filter β}
omit [Fintype ι] in
theorem height_take (hh : Tendsto (Complex.im ∘ T.place) e (𝓝 0)) (hrs : r < s) (C : ℝ) :
    ∀ᶠ x in e,C * (T.heightPow) s x ≤ (T.heightPow) r x := by
  let E := {x | (T.place x).im ≠ 0}
  have he : ∀ᶠ x in e ⊓ 𝓟 E,C * (T.heightPow) s x < (T.heightPow) r x :=
    height_gain (hh.mono_left inf_le_left) (eventually_inf_principal.mpr (.of_forall fun _ h => h)) hrs C
  filter_upwards [eventually_inf_principal.mp he] with x hx
  by_cases h : (T.place x).im = 0
  · rw [height_zero h s,height_zero h r,mul_zero]
  · exact (hx h).le
variable {F : (ι→ℂ) →L[ℂ] ℂ}
public structure Move (P : Profile n ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (T : L.TargetFamily m B (Y:=ι→ℂ)) (v : ((ι → ℂ))) (D : Tree n ((ι → ℂ)) (n+1))
    (F : ((ι → ℂ)) →L[ℂ] ℂ) (y : ι→ℝ) (i : Fin (n+1)) (s : ℕ) (e : Filter β) : Prop where
  lifted : ∀ᶠ x in e,P.Lifted bg T v D F i s x
  captured : P.Captured L bg i v (proposed bg T) (discs e (T.heightPow s))
  inspected : P.Inspected bg (T.sweep bg v (T.heightPow s)) i v D y (discs e (T.heightPow s))
theorem Move.of_disc (hF : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (hh : Tendsto (Complex.im ∘ T.place) e (𝓝 0)) (hrd : r < d) (hsd : s < d)
    (ha : ∀ᶠ x in e,(P.step v D).Accurate bg T i k d x)
    (hi : P.Inspected bg ((T.sweep bg v ((T.heightPow) s))) i v D y ((discs e ((T.heightPow) s)))) (hr : ∀ᶠ x in ((discs e ((T.heightPow) s))),P.Accurate bg ((T.sweep bg v ((T.heightPow) s))) i r 0 x) :
    P.Move bg T v D F y i s e := by
  have hc := accurate_disc hr
  refine ⟨?_,hc.mono fun _ h => ⟨_,h⟩,hi⟩
  filter_upwards [ha,discs.every.mp hc,height_take hh hsd ‖F‖,height_take hh hrd (1+‖F‖*‖v‖)]
    with x ha hc hu hv
  exact lift_at hF ha hc hu hv
theorem Move.mono (h : P.Move bg T v D F y i s e) {e' : Filter β} (he : e' ≤ e) :
    P.Move bg T v D F y i s e' :=
  ⟨h.lifted.filter_mono he,h.captured.filter_mono (discs.mono_base he),h.inspected.mono (discs.mono_base he)⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.JointLifted
section -- module Hilbert16.Flags.JointDistance
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {e : Filter β}
variable {F : (ι→ℂ) →L[ℂ] ℂ}
open Implicit
theorem Move.distance (h : P.Move bg T v D F y i s e) :
    ∃ C,0 ≤ C ∧ ∀ᶠ x in e,(Tree.root (D.centralBranch (i.val+1))) (((regained (P.step v D) bg T)) i x) = 0 ∧ ∀ w,‖w‖ ≤ (T.heightPow) s x →
      ‖w - ((chosen (P.step v D) bg T F)) i x‖ + ‖(((fun i x => P.arc L bg i v ((proposed bg T) x))) i x w).2-(((regained (P.step v D) bg T)) i x).2‖ ≤ C * ‖(Tree.root (D.centralBranch (i.val+1))) (((fun i x => P.arc L bg i v ((proposed bg T) x))) i x w)‖ := by
  obtain ⟨⟨H,hH⟩,⟨hg,⟨S,hS⟩,c,W,hW⟩,C,hC,hv⟩ := inspected_disc h.inspected
  let J := DiscEstimate.gradient c⁻¹
  have ht := h.captured.search hH hg hS (hW.mono fun _ h => h.1)
  have hp := h.captured.healthy hH hg
  have hl := h.captured.lipschitz hp hH hg hC hv
  have hr := discs.every.mp (h.captured.pivot_reads hH hS)
  refine ⟨(1+2*(C+1))*(2*‖J‖),by positivity,?_⟩
  filter_upwards [h.lifted,ht,hl,hr] with x hx ht hl hr
  let g := fun w => pivot L bg (i.val+1) D v (P.restore L bg (i.val+1)) (lowerPoint i ((proposed bg T) x),w)
  have hw' (w : ℂ) (hw : ‖w‖ ≤ (T.heightPow) s x) : g w = (Tree.root (D.centralBranch (i.val+1))) (((fun i x => P.arc L bg i v ((proposed bg T) x))) i x w) := (hr w hw).eq_of_nhds
  have he : ((fun i x => P.arc L bg i v ((proposed bg T) x))) i x (((chosen (P.step v D) bg T F)) i x) = ((regained (P.step v D) bg T)) i x := hx.2.1
  have hb : g (((chosen (P.step v D) bg T F)) i x) = 0 := hx.2.2
  constructor
  · rw [← he,← hw' _ hx.1,hb]
  intro w hw
  have ht := ht.1.distance (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hx.1)
  change dist w (((chosen (P.step v D) bg T F)) i x) ≤ ‖J‖/(1-((1/2:NNReal):ℝ))*‖g w-g (((chosen (P.step v D) bg T F)) i x)‖ at ht
  rw [dist_eq_norm,hb,hw' _ hw,sub_zero,show ‖J‖/(1-((1/2:NNReal):ℝ))=2*‖J‖ by norm_num;ring] at ht
  have hu := hl (((chosen (P.step v D) bg T F)) i x) w hx.1 hw
  change ‖(((fun i x => P.arc L bg i v ((proposed bg T) x))) i x w).2-(((fun i x => P.arc L bg i v ((proposed bg T) x))) i x (((chosen (P.step v D) bg T F)) i x)).2‖ ≤ _ at hu
  rw [he] at hu
  calc
    _ ≤ (1+2*(C+1))*‖w-((chosen (P.step v D) bg T F)) i x‖ := by linarith only [hu]
    _ ≤ (1+2*(C+1))*(2*‖J‖*‖(Tree.root (D.centralBranch (i.val+1))) (((fun i x => P.arc L bg i v ((proposed bg T) x))) i x w)‖) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := (mul_assoc ..).symm
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.JointDistance
section -- module Hilbert16.Flags.Variations.Guards
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)}
    {P : Profile n ι} {y : ι→ℝ} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
open Response
variable {A p B : ℝ}
public def Guards (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι→ℂ)) → ℂ) (y : ι→ℝ) (A p : ℝ) (bounds : ℝ → ℝ := id) :=
  ∃ d > 0,∀ {β : Type} {m : Filter β} {B : ℝ} (T : L.TargetFamily m (bounds B) (Y:=ι→ℂ))
    (φ : β → ℂ → ((ι→ℂ))),P.Origin bg y T φ d → ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
      (∃ H : Site L i (P.regained bg T i) T.place (T.part A p i δ),Active H bg (lift y)) ∧
      P.Guarded L bg i (P.regained bg T i) T.place (T.part A p i δ)
theorem Revisits.guards {bounds : ℝ → ℝ} (h : P.Revisits L bg y A p v D bounds) : P.Guards L bg y A p bounds := by
  obtain ⟨d,hd,h⟩ := h
  refine ⟨d,hd,fun T φ hφ i => ?_⟩
  exact (h T φ hφ i).mono fun _ hs => ⟨hs.1,hs.2.1.1⟩
theorem empty_guards {bounds : ℝ → ℝ} [l.NeBot] {M:ℝ} (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
    (hs : ∀ᶠ c in 𝓝 (lift y),∀ j,L.dep j → bg j (star c) = conj (bg j c))
    (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) :
    (Profile.empty : Profile n ι).Guards L bg y A p bounds := by
  refine ⟨1,one_pos,?_⟩
  intro β m B T φ h i
  let P : Profile n ι := .empty
  obtain ⟨C,hC⟩ := h.seed.recedes
  filter_upwards [TestPath.small_parameters one_pos] with δ hδ
  obtain ⟨H,hH⟩ := active_site hg hs hM hA h.target hC hp i hδ
  have he : T.point =ᶠ[T.part A p i δ] P.regained bg T i := by
    filter_upwards [h.target.reach.filter_mono TargetFamily.part_le] with x hx
    rw [hx.point]
    have hh := (Section.empty (L:=L) (bg:=bg) (q:=i.val+1) (u:=lowerPoint i (proposed bg T x))).canonical.eq_of_nhds
    change _ = L.jointPoint bg (T.anchor x) (T.place x,Profile.empty.restore L bg (i.val+1) (lowerPoint i (proposed bg T x)))
    rw [hh];rfl
  exact ⟨⟨_,reindex_active (z:=T.point) (t:=T.place) tendsto_id he .rfl hH⟩,trivial⟩
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Variations.Guards
section -- module Hilbert16.Flags.Variations.Gaps
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)}
    {P : Profile n ι} {y : ι→ℝ} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
variable {A p B : ℝ}
public def Gap (P : Profile n ι) (bg : Fin (n+1) → ((ι→ℂ)) → ℂ)
    (T : L.TargetFamily m B (Y:=ι→ℂ)) (i : Fin (n+1)) (e : Filter β) :=
  ∃ t>0,∃ C,∀ᶠ x in e,
    ‖(P.regained bg T i x).2-(P.regained bg T (prev i) x).2‖ ≤ Real.exp (C-t*height i (P.regained bg T i x))
public def Gaps (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι→ℂ)) → ℂ) (y : ι→ℝ) (A p : ℝ) (bounds : ℝ → ℝ := id) :=
  ∃ d > 0,∀ {β : Type} {m : Filter β} {B : ℝ} (T : L.TargetFamily m (bounds B) (Y:=ι→ℂ))
    (φ : β → ℂ → ((ι→ℂ))),P.Origin bg y T φ d → ∀ i,i ≠ 0 → ∀ᶠ δ in 𝓝[>] (0:ℝ),
      P.Gap bg T i (T.overlap A p i δ)
theorem Gap.mono {T : L.TargetFamily m B (Y:=ι→ℂ)} {e e' : Filter β}
    (h : P.Gap bg T i e) (he : e' ≤ e) : P.Gap bg T i e' := by
  obtain ⟨t,ht,C,hC⟩ := h
  exact ⟨t,ht,C,hC.filter_mono he⟩
theorem empty_gaps {bounds : ℝ → ℝ} : (Profile.empty : Profile n ι).Gaps L bg y A p bounds := by
  refine ⟨1,one_pos,?_⟩
  intro β m B T φ _ i _
  refine .of_forall fun _ => ⟨1,one_pos,0,.of_forall fun x => ?_⟩
  have ht (j) : (Profile.empty.regained bg T j x).2 = T.ord x := by
    exact (Section.empty (L:=L) (bg:=bg) (q:=j.val+1) (u:=lowerPoint j (proposed bg T x))).canonical.eq_of_nhds
  rw [ht,ht,sub_self,norm_zero];exact (Real.exp_pos _).le
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Variations.Gaps
section -- module Hilbert16.Flags.JointGap
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {e : Filter β}
public def PivotGap (P : Profile n ι) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ) (T : L.TargetFamily m B (Y:=ι→ℂ))
    (D : Tree n ((ι → ℂ)) (n+1)) (i : Fin (n+1)) (e : Filter β) :=
  Expansion.Decays e (fun x => height i (P.regained bg T i x))
    (fun x => (D.centralBranch (i.val+1)).root (P.regained bg T i x) -
      (D.centralBranch ((prev i).val+1)).root (P.regained bg T (prev i) x))
public def PivotGaps (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ)
    (y : ι→ℝ) (A p : ℝ) (D : Tree n ((ι → ℂ)) (n+1)) (bounds : ℝ → ℝ := id) :=
  ∃ d > 0,∀ {β : Type} {m : Filter β} {B : ℝ} (T : L.TargetFamily m (bounds B) (Y:=ι→ℂ))
    (φ : β → ℂ → ((ι → ℂ))),P.Origin bg y T φ d → ∀ i,i ≠ 0 → ∀ᶠ δ in 𝓝[>] (0:ℝ),
      P.PivotGap bg T D i (T.overlap A p i δ)
theorem PivotGap.mono {e' : Filter β} (h : P.PivotGap bg T D i e) (he : e' ≤ e) :
    P.PivotGap bg T D i e' := by
  obtain ⟨t,ht,C,hC⟩ := h
  exact ⟨t,ht,C,hC.filter_mono he⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.JointGap
section -- module Hilbert16.Flags.JointJump
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {e : Filter β}
variable {F : (ι→ℂ) →L[ℂ] ℂ}
theorem Move.pick (hi : P.Move bg T v D F y i s e) {b : Fin (n+1)} :
    ∀ᶠ x in e,P.regained bg ((T.sweep bg v ((T.heightPow) s))) b (x,((chosen (P.step v D) bg T F)) i x) = ((fun i x => P.arc L bg i v ((proposed bg T) x))) b x (((chosen (P.step v D) bg T F)) i x) ∧
      P.regained bg ((T.sweep bg v ((T.heightPow) s))) i (x,((chosen (P.step v D) bg T F)) i x) = ((regained (P.step v D) bg T)) i x := by
  have he (b : Fin (n+1)) (x : β) := congrFun (regained_disc (P:=P) (bg:=bg) (T:=T) (i:=b) v ((T.heightPow) s)) (x,((chosen (P.step v D) bg T F)) i x)
  filter_upwards [hi.lifted] with x hx
  exact ⟨(he b x).symm,(he i x).symm.trans hx.2.1⟩
theorem Move.jump (hi : P.Move bg T v D F y i s e) (hj : P.Move bg T v D F y ((prev i)) s e)
    (hp : P.PivotGap bg ((T.sweep bg v ((T.heightPow) s))) D i ((discs e ((T.heightPow) s)))) :
    ∃ t>0,∃ B,∀ᶠ x in e,‖((chosen (P.step v D) bg T F)) i x - ((chosen (P.step v D) bg T F)) ((prev i)) x‖ + ‖(((fun i x => P.arc L bg i v ((proposed bg T) x))) ((prev i)) x (((chosen (P.step v D) bg T F)) i x)).2-(((regained (P.step v D) bg T)) ((prev i)) x).2‖ ≤ Real.exp (B-t*((fun x => height i (((regained (P.step v D) bg T)) i x))) x) := by
  obtain ⟨K,hK,hk⟩ := hj.distance
  obtain ⟨_,_,hz⟩ := hi.distance
  obtain ⟨t,ht,B,hp⟩ := hp
  have hm := discs.select (hi.lifted.mono fun _ h => h.1)
  refine ⟨t,ht,K+B,?_⟩
  filter_upwards [hm.eventually hp,hi.pick (b:=((prev i))),hi.lifted,hk,hz] with x hp he hx hk hz
  change ‖(Tree.root (D.centralBranch (i.val+1))) (P.regained bg ((T.sweep bg v ((T.heightPow) s))) i (x,((chosen (P.step v D) bg T F)) i x))-((fun (i : Fin (n+1)) => Tree.root (D.centralBranch (i.val+1)))) ((prev i)) (P.regained bg ((T.sweep bg v ((T.heightPow) s))) ((prev i)) (x,((chosen (P.step v D) bg T F)) i x))‖ ≤
    Real.exp (B-t*height i (P.regained bg ((T.sweep bg v ((T.heightPow) s))) i (x,((chosen (P.step v D) bg T F)) i x))) at hp
  rw [he.1,he.2,hz.1,zero_sub,norm_neg] at hp
  rw [add_sub_assoc,Real.exp_add]
  refine (hk.2 _ hx.1).trans (mul_le_mul ?_ hp (norm_nonneg _) (Real.exp_pos _).le)
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
theorem Move.gap (hi : P.Move bg T v D F y i s e) (hg : P.Gap bg ((T.sweep bg v ((T.heightPow) s))) i ((discs e ((T.heightPow) s)))) :
    ∃ t>0,∃ B,∀ᶠ x in e,‖(((regained (P.step v D) bg T)) i x).2-(((fun i x => P.arc L bg i v ((proposed bg T) x))) ((prev i)) x (((chosen (P.step v D) bg T F)) i x)).2‖ ≤ Real.exp (B-t*((fun x => height i (((regained (P.step v D) bg T)) i x))) x) := by
  obtain ⟨t,ht,B,hg⟩ := hg
  have hm := discs.select (hi.lifted.mono fun _ h => h.1)
  refine ⟨t,ht,B,?_⟩
  filter_upwards [hm.eventually hg,hi.pick (b:=((prev i)))] with x hg he
  simpa only [he.1,he.2] using hg
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.JointJump
section -- module Hilbert16.Flags.JointMotion
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {e : Filter β}
open scoped ComplexConjugate
variable {F : (ι→ℂ) →L[ℂ] ℂ}
theorem Move.at_root (h : P.Move bg T v D F y i s e) :
    (∃ H : Site L i ((regained (P.step v D) bg T i)) T.place e,Active H bg (lift y)) ∧ (P.step v D).Guarded L bg i ((regained (P.step v D) bg T i)) T.place e := by
  obtain ⟨⟨J,hJ⟩,hg,-⟩ := inspected_disc h.inspected
  let g := fun x => (x,((chosen (P.step v D) bg T F i)) x)
  have ht : Tendsto g e ((discs e ((T.heightPow) s))) := discs.select (h.lifted.mono fun _ h => h.1)
  have hx : ((uncurry (fun x => P.arc L bg i v ((proposed bg T) x)))) ∘ g =ᶠ[e] ((regained (P.step v D) bg T i)) := h.lifted.mono fun _ h => h.2.1
  exact ⟨⟨_,reindex_active ht hx .rfl hJ⟩,Guarded.reindex ht hx .rfl hg⟩
public def Moves (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (y : ι→ℝ) (A p : ℝ) (v : ((ι → ℂ))) (D : Tree n ((ι → ℂ)) (n+1)) (F : ((ι → ℂ)) →L[ℂ] ℂ) (bounds : ℝ → ℝ := id) :=
  ∀ᶠ s : ℕ in atTop,∃ d ≥ s,0 < s ∧
    ∀ {β : Type} {m : Filter β} {B : ℝ} (T : L.TargetFamily m (bounds B) (Y:=ι→ℂ))
      (φ : β → ℂ → ((ι → ℂ))),(P.step v D).Origin bg y T φ d → ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
        P.Move bg T v D F y i s (T.part A p i δ)
theorem Moves.guards {bounds : ℝ → ℝ} (h : P.Moves L bg y A p v D F bounds) : (P.step v D).Guards L bg y A p bounds := by
  obtain ⟨s,d,hd,hs,h⟩ := h.exists
  exact ⟨d,hs.trans_le hd,fun T φ hφ i => (h T φ hφ i).mono fun _ h => h.at_root⟩
theorem Restorable.moves {bounds : ℝ → ℝ} [l.NeBot] (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
    (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
    (hF : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (ha : (P.step v D).Restorable L bg y A p k bounds) (hr : P.Restorable L bg y A (p+1) r bounds)
    (hj : P.Revisits L bg y A (p+1) v D bounds) (hA : 0 ≤ A) (hp : 2 ≤ p) :
    P.Moves L bg y A p v D F bounds := by
  obtain ⟨a,ha',hA'⟩ := hr 0
  obtain ⟨b,hb',hB'⟩ := hj
  obtain ⟨w,hw⟩ := exists_nat_gt p
  filter_upwards [eventually_ge_atTop (a+b+w+r+1)] with s h₀
  have hps : p ≤ (s:ℝ) := hw.le.trans (Nat.cast_le.mpr (by omega))
  obtain ⟨d,hd,hd'⟩ := ha (s+1)
  refine ⟨d+s,by omega,by omega,?_⟩
  intro β m B T φ h i
  have ht := h.previous.lower (by omega : 0<s) (by omega)
  have hh := ht.disc (C:=1) (r:=T.heightPow s) (.of_forall fun _ => by rw [one_mul];exact le_rfl) v
  have h₁ := hA' _ _ (hh.lower ha' (by omega)) i
  have h₂ := hB' _ _ (hh.lower hb' (by omega)) i
  obtain ⟨ε,hε,h₁,h₂⟩ := ((TestPath.small_parameters one_pos).and (h₁.and h₂)).exists
  filter_upwards [ht.discs_le (i:=i) (v:=v) hg hs hA hp hps hε.1,hd' T φ (h.lower hd (by omega)) i] with δ hδ ha
  exact Move.of_disc hF (ht.seed.height.mono_left part_le) (by omega : r < s+1) (by omega : s < s+1)
    ha (h₂.mono hδ) (h₁.filter_mono hδ)
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.JointMotion
section -- module Hilbert16.Flags.JointDefect
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {e : Filter β}
variable {F : (ι→ℂ) →L[ℂ] ℂ}
theorem Move.base (hi : P.Move bg T v D F y i s e) : Tendsto (fun x => (((regained (P.step v D) bg T)) i x).2) e (𝓝 (lift y)) := by
  obtain ⟨_,hh⟩ := hi.at_root.1
  exact hh.base
theorem Move.pair (hi : P.Move bg T v D F y i s e) (hj : P.Move bg T v D F y ((prev i)) s e)
    (hp : P.PivotGap bg ((T.sweep bg v ((T.heightPow) s))) D i ((discs e ((T.heightPow) s)))) (hg : P.Gap bg ((T.sweep bg v ((T.heightPow) s))) i ((discs e ((T.heightPow) s)))) :
    (P.step v D).Gap bg T i e := by
  obtain ⟨t,ht,a,ha⟩ := hi.jump hj hp
  obtain ⟨u,hu,b,hb⟩ := hi.gap hg
  let K := max 0 (max a b)
  have hK : 0 ≤ K := le_max_left ..
  have haK : a ≤ K := (le_max_left a b).trans (le_max_right ..)
  have hbK : b ≤ K := (le_max_right a b).trans (le_max_right ..)
  have ht' := lt_min ht hu
  have hc := (hi.base.sub hj.base).norm.eventually_le_const (by simp : ‖lift y-lift y‖ < (1:ℝ))
  refine ⟨min t u,ht',1+K,?_⟩
  filter_upwards [ha,hb,hc] with x ha hb hc
  change ‖(((regained (P.step v D) bg T)) i x).2-(((regained (P.step v D) bg T)) ((prev i)) x).2‖ ≤ Real.exp (1+K-min t u*((fun x => height i (((regained (P.step v D) bg T)) i x))) x)
  by_cases hv : 0 ≤ ((fun x => height i (((regained (P.step v D) bg T)) i x))) x
  · have ht₁ := Real.exp_le_exp.mpr (sub_le_sub haK (mul_le_mul_of_nonneg_right (min_le_left t u) hv))
    have ht₂ := Real.exp_le_exp.mpr (sub_le_sub hbK (mul_le_mul_of_nonneg_right (min_le_right t u) hv))
    have he := dist_triangle (((regained (P.step v D) bg T)) i x).2 (((fun i x => P.arc L bg i v ((proposed bg T) x))) ((prev i)) x (((chosen (P.step v D) bg T F)) i x)).2 (((regained (P.step v D) bg T)) ((prev i)) x).2
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at he
    rw [add_sub_assoc,Real.exp_add]
    have hd := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1) (Real.exp_pos (K-min t u*((fun x => height i (((regained (P.step v D) bg T)) i x))) x)).le
    linarith only [he,ha,hb,ht₁,ht₂,hd,norm_nonneg (((chosen (P.step v D) bg T F)) i x - ((chosen (P.step v D) bg T F)) ((prev i)) x)]
  · exact hc.trans (Real.one_le_exp_iff.mpr
      (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ht'.le (le_of_not_ge hv)).trans (by linarith))))
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.JointDefect
section -- module Hilbert16.Flags.JointGaps
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {e : Filter β}
variable {F : (ι→ℂ) →L[ℂ] ℂ}
open scoped ComplexConjugate
variable [l.NeBot] (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
    (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
include hg hs
theorem Origin.overlap_discs (h : P.Origin bg y T φ s)
    (hA : 0 ≤ A) (hp : 2 ≤ p) (hps : p ≤ (s:ℝ)) (he : 0 < U) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),discs (T.overlap A p i δ) ((T.heightPow) s) ≤ (((T.sweep bg v ((T.heightPow) s)))).overlap A (p+1) i U := by
  have ht (i : Fin (n+1)) := h.discs_le (i:=i) (v:=v) hg hs hA hp hps he
  filter_upwards [ht i,ht (prev i)] with δ h₁ h₂
  exact le_inf ((discs.mono_base inf_le_left).trans h₁) ((discs.mono_base inf_le_right).trans h₂)
theorem Gaps.extend {bounds : ℝ → ℝ} (ha : P.Moves L bg y A p v D F bounds) (hr : P.Gaps L bg y A (p+1) bounds)
    (hj : P.PivotGaps L bg y A (p+1) D bounds) (hA : 0 ≤ A) (hp : 2 ≤ p) :
    (P.step v D).Gaps L bg y A p bounds := by
  obtain ⟨a,ha',hA'⟩ := hr
  obtain ⟨b,hb',hB'⟩ := hj
  obtain ⟨w,hw⟩ := exists_nat_gt p
  obtain ⟨s,h₀,d,hd,hs',hD⟩ := ((eventually_ge_atTop (a+b+w)).and ha).exists
  have hps : p ≤ (s:ℝ) := hw.le.trans (Nat.cast_le.mpr (by omega))
  refine ⟨d,hs'.trans_le hd,?_⟩
  intro β m B T φ h i hi
  have ht := h.previous.lower hs' hd
  have hh := ht.disc (C:=1) (r:=T.heightPow s) (.of_forall fun _ => by rw [one_mul];exact le_rfl) v
  have h₁ := hA' _ _ (hh.lower ha' (by omega)) i hi
  have h₂ := hB' _ _ (hh.lower hb' (by omega)) i hi
  obtain ⟨ε,hε,h₁,h₂⟩ := ((TestPath.small_parameters one_pos).and (h₁.and h₂)).exists
  filter_upwards [ht.overlap_discs (i:=i) (v:=v) hg hs hA hp hps hε.1,hD T φ h i,hD T φ h (prev i)]
    with δ hδ hi hj
  exact (hi.mono inf_le_left).pair (hj.mono inf_le_right) (h₂.mono hδ) (h₁.mono hδ)
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.JointGaps
section -- module Hilbert16.Flags.Intrinsic.MirrorSeries
noncomputable section
open Function Set Filter Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Complexify
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [StarAddMonoid V]
  [StarModule ℂ V] [NormedStarGroup V] {k : ℕ}
omit [NormedSpace ℂ V] [StarModule ℂ V] [NormedStarGroup V] in
private lemma update_star [DecidableEq (Fin k)] (u : Fin k → V) (i : Fin k) (x : V) :
    star ∘ update u i x = update (star ∘ u) i (star x) := by
  funext j
  by_cases h : j=i
  · subst j; simp
  simp [Function.update_of_ne h]
public def conjugateTerms (H : ContinuousMultilinearMap ℂ (fun _ : Fin k => V) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => V) ℂ where
  toFun u := star (H (star ∘ u))
  map_update_add' u i x y := by
    simp only [update_star,star_add,H.map_update_add]
  map_update_smul' u i c x := by
    simp only [update_star,star_smul,H.map_update_smul,star_star]
  cont := by
    change Continuous fun u : Fin k → V => star (H (star ∘ u))
    exact continuous_star.comp (H.cont.comp (continuous_pi fun j => continuous_star.comp (continuous_apply j)))
lemma norm_conjugateTerms (H : ContinuousMultilinearMap ℂ (fun _ : Fin k => V) ℂ) :
    ‖conjugateTerms H‖ ≤ ‖H‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg H) fun u => ?_
  change ‖star (H (star ∘ u))‖ ≤ _
  simpa only [comp_apply,norm_star] using H.le_opNorm (star ∘ u)
theorem analytic_star {f : V → ℂ} {x : V} (hf : AnalyticAt ℂ f (star x)) :
    AnalyticAt ℂ (star ∘ f ∘ star) x := by
  obtain ⟨P,hP⟩ := hf
  let Q : FormalMultilinearSeries ℂ V ℂ := fun k => conjugateTerms (P k)
  obtain ⟨r,hr,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hP.radius_pos
  obtain ⟨C,_,hC⟩ := P.norm_mul_pow_le_of_lt_radius ht
  have hr : 0 < Q.radius := hr.trans_le (Q.le_radius_of_bound C fun k =>
    (mul_le_mul_of_nonneg_right (norm_conjugateTerms (P k)) (by positivity)).trans (hC k))
  have hQ := (Q.hasFPowerSeriesOnBall hr).hasFPowerSeriesAt
  have ha : AnalyticAt ℂ (fun y => Q.sum (y-x)) x :=
    hQ.analyticAt.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self _)
  refine ha.congr ?_
  have hx : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by simpa using (tendsto_id (x:=𝓝 x)).sub_const x
  filter_upwards [(continuous_star.tendsto x).eventually hP.eventually_hasSum_sub,hx.eventually hQ.eventually_hasSum] with y hp hq
  rw [zero_add] at hq
  apply hq.unique
  change HasSum (fun k => star (P k (fun _ => star (y-x)))) (star (f (star y)))
  rw [star_sub]
  exact hp.mapL Complex.conjCLE.toContinuousLinearMap
end Hilbert16.Flags.Complexify
end
end -- module Hilbert16.Flags.Intrinsic.MirrorSeries
section -- module Hilbert16.Flags.ContactBound
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
namespace Deck
variable {φ ψ ξ : ℂ → ι → ℂ} {z : ℂ} {a : ℝ} {d k : ℕ}
variable {K r : ℝ}
theorem predict_bound (hp : 0 < r) (hu : r ≤ 1) (hK : 0 ≤ K)
    (h : ∀ w ∈ Metric.closedBall (z.re:ℂ) r,AnalyticAt ℂ φ w ∧ ‖φ w‖ ≤ K)
    (hr : ∀ᶠ t : ℝ in 𝓝 z.re,lift (retract (φ t)) = φ t)
    (hi : |z.im| ≤ r) (d : ℕ) : ‖φ z-predict d φ z‖ ≤ (DiscEstimate.cost r)^(d+3)*K*|z.im|^(d+3) := by
  let Q := request d φ z (φ z)
  have ha := (h _ (Metric.mem_closedBall_self hp.le)).1
  have hc := Q.close_bounds (φ:=φ) hp hu hK hr.self_of_nhds.symm (fun j => (living_jet ha hr _).symm) rfl h hi
  change ‖φ z-(ask d φ z).taylor‖ ≤ _ at hc
  rwa [ask_exact _ _ _ ha hr] at hc
theorem SeamJets.seeded {κ : Type} {e : Filter κ} {g : β→ℂ→ι→ℂ} {u : κ→β} {q : κ→ℂ}
    (h : SeamJets m B y g) (hu : Tendsto (fun x => (u x,q x)) e (late m B)) (d : ℕ) :
    Seeded e y d (g ∘ u) q (fun x => predict d (g (u x)) (q x)) := by
  refine ⟨hu.eventually h.regular,h.limit.comp hu,fun k hk _ => (h.jets k hk).comp hu,late.height.comp hu,0,?_⟩
  exact .of_forall fun _ => by simp
theorem SeamJets.exact_seed {κ : Type} {e : Filter κ} {g : β→ℂ→ι→ℂ}
    {u : κ→β} {q : κ→ℂ} {a : κ→ℂ→ι→ℂ}
    (h : SeamJets m B y g) (hu : Tendsto (fun x => (u x,q x)) e (late m B))
    (hp : 0 < r) (hr : r ≤ 1) (hk : 0 ≤ K)
    (ha : ∀ᶠ x in e,∀ w ∈ Metric.closedBall ((q x).re:ℂ) r,AnalyticAt ℂ (a x) w ∧ ‖a x w‖ ≤ K)
    (hg : ∀ᶠ x in e,∀ᶠ t : ℝ in 𝓝 (q x).re,lift (retract (a x t)) = a x t)
    (d : ℕ) : Seeded e y d (g ∘ u) q (fun x => predictFrom d (g (u x)) (a x) (q x)) := by
  apply (h.seeded hu d).move (C:=(DiscEstimate.cost r)^(d+3)*K)
  have ht := (late.height.comp hu).abs
  rw [abs_zero] at ht
  filter_upwards [ha,hg,ht.eventually_le_const hp] with x ha hg ht
  rw [show predictFrom d (g (u x)) (a x) (q x)-predict d (g (u x)) (q x) =
    a x (q x)-predict d (a x) (q x) by unfold predictFrom;abel]
  exact predict_bound hp hr hk ha hg ht d
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ContactBound
section -- module Hilbert16.Flags.Variations.Defect
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Response
open Implicit Layout Transfer Complex CauchyGreen
variable {κ : Type} {l : Filter κ} {M : Masks l} {t : κ → ℂ} {F G : κ → ℂ → ℂ}
public def barColumn : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (2:ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ ℂ (1:ℂ) + Complex.I • ContinuousLinearMap.apply ℝ ℂ Complex.I)
lemma barColumn_eq (f : ℂ → ℂ) (z : ℂ) : barColumn (fderiv ℝ f z) = dbar f z := by
  change (2:ℂ)⁻¹ * (_+_) = _
  rw [dbar,div_eq_mul_inv,mul_comm];rfl
theorem Masks.Formula.bar (h : M.Formula t F G) (N : ℕ) : M.Pair N t (dbar ∘ F) 0 := by
  apply ((h.pair (N+1)).deriv.linear barColumn).cong
  · exact .of_forall fun i => .of_forall fun z => barColumn_eq _ _
  filter_upwards [h.hol] with x hx
  filter_upwards [hx.eventually_analyticAt] with z hz
  exact (barColumn_eq _ _).trans (dbar_eq_zero hz.differentiableAt)
theorem Masks.Live.defect (h : M.Live t F) (N : ℕ) :
    ∃ r > 0,∀ᶠ a in l,M.Damped a r (defectSize N (F a) (t a)) := by
  obtain ⟨_,_,r,hr,h⟩ := M.pair_iff.mp (h.choose_spec.bar N)
  rw [sub_zero] at h
  exact ⟨r,hr,h⟩
variable {α ι : Type} [Fintype ι] {m : Filter α} {f : Frame α} {n : ℕ}
    {L : Layout f m n} {i : Fin (n+1)} {z : κ → Point n (ι → ℂ)} {H : Site L i z t l}
    {g : κ → ℂ → ι → ℂ}
theorem Masks.Live.component (h : M.Live t g) (j : ι) : M.Live t (fun x s => g x s j) := by
  let T : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have ht : ExpBound l M.V (T ∘ Reexpansion.read g t) :=
    h.bound.of_le (.of_forall fun x => norm_le_pi_norm (g x (t x)) j)
  exact (Masks.Live.linear T ht).comp h
theorem Site.defects (H : Site L i z t l) (h : H.masks.Live t g) (j : ι) (N : ℕ) :
    ∃ r > 0,∀ᶠ a in l,L.JetDamped i (z a) r (defectSize N (fun s => g a s j) (t a)) := by
  obtain ⟨r,hr,h⟩ := (h.component j).defect N
  exact ⟨r,hr,h.mono fun _ hx => (H.damped ..).mp hx⟩
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.Variations.Defect
section -- module Hilbert16.Flags.Variations.RayInput
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Response
variable {α κ ι : Type} [Fintype ι] {l : Filter α} {m : Filter κ} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i : Fin (n+1)}
    {P : Profile n ι} {a : κ → α} {t : κ → ℂ} {z : κ → Point n (ι → ℂ)}
    {g seed : κ → ℂ → ι → ℂ} {H : Site L i z t m} {y : ι → ℂ}
public def rayInput (L : Layout f l n) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ) (i : Fin (n+1))
    (a : α) (h : ℂ → ((ι → ℂ))) (t : ℂ) := lowerPoint i (L.jointPoint bg a (t,h t))
public def rayRow (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ)
    (i : Fin (n+1)) (a : α) (h : ℂ → ((ι → ℂ))) := P.restore L bg (i.val+1) ∘ rayInput L bg i a h
public def pilot (g : κ → ℂ → ((ι → ℂ))) (z : κ → (Point n (ι → ℂ))) (t : κ → ℂ) (r : κ) (u : ℂ) :=
  g r u + ((z r).2 - g r (t r))
omit [Fintype ι] in
lemma pilot_value (r : κ) : pilot g z t r (t r) = (z r).2 := add_sub_cancel _ _
public structure RayPilot (H : Site L i z t m) (a : κ → α) (g : κ → ℂ → ((ι → ℂ))) : Prop where
  free : ∀ᶠ r in m,∀ j ≤ i,¬L.dep j → AnalyticAt ℂ (L.path (a r) (fun _ _ => 0) j) (t r)
  scales : ∀ j ≤ i,¬L.dep j → ∀ N,ExpJets m H.masks.V N
    (fun r => Complex.exp ∘ L.path (a r) (fun _ _ => 0) j) t
  hol : ∀ᶠ r in m,AnalyticAt ℂ (g r) (t r)
  ordinary : ∀ N,ExpJets m H.masks.V N g t
variable (hg : RayPilot H a g) (h : Active H bg y)
include hg h
theorem RayPilot.growth (N : ℕ) : ExpJets m ((H.masks)).V N (pilot g z t) t := by
  have ht : ExpBound m ((H.masks)).V (fun r => -g r (t r)) :=
    ((hg.ordinary 0).size 0 le_rfl).of_le (.of_forall fun r => by rw [norm_neg,norm_iteratedFDeriv_zero])
  have hz : ExpBound m ((H.masks)).V (fun r => (z r).2) := ExpBound.bounded ((H.masks)).large
    (h.base.norm.eventually_le_const (lt_add_one _))
  have hc := hz.add ht ((H.masks)).large
  simp only [← sub_eq_add_neg] at hc
  exact (hg.ordinary N).add (ExpJets.const _ hc) ((H.masks)).large
theorem RayPilot.live (hz : ∀ᶠ r in m,z r = L.jointPoint bg (a r) (t r,(z r).2)) :
    ((H.masks)).Live t (fun r => rayInput L bg i (a r) (pilot g z t r)) := by
  have he : ∀ᶠ r in m,((fun r u => L.jointPoint bg (a r) (u,pilot g z t r u))) r (t r) = z r := hz.mono fun r hv => by
    dsimp only;rw [pilot_value];exact hv.symm
  have hb : Tendsto (fun r => (((fun r u => L.jointPoint bg (a r) (u,pilot g z t r u))) r (t r)).2) m (𝓝 y) :=
    h.base.congr' (he.mono fun _ hh => congrArg Prod.snd hh.symm)
  have hs (j) (hj : j ≤ i) : ExpBound m ((H.masks)).V (fun r => (((fun r u => L.jointPoint bg (a r) (u,pilot g z t r u))) r (t r)).1 j) :=
    (h.scales _ hj).of_le (he.mono fun r hh => by rw [hh])
  refine ⟨_,.pure (fun k => ?_) ?_⟩
  · refine L.balanced_jets (q:=(fun r u => L.jointPoint bg (a r) (u,pilot g z t r u))) (x:=t) ((H.masks)).large
      (.of_forall fun _ => .of_forall fun _ => L.joint_balanced bg _ _) hb
      (fun j hj => (h.analytic j hj).restrictScalars.contDiffAt) (hg.growth h k) hs ?_
    intro j hj hd
    apply (hg.scales j hj hd k).congr
    exact .of_forall fun r => .of_forall fun u => by
      simp only [jointPoint,L.jointPath_free hd (fun _ _ => 0),comp_apply]
  filter_upwards [hg.free,hg.hol,h.late] with r hf hh ha
  have hp : AnalyticAt ℂ (pilot g z t r) (t r) := hh.add analyticAt_const
  exact (L.joint_lower bg ha hf).comp_of_eq (analyticAt_id.prod hp) (Prod.ext rfl (pilot_value ..))
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Variations.RayInput
section -- module Hilbert16.Flags.Variations.RayRow
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Response
variable {α κ ι : Type} [Fintype ι] {l : Filter α} {m : Filter κ} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i : Fin (n+1)}
    {P : Profile n ι} {a : κ → α} {t : κ → ℂ} {z : κ → Point n (ι → ℂ)}
    {g seed : κ → ℂ → ι → ℂ} {H : Site L i z t m} {y : ι → ℂ}
public def raySite (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ) (i : Fin (n+1))
    (a : α) (seed : ℂ → ((ι → ℂ))) (t : ℂ) := L.jointPoint bg a (t,P.rayRow L bg i a seed t)
public structure SolvedRay (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ)
    (i : Fin (n+1)) (m : Filter κ) (a : κ → α) (t : κ → ℂ)
    (seed g : κ → ℂ → ((ι → ℂ))) (z : κ → (Point n (ι → ℂ))) : Prop where
  value : ∀ᶠ r in m,z r = P.raySite L bg i (a r) (seed r) (t r)
  captured : ∀ᶠ r in m,∃ s,P.Capture L bg (i.val+1) (rayInput L bg i (a r) (seed r) (t r)) s
  source : ∀ᶠ r in m,ContinuousAt (rayInput L bg i (a r) (seed r)) (t r)
  offset : ∀ᶠ r in m,∀ᶠ u in 𝓝 (t r),seed r u - g r u ∈ P.offsets
theorem SolvedRay.live (hr : P.SolvedRay L bg i m a t seed g z)
    (hp : P.Healthy bg H) (h : Active H bg y) (hg : RayPilot H a g) :
    ((H.masks)).Live t (fun r => P.rayRow L bg i (a r) (seed r)) := by
  have hz : ∀ᶠ r in m,z r = L.jointPoint bg (a r) (t r,(z r).2) :=
    hr.value.mono fun r h => by rw [h];rfl
  have hd := hg.live h hz
  have he : lowerPoint i ∘ z =ᶠ[m] Reexpansion.read ((fun r => rayInput L bg i (a r) (pilot g z t r))) t := by
    filter_upwards [hz] with r hr
    change lowerPoint i (z r) = lowerPoint i (L.jointPoint bg (a r) (t r,pilot g z t r (t r)))
    rw [pilot_value,← hr]
  apply ((hp.live.shift he).comp hd).congr
  filter_upwards [hr.value,hr.captured,hr.source,hr.offset,hp.localRoot,he,(hd.exp 0).regular]
    with r hv hh hc ho hf he hd
  obtain ⟨b,hb⟩ := hh
  have hr : (P.restore L bg (i.val+1)) (((fun r => rayInput L bg i (a r) (seed r))) r (t r)) = (z r).2 := by rw [hv];rfl
  have hy : (z r).2 - g r (t r) ∈ P.offsets := by
    have ht : (z r).2 - seed r (t r) ∈ P.offsets := by rw [← hr];exact hb.here.1
    simpa only [sub_add_sub_cancel] using offset_add ht ho.self_of_nhds
  have h₁ : Tendsto (((fun r => rayInput L bg i (a r) (pilot g z t r))) r) (𝓝 (t r)) (𝓝 (lowerPoint i (z r))) := by
    change lowerPoint i (z r) = ((fun r => rayInput L bg i (a r) (pilot g z t r))) r (t r) at he
    rw [he];exact hd.continuousAt.tendsto
  rw [← hr] at hf
  apply EventuallyEq.symm
  apply hb.relocate hf hc.tendsto h₁
  filter_upwards [ho] with u hu
  constructor
  · intro j hj
    simp only [rayInput,lowerPoint,jointPoint,L.jointPath_free hj (fun _ _ => 0),comp_apply]
  change g r u + ((z r).2-g r (t r)) - seed r u ∈ P.offsets
  rw [show g r u + ((z r).2-g r (t r)) - seed r u = ((z r).2-g r (t r))-(seed r u-g r u) by abel]
  exact offset_sub hy hu
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Variations.RayRow
section -- module Hilbert16.Flags.Variations.RayGuard
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Response
variable {α κ ι : Type} [Fintype ι] {l : Filter α} {m : Filter κ} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i : Fin (n+1)}
    {P : Profile n ι} {a : κ → α} {t : κ → ℂ} {z : κ → Point n (ι → ℂ)}
    {g seed : κ → ℂ → ι → ℂ} {H : Site L i z t m} {y : ι → ℂ}
theorem SolvedRay.solves (hr : P.SolvedRay L bg i m a t seed g z)
    (hg : P.Guarded L bg i z t m) : ∀ᶠ r in m,P.solves (i.val+1) (z r) := by
  filter_upwards [hr.value,hr.captured,hg.agree] with r hv hh he
  obtain ⟨_,hh⟩ := hh
  let u := L.jointPoint bg (a r) (t r,seed r (t r))
  let c := P.rayRow L bg i (a r) (seed r) (t r)
  have hw : point L bg u c = z r := by rw [hv,point,L.joint_rebuild];rfl
  have h₁ := (lower_point L bg u c i).trans (congrArg (lowerPoint i) hw)
  have h₂ : L.Balanced bg (z r) := by rw [hv];exact L.joint_balanced _ _ _
  exact (he.self_of_nhds _ _ (L.rebuild_balanced bg ((lowerPoint i u).1,c)) h₂ h₁ rfl).mp hh.here.2
theorem SolvedRay.guarded (hr : P.SolvedRay L bg i m a t seed g z)
    (hp : P.Guarded L bg i z t m) (h : Active H bg y) (hg : RayPilot H a g) :
    H.masks.Live t (fun r => P.rayRow L bg i (a r) (seed r)) :=
  hr.live (hp.healthy h (hr.solves hp)) h hg
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Variations.RayGuard
section -- module Hilbert16.Flags.Variations.Restored
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
variable {φ ψ : β → ℂ → ι → ℂ} {P : Profile n ι} {k : ℕ}
open Profile Response Metric
public def restored (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι→ℂ)) → ℂ)
    (a : β → α) (ha : Tendsto a m l) (d k : ℕ) (φ ψ : β → ℂ → ((ι→ℂ))) : L.Deck m ι :=
  ⟨a,ha,fun x => predict d (φ x),fun i x => P.rayRow L bg i (a x) (predictFrom k (φ x) (ψ x))⟩
public structure PilotTrace (P : Profile n ι) (m : Filter β) (B : ℝ) (φ ψ : β → ℂ → ((ι→ℂ))) : Prop where
  disc : ∃ r ∈ Ioc (0:ℝ) 1,∃ K ≥ 0,∀ᶠ x in late m B,
    ∀ z ∈ closedBall (x.2.re:ℂ) r,AnalyticAt ℂ (ψ x.1) z ∧ ‖ψ x.1 z‖ ≤ K
  real : ∀ᶠ x in late m B,∀ᶠ t:ℝ in 𝓝 x.2.re,lift (retract (ψ x.1 t)) = ψ x.1 t
  offset : ∀ᶠ x in late m B,∀ᶠ t:ℝ in 𝓝 x.2.re,φ x.1 t-ψ x.1 t ∈ P.offsets
lemma predict_analytic {φ : ℂ→((ι→ℂ))} {z : ℂ} (ha : AnalyticAt ℂ φ z.re) (k : ℕ) :
    AnalyticAt ℝ (predict k φ) z :=
  AnalyticAt.pi fun j => Vertical.analytic _ _ _ (traceAxis.analytic j ha)
namespace PilotTrace
variable (h : PilotTrace P m B φ ψ)
include h
theorem center : ∀ᶠ x in (late m B),AnalyticAt ℂ (ψ x.1) x.2.re := by
  obtain ⟨r,hr,_,_,hu⟩ := h.disc
  exact hu.mono fun _ hx => (hx _ (mem_closedBall_self hr.1.le)).1
theorem neighborhood : ∃ r > 0,∃ K,∀ᶠ x in (late m B),
    ∀ z ∈ closedBall x.2 r,AnalyticAt ℂ (ψ x.1) z ∧ ‖ψ x.1 z‖ ≤ K := by
  obtain ⟨r,hr,K,_,hu⟩ := h.disc
  have ht := (late.height (m:=m) (B:=B)).abs
  rw [abs_zero] at ht
  refine ⟨r/2,half_pos hr.1,K,?_⟩
  filter_upwards [hu,ht.eventually_le_const (half_pos hr.1)] with x hu ht z hz
  apply hu
  have he : dist x.2 (x.2.re:ℂ) = |x.2.im| := by
    rw [dist_eq_norm,show x.2-(x.2.re:ℂ)=(x.2.im:ℂ)*I by rw [sub_eq_iff_eq_add,add_comm,re_add_im],
      norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
  refine (dist_triangle z x.2 (x.2.re:ℂ)).trans ?_
  rw [he]
  exact (add_le_add hz ht).trans_eq (add_halves _)
theorem regular (hf : SeamJets m B y φ) (k : ℕ) :
    ∀ᶠ x in (late m B),AnalyticAt ℝ (predictFrom k (φ x.1) (ψ x.1)) x.2 := by
  obtain ⟨r,hr,_,hu⟩ := h.neighborhood
  filter_upwards [hu,h.center,hf.regular] with x hu hc hf
  exact (hu _ (mem_closedBall_self hr.le)).1.restrictScalars.add
    ((predict_analytic hf.1 k).sub (predict_analytic hc k))
end PilotTrace
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Variations.Restored
section -- module Hilbert16.Flags.Variations.TraceInput
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
variable {φ ψ : β → ℂ → ι → ℂ} {P : Profile n ι} {k : ℕ} {a : β → α} {ha : Tendsto a m l}
open Profile Response Metric
theorem PilotTrace.seeded (h : PilotTrace P m B φ ψ) (hf : SeamJets m B y φ) (hk : d ≤ k) :
    Seeded (late m B) y d (φ ∘ Prod.fst) Prod.snd (uncurry (fun x => predictFrom k (φ x) (ψ x))) := by
  obtain ⟨r,hr,K,hK,hu⟩ := h.disc
  exact (hf.exact_seed (u:=Prod.fst) (q:=Prod.snd) (a:=ψ ∘ Prod.fst) tendsto_id hr.1 hr.2 hK hu h.real k).lower hk
theorem PilotTrace.within (h : PilotTrace P m B φ ψ) (hf : SeamJets m B y φ) (k : ℕ) :
    ∀ᶠ x in (late m B),∀ᶠ z in 𝓝 x.2,predictFrom k (φ x.1) (ψ x.1) z - ψ x.1 z ∈ P.offsets := by
  filter_upwards [hf.regular,h.center,h.offset] with x hf hg hh
  have hu : ContinuousAt (ofReal ∘ re) x.2 := continuous_ofReal.continuousAt.comp continuous_re.continuousAt
  filter_upwards [hu.eventually hf.1.eventually_analyticAt,hu.eventually hg.eventually_analyticAt,
    continuous_re.continuousAt.eventually hh.eventually_nhds] with z hf hg hh
  exact predictFrom_offset hf hg hh k
public structure AtTarget (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι→ℂ)) → ℂ)
    (a : β → α) (ha : Tendsto a m l) (d k : ℕ) (φ ψ : β → ℂ → ((ι→ℂ))) (B A p : ℝ)
    (i : Fin (n+1)) (δ : ℝ) : Prop where
  captured : ∀ᶠ x in (restored P L bg a ha d k φ ψ).active bg B i A p δ,
    ∃ s,P.Capture L bg (i.val+1) (rayInput L bg i (a x.1) (predictFrom k (φ x.1) (ψ x.1)) x.2) s
  near : ∃ C,∀ᶠ x in (restored P L bg a ha d k φ ψ).active bg B i A p δ,
    ‖(restored P L bg a ha d k φ ψ).row i x.1 x.2-predictFrom k (φ x.1) (ψ x.1) x.2‖ ≤ C*|x.2.im|^(d+3)
  guarded : P.Guarded L bg i ((restored P L bg a ha d k φ ψ).raw bg i) Prod.snd
    ((restored P L bg a ha d k φ ψ).active bg B i A p δ)
public structure Restoring (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι→ℂ)) → ℂ)
    (a : β → α) (ha : Tendsto a m l) (d k : ℕ) (φ ψ : β → ℂ → ((ι→ℂ))) (B A p : ℝ) (y : ι → ℝ) : Prop where
  seam : SeamJets m B y φ
  pilot : PilotTrace P m B φ ψ
  rows : ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),AtTarget P L bg a ha d k φ ψ B A p i δ
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Variations.TraceInput
section -- module Hilbert16.Flags.Variations.MirrorPilot
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
variable {φ ψ : β → ℂ → ι → ℂ} {P : Profile n ι} {k : ℕ} {a : β → α} {ha : Tendsto a m l}
open Profile Response Metric
open scoped ComplexConjugate
lemma reflect_disc {g : ℂ → ((ι→ℂ))} {z : ℂ} {r : ℝ} (hz : z ∈ closedBall (z.re:ℂ) r)
    (hg : AnalyticOnNhd ℂ g (closedBall (z.re:ℂ) r))
    (hs : ∀ᶠ u:ℝ in 𝓝 z.re,lift (retract (g u)) = g u) : g (conj z) = star (g z) := by
  let W := closedBall (z.re:ℂ) r
  have ht : Tendsto ofReal (𝓝[≠] z.re) (𝓝[≠] (z.re:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.Eventually.mono self_mem_nhdsWithin fun _ h => ofReal_injective.ne h⟩
  have hm {w} (hw : w ∈ W) : star w ∈ W := by
    change dist (conj w) (z.re:ℂ) ≤ r
    rw [dist_eq_norm,← conj_ofReal z.re,← map_sub,norm_conj,← dist_eq_norm];exact hw
  funext j
  let F := fun z => g z j
  have ha : AnalyticOnNhd ℂ F W := fun _ h => ((ContinuousLinearMap.proj j : ((ι→ℂ)) →L[ℂ] ℂ).analyticAt _).comp (hg _ h)
  have hb : AnalyticOnNhd ℂ (star ∘ F ∘ star) W := fun _ h => Complexify.analytic_star (ha _ (hm h))
  have he : ∀ᶠ t:ℝ in 𝓝 z.re,F t = (star ∘ F ∘ star) t := by
    filter_upwards [hs] with t he
    change g t j = conj (g (conj (t:ℂ)) j)
    rw [conj_ofReal,← he]
    exact (conj_ofReal _).symm
  have hu := ha.eqOn_of_preconnected_of_frequently_eq hb (convex_closedBall _ _).isPreconnected
    (mem_closedBall_self (dist_nonneg.trans hz))
    (ht.frequently ((he.filter_mono nhdsWithin_le_nhds).frequently)) hz
  change g z j = conj (g (conj z) j) at hu
  change g (conj z) j = conj (g z j)
  rw [hu,conj_conj]
theorem PilotTrace.reflect (h : PilotTrace P m B φ ψ) (hf : SeamJets m B y φ) (k : ℕ) :
    ∀ᶠ x in (late m B),predictFrom k (φ x.1) (ψ x.1) (conj x.2) = star (predictFrom k (φ x.1) (ψ x.1) x.2) := by
  obtain ⟨r,hr,K,_,hK⟩ := h.disc
  have ht := (late.height (m:=m) (B:=B)).abs
  rw [abs_zero] at ht
  filter_upwards [hK,hf.regular,h.real,ht.eventually_le_const hr.1] with x hK hf hh hx
  have hz : x.2 ∈ closedBall (x.2.re:ℂ) r := by
    rw [mem_closedBall,dist_eq_norm,show x.2-(x.2.re:ℂ)=(x.2.im:ℂ)*I by rw [sub_eq_iff_eq_add,add_comm,re_add_im],
      norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
    exact hx
  have hu := reflect_disc hz (fun z hz => (hK z hz).1) hh
  have ha := (hK _ (mem_closedBall_self hr.1.le)).1
  rw [predictFrom,predictFrom,hu,predict_reflect k _ _ hf.1 hf.2,predict_reflect k _ _ ha hh,star_add,star_sub];rfl
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Variations.MirrorPilot
section -- module Hilbert16.Flags.Variations.MirrorProfile
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)}
    {P : Profile n ι} {y : ι→ℝ} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
public def Reflects (P : Profile n ι) (y : ι → ℝ) :=
  P.Each (fun _ d E => star d=d ∧ RealLayers E y)
omit [Fintype ι] in
theorem Reflects.offsets (h : P.Reflects y) {w : ((ι→ℂ))} (hw : w ∈ P.offsets) : star w ∈ P.offsets := by
  induction P generalizing w with
  | empty => change w=0 at hw;rw [hw,star_zero];rfl
  | step P v D ih =>
    obtain ⟨c,hh⟩ := hw
    refine ⟨star c,?_⟩
    simpa only [star_sub,star_smul,h.2.1] using ih h.1 hh
omit [Fintype ι] in
theorem Reflects.solves (h : P.Reflects y) :
    ∀ᶠ c in 𝓝 (lift y),∀ u (i:Fin (n+1)),P.solves (i.val+1) (mirrorSample (u,c)) ↔ P.solves (i.val+1) (u,c) := by
  induction P with
  | empty => exact .of_forall fun _ _ _ => Iff.rfl
  | step P v D ih =>
    filter_upwards [ih h.1,h.2.2] with c hp hd u i
    simp only [Profile.solves,hp u i,Tree.centralBranch_row,hd u i,map_eq_zero]
omit [Fintype ι] in
theorem mirror_lower (u:(Point n (ι→ℂ))) (j:Fin (n+1)) :
    lowerPoint j (mirrorSample u) = mirrorSample (lowerPoint j u) := by
  refine Prod.ext (funext fun k => ?_) rfl
  by_cases hk : k ≤ j <;> simp [lowerPoint,mirrorSample,hk]
omit [Fintype ι] in
theorem mirror_point {w : (Point n (ι→ℂ))} {c : ((ι→ℂ))} (hs : ∀ j,L.dep j → bg j (star c) = conj (bg j c)) :
    point L bg (mirrorSample w) (star c) = mirrorSample (point L bg w c) := by
  let v := point L bg w c
  have h : L.Balanced bg (mirrorSample v) := by
    intro j hj
    change conj (v.1 j) = Complex.exp ((∑ k,(L.coeff j k:ℂ)*conj (v.1 k)) + bg j (star c))
    have he : L.Balanced bg v := L.rebuild_balanced _ _
    rw [he _ hj,← Complex.exp_conj,hs _ hj,map_add,map_sum]
    simp only [map_mul,conj_ofReal]
    rfl
  refine (L.rebuild_balanced bg ((mirrorSample w).1,star c)).unique h rfl ?_
  intro j hj
  change L.regenerated bg j _ = conj (L.regenerated bg j _)
  rw [L.regenerated_free bg hj,L.regenerated_free bg hj]
  rfl
omit [Fintype ι] in
theorem Reflects.root (h : P.Reflects y)
    (hs : ∀ᶠ c in 𝓝 (lift y),∀ j,L.dep j → bg j (star c) = conj (bg j c)) :
    ∀ᶠ c in 𝓝 (lift y),∀ (w:(Point n (ι→ℂ))) (i:Fin (n+1)),
      P.Root L bg (i.val+1) (mirrorSample w) (star c) ↔ P.Root L bg (i.val+1) w c := by
  filter_upwards [hs,h.solves] with c hs hh w i
  have he : P.solves (i.val+1) (mirrorSample (point L bg w c)) ↔ P.solves (i.val+1) (point L bg w c) :=
    hh (point L bg w c).1 i
  rw [Root,Root,mirror_point hs,he]
  change star c-star w.2 ∈ P.offsets ∧ _ ↔ _
  rw [← star_sub]
  have ht : star (c-w.2) ∈ P.offsets ↔ c-w.2 ∈ P.offsets :=
    ⟨fun hu => star_star (c-w.2) ▸ h.offsets hu,fun hu => h.offsets hu⟩
  rw [ht]
theorem Capture.mirror {w : (Point n (ι→ℂ))} {r : ℝ} (h : P.Capture L bg (i.val+1) w r)
    (hb : ‖(P.restore L bg (i.val+1)) w - w.2‖ ≤ r)
    (he : ∀ c,‖c-w.2‖ ≤ ‖(P.restore L bg (i.val+1)) w-w.2‖ →
      (P.Root L bg (i.val+1) (mirrorSample w) (star c) ↔ P.Root L bg (i.val+1) w c)) :
    (P.restore L bg (i.val+1)) (mirrorSample w) = star ((P.restore L bg (i.val+1)) w) := by
  apply ((he _ le_rfl).mpr h.here).restore_eq
  intro c hc hf
  change ‖c-star w.2‖ ≤ ‖star ((P.restore L bg (i.val+1)) w)-star w.2‖ at hc
  have ht : ‖star c-w.2‖ ≤ ‖(P.restore L bg (i.val+1)) w-w.2‖ := by
    rw [← star_sub,norm_star] at hc
    rw [← norm_star (star c-w.2),star_sub,star_star];exact hc
  have hh := he (star c) ht
  rw [star_star] at hh
  have hu := h.unique.self_of_nhds (star c) (ht.trans hb) (hh.mp hf)
  rw [← hu,star_star]
theorem Reflects.restore (h : P.Reflects y)
    (hs : ∀ᶠ c in 𝓝 (lift y),∀ j,L.dep j → bg j (star c) = conj (bg j c))
    {w : β → (Point n (ι→ℂ))} (hu : Tendsto (Prod.snd ∘ w) m (𝓝 (lift y)))
    (hv : Tendsto ((P.restore L bg (i.val+1)) ∘ w) m (𝓝 (lift y)))
    (hr : ∀ᶠ x in m,∃ r,P.Capture L bg (i.val+1) (w x) r ∧ ‖(P.restore L bg (i.val+1)) (w x)-(w x).2‖ ≤ r) :
    ∀ᶠ x in m,(P.restore L bg (i.val+1)) (mirrorSample (w x)) = star ((P.restore L bg (i.val+1)) (w x)) := by
  obtain ⟨s,hs,hh⟩ := Metric.mem_nhds_iff.mp (h.root hs)
  have ht := ((hv.sub hu).norm).add (hu.dist (tendsto_const_nhds (x:=lift y)))
  simp only [sub_self,norm_zero,dist_self,zero_add] at ht
  filter_upwards [ht.eventually_lt_const hs,hr] with x hx hr
  obtain ⟨r,hr,hr'⟩ := hr
  apply hr.mirror hr'
  intro c hc
  apply hh
  refine (dist_triangle c (w x).2 (lift y)).trans_lt ?_
  rw [dist_eq_norm]
  exact (add_le_add_left hc _).trans_lt hx
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Variations.MirrorProfile
section -- module Hilbert16.Flags.DeckEcho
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
omit [l.NeBot] in
include u in
theorem Rows.echo_same : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in (D.active bg B i A p) δ,
    ((D.echo bg B) i).ord x = D.row i x.1 x.2 ∧ ((D.echo bg B) i).point x = D.raw bg i x := by
  filter_upwards [u.near i] with δ ht
  obtain ⟨C,ht⟩ := ht
  filter_upwards [ht] with x ht
  have he : D.echoRow i x.1 x.2 = D.row i x.1 x.2 := by
    unfold echoRow
    split
    · rename_i hv
      rw [hv,abs_zero,zero_pow (by omega),mul_zero,norm_le_zero_iff,sub_eq_zero] at ht
      exact ht.symm
    rfl
  refine ⟨he,?_⟩
  rw [echo,scene_point,point,he]
  rfl
include hg h u in
theorem Rows.echo_sample : ∀ᶠ δ in 𝓝[>] (0:ℝ),
    (((D.echo bg B) i).reindex (((fun δ => (tendsto_id.mono_left TargetFamily.part_le : Tendsto id ((D.active bg B i A p) δ) (late m B)))) δ)).Sampling bg y d ∧ (((D.sample bg B)).reindex (((fun δ => (tendsto_id.mono_left TargetFamily.part_le : Tendsto id ((D.active bg B i A p) δ) (late m B)))) δ)).Shift (((D.echo bg B) i).reindex (((fun δ => (tendsto_id.mono_left TargetFamily.part_le : Tendsto id ((D.active bg B i A p) δ) (late m B)))) δ)) d := by
  filter_upwards [u.near i,u.echo_same (i:=i)] with δ ht hh
  obtain ⟨C,ht⟩ := ht
  refine (h.sampling.reindex (((fun δ => (tendsto_id.mono_left TargetFamily.part_le : Tendsto id ((D.active bg B i A p) δ) (late m B)))) δ)).retarget hg rfl rfl (.of_forall fun _ _ _ => rfl)
    (.of_forall fun x j _ => Filter.Eventually.of_forall fun t => ?_) (IsBigO.of_bound C ?_)
  · change bg j (D.echoRow i x.1 t) = bg j (D.seed x.1 t)
    rw [echoRow,ofReal_im,if_pos rfl]
  filter_upwards [ht,hh] with x ht hh
  change ‖((D.echo bg B) i).ord x - D.seed x.1 x.2‖ ≤ C*‖|x.2.im|^(d+3)‖
  rwa [hh.1,Real.norm_of_nonneg (by positivity)]
include hg hs h u hM hA hp hd
theorem Rows.echo_cost : ∀ᶠ δ in 𝓝[>] (0:ℝ), ((D.echo bg B) i).CoordinateBudget ((D.active bg B i A p) δ) i ∧ ((D.echo bg B) i).EarlierCost ((D.active bg B i A p) δ) i ∧
    Tendsto ((D.echo bg B) i).ord ((D.active bg B i A p) δ) (𝓝 (lift y)) ∧
    Tendsto (fun x => ((D.sample bg B)).speed i x*‖((D.echo bg B) i).path i x - ((D.sample bg B)).path i x‖) ((D.active bg B i A p) δ) (𝓝 0) ∧
    ((D.echo bg B) i).speed i =ᶠ[(D.active bg B i A p) δ] ((D.sample bg B)).speed i := by
  obtain ⟨S⟩ := h.sampling.attains hg hs
  filter_upwards [u.echo_sample hg h (i:=i)] with δ h
  obtain ⟨⟨Q,C,hq,hQ⟩,hU⟩ := h
  have ht : ∀ᶠ x in (D.active bg B i A p) δ,(TargetFamily.place (D.sample bg B)) x ∈ L.targetZone ((TargetFamily.anchor (D.sample bg B)) x) ((TargetFamily.background (D.sample bg B)) x) A B p i := TargetFamily.part_here.mono fun _ h => h.1
  have hS := S.reindex (((fun δ => (tendsto_id.mono_left TargetFamily.part_le : Tendsto id ((D.active bg B i A p) δ) (late m B)))) δ)
  have hy := (hU.zone hS (by linarith [hM.large]) hp (lt_add_one _) (by linarith : p ≤ (d:ℝ)) ht).mono fun _ h => h.1
  have hb := hQ.budget_zone hq hg hs hM hA (by linarith : 2 ≤ p+1) hy
  refine ⟨⟨hb.large,hb.growth⟩,hQ.earlier_zone hq hg hs hM hA (by linarith : 2 ≤ p+1) hy,?_,?_,hU.speed i⟩
  · exact hq.target_limit.congr' hQ.target
  exact hU.cost hS (i:=i) (ht.mono fun _ h => h.1.2.1)
lemma Rows.priced : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ t>0,∀ C,∀ᶠ x in (D.active bg B i A p) δ,
    L.Compensation i (D.raw bg i x) t (jetPrice i (D.raw bg i x) x.2 C) := by
  obtain ⟨S⟩ := h.sampling.attains hg hs
  filter_upwards [u.echo_same (i:=i),u.echo_sample hg h (i:=i),
    TestPath.small_parameters (by norm_num : (0:ℝ)<1/2)] with δ hh ht hδ t ht' C
  obtain ⟨⟨Q,_,hq,hQ⟩,hU⟩ := ht
  have hw := hU.active (S.reindex (((fun δ => (tendsto_id.mono_left TargetFamily.part_le : Tendsto id ((D.active bg B i A p) δ) (late m B)))) δ)) (by linarith [hM.large] : 0 ≤ A) hp (lt_add_one _) (by linarith : p ≤ (d:ℝ))
    hδ.1.le (by linarith [hδ.2] : δ < 1) (TargetFamily.part_here (P:=(D.sample bg B)) (i:=i))
  have h₀ : (D.active bg B i A p) δ ≤ (((D.echo bg B) i).reindex (((fun δ => (tendsto_id.mono_left TargetFamily.part_le : Tendsto id ((D.active bg B i A p) δ) (late m B)))) δ)).part A (p+1) i 1 := le_inf le_rfl (le_principal_iff.mpr hw)
  filter_upwards [hh,(hQ.priced_cost hq hg hs hM hA (by linarith : 2 ≤ p+1) ⟨one_pos,le_rfl⟩ ht' i C).filter_mono h₀] with x hx ht
  rw [← hx.2]
  exact ht
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckEcho
section -- module Hilbert16.Flags.DeckSmooth
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
lemma late.absorb {q d : ℕ} (hd : q < d) (C : ℝ) : ∀ᶠ x in (late m B),C*|x.2.im|^d ≤ |x.2.im|^q := by
  have ht := ((late.height (B:=B) (m:=m)).abs.pow (d-q)).const_mul C
  rw [abs_zero,zero_pow (by omega),mul_zero] at ht
  filter_upwards [ht.eventually_le_const one_pos] with x hx
  rw [show d = (d-q)+q by omega,pow_add,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans_eq (one_mul _)
omit [Fintype ι] in
lemma top_damping {t v} {w : Point n (ι→ℂ)} (hv : L.JetDamped (Fin.last n) w t v) : v = 0 := by
  cases hv with
  | zero => rfl
  | cutoff k s _ hk => exact ((Fin.le_last k).not_gt hk).elim
variable [l.NeBot] {M:ℝ}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (h : D.Draft bg B y d) (u : D.Rows bg B A p d)
  (h' : D.Draft bg (B+1) y d) (u' : D.Rows bg (B+1) A (p+1) d)
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p+4 ≤ (d:ℝ)) (hk : p ≤ (k:ℝ))
variable (j : ι)
include hg hs h u hM hA hp hd
lemma Rows.powers : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ q:ℕ,∀ᶠ x in (D.active bg B i A p) δ,defectSize 2 (((fun t => component (D.row t) j)) i x.1) x.2 ≤ |x.2.im|^q := by
  obtain ⟨Q,C,hr,hQ⟩ := h.sampling
  filter_upwards [u.priced hg hs h hM hA hp hd (i:=i),u.defect i j,TestPath.small_parameters one_pos] with δ hc ht hδ q
  obtain ⟨t,ht,hu⟩ := ht
  rcases (Fin.le_last i).eq_or_lt with rfl|hj
  · exact hu.mono fun _ hu => (top_damping hu).trans_le (by positivity)
  filter_upwards [hu,hc t ht q,hQ.active_height hr hg hs hM hA hp hδ hj] with x hx hc hh
  exact hx.height hh hj.ne q hc
theorem Rows.disc_data : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N ≤ 2,∀ q < d,∀ᶠ x in (D.active bg B i A p) δ,
    DiscEstimate.DiscData N (((fun x : β × ℂ => ((fun t => component (D.row t) j)) i (Prod.fst x) - (component D.seed j) (Prod.fst x))) x) x.2 (2*|x.2.im|^q) := by
  filter_upwards [u.near i,u.powers hg hs h hM hA hp hd j (i:=i),u.regular i] with δ ht hh hv N hn q hq
  obtain ⟨C,ht⟩ := ht
  obtain ⟨K,hK⟩ := h.defect j
  have he : (D.active bg B i A p) δ ≤ (late m B) := TargetFamily.part_le
  filter_upwards [ht,hh q,hv,hK.filter_mono he,(late.absorb hq K).filter_mono he,
    (late.absorb (by omega : q < d+3) C).filter_mono he,h.jets.smooth.filter_mono he] with x ht hh hv hK hK' hC hw
  have hn' : (↑(N+1):WithTop ℕ∞) ≤ 3 := by exact_mod_cast (show N+1 ≤ 3 by omega)
  rw [two_mul]
  refine DiscEstimate.difference ((contDiffAt_pi.mp hv.1 j).of_le hn') ((contDiffAt_pi.mp hw j).of_le hn') ?_ ?_
  · exact ((norm_le_pi_norm (D.row i x.1 x.2 - D.seed x.1 x.2) j).trans (ht.trans hC)).trans (le_add_of_nonneg_right (by positivity))
  exact fun t ht => add_le_add ((defectSize_le (ht.trans hn)).trans hh) ((defectSize_le (ht.trans hn)).trans (hK.trans hK'))
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckSmooth
section -- module Hilbert16.Flags.Variations.AxisSide
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
theorem late.near_axis {U : β × ℂ → Prop} (hB : B < B') (h : ∀ᶠ x in late m B',U x) :
    ∀ᶠ x in (late m B),∀ᶠ t in 𝓝 (x.2.re:ℂ),U (x.1,t) := by
  rw [late,inf_right_comm,eventually_inf_principal] at h
  obtain ⟨u,hu,v,hv,he⟩ := mem_inf_iff.mp h
  obtain ⟨U',hU,hu⟩ := mem_comap.mp hu
  obtain ⟨V,hV,hv⟩ := mem_comap.mp hv
  filter_upwards [late.far.eventually hU,late.low] with x hx hl
  have hh : ∀ᶠ t in 𝓝 (x.2.re:ℂ),-B' ≤ t.re := continuous_re.continuousAt.tendsto.eventually_const_le
    (show -B' < (x.2.re:ℂ).re by rw [ofReal_re]; linarith)
  filter_upwards [continuous_im.continuousAt.tendsto.eventually hV,hh] with t ht hh
  have hr : (x.1,t) ∈ u ∩ v := ⟨hu hx,hv ht⟩
  rw [← he] at hr;exact hr hh
theorem Draft.axis_side [l.NeBot] (h : D.Draft bg B y d) (hc : L.FreezeContext M y bg)
    (hA : M ≤ A) (hp : 2 ≤ p) (i : Fin (n+1)) :
    ∀ᶠ x in (late m B),0 < (L.path (D.a x.1) (((background bg D.seed)) x.1) i x.2.re).re ∧
      (L.path (D.a x.1) (((background bg D.seed)) x.1) i x.2.re).im = 0 ∧
      0 < (L.sideFn (D.a x.1) (((background bg D.seed)) x.1) i A p x.2.re).re := by
  rcases ((late m B)).eq_or_neBot with hm | hm
  · simp [hm]
  obtain ⟨Q,C,hr,hQ⟩ := h.sampling
  obtain ⟨_,S,_⟩ := hQ.fixedTest hr hc.analytic hc.symm hc.fixed hA univ_mem 0 hp
  let T := S.family
  have ht := T.every.mp (T.side_lower i 0 (show (0:ℝ)<1 by norm_num))
  filter_upwards [late.axis.eventually S.same,late.axis.eventually S.stage,late.axis.eventually ht] with x ha hb hh
  let u := x.2.re
  let r := (x.1,(u:ℂ))
  let R := T.D r
  have hl : -S.backstep ≤ u := (T.back 0 r).le.trans hb
  have he : L.path (D.a x.1) (((background bg D.seed)) x.1) i u = L.path (T.a r) (T.b r) i u := by
    rw [ha.1];exact (ha.2.1.path i).symm
  have hs : L.sideFn (D.a x.1) (((background bg D.seed)) x.1) i A p u = L.sideFn (T.a r) (T.b r) i A p u := by
    rw [ha.1];exact (ha.2.1.side i).symm
  have hp' := hh (u:ℂ) (R.ray_sector i hl) hb (R.ray_margin i hl) p hp
  have hv : 0 < (R.Z i u).re := by rw [R.scale_ray i hl,ofReal_re];exact Real.exp_pos _
  change 0 < (L.path _ _ _ u).re ∧ (L.path _ _ _ u).im = 0 ∧ 0 < (L.sideFn _ _ _ _ _ u).re
  rw [he,hs,R.ray i u hl,ofReal_re,ofReal_im]
  exact ⟨lt_of_lt_of_le (by norm_num) (R.rates i u hl).large,rfl,(half_pos hv).trans_le hp'⟩
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Variations.AxisSide
section -- module Hilbert16.Flags.Variations.AxisPaths
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
theorem Draft.axis_paths [l.NeBot] (h : D.Draft bg B y d) (hc : L.FreezeContext M y bg) :
    ∀ᶠ x in (late m B),∀ i,ContDiffAt ℝ 3 (L.path (D.a x.1) (((background bg D.seed)) x.1) i) x.2.re ∧
      ContinuousAt (L.rate (D.a x.1) (((background bg D.seed)) x.1) i) x.2.re := by
  have hq := h.jets.value.comp late.axis
  have h₀ : L.Holo B 0 (fun _ _ => 0) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  filter_upwards [late.axis.eventually h.jets.smooth,ArcCenters.near_background hc.analytic hq,
    (D.far.comp late.far).eventually (L.holomorphic_strip B 0 0 (Fin.last n)),late.low] with x ht hg hf hl
  intro i
  have hj : AnalyticAt ℂ (L.jointPath (D.a x.1) bg i) ((x.2.re:ℂ),D.seed x.1 x.2.re) := by
    refine L.jointPath_analytic (b := fun _ _ => 0) (fun j _ => hg j) (fun j _ _ => ?_)
    simpa only [point_zero,Function.comp_apply] using (hf _ h₀ _ hl 0 (by simp)).2.2 j (Fin.le_last _)
  have hw : ContDiffAt ℝ 3 (L.path (D.a x.1) (((background bg D.seed)) x.1) i) x.2.re := by
    change ContDiffAt ℝ 3 (L.path _ (fun j => bg j ∘ D.seed x.1) i) _
    rw [joint_path_comp]
    have hp : ContDiffAt ℝ 3 (fun z => (z,D.seed x.1 z)) x.2.re := contDiffAt_id.prodMk ht
    exact ContDiffAt.comp (f := fun z => (z,D.seed x.1 z)) _ hj.restrictScalars.contDiffAt hp
  have hv : ContDiffAt ℝ 3 (L.realPath (D.a x.1) (((background bg D.seed)) x.1) i) x.2.re :=
    reCLM.contDiff.contDiffAt.comp _ (hw.comp _ ofRealCLM.contDiff.contDiffAt)
  exact ⟨hw,(hv.derivWithin (m := 1) (by norm_num)).continuousAt⟩
theorem Draft.near_top [l.NeBot] (h : D.Draft bg B y d) (hc : L.FreezeContext M y bg)
    (hA : M ≤ A) (hp : 2 ≤ p) {U : β × ℂ → Prop}
    (hu : ∀ᶠ x in D.active bg (B+1) (Fin.last n) A p δ,U x) :
    ∀ᶠ x in (late m B),∀ᶠ t in 𝓝 (x.2.re:ℂ),U (x.1,t) := by
  let i := Fin.last n
  have ht := late.near_axis (lt_add_one B) (eventually_inf_principal.mp hu)
  filter_upwards [ht,h.axis_side hc hA hp i,h.axis_paths hc,late.low] with x hu hs hf hl
  have he : (x.2.re:ℂ) ∈ L.strictZone (D.a x.1) (((background bg D.seed)) x.1) A B p i := by
    have hh : |(L.path (D.a x.1) (((background bg D.seed)) x.1) i x.2.re).im| < Real.pi/2 := by rw [hs.2.1,abs_zero];positivity
    have hv : |(x.2.re:ℂ).im| * L.rate (D.a x.1) (((background bg D.seed)) x.1) i x.2.re < 2 := by simp
    exact ⟨⟨⟨hl,hv.le,hh.le⟩,hs.2.2.le⟩,hh,hs.2.2,hv⟩
  filter_upwards [hu,neighbor_zone he (hf i).2 (fun j _ => (hf j).1.continuousAt) hs.1] with t hu hw
  exact hu ⟨hw,fun j hj => ((Fin.le_last j).not_gt hj).elim⟩
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Variations.AxisPaths
section -- module Hilbert16.Flags.Variations.AnalyticTop
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
open Response CauchyGreen
omit [Fintype ι] in
theorem differentiable_top {G : ℂ → ℂ} {s : ℂ} {z : Point n (ι→ℂ)} {r : ℝ} {N : ℕ}
    (hd : DifferentiableAt ℝ G s) (he : L.JetDamped (Fin.last n) z r (defectSize N G s)) :
    DifferentiableAt ℂ G s := by
  have hz := defectSize_le (F := G) (t := s) (Nat.zero_le N)
  rw [top_damping he,norm_iteratedFDeriv_zero,norm_le_zero_iff] at hz
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hd,?_⟩
  rw [TrialSegment.direction_eq G s I,hz,mul_zero,add_zero,smul_eq_mul]
theorem Draft.analytic_top [l.NeBot] (h : D.Draft bg B y d) (hc : L.FreezeContext M y bg)
    (hA : M ≤ A) (hp : 2 ≤ p) {G : β → ℂ → ι → ℂ} {z : β × ℂ → Point n (ι→ℂ)}
    {H : Site L (Fin.last n) z Prod.snd (D.active bg (B+1) (Fin.last n) A p δ)} (hg : H.masks.Live Prod.snd (G ∘ Prod.fst)) :
    ∀ᶠ x in (late m B),AnalyticAt ℂ (G x.1) x.2.re := by
  have hh : ∀ᶠ x in (D.active bg (B+1) (Fin.last n) A p δ),∀ j,DifferentiableAt ℂ (fun t => G x.1 t j) x.2 := by
    apply eventually_all.mpr;intro j
    obtain ⟨r,_,hr⟩ := H.defects hg j 0
    filter_upwards [hr,((hg.component j).exp 1).regular] with x he hd
    exact differentiable_top (hd.differentiableAt one_ne_zero) he
  filter_upwards [h.near_top hc hA hp hh] with x hx
  exact AnalyticAt.pi fun j => analyticAt_iff_eventually_differentiableAt.mpr (hx.mono fun _ ht => ht j)
theorem Draft.agrees_top [l.NeBot] (h : D.Draft bg B y d) (hc : L.FreezeContext M y bg)
    (hA : M ≤ A) (hp : 2 ≤ p) {N : ℕ} (hN : N ≠ 0) {C : ℝ}
    (hg : ∀ᶠ x in (D.active bg (B+1) (Fin.last n) A p δ),‖D.row (Fin.last n) x.1 x.2-D.seed x.1 x.2‖ ≤ C*|x.2.im|^N) :
    ∀ᶠ x in (late m B),D.row (Fin.last n) x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] D.seed x.1 ∘ ofReal := by
  filter_upwards [h.near_top hc hA hp hg] with x hx
  filter_upwards [continuous_ofReal.continuousAt.tendsto.eventually hx] with t ht
  simp only [ofReal_im,abs_zero,zero_pow hN,mul_zero,norm_le_zero_iff,sub_eq_zero] at ht
  exact ht
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Variations.AnalyticTop
section -- module Hilbert16.Flags.Variations.Costs
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit Layout Transfer Asymptotics
variable {α κ Y : Type} {m : Filter α} {l : Filter κ} {f : Frame α} {n : ℕ}
  {L : Layout f m n} {i j : Fin (n+1)} {x z : κ → Point n Y} {t : κ → ℂ}
  {H : Site L i x t l} {U V W : κ → ℝ}
lemma CostsLess.of_little (hu : Tendsto U l atTop) (h : V =o[l] U) : CostsLess l V U := by
  intro c hc
  filter_upwards [hu.eventually_ge_atTop 0,h.bound hc] with a ha hh
  rw [Real.norm_of_nonneg ha] at hh
  exact (le_abs_self _).trans hh
theorem CostsAtMost.of_close (hu : Tendsto U l atTop) {b : ℝ}
    (hv : ∀ᶠ a in l,V a ≤ U a+b) : CostsAtMost l V U :=
  ⟨2,by norm_num,(hv.and (hu.eventually_ge_atTop b)).mono fun _ hx => by linarith [hx.1,hx.2]⟩
lemma CostsLess.add (h : CostsLess l V U) (k : CostsLess l W U) : CostsLess l (V+W) U := by
  intro c hc
  filter_upwards [h _ (half_pos hc),k _ (half_pos hc)] with a ha hb
  change V a+W a ≤ _
  linarith
lemma CostsLess.one (hu : Tendsto U l atTop) : CostsLess l (fun _ => 1) U :=
  fun _ hc => (hu.const_mul_atTop hc).eventually_ge_atTop 1
lemma CostsAtMost.add (h : CostsAtMost l V U) (k : CostsAtMost l W U) : CostsAtMost l (V+W) U := by
  obtain ⟨c,hc,ha⟩ := h
  obtain ⟨d,hd,hb⟩ := k
  refine ⟨c+d,add_pos hc hd,?_⟩
  filter_upwards [ha,hb] with a ha hb
  rw [Pi.add_apply,add_mul]; exact add_le_add ha hb
lemma CostsLess.down (h : CostsLess l V U) (k : CostsAtMost l W V) : CostsLess l W U := by
  obtain ⟨b,hb,hk⟩ := k
  intro c hc
  filter_upwards [h (c/b) (div_pos hc hb),hk] with a ha hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hb,mul_comm] at ha
  exact hh.trans ha
lemma CostsLess.up (h : CostsLess l V U) (k : CostsAtMost l U W) : CostsLess l V W := by
  obtain ⟨b,hb,hk⟩ := k
  intro c hc
  filter_upwards [h (c/b) (div_pos hc hb),hk] with a ha hh
  exact (ha.trans (mul_le_mul_of_nonneg_left hh (div_pos hc hb).le)).trans_eq
    (by rw [← mul_assoc,div_mul_cancel₀ c hb.ne'])
theorem height_cost (i : Fin (n+1)) (hu : Tendsto U l atTop)
    (ht : Rate l U 0 (fun a => |(t a).im|⁻¹)) : CostsLess l (costHeight i ∘ t) U := by
  intro c hc
  have h := (Rate.const hu (1:ℝ)).add ht hu
  filter_upwards [h (-c) (neg_neg_of_pos hc),hu.eventually_ge_atTop 0] with a ha hb
  unfold comp costHeight
  split
  · exact mul_nonneg hc.le hb
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  rw [neg_neg] at ha
  exact (le_abs_self _).trans ha
theorem Site.parent_cost (H : Site L i x t l) (hu : Tendsto U l atTop)
    (ht : Rate l U 0 (fun a => |(t a).im|⁻¹))
    (hx : CostsAtMost l (height i ∘ x) U) : CostsAtMost l H.masks.V U :=
  ((CostsLess.one hu).bound.add hx).add (height_cost i hu ht).bound
theorem Site.child_cost (H : Site L i x t l) (hu : Tendsto U l atTop)
    (ht : Rate l U 0 (fun a => |(t a).im|⁻¹))
    (hx : CostsLess l (height i ∘ x) U) : CostsLess l H.masks.V U :=
  ((CostsLess.one hu).add hx).add (height_cost i hu ht)
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.Variations.Costs
section -- module Hilbert16.Flags.Variations.RayPilot
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Response
variable {α κ ι : Type} [Fintype ι] {l : Filter α} {m : Filter κ} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i : Fin (n+1)}
    {P : Profile n ι} {a : κ → α} {t : κ → ℂ} {z : κ → Point n (ι → ℂ)}
    {g seed : κ → ℂ → ι → ℂ} {H : Site L i z t m} {y : ι → ℂ}
open Complexify
variable {A B D p δ : ℝ} {d : ℕ} {u : ι → ℝ}
    {Q : L.TargetFamily m B (Y := ι → ℂ)} {e : Filter κ}
    {G : Site L i z Q.place e}
    [l.NeBot] (hc : L.FreezeContext D u bg) (hA : D ≤ A) (hp : 2 ≤ p) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hq : Q.Sampling bg u d) (he : e ≤ Q.part A p i δ)
include hc hA hp hd hq he
theorem RayPilot.of_sampling (hv : CostsAtMost e (overhead i Q.point Q.place) G.masks.V)
    (ha : ∀ᶠ x in e,AnalyticAt ℂ (g x) (Q.place x)) (hh : ∀ N,ExpJets e G.masks.V N g Q.place) :
    RayPilot G Q.anchor g := by
  obtain ⟨q,C,ht,h⟩ := hq
  obtain ⟨K,_⟩ := active_site hc.analytic hc.symm hc.fixed hA h ht hp i hd
  refine ⟨(h.active_free ht hc.analytic hc.symm hc.fixed hA hp hd).filter_mono he,?_,ha,hh⟩
  intro j hj hf N
  have ha := h.active_scales ht hc.analytic hc.symm hc.fixed hA hp hd hj hf N
  refine ⟨ha.regular.filter_mono he,fun k hk => hv.growth (K.large.mono_left he) ?_⟩
  obtain ⟨B,hb⟩ := ha.size k hk
  exact ⟨B,hb.filter_mono he⟩
theorem RayPilot.of_close (hb : ∀ᶠ x in e,((Q.point x).1 i).re ≤ ((z x).1 i).re+1)
    (ha : ∀ᶠ x in e,AnalyticAt ℂ (g x) (Q.place x)) (hh : ∀ N,ExpJets e G.masks.V N g Q.place) :
    RayPilot G Q.anchor g := by
  refine RayPilot.of_sampling hc hA hp hd hq he (CostsAtMost.of_close G.large (b:=1) ?_) ha hh
  filter_upwards [hb] with x hx
  change 1+((Q.point x).1 i).re+costHeight i (Q.place x) ≤ 1+((z x).1 i).re+costHeight i (Q.place x)+1
  linarith
omit hc hA hp hd hq he [l.NeBot] in
theorem RayPilot.source (hg : RayPilot H a g) (h : Active H bg y)
    (hb : Tendsto (fun x => seed x (t x)) m (𝓝 y))
    (hd : ∀ᶠ x in m,ContinuousAt (seed x) (t x)) :
    ∀ᶠ x in m,ContinuousAt (rayInput L bg i (a x) (seed x)) (t x) := by
  have hz : ∀ᶠ u in 𝓝 y,∀ j,L.dep j → AnalyticAt ℂ (bg j) u := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : L.dep j
    · exact (h.analytic j hj).eventually_analyticAt.mono fun _ h _ => h
    exact .of_forall fun _ h => (hj h).elim
  filter_upwards [hb.eventually hz,hd,hg.free] with x hb hd hf
  exact (L.joint_lower bg hb hf).continuousAt.comp_of_eq (continuousAt_id.prodMk hd) rfl
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Variations.RayPilot
section -- module Hilbert16.Flags.Variations.RowSite
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
open Profile Response Asymptotics
public def Accurate (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (B A p : ℝ) (d : ℕ) (i : Fin (n+1)) (δ : ℝ) :=
  ∃ C,∀ᶠ x in D.active bg B i A p δ,‖D.row i x.1 x.2-D.seed x.1 x.2‖ ≤ C*|x.2.im|^(d+3)
theorem Accurate.sampled [l.NeBot] (hu : D.Accurate bg B A p d i δ)
    (h : D.Draft bg B y d) (hc : L.FreezeContext M y bg)
    (hA : M ≤ A) (hp : 2 ≤ p) (hd : p ≤ (d:ℝ)) (hδ : δ ∈ Ioo (0:ℝ) 1) :
    ∃ Q : L.TargetFamily (D.active bg B i A p δ) B (Y:=ι→ℂ),Q.Sampling bg y d ∧ (D.active bg B i A p δ) ≤ Q.part A (p+1) i 1 ∧
      Q.anchor = D.a ∘ Prod.fst ∧ Q.place = Prod.snd ∧ Q.point =ᶠ[(D.active bg B i A p δ)] D.raw bg i := by
  obtain ⟨C,ht⟩ := hu
  have hh : ∀ᶠ x in (D.active bg B i A p δ),((D.echo bg B i)).ord x = D.row i x.1 x.2 ∧ ((D.echo bg B i)).point x = D.raw bg i x := by
    filter_upwards [ht] with x ht
    have he : D.echoRow i x.1 x.2 = D.row i x.1 x.2 := by
      unfold echoRow
      split
      · rename_i hv
        rw [hv,abs_zero,zero_pow (by omega),mul_zero,norm_le_zero_iff,sub_eq_zero] at ht
        exact ht.symm
      rfl
    refine ⟨he,?_⟩
    rw [echo,scene_point,point,he]
    rfl
  have h₁ : (((D.echo bg B i)).reindex ((tendsto_id.mono_left TargetFamily.part_le : Tendsto id (D.active bg B i A p δ) (late m B)))).Sampling bg y d ∧ (((D.sample bg B)).reindex ((tendsto_id.mono_left TargetFamily.part_le : Tendsto id (D.active bg B i A p δ) (late m B)))).Shift (((D.echo bg B i)).reindex ((tendsto_id.mono_left TargetFamily.part_le : Tendsto id (D.active bg B i A p δ) (late m B)))) d := by
    refine (h.sampling.reindex ((tendsto_id.mono_left TargetFamily.part_le : Tendsto id (D.active bg B i A p δ) (late m B)))).retarget hc.analytic rfl rfl (.of_forall fun _ _ _ => rfl)
      (.of_forall fun x j _ => Filter.Eventually.of_forall fun t => ?_) (IsBigO.of_bound C ?_)
    · change bg j (D.echoRow i x.1 t) = bg j (D.seed x.1 t)
      rw [echoRow,ofReal_im,if_pos rfl]
    filter_upwards [ht,hh] with x ht hh
    change ‖((D.echo bg B i)).ord x-D.seed x.1 x.2‖ ≤ C*‖|x.2.im|^(d+3)‖
    rwa [hh.1,Real.norm_of_nonneg (by positivity)]
  obtain ⟨S⟩ := h.sampling.attains hc.analytic hc.symm
  have hw := h₁.2.active (S.reindex ((tendsto_id.mono_left TargetFamily.part_le : Tendsto id (D.active bg B i A p δ) (late m B)))) (by linarith [hc.fixed.large] : 0 ≤ A) hp (lt_add_one _) hd
    hδ.1.le hδ.2 (TargetFamily.part_here («P»:=(D.sample bg B)) (i:=i))
  exact ⟨((D.echo bg B i)).reindex ((tendsto_id.mono_left TargetFamily.part_le : Tendsto id (D.active bg B i A p δ) (late m B))),h₁.1,le_inf le_rfl (le_principal_iff.mpr hw),rfl,rfl,hh.mono fun _ h => h.2⟩
theorem Accurate.site [l.NeBot] (hu : D.Accurate bg B A p d i δ)
    (h : D.Draft bg B y d) (hc : L.FreezeContext M y bg)
    (hA : M ≤ A) (hp : 2 ≤ p) (hd : p ≤ (d:ℝ)) (hδ : δ ∈ Ioo (0:ℝ) 1)
    {g : β → ℂ → ι→ℂ} {r K : ℝ} (hr : 0 < r)
    (hg : ∀ᶠ x in (D.active bg B i A p δ),∀ z ∈ Metric.closedBall x.2 r,AnalyticAt ℂ (g x.1) z ∧ ‖g x.1 z‖ ≤ K) :
    ∃ H : Site L i (D.raw bg i) Prod.snd (D.active bg B i A p δ), Active H bg (lift y) ∧ RayPilot H (D.a ∘ Prod.fst) (g ∘ Prod.fst) := by
  obtain ⟨Q,hQ,hp',ha,ht,hz⟩ := hu.sampled h hc hA hp hd hδ
  have h₂ : 2 ≤ p+1 := by linarith
  obtain ⟨q,C,hr',hq⟩ := hQ
  obtain ⟨H,hH⟩ := active_site hc.analytic hc.symm hc.fixed hA hq hr' h₂ i ⟨one_pos,le_rfl⟩
  rw [← ht,← ha]
  let G := reindex_site (z:=Q.point) (t:=Q.place) (tendsto_id.mono_left hp') hz (u':=Q.place) .rfl H
  refine ⟨G,reindex_active (z:=Q.point) (t:=Q.place) (tendsto_id.mono_left hp') hz .rfl hH,
    RayPilot.of_close hc hA h₂ ⟨one_pos,le_rfl⟩ ⟨q,C,hr',hq⟩ hp' ?_ ?_ ?_⟩
  · filter_upwards [hz] with x hx
    rw [hx];exact (lt_add_one _).le
  · rw [ht];exact hg.mono fun _ h => (h _ (Metric.mem_closedBall_self hr.le)).1
  intro N
  refine ExpJets.disc (M:=K) G.masks.large hr ?_
  rw [ht];exact hg
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Variations.RowSite
section -- module Hilbert16.Flags.Variations.RestoredSite
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
variable {φ ψ : β → ℂ → ι → ℂ} {P : Profile n ι} {k : ℕ} {a : β → α} {ha : Tendsto a m l}
open Profile Response Metric
variable [l.NeBot] (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p ≤ (d:ℝ)) (hk : d ≤ k)
    (u : Restoring P L bg a ha d k φ ψ B A p y)
    (v : AtTarget P L bg a ha d k φ ψ B A p i δ)
omit [l.NeBot] in
include u hk v in
theorem AtTarget.accurate : ((restored P L bg a ha d k φ ψ)).Accurate bg B A p d i δ := by
  obtain ⟨C,hC⟩ := v.near
  have he : (active ((restored P L bg a ha d k φ ψ)) bg B i A p δ) ≤ (late m B) := inf_le_left
  exact (((u.pilot.seeded u.seam hk).comp (tendsto_id.mono_left he)).move hC).accurate
omit [l.NeBot] in
include u hc hp hd in
theorem Restoring.draft : ((restored P L bg a ha d k φ ψ)).Draft bg B y d :=
  u.seam.draft (by exact_mod_cast (show (0:ℝ) < (d:ℝ) by linarith)) hc.analytic rfl
include hc hA hp hd hk u v in
theorem AtTarget.live (hδ : δ ∈ Ioo (0:ℝ) 1) :
    ∃ H : (Site L i (raw ((restored P L bg a ha d k φ ψ)) bg i) Prod.snd (active ((restored P L bg a ha d k φ ψ)) bg B i A p δ)),Active H bg (lift y) ∧ P.Healthy bg H ∧ H.masks.Live Prod.snd (row ((restored P L bg a ha d k φ ψ)) i ∘ Prod.fst) := by
  have he : (active ((restored P L bg a ha d k φ ψ)) bg B i A p δ) ≤ (late m B) := inf_le_left
  obtain ⟨r,hr,K,hK⟩ := u.pilot.neighborhood
  obtain ⟨H,h,hg⟩ := (v.accurate hk u).site (u.draft hc hp hd) hc hA hp hd hδ hr (hK.filter_mono he)
  let seed : β × ℂ → ℂ → ((ι→ℂ)) := ((fun x => predictFrom k (φ x) (ψ x))) ∘ Prod.fst
  have ht : Tendsto (fun x => seed x x.2) (active ((restored P L bg a ha d k φ ψ)) bg B i A p δ) (𝓝 (lift y)) := by
    obtain ⟨C,hC⟩ := (u.pilot.seeded u.seam hk).recedes
    exact hC.target_limit.mono_left he
  have hs : P.SolvedRay L bg i (active ((restored P L bg a ha d k φ ψ)) bg B i A p δ) (a ∘ Prod.fst) Prod.snd seed (ψ ∘ Prod.fst) (raw ((restored P L bg a ha d k φ ψ)) bg i) :=
    ⟨.of_forall fun _ => rfl,v.captured,hg.source h ht
      (((u.pilot.regular u.seam k).filter_mono he).mono fun _ h => h.continuousAt),
      (u.pilot.within u.seam k).filter_mono he⟩
  have hu := v.guarded.healthy h (hs.solves v.guarded)
  exact ⟨H,h,hu,hs.live hu h hg⟩
include hc hA hp hd hk u
theorem Restoring.live (i : Fin (n+1)) : ∀ᶠ δ in 𝓝[>] (0:ℝ),
    ∃ H : Site L i (raw ((restored P L bg a ha d k φ ψ)) bg i) Prod.snd (active ((restored P L bg a ha d k φ ψ)) bg B i A p δ),
      Active H bg (lift y) ∧ P.Healthy bg H ∧ H.masks.Live Prod.snd (row ((restored P L bg a ha d k φ ψ)) i ∘ Prod.fst) := by
  filter_upwards [u.rows i,TestPath.small_parameters (by norm_num : (0:ℝ)<1/2)] with δ hv hδ
  exact hv.live hc hA hp hd hk u ⟨hδ.1,by linarith [hδ.2]⟩
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Variations.RestoredSite
section -- module Hilbert16.Flags.Variations.RestoredRows
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
variable {φ ψ : β → ℂ → ι → ℂ} {P : Profile n ι} {k : ℕ} {a : β → α} {ha : Tendsto a m l}
open Profile Response Metric
variable [l.NeBot] (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p ≤ (d:ℝ)) (hk : d ≤ k)
    (u : Restoring P L bg a ha d k φ ψ B A p y)
    (v : AtTarget P L bg a ha d k φ ψ B A p i δ)
open scoped ComplexConjugate
include hc hA hp hd hk u
theorem Restoring.axis (hu : Restoring P L bg a ha d k φ ψ (B+1) A p y) :
    ∀ᶠ x in (late m B),AnalyticAt ℂ (((restored P L bg a ha d k φ ψ)).row (Fin.last n) x.1) x.2.re ∧
      ((restored P L bg a ha d k φ ψ)).row (Fin.last n) x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] ((restored P L bg a ha d k φ ψ)).seed x.1 ∘ ofReal := by
  let j := Fin.last n
  obtain ⟨δ,v,H,_,_,hH⟩ := ((hu.rows j).and (hu.live hc hA hp hd hk j)).exists
  have hh := u.draft hc hp hd
  obtain ⟨C,hC⟩ := v.accurate hk hu
  exact (hh.analytic_top hc hA hp hH).and (hh.agrees_top hc hA hp (by omega) hC)
theorem Restoring.toRows (hu : Restoring P L bg a ha d k φ ψ (B+1) A p y)
    (hs : ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in ((restored P L bg a ha d k φ ψ)).active bg B i A p δ,
      ((restored P L bg a ha d k φ ψ)).row i x.1 (conj x.2) = conj ∘ ((restored P L bg a ha d k φ ψ)).row i x.1 x.2)
    (hg : ∀ i,i ≠ 0 → ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ t>0,∃ C,∀ᶠ x in ((restored P L bg a ha d k φ ψ)).overlap bg B i A p δ,
      ‖((restored P L bg a ha d k φ ψ)).row i x.1 x.2-((restored P L bg a ha d k φ ψ)).row (prev i) x.1 x.2‖ ≤ Real.exp (C-t*height i (((restored P L bg a ha d k φ ψ)).raw bg i x))) :
    ((restored P L bg a ha d k φ ψ)).Rows bg B A p d := by
  refine ⟨u.axis hc hA hp hd hk hu,fun i => (u.rows i).mono fun _ v => v.accurate hk u,?_,?_,hg⟩
  · intro i
    filter_upwards [u.live hc hA hp hd hk i,hs i] with δ h hh
    obtain ⟨H,_,_,h⟩ := h
    exact (h.exp 3).regular.and hh
  intro i j
  filter_upwards [u.live hc hA hp hd hk i] with δ h
  obtain ⟨H,_,_,h⟩ := h
  exact H.defects h j 2
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Variations.RestoredRows
section -- module Hilbert16.Flags.Variations.MirrorRow
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
variable {φ ψ : β → ℂ → ι → ℂ} {P : Profile n ι} {k : ℕ} {a : β → α} {ha : Tendsto a m l}
open Profile Response Metric
variable [l.NeBot] (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p ≤ (d:ℝ)) (hk : d ≤ k)
    (u : Restoring P L bg a ha d k φ ψ B A p y)
    (v : AtTarget P L bg a ha d k φ ψ B A p i δ)
open scoped ComplexConjugate
public def Reached (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι→ℂ)) → ℂ)
    (a : β → α) (ha : Tendsto a m l) (d k : ℕ) (φ ψ : β → ℂ → ((ι→ℂ))) (B A p : ℝ)
    (i : Fin (n+1)) (δ : ℝ) : Prop :=
  ∀ᶠ x in (restored P L bg a ha d k φ ψ).active bg B i A p δ,
    ∃ s,P.Capture L bg (i.val+1) (rayInput L bg i (a x.1) (predictFrom k (φ x.1) (ψ x.1)) x.2) s ∧
      ‖(restored P L bg a ha d k φ ψ).row i x.1 x.2-predictFrom k (φ x.1) (ψ x.1) x.2‖ ≤ s
omit [l.NeBot] in
include hc hk u v in
theorem AtTarget.reflects (hP : P.Reflects y) (hr : Reached P L bg a ha d k φ ψ B A p i δ) :
    ∀ᶠ x in (active ((restored P L bg a ha d k φ ψ)) bg B i A p δ),((restored P L bg a ha d k φ ψ)).row i x.1 (conj x.2) = conj ∘ ((restored P L bg a ha d k φ ψ)).row i x.1 x.2 := by
  let w := fun x : β × ℂ => rayInput L bg i (a x.1) (((fun x => predictFrom k (φ x) (ψ x))) x.1) x.2
  have he : (active ((restored P L bg a ha d k φ ψ)) bg B i A p δ) ≤ (late m B) := inf_le_left
  have hs := (u.pilot.seeded u.seam hk).comp (tendsto_id.mono_left he)
  obtain ⟨C,hC⟩ := v.near
  obtain ⟨_,hs'⟩ := hs.recedes
  obtain ⟨_,ht⟩ := (hs.move hC).recedes
  have hu : Tendsto (Prod.snd ∘ w) (active ((restored P L bg a ha d k φ ψ)) bg B i A p δ) (𝓝 (lift y)) := hs'.target_limit
  have hv : Tendsto (P.restore L bg (i.val+1) ∘ w) (active ((restored P L bg a ha d k φ ψ)) bg B i A p δ) (𝓝 (lift y)) := ht.target_limit
  filter_upwards [hP.restore hc.symm hu hv hr,(u.pilot.reflect u.seam k).filter_mono he,
    hu.eventually hc.symm] with x hh hg hs
  have he : rayInput L bg i (a x.1) (((fun x => predictFrom k (φ x) (ψ x))) x.1) (conj x.2) = mirrorSample (w x) := by
    change lowerPoint i (L.jointPoint bg (a x.1) (conj x.2,predictFrom k (φ x.1) (ψ x.1) (conj x.2))) = _
    change _ = conj ∘ predictFrom k (φ x.1) (ψ x.1) x.2 at hg
    change ∀ j,L.dep j → bg j (conj ∘ predictFrom k (φ x.1) (ψ x.1) x.2) = _ at hs
    rw [hg,L.joint_mirror bg _ hs,mirror_lower]
    rfl
  change P.restore L bg (i.val+1) _ = star (P.restore L bg (i.val+1) (w x))
  rw [he,hh]
omit [l.NeBot] in
include hc hk u in
theorem Restoring.reflects (hP : P.Reflects y)
    (hr : ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),Reached P L bg a ha d k φ ψ B A p i δ) :
    ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in ((restored P L bg a ha d k φ ψ)).active bg B i A p δ,
      ((restored P L bg a ha d k φ ψ)).row i x.1 (conj x.2) = conj ∘ ((restored P L bg a ha d k φ ψ)).row i x.1 x.2 := by
  intro i
  filter_upwards [u.rows i,hr i] with δ hv hr
  exact hv.reflects hc hk u hP hr
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Variations.MirrorRow
section -- module Hilbert16.Flags.Variations.Origin
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
variable {φ ψ : β → ℂ → ι → ℂ} {P : Profile n ι} {k : ℕ} {a : β → α} {ha : Tendsto a m l}
open Profile Response Metric
open Asymptotics
public structure SolvedTrace (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι→ℂ)) → ℂ)
    (a : β → α) (m : Filter β) (B : ℝ) (y : ι → ℝ) (φ ψ : β → ℂ → ((ι→ℂ))) : Prop where
  seam : SeamJets m B y φ
  pilot : PilotTrace P m B φ ψ
  trace : ∀ᶠ x in late m B,∀ᶠ t:ℝ in 𝓝 x.2.re,P.solves (n+1) (L.jointPoint bg (a x.1) (t,φ x.1 t))
namespace SolvedTrace
variable (h : SolvedTrace P L bg a m B y φ ψ)
    (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p ≤ (d:ℝ)) (hk : d ≤ k)
    {q z : ℝ}
include h hc
theorem origin (hk' : 0 < k) : P.Origin bg y ((scene ((restored P L bg a ha d k φ ψ)) bg B ((fun x => predictFrom k (φ x) (ψ x))))) (φ ∘ Prod.fst) k := by
  let Q := fun x : β × ℂ => request k (φ x.1) x.2 (((fun x => predictFrom k (φ x) (ψ x))) x.1 x.2)
  refine ⟨ha.comp late.far,h.trace,h.pilot.seeded h.seam le_rfl,hk',
    .of_forall fun _ => rfl,.of_forall fun _ => rfl,?_⟩
  have hg := ArcCenters.near_background hc.analytic h.seam.limit
  filter_upwards [h.seam.regular,hg] with x hx hg
  change ((scene ((restored P L bg a ha d k φ ψ)) bg B ((fun x => predictFrom k (φ x) (ψ x))))).Reaches bg x (lift (Q x).center) (lift ((Q x).jets 0))
  have h₀ : lift (Q x).center = φ x.1 x.2.re := hx.2.self_of_nhds
  have h₁ : lift ((Q x).jets 0) = deriv (φ x.1) (x.2.re:ℂ) := by
    change Complexify.lift (retract (iteratedDeriv 1 _ _)) = _
    rw [living_jet hx.1 hx.2,iteratedDeriv_one]
  have he (j) : (fun t:ℝ => ((scene ((restored P L bg a ha d k φ ψ)) bg B ((fun x => predictFrom k (φ x) (ψ x))))).background x j t) = (bg j ∘ φ x.1) ∘ ofReal := by
    funext t
    change bg j (predictFrom k (φ x.1) (ψ x.1) t) = bg j (φ x.1 t)
    rw [predictFrom_axis]
  rw [h₀,h₁]
  refine ⟨fun _ _ => rfl,fun j _ => (congrFun (he j) x.2.re).symm,fun j hj => ?_⟩
  rw [he]
  exact ((hg j hj).differentiableAt.hasFDerivAt.comp_hasDerivAt _ hx.1.differentiableAt.hasDerivAt).comp_ofReal
include hk in
theorem shift [l.NeBot] (hd : 0 < d) : (((restored P L bg a ha d k φ ψ)).sample bg B).Shift ((scene ((restored P L bg a ha d k φ ψ)) bg B ((fun x => predictFrom k (φ x) (ψ x))))) d := by
  have hs := h.seam.draft (D:=(restored P L bg a ha d k φ ψ)) hd hc.analytic rfl
  obtain ⟨C,hC⟩ := (h.pilot.seeded h.seam hk).accurate
  refine (hs.sampling.retarget (U:=(scene ((restored P L bg a ha d k φ ψ)) bg B ((fun x => predictFrom k (φ x) (ψ x))))) hc.analytic rfl rfl (.of_forall fun _ _ _ => rfl)
    (.of_forall fun x j _ => Filter.Eventually.of_forall fun t => ?_) (IsBigO.of_bound C ?_)).2
  · change bg j (predictFrom k (φ x.1) (ψ x.1) t) = bg j (predict d (φ x.1) t)
    rw [predictFrom_axis,predict_axis]
  filter_upwards [hC] with x hx
  change ‖predictFrom k (φ x.1) (ψ x.1) x.2 - predict d (φ x.1) x.2‖ ≤ C*‖|x.2.im|^(d+3)‖
  rwa [Real.norm_of_nonneg (by positivity)]
include hA hp hd hk in
theorem active [l.NeBot] (hq : p < q) (hδ : 0 ≤ δ) (hz : δ < z) : (active ((restored P L bg a ha d k φ ψ)) bg B i A p δ) ≤ ((scene ((restored P L bg a ha d k φ ψ)) bg B ((fun x => predictFrom k (φ x) (ψ x))))).part A q i z := by
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < (d:ℝ) by linarith)
  have H := h.shift (ha:=ha) hc hk hd'
  obtain ⟨S⟩ := (h.seam.draft (D:=(restored P L bg a ha d k φ ψ)) hd' hc.analytic rfl).sampling.attains hc.analytic hc.symm
  have ht : Tendsto id (Deck.active ((restored P L bg a ha d k φ ψ)) bg B i A p δ) (late m B) := tendsto_id.mono_left inf_le_left
  have hw := (H.reindex ht).active (S.reindex ht) (by linarith [hc.fixed.large] : 0 ≤ A) hp hq hd
    hδ hz (TargetFamily.part_here («P»:=((restored P L bg a ha d k φ ψ)).sample bg B) (i:=i))
  exact le_inf inf_le_left (le_principal_iff.mpr hw)
end SolvedTrace
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Variations.Origin
section -- module Hilbert16.Flags.Variations.Secured
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
variable {φ ψ : β → ℂ → ι → ℂ} {P : Profile n ι} {k : ℕ} {a : β → α} {ha : Tendsto a m l}
open Profile Response Metric
variable {q : ℝ} {r : ℕ} [l.NeBot]
    (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p ≤ (d:ℝ))
public structure Secured (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι→ℂ)) → ℂ)
    (a : β → α) (ha : Tendsto a m l) (d k : ℕ) (φ ψ : β → ℂ → ((ι→ℂ))) (B A p : ℝ) (y : ι → ℝ) : Prop
    extends Restoring P L bg a ha d k φ ψ B A p y where
  reaches : ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),Reached P L bg a ha d k φ ψ B A p i δ
omit [l.NeBot] in
theorem secured_target {z : ℝ} (hz : (active ((restored P L bg a ha d k φ ψ)) bg B i A p δ) ≤ ((scene ((restored P L bg a ha d k φ ψ)) bg B ((fun x => predictFrom k (φ x) (ψ x))))).part A q i z)
    (hu : ∀ᶠ x in ((scene ((restored P L bg a ha d k φ ψ)) bg B ((fun x => predictFrom k (φ x) (ψ x))))).part A q i z,P.Accurate bg ((scene ((restored P L bg a ha d k φ ψ)) bg B ((fun x => predictFrom k (φ x) (ψ x))))) i r (max d r) x)
    (hg : P.Guarded L bg i (P.regained bg ((scene ((restored P L bg a ha d k φ ψ)) bg B ((fun x => predictFrom k (φ x) (ψ x))))) i) ((scene ((restored P L bg a ha d k φ ψ)) bg B ((fun x => predictFrom k (φ x) (ψ x))))).place (((scene ((restored P L bg a ha d k φ ψ)) bg B ((fun x => predictFrom k (φ x) (ψ x))))).part A q i z)) :
    AtTarget P L bg a ha d k φ ψ B A p i δ ∧ Reached P L bg a ha d k φ ψ B A p i δ := by
  have hu' := hu.filter_mono hz
  have he : (active ((restored P L bg a ha d k φ ψ)) bg B i A p δ) ≤ (late m B) := inf_le_left
  have ht := (late.height.mono_left he).abs
  rw [abs_zero] at ht
  have hc : P.Guarded L bg i (((restored P L bg a ha d k φ ψ)).raw bg i) Prod.snd (active ((restored P L bg a ha d k φ ψ)) bg B i A p δ) := Guarded.reindex (tendsto_id.mono_left hz) .rfl .rfl hg
  refine ⟨⟨hu'.mono fun _ h => ⟨_,h.1⟩,⟨1,?_⟩,hc⟩,?_⟩
  · filter_upwards [hu',ht.eventually_le_const one_pos] with x hx ht
    rw [one_mul]
    exact hx.2.trans (pow_le_pow_of_le_one (abs_nonneg _) ht (show d+3 ≤ max d r+3 by omega))
  filter_upwards [hu',ht.eventually_le_const one_pos] with x hx ht
  exact ⟨_,hx.1,hx.2.trans (pow_le_pow_of_le_one (abs_nonneg _) ht (show r+3 ≤ max d r+3 by omega))⟩
include hc hA hp hd in
theorem secure {bounds : ℝ → ℝ} (hq : p < q) (hr : P.Restorable L bg y A q r bounds) (hg : P.Guards L bg y A q bounds) :
    ∃ k₀ ≥ d,∀ k ≥ k₀,∀ {β : Type} {m : Filter β} {B : ℝ} {φ ψ : β → ℂ → ((ι→ℂ))}
      {a : β → α} (ha : Tendsto a m l),SolvedTrace P L bg a m (bounds B) y φ ψ → Secured P L bg a ha d k φ ψ (bounds B) A p y := by
  obtain ⟨s,hs,hr⟩ := hr (max d r)
  obtain ⟨t,ht,hg⟩ := hg
  refine ⟨max d (max s t),le_max_left ..,?_⟩
  intro k hk β m B₀ φ ψ a ha h
  let B := bounds B₀
  let D := restored P L bg a ha d k φ ψ
  let Q := D.scene bg B (fun x => predictFrom k (φ x) (ψ x))
  have hQ : P.Origin bg y Q (φ ∘ Prod.fst) k := h.origin hc (by omega)
  have hu (i : Fin (n+1)) : ∀ᶠ δ in 𝓝[>] (0:ℝ),AtTarget P L bg a ha d k φ ψ B A p i δ ∧
      Reached P L bg a ha d k φ ψ B A p i δ := by
    obtain ⟨z,hz,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
      ((hr (B:=B₀) Q _ (hQ.lower hs (by omega)) i).and (hg (B:=B₀) Q _ (hQ.lower ht (by omega)) i))).exists
    filter_upwards [TestPath.small_parameters (half_pos hz)] with δ hδ
    exact secured_target (h.active hc hA hp hd (by omega) hq hδ.1.le (hδ.2.trans_lt (half_lt_self hz))) h₁ h₂.2
  exact ⟨⟨h.seam,h.pilot,fun i => (hu i).mono fun _ h => h.1⟩,fun i => (hu i).mono fun _ h => h.2⟩
public def AdjacentGap (D : L.Deck m ι) (bg : Fin (n+1) → ((ι→ℂ)) → ℂ) (B A p : ℝ) :=
  ∀ i,i ≠ 0 → ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ t>0,∃ C,∀ᶠ x in D.overlap bg B i A p δ,
    ‖D.row i x.1 x.2-D.row (prev i) x.1 x.2‖ ≤ Real.exp (C-t*height i (D.raw bg i x))
include hc hA hp hd in
theorem Secured.toRows (hk : d ≤ k) (hu : Secured P L bg a ha d k φ ψ B A p y)
    (hv : Secured P L bg a ha d k φ ψ (B+1) A p y) (hs : P.Reflects y) (hg : ((restored P L bg a ha d k φ ψ)).AdjacentGap bg B A p) :
    ((restored P L bg a ha d k φ ψ)).Rows bg B A p d :=
  hu.toRestoring.toRows hc hA hp hd hk hv.toRestoring (hu.toRestoring.reflects hc hk hs hu.reaches) hg
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Variations.Secured
section -- module Hilbert16.Flags.Variations.AdjacentRows
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
variable {φ ψ : β → ℂ → ι → ℂ} {P : Profile n ι} {k : ℕ} {a : β → α} {ha : Tendsto a m l}
open Profile Response Metric
variable {q : ℝ} {r : ℕ} [l.NeBot]
    (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p ≤ (d:ℝ))
include hc hA hp hd
theorem adjacentRows {bounds : ℝ → ℝ} (hq : p < q) (hr : P.Gaps L bg y A q bounds) :
    ∃ k₀ ≥ d,∀ k ≥ k₀,∀ {β : Type} {m : Filter β} {B : ℝ} {φ ψ : β → ℂ → ((ι→ℂ))}
      {a : β → α} (ha : Tendsto a m l),SolvedTrace P L bg a m (bounds B) y φ ψ →
      (restored P L bg a ha d k φ ψ).AdjacentGap bg (bounds B) A p := by
  obtain ⟨s,hs,hr⟩ := hr
  refine ⟨max d s,le_max_left ..,?_⟩
  intro k hk β m B₀ φ ψ a ha h i hi
  let B := bounds B₀
  let D := restored P L bg a ha d k φ ψ
  let Q := D.scene bg B (fun x => predictFrom k (φ x) (ψ x))
  have hQ : P.Origin bg y Q (φ ∘ Prod.fst) k := h.origin hc (by omega)
  obtain ⟨z,hz,hg⟩ := (eventually_mem_nhdsWithin.and (hr (B:=B₀) Q _ (hQ.lower hs (by omega)) i hi)).exists
  filter_upwards [TestPath.small_parameters (half_pos hz)] with δ hδ
  have hv (j) : D.active bg B j A p δ ≤ Q.part A q j z :=
    h.active hc hA hp hd (by omega) hq hδ.1.le (hδ.2.trans_lt (half_lt_self hz))
  exact hg.mono (inf_le_inf (hv i) (hv (prev i)))
theorem restoredRows (hq : p < q) (hr : P.Restorable L bg y A q r)
    (hg : P.Guards L bg y A q) (hw : P.Gaps L bg y A q) (hP : P.Reflects y) :
    ∃ k₀ ≥ d,∀ k ≥ k₀,∀ {β : Type} {m : Filter β} {B : ℝ} {φ ψ : β → ℂ → ((ι→ℂ))}
      {a : β → α} (ha : Tendsto a m l),SolvedTrace P L bg a m B y φ ψ → SolvedTrace P L bg a m (B+1) y φ ψ →
      Secured P L bg a ha d k φ ψ B A p y ∧ (restored P L bg a ha d k φ ψ).Rows bg B A p d := by
  obtain ⟨s,hs,h₁⟩ := secure hc hA hp hd hq hr hg
  obtain ⟨t,ht,h₂⟩ := adjacentRows hc hA hp hd hq hw
  refine ⟨max s t,by omega,?_⟩
  intro k hk β m B φ ψ a ha h hu
  have hs := h₁ k (by omega) ha h
  exact ⟨hs,hs.toRows hc hA hp hd (by omega) (h₁ k (by omega) ha hu) hP (h₂ k (by omega) ha h)⟩
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Variations.AdjacentRows
section -- module Hilbert16.Flags.DeckCharge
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
omit [l.NeBot] in
include hg in
lemma scene_tiny {q : Filter (β × ℂ)} {v w : β → ℂ → ι → ℂ}
    (ha : Tendsto (D.scene bg B v).ord q (𝓝 (lift y))) (hb : Tendsto (D.scene bg B w).ord q (𝓝 (lift y)))
    {t C : ℝ} (ht : 0 < t) (he : ∀ᶠ x in q,‖(D.scene bg B w).ord x - (D.scene bg B v).ord x‖ ≤
      Real.exp (C-t*height i ((D.scene bg B v).point x))) :
    (D.scene bg B v).TinyMove (D.scene bg B w) q i := by
  refine ⟨rfl,rfl,fun j hj _ => ?_⟩
  obtain ⟨K,J,hJ,hK⟩ := ((hg _ hj).contDiffAt (n:=1)).exists_lipschitzOnWith
  refine ⟨t,ht,(K:ℝ)+C,?_⟩
  filter_upwards [he,ha.eventually hJ,hb.eventually hJ] with x hx ha hb
  have hh := hK.dist_le_mul _ hb _ ha
  rw [dist_eq_norm,dist_eq_norm] at hh
  refine hh.trans ?_
  rw [add_sub_assoc,Real.exp_add]
  exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) hx (norm_nonneg _) (Real.exp_pos _).le
omit [l.NeBot] in
include u hj in
lemma Rows.echo_gap : ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ t>0,∃ C,∀ᶠ x in ((D.overlap bg B i A p)) δ,
    ‖((D.echo bg B) i).ord x - ((D.echo bg B) (prev i)).ord x‖ ≤ Real.exp (C-t*height i (((D.echo bg B) i).point x)) := by
  filter_upwards [u.gap i hj,u.echo_same (i:=i),u.echo_same (i:=prev i)] with δ ht h₁ h₂
  obtain ⟨t,ht,C,h⟩ := ht
  refine ⟨t,ht,C,?_⟩
  filter_upwards [h,h₁.filter_mono (show ((D.overlap bg B i A p)) δ ≤ (D.active bg B i A p) δ from inf_le_left),
    h₂.filter_mono (show ((D.overlap bg B i A p)) δ ≤ ((D.sample bg B)).part A p (prev i) δ from inf_le_right)] with x hx h₁ h₂
  rwa [h₁.1,h₁.2,h₂.1]
include hg hs h u hM hA hp hd
lemma Rows.echo_damping : ∀ᶠ δ in 𝓝[>] (0:ℝ),
    (∃ t>0,∀ᶠ x in (D.active bg B i A p) δ,L.JetDamped i (((D.echo bg B) i).point x) t (defectSize 2 (((fun i => ((fun t => component (D.row t) j)) i ∘ Prod.fst)) i x) ((TargetFamily.place (D.sample bg B)) x))) ∧
    ∀ C : ℝ,0 ≤ C → ∀ᶠ x in (D.active bg B i A p) δ,defectSize 2 (((fun i => ((fun t => component (D.row t) j)) i ∘ Prod.fst)) i x) ((TargetFamily.place (D.sample bg B)) x) ≤ Real.exp (-C*height i (((D.echo bg B) i).point x)) := by
  filter_upwards [u.defect i j,u.priced hg hs h hM hA hp hd (i:=i),u.echo_same (i:=i)] with δ ht hK hY
  obtain ⟨t,ht,hh⟩ := ht
  refine ⟨⟨t,ht,?_⟩,fun C hC => ?_⟩
  · filter_upwards [hh,hY] with x hh he
    rw [he.2];exact hh
  filter_upwards [hh,hY,hK t ht C] with x hh he hK
  rw [he.2]
  refine (hh.exponential hK).trans (Real.exp_le_exp.mpr ?_)
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hC)
  change ((D.raw bg i x).1 i).re ≤ 1+((D.raw bg i x).1 i).re+costHeight i x.2
  have hcost : 0 ≤ costHeight i x.2 := by
    unfold costHeight
    split
    · exact le_rfl
    exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  linarith
include hj
lemma Rows.echo_tiny : ∀ᶠ δ in 𝓝[>] (0:ℝ),((D.echo bg B) i).TinyMove ((D.echo bg B) (prev i)) (((D.overlap bg B i A p)) δ) i := by
  filter_upwards [u.echo_gap hj,u.echo_cost hg hs h hM hA hp hd (i:=i),
    u.echo_cost hg hs h hM hA hp hd (i:=prev i)] with δ hh h₁ h₂
  have ht₁ : ((D.overlap bg B i A p)) δ ≤ (D.active bg B i A p) δ := inf_le_left
  have ht₂ : ((D.overlap bg B i A p)) δ ≤ ((D.sample bg B)).part A p (prev i) δ := inf_le_right
  obtain ⟨t,ht,C,hC⟩ := hh
  refine scene_tiny hg (h₁.2.2.1.mono_left ht₁) (h₂.2.2.1.mono_left ht₂) (C:=C) ht ?_
  exact hC.mono fun _ hv => (norm_sub_rev _ _).trans_le hv
theorem Rows.lower_charge : ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ t > (0:ℝ),∀ᶠ x in ((D.overlap bg B i A p)) δ,
    defectSize 2 (((fun i => ((fun t => component (D.row t) j)) i ∘ Prod.fst)) (prev i) x) ((TargetFamily.place (D.sample bg B)) x) ≤ Real.exp (-t*((D.echo bg B) i).depthCost i x) := by
  filter_upwards [u.echo_tiny hg hs h hM hA hp hd hj,u.echo_damping hg hs h hM hA hp hd j (i:=prev i),
    u.echo_cost hg hs h hM hA hp hd (i:=i)] with δ hh hD hC
  have ht₁ : ((D.overlap bg B i A p)) δ ≤ (D.active bg B i A p) δ := inf_le_left
  have ht₂ : ((D.overlap bg B i A p)) δ ≤ ((D.sample bg B)).part A p (prev i) δ := inf_le_right
  obtain ⟨t,ht,hD⟩ := hD.1
  obtain ⟨s,hs,hE⟩ := (hC.2.1.mono ht₁).charge hj (by positivity : 0 < t/8)
  refine ⟨s,hs,?_⟩
  filter_upwards [hh.covers (hC.1.mono ht₁),hD.filter_mono ht₂,hE] with x hx hh he
  exact he _ (hx.2.jet (prev_lt hj).le ht.le hh)
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckCharge
section -- module Hilbert16.Flags.DeckGate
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
include hg h u in
lemma Draft.regions : ∀ᶠ x in (late m B),ContinuousAt (D.seed x.1) ((TargetFamily.place (D.sample bg B)) x) ∧ ∀ i,ContinuousAt (L.rate ((TargetFamily.anchor (D.sample bg B)) x) ((TargetFamily.background (D.sample bg B)) x) i) x.2.re := by
  have hq : Tendsto (fun x => ((D.row (Fin.last n))) x.1 x.2.re) (late m B) (𝓝 (lift y)) :=
    (h.jets.value.comp late.axis).congr' (u.axis.mono fun _ hu => hu.2.eq_of_nhds.symm)
  have h₀ : L.Holo B 0 (fun _ _ => 0) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  filter_upwards [h.jets.smooth,u.axis,ArcCenters.near_background hg hq,(show Tendsto ((D.sample bg B)).anchor (late m B) l from D.far.comp late.far).eventually (L.holomorphic_strip B 0 0 (Fin.last n)),late.low]
    with x ht hx hg hf hl
  refine ⟨ht.continuousAt,fun i => ?_⟩
  have hj : AnalyticAt ℂ (L.jointPath ((TargetFamily.anchor (D.sample bg B)) x) bg i) ((x.2.re:ℂ),((D.row (Fin.last n))) x.1 x.2.re) := by
    refine L.jointPath_analytic (b := fun _ _ => 0) (fun j _ => hg j) (fun j _ _ => ?_)
    simpa only [point_zero] using (hf _ h₀ _ hl 0 (by simp)).2.2 j (Fin.le_last _)
  have hv : AnalyticAt ℝ (L.realPath ((TargetFamily.anchor (D.sample bg B)) x) ((TargetFamily.background (D.sample bg B)) x) i) x.2.re := by
    have hc : AnalyticAt ℂ (fun t => L.jointPath ((TargetFamily.anchor (D.sample bg B)) x) bg i (t,((D.row (Fin.last n))) x.1 t)) x.2.re :=
      hj.comp_of_eq (analyticAt_id.prod hx.1) rfl
    have hr := (reCLM.analyticAt _).comp ((hc.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt x.2.re))
    refine hr.congr ?_
    filter_upwards [hx.2] with t he
    change _ = (L.path ((TargetFamily.anchor (D.sample bg B)) x) (fun j => bg j ∘ D.seed x.1) i t).re
    rw [joint_path_comp]
    exact congrArg (fun w => (L.jointPath ((TargetFamily.anchor (D.sample bg B)) x) bg i (t,w)).re) he
  exact hv.deriv.continuousAt
omit [l.NeBot] in
include hg h in
lemma Draft.bg_jets {j} (hj : L.dep j) : RecedingJets (late m B) (bg j (lift y)) 2 (fun x => (TargetFamily.background (D.sample bg B)) x j) (TargetFamily.place (D.sample bg B)) := by
  have ht := h.jets.comp (hg j hj).restrictScalars.contDiffAt
  exact ⟨ht.smooth.mono fun _ hx => hx.of_le (by norm_num),ht.value,fun k hk hh => ht.jets k hk (by omega)⟩
variable (he : ε ∈ Ioc (0:ℝ) (1/5))
include hg hs h u he
lemma Draft.taper_at_seed (i : Fin (n+1)) : ∀ᶠ x in (late m B),L.TaperAt ((TargetFamily.anchor (D.sample bg B)) x) ((TargetFamily.background (D.sample bg B)) x) i ε B ((TargetFamily.place (D.sample bg B)) x) := by
  obtain ⟨Q,C,hr,hQ⟩ := h.sampling
  obtain ⟨S⟩ := hQ.attains hr hg hs univ_mem
  obtain ⟨M,hM⟩ := S.control B
  obtain ⟨R,_,hR⟩ := L.forward_estimate B M 2 1 (le_refl i)
  have hψ := h.jets
  have h₀ := ArcCenters.near_background hg hψ.value
  have ht := (show Tendsto ((D.sample bg B)).anchor (late m B) l from D.far.comp late.far).eventually (L.holomorphic_strip B M 2 i)
  filter_upwards [(show Tendsto ((D.sample bg B)).anchor (late m B) l from D.far.comp late.far).eventually (hR (1/8) (by norm_num)),((D.sample bg B)).lower,h.regions hg u,S.rates,S.matchAt,hM,
    (S.grows i).eventually_ge_atTop 4,h₀,ht] with x hx hl hh hr hS hm h₁ h₀ ht
  refine taper_at hl ⟨he.1,by linarith [he.2]⟩ h₁ (hh.2 i) fun hw => ?_
  have hs' : L.rate ((TargetFamily.anchor (D.sample bg B)) x) (S.test x) i (((D.sample bg B)).place x).re = ((D.sample bg B)).speed i x := hr i
  have hh' : ((D.sample bg B)).place x ∈ L.angularStrip ((TargetFamily.anchor (D.sample bg B)) x) (S.test x) i B 2 :=
    ⟨hl,by change _ ≤ 2/L.rate ((TargetFamily.anchor (D.sample bg B)) x) (S.test x) i (((D.sample bg B)).place x).re; rw [hs',le_div_iff₀ (show 0 < ((D.sample bg B)).speed i x by linarith)];exact hw⟩
  have hi := (hx _ hm _ hh').phase_error
  rw [hS.1.path,hs'] at hi
  refine ⟨?_,hi.trans ((mul_le_mul_of_nonneg_left hw (by norm_num)).trans_eq (by norm_num))⟩
  change ContinuousAt (L.path ((TargetFamily.anchor (D.sample bg B)) x) (fun i => bg i ∘ D.seed x.1) i) ((TargetFamily.place (D.sample bg B)) x)
  rw [joint_path_comp]
  have hA := (ht _ hm _ hl _ hh'.2).2.2
  rw [point_re_im] at hA
  have hj := L.jointPath_analytic (i:=i) (fun k _ => h₀ k) (fun k hk _ => hA k hk)
  exact hj.continuousAt.comp_of_eq (continuousAt_id.prodMk hh.1) rfl
include hM hA hp in
theorem Draft.tapers : ∀ᶠ x in (late m B),L.Tapers ((TargetFamily.anchor (D.sample bg B)) x) ((TargetFamily.background (D.sample bg B)) x) ε A B p ((TargetFamily.place (D.sample bg B)) x) := by
  rcases ((late m B)).eq_or_neBot with hm|hm
  · simp [hm]
  obtain ⟨Q,C,hr,hQ⟩ := h.sampling
  obtain ⟨_,T,_⟩ := hQ.fixedTest hr hg hs hM hA univ_mem 0 hp
  filter_upwards [T.taper_nesting he,eventually_all.mpr (h.taper_at_seed hg hs u he)] with x hx hg
  exact hx hg
include hM hA hp in
lemma Draft.gate_cap  :
    ∀ᶠ x in ((D.sample bg B)).belt i ε,JetCap 2 ((D.gates bg ε) x.1 i) ((TargetFamily.place (D.sample bg B)) x) ((|x.2.im|^(9))⁻¹) := by
  have hh := h.tapers hg hs u hM hA hp he
  obtain ⟨Q,C,hr,hQ⟩ := h.sampling
  obtain ⟨S⟩ := hQ.attains hr hg hs univ_mem
  have ht := S.junction_grade (i:=i) (y:=lift y) hh he.1
    (fun j hj => (h.bg_jets hg hj))
  obtain ⟨C',hD,hd⟩ := ht.cap (.of_forall fun x => by
    have h := L.taper_range ((TargetFamily.anchor (D.sample bg B)) x) ((TargetFamily.background (D.sample bg B)) x) i ε ((TargetFamily.place (D.sample bg B)) x)
    exact (Real.norm_of_nonneg h.1).trans_le h.2)
  filter_upwards [hd,TargetFamily.belt_prop (i:=i) hh,
    (((late.height (B:=B) (m:=m)).abs.const_mul C').eventually_le_const (by simp : C'*|(0:ℝ)| < 1)).filter_mono TargetFamily.belt_le] with x hx hh hu
  have hv : 0 < |x.2.im| := by
    apply abs_pos.mpr
    intro he
    have ht := hh.2.2.2.1
    rw [show (((D.sample bg B)).place x).im = x.2.im from rfl,he,abs_zero,zero_mul] at ht
    linarith
  refine hx.weaken ?_
  change C'*((|x.2.im|⁻¹)^4)^2 ≤ (|x.2.im|^(4*2+1))⁻¹
  rw [← pow_mul,inv_pow,pow_succ |x.2.im| (4*2),mul_inv_rev]
  exact mul_le_mul_of_nonneg_right (by rw [← one_div,le_div_iff₀ hv];exact hu) (by positivity)
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckGate
section -- module Hilbert16.Flags.BandMirror
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+4 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
variable (hR : RealLayers U y)
  (hr : ∀ᶠ x in m,φ x (conj (P.atHeight v x)) = conj ∘ φ x (P.atHeight v x))
include hg hs hp hi ha hb hv hM hA h₂ hd hf
theorem Data.layer_unique : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,∀ t,
    ‖t‖ ≤ (TargetFamily.discSize (P.scene bg (P.provision bg w U.root φ (d+2)) v) (d+3)) x → ((fun i x t => L.trialField bg (lift w) (Tree.centerRow U i) (P.input bg (P.provision bg w U.root φ (d+2)) x t))) i x ((P.atHeight v) x) t = 0 → t = (P.adjustment bg w φ U) i (d+2) x ((P.atHeight v) x) := by
  rcases (Fin.le_last i).eq_or_lt with rfl|hj
  · refine .of_forall fun δ => ?_
    filter_upwards [ha.last_layer hg hs hp hi hb hv h₂ (by linarith : p+3 ≤ (d:ℝ)) δ] with x hx t ht he
    have hp : dist (seed ((P.equation bg w U.root φ) x) (d+2) ((P.atHeight v) x)+t) (seed ((P.equation bg w U.root φ) x) (d+2) ((P.atHeight v) x)) ≤ |((P.atHeight v) x).im|^((d+2)+1) := by
      rw [dist_eq_norm,add_sub_cancel_left];exact ht
    simp only [trialField,P.layer_trial,U.centerRow_last] at he
    have hh := hx.1.2.2 _ hp he
    rw [← P.layerShift_last,layerShift] at hh
    exact add_left_cancel hh
  obtain ⟨S,hS⟩ := hf i hj
  filter_upwards [ha.layer_disc hg hs hp hi hb hv hM hA h₂ (by linarith : p ≤ (d:ℝ)) hj hS] with δ hd
  filter_upwards [hd.2 0] with x hx t ht he
  exact hx.trial.injOn (mem_closedBall_zero_iff.mpr ht) (mem_closedBall_zero_iff.mpr hx.inside.le) (he.trans hx.zero.symm)
omit hM hA h₂ hd hf in
include hr hR in
lemma Data.trial_mirror : ∀ᶠ x in m,((fun x => seed ((P.equation bg w U.root φ) x) (d+2))) x (conj ((P.atHeight v) x)) = conj (((fun x => seed ((P.equation bg w U.root φ) x) (d+2))) x ((P.atHeight v) x)) ∧
    (∀ j,L.dep j → (TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x j (conj ((P.atHeight v) x)) = conj ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x j ((P.atHeight v) x))) ∧
    ∀ i t,‖t‖ ≤ (TargetFamily.discSize (P.scene bg (P.provision bg w U.root φ (d+2)) v) (d+3)) x → ((fun i x t => L.trialField bg (lift w) (Tree.centerRow U i) (P.input bg (P.provision bg w U.root φ (d+2)) x t))) i x (conj ((P.atHeight v) x)) (conj t) = conj (((fun i x t => L.trialField bg (lift w) (Tree.centerRow U i) (P.input bg (P.provision bg w U.root φ (d+2)) x t))) i x ((P.atHeight v) x) t) := by
  have ht := (ha.provision_recedes hg hs hp.outer.profile hi hv hb 0 (d+2)).value
  have hv' : Tendsto (TargetFamily.discSize (P.scene bg (P.provision bg w U.root φ (d+2)) v) (d+3)) m (𝓝 0) := by
    refine (depth_decay hv (by omega : 0 < d+3)).congr' (.of_forall fun x => ?_)
    simp only [TargetFamily.discSize,scene,atHeight,point_im,depthRadius]
  have hu : Tendsto Prod.snd (discs m (TargetFamily.discSize (P.scene bg (P.provision bg w U.root φ (d+2)) v) (d+3))) (𝓝 (0:ℂ)) := squeeze_zero_norm' discs.width (hv'.comp discs.base)
  have hq := (ht.comp (discs.base (r:=(TargetFamily.discSize (P.scene bg (P.provision bg w U.root φ (d+2)) v) (d+3))))).add (hu.smul_const (lift w))
  rw [zero_smul,add_zero] at hq
  filter_upwards [(ha.vertical hg hs hp.outer.profile hi hv).real,hr,ht.eventually hs,discs.every.mp (hq.eventually (hs.and hR))]
      with x hg hr hs hh
  have hg := seed_reflect (d:=d+2) hg
  have hw : (P.provision bg w U.root φ (d+2)) x (conj ((P.atHeight v) x)) = conj ∘ (P.provision bg w U.root φ (d+2)) x ((P.atHeight v) x) := by
    unfold provision prolong
    rw [hg,hr]
    exact move_reflect _ _ _
  refine ⟨hg,fun j hj => (congrArg (bg j) hw).trans (hs j hj),fun i t ht => ?_⟩
  obtain ⟨hs,hR⟩ := hh t ht
  simp only [trialField,input,L.joint_trial,hw,move_reflect]
  simp only [comp_apply] at hs hR
  rw [L.joint_mirror bg _ hs]
  exact hR _ i
include hr hR in
theorem Data.layer_mirror : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,
    (P.layerShift bg w φ U) i (d+2) x (conj ((P.atHeight v) x)) = conj ((P.layerShift bg w φ U) i (d+2) x ((P.atHeight v) x)) := by
  filter_upwards [ha.layer_unique hg hs hp hi hb hv hM hA h₂ hd hf (i:=i),
    ha.all_layers hg hs hp hi hb hv hM hA h₂ (by linarith : p+3 ≤ (d:ℝ)) hf i] with δ hu he
  filter_upwards [hu,he,(ha.trial_mirror (d:=d) hg hs hp hi hb hv hR hr).filter_mono TargetFamily.part_le] with x hu he hr
  rw [layerShift,layerShift,map_add,hr.1]
  rw [scene_input] at he
  exact congrArg _ (nearestZero.reflect he.1 he.2 hu (hr.2.2 i))
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.BandMirror
section -- module Hilbert16.Flags.MasterMirror
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
    {a : α} {b : Fin (n+1) → ℂ → ℂ} {ε A B p : ℝ} {z : ℂ} {i : Fin (n+1)}
variable {s : Fin (n+1) → ℂ → ℂ} {g : ℂ → ℂ}
lemma gate_mirror (hb : ∀ j,L.dep j → b j (conj z) = conj (b j z)) : (L.gates a b ε) i (conj z) = (L.gates a b ε) i z := by
  simp only [gates,taper,taperValue,cosine,L.path_conj _ hb,conj_im,conj_re,abs_neg,neg_eq_zero,Real.cos_neg]
theorem Tapers.mirror (h : L.Tapers a b ε A B p z) (hg : g (conj z) = conj (g z))
    (hb : ∀ j,L.dep j → b j (conj z) = conj (b j z))
    (hs : ∀ i,z ∈ (L.targetActive a b A B p) i (5*ε) → s i (conj z) = conj (s i z)) :
    fullBlend (L.gates a b ε) s g 0 (conj z) = conj (fullBlend (L.gates a b ε) s g 0 z) := by
  have ht (u : ℕ) : u ≤ n+1 → (∀ j,u ≤ j.val → (L.gates a b ε) j z ≠ 1) →
      stageBlend (L.gates a b ε) s g 0 u (conj z) = conj (stageBlend (L.gates a b ε) s g 0 u z) := by
    induction u with
    | zero => exact fun _ _ => hg
    | succ u ih =>
      intro hu ht
      let i : Fin (n+1) := ⟨u,hu⟩
      have hi (he : (L.gates a b ε) i z ≠ 0) : s i (conj z) = conj (s i z) := by
        have h₁ := h.enters (i:=i) fun hh => he hh.eq_of_nhds
        exact hs i ⟨h.within _ h₁,fun j hj hh => ht _ hj ((h.gates j).inside hh).eq_of_nhds⟩
      change stageBlend (L.gates a b ε) s g 0 (i.val+1) (conj z) = conj (stageBlend (L.gates a b ε) s g 0 (i.val+1) z)
      rw [stageBlend_next _ _ _ _ _ (Nat.zero_le _),mixture,mixture,gate_mirror hb]
      by_cases hc : (L.gates a b ε) i z = 1
      · simp only [hc,one_smul,add_sub_cancel]
        exact hi (hc ▸ one_ne_zero)
      have hh := ih (by omega) fun j hj => by
        rcases hj.eq_or_lt with he|he
        · rw [show j=i by exact Fin.ext he.symm];exact hc
        exact ht _ he
      change stageBlend (L.gates a b ε) s g 0 i.val (conj z) = _ at hh
      by_cases hc : (L.gates a b ε) i z = 0
      · simp only [hc,zero_smul,add_zero];exact hh
      rw [hi hc,hh,real_smul,real_smul,map_add,map_mul,map_sub,conj_ofReal]
  exact ht _ le_rfl (fun j hj => (j.isLt.not_ge hj).elim)
end Hilbert16.Flags.Layout
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+4 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
variable (hR : RealLayers U y)
  (hr : ∀ᶠ x in m,φ x (conj (P.atHeight v x)) = conj ∘ φ x (P.atHeight v x))
include hg hs hp hi ha hb hv hM hA h₂ hd hf
include hR hr
theorem Data.master_mirror :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in m,P.joined bg w φ U (d+2) ε 0 x (conj ((P.atHeight v) x)) =
      conj ∘ P.joined bg w φ U (d+2) ε 0 x ((P.atHeight v) x) := by
  have hL := eventually_all.mpr fun j => ha.layer_mirror (i:=j) hg hs hp hi hb hv hM hA h₂ hd hf hR hr
  filter_upwards [taper_width.eventually hL,TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hh he
  filter_upwards [ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) he,
    ha.trial_mirror (d:=d) hg hs hp hi hb hv hR hr,hr,eventually_all.mpr fun j => eventually_inf_principal.mp (hh j)]
      with x ht hs hr hh
  have hW : ((P.switched bg w φ U (d+2))) ε 0 x (conj ((P.atHeight v) x)) = conj (((P.switched bg w φ U (d+2))) ε 0 x ((P.atHeight v) x)) := ht.mirror hs.1 hs.2.1 hh
  unfold joined prolong
  rw [hW,hr,move_reflect]
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.MasterMirror
section -- module Hilbert16.Flags.DeckStage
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
include hg hs h u hM hA hp
variable (he : ε ∈ Ioc (0:ℝ) (1/5))
include he in
lemma Draft.axis : ∀ᶠ x in (late m B),∀ t,(D.shift bg) ε t x.1 =ᶠ[𝓝 (x.2.re:ℂ)] ((D.row (Fin.last n))) x.1 ∧
    (D.shift bg) ε t x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] D.seed x.1 ∘ ofReal := by
  filter_upwards [late.axis.eventually (h.tapers hg hs u hM hA hp he),u.axis] with x hx hs t
  have hu : (D.shift bg) ε t x.1 =ᶠ[𝓝 (x.2.re:ℂ)] ((D.row (Fin.last n))) x.1 := by
    filter_upwards [eventually_all.mpr fun j => (hx.axis rfl (fun i => component (D.row i) j x.1) (component D.seed j x.1)).2 t]
      with v hv
    exact funext hv
  exact ⟨hu,(hu.comp_tendsto continuous_ofReal.continuousAt.tendsto).trans hs.2⟩
include he in
lemma Draft.own (i : Fin (n+1)) : ∀ᶠ x in D.active bg B i A p (ε/4),(D.shift bg) ε (i.val+1) x.1 =ᶠ[𝓝 x.2] D.row i x.1 := by
  refine eventually_inf_principal.mpr ?_
  filter_upwards [h.tapers hg hs u hM hA hp he] with x hx hi
  exact (eventually_all.mpr fun j => hx.own (fun q => component (D.row q) j x.1) (component D.seed j x.1) hi).mono fun _ hh => funext hh
lemma Draft.mirror : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in (late m B),(D.shift bg) ε 0 x.1 (conj x.2) = conj ∘ (D.shift bg) ε 0 x.1 x.2 := by
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/5),
    ArcCenters.taper_width.eventually (eventually_all.mpr u.regular)] with ε he hr
  filter_upwards [h.tapers hg hs u hM hA hp he,h.symmetric,h.jets.value.eventually hs,
    eventually_all.mpr fun i => eventually_inf_principal.mp (hr i)] with x ht hv hb hh
  have hw (j) (hj : L.dep j) : (TargetFamily.background (D.sample bg B)) x j (conj x.2) = conj ((TargetFamily.background (D.sample bg B)) x j x.2) := by
    change bg j (D.seed x.1 (conj x.2)) = _
    rw [hv]
    exact hb j hj
  exact funext fun j => ht.mirror (s:=fun i => component (D.row i) j x.1) (g:=component D.seed j x.1)
    (congrFun hv j) hw (fun i hi => congrFun (hh i hi).2 j)
lemma Draft.near : ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ C ≥ 0,∀ᶠ x in (late m B),∀ t,D.protectedAt bg B A p t x →
    ‖(D.shift bg) ε t x.1 x.2 - D.seed x.1 x.2‖ ≤ C*|x.2.im|^(d+3) := by
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/5),
    ArcCenters.taper_width.eventually (eventually_all.mpr u.near)] with ε he hr
  choose C hc using hr
  let K := ∑ i,|C i|
  have hk : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ht (i) : C i ≤ K := (le_abs_self _).trans (Finset.single_le_sum (f:=fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨K,hk,?_⟩
  filter_upwards [h.tapers hg hs u hM hA hp he,eventually_all.mpr fun i => eventually_inf_principal.mp (hc i)] with x hx hh t hu
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  exact hx.near (fun i => component (D.row i) j x.1) (component D.seed j x.1) (by positivity)
    (fun i hi => (norm_le_pi_norm (D.row i x.1 x.2 - D.seed x.1 x.2) j).trans
      ((hh i hi).trans (mul_le_mul_of_nonneg_right (ht i) (by positivity)))) hu
theorem Draft.stages : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ t (s : Filter (β × ℂ)) (hm : Tendsto id s (late m B)),
    (∀ᶠ x in s,D.protectedAt bg B A p t x) →
    (((D.stage bg B) ε t).reindex hm).Sampling bg y d ∧ (((D.sample bg B)).reindex hm).Shift (((D.stage bg B) ε t).reindex hm) d := by
  filter_upwards [h.near hg hs u hM hA hp,TestPath.small_parameters (by norm_num : (0:ℝ)<1/5)] with ε ht he t s hm hu
  obtain ⟨C,_,ht⟩ := ht
  refine (h.sampling.reindex hm).retarget hg rfl rfl (.of_forall fun _ _ _ => rfl) ?_ (IsBigO.of_bound C ?_)
  · filter_upwards [hm.eventually (h.axis hg hs u hM hA hp he)] with x hx j _
    exact (hx t).2.fun_comp (bg j)
  filter_upwards [hm.eventually ht,hu] with x ht hu
  change ‖(D.shift bg) ε t x.1 x.2 - D.seed x.1 x.2‖ ≤ C*‖|x.2.im|^(d+3)‖
  rw [Real.norm_of_nonneg (by positivity)]
  exact ht t hu
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckStage
section -- module Hilbert16.Flags.DeckGap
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
public def zone (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (B : ℝ) (i : Fin (n+1)) (A p : ℝ) :=
  late m B ⊓ 𝓟 {x | x.2 ∈ L.targetZone (D.a x.1) (background bg D.seed x.1) A B p i}
omit [l.NeBot] [Fintype ι] in
lemma zone.here : ∀ᶠ x in (D.zone bg B i A p),(TargetFamily.place (D.sample bg B)) x ∈ L.targetZone ((TargetFamily.anchor (D.sample bg B)) x) ((TargetFamily.background (D.sample bg B)) x) A B p i :=
  eventually_inf_principal.mpr (.of_forall fun _ h => h)
variable (hj : i ≠ 0)
include hg hs h u hM hA hp hj
lemma Draft.shift_gap : ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ t>0,∃ C,∀ᶠ x in (D.zone bg B i A p),
    ‖(((D.stage bg B)) ε 0).ord x - (((D.stage bg B)) ε (i.val+1)).ord x‖ ≤ Real.exp (C-t*height i ((((D.stage bg B)) ε (i.val+1)).point x)) := by
  filter_upwards [ArcCenters.taper_width.eventually (u.gap i hj),
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hh he
  obtain ⟨t,ht,C,hC⟩ := hh
  refine ⟨t,ht,C,eventually_inf_principal.mpr ?_⟩
  filter_upwards [h.tapers hg hs u hM hA hp he,TargetFamily.of_overlap hC] with x ht hC hx
  let s := fun j q => component (D.row q) j x.1
  let g := fun j => component D.seed j x.1
  by_cases hh : ∀ q,i < q → D.gates bg ε x.1 q =ᶠ[𝓝 x.2] 0
  · have hw : D.shift bg ε (i.val+1) x.1 x.2 = D.row i x.1 x.2 :=
      funext fun j => (fullBlend_own (s j) (g j) hh).eq_of_nhds
    have hZ : (((D.stage bg B)) ε (i.val+1)).point x = D.raw bg i x := by
      rw [stage,scene_point,point,hw];rfl
    rw [hZ]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun j => ?_
    change ‖fullBlend (L.gates ((TargetFamily.anchor (D.sample bg B)) x) ((TargetFamily.background (D.sample bg B)) x) ε) (s j) (g j) 0 ((TargetFamily.place (D.sample bg B)) x) - fullBlend (L.gates ((TargetFamily.anchor (D.sample bg B)) x) ((TargetFamily.background (D.sample bg B)) x) ε) (s j) (g j) (i.val+1) ((TargetFamily.place (D.sample bg B)) x)‖ ≤ _
    obtain he|⟨h₁,h₂,he,hb⟩ := ht.gap (s j) (g j) hx hj
    · exact (by rw [he.eq_of_nhds,sub_self,norm_zero];positivity)
    rw [he.eq_of_nhds,hb.eq_of_nhds]
    apply mixture_near (L.taper_range ((TargetFamily.anchor (D.sample bg B)) x) ((TargetFamily.background (D.sample bg B)) x) i ε ((TargetFamily.place (D.sample bg B)) x))
    · rw [sub_self,norm_zero];positivity
    rw [norm_sub_rev]
    exact (norm_le_pi_norm (D.row i x.1 x.2 - D.row (prev i) x.1 x.2) j).trans (hC h₁ h₂)
  obtain h₀|⟨q,hq⟩ := highest_cases (D.gates bg ε x.1) x.2
  · exact (hh fun j _ => h₀ j).elim
  have hi : i < q := lt_of_not_ge fun h => hh fun j hj => hq.2 _ (h.trans_lt hj)
  have hw : (((D.stage bg B)) ε 0).ord x = (((D.stage bg B)) ε (i.val+1)).ord x := funext fun j =>
    ((ht.mixture_at (s j) (g j) hq (Nat.zero_le _)).trans (ht.mixture_at (s j) (g j) hq hi).symm).eq_of_nhds
  rw [hw,sub_self,norm_zero]
  positivity
include hd
theorem Draft.protected_gap : ∀ᶠ ε in 𝓝[>] (0:ℝ),
    (((D.stage bg B)) ε (i.val+1)).TinyMove (((D.stage bg B)) ε 0) (D.zone bg B i A p) i ∧ (((D.stage bg B)) ε (i.val+1)).CoordinateBudget (D.zone bg B i A p) i := by
  have hz : ∀ᶠ x in (D.zone bg B i A p),(TargetFamily.place (D.sample bg B)) x ∈ L.targetZone ((TargetFamily.anchor (D.sample bg B)) x) ((TargetFamily.background (D.sample bg B)) x) A B p i := zone.here
  have h₀ : Tendsto id (D.zone bg B i A p) (late m B) := tendsto_id.mono_left inf_le_left
  obtain ⟨S⟩ := (h.sampling.reindex h₀).attains hg hs
  filter_upwards [h.shift_gap hg hs u hM hA hp hj,h.stages hg hs u hM hA hp] with ε ht ha
  obtain ⟨⟨Q,C,hq,hQ⟩,hU⟩ := ha (i.val+1) (D.zone bg B i A p) h₀ (hz.mono fun _ h => Or.inr ⟨i,rfl,h⟩)
  obtain ⟨⟨V,_,hr,hR⟩,_⟩ := ha 0 (D.zone bg B i A p) h₀ (.of_forall fun _ => Or.inl rfl)
  have hy := hU.zone S (by linarith [hM.large] : 0 ≤ A) hp (lt_add_one _) (by linarith : p ≤ (d:ℝ)) hz
  have hb := hQ.budget_zone hq hg hs hM hA (by linarith : 2 ≤ p+1) (hy.mono fun _ h => h.1)
  obtain ⟨t,ht,_,he⟩ := ht
  exact ⟨scene_tiny hg (hq.target_limit.congr' hQ.target) (hr.target_limit.congr' hR.target) ht he,hb.large,hb.growth⟩
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckGap
section -- module Hilbert16.Flags.CostDisc
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.TargetFamily
open Transfer
variable {α β Y : Type} {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} (P : L.TargetFamily m B (Y:=Y)) (i : Fin (n+1)) (x : β)
variable {P i x} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] {bg : Fin (n+1) → Y → ℂ}
  {d : ℕ} {K J : Set Y} {Q : L.TargetFamily m B (Y:=Y)}
theorem MotionGap.depth (h : P.MotionGap Q (P.heightPow d)) (S : P.Attains bg K) (T : Q.Attains bg J)
    (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2)
    (ht : Tendsto (fun x => (P.place x).im) m (𝓝 0)) :
    ∀ᶠ x in m,P.depthCost i x/4 ≤ Q.depthCost i x := by
  have hf := S.forward_bounds hw
  have hd := (hf.constant (δ:=P.speed i * P.heightPow d) i).trans_tendsto (hf.height_loss hw ht d)
  have ha := ((h.path_difference S hw hd le_rfl).trans_tendsto hd).norm
  rw [norm_zero] at ha
  filter_upwards [ha.eventually_le_const (Real.log_pos (by norm_num : (1:ℝ)<2)),
    (h.speed_ratio S T hd).eventually_le_const (by norm_num : (1:ℝ)<2),
    (S.grows i).eventually_gt_atTop 0,(T.grows i).eventually_gt_atTop 0] with x ha hh hs ht
  rw [Pi.sub_apply,norm_sub_rev] at ha
  have hm : ‖(P.point x).1 i‖ ≤ 2*‖(Q.point x).1 i‖ := double_exp_norm ha
  have hu := mul_le_mul hm ((div_le_iff₀ hs).mp hh) ht.le (by positivity)
  rw [depthCost,depthCost,div_div,div_le_div_iff₀ (by positivity) ht]
  linarith
end Hilbert16.Flags.Layout.TargetFamily
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+4 ≤ (d:ℝ))
include hg hs hp hi ha hb hv
theorem Data.cost_disc {u : β → ℝ} (hr : Tendsto u m (𝓝 0))
    (hR : ∀ᶠ x in m,u x ≤ |v x|^(k+3)) {δ : ℝ} :
    ∀ᶠ x in surround ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) (P.atHeight v) u,((P.scene bg (P.provision bg w U.root φ (d+2)) v)).depthCost i x.1/4 ≤
      ((ha.disc hb v hr).scene bg ((P.provision bg w U.root φ (d+2)) ∘ Prod.fst) (im ∘ Prod.snd)).depthCost i x := by
  have hd' : 0 < d+2 := by omega
  obtain ⟨S⟩ := ha.provision_attains hg hs hp.outer.profile hi hb hv hd'
  obtain ⟨Q⟩ := ha.disc_attains hg hs hp.outer.profile hi hb hv hr hd'
  have hD := ha.provision_gap (d:=d+2) (k:=k) (R:=1) hg hs hp.outer.profile hi hb hv hr
    (hR.mono fun _ h => h.trans_eq (one_mul _).symm)
  have h₀ : Tendsto id (surround ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) (P.atHeight v) u) (surround m (P.atHeight v) u) := tendsto_id.mono_left (surround.mono_base TargetFamily.part_le)
  have h₁ : Tendsto Prod.fst (surround m (P.atHeight v) u) m := surround.base
  have h₂ : Tendsto Prod.fst (surround ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) (P.atHeight v) u) ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) := surround.base
  have hh := h₂.eventually (TargetFamily.part_here (P:=(P.scene bg (P.provision bg w U.root φ (d+2)) v)) (A:=A) (p:=p) (i:=i) (δ:=δ))
  have hs : Tendsto (fun x => (((P.scene bg (P.provision bg w U.root φ (d+2)) v)).place x).im) m (𝓝 0) := by simpa only [scene,atHeight,point_im] using hv
  exact (hD.reindex h₀).depth ((S.backOne.reindex h₁).reindex h₀) (Q.reindex h₀)
    (i:=i) (hh.mono fun _ h => h.1.1.2.1) ((hs.comp h₁).comp h₀)
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.CostDisc
section -- module Hilbert16.Flags.DeckDisc
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
open Metric
public def projectDisc (x : (β × ℂ) × ℂ) : β × ℂ := (x.1.1,x.2)
public def radius (k : ℕ) (x : β × ℂ) := |x.2.im|^(k+3)
public def halo (m : Filter β) (B : ℝ) (k : ℕ) := surround (late m B) Prod.snd (radius k)
lemma radius.zero : Tendsto (radius k) (late m B) (𝓝 0) := by
  have ht := (late.height (m:=m) (B:=B)).abs.pow (k+3)
  rw [abs_zero,zero_pow (by omega)] at ht
  exact ht
lemma late.disc {r : β × ℂ → ℝ} (hr : Tendsto r (late m B) (𝓝 0)) :
    Tendsto projectDisc (surround (late m B) Prod.snd r) (late m (B+1)) := by
  refine late.arrives (late.far.comp surround.base) ?_ (surround.height hr late.height)
  filter_upwards [surround.base.eventually late.low,(surround.tilt (z:=Prod.snd) hr).eventually_const_le (by norm_num : (-1:ℝ) < 0)]
    with x hl ht
  linarith
lemma halo.proj : Tendsto projectDisc (halo m B k) (late m (B+1)) := late.disc radius.zero
lemma halo.root : Tendsto Prod.fst (halo m B k) (late m B) := surround.base
private lemma real_dist (a b : ℂ) : dist (a.re:ℂ) (b.re:ℂ) ≤ dist a b := by
  simp only [dist_eq_norm,← ofReal_sub,norm_real,Real.norm_eq_abs]
  exact abs_re_le_norm (a-b)
private lemma real_close {u t : ℂ} {s : ℝ} (h : dist u t ≤ s) :
    (u.re:ℂ) ∈ closedBall t (|t.im|+s) := by
  refine (dist_triangle _ (t.re:ℂ) _).trans ?_
  have ht : dist (t.re:ℂ) t = |t.im| := by
    rw [dist_comm,dist_eq_norm,DiscEstimate.vertical_norm]
  linarith [real_dist u t]
variable [l.NeBot] {M:ℝ}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (h : D.Draft bg B y d) (u : D.Rows bg B A p d)
  (h' : D.Draft bg (B+1) y d) (u' : D.Rows bg (B+1) A (p+1) d)
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p+4 ≤ (d:ℝ)) (hk : p ≤ (k:ℝ))
omit [l.NeBot] in
include hg h' in
lemma Draft.disc {r : β × ℂ → ℝ} (hr : Tendsto r (late m B) (𝓝 0)) {j} (hj : L.dep j) :
    ∀ᶠ x in (late m B), ∀ t ∈ closedBall x.2 (r x), ∀ v ∈ closedBall x.2 (r x),
      ‖(TargetFamily.background (D.sample bg B)) x j t - (TargetFamily.background (D.sample bg B)) x j v‖ ≤ ‖t-v‖ := by
  have hj := h'.bg_jets hg hj
  have h₀ : ∀ᶠ t in surround (late m B) Prod.snd r,
      DifferentiableAt ℝ ((TargetFamily.background (D.sample bg B)) t.1 j) t.2 ∧ ‖fderiv ℝ ((TargetFamily.background (D.sample bg B)) t.1 j) t.2‖ ≤ 1 := by
    filter_upwards [(late.disc hr).eventually hj.smooth,(late.disc hr).eventually ((hj.jets 1 one_pos (by omega)).eventually_le_const one_pos)] with t hx hq
    rw [norm_iteratedFDeriv_one] at hq
    exact ⟨hx.differentiableAt (by norm_num),hq⟩
  filter_upwards [surround.every.mp h₀] with x hx t ht v hv
  have he := (convex_closedBall x.2 (r x)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (fun w hw => (hx w hw).1) (fun w hw => (hx w hw).2) hv ht
  simpa only [one_mul] using he
omit [l.NeBot] in
include hg h' in
lemma Draft.flip {j} (hj : L.dep j) :
    ∀ᶠ t in halo m B k,
      ‖(TargetFamily.background (D.sample bg B)) t.1 j t.2 - (TargetFamily.background (D.sample bg B)) t.1 j t.1.2‖ ≤ ((radius k (β:=β))) t.1 ∧
      ‖(TargetFamily.background (D.sample bg B)) t.1 j t.2.re - (TargetFamily.background (D.sample bg B)) t.1 j t.1.2.re‖ ≤ ((radius k (β:=β))) t.1 := by
  have hr' : Tendsto (fun x => |x.2.im|+((radius k (β:=β))) x) (late m B) (𝓝 0) := by
    simpa only [comp_apply,abs_zero,zero_add] using (late.height (m:=m) (B:=B)).abs.add (radius.zero (k:=k))
  have ht := h'.disc hg hr' hj
  refine surround.every.mpr ?_
  filter_upwards [ht] with x hx w hw
  have hh := dist_nonneg.trans hw
  have hu : dist w (x.2) ≤ |(x.2).im|+((radius k (β:=β))) x := hw.trans (le_add_of_nonneg_left (abs_nonneg _))
  have he := hx _ hu _ (mem_closedBall_self (add_nonneg (abs_nonneg _) hh))
  have hf := hx _ (real_close hw) _ (real_close (by rw [dist_self];exact hh : dist (x.2) (x.2) ≤ ((radius k (β:=β))) x))
  rw [← dist_eq_norm w] at he
  rw [← dist_eq_norm (w.re:ℂ)] at hf
  exact ⟨he.trans hw,hf.trans ((real_dist _ _).trans hw)⟩
omit [l.NeBot] in
include hg h' in
lemma Draft.motion : ((TargetFamily.reindex (TargetFamily.backOne (D.sample bg B)) (halo.root (k:=k)))).MotionGap (TargetFamily.reindex (D.sample bg (B+1)) (halo.proj (k:=k))) (((TargetFamily.reindex (TargetFamily.backOne (D.sample bg B)) (halo.root (k:=k)))).heightPow k) := by
  have ht : ∀ t : (β × ℂ) × ℂ,((radius k (β:=β))) t.1 = 1 * ‖((TargetFamily.reindex (TargetFamily.backOne (D.sample bg B)) (halo.root (k:=k)))).heightPow k t‖ := by
    intro t
    change ((radius k (β:=β))) t.1 = 1*‖((radius k (β:=β))) t.1‖
    rw [one_mul,Real.norm_of_nonneg (by unfold radius;positivity)]
  refine ⟨rfl,IsBigO.of_bound 1 ?_,fun j hj => IsBigO.of_bound 1 ?_,fun j hj => IsBigO.of_bound 1 ?_⟩
  · filter_upwards [surround.here] with t hu
    rw [Pi.sub_apply,← dist_eq_norm]
    exact hu.trans_eq (ht _)
  · filter_upwards [h'.flip hg hj] with t hu
    exact hu.1.trans_eq (ht _)
  filter_upwards [h'.flip hg hj] with t hu
  exact hu.2.trans_eq (ht _)
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckDisc
section -- module Hilbert16.Flags.DeckNesting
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
include hg hs h h'
lemma Draft.nest (hA : 0 ≤ A) (hp : 2 ≤ p) (hk : p ≤ (k:ℝ))
    (he : 0 ≤ ε) (he' : ε < δ) (i : Fin (n+1)) :
    Tendsto projectDisc (surround (D.active bg B i A p ε) Prod.snd ((radius k (β:=β)))) (D.active bg (B+1) i A (p+1) δ) := by
  obtain ⟨S⟩ := h.sampling.attains hg hs
  obtain ⟨T⟩ := (h'.sampling.reindex (halo.proj (k:=k))).attains hg hs
  have hu := (h'.motion (k:=k) hg).part (i:=i) halo.root S T late.height (surround.mono_base TargetFamily.part_le)
    hA hp (lt_add_one _) hk he he' surround.base
  have ht : Tendsto projectDisc (((TargetFamily.reindex (D.sample bg (B+1)) (halo.proj (k:=k)))).part A (p+1) i δ) (D.active bg (B+1) i A (p+1) δ) :=
    le_inf (halo.proj.mono_left inf_le_left) (tendsto_principal.mpr TargetFamily.part_here)
  exact ht.mono_left hu
lemma Draft.carry (he : 0 ≤ ε) (he' : ε < δ) (i : Fin (n+1)) :
    ∀ᶠ t in halo m B k,t.1.2 ∈ L.targetCore ((TargetFamily.anchor (D.sample bg B)) t.1) ((TargetFamily.background (D.sample bg B)) t.1) B i δ →
      t.2 ∈ L.targetCore ((TargetFamily.anchor (D.sample bg B)) t.1) ((TargetFamily.background (D.sample bg B)) t.1) (B+1) i ε := by
  obtain ⟨S⟩ := h.sampling.attains hg hs
  obtain ⟨T⟩ := (h'.sampling.reindex (halo.proj (k:=k))).attains hg hs
  exact (h'.motion hg).carry_back halo.root S T late.height he he' i
lemma Draft.cost : ∀ᶠ x in surround ((D.active bg B i A p) δ) Prod.snd ((radius k (β:=β))),((D.sample bg B)).depthCost i x.1/4 ≤ ((D.sample bg (B+1))).depthCost i (projectDisc x) := by
  obtain ⟨S⟩ := h.sampling.attains hg hs
  obtain ⟨T⟩ := (h'.sampling.reindex (halo.proj (k:=k))).attains hg hs
  have h₀ : Tendsto id (surround ((D.active bg B i A p) δ) Prod.snd ((radius k (β:=β)))) (halo m B k) :=
    tendsto_id.mono_left (surround.mono_base TargetFamily.part_le)
  have h₂ : Tendsto Prod.fst (surround ((D.active bg B i A p) δ) Prod.snd ((radius k (β:=β)))) ((D.active bg B i A p) δ) := surround.base
  have hh := h₂.eventually (TargetFamily.part_here (P:=(D.sample bg B)) (A:=A) (p:=p) (i:=i) (δ:=δ))
  exact ((h'.motion hg).reindex h₀).depth ((S.backOne.reindex halo.root).reindex h₀) (T.reindex h₀)
    (i:=i) (hh.mono fun _ hx => hx.1.1.2.1) ((late.height.comp halo.root).comp h₀)
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckNesting
section -- module Hilbert16.Flags.DeckCap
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
include hg hs h h' u' hM hA hp hk
variable (hd' : p+5 ≤ (d:ℝ))
include hd'
theorem Draft.edge_cap : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ q,q+1+(k+3)*2 < d →
    ∀ᶠ x in (D.active bg B i A p) δ,x.2.im ≠ 0 → JetCap 2 (((fun x : β × ℂ => ((fun t => component (D.row t) j)) i (Prod.fst x) - (component D.seed j) (Prod.fst x))) x) x.2 (|x.2.im|^q) := by
  have ht := u'.disc_data (i:=i) hg hs h' hM hA (by linarith : 2 ≤ p+1) (by linarith : p+1+4 ≤ (d:ℝ)) j
  obtain ⟨ε,hε,ht⟩ := ((TestPath.small_parameters one_pos).and ht).exists
  have hl : ∀ᶠ x in (late m B),|x.2.im| ≤ 1 := (late.height (B:=B) (m:=m)).abs.eventually_le_const (by simp)
  have hw : ∀ᶠ x in (late m B),((radius k (β:=β))) x ≤ |x.2.im| := hl.mono fun _ hu =>
    (pow_le_pow_of_le_one (abs_nonneg _) hu (by omega : 1 ≤ k+3)).trans_eq (pow_one _)
  filter_upwards [TestPath.small_parameters (half_pos hε.1)] with δ hδ q hq
  have hW : surround ((D.active bg B i A p) δ) Prod.snd ((radius k (β:=β))) ≤ halo m B k := surround.mono_base TargetFamily.part_le
  have hu := h.nest hg hs h' (by linarith [hM.large] : 0 ≤ A) hp hk hδ.1.le (hδ.2.trans_lt (half_lt_self hε.1)) i
  have hD (N : ℕ) (hN : N ≤ 2) := surround.every.mp (hu.eventually (ht N hN (q+1+(k+3)*N)
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hN) _).trans_lt hq)))
  have he : (D.active bg B i A p) δ ≤ (late m B) := TargetFamily.part_le
  have hc : ∀ᶠ x in (D.active bg B i A p) δ,∀ N ∈ Finset.Iic 2,x.2.im ≠ 0 → ‖iteratedFDeriv ℝ N (((fun x : β × ℂ => ((fun t => component (D.row t) j)) i (Prod.fst x) - (component D.seed j) (Prod.fst x))) x) x.2‖ ≤ |x.2.im|^q := by
    refine (eventually_all_finset _).mpr fun N hN => ?_
    obtain ⟨C,_,hC⟩ := DiscEstimate.derivative_rate N (k+3) (q+1)
    filter_upwards [hD N (Finset.mem_Iic.mp hN),surround.every.mp ((surround.double (z:=Prod.snd) hw).filter_mono hW),
      hl.filter_mono he,(late.absorb (Nat.lt_succ_self q) C).filter_mono he] with x hx hU hl ht hv
    refine (hC ⟨abs_pos.mpr hv,hl⟩ fun t hw => (hx t hw).weaken ?_).trans ht
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hU t hw) _) (by norm_num)
  filter_upwards [hc,hD 2 le_rfl] with x hc ht hv
  have hv' := ht x.2 (by rw [dist_self];unfold radius;positivity)
  exact ⟨hv'.smooth.of_le (by norm_num),fun t hh => hc t (Finset.mem_Iic.mpr hh) hv⟩
include u
theorem Draft.blend_cap : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ q,q+10+(k+3)*2 < d →
    ∀ᶠ x in (late m B),∀ t,D.protectedAt bg B A p t x → x.2.im ≠ 0 →
      JetCap 2 (component (D.shift bg ε t) j x.1 - (component D.seed j) x.1) x.2 ((1+2^3)*|x.2.im|^q) := by
  have ht := ArcCenters.taper_width.eventually (eventually_all.mpr fun i => h.edge_cap hg hs h' u' hM hA hp hk j hd' (i:=i))
  filter_upwards [ht,TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε ht he q hq
  have hgate := eventually_all.mpr fun i => eventually_inf_principal.mp (h.gate_cap hg hs u hM hA hp (i:=i) he)
  have hrow := eventually_all.mpr fun i => eventually_inf_principal.mp (ht i (q+9) hq)
  filter_upwards [h.tapers hg hs u hM hA hp he,hrow,hgate,
    (late.height (B:=B) (m:=m)).abs.eventually_le_const (by simp : |(0:ℝ)| < 1)] with x hx hrow hgate hs t hu hv
  exact hx.cap (j:=9) (s:=fun i => ((fun t => component (D.row t) j)) i x.1) ⟨abs_pos.mpr hv,hs⟩ hu
    (fun i hi => hrow i hi hv) (fun i hi ht => hgate i ⟨hi,ht⟩)
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckCap
section -- module Hilbert16.Flags.DeckRecede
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
variable (ht : SeamJets m B y (D.row (Fin.last n)))
omit [l.NeBot] in
include ht in
lemma SeamJets.top_recedes : RecedingJets (late m B) (lift y j) 2 (((fun t => component (D.row t) j)) (Fin.last n) ∘ Prod.fst) ((fun x : β × ℂ => (re (Prod.snd x):ℂ))) := by
  have ht' : ∀ᶠ x in (late m B),AnalyticAt ℂ (((fun t => component (D.row t) j)) (Fin.last n) x.1) (x.2.re:ℂ) :=
    ht.regular.mono fun _ hh => ((ContinuousLinearMap.proj j : (ι→ℂ) →L[ℂ] ℂ).analyticAt _).comp hh.1
  refine ⟨ht'.mono fun _ hh => hh.restrictScalars.contDiffAt,tendsto_pi_nhds.mp ht.limit j,fun q hq _ => ?_⟩
  have hv := (tendsto_pi_nhds.mp (ht.jets q hq) j).norm
  simp only [Pi.zero_apply,norm_zero] at hv
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hv
  filter_upwards [ht.regular,ht'] with x hx hh
  rw [← coordinate_jet hx.1]
  exact ExpJets.real_complex hh q
omit [l.NeBot] in
include h in
lemma Draft.seed_recedes : RecedingJets (late m B) (lift y j) 2 ((component D.seed j) ∘ Prod.fst) Prod.snd := by
  have ht := h.jets.comp (ContinuousLinearMap.proj j : (ι→ℂ) →L[ℝ] ℂ).contDiff.contDiffAt
  exact ⟨ht.smooth.mono fun _ hx => hx.of_le (by norm_num),ht.value,fun k hk hh => ht.jets k hk (by omega)⟩
include hg hs h u h' u' hM hA hp hk ht
variable (hd' : p+5 ≤ (d:ℝ)) (hsize : 13+(k+3)*2 < d)
include hd' hsize
lemma Draft.recedes_channel : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ t (s : Filter (β × ℂ)),s ≤ (late m B) →
    (∀ᶠ x in s,D.protectedAt bg B A p t x) → RecedingJets s (lift y j) 2 (((fun v t => component (D.shift bg v t) j ∘ Prod.fst)) ε t) Prod.snd := by
  filter_upwards [h.blend_cap hg hs u h' u' hM hA hp hk j hd',TestPath.small_parameters (by norm_num : (0:ℝ)<1/5)]
    with ε hc he t s hm hu
  let r₀ := s ⊓ 𝓟 {x | x.2.im = 0}
  let r₁ := s ⊓ 𝓟 {x | x.2.im ≠ 0}
  have h₀ : r₀ ≤ (late m B) := inf_le_left.trans hm
  have h₁ : r₁ ≤ (late m B) := inf_le_left.trans hm
  refine RecedingJets.partition (s:={x | x.2.im=0}) ?_ ?_
  · have he' : ∀ᶠ x in r₀,x.2 = (x.2.re:ℂ) := eventually_inf_principal.mpr (.of_forall fun x hx => (recover hx).symm)
    have hj := (ht.top_recedes j).mono h₀
    have hj' : RecedingJets r₀ (lift y j) 2 (((fun t => component (D.row t) j)) (Fin.last n) ∘ Prod.fst) Prod.snd := by
      refine ⟨(hj.smooth.and he').mono fun _ hx => hx.2.symm ▸ hx.1,hj.value.congr' ?_,fun q hq hq' => (hj.jets q hq hq').congr' ?_⟩
      · exact he'.mono fun _ hx => congrArg _ hx.symm
      exact he'.mono fun x hx => congrArg (fun v => ‖iteratedFDeriv ℝ q (((fun t => component (D.row t) j)) (Fin.last n) x.1) v‖) hx.symm
    refine hj'.congr ?_
    filter_upwards [(h.axis hg hs u hM hA hp he).filter_mono h₀,he'] with x hx hv
    rw [hv]
    exact ((hx t).1.symm.fun_comp (fun v => v j))
  have hv := ((late.height (B:=B) (m:=m)).abs.const_mul (1+2^3)).mono_left h₁
  rw [abs_zero,mul_zero] at hv
  have hD : RecedingJets r₁ 0 2 (((fun v t => component (D.shift bg v t) j ∘ Prod.fst)) ε t - (component D.seed j) ∘ Prod.fst) Prod.snd := by
    refine RecedingJets.of_cap hv (eventually_inf_principal.mpr ?_)
    filter_upwards [(hc 1 (by omega)).filter_mono hm,hu] with x hx hu hv
    simpa only [Pi.sub_apply,pow_one,comp_apply] using hx t hu hv
  have hh := hD.add ((h.seed_recedes j).mono h₁)
  rw [zero_add,sub_add_cancel] at hh
  exact hh
theorem Draft.recedes : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ t (s : Filter (β × ℂ)),s ≤ (late m B) →
    (∀ᶠ x in s,D.protectedAt bg B A p t x) → RecedingJets s (lift y) 2 (D.shift bg ε t ∘ Prod.fst) Prod.snd := by
  filter_upwards [eventually_all.mpr fun j => h.recedes_channel hg hs u h' u' hM hA hp hk j ht hd' hsize]
    with ε hh t s hm hu
  exact RecedingJets.pi fun j => hh j t s hm hu
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckRecede
section -- module Hilbert16.Flags.DepthCap
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.TargetFamily
open Transfer
variable {α β Y : Type} {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} (P : L.TargetFamily m B (Y:=Y)) (i : Fin (n+1)) (x : β)
variable {P i x} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] {bg : Fin (n+1) → Y → ℂ}
  {K : Set Y} (S : P.Attains bg K) (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2)
include S hw
open DiscEstimate
theorem Attains.depth_cap (k N : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x in m,1/4 ≤ ((fun x => |Complex.im (P.place x)|)) x*P.speed i x → ∀ F : ℂ → ℂ,
      (∀ w,dist w (P.place x) ≤ ((fun x => |Complex.im (P.place x)|)) x^k → DiscData N F w (2*Real.exp (-s*(P.depthCost i) x))) →
      JetCap N F (P.place x) (Real.exp (-(s/2)*(P.depthCost i) x)) := by
  have hd : ∀ᶠ x in m,∀ j ∈ Finset.Iic N,1/4 ≤ ((fun x => |Complex.im (P.place x)|)) x*P.speed i x → ∀ F : ℂ → ℂ,
      (∀ w,dist w (P.place x) ≤ ((fun x => |Complex.im (P.place x)|)) x^k → DiscData N F w (2*Real.exp (-s*(P.depthCost i) x))) →
      ‖iteratedFDeriv ℝ j F (P.place x)‖ ≤ Real.exp (-(s/2)*(P.depthCost i) x) := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    have hj := Finset.mem_Iic.mp hj
    obtain ⟨C,hC,hh⟩ := derivative_radius j
    filter_upwards [S.depth_absorb hw (C*2) (k*j) (half_pos hs),(S.grows i).eventually_ge_atTop 2,hw]
      with x hd hu he hm F hF
    have hp : 0 < ((fun x => |Complex.im (P.place x)|)) x := pos_of_mul_pos_left ((by norm_num : (0:ℝ)<1/4).trans_le hm) (by linarith)
    have hb : ((fun x => |Complex.im (P.place x)|)) x ≤ 1 := by nlinarith only [he,mul_le_mul_of_nonneg_left hu hp.le]
    have hq : ((fun x => |Complex.im (P.place x)|)) x^k ∈ Ioc (0:ℝ) 1 := ⟨pow_pos hp _,pow_le_one₀ hp.le hb⟩
    have hM : ∀ w,dist w (P.place x) ≤ ((fun x => |Complex.im (P.place x)|)) x^k → DiscData j F w (2*Real.exp (-s*(P.depthCost i) x)) := by
      intro w hw
      have h := hF _ hw
      exact ⟨h.smooth.of_le (by exact_mod_cast Nat.succ_le_succ hj),h.value,fun t ht => h.defect t (ht.trans hj)⟩
    calc
      _ ≤ C*(2*Real.exp (-s*(P.depthCost i) x))/(((fun x => |Complex.im (P.place x)|)) x^k)^j := hh hq hM
      _ = C*2/(((fun x => |Complex.im (P.place x)|)) x^(k*j))*Real.exp (-s*(P.depthCost i) x) := by rw [pow_mul];ring
      _ ≤ Real.exp (s/2*(P.depthCost i) x)*Real.exp (-s*(P.depthCost i) x) := mul_le_mul_of_nonneg_right (hd hm) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add];congr 1;ring
  filter_upwards [hd] with x hd hb F hF
  exact ⟨(hF _ (by rw [dist_self];exact pow_nonneg (abs_nonneg _) _)).smooth.of_le (by exact_mod_cast Nat.le_succ N),
    fun j hj => hd j (Finset.mem_Iic.mpr hj) hb F hF⟩
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.DepthCap
section -- module Hilbert16.Flags.OverlapDisc
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+4 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
open Expansion
variable (hG : L.FlankGaps bg (lift y) U A) (hj : i ≠ 0)
include hg hs hp hi ha hb hv hM hA h₂ hd hf
include hG hj hk
theorem Data.overlap_disc : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ η : ℝ,0 < η → ∀ N,∃ s > (0:ℝ),∀ᶠ x in (TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,
    η ≤ ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).depthTilt i x → ∀ t,dist t ((P.atHeight v) x) ≤ |v x|^(k+3) →
      DiscEstimate.DiscData N (((fun j => (P.layerShift bg w φ U) j (d+2))) i x - ((fun j => (P.layerShift bg w φ U) j (d+2))) (prev i) x) t (2*Real.exp (-s*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x)) := by
  have hr := depth_decay hv (by omega : 0 < k+3)
  let u := depthRadius v (k+3)
  let t := im ∘ (Prod.snd : β × ℂ → ℂ)
  let W₀ := surround m (P.atHeight v) u
  let G := ha.disc hb v hr
  have hV : Tendsto t W₀ (𝓝 0) := surround.height hr (hv.congr' (.of_forall fun _ => (point_im _ _).symm))
  have hZ := ha.disc_place hb v hr
  obtain ⟨h₁,h₃⟩ := ha.in_disc hb v hr
  let Y := G.scene bg ((P.provision bg w U.root φ (d+2)) ∘ Prod.fst) t
  have hu := h₁.overlap_data hg hs hp hi h₃ hV hM hA (by linarith : 2 ≤ p+1) (by linarith : p+1+3 ≤ (d:ℝ)) hf hG hj
  obtain ⟨ε,hε,hu⟩ := ((TestPath.small_parameters one_pos).and hu).exists
  filter_upwards [TestPath.small_parameters (half_pos hε.1)] with δ hδ η hη N
  have hr' : ∀ᶠ x in m,u x ≤ 1*|v x|^(k+3) := .of_forall fun _ => (one_mul _).ge
  let R := surround ((TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) (P.atHeight v) u
  have h₀ : R ≤ surround ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) (P.atHeight v) u := surround.mono_base inf_le_left
  have hW : R ≤ W₀ := h₀.trans (surround.mono_base TargetFamily.part_le)
  have hr'' := ha.surround_active hg hs hp.outer.profile hi hb hv hr (by omega : 0 < d+2)
      hr' hp.outer.pos h₂ (lt_add_one _) hk hδ.1.le (hδ.2.trans_lt (half_lt_self hε.1))
  have ht : R ≤ Y.overlap A (p+1) i ε :=
    le_inf (h₀.trans (hr'' i)) ((surround.mono_base inf_le_right).trans (hr'' (prev i)))
  have hC := ha.surround_core hg hs hp.outer.profile hi hb hv hr (by omega : 0 < d+2)
    hr' (half_pos hη).le (half_lt_self hη) i
  have hD := ha.cost_disc (d:=d) (k:=k) (A:=A) (p:=p) (i:=i) (δ:=δ) hg hs hp hi hb hv hr (.of_forall fun _ => le_rfl)
  obtain ⟨s,hs,hu⟩ := hu (η/2) (half_pos hη) N
  have hu := hu.filter_mono ht
  rw [hZ] at hu
  refine ⟨s/4,by positivity,?_⟩
  filter_upwards [surround.every.mp hu,surround.every.mp (hC.filter_mono hW),surround.every.mp (hD.filter_mono h₀),
    TargetFamily.part_here.filter_mono (show (TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ ≤ (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ from inf_le_left)] with x hu hc hd hx hη t ht
  have hcore := hc t ht ⟨hx.1.1,hη⟩
  have hc : η/2 ≤ Y.depthTilt i (x,t) := by
    unfold TargetFamily.depthTilt TargetFamily.speed TargetFamily.path
    rw [show Y.place = Prod.snd from hZ]
    exact hcore.2
  refine (hu t ht hc).weaken (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hdepth := mul_le_mul_of_nonneg_left (hd t ht) hs.le
  change -s*Y.depthCost i (x,t) ≤ -(s/4)*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x
  linarith
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.OverlapDisc
section -- module Hilbert16.Flags.BeltDecay
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+4 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
open Expansion
variable (hG : L.FlankGaps bg (lift y) U A) (hj : i ≠ 0)
include hg hs hp hi ha hb hv hM hA h₂ hd hf
include hG hj hk
theorem Data.belt_decay : ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ s > (0:ℝ),∀ᶠ x in (TargetFamily.belt (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) ε,
    defectSize 1 (((fun ε x => mixture ((P.switches bg w φ U (d+2)) ε x i) (((fun j => (P.layerShift bg w φ U) j (d+2))) i x) (((fun j => (P.layerShift bg w φ U) j (d+2))) (prev i) x))) ε x) ((P.atHeight v) x) ≤ Real.exp (-s*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x) := by
  have hd' : p+3 ≤ (d:ℝ) := by linarith
  obtain ⟨S⟩ := ha.provision_attains hg hs hp.outer.profile hi hb hv (by omega : 0 < d+2)
  filter_upwards [taper_width.eventually (ha.overlap_disc hg hs hp hi hb hv hM hA h₂ hd hf hk hG hj),
    taper_width.eventually (ha.child_depth hg hs hp hi hb hv hM hA h₂ hd' hf hG hj),
    taper_width.eventually (ha.layer_defects hg hs hp hi hb hv hM hA h₂ hd' hf (i:=prev i)),
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hD hC hS he
  obtain ⟨t,ht,hD⟩ := hD (ε/4) (div_pos he.1 (by norm_num)) 2
  obtain ⟨u,hu,hC⟩ := hC 1
  let s := min (t/4) (u/2)
  have hpos : 0 < s := lt_min (by positivity) (by positivity)
  have ht' : s ≤ t/4 := min_le_left _ _
  have hu' : s ≤ u/2 := min_le_right _ _
  refine ⟨s,hpos,?_⟩
  have hB := TargetFamily.belt_prop (P:=(P.scene bg (P.provision bg w U.root φ (d+2)) v)) (i:=i) (ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) he)
  have h₀ : (TargetFamily.belt (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) ε ≤ m := TargetFamily.belt_le
  have h₁ : (TargetFamily.belt (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) ε ≤ (TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) (5*ε) := le_inf (le_inf h₀ (le_principal_iff.mpr (hB.mono fun _ h => h.1)))
    (le_inf h₀ (le_principal_iff.mpr (hB.mono fun _ h => h.2.1 hj)))
  let R := S.reindex (tendsto_id.mono_left h₀)
  have hw : ∀ᶠ x in (TargetFamily.belt (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) ε,|(((P.scene bg (P.provision bg w U.root φ (d+2)) v)).place x).im| * ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).speed i x ≤ 2 := hB.mono fun _ h => h.1.1.1.2.1
  have hcap := R.depth_cap (i:=i) hw (k+3) 2 ht
  filter_upwards [hB,hcap,hD.filter_mono h₁,hC.filter_mono h₁,(hS 1 0).filter_mono (h₁.trans inf_le_right),
    ha.gate_cap hg hs hp hi hb hv hM hA h₂ (d:=d) (i:=i) he 2,
    R.depth_absorb (i:=i) hw 16 9 hpos,R.depth_absorb (i:=i) hw 2 0 hpos,
    (R.depth_grows (i:=i) hw).eventually_gt_atTop 0] with x hB hcap hD hC hS hG hF h₂ hd
  have hH := hB.2.2.2.1
  have hV : (((P.scene bg (P.provision bg w U.root φ (d+2)) v)).place x).im = v x := point_im _ _
  have hF : 16/|v x|^9 ≤ Real.exp (s*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x) := hV ▸ hF hH
  have h₂ : 2 ≤ Real.exp (s*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x) := by
    have hu := h₂ hH
    rw [pow_zero,div_one] at hu
    exact hu
  have hcap : JetCap 2 (((fun j => (P.layerShift bg w φ U) j (d+2))) i x-((fun j => (P.layerShift bg w φ U) j (d+2))) (prev i) x) ((P.atHeight v) x) (Real.exp (-(t/2)*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x)) := hcap hH _ (fun w hw =>
    hD hB.2.2.1.1 w (hV ▸ hw))
  have hdecay (q : ℝ) (hq : 2*s ≤ q) : Real.exp (s*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x)*Real.exp (-q*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x) ≤ Real.exp (-s*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    change 0 < (TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x at hd
    nlinarith only [mul_le_mul_of_nonneg_right hq hd.le]
  have hu := (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos (-u*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x)).le).trans (hdecay u (by linarith))
  have ht := (mul_le_mul_of_nonneg_right hF (Real.exp_pos (-(t/2)*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x)).le).trans (hdecay (t/2) (by linarith))
  rw [defectSize_one] at hC ⊢
  refine (hG.mix_defect hcap hS.1).trans ?_
  change _+8*(|v x|^9)⁻¹*Real.exp (-(t/2)*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x) ≤ _
  rw [div_eq_mul_inv] at ht
  linarith
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.BeltDecay
section -- module Hilbert16.Flags.MasterActive
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
    {a : α} {b : Fin (n+1) → ℂ → ℂ} {ε A B p : ℝ} {z : ℂ} {i : Fin (n+1)}
variable (s : Fin (n+1) → ℂ → ℂ) (g : ℂ → ℂ)
lemma Tapers.master (h : L.Tapers a b ε A B p z) (hi : i ≠ 0) (hz : z ∈ L.targetZone a b A B p i) :
    (z ∈ (L.targetActive a b A B p) i (5*ε) ∧ z ∈ (L.targetActive a b A B p) (prev i) (5*ε) ∧ fullBlend (L.gates a b ε) s g 0 =ᶠ[𝓝 z] s (prev i)) ∨
      (∃ j,i ≤ j ∧ Highest (L.gates a b ε) z j) := by
  obtain h₀|⟨j,hj⟩ := highest_cases (L.gates a b ε) z
  · have ht := h.lower hz (prev_lt hi)
    exact (one_ne_zero (ht.eq_of_nhds.symm.trans (h₀ _).eq_of_nhds : (1:ℝ)=0)).elim
  rcases le_or_gt i j with he|he
  · exact Or.inr ⟨j,he,hj⟩
  have he' : j ≤ prev i := le_prev he
  have ht := h.lower hz (prev_lt hi)
  have hu : ¬j < prev i := fun hk => one_ne_zero (ht.eq_of_nhds.symm.trans (hj.2 _ hk).eq_of_nhds : (1:ℝ)=0)
  have hv := h.active hz (fun k hk => hj.2 k (he.trans hk))
  rw [le_antisymm he' (le_of_not_gt hu)] at hj
  exact Or.inl ⟨hv,(h.highest hj).2,hj.inner _ _ _ (Nat.zero_le _) ht⟩
lemma Tapers.stage (h : L.Tapers a b ε A B p z) (hz : z ∈ L.targetZone a b A B p i) :
    (z ∈ (L.targetActive a b A B p) i (5*ε) ∧ fullBlend (L.gates a b ε) s g (i.val+1) =ᶠ[𝓝 z] s i) ∨
      (∃ j,i < j ∧ Highest (L.gates a b ε) z j ∧ fullBlend (L.gates a b ε) s g (i.val+1) =ᶠ[𝓝 z] fullBlend (L.gates a b ε) s g 0) := by
  by_cases hu : ∀ j,i < j → (L.gates a b ε) j =ᶠ[𝓝 z] 0
  · exact Or.inl ⟨h.active hz hu,fullBlend_own _ _ hu⟩
  obtain h₀|⟨j,hj⟩ := highest_cases (L.gates a b ε) z
  · exact (hu fun k _ => h₀ k).elim
  have he : i < j := lt_of_not_ge fun h => hu fun k hk => hj.2 k (h.trans_lt hk)
  exact Or.inr ⟨j,he,hj,(h.mixture_at _ _ hj he).trans (h.mixture_at _ _ hj (Nat.zero_le _)).symm⟩
end Hilbert16.Flags.Layout
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.TargetFamily
open Transfer
variable {α β Y : Type} {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} (P : L.TargetFamily m B (Y:=Y)) (i : Fin (n+1)) (x : β)
variable {P i x} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] {bg : Fin (n+1) → Y → ℂ}
  {K : Set Y} (S : P.Attains bg K)
include S
lemma Attains.ray_sorted {j : Fin (n+1)} (hj : i ≤ j) : P.rayValue i ≤ᶠ[m] P.rayValue j := by
  rcases hj.eq_or_lt with rfl|hj
  · exact .of_forall fun _ => le_rfl
  obtain ⟨M,hm⟩ := S.control B
  have ha := P.front_packets ((((P.front.forward_smooth M).rates j).gaps i hj).grows.eventually_ge_atTop 0)
  filter_upwards [ha,hm,P.lower,S.matchAt] with x ha hb hu he
  rw [rayValue,rayValue,← he.1.ray,← he.1.ray]
  exact sub_nonneg.mp (ha _ hb hu)
lemma Attains.thin_depth {j : Fin (n+1)} (hj : i ≤ j) (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed j x ≤ 2)
    {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C) :
    ∀ᶠ x in m,Real.exp (-t*P.depthCost j x) ≤ Real.exp (-C*P.rayValue i x) := by
  filter_upwards [S.ray_sorted hj,S.depth_pays hw (C/t) 1] with x hx hh
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ ht] at hh
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hx hC,hh])
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.MasterActive
section -- module Hilbert16.Flags.MasterDecay
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
lemma defectSize_congr {s t : ℂ → ℂ} {z : ℂ} (h : s =ᶠ[𝓝 z] t) (N : ℕ) :
    defectSize N s z = defectSize N t z := by
  have he : CauchyGreen.dbar s =ᶠ[𝓝 z] CauchyGreen.dbar t := by
    filter_upwards [h.eventuallyEq_nhds] with w hw
    rw [CauchyGreen.dbar,CauchyGreen.dbar,hw.fderiv_eq]
  exact Finset.sum_congr rfl fun j _ => congrArg norm (he.iteratedFDeriv ℝ j).eq_of_nhds
end Hilbert16.Flags
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+4 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
open Expansion
variable (hG : L.FlankGaps bg (lift y) U A) (hj : i ≠ 0)
include hg hs hp hi ha hb hv hM hA h₂ hd hf
include hG hj hk
theorem Data.high_decay : ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ t>0,∀ᶠ x in m,
    Highest ((P.switches bg w φ U (d+2)) ε x) ((P.atHeight v) x) i → ((fun ε x => defectSize 1 (((P.switched bg w φ U (d+2))) ε 0 x) ((P.atHeight v) x))) ε x ≤ Real.exp (-t*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x) := by
  have hd' : p+3 ≤ (d:ℝ) := by linarith
  filter_upwards [ha.belt_decay hg hs hp hi hb hv hM hA h₂ hd hf hk hG hj,
    taper_width.eventually (ha.echo_depth hg hs hp hi hb hv hM hA h₂ hd' hf (i:=i)),
    taper_width.eventually (ha.echo_damping hg hs hp hi hb hv hM hA h₂ hd' hf (i:=i)),
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hh he hd hu
  obtain ⟨t,ht,hh⟩ := hh
  have hp' : 0 < ε/4 := div_pos hu.1 (by norm_num)
  have hc : 0 < (ε/4)/4 := by positivity
  refine ⟨t,ht,?_⟩
  filter_upwards [ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) hu,
    eventually_inf_principal.mp hh,eventually_inf_principal.mp (he (ε/4) hp'),
    eventually_inf_principal.mp ((hd 1).2 (t/((ε/4)/4)) (by positivity))] with x hx hh he hd h
  let s := fun j => ((fun j => (P.layerShift bg w φ U) j (d+2))) j x
  by_cases hχ : (P.switches bg w φ U (d+2)) ε x i =ᶠ[𝓝 ((P.atHeight v) x)] 1
  · have hm : ((P.switched bg w φ U (d+2))) ε 0 x =ᶠ[𝓝 ((P.atHeight v) x)] ((fun j => (P.layerShift bg w φ U) j (d+2))) i x := h.inner s (((fun x => seed ((P.equation bg w U.root φ) x) (d+2))) x) 0 (Nat.zero_le _) hχ
    have hZ := hx.highest h
    have hb := (he hZ.2).2.2 hZ.1.2
    change defectSize 1 (((P.switched bg w φ U (d+2))) ε 0 x) _ ≤ _
    rw [defectSize_congr hm]
    refine (hd hZ.2).trans (Real.exp_le_exp.mpr ?_)
    have he := mul_le_mul_of_nonneg_left hb (div_pos ht hc).le
    rw [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at he
    linarith
  have hm : ((P.switched bg w φ U (d+2))) ε 0 x =ᶠ[𝓝 ((P.atHeight v) x)] mixture ((P.switches bg w φ U (d+2)) ε x i) (s i) (s (prev i)) := by
    have hm := hx.mixture_at s (((fun x => seed ((P.equation bg w U.root φ) x) (d+2))) x) h (Nat.zero_le _)
    rwa [lowerField,if_neg hj] at hm
  exact (defectSize_congr hm _).trans_le (hh ⟨h,hχ⟩)
theorem Data.master_decay : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ C : ℝ,0 ≤ C → ∀ᶠ x in m,
    (P.atHeight v) x ∈ L.targetZone (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p i → ((fun ε x => defectSize 1 (((P.switched bg w φ U (d+2))) ε 0 x) ((P.atHeight v) x))) ε x ≤ Real.exp (-C*((P.scene bg (P.provision bg w U.root φ (d+2)) v)).rayValue i x) := by
  have hd' : p+3 ≤ (d:ℝ) := by linarith
  obtain ⟨S⟩ := ha.provision_attains hg hs hp.outer.profile hi hb hv (by omega : 0 < d+2)
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ j,i ≤ j → ∃ t>0,∀ᶠ x in m,Highest ((P.switches bg w φ U (d+2)) ε x) ((P.atHeight v) x) j → ((fun ε x => defectSize 1 (((P.switched bg w φ U (d+2))) ε 0 x) ((P.atHeight v) x))) ε x ≤ Real.exp (-t*((P.scene bg (P.provision bg w U.root φ (d+2)) v)).depthCost j x) := by
    refine eventually_all.mpr fun j => ?_
    by_cases h : i ≤ j
    · have hu := ((Fin.pos_iff_ne_zero.mpr hj).trans_le h).ne'
      exact (ha.high_decay hg hs hp hi hb hv hM hA h₂ hd hf hk hG hu).mono fun _ h _ => h
    exact .of_forall fun _ h' => (h h').elim
  filter_upwards [hh,taper_width.eventually (ha.child_depth hg hs hp hi hb hv hM hA h₂ hd' hf hG hj),
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hh hc he C hC
  have ht (j : Fin (n+1)) (hj : i ≤ j) (t : ℝ) (ht : 0 < t) :
      ∀ᶠ x in m,(P.atHeight v) x ∈ L.targetActive (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p j (5*ε) →
        Real.exp (-t*((P.scene bg (P.provision bg w U.root φ (d+2)) v)).depthCost j x) ≤ Real.exp (-C*((P.scene bg (P.provision bg w U.root φ (d+2)) v)).rayValue i x) := by
    have h₀ : Tendsto id (((P.scene bg (P.provision bg w U.root φ (d+2)) v)).part A p j (5*ε)) m := tendsto_id.mono_left TargetFamily.part_le
    have hw := (TargetFamily.part_here (P:=(P.scene bg (P.provision bg w U.root φ (d+2)) v)) (A:=A) (p:=p) (i:=j) (δ:=5*ε)).mono fun _ h => h.1.1.2.1
    exact eventually_inf_principal.mp ((S.reindex h₀).thin_depth hj hw ht hC)
  have hT := ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) he
  have hu : ∀ᶠ x in m,∀ j,i ≤ j → Highest ((P.switches bg w φ U (d+2)) ε x) ((P.atHeight v) x) j → ((fun ε x => defectSize 1 (((P.switched bg w φ U (d+2))) ε 0 x) ((P.atHeight v) x))) ε x ≤ Real.exp (-C*((P.scene bg (P.provision bg w U.root φ (d+2)) v)).rayValue i x) := by
    refine eventually_all.mpr fun j => ?_
    by_cases h : i ≤ j
    · obtain ⟨t,hp,hh⟩ := hh j h
      filter_upwards [hh,ht _ h _ hp,hT] with x hh ht hT _ h
      exact (hh h).trans (ht (hT.highest h).2)
    exact .of_forall fun _ h' => (h h').elim
  obtain ⟨t,hp,hc⟩ := hc 1
  filter_upwards [hT,hu,TargetFamily.of_overlap hc,ht i le_rfl _ hp] with x hT hu hc ht hz
  obtain ⟨h₁,h₂,hm⟩|⟨j,hj,hm⟩ := hT.master (fun j => ((fun j => (P.layerShift bg w φ U) j (d+2))) j x) (((fun x => seed ((P.equation bg w U.root φ) x) (d+2))) x) hj hz
  · exact (defectSize_congr hm _).trans_le ((hc h₁ h₂).trans (ht h₁))
  exact hu j hj hm
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.MasterDecay
section -- module Hilbert16.Flags.ScalarDefect
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags
open Complexify CauchyGreen
variable {ι : Type} [Fintype ι] {φ : ℂ → ι → ℂ} {w : ι → ℂ} {s : ℂ → ℂ}
  {F : (ι → ℂ) → ℂ} {z : ℂ}
lemma dbar_scalar_shift (hφ : DifferentiableAt ℂ φ z) (hs : DifferentiableAt ℝ s z)
    (hF : DifferentiableAt ℂ F (prolong φ w s z)) :
    dbar (F ∘ prolong φ w s) z = fderiv ℂ F (prolong φ w s z) w * dbar s z := by
  let J := fderiv ℂ F (prolong φ w s z)
  have he (t : ℂ) : fderiv ℝ (F ∘ prolong φ w s) z t =
      t*J (fderiv ℂ φ z 1) + fderiv ℝ s z t * J w := by
    have hf := (hφ.hasFDerivAt.restrictScalars ℝ).add (hs.hasFDerivAt.smul_const w)
    have hd := (hF.hasFDerivAt.restrictScalars ℝ).comp z hf
    have hu : fderiv ℝ (F ∘ prolong φ w s) z t = J (fderiv ℂ φ z t + fderiv ℝ s z t • w) :=
      congrArg (fun a => a t) hd.fderiv
    have hh : fderiv ℂ φ z t = t • fderiv ℂ φ z 1 := by rw [← map_smul,smul_eq_mul,mul_one]
    rw [hu,hh,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rw [dbar,dbar,he,he]
  change _ = J w * _
  ring_nf
  rw [Complex.I_sq]
  ring
lemma scalar_clm {p : ι → ℂ} (hF : AnalyticAt ℂ F p) (w : ι → ℂ) :
    AnalyticAt ℂ (fun u => fderiv ℂ F u w) p :=
  ((ContinuousLinearMap.apply ℂ ℂ w).analyticAt _).comp hF.fderiv
lemma jet_scalar_shift (hφ : AnalyticAt ℂ φ z) (hs : ContDiffAt ℝ 2 s z)
    (hF : AnalyticAt ℂ F (prolong φ w s z)) :
    jetNorm (dbar (F ∘ prolong φ w s)) z ≤ jetNorm (fun u => fderiv ℂ F (prolong φ w s u) w) z * defectSize 1 s z := by
  have hY : ContDiffAt ℝ 2 (prolong φ w s) z := hφ.restrictScalars.contDiffAt.add (hs.smul contDiffAt_const)
  have he : dbar (F ∘ prolong φ w s) =ᶠ[𝓝 z] fun u => fderiv ℂ F (prolong φ w s u) w * dbar s u := by
    filter_upwards [hφ.eventually_analyticAt,hs.eventually (by norm_num),hY.continuousAt.eventually hF.eventually_analyticAt]
      with u hφ hs hF
    exact dbar_scalar_shift hφ.differentiableAt (hs.differentiableAt (by norm_num)) hF.differentiableAt
  rw [jetNorm_congr he,defectSize_one]
  exact jetNorm_mul (((scalar_clm hF w).differentiableAt.restrictScalars ℝ).comp z (hY.differentiableAt (by norm_num)))
    ((dbar_contDiffAt (n:=1) hs).differentiableAt one_ne_zero)
variable {β : Type} {m : Filter β} {φ : β → ℂ → ι → ℂ} {s : β → ℂ → ℂ} {z : β → ℂ}
  {y : ι → ℂ}
theorem RecedingJets.scalar_defect (h : RecedingJets m y 2 (fun x => prolong (φ x) w (s x)) z)
    (hs : ∀ᶠ x in m,ContDiffAt ℝ 2 (s x) (z x)) (ha : ∀ᶠ x in m,AnalyticAt ℂ (φ x) (z x))
    (hF : AnalyticAt ℂ F y) :
    ∀ᶠ x in m,jetNorm (dbar (F ∘ prolong (φ x) w (s x))) (z x) ≤ (‖fderiv ℂ F y w‖+1)*defectSize 1 (s x) (z x) := by
  have hh := h.comp (scalar_clm hF w).restrictScalars.contDiffAt
  have ht := hh.value.norm.add (hh.jets 1 Nat.one_pos one_le_two)
  simp only [norm_iteratedFDeriv_one,add_zero] at ht
  filter_upwards [hs,ha,h.value.eventually hF.eventually_analyticAt,ht.eventually_le_const (lt_add_one _)] with x hs ha hF ht
  exact (jet_scalar_shift ha hs hF).trans (mul_le_mul_of_nonneg_right ht (Finset.sum_nonneg fun _ _ => norm_nonneg _))
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.ScalarDefect
section -- module Hilbert16.Flags.MasterLocal
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+4 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
variable (hG : L.FlankGaps bg (lift y) U A) (hj : i ≠ 0)
variable (hN : 2+(3+(4*2+1)+1+(k+3)*2) ≤ d+3)
open CauchyGreen
include hg hs hp hi ha hb hv hM hA h₂ hd hf hk hN
theorem Data.switched_width : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in m,∀ u,L.Protected (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p u ((P.atHeight v) x) →
    defectSize 1 (((P.switched bg w φ U (d+2))) ε u x) ((P.atHeight v) x) ≤ 20*|v x|^3 := by
  have hV : ∀ᶠ x in m,defectSize 1 (((fun x => seed ((P.equation bg w U.root φ) x) (d+2))) x) ((P.atHeight v) x) ≤ 2*|v x|^3 := by
    filter_upwards [(ha.seed_defects hg hs hp.outer.profile hi hv (d+2) 0 3 (by omega)).bound one_pos,
      (ha.seed_defects hg hs hp.outer.profile hi hv (d+2) 1 3 (by omega)).bound one_pos] with x hu ht
    simp only [norm_norm,one_mul,Real.norm_of_nonneg (by positivity : 0 ≤ |v x|^3)] at hu ht
    simp only [defectSize,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,two_mul]
    exact add_le_add hu ht
  filter_upwards [ha.switched_cap hg hs hp hi hb hv hM hA h₂ hd hf hk,
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hh he
  filter_upwards [hh 2 3 hN,hV,(ha.seed_recedes hg hs hp.outer.profile hi hv 2 (d+2)).smooth,
    ha.switched_axis hg hs hp hi hb hM hA h₂ hd he] with x hh hV hs hA u hu
  by_cases h₀ : v x=0
  · rw [atHeight,h₀,point_zero,defectSize_holo (hA u).1]
    positivity
  have hh := hh u hu h₀
  have he := dbar_jet_add hh.smooth hs
  change jetNorm (dbar (((P.switched bg w φ U (d+2))) ε u x-((fun x => seed ((P.equation bg w U.root φ) x) (d+2))) x+((fun x => seed ((P.equation bg w U.root φ) x) (d+2))) x)) ((P.atHeight v) x) ≤ _ at he
  rw [sub_add_cancel,← defectSize_one] at he
  rw [defectSize_one] at hV
  exact he.trans ((add_le_add hh.defect hV).trans_eq (by ring))
theorem Data.background_error : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in m,∀ j,L.dep j →
    jetNorm (dbar (((fun ε => TargetFamily.background (((fun ε u => P.scene bg ((P.joined bg w φ U (d+2)) ε u) v)) ε 0))) ε x j)) ((P.atHeight v) x) ≤ (‖fderiv ℂ (bg j) (lift y) (lift w)‖+1)*defectSize 1 (((P.switched bg w φ U (d+2))) ε 0 x) ((P.atHeight v) x) := by
  filter_upwards [ha.joined_recedes hg hs hp hi hb hv hM hA h₂ hd hf hk,
    ha.switched_recedes hg hs hp hi hb hv hM hA h₂ hd hf hk] with ε hh ht
  have hz : ∀ᶠ x in m,L.Protected (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p 0 ((P.atHeight v) x) := .of_forall fun _ => Or.inl rfl
  have ht := (ht 2 (by omega) 0 m le_rfl hz).smooth
  have hh := hh 2 (by omega) 0 m le_rfl hz
  refine eventually_all.mpr fun j => ?_
  by_cases hj : L.dep j
  · exact (hh.scalar_defect ht (hb.regular hv) (hg j hj)).mono fun _ h _ => h
  exact .of_forall fun _ h => (hj h).elim
include hG
theorem Data.base_thin : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ C : ℝ,0 ≤ C → ∀ᶠ x in m,
    (P.atHeight v) x ∈ L.targetZone (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p i → L.baseJet (((fun ε => TargetFamily.background (((fun ε u => P.scene bg ((P.joined bg w φ U (d+2)) ε u) v)) ε 0))) ε x) i ((P.atHeight v) x) ≤ Real.exp (-C*((P.scene bg (P.provision bg w U.root φ (d+2)) v)).rayValue i x) := by
  by_cases h₀ : i = 0
  · subst i
    refine .of_forall fun ε C _ => .of_forall fun x _ => ?_
    obtain ht|⟨j,hj,hd,ht⟩ := L.biggest_cases 0 (fun j => jetNorm (dbar (((fun ε => TargetFamily.background (((fun ε u => P.scene bg ((P.joined bg w φ U (d+2)) ε u) v)) ε 0))) ε x j)) ((P.atHeight v) x))
    · exact ht.trans_le (Real.exp_pos _).le
    exact (L.zero_free (le_antisymm hj (Fin.zero_le _) ▸ hd)).elim
  obtain ⟨S⟩ := ha.provision_attains hg hs hp.outer.profile hi hb hv (by omega : 0 < d+2)
  let D := fun j => ‖fderiv ℂ (bg j) (lift y) (lift w)‖+1
  have ht := Real.tendsto_exp_atTop.comp (S.ray_grows i)
  filter_upwards [ha.background_error hg hs hp hi hb hv hM hA h₂ hd hf hk hN,
    ha.master_decay hg hs hp hi hb hv hM hA h₂ hd hf hk hG h₀] with ε hE hM C hC
  filter_upwards [hE,hM (C+1) (by linarith),eventually_all.mpr fun j => ht.eventually_ge_atTop (D j)] with x hE hM hC hx
  obtain ht|⟨j,hj,hd,ht⟩ := L.biggest_cases i (fun j => jetNorm (dbar (((fun ε => TargetFamily.background (((fun ε u => P.scene bg ((P.joined bg w φ U (d+2)) ε u) v)) ε 0))) ε x j)) ((P.atHeight v) x))
  · exact ht.trans_le (Real.exp_pos _).le
  refine ht.trans_le ((hE j hd).trans ((mul_le_mul (hC j) (hM hx) ?_ (Real.exp_pos _).le).trans_eq ?_))
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [comp_apply,← Real.exp_add]
  congr 1
  ring
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.MasterLocal
section -- module Hilbert16.Flags.DeckData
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
public structure Data (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι→ℝ) (M A B p : ℝ) (d k : ℕ) : Prop where
  analytic : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y)
  symmetry : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z)
  draft : D.Draft bg B y d
  rows : D.Rows bg B A p d
  more : D.Draft bg (B+1) y d
  next : D.Rows bg (B+1) A (p+1) d
  fixed : L.Fixed M
  ample : M ≤ A
  low : 2 ≤ p
  radius : p ≤ (k:ℝ)
  seam : SeamJets m B y (D.row (Fin.last n))
  room : p+5 ≤ (d:ℝ)
  reserve : 13+(k+3)*2 < d
variable [l.NeBot] (H : D.Data bg y M A B p d k)
include H
theorem Data.recedes : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ t (s : Filter (β × ℂ)),s ≤ (late m B) →
    (∀ᶠ x in s,D.protectedAt bg B A p t x) → RecedingJets s (lift y) 2 ((D.shift bg) ε t ∘ Prod.fst) Prod.snd :=
  H.draft.recedes H.analytic H.symmetry H.rows H.more H.next H.fixed H.ample H.low H.radius H.seam H.room H.reserve
theorem Data.axis (he : ε ∈ Ioc (0:ℝ) (1/5)) : ∀ᶠ x in (late m B),∀ t,AnalyticAt ℂ ((D.shift bg) ε t x.1) (x.2.re:ℂ) ∧
    (D.shift bg) ε t x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] D.seed x.1 ∘ ofReal := by
  filter_upwards [H.rows.axis,H.draft.axis H.analytic H.symmetry H.rows H.fixed H.ample H.low he] with x hx ht t
  exact ⟨hx.1.congr (ht t).1.symm,(ht t).2⟩
theorem Data.seam_rule (he : ε ∈ Ioc (0:ℝ) (1/5)) :
    ∀ᶠ x in (late m B),∀ t i,L.realPath (D.a x.1) (((fun ε t => background bg ((D.shift bg) ε t))) ε t x.1) i =ᶠ[𝓝 x.2.re] L.realPath (D.a x.1) (((background bg D.seed)) x.1) i := by
  filter_upwards [H.axis he] with x hx u i
  filter_upwards [(hx u).2] with t ht
  exact congrArg re (L.path_eq_at (fun j _ => congrArg (bg j) ht) i)
theorem Data.master_sample : ∀ᶠ ε in 𝓝[>] (0:ℝ),((D.stage bg B) ε 0).Sampling bg y d ∧ ((D.sample bg B)).Shift ((D.stage bg B) ε 0) d := by
  filter_upwards [H.draft.stages H.analytic H.symmetry H.rows H.fixed H.ample H.low] with ε ht
  exact ht 0 (late m B) tendsto_id (.of_forall fun _ => .inl rfl)
theorem Data.original_zone {q : ℝ} (hq : 2 ≤ q) (hp : q < p) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in (late m B),∀ i,x.2 ∈ L.targetZone (D.a x.1) (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x.1) A B q i →
      x.2 ∈ L.targetZone (D.a x.1) (((background bg D.seed)) x.1) A B p i := by
  filter_upwards [H.master_sample] with ε hh
  obtain ⟨S⟩ := hh.1.attains H.analytic H.symmetry
  refine eventually_all.mpr fun i => ?_
  let K := {x : β × ℂ | x.2 ∈ L.targetZone (D.a x.1) (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x.1) A B q i}
  have he : Tendsto id ((late m B) ⊓ 𝓟 K) (late m B) := tendsto_id.mono_left inf_le_left
  have hz : ∀ᶠ x in (late m B) ⊓ 𝓟 K,x.2 ∈ L.targetZone (D.a x.1) (((fun ε t => background bg ((D.shift bg) ε t))) ε 0 x.1) A B q i := le_principal_iff.mp inf_le_right
  have ht := (hh.2.symm.reindex he).zone (S.reindex he) (H.fixed.pos.le.trans H.ample) hq hp
    (by linarith [H.room] : q ≤ (d:ℝ)) hz
  exact eventually_inf_principal.mp (ht.mono fun _ h => h.1)
open CauchyGreen
theorem Data.width (j : ι) : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in (late m B),∀ t,D.protectedAt bg B A p t x →
    defectSize 1 (component ((D.shift bg) ε t) j x.1) x.2 ≤ 20*|x.2.im|^3 := by
  obtain ⟨C,hC⟩ := H.draft.defect j
  have hV : ∀ᶠ x in (late m B),defectSize 1 (component D.seed j x.1) x.2 ≤ 2*|x.2.im|^3 := by
    filter_upwards [hC,late.absorb (by have := H.reserve;omega : 3 < d) C] with x hx ht
    unfold defectSize
    refine ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show 1+1 ≤ 2+1 by omega))
        (fun _ _ _ => norm_nonneg _)).trans (hx.trans ht)).trans ?_
    exact le_mul_of_one_le_left (by positivity) one_le_two
  filter_upwards [H.draft.blend_cap H.analytic H.symmetry H.rows H.more H.next H.fixed H.ample H.low H.radius j H.room,
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hh he
  filter_upwards [hh 3 H.reserve,hV,(H.draft.seed_recedes j).smooth,H.axis he] with x hh hV hs hA t hu
  by_cases hv : x.2.im = 0
  · have ha : AnalyticAt ℂ (component ((D.shift bg) ε t) j x.1) x.2 := by
      rw [← recover hv]
      exact ((ContinuousLinearMap.proj j : (ι→ℂ) →L[ℂ] ℂ).analyticAt _).comp (hA t).1
    rw [defectSize_holo ha]
    positivity
  have hh := hh t hu hv
  have hc := dbar_jet_add hh.smooth hs
  change jetNorm (dbar (component ((D.shift bg) ε t) j x.1 - component D.seed j x.1 + component D.seed j x.1)) x.2 ≤ _ at hc
  rw [sub_add_cancel,← defectSize_one] at hc
  rw [defectSize_one] at hV
  exact hc.trans ((add_le_add hh.defect hV).trans_eq (by ring))
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DeckData
section -- module Hilbert16.Flags.Variations.SeamTransfer
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
variable {φ ψ : β → ℂ → ι → ℂ} {P : Profile n ι} {k : ℕ} {a : β → α} {ha : Tendsto a m l}
open Profile Response Metric
variable {q : ℝ} {r : ℕ} [l.NeBot]
    (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p ≤ (d:ℝ))
theorem late.mono (hB : B ≤ B') : late m B ≤ late m B' :=
  inf_le_inf_right _ (inf_le_inf_left _ (principal_mono.mpr fun _ hx => (neg_le_neg hB).trans hx))
omit [l.NeBot] in
theorem SolvedTrace.mono (h : SolvedTrace P L bg a m B' y φ ψ) (hB : B ≤ B') :
    SolvedTrace P L bg a m B y φ ψ := by
  have ht := late.mono (m:=m) hB
  obtain ⟨r,hr,K,hK,h₁⟩ := h.pilot.disc
  exact ⟨⟨h.seam.regular.filter_mono ht,h.seam.limit.mono_left ht,fun k hk => (h.seam.jets k hk).mono_left ht⟩,
    ⟨⟨r,hr,K,hK,h₁.filter_mono ht⟩,h.pilot.real.filter_mono ht,h.pilot.offset.filter_mono ht⟩,
    h.trace.filter_mono ht⟩
omit [l.NeBot] in
theorem SeamJets.transfer (h : SeamJets m B y φ)
    (he : ∀ᶠ x in (late m B),AnalyticAt ℂ (ψ x.1) x.2.re ∧ ψ x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] φ x.1 ∘ ofReal) :
    SeamJets m B y ψ := by
  refine ⟨?_,h.limit.congr' (he.mono fun _ h => h.2.eq_of_nhds.symm),fun k hk => (h.jets k hk).congr' ?_⟩
  · filter_upwards [he,h.regular] with x hx hy
    refine ⟨hx.1,?_⟩
    filter_upwards [hx.2,hy.2] with u hu hr
    change ψ x.1 u=φ x.1 u at hu
    rw [hu];exact hr
  filter_upwards [he,h.regular] with x hx hy
  exact ((Contact.axis (k:=k) hx.1 hy.1 hx.2).agrees k le_rfl).symm
omit [l.NeBot] in
theorem Rows.seamJets (h : ((restored P L bg a ha d k φ ψ)).Rows bg B A p d) (hu : SeamJets m B y φ) :
    SeamJets m B y (((restored P L bg a ha d k φ ψ)).row (Fin.last n)) := by
  refine hu.transfer ?_
  filter_upwards [h.axis] with x hx
  exact ⟨hx.1,hx.2.trans (.of_forall fun t => predict_axis d (φ x.1) t)⟩
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Variations.SeamTransfer
section -- module Hilbert16.Flags.Variations.RestoredData
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
variable {φ ψ : β → ℂ → ι → ℂ} {P : Profile n ι} {k : ℕ} {a : β → α} {ha : Tendsto a m l}
open Profile Response Metric
variable {q : ℝ} {r : ℕ} [l.NeBot]
    (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p ≤ (d:ℝ))
include hc hA hp
theorem restoredData {N:ℕ} (hN : p ≤ (N:ℝ)) (hd : p+5 ≤ (d:ℝ)) (hd' : 13+(N+3)*2 < d)
    (hq : p+1 < q) (hr : P.Restorable L bg y A q r)
    (hg : P.Guards L bg y A q) (hw : P.Gaps L bg y A q) (hP : P.Reflects y) :
    ∃ k₀ ≥ d,∀ k ≥ k₀,∀ {β : Type} {m : Filter β} {B : ℝ} {φ ψ : β → ℂ → ((ι→ℂ))}
      {a : β → α} (ha : Tendsto a m l),SolvedTrace P L bg a m (B+2) y φ ψ →
      (restored P L bg a ha d k φ ψ).Data bg y M A B p d N := by
  have hp' : 2 ≤ p+1 := by linarith
  have hd₁ : p ≤ (d:ℝ) := by linarith
  have hd₂ : p+1 ≤ (d:ℝ) := by linarith
  obtain ⟨s,hs,h₁⟩ := restoredRows hc hA hp hd₁ (by linarith : p < q) hr hg hw hP
  obtain ⟨t,ht,h₂⟩ := restoredRows hc hA hp' hd₂ hq hr hg hw hP
  refine ⟨max s t,by omega,?_⟩
  intro k hk β m B φ ψ a ha h
  have hB := h.mono (by linarith : B ≤ B+2)
  have hB' := h.mono (by linarith : B+1 ≤ B+2)
  obtain ⟨h₃,h₄⟩ := h₁ k (by omega) ha hB hB'
  obtain ⟨h₅,h₆⟩ := h₂ k (by omega) ha hB' (h.mono (by linarith : B+1+1 ≤ B+2))
  exact ⟨hc.analytic,hc.symm,h₃.toRestoring.draft hc hp hd₁,h₄,h₅.toRestoring.draft hc hp' hd₂,h₆,
    hc.fixed,hA,hp,hN,h₄.seamJets hB.seam,hd,hd'⟩
omit hc hA hp in
public def PreparedAt (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι→ℂ)) → ℂ) (y : ι→ℝ) (B A p : ℝ) :=
  ∃ r,P.Restorable L bg y A p r (fun _ => B) ∧ P.Guards L bg y A p (fun _ => B) ∧
    P.Gaps L bg y A p (fun _ => B)
theorem prepared_empty : PreparedAt Profile.empty L bg y B A p :=
  ⟨0,empty_restorable,empty_guards hc.analytic hc.symm hc.fixed hA hp,empty_gaps⟩
include hd in
theorem restoredRowsAt (hq : p < q) (h₀ : PreparedAt P L bg y B A q)
    (h₁ : PreparedAt P L bg y (B+1) A q) (hP : P.Reflects y) :
    ∃ k₀ ≥ d,∀ k ≥ k₀,∀ {β : Type} {m : Filter β} {φ ψ : β → ℂ → ((ι→ℂ))}
      {a : β → α} (ha : Tendsto a m l),SolvedTrace P L bg a m B y φ ψ → SolvedTrace P L bg a m (B+1) y φ ψ →
      Secured P L bg a ha d k φ ψ B A p y ∧ (restored P L bg a ha d k φ ψ).Rows bg B A p d := by
  obtain ⟨_,hr,hg,hw⟩ := h₀
  obtain ⟨_,hr',hg',_⟩ := h₁
  obtain ⟨s,hs,h₁⟩ := secure hc hA hp hd hq hr hg
  obtain ⟨t,ht,h₂⟩ := adjacentRows hc hA hp hd hq hw
  obtain ⟨v,hv,h₃⟩ := secure hc hA hp hd hq hr' hg'
  refine ⟨max s (max t v),by omega,?_⟩
  intro k hk β m φ ψ a ha h hu
  have hs := h₁ k (by omega) (B:=0) ha h
  exact ⟨hs,hs.toRows hc hA hp hd (by omega) (h₃ k (by omega) (B:=0) ha hu) hP (h₂ k (by omega) (B:=0) ha h)⟩
theorem restoredDataAt {N:ℕ} (hN : p ≤ (N:ℝ)) (hd : p+5 ≤ (d:ℝ)) (hd' : 13+(N+3)*2 < d)
    (hq : p+1 < q) (h₀ : PreparedAt P L bg y B A q) (hfirst : PreparedAt P L bg y (B+1) A q)
    (h₂ : PreparedAt P L bg y (B+1+1) A q) (hP : P.Reflects y) :
    ∃ k₀ ≥ d,∀ k ≥ k₀,∀ {β : Type} {m : Filter β} {φ ψ : β → ℂ → ((ι→ℂ))}
      {a : β → α} (ha : Tendsto a m l),SolvedTrace P L bg a m (B+2) y φ ψ →
      (restored P L bg a ha d k φ ψ).Data bg y M A B p d N := by
  have hp' : 2 ≤ p+1 := by linarith
  have hd₁ : p ≤ (d:ℝ) := by linarith
  have hd₂ : p+1 ≤ (d:ℝ) := by linarith
  obtain ⟨s,hs,h₁⟩ := restoredRowsAt hc hA hp hd₁ (by linarith : p < q) h₀ hfirst hP
  obtain ⟨t,ht,h₂⟩ := restoredRowsAt hc hA hp' hd₂ hq hfirst h₂ hP
  refine ⟨max s t,by omega,?_⟩
  intro k hk β m φ ψ a ha h
  have hB := h.mono (by linarith : B ≤ B+2)
  have hB' := h.mono (by linarith : B+1 ≤ B+2)
  obtain ⟨h₃,h₄⟩ := h₁ k (by omega) ha hB hB'
  obtain ⟨h₅,h₆⟩ := h₂ k (by omega) ha hB' (h.mono (by linarith : B+1+1 ≤ B+2))
  exact ⟨hc.analytic,hc.symm,h₃.toRestoring.draft hc hp hd₁,h₄,h₅.toRestoring.draft hc hp' hd₂,h₆,
    hc.fixed,hA,hp,hN,h₄.seamJets hB.seam,hd,hd'⟩
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Variations.RestoredData
section -- module Hilbert16.Flags.Intrinsic.PreparedDeck
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify Profile
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {M : ℝ}
  {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)} {v : ι→ℂ} {F : (ι→ℂ)→L[ℂ] ℂ}
public def Prepared (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ) (y : ι→ℝ) :=
  ∀ B p : ℝ,2 ≤ p → ∀ᶠ A in atTop,PreparedAt P L bg y B A p
public def PivotPrepared (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ)
    (y : ι→ℝ) (v : ((ι → ℂ))) (D : Tree n ((ι → ℂ)) (n+1)) :=
  ∀ B p : ℝ,2 ≤ p → ∀ᶠ A in atTop,P.Revisits L bg y A p v D (fun _ => B) ∧
    P.Residual L bg y A p v D (fun _ => B) ∧ P.PivotGaps L bg y A p D (fun _ => B)
variable [l.NeBot] (hc : L.FreezeContext M y bg)
include hc
theorem Prepared.empty : Prepared Profile.empty L bg y :=
  fun _ _ hp => (eventually_ge_atTop M).mono fun _ hA => prepared_empty hc hA hp
theorem Prepared.step (h : Prepared P L bg y) (hv : PivotPrepared P L bg y v D)
    (hF : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets) :
    Prepared (P.step v D) L bg y := by
  intro B p hp
  have hq : 2 ≤ p+1 := by linarith
  filter_upwards [eventually_ge_atTop (0:ℝ),h B p hp,h B (p+1) hq,hv B p hp,hv B (p+1) hq]
    with A hA hr hr' hv hv'
  obtain ⟨r,hr,_,_⟩ := hr
  obtain ⟨t,ht,_,hh⟩ := hr'
  obtain ⟨s,hs⟩ := Restorable.extend hc.analytic hc.symm hr ht hv'.1 hv.1 hv.2.1 hA hp
  have hm := Restorable.moves hc.analytic hc.symm hF hs ht hv'.1 hA hp
  exact ⟨s,hs,hm.guards,Gaps.extend hc.analytic hc.symm hm hh hv'.2.2 hA hp⟩
theorem Prepared.data (h : Prepared P L bg y) (hP : P.Reflects y) (B p : ℝ) (hp : 2 ≤ p)
    (N : ℕ) (hN : p ≤ (N:ℝ)) :
    ∀ᶠ A in atTop,∀ᶠ d : ℕ in atTop,∀ᶠ k : ℕ in atTop,
      ∀ {β : Type} {m : Filter β} {φ ψ : β → ℂ → ((ι → ℂ))}
        {a : β → α} (ha : Tendsto a m l),SolvedTrace P L bg a m (B+2) y φ ψ →
        (restored P L bg a ha d k φ ψ).Data bg y M A B p d N := by
  have hq : 2 ≤ p+2 := by linarith
  filter_upwards [eventually_ge_atTop M,h B _ hq,h (B+1) _ hq,h (B+1+1) _ hq] with A ha h₀ h₁ h₂
  obtain ⟨m,hm⟩ := exists_nat_gt (p+5)
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop (13+(N+3)*2)] with d hd hd'
  have hr := hm.le.trans (Nat.cast_le.mpr hd)
  obtain ⟨r,_,hr⟩ := restoredDataAt hc ha hp hN hr hd' (by linarith) h₀ h₁ h₂ hP
  exact (eventually_ge_atTop r).mono hr
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Intrinsic.PreparedDeck
section -- module Hilbert16.Flags.Intrinsic.NearestGerm
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.ImplicitJet
variable {K E : Type} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
  {f : E × K → K} {q : E} {t : K} {g p : E → K}
public structure Branch (f : E × K → K) (q : E) (t : K) (g : E → K) : Prop where
  analytic : AnalyticAt K g q
  value : g q = t
  unique : ∀ᶠ w in 𝓝 (q,t),f w = 0 ↔ g w.1 = w.2
public def chooseRoot (f : E × K → K) (p : E → K) (q : E) :=
  p q + nearestZero (fun s => f (q,p q + s))
lemma regular (ha : AnalyticAt K f (q,t)) (hz : f (q,t) = 0)
    (hd : deriv (fun s => f (q,s)) t ≠ 0) : ∃ g,Branch f q t g := by
  have hi : ((fderiv K f (q,t)).comp (ContinuousLinearMap.inr K E K)).IsInvertible := by
    rw [← (ha.differentiableAt.hasFDerivAt.comp t (hasFDerivAt_prodMk_right q t)).fderiv]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut K (Units.mk0 _ hd),by
      ext
      change (1:K) * deriv (fun s => f (q,s)) t = _
      rw [one_mul];rfl⟩
  have hc : ContDiffAt K ⊤ f (q,t) := ha.contDiffAt
  refine ⟨hc.implicitFunction top_ne_bot hi,(hc.contDiffAt_implicitFunction top_ne_bot hi).analyticAt,
    hc.implicitFunction_apply_self top_ne_bot hi,?_⟩
  have he := hc.eventually_apply_eq_iff_implicitFunction top_ne_bot hi
  rwa [hz] at he
namespace Branch
variable (h : Branch f q t g)
include h
omit [CompleteSpace E] in
lemma zero : ∀ᶠ z in 𝓝 q,f (z,g z) = 0 := by
  have ht : Tendsto g (𝓝 q) (𝓝 t) := h.value ▸ h.analytic.continuousAt.tendsto
  exact ((tendsto_id.prodMk_nhds ht).eventually h.unique).mono fun _ h => h.mpr rfl
omit [CompleteSpace E] in
lemma congr (he : g =ᶠ[𝓝 q] p) : Branch f q t p :=
  ⟨h.analytic.congr he,he.eq_of_nhds.symm.trans h.value,
    (h.unique.and ((continuous_fst.tendsto (q,t)).eventually he)).mono fun _ hh => hh.2 ▸ hh.1⟩
omit [CompleteSpace E] in
lemma nearest (hp : ContinuousAt p q) (he : p q = t) : Branch f q t (chooseRoot f p) := by
  have hz := h.unique
  rw [nhds_prod_eq] at hz
  obtain ⟨S,hS,T,hT,hu⟩ := mem_prod_iff.mp hz
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp hT
  have hd := (h.analytic.continuousAt.tendsto.sub hp.tendsto).norm
  rw [h.value,he,sub_self,norm_zero] at hd
  refine h.congr ?_
  filter_upwards [h.zero,hS,hd.eventually_le_const (half_pos hr),
    (he ▸ hp.tendsto).eventually (ball_mem_nhds _ (half_pos hr))] with x hx hS hd hp
  have ha : nearestZero (fun s => f (x,p x+s)) = g x - p x := by
    refine nearestZero_eq hd (by rwa [add_sub_cancel]) (fun s hs hh => ?_)
    have hx' : p x+s ∈ T := ht (by
      rw [mem_ball,dist_eq_norm]
      rw [dist_eq_norm] at hp
      rw [show p x+s-t = (p x-t)+s by abel]
      linarith [norm_add_le (p x-t) s])
    have hv := (hu (a:=(x,p x+s)) ⟨hS,hx'⟩).mp hh
    change g x = p x+s at hv
    rw [hv,add_sub_cancel_left]
  simp only [chooseRoot,ha,add_sub_cancel]
omit [CompleteSpace E] in
lemma constant_nearest [ProperSpace K] {c : K} {r : ℝ} (ht : t ∈ ball c r)
    (hc : ∀ s ∈ closedBall c r,ContinuousAt f (q,s))
    (hu : ∀ s ∈ closedBall c r,f (q,s)=0 → s=t) : Branch f q t (chooseRoot f (fun _ => c)) := by
  have hv : ∀ᶠ x in 𝓝 q,∀ s ∈ closedBall c r,f (x,s)=0 → s=g x := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro s hs
    by_cases he : s=t
    · subst s
      exact h.unique.mono fun _ hx hh => (hx.mp hh).symm
    have hn : f (q,s) ≠ 0 := fun hz => he (hu _ hs hz)
    exact ((hc _ hs).tendsto.eventually_ne hn).mono fun _ hx he => (hx he).elim
  refine h.congr ?_
  filter_upwards [h.zero,hv,(h.value ▸ h.analytic.continuousAt.tendsto).eventually (isOpen_ball.mem_nhds ht)] with x hx hv ht
  rw [dist_eq_norm] at ht
  have ha : nearestZero (fun s => f (x,c+s)) = g x - c := by
    refine nearestZero_eq ht.le (by rwa [add_sub_cancel]) (fun s hs hh => ?_)
    rw [← hv _ (by simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left] using hs) hh,add_sub_cancel_left]
  simp only [chooseRoot,ha,add_sub_cancel]
end Branch
end Hilbert16.Flags.ImplicitJet
end
end -- module Hilbert16.Flags.Intrinsic.NearestGerm
section -- module Hilbert16.Flags.Variations.TipProjection
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Response GraphTangent
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
    (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
    {P : Profile n ι} {v w y : ι → ℂ} {c : ℂ}
public def tipMap (y : ((ι → ℂ))) : Profile n ι → ((ι → ℂ)) →ₗ[ℂ] ((ι → ℂ))
  | .empty => LinearMap.id
  | .step P v D =>
    let A := tipMap y P
    let B := (fderiv ℂ D.centerValue y).toLinearMap.comp A
    A - B.smulRight ((B v)⁻¹ • A v)
lemma tipMap_apply (P : Profile n ι) (y v : ((ι → ℂ))) :
    P.tipMap y v = (P.motion L bg v).tip y := by
  induction P generalizing v with
  | empty => rfl
  | step P a D ih =>
    change P.tipMap y v - ((fderiv ℂ D.centerValue y) (P.tipMap y v)) •
      (((fderiv ℂ D.centerValue y) (P.tipMap y a))⁻¹ • P.tipMap y a) = _
    rw [ih,ih,← mul_smul];rfl
public def OnTip (y w : ((ι → ℂ))) : Profile n ι → Prop
  | .empty => True
  | .step P v D => OnTip y w P ∧ (P.motion L bg v).partialTip D y ≠ 0 ∧
    fderiv ℂ D.centerValue y w = 0
variable {L bg}
theorem OnTip.project (h : P.OnTip L bg y w) (hw : w-v ∈ P.offsets) :
    w = P.tipMap y v := by
  induction P generalizing v with
  | empty => exact sub_eq_zero.mp hw
  | step P a D ih =>
    obtain ⟨hp,hn,hz⟩ := h
    obtain ⟨t,ht⟩ := hw
    have hu := ih hp (v:=v+t • a) (by rwa [sub_add_eq_sub_sub])
    rw [map_add,map_smul] at hu
    let A := P.tipMap y
    let B := fderiv ℂ D.centerValue y
    have hn' : B (A a) ≠ 0 := by
      change B (P.tipMap y a) ≠ 0
      rw [tipMap_apply L bg];exact hn
    have he : B (A v) + t*B (A a) = 0 := by
      rw [hu,map_add,map_smul] at hz
      exact hz
    have he' : t = -(B (A v) * (B (A a))⁻¹) := by
      rw [← neg_mul,← div_eq_mul_inv,eq_div_iff hn']
      exact eq_neg_of_add_eq_zero_right he
    change w = A v - B (A v) • ((B (A a))⁻¹ • A a)
    rw [hu,he',neg_smul,mul_smul,sub_eq_add_neg]
theorem OnTip.motion (h : P.OnTip L bg y w) (hw : w-c • v ∈ P.offsets) :
    w = c • (P.motion L bg v).tip y := by
  rw [h.project hw,map_smul,tipMap_apply L bg]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ι → ℂ} {t : E} {a : ι → ℂ} {D : Tree n (ι → ℂ) (n+1)}
theorem OnTip.extend (d : E) (h : P.OnTip L bg (g t) (fderiv ℝ g t d))
    (hn : (P.motion L bg a).partialTip D (g t) ≠ 0)
    (ha : DifferentiableAt ℂ D.centerValue (g t)) (hg : DifferentiableAt ℝ g t)
    (hz : ∀ᶠ z in 𝓝 t,D.centerValue (g z) = 0) :
    (P.step a D).OnTip L bg (g t) (fderiv ℝ g t d) := by
  refine ⟨h,hn,?_⟩
  have hh := (ha.hasFDerivAt.restrictScalars ℝ).comp t hg.hasFDerivAt
  have he : D.centerValue ∘ g =ᶠ[𝓝 t] fun _ => 0 := hz
  have hv := hh.fderiv
  rw [he.fderiv_eq,fderiv_const_apply] at hv
  exact congrArg (fun A : E →L[ℝ] ℂ => A d) hv.symm
omit [Fintype ι] in
lemma zero_branch_eq (h : D.Clean) (x : Point n ((ι → ℂ))) :
    (D.centralBranch 0).root x = D.centerValue x.2 := by
  rw [← D.centralBranch_value (k:=0) (Nat.zero_le _)]
  have hc := h.branch (k:=0) (Nat.zero_le _)
  generalize D.centralBranch 0 = U at hc ⊢
  cases U with
  | pair F =>
    change F (Tree.sign x) x.2 = F true x.2
    cases Tree.sign x with
    | true => rfl
    | false => exact congrFun hc x.2
theorem OnTip.of_solves {r : E → Point n (ι → ℂ)} (d : E)
    (h : P.OnTip L bg (r t).2 (fderiv ℝ (Prod.snd ∘ r) t d))
    (hn : (P.motion L bg a).partialTip D (r t).2 ≠ 0) (hd : D.Clean)
    (ha : DifferentiableAt ℂ D.centerValue (r t).2) (hg : DifferentiableAt ℝ (Prod.snd ∘ r) t)
    (hz : ∀ᶠ z in 𝓝 t,(P.step a D).solves 0 (r z)) :
    (P.step a D).OnTip L bg (r t).2 (fderiv ℝ (Prod.snd ∘ r) t d) := by
  apply h.extend (g:=Prod.snd ∘ r) d hn ha hg
  exact hz.mono fun u hu => (zero_branch_eq hd (r u)).symm.trans hu.2
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Variations.TipProjection
section -- module Hilbert16.Flags.Variations.Tip
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit Layout Transfer
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α κ ι : Type} [Fintype ι] {f : Frame α} {m : Filter α} {n : ℕ}
    {L : Layout f m n} {i : Fin (n+1)} {l : Filter (κ × E)} {U : κ × E → ℝ}
    {bg : Fin (n+1) → (ι → ℂ) → ℂ} {γ : κ → E → Point n (ι → ℂ)}
    {place : κ × E → ℂ} {H : Site L i (uncurry γ) place l} {y : ι → ℂ}
    {F : Point n (ι → ℂ) → ℂ} {S : RowFormula n (ι → ℂ)}
variable {T : GraphTangent n ι} {J : Set (ι → ℂ)} {D : Tree n (ι → ℂ) 0} {s : κ × E → ℂ} {d : E}
public structure TipFollowing (l : Filter (κ × E)) (γ : κ → E → (Point n (ι → ℂ)))
    (y : ((ι → ℂ))) (s : κ × E → ℂ) (T : GraphTangent n ι) (d : E) : Prop where
  fixed : ∀ᶠ x in l,∀ᶠ t in 𝓝 x.2,Tree.sign (γ x.1 t) = Tree.sign (γ x.1 x.2)
  base : Tendsto (fun x => (uncurry γ x).2) l (𝓝 y)
  smooth : ∀ᶠ x in l,DifferentiableAt ℝ (Prod.snd ∘ γ x.1) x.2
  tracked : ∀ᶠ x in l,velocity γ d x = s x • T.tip (uncurry γ x).2
theorem Sliding.tip {P : Profile n ι} {u : ((ι → ℂ))}
    (hg : Sliding L i bg l γ) (hb : Tendsto (fun x => (uncurry γ x).2) l (𝓝 y))
    (ht : ∀ᶠ x in l,P.OnTip L bg (uncurry γ x).2 (velocity γ d x))
    (ho : ∀ᶠ x in l,velocity γ d x - s x • u ∈ P.offsets) :
    TipFollowing l γ y s (P.motion L bg u) d := by
  refine ⟨?_,hb,hg.smooth,(ht.and ho).mono fun x hx => hx.1.motion hx.2⟩
  filter_upwards [hg.valid] with x hx
  filter_upwards [hx] with t ht
  unfold Tree.sign
  rw [ht.2 0 (Fin.zero_le i) L.zero_free]
variable (h : TipFollowing l γ y s T d) (hy : y ∈ J) (hf : D.Legal J)
include h hy hf
theorem TipFollowing.slow (hu : Tendsto U l atTop) : Rate l U 0 (D.root ∘ uncurry γ) := by
  cases D with
  | pair F =>
    have ha := eventually_all.mpr (fun t => ((hf t y hy).continuousAt.tendsto.comp h.base).norm.eventually_le_const
      (lt_add_one ‖F t y‖))
    refine Rate.bounded hu (B:=max (‖F true y‖+1) (‖F false y‖+1)) ?_
    filter_upwards [ha] with x hx
    change ‖F (Tree.sign (uncurry γ x)) (uncurry γ x).2‖ ≤ _
    cases Tree.sign (uncurry γ x) with
    | true => exact (hx true).trans (le_max_left ..)
    | false => exact (hx false).trans (le_max_right ..)
theorem TipFollowing.derivative :
    ∀ᶠ x in l,DifferentiableAt ℝ (D.root ∘ γ x.1) x.2 ∧
      fderiv ℝ (D.root ∘ γ x.1) x.2 d = s x*T.sense L bg 0 D.root (uncurry γ x) := by
  cases D with
  | pair F =>
    have ha := eventually_all.mpr (fun t => h.base.eventually (hf t y hy).eventually_analyticAt)
    filter_upwards [h.fixed,h.smooth,h.tracked,ha] with x hx hm ht ha
    let g := F (Tree.sign (γ x.1 x.2))
    have he : (Tree.pair F).root ∘ γ x.1 =ᶠ[𝓝 x.2] g ∘ (Prod.snd ∘ γ x.1) := by
      filter_upwards [hx] with t ht
      exact congrArg (fun k => F k (γ x.1 t).2) ht
    have hd := ((ha (Tree.sign (γ x.1 x.2))).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x.2 hm.hasFDerivAt
    have hd' := hd.congr_of_eventuallyEq he
    refine ⟨hd'.differentiableAt,?_⟩
    rw [hd'.fderiv]
    change fderiv ℂ g (uncurry γ x).2 (velocity γ d x) = s x*fderiv ℂ g (uncurry γ x).2 (T.tip (uncurry γ x).2)
    rw [ht,map_smul,smul_eq_mul]
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.Variations.Tip
section -- module Hilbert16.Flags.Variations.OrdinaryReady
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Response GraphTangent
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
    {P : Profile n ι} {v w y : ι → ℂ} {D : Tree n (ι → ℂ) (n+1)}
public def OrdinaryReady (y : ((ι → ℂ))) : Profile n ι → Prop
  | .empty => True
  | .step P v D => OrdinaryReady y P ∧ D.Clean ∧ AnalyticAt ℂ D.centerValue y ∧
    D.centerValue y = 0 ∧ fderiv ℂ D.centerValue y (P.tipMap y v) ≠ 0
theorem OrdinaryReady.extend (h : P.OrdinaryReady y) (hc : D.Clean)
    (ha : AnalyticAt ℂ D.centerValue y) (he : D.centerValue y = 0)
    (hn : (P.motion L bg v).partialTip D y ≠ 0) : (P.step v D).OrdinaryReady y :=
  ⟨h,hc,ha,he,by rw [tipMap_apply L bg];exact hn⟩
theorem OrdinaryReady.solves (h : P.OrdinaryReady y) (x : (Point n (ι → ℂ))) (he : x.2 = y) :
    P.solves 0 x := by
  induction P with
  | empty => trivial
  | step P v D ih =>
    refine ⟨ih h.1,?_⟩
    rw [zero_branch_eq h.2.1,he];exact h.2.2.2.1
theorem OrdinaryReady.same (h : P.OrdinaryReady y) {x x' : (Point n (ι → ℂ))} (he : x.2 = x'.2) :
    P.solves 0 x ↔ P.solves 0 x' := by
  induction P with
  | empty => rfl
  | step P v D ih =>
    simp only [Profile.solves,ih h.1,zero_branch_eq h.2.1,he]
theorem OrdinaryReady.tip_analytic (h : P.OrdinaryReady y) (w : ((ι → ℂ))) :
    AnalyticAt ℂ (P.motion L bg w).tip y := by
  induction P generalizing w with
  | empty => exact analyticAt_const
  | step P v D ih =>
    have hd (u : ((ι → ℂ))) : AnalyticAt ℂ (P.motion L bg u).tip y := ih h.1 u
    have ha (u : ((ι → ℂ))) : AnalyticAt ℂ ((P.motion L bg u).partialTip D) y :=
      (((h.2.2.1.fderiv.contDiffAt (n:=⊤)).clm_apply (hd u).contDiffAt)).analyticAt
    have hn : (P.motion L bg v).partialTip D y ≠ 0 := by
      have hn := h.2.2.2.2
      rw [tipMap_apply L bg] at hn
      exact hn
    exact (hd w).sub (((ha w).mul ((ha v).inv hn)).smul (hd v))
public def OrdinaryGuard (y : ((ι → ℂ))) : Profile n ι → Prop
  | .empty => True
  | .step P v D => OrdinaryGuard y P ∧ D.Clean ∧ AnalyticAt ℂ D.centerValue y ∧
    fderiv ℂ D.centerValue y (P.tipMap y v) ≠ 0
theorem OrdinaryReady.guards (L : Layout f l n) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ)
    (h : P.OrdinaryReady y) : ∀ᶠ z in 𝓝 y,P.OrdinaryGuard z := by
  induction P with
  | empty => exact .of_forall fun _ => trivial
  | step P v D ih =>
    have ha : AnalyticAt ℂ ((P.motion L bg v).partialTip D) y :=
      (((h.2.2.1.fderiv.contDiffAt (n:=⊤)).clm_apply (h.1.tip_analytic (L:=L) (bg:=bg) v).contDiffAt)).analyticAt
    have hn := h.2.2.2.2
    rw [tipMap_apply L bg] at hn
    filter_upwards [ih h.1,h.2.2.1.eventually_analyticAt,ha.continuousAt.eventually_ne hn] with z hz ha hb
    exact ⟨hz,h.2.1,ha,by rw [tipMap_apply L bg];exact hb⟩
variable {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : E → Point n (ι → ℂ)} {t : E} {d : E}
theorem OrdinaryGuard.onTip (h : P.OrdinaryGuard (r t).2)
    (hg : DifferentiableAt ℝ (Prod.snd ∘ r) t)
    (hs : ∀ᶠ z in 𝓝 t,P.solves 0 (r z)) :
    P.OnTip L bg (r t).2 (fderiv ℝ (Prod.snd ∘ r) t d) := by
  induction P with
  | empty => trivial
  | step P v D ih =>
    have hn := h.2.2.2
    rw [tipMap_apply L bg] at hn
    exact (ih h.1 (hs.mono fun _ h => h.1)).of_solves d hn h.2.1 h.2.2.1.differentiableAt hg hs
theorem OrdinaryReady.follows (h : P.OrdinaryReady y) {m : Filter (κ × E)}
    {γ : κ → E → Point n (ι → ℂ)} {s : κ × E → ℂ} {i : Fin (n+1)}
    (hg : Sliding L i bg m γ) (hb : Tendsto (fun x => (uncurry γ x).2) m (𝓝 y))
    (hs : ∀ᶠ x in m,∀ᶠ t in 𝓝 x.2,P.solves 0 (γ x.1 t))
    (ho : ∀ᶠ x in m,Response.velocity γ d x - s x • v ∈ P.offsets) :
    TipFollowing m γ y s (P.motion L bg v) d := by
  refine hg.tip hb ?_ ho
  filter_upwards [hb.eventually (h.guards L bg),hg.smooth,hs] with x hx hg hs
  exact hx.onTip (r:=γ x.1) (t:=x.2) hg hs
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Variations.OrdinaryReady
section -- module Hilbert16.Flags.Variations.OrdinaryRoot
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Response GraphTangent
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
    {P : Profile n ι} {v w y : ι → ℂ} {D : Tree n (ι → ℂ) (n+1)}
public def ordinary (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ) (a : ((ι → ℂ))) : ((ι → ℂ)) :=
  P.restore L bg 0 (0,a)
variable {x : Point n (ι→ℂ)} {s : Point n (ι→ℂ) → (ι→ℂ)}
theorem OrdinaryReady.root_iff (h : P.OrdinaryReady y) (x : (Point n (ι → ℂ))) (v : ((ι → ℂ))) :
    P.Root L bg 0 x v ↔ P.Root L bg 0 (0,x.2) v :=
  and_congr_right fun _ => h.same rfl
theorem OrdinaryReady.restore_eq (h : P.OrdinaryReady y) (x : (Point n (ι → ℂ))) :
    P.restore L bg 0 x = P.ordinary L bg x.2 := by
  unfold ordinary restore
  congr 2
  funext u
  rw [h.root_iff x]
omit [Fintype ι] in
theorem OrdinaryReady.pivot_eq (h : D.Clean) (v : ((ι → ℂ))) (s : (Point n (ι → ℂ)) → ((ι → ℂ))) :
    pivot L bg 0 D v s = D.centerValue ∘ s ∘ uncurry (shift v) := by
  funext u
  exact zero_branch_eq h _
theorem OrdinaryGuard.derivative (h : P.OrdinaryGuard (s x))
    (ha : DifferentiableAt ℂ s x) (hs : ∀ᶠ z in 𝓝 x,P.Root L bg 0 z (s z)) (d : (Point n (ι → ℂ))) :
    fderiv ℂ s x d = P.tipMap (s x) d.2 := by
  let r := fun a : (Point n (ι → ℂ)) => point L bg a (s a)
  have hd := ha.hasFDerivAt.restrictScalars ℝ
  have hm : ∀ᶠ a in 𝓝 x,P.solves 0 (r a) := hs.mono fun _ hx => hx.2
  have hh : P.OnTip L bg (s x) (fderiv ℝ s x d) := h.onTip (r:=r) hd.differentiableAt hm
  rw [hd.fderiv] at hh
  have he := direction_offset (hd.sub (hasFDerivAt_snd (𝕜:=ℝ))) (hs.mono fun _ h => h.1) d
  exact hh.project he
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Variations.OrdinaryRoot
section -- module Hilbert16.Flags.Variations.OrdinarySection
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Response GraphTangent
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
    {P : Profile n ι} {v w y : ι → ℂ} {D : Tree n (ι → ℂ) (n+1)}
variable {x : Point n (ι→ℂ)} {s : Point n (ι→ℂ) → (ι→ℂ)}
lemma OrdinaryReady.lift (h : (P.step v D).OrdinaryReady x.2)
    (hs : P.Section L bg 0 x x.2 s) (ha : AnalyticAt ℂ s x) :
    ∃ b,(P.step v D).Section L bg 0 x x.2 b ∧ AnalyticAt ℂ b x := by
  let K := pivot L bg 0 D v s
  have he : K = D.centerValue ∘ s ∘ uncurry (shift v) := OrdinaryReady.pivot_eq h.2.1 _ _
  have hx : shift v x 0 = x := by simp [shift]
  have hl : AnalyticAt ℂ (D.centerValue ∘ s) x := h.2.2.1.comp_of_eq ha hs.base
  have hk : AnalyticAt ℂ K (x,0) := by
    rw [he,← comp_assoc];exact hl.comp_of_eq (shift_analytic _ _) hx
  have hz : K (x,0) = 0 := by
    rw [he]
    change D.centerValue (s (shift v x 0)) = 0
    rw [hx,hs.base];exact h.2.2.2.1
  have hd : HasDerivAt (shift v x) (0,v) 0 := by
    have hv := ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add x.2
    rw [one_smul] at hv
    exact (hasDerivAt_const _ _).prodMk hv
  have hv := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hx.symm
  have hw : x.2 = (s ∘ shift v x) 0 := by rw [comp_apply,hx,hs.base]
  have hf := h.2.2.1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv hw
  have hh : P.OrdinaryGuard (s x) := by
    rw [hs.base];exact (h.1.guards L bg).self_of_nhds
  have hn : deriv (fun t => K (x,t)) 0 ≠ 0 := by
    rw [he]
    change deriv (D.centerValue ∘ s ∘ shift v x) 0 ≠ 0
    rw [hf.deriv,hh.derivative ha.differentiableAt hs.near,hs.base]
    exact h.2.2.2.2
  obtain ⟨g,hg⟩ := ImplicitJet.regular hk hz hn
  have hu : P.Section L bg 0 (shift v x 0) x.2 s := by rwa [hx]
  refine ⟨_,hu.extend hg.value hg.analytic.continuousAt (hg.unique.mono fun _ h => h.trans eq_comm),?_⟩
  have h₁ : AnalyticAt ℂ (fun a => shift v a (g a)) x :=
    (shift_analytic _ _).comp (analyticAt_id.prod hg.analytic)
  exact ha.comp_of_eq h₁ (by rw [hg.value,hx])
theorem OrdinaryReady.section (h : P.OrdinaryReady x.2) :
    P.Section L bg 0 x x.2 (P.restore L bg 0) ∧ AnalyticAt ℂ (P.restore L bg 0) x := by
  suffices ∃ s,P.Section L bg 0 x x.2 s ∧ AnalyticAt ℂ s x by
    obtain ⟨s,hs,ha⟩ := this
    exact ⟨hs.congr hs.canonical,ha.congr hs.canonical.symm⟩
  induction P with
  | empty => exact ⟨_,Section.empty,analyticAt_snd⟩
  | step P v D ih =>
    obtain ⟨s,hs,ha⟩ := ih h.1
    exact h.lift hs ha
theorem OrdinaryReady.analytic (h : P.OrdinaryReady y) : AnalyticAt ℂ (P.ordinary L bg) y :=
  (h.section (x:=(0,y)) (L:=L) (bg:=bg)).2.comp (analyticAt_const.prod analyticAt_id)
theorem OrdinaryReady.value (h : P.OrdinaryReady y) : P.ordinary L bg y = y :=
  (h.section (x:=(0,y)) (L:=L) (bg:=bg)).1.base
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Variations.OrdinarySection
end
namespace H16_SM
open scoped Classical Topology
public def m14 : Prop := type_of% @Hilbert16.Flags.Layout.Profile.OrdinaryReady.value
end H16_SM
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := H16CutA → H16_SM.m14
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → H16_SM.m5 → H16_SM.m6 → H16_SM.m7 → H16_SM.m8 → H16_SM.m9 → H16_SM.m10 → H16_SM.m11 → H16_SM.m12 → H16_SM.m13 → H16_SM.m14 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 a13 => h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 a13 (h1 hc)
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
