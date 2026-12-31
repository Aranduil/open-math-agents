import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); v2[15] wrapped on R_A. -/
section
variable [_ca : H16CutA]
section
open scoped Classical Topology
open Hilbert16 Set Function Topology MeasureTheory
namespace Hilbert16.Elimination
private theorem axial_analytic : ∀ {E : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f : E → Real} {b : E},AnalyticAt Real f b → ∀ (k : Nat) (v : E),AnalyticAt Real (axial f k v) b := @H16CutA.t139 _ca
private theorem axial_deriv : ∀ {E : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f : E → Real} {b : E},AnalyticAt Real f b → ∀ (k : Nat) (v : E),HasDerivAt (fun (t : Real) => axial f k v (HAdd.hAdd b (HSMul.hSMul t v))) (axial f (HAdd.hAdd k (1 : Nat)) v b) (0 : Real) := @H16CutA.t140 _ca
@[simp] private theorem axial_zero : ∀ {E : Type} [inst : AddCommGroup E] [inst_1 : Module Real E] (f : E → Real) (v b : E),Eq (axial f (0 : Nat) v b) (f b) := @H16CutA.t141 _ca
end Hilbert16.Elimination
namespace Hilbert16.Elimination.Box
private theorem ordinary_near : ∀ {B : Elimination.Box} {p : Prod (X B) (Y B) → Prop},Filter.Eventually (fun (q : Prod (X B) (Y B)) => p q) (ranges B) → Filter.Eventually (fun (y : Y B) => Filter.Eventually (fun (q : Prod (X B) (Y B)) => p q) (SProd.sprod (free B) (nhds y))) (nhds (b B)) := @H16CutA.t49 _ca
private theorem ranges_le_nearby : ∀ (B : Elimination.Box),LE.le (ranges B) (nearby B) := @H16CutA.t50 _ca
private theorem residual_along : ∀ {B : Elimination.Box} {F : Scalar B} {g : Y B → Real},Filter.Eventually (fun (w : Prod (X B) (Y B)) => AnalyticAt Real F w) (ranges B) → AnalyticAt Real g (b B) → ∀ (k : Nat) (v : Y B),Along (residual F g k v) (residual F g (HAdd.hAdd k (1 : Nat)) v) v := @H16CutA.t51 _ca
@[simp] private theorem residual_zero : ∀ {B : Elimination.Box} (F : Scalar B) (g : Y B → Real) (v : Y B),Eq (residual F g (0 : Nat) v) fun (q : Prod (X B) (Y B)) => HSub.hSub (F q) (g (Prod.snd q)) := @H16CutA.t52 _ca
end Hilbert16.Elimination.Box
namespace Hilbert16.Elimination.Box.Along
private theorem not_away : ∀ {B : Elimination.Box} {F G : Elimination.Box.Scalar B} {v : Elimination.Box.Y B},Elimination.Box.Along F G v → Elimination.Box.VanishesAtTargets B F → Not (Elimination.Box.Away B G) := @H16CutA.t19 _ca
end Hilbert16.Elimination.Box.Along
namespace Hilbert16.Expansion.Decays
private theorem tendsto : ∀ {X : Type} {l : Filter X} {V : X → Real} {f : X → Complex},Expansion.Decays l V f → Filter.Tendsto V l Filter.atTop → Filter.Tendsto f l (nhds (0 : Complex)) := @H16CutA.t156 _ca
end Hilbert16.Expansion.Decays
namespace Hilbert16.Flags
private theorem iteratedDeriv_line : ∀ {f : Complex → Complex} {s : Real → Complex} {e : Complex} {v : Real},(∀ (t : Real),HasDerivAt s e t) → AnalyticAt Complex f (s v) → ∀ (k : Nat),Eq (iteratedDeriv k (comp f s) v) (HMul.hMul (HPow.hPow e k) (iteratedDeriv k f (s v))) := @H16CutA.t409 _ca
@[simp] private theorem point_zero : ∀ (u : Real),Eq (point u (0 : Real)) (Complex.ofReal u) := @H16CutA.t413 _ca
end Hilbert16.Flags
namespace Hilbert16.Flags.Layout
private theorem exists_fixed : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n),Exists fun (M : Real) => Fixed L M := @H16CutA.t336 _ca
private theorem fixed_anchors : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) [Filter.NeBot l],Filter.Eventually (fun (x : α) => FixedAnchor L x) l := @H16CutA.t339 _ca
private theorem holomorphic_strip : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) [Filter.NeBot l] (B M C : Real) (i : Fin (HAdd.hAdd n (1 : Nat))),Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex),Holo L B M b → ∀ (u : Real),LE.le (Neg.neg B) u → ∀ (v : Real),LE.le (abs v) (HDiv.hDiv C (rate L a b i u)) → And (Membership.mem (Flags.window B) (Flags.point u v)) (And (LT.lt (0 : Real) (Complex.re (path L a b i (Flags.point u v)))) (∀ (j : Fin (HAdd.hAdd n (1 : Nat))),LE.le j i → AnalyticAt Complex (path L a b j) (Flags.point u v)))) l := @H16CutA.t348 _ca
private theorem path_conj : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {s : Complex} (a : α),(∀ (i : Fin (HAdd.hAdd n (1 : Nat))),dep L i → Eq (b i (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (b i s))) → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Eq (path L a b i (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (path L a b i s)) := @H16CutA.t354 _ca
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout.Approach
private theorem anchors : ∀ {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : β → α} {u : β → Real},Flags.Layout.Approach L m a u → ∀ [Filter.NeBot l],Filter.Eventually (fun (x : β) => Flags.Layout.FixedAnchor L (a x)) m := @H16CutA.t205 _ca
end Hilbert16.Flags.Layout.Approach
namespace Hilbert16.Flags.Layout.Fixed
private theorem pos : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {M : Real} {L : Flags.Layout f l n},Flags.Layout.Fixed L M → LT.lt (0 : Real) M := @H16CutA.t222 _ca
end Hilbert16.Flags.Layout.Fixed
namespace Hilbert16.Flags.Layout.ShapeGeometry
private theorem at_height : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real},Flags.Layout.ShapeGeometry L a b i B C A K ε → ∀ {u : Real},LE.le (Neg.neg B) u → Flags.SideSegment (Flags.Layout.phase L a b i u) (Flags.Layout.sideRe L a b i A K u) C (Flags.Layout.rate L a b i u) ε := @H16CutA.t319 _ca
end Hilbert16.Flags.Layout.ShapeGeometry
namespace Hilbert16.Flags.Exponent
private theorem inj {n : ℕ} {x y : Exponent (n + 1)} (h : head x = head y) (k : tail x = tail y) : x = y := by rw [← cons_head_tail x, ← cons_head_tail y, h, k]
end Hilbert16.Flags.Exponent
end
section -- module Hilbert16.Flags.Intrinsic.MirrorFixed
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TestPath.FixedSet
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  (P : FixedSet L bg y) {i : Fin (n+1)}
public def Symmetric (i : Fin (n+1)) (q : ℕ) := ∀ᶠ δ in 𝓝[>] (0:ℝ),
  (P.inputs) q ∘ reflectArg =ᶠ[((P.T.moving)).points 0 (((P.T.moving)).active i δ)] star ∘ (P.inputs) q
public structure Reflects : Prop where
  base : P.Symmetric 0 0
  upper : ∀ i,P.Symmetric i (i.val+1)
  phase : ∀ i,P.phases i =ᶠ[((P.T.moving)).narrow i 0] coord i ∘ (P.inputs) (i.val+1)
variable {P} {s : Filter (ℝ × ℂ)}
lemma Symmetric.smaller (hr : P.Symmetric i q) (h : ∀ δ ∈ Ioc (0:ℝ) 1,s ≤ ((P.T.moving)).points 0 (((P.T.moving)).active i δ)) :
    (P.inputs) q ∘ reflectArg =ᶠ[s] star ∘ (P.inputs) q := by
  obtain ⟨δ,hδ,hg⟩ := ((TestPath.small_parameters one_pos).and hr).exists
  exact hg.filter_mono (h δ hδ)
variable (h : P.Reflects) (i : Fin (n+1))
include h
lemma Reflects.lower : P.Symmetric (prev i) i.val := by
  by_cases hi : i=0
  · subst i;exact h.base
  have hu : i.val=(prev i).val+1 := by
    have hz : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi
    change _ = i.val-1+1;omega
  rw [hu]
  exact h.upper _
theorem Reflects.sight [l.NeBot] : (P.sight i).Reflected (P.sight i) := by
  refine Sight.Reflected.of_mono ((h.upper i).mono fun δ hd => ?_)
  intro S hS
  change ∀ᶠ x in ((P.T.moving)).points 0 (((P.T.moving)).active i δ),((P.inputs) (i.val+1) x,x.2) ∈ S at hS
  change ∀ᶠ x in ((P.T.moving)).points 0 (((P.T.moving)).active i δ),(star ((P.inputs) (i.val+1) x),conj x.2) ∈ S
  filter_upwards [(((P.T.moving)).reflect_active i 0 δ).eventually hS,hd] with x hx hd
  simp only [comp_apply] at hd
  rwa [hd] at hx
private theorem pair (hu : ∀ δ ∈ Ioc (0:ℝ) 1,s ≤ ((P.T.moving)).points 0 (((P.T.moving)).active i δ))
    (hl : ∀ δ ∈ Ioc (0:ℝ) 1,s ≤ ((P.T.moving)).points 0 (((P.T.moving)).active (prev i) δ))
    (hv : Tendsto reflectArg s s) (hp : P.phases i =ᶠ[s] coord i ∘ (P.inputs) (i.val+1))
    (hs : Tendsto (re ∘ P.phases i) s atTop) :
    let j : Junction n (ι→ℂ) := ⟨ℝ × ℂ,s,P.phases i,hs,(P.inputs) (i.val+1),(P.inputs) i.val⟩
    j.MapsReflection j reflectArg := by
  have hb := (h.upper i).smaller hu
  exact ⟨hv,hb,(h.lower i).smaller hl,
    (hp.comp_tendsto hv).trans ((hb.fun_comp (coord i)).trans (hp.symm.fun_comp conj))⟩
theorem Reflects.joint : (P.joint i).reflect.Refines (P.joint i) :=
  (pair h i (fun _ hd _ h => (((P.T.moving)).collar_active i 0 hd).mono (fun _ he => he h))
    (fun _ hd => ((P.T.moving)).narrow_child i 0 hd) (((P.T.moving)).reflect_narrow i 0) (h.phase i) (P.hw.narrow_large i 0)).refines
theorem Reflects.copies (hs : ((P.T.moving)).SidePhase P.phases) (hp : P.OwnPhase) :
    (P.trace i hs hp).Copies (P.trace i hs hp) :=
  ⟨reflectArg,pair h i (fun _ hd => ((P.T.moving)).flank_active i 0 hd) (fun _ hd => ((P.T.moving)).flank_child_active i 0 hd)
    (((P.T.moving)).reflect_flank i 0) (hp i) (hs.large i 0),.rfl⟩
end Hilbert16.Flags.Layout.TestPath.FixedSet
end
end -- module Hilbert16.Flags.Intrinsic.MirrorFixed
section -- module Hilbert16.Flags.Intrinsic.MirrorSample
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Deck.SampleSet
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  (P : SampleSet L bg y) {i : Fin (n+1)}
public def Reflects := ∀ᶠ δ in 𝓝[>] (0:ℝ),P.base ∘ reflectArg =ᶠ[P.D.active bg P.B 0 P.A P.p δ] star ∘ P.base
variable {P} [l.NeBot] {s : Filter (P.β × ℂ)}
  (h : ∀ δ>(0:ℝ),s ≤ P.D.overlap bg P.B i P.A P.p δ)
  (hs : Tendsto (re ∘ coord i ∘ P.D.raw bg i) s atTop)
omit [l.NeBot] in
include h in
lemma mapped_overlap : ∀ δ>(0:ℝ),(map reflectArg s) ≤ P.D.overlap bg P.B i P.A P.p δ :=
  fun δ hδ => (P.H.reflect_overlap i δ).mono_left (h δ hδ)
include h in
lemma mapped_raw : P.D.raw bg i ∘ reflectArg =ᶠ[s] star ∘ P.D.raw bg i := by
  obtain ⟨δ,hδ,hg⟩ := ((TestPath.small_parameters one_pos).and (P.H.reflect_raw i)).exists
  exact hg.filter_mono ((h δ hδ.1).trans inf_le_left)
include h hs in
lemma mapped_rises : Tendsto (re ∘ coord i ∘ P.D.raw bg i) (map reflectArg s) atTop :=
  tendsto_map'_iff.mpr (hs.congr' ((mapped_raw h).symm.fun_comp (re ∘ coord i)))
include h in
lemma Reflects.mapped_prev (hr : P.Reflects) :
    P.D.previous bg P.base i ∘ reflectArg =ᶠ[s] star ∘ P.D.previous bg P.base i := by
  unfold previous
  split
  · subst i
    obtain ⟨δ,hδ,hg⟩ := ((TestPath.small_parameters one_pos).and hr).exists
    exact hg.filter_mono ((h δ hδ.1).trans inf_le_left)
  obtain ⟨δ,hδ,hg⟩ := ((TestPath.small_parameters one_pos).and (P.H.reflect_raw (prev i))).exists
  exact hg.filter_mono ((h δ hδ.1).trans inf_le_right)
lemma Reflects.mapped_junction (hr : P.Reflects) :
    (P.D.junction bg P.base i s hs).MapsReflection (P.D.junction bg P.base i (map reflectArg s) (mapped_rises h hs)) reflectArg :=
  ⟨tendsto_map,mapped_raw h,hr.mapped_prev h,(mapped_raw h).fun_comp (coord i)⟩
theorem Reflects.copies (hr : P.Reflects) :
    (P.trace i s hs).Copies (P.trace i (map reflectArg s) (mapped_rises h hs)) := ⟨reflectArg,hr.mapped_junction h hs,.rfl⟩
theorem Reflects.inward (hr : P.Reflects) {j : Junction n (ι→ℂ)} (hj : j ∈ P.joints q) :
    ∃ g ∈ P.joints q,j.reflect.Refines g := by
  obtain ⟨i,rfl,s,hs,h,rfl⟩ := hj
  have he := hr.mapped_junction h.1 hs
  have hu := ((sampleBorder_reflect P.H.symmetry i false).comp h.2).congr' (mapped_raw h.1).symm
  exact ⟨_,⟨i,rfl,_,_,⟨mapped_overlap h.1,tendsto_map'_iff.mpr hu⟩,rfl⟩,he.refines⟩
end Hilbert16.Flags.Layout.Deck.SampleSet
end
end -- module Hilbert16.Flags.Intrinsic.MirrorSample
section -- module Hilbert16.Transfer.Tree.Sign
noncomputable section
open Filter Set Topology
namespace Hilbert16.Transfer.Tree
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] {x : Point n Y}
theorem sign_local (h : (x.1 0).im ≠ 0) : sign =ᶠ[𝓝 x] fun _ => sign x := by
  have ht : Continuous (fun x : Point n Y => (x.1 0).im) := by fun_prop
  rcases lt_or_gt_of_ne h with h|h
  · filter_upwards [(ht.tendsto x).eventually (eventually_lt_nhds h)] with w hw
    simp [sign,h.not_ge,hw.not_ge]
  filter_upwards [(ht.tendsto x).eventually (eventually_gt_nhds h)] with w hw
  simp [sign,h.le,hw.le]
end Hilbert16.Transfer.Tree
namespace Hilbert16.Flags.Layout.TestPath
open Complex
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i : Fin (n+1)} {z : ℂ}
theorem Z_sign (h : z ∈ D.sector i) :
    (0 ≤ (D.Z i z).im ↔ 0 ≤ z.im) ∧ ((D.Z i z).im = 0 ↔ z.im = 0) := by
  obtain ⟨hu,hv,ha⟩ := h
  have hg := D.shape i
  have ht := (hg.at_height hu).turn
  have hb : |z.im| ≤ 2 / L.rate a b i z.re := (le_div_iff₀ (D.rate_pos _ hu)).mpr hv
  by_cases hz : z.im = 0
  · have he : z = (z.re:ℂ) := Complex.ext rfl hz
    have hd : (D.Z i z).im = 0 := by rw [he,Z,D.ray i _ hu]; simp
    simp [hd,hz]
  have hh := ht.mono ⟨le_rfl,(abs_nonneg _).trans hb⟩ ⟨abs_nonneg _,hb⟩ (abs_pos.mpr hz)
  rw [ht.center] at hh
  change 0 < L.phase a b i z.re |z.im| at hh
  have hE : (D.Z i z).im = Real.exp (L.path a b i z).re * Real.sin (L.path a b i z).im :=
    Complex.exp_im _
  rcases lt_or_gt_of_ne hz with hz|hz
  · have hm : (L.path a b i z).im < 0 := by
      rw [abs_of_neg hz,Layout.phase,point_neg,L.path_conj a (hg.symmetric _ (by linarith) _ hb),conj_im,
        point_re_im] at hh
      exact neg_pos.mp hh
    have hs := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hm)
      (by linarith [neg_le_abs (L.path a b i z).im,Real.pi_pos])
    rw [Real.sin_neg] at hs
    have hn : (D.Z i z).im < 0 := by
      rw [hE]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_pos.mp hs)
    simp [hn.not_ge,hn.ne,hz.not_ge,hz.ne]
  rw [abs_of_pos hz,Layout.phase,point_re_im] at hh
  have hn : 0 < (D.Z i z).im := by
    rw [hE]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hh
      (by linarith [le_abs_self (L.path a b i z).im,Real.pi_pos]))
  simp [hn.le,hn.ne',hz.le,hz.ne']
end Hilbert16.Flags.Layout.TestPath
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
theorem Z_sign (i : Fin (n+1)) (k : ℕ) : ∀ᶠ x in T.points k (T.sector i),
    (0 ≤ (T.Z i x).im ↔ 0 ≤ x.2.im) ∧ ((T.Z i x).im = 0 ↔ x.2.im = 0) :=
  (T.here _ _).mono fun x hx => (T.D x.1).Z_sign hx.1
theorem sign_eq [m.NeBot] (i : Fin (n+1)) (k : ℕ) : ∀ᶠ x in T.points k (T.zone i),
    decide (0 ≤ (T.Z 0 x).im) = decide (0 ≤ (T.Z i x).im) := by
  filter_upwards [(T.Z_sign 0 k).filter_mono ((T.zone_le (Fin.zero_le i) k).trans (T.sectors k 0)),
    (T.Z_sign i k).filter_mono (T.sectors k i)] with x hx hy
  simp only [hx.1,hy.1]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Tree.Sign
section -- module Hilbert16.Flags.Intrinsic.BorderHeight
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ} [l.NeBot]
  {L : Layout f l n} {M : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
theorem FreezeContext.off_axis (hc : L.FreezeContext M y bg) (i : Fin (n+1)) (side : Bool) :
    ∀ᶠ x in L.sampleBorder y bg i side,(x.1 0).im ≠ 0 := by
  intro β m hm d B C p P Q h ht hp
  obtain ⟨A,hA⟩ := L.exists_fixed
  obtain ⟨_,T,_⟩ := h.fixedTest ht hc.analytic hc.symm hA le_rfl univ_mem 0 hp
  have he := T.same_point.filter_mono (P.border_le p i side)
  have hb : map P.select (P.border p i side) ≤ T.family.points 0 (T.family.active i 1) := (T.joins i side).1.upper 1 ⟨one_pos,le_rfl⟩
  have hl := (((hb.trans (T.family.active_zone i 1 0)).trans (T.family.zone_le (Fin.zero_le i) 0)).trans (T.family.sectors 0 0))
  filter_upwards [he,(h.border_height ht hc.analytic hc.symm hp i side).2,
    eventually_map.mp ((T.family.Z_sign 0 0).filter_mono hl)] with x he hx hu
  change ((P.point x).1 0).im ≠ 0
  rw [← he]
  exact mt hu.2.mp hx
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.BorderHeight
section -- module Hilbert16.Flags.Intrinsic.IndividualDelay
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.TestPath
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B V p : ℝ} {drift : Option ℝ}
  (T : L.TestPath a b A B V p drift) (i : Fin (n+1)) (k : ℕ) {δ : ℝ}
lemma individual_points (O : Set ℂ) :
    map Prod.snd (T.moving.points 0 (fun _ => O)) ≤ map Prod.snd (T.moving.points k (fun _ => O)) := by
  intro S hS
  change ∀ᶠ x in T.moving.points k (fun _ => O),x.2 ∈ S at hS
  obtain ⟨a,ha⟩ := (T.moving.every.mp hS).exists
  change ∀ᶠ x in T.moving.points 0 (fun _ => O),x.2 ∈ S
  refine T.moving.every.mpr ?_
  filter_upwards [eventually_ge_atTop (T.moving.stage k a)] with u hu z hz ht
  exact ha z hz (((hu.trans (le_max_right _ _)).trans (T.moving.stage_start _ _)).trans ht)
lemma individual_active :
    map Prod.snd (T.moving.points 0 (T.moving.active i δ)) ≤ map Prod.snd (T.moving.points k (T.moving.active i δ)) :=
  T.individual_points k (T.moving.active i δ 0)
lemma individual_narrow : map Prod.snd (T.moving.narrow i 0) ≤ map Prod.snd (T.moving.narrow i k) := by
  intro S hS
  change ∀ᶠ δ in 𝓝[>] (0:ℝ), S ∈ map Prod.snd (T.moving.points k (T.moving.collar i δ)) at hS
  exact hS.mono fun δ hs => T.individual_points k (T.moving.collar i δ 0) hs
lemma individual_flank : map Prod.snd (T.moving.narrow i 0) ≤ map Prod.snd (T.moving.flank i k) :=
  (T.individual_narrow i k).trans (map_mono (T.moving.narrow_flank _ _))
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Flags.Intrinsic.IndividualDelay
section -- module Hilbert16.Flags.Intrinsic.FixedLimits
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
namespace Moving
variable {α β Y : Type} {l : Filter α} {f : Frame α} {n q k a : ℕ} {m : Filter β}
  {L : Layout f l n} {A B V p : ℝ} {r : Option ℝ} {T : L.Moving m A B V p r}
  {X : ℕ → β × ℂ → Point n Y} {W : Fin (n+1) → β × ℂ → ℂ} {b : q ≤ n+1}
  {c : ℂ} {U : Tree n Y q}
lemma CenterLimits.branch (h : T.CenterLimits X k c U b) (ha : a ≤ q) :
    T.CenterLimits X k c (U.centralBranch a) (ha.trans b) := by
  induction q with
  | zero =>
    have : a=0 := by omega
    subst a
    rwa [Tree.centralBranch_self]
  | succ q ih =>
    by_cases he : a=q+1
    · subst a;rwa [Tree.centralBranch_self]
    rw [Tree.centralBranch_step U (by omega)]
    exact ih h.2 (by omega)
lemma Excluded.branch (h : T.Excluded W X k U b) (ha : a ≤ q) :
    T.Excluded W X k (U.centralBranch a) (ha.trans b) := by
  induction q with
  | zero =>
    have : a=0 := by omega
    subst a
    rwa [Tree.centralBranch_self]
  | succ q ih =>
    by_cases he : a=q+1
    · subst a;rwa [Tree.centralBranch_self]
    rw [Tree.centralBranch_step U (by omega)]
    exact ih h.2 (by omega)
end Moving
namespace TestPath
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B V p : ℝ} {r : Option ℝ}
lemma fixed_flank (T : L.TestPath a b A B V p r) (i : Fin (n+1)) (k : ℕ) :
    map Prod.snd (T.moving.flank i 0) ≤ map Prod.snd (T.moving.flank i k) := by
  rintro S ⟨ε,he,hs⟩
  exact ⟨ε,he,T.individual_points k (T.moving.zone i 0)
    (show {z | T.margin i z < ε → z ∈ S} ∈ map Prod.snd (T.moving.points k (T.moving.zone i)) from hs)⟩
namespace FixedSet
variable (P : FixedSet L bg y) (U : Tree n (ι→ℂ) (n+1)) (J : Set (ι→ℂ)) (c : ℂ)
public structure Complete : Prop where
  valid : P.T.moving.Traversal P.phases P.inputs J U
  side : P.T.moving.SidePhase P.phases
  edge : P.T.moving.EdgeError P.phases P.inputs 0 U le_rfl
  limit : Tendsto (fun x => U.centerValue (P.inputs 0 x).2) (P.T.moving.points 0 (P.T.moving.zone 0)) (𝓝 c)
variable {P U J c} (h : P.Complete U J c) (hc : U.Cleared J 0) (i : Fin (n+1))
include h hc
lemma Complete.active [l.NeBot] : (P.sight i).Reaches (U.centralBranch (i.val+1)).root c := by
  let V := U.centralBranch (i.val+1)
  let k := 2*U.trimCost
  have hv := (h.valid.active_centers hc h.side h.edge h.limit).branch i.isLt
  refine hv.1.mono fun δ ht S hs => ?_
  exact P.T.individual_active i k (show (V.root ∘ P.X (i.val+1)) ⁻¹' S ∈
    map Prod.snd (P.T.moving.points k (P.T.moving.active i δ)) from ht hs)
theorem Complete.flank :
    Tendsto ((U.centralBranch i.val).root ∘ P.inputs i.val) (P.T.moving.flank i 0) (𝓝 c) ∧
      ∀ t ∈ (U.centralBranch (i.val+1)).support.set,t < 0 → ∀ d,Expansion.Estimate
        (P.T.moving.flank i 0) (fun x => (P.phases i x).re)
        (Tree.crossingTerm (P.inputs i.val) (P.phases i) (U.centralBranch (i.val+1)) t) d := by
  let V := U.centralBranch (i.val+1)
  let k := 2*U.trimCost
  have hv := (h.valid.active_centers hc h.side h.edge h.limit).branch i.isLt
  have hn := (h.valid.exclude h.side hc).branch i.isLt
  obtain ⟨K,hK,ht⟩ := h.valid.ends
  have hz : Tendsto (fun x => V.centerValue (P.inputs 0 x).2) (P.T.moving.points 0 (P.T.moving.zone 0)) (𝓝 c) := by
    rw [show V.centerValue = U.centerValue from Tree.centralBranch_value _ i.isLt];exact h.limit
  have hu := hv.flank_child (hc.zero_branch i.isLt) (ht.mem.mono fun _ hw => hK hw) hz
  rw [Tree.centralBranch_next _ i.isLt] at hu
  constructor
  · intro S hs
    exact P.T.fixed_flank i k (show ((U.centralBranch i.val).root ∘ P.X i.val) ⁻¹' S ∈
      map Prod.snd (P.T.moving.flank i k) from hu hs)
  intro t ht hu d
  obtain ⟨C,hC⟩ := hn.1 t ht hu d
  exact ⟨C,P.T.fixed_flank i U.trimCost (show
    {z | ‖Tree.crossingTerm (P.X i.val) (P.W i) V t z‖ ≤ Real.exp (C-d*(P.W i z).re)} ∈
        map Prod.snd (P.T.moving.flank i U.trimCost) from hC)⟩
omit h in
theorem limits [l.NeBot] {S : Set (FixedSet L bg y)} (hP : ∀ P ∈ S,P.Complete U J c) :
    (register S).Limits U c := by
  constructor
  · rintro i _ _ ⟨P,hp,rfl⟩;exact (hP P hp).active hc i
  · rintro i _ _ ⟨P,hp,j,hj,rfl⟩
    have : j=i := Fin.ext hj
    subst j
    exact ((hP P hp).flank hc i).1.mono_left (P.T.moving.narrow_flank _ _)
  rintro i _ _ ⟨P,hp,j,hj,rfl⟩ t ht hu d
  have : j=i := Fin.ext hj
  subst j
  obtain ⟨C,hC⟩ := ((hP P hp).flank hc i).2 t ht hu d
  exact ⟨C,hC.filter_mono (P.T.moving.narrow_flank _ _)⟩
end FixedSet
end TestPath
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.FixedLimits
section -- module Hilbert16.Flags.Intrinsic.RegisterRestriction
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Register
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  (C : L.Register bg y) {U : Tree n (ι→ℂ) q} {c : ℂ} {J : Set (ι→ℂ)}
public def restrictions : L.Register bg y where
  active i := {s | ∃ p ∈ C.active i,s.Refines p}
  edge q := {s | ∃ p ∈ C.edge q,s.Refines p}
public def Refines (Q : L.Register bg y) := C.Fewer Q.restrictions
lemma Refines.refl : C.Refines C :=
  ⟨fun _ s hs => ⟨s,hs,Sight.Refines.refl _⟩,fun _ j hj => ⟨j,hj,Junction.Refines.refl _⟩⟩
variable {C} {P Q : L.Register bg y}
lemma Fewer.refines (h : C.Fewer P) : C.Refines P :=
  ⟨fun i _ hs => (Refines.refl P).1 i (h.1 i hs),fun i _ hs => (Refines.refl P).2 i (h.2 i hs)⟩
lemma Refines.trans (h : C.Refines P) (k : P.Refines Q) : C.Refines Q := by
  constructor
  · intro i s hs
    obtain ⟨p,hp,hr⟩ := h.1 i hs
    obtain ⟨r,hs,ht⟩ := k.1 i hp
    exact ⟨r,hs,hr.trans ht⟩
  intro i j hj
  obtain ⟨p,hp,hr⟩ := h.2 i hj
  obtain ⟨r,hs,ht⟩ := k.2 i hp
  exact ⟨r,hs,hr.trans ht⟩
theorem Refines.first {M : ℝ} (h : C.Refines (Register.first L M bg y)) : C.Fewer (Register.first L M bg y) := by
  constructor
  · intro i s hs
    obtain ⟨v,hv,he⟩ := h.1 i hs
    exact he.first hv
  intro q t ht
  obtain ⟨v,hv,he⟩ := h.2 q ht
  exact he.first hv
theorem Refines.fields (h : C.Refines P) : P.panel.fields q ≤ C.panel.fields q := by
  intro F hF
  refine C.fields_iff.mpr fun i hi s hs => ?_
  obtain ⟨p,hp,hr⟩ := h.1 i hs
  exact hr.tests (P.fields_iff.mp hF i hi p hp)
theorem Refines.checked (h : C.Refines P) (hu : P.panel.Checked U) : C.panel.Checked U := by
  induction q with
  | zero => exact C.fields_zero
  | succ q ih =>
    refine ⟨h.fields hu.1,fun j hj => ?_,fun t => ih (hu.2.2 t)⟩
    obtain ⟨p,hp,hr⟩ := h.2 _ hj
    exact hr.crosses (hu.2.1 p hp)
theorem Refines.ends (h : C.Refines P) (hu : P.EndsIn J) : C.EndsIn J := by
  intro j hj
  obtain ⟨p,hp,hr⟩ := h.2 _ hj
  exact hr.read (fun _ _ w => w.2 ∈ J) (hu p hp)
theorem Refines.limits (h : C.Refines P) (hu : P.Limits U c) : C.Limits U c := by
  constructor
  · intro i hi s hs
    obtain ⟨p,hp,hr⟩ := h.1 _ hs
    exact hr.reaches (hu.active _ hi p hp)
  · intro i hi j hj
    obtain ⟨p,hp,hr⟩ := h.2 _ hj
    intro S hs
    exact hr.read (fun _ _ w => (U.centralBranch i.val).root w ∈ S) ((hu.edge _ hi p hp).eventually hs)
  intro i hi j hj t ht ht' d
  obtain ⟨p,hp,hr⟩ := h.2 _ hj
  exact hr.term (hu.exclude _ hi p hp t ht ht' d)
end Hilbert16.Flags.Layout.Register
end
end -- module Hilbert16.Flags.Intrinsic.RegisterRestriction
section -- module Hilbert16.Flags.Intrinsic.SampleFirst
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {M : ℝ}
namespace TestPath.FixedSet
public def Same (P : FixedSet L bg y) :=
  ∀ i : Fin (n+1),P.inputs i.val =ᶠ[P.T.moving.narrow i 0] P.inputs (i.val+1) ∧
    P.phases i =ᶠ[P.T.moving.narrow i 0] coord i ∘ P.inputs (i.val+1)
theorem first [l.NeBot] {S : Set (FixedSet L bg y)} (hs : ∀ P ∈ S,M ≤ P.A ∧ P.Same) :
    (register S).Fewer (Register.first L M bg y) := by
  constructor
  · rintro i _ ⟨P,hp,rfl⟩ F ⟨v,hv⟩
    exact ((P.hv i).freezes P.hc P.hA P.hU (hv P.A (hs P hp).1)).mono fun _ he => ⟨v,he⟩
  rintro q _ ⟨P,hp,i,hi,rfl⟩
  exact ⟨i,hi,((hs P hp).2 i).1,((hs P hp).2 i).2,false,(P.hv i).narrow P.hc P.hU⟩
end TestPath.FixedSet
namespace Deck.SampleSet
public def Same (P : SampleSet L bg y) :=
  ∀ i s,P.D.Inward bg y P.B P.A P.p i s → P.D.previous bg P.base i =ᶠ[s] P.D.raw bg i
theorem first [l.NeBot] {S : Set (SampleSet L bg y)} {E : L.Register bg y}
    (he : E.Fewer (Register.first L M bg y)) (hs : ∀ P ∈ S,M ≤ P.A ∧ P.Same) :
    (register S E).Fewer (Register.first L M bg y) := by
  constructor
  · rintro i _ (hx|⟨P,hp,rfl⟩)
    · exact he.1 _ hx
    rintro F ⟨v,hv⟩
    exact (P.H.freezes (hv P.A (hs P hp).1)).mono fun _ h => ⟨v,h⟩
  rintro q _ (hx|⟨P,hp,i,hi,s,hz,ht,rfl⟩)
  · exact he.2 _ hx
  exact ⟨i,hi,(hs P hp).2 i s ht,.rfl,false,ht.2⟩
end Deck.SampleSet
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.SampleFirst
section -- module Hilbert16.Flags.OutwardLimit
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι H : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
namespace Outward
open Expansion
variable {E : ∀ i : Fin (n+1),Set (Traced i (ι→ℂ) H)} {Q : L.Register bg y}
theorem diagonal (hq : Q.Fewer (Register.first L M bg y))
    (he : ∀ i e,e ∈ E i → e.j.after =ᶠ[e.j.l] e.j.before) :
    ((((collect (L:=L) (bg:=bg) (y:=y) E))).register Q).Fewer (Register.first L M bg y) := by
  refine ⟨hq.1,?_⟩
  rintro k j (hj|⟨i,hi,ht⟩)
  · exact hq.2 k hj
  refine ⟨i,hi,?_,ht.1,true,ht.arrives⟩
  obtain ⟨e,h⟩ := ht.2
  have hh : ∀ᶠ x in (((collect (L:=L) (bg:=bg) (y:=y) E))).pool i,x.after=x.before := (gathered E).mpr (he i)
  exact (h.mono_right inf_le_left).eventually hh
variable {j : Junction n (ι→ℂ)} (h : (collect (L:=L) (bg:=bg) (y:=y) E).Projects i j)
include h
lemma Projects.limit {F : (Point n (ι → ℂ)) → ℂ} {c : ℂ}
    (he : ∀ e ∈ E i,Tendsto (F ∘ e.j.after) e.j.l (𝓝 c)) : Tendsto (F ∘ j.after) j.l (𝓝 c) := by
  obtain ⟨a,ha⟩ := h.2
  intro s hs
  have ht : ∀ᶠ x in (((collect (L:=L) (bg:=bg) (y:=y) E))).pool i,F x.after ∈ s := (gathered E).mpr fun e he' => he e he' hs
  exact (ha.mono_right inf_le_left).eventually ht
lemma Projects.negative {D : Tree n ((ι → ℂ)) (q+1)} {t : ℝ}
    (he : ∀ e ∈ E i,∀ d,Expansion.Estimate e.j.l (re ∘ e.j.phase) (Tree.crossingTerm e.j.after e.j.phase D t) d)
    (d : ℝ) : Expansion.Estimate j.l (re ∘ j.phase) (Tree.crossingTerm j.after j.phase D t) d := by
  obtain ⟨a,ha⟩ := h.2
  have ht : ∀ᶠ x in (((collect (L:=L) (bg:=bg) (y:=y) E))).pool i,‖Tree.crossingTerm TracePoint.after (TracePhase i) D t x‖ ≤
      Real.exp (0-d*(TracePhase i x).re) := by
    refine (gathered E).mpr fun e he' => ?_
    obtain ⟨K,hK⟩ := he e he' (d+1)
    filter_upwards [hK,e.phase,e.j.large.eventually_ge_atTop K] with x hx hp hk
    have hv := hx.trans (Real.exp_le_exp.mpr (by linarith : K-(d+1)*(re ∘ e.j.phase) x ≤ 0-d*(re ∘ e.j.phase) x))
    simpa only [Tree.crossingTerm,TracePhase,weight,comp_apply,Pi.mul_apply,hp,Junction.record] using hv
  refine ⟨0,?_⟩
  filter_upwards [(ha.mono_right inf_le_left).eventually ht,h.1] with x hx hp
  simpa only [Tree.crossingTerm,TracePhase,weight,comp_apply,Pi.mul_apply,hp,Junction.record] using hx
omit h
public def Traced.Converges (e : Traced i ((ι → ℂ)) H) (D : Tree n ((ι → ℂ)) (n+1)) (c : ℂ) :=
    Tendsto ((D.centralBranch i.val).root ∘ e.j.after) e.j.l (𝓝 c) ∧
    ∀ t ∈ (D.centralBranch (i.val+1)).support.set,t < 0 → ∀ d,
      Expansion.Estimate e.j.l (re ∘ e.j.phase) (Tree.crossingTerm e.j.after e.j.phase (D.centralBranch (i.val+1)) t) d
theorem limits {D : Tree n ((ι → ℂ)) (n+1)} {c : ℂ} (hq : Q.Limits D c)
    (he : ∀ i e,e ∈ E i → e.Converges D c) : ((((collect (L:=L) (bg:=bg) (y:=y) E))).register Q).Limits D c := by
  refine ⟨hq.active,?_,?_⟩
  · rintro i hi j (hj|⟨u,hu,hp⟩)
    · exact hq.edge i hi j hj
    have ht := Fin.ext hu
    subst u
    exact hp.limit (fun e he' => (he i e he').1)
  rintro i hi j (hj|⟨u,hu,hp⟩)
  · exact hq.exclude i hi j hj
  have ht := Fin.ext hu
  subst u
  exact fun t ht hv d => hp.negative (fun e he' => (he i e he').2 t ht hv) d
end Outward
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.OutwardLimit
section -- module Hilbert16.Flags.OutwardMixed
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι H : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open Outward
variable {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
namespace Outward
variable [l.NeBot] {D : Tree n (ι→ℂ) (n+1)} {J : Set (ι→ℂ)} {c : ℂ}
theorem mixed_ends (hs : ∀ P ∈ S,∀ᶠ x in Deck.late P.m P.B,(P.base x).2 ∈ J)
    (he : ∀ P ∈ E,∀ᶠ x in P.T.moving.points 0 (P.T.moving.zone 0),(P.inputs 0 x).2 ∈ J) : ((mixedRegister S E)).EndsIn J := by
  refine ends (E:=samples S E) (Deck.SampleSet.ends (TestPath.FixedSet.ends he) hs) ?_
  rintro e (⟨P,hp,s,hr,hu,rfl⟩|⟨P,hp,ht,hx,rfl⟩)
  · change ∀ᶠ x in s,(P.D.previous bg P.base 0 x).2 ∈ J
    rw [Deck.previous,if_pos rfl]
    exact (hs P hp).filter_mono (((hu 1 one_pos).trans inf_le_left).trans inf_le_left)
  exact (he P hp).filter_mono (P.T.moving.flank_le 0 0)
theorem mixed_limits (hc : D.Cleared J 0) (he : ∀ P ∈ E,P.Complete D J c)
    (hv : ∀ P ∈ S,P.D.Coverage bg P.B P.A P.p c D le_rfl)
    (hb : ∀ P ∈ S,∀ᶠ x in Deck.late P.m P.B,(P.base x).2 ∈ J)
    (hz : ∀ P ∈ S,Tendsto (fun x => D.centerValue (P.base x).2) (Deck.late P.m P.B) (𝓝 c)) :
    ((mixedRegister S E)).Limits D c := by
  refine limits (E:=samples S E) (Deck.SampleSet.limits (TestPath.FixedSet.limits hc he) hc hv hb hz) ?_
  rintro i e (⟨P,hp,s,hr,hu,rfl⟩|⟨P,hp,ht,hx,rfl⟩)
  · have hh : s ≤ Deck.late P.m P.B := ((hu 1 one_pos).trans inf_le_left).trans inf_le_left
    exact (hv P hp).adjacent hc ((hb P hp).filter_mono hh) ((hz P hp).mono_left hh) hr hu
  exact (he P hp).flank hc i
theorem mixed_first (hs : ∀ P ∈ S,M ≤ P.A ∧ ∀ i s,(∀ η>0,s ≤ P.D.overlap bg P.B i P.A P.p η) →
      P.D.previous bg P.base i =ᶠ[s] P.D.raw bg i)
    (he : ∀ P ∈ E,M ≤ P.A ∧ P.OwnPhase ∧ ∀ i,P.inputs i.val =ᶠ[P.T.moving.flank i 0] P.inputs (i.val+1)) :
    ((mixedRegister S E)).Fewer (Register.first L M bg y) := by
  have hS : ∀ P ∈ S,M ≤ P.A ∧ P.Same := fun P hp => ⟨(hs P hp).1,fun i s h => (hs P hp).2 i s h.1⟩
  have hE : ∀ P ∈ E,M ≤ P.A ∧ P.Same := by
    intro P hp
    obtain ⟨ha,hp,ht⟩ := he P hp
    exact ⟨ha,fun i => ⟨(ht i).filter_mono (P.T.moving.narrow_flank _ _),(hp i).filter_mono (P.T.moving.narrow_flank _ _)⟩⟩
  refine diagonal (E:=samples S E) (Deck.SampleSet.first (TestPath.FixedSet.first hE) hS) ?_
  rintro i e (⟨P,hp,s,hr,hu,rfl⟩|⟨P,hp,ht,hx,rfl⟩)
  · exact (hs P hp).2 i s hu
  exact (he P hp).2.2 i
end Outward
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.OutwardMixed
section -- module Hilbert16.Flags.OutwardReal
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι H : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open Outward
variable {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
namespace Outward
variable [l.NeBot] (hc : L.FreezeContext M y bg)
include hc
theorem mixed_avoids
    (hs : ∀ P ∈ S,∀ᶠ x in Deck.late P.m P.B,(P.base x).1 0=(P.D.raw bg 0 x).1 0)
    (he : ∀ P ∈ E,∀ᶠ x in P.T.moving.flank 0 0,(P.inputs 0 x).1 0=(P.inputs 1 x).1 0)
    (j : Junction n ((ι → ℂ))) (hj : j ∈ (mixedRegister S E).edge 0) : ∀ᶠ x in j.l,((j.after x).1 0).im ≠ 0 := by
  have ha : ∀ᶠ x in (mixed S E).pool 0,x.after.1 0 = x.before.1 0 := by
    refine (gathered (samples S E)).mpr ?_
    rintro _ (⟨P,hp,s,hr,hu,rfl⟩|⟨P,hp,ht,hx,rfl⟩)
    · change ∀ᶠ x in s,(P.D.previous bg P.base 0 x).1 0=(P.D.raw bg 0 x).1 0
      rw [Deck.previous,if_pos rfl]
      exact (hs P hp).filter_mono (((hu 1 one_pos).trans inf_le_left).trans inf_le_left)
    exact he P hp
  rcases hj with ((⟨P,hp,i,hi,rfl⟩ | ⟨P,hp,i,hi,s,hr,hu,rfl⟩) | ⟨i,hi,hp⟩)
  all_goals
    have ht : i=0 := Fin.ext hi
    subst i
  · have hj := (P.hv 0).narrow P.hc P.hU
    change ∀ᶠ x in P.T.moving.narrow 0 0,((P.inputs 0 x).1 0).im ≠ 0
    filter_upwards [(he P hp).filter_mono (P.T.moving.narrow_flank _ _),hj.eventually (hc.off_axis 0 false)] with x he hx
    rwa [he]
  · change ∀ᶠ x in s,((P.D.previous bg P.base 0 x).1 0).im ≠ 0
    rw [Deck.previous,if_pos rfl]
    filter_upwards [(hs P hp).filter_mono hu.late,hu.2.eventually (hc.off_axis 0 false)] with x he hx
    rwa [he]
  obtain ⟨e,ht⟩ := hp.2
  filter_upwards [(ht.mono_right inf_le_left).eventually ha,hp.arrives.eventually (hc.off_axis 0 true)] with x he hx
  change (j.after x).1 0 = _ at he
  rwa [he]
end Outward
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.OutwardReal
section -- module Hilbert16.Flags.Intrinsic.MirrorMixed
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Outward
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {M : ℝ}
  {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
  [l.NeBot] (hs : ∀ P ∈ S,P.Reflects) (he : ∀ P ∈ E,P.Reflects)
include hs he
theorem mixed_reflect (i : Fin (n+1)) : Tendsto TracePoint.reflect ((mixed S E).pool i) ((mixed S E).pool i) := by
  apply reflect_gather
  rintro e (⟨P,hp,s,hr,hu,rfl⟩|⟨P,hp,ht,hx,rfl⟩)
  · exact ⟨_,.inl ⟨P,hp,_,_,Deck.SampleSet.mapped_overlap hu,rfl⟩,(hs P hp).copies hu hr⟩
  exact ⟨_,.inr ⟨P,hp,ht,hx,rfl⟩,(he P hp).copies i ht hx⟩
theorem mixed_mirrored (hc : L.FreezeContext M y bg)
    (hm : ∀ P ∈ S,∀ᶠ x in Deck.late P.m P.B,(P.base x).1 0=(P.D.raw bg 0 x).1 0)
    (hf : ∀ P ∈ E,∀ᶠ x in P.T.moving.flank 0 0,(P.inputs 0 x).1 0=(P.inputs 1 x).1 0) :
    (mixedRegister S E).Mirrored := by
  refine Register.Mirrored.of_raw hc.symm ?_ ?_ (mixed_avoids hc hm hf)
  · rintro i _ (⟨P,hp,rfl⟩|⟨P,hp,rfl⟩)
    · exact ⟨_,.inl ⟨P,hp,rfl⟩,(he P hp).sight i⟩
    exact ⟨_,.inr ⟨P,hp,rfl⟩,P.H.reflect_sight i⟩
  rintro q j ((⟨P,hp,i,hi,rfl⟩|⟨P,hp,hj⟩)|⟨i,hi,hj⟩)
  · exact ⟨_,.inl (.inl ⟨P,hp,i,hi,rfl⟩),(he P hp).joint i⟩
  · obtain ⟨g,hg,h⟩ := (hs P hp).inward hj
    exact ⟨g,.inl (.inr ⟨P,hp,hg⟩),h⟩
  exact ⟨_,.inr ⟨i,hi,hj.reflect (mixed_reflect hs he i) hc.symm⟩,le_rfl⟩
end Hilbert16.Flags.Layout.Outward
end
end -- module Hilbert16.Flags.Intrinsic.MirrorMixed
section -- module Hilbert16.Flags.Intrinsic.MirrorPackets
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Moving
variable {U A p : ℝ} {r : Option ℝ} (T : L.Moving m A B U p r)
  {i : Fin (n+1)} {X : β × ℂ → Point n (ι→ℂ)}
public def Reflects (i : Fin (n+1)) (X : β × ℂ → Point n (ι→ℂ)) := ∀ᶠ δ in 𝓝[>] (0:ℝ),
  X ∘ reflectArg =ᶠ[T.points 0 (T.active i δ)] star ∘ X
variable {T}
omit [Fintype ι] in
theorem Reflects.each (h : T.Reflects i X) :
    ∀ᶠ a in m,(T.D a).moving.Reflects i (restrictAt a X) := by
  obtain ⟨δ,hd,h⟩ := ((TestPath.small_parameters one_pos).and h).exists
  filter_upwards [T.individual h] with a ha
  filter_upwards [TestPath.small_parameters hd.1] with ε he
  exact ha.filter_mono ((T.D a).moving.active_mono i 0 ⟨he.1,he.2.trans hd.2⟩ hd he.2)
end Moving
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
include h hR H G
omit [m.NeBot] in
theorem Bounds.reflect_actual (i : Fin (n+1)) : T.Reflects i (D.actual bg ε (i.val+1)) := by
  obtain ⟨η,hη,hr⟩ := ((TestPath.small_parameters one_pos).and (H.reflect_raw i)).exists
  filter_upwards [G.read h hR H (i:=i),TestPath.small_parameters (half_pos hη.1)] with δ hd hδ
  have hv := hδ.2.trans_lt (half_lt_self hη.1)
  have hh := hr.filter_mono (G.active h hR H ⟨hδ.1,hv.le.trans hη.2⟩ hv)
  exact (hd.comp_tendsto (T.reflect_active i 0 δ)).trans (hh.trans (hd.symm.fun_comp star))
include hU
omit [m.NeBot] in
theorem Bounds.reflect_packets (h₀ : base ∘ reflectArg =ᶠ[(late m B)] star ∘ base) :
    ∀ᶠ a in m,∀ f : (OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base) a,(f.packet H hU base).Reflects := by
  have hb : T.Reflects 0 base := .of_forall fun δ => h₀.filter_mono
    ((T.active_zone 0 δ 0).trans (h.late hR))
  filter_upwards [hb.each,eventually_all.mpr (fun i => (G.reflect_actual h hR H i).each)] with a h₀ hi f
  exact ⟨h₀,hi,fun _ => .rfl⟩
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.MirrorPackets
section -- module Hilbert16.Flags.Intrinsic.MirrorRays
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.RaySet
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  (P : RaySet L bg y) {i : Fin (n+1)}
public def Symmetric (i : Fin (n+1)) (q : ℕ) := P.T.Reflects i (P.X q)
public structure Reflects : Prop where
  base : P.Symmetric 0 0
  upper : ∀ i,P.Symmetric i (i.val+1)
variable {P} {s : Filter (P.β × ℂ)}
lemma Symmetric.smaller (hr : P.Symmetric i q) (h : ∀ δ ∈ Ioc (0:ℝ) 1,s ≤ ((P.T)).points 0 (((P.T)).active i δ)) :
    (P.X) q ∘ reflectArg =ᶠ[s] star ∘ (P.X) q := by
  obtain ⟨δ,hδ,hg⟩ := ((TestPath.small_parameters one_pos).and hr).exists
  exact hg.filter_mono (h δ hδ)
variable (h : P.Reflects) (i : Fin (n+1))
include h
lemma Reflects.lower : P.Symmetric (prev i) i.val := by
  by_cases hi : i=0
  · subst i;exact h.base
  have hu : i.val=(prev i).val+1 := by
    have hz : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi
    change _ = i.val-1+1;omega
  rw [hu]
  exact h.upper _
theorem Reflects.sight [l.NeBot] : (P.sight i).Reflected (P.sight i) := by
  refine Sight.Reflected.of_mono ((h.upper i).mono fun δ hd => ?_)
  intro S hS
  change ∀ᶠ x in ((P.T)).points 0 (((P.T)).active i δ),((P.X) (i.val+1) x,x.2) ∈ S at hS
  change ∀ᶠ x in ((P.T)).points 0 (((P.T)).active i δ),(star ((P.X) (i.val+1) x),conj x.2) ∈ S
  filter_upwards [(((P.T)).reflect_active i 0 δ).eventually hS,hd] with x hx hd
  simp only [comp_apply] at hd
  rwa [hd] at hx
private theorem pair (hu : ∀ δ ∈ Ioc (0:ℝ) 1,s ≤ ((P.T)).points 0 (((P.T)).active i δ))
    (hl : ∀ δ ∈ Ioc (0:ℝ) 1,s ≤ ((P.T)).points 0 (((P.T)).active (prev i) δ))
    (hv : Tendsto reflectArg s s) (hp : P.W i =ᶠ[s] coord i ∘ (P.X) (i.val+1))
    (hs : Tendsto (re ∘ P.W i) s atTop) :
    let j : Junction n (ι→ℂ) := ⟨P.β × ℂ,s,P.W i,hs,(P.X) (i.val+1),(P.X) i.val⟩
    j.MapsReflection j reflectArg := by
  have hb := (h.upper i).smaller hu
  exact ⟨hv,hb,(h.lower i).smaller hl,
    (hp.comp_tendsto hv).trans ((hb.fun_comp (coord i)).trans (hp.symm.fun_comp conj))⟩
theorem Reflects.joint : (P.joint i).reflect.Refines (P.joint i) :=
  (pair h i (fun _ hd _ h => (((P.T)).collar_active i 0 hd).mono (fun _ he => he h))
    (fun _ hd => ((P.T)).narrow_child i 0 hd) (((P.T)).reflect_narrow i 0) .rfl (P.tests.similar.narrow_large i 0)).refines
theorem Reflects.copies :
    (P.trace i).Copies (P.trace i) :=
  ⟨reflectArg,pair h i (fun _ hd => ((P.T)).flank_active i 0 hd) (fun _ hd => ((P.T)).flank_child_active i 0 hd)
    (((P.T)).reflect_flank i 0) .rfl (P.tests.side.large i 0),.rfl⟩
lemma Reflects.delay (d : ℕ) : (P.delay d).Reflects :=
  ⟨h.base.mono fun _ hu => hu.filter_mono (P.T.delay_le d _ _),
    fun i => (h.upper i).mono fun _ hu => hu.filter_mono (P.T.delay_le d _ _)⟩
end Hilbert16.Flags.Layout.RaySet
end
end -- module Hilbert16.Flags.Intrinsic.MirrorRays
section -- module Hilbert16.Flags.Variations.BorderMoves
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
variable [l.NeBot] (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
include hg hs
theorem sample_translate {a : ℝ} (ha : 0 < a) (v : ((ι→ℂ))) {S : Set (Point n (ι→ℂ))} (hS : S ∈ (L.sampleBorder y bg i side))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in (L.sampleBorder y bg i side),∀ t : ℂ,‖t‖ ≤ Real.exp (-a*height i w) →
      L.trialPoint bg v w t ∈ S ∧ ∀ j ≤ i,‖coord j (L.trialPoint bg v w t)-coord j w‖ < ε := by
  intro β m _ d B C p P Q h ht hp
  let q := discs (P.border p i side) (fun x => Real.exp (-a*height i (P.point x)))
  have hu := ((h.overlap ht hg hs hp i side).large i le_rfl).comp (show Tendsto Prod.fst q _ from discs.base)
  have hv : Rate q (height i ∘ P.point ∘ Prod.fst) a Prod.snd := by
    intro b hb
    filter_upwards [discs.width,hu.eventually_ge_atTop 0] with x hx hu
    exact hx.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb.le) hu))
  have hr := h.shortMove (v:=v) ht hg hs hp discs.base ha hv
  let T := P.lens bg v d
  obtain ⟨hT,ht',_⟩ := h.lens v ht
  have hm : Tendsto T.point q (L.sampleBorder y bg i side) := (hT.arrives_border ht' hp i side).mono_left hr.captured
  have hb : ∀ᶠ x in q,∀ j ≤ i,‖coord j (T.point x)-coord j (P.point x.1)‖ < ε := by
    apply eventually_all.mpr;intro j
    by_cases hj : j ≤ i
    · have ha := (hr.gap j hj).norm
      rw [norm_zero] at ha
      exact (ha.eventually_lt_const he).mono fun _ h _ => h
    exact .of_forall fun _ h => (hj h).elim
  have hc : ∀ᶠ x in q,L.trialPoint bg v (P.point x.1) x.2 ∈ S ∧
      ∀ j ≤ i,‖coord j (L.trialPoint bg v (P.point x.1) x.2)-coord j (P.point x.1)‖ < ε := by
    filter_upwards [hm.eventually hS,hb,hr.point] with x hh hb he
    rw [← he];exact ⟨hh,hb⟩
  exact discs.every.mp hc
theorem sample_step {w : β → (Point n (ι→ℂ))} (hw : Tendsto w m (L.sampleBorder y bg i side)) (v : ((ι→ℂ))) {t : β → ℂ} {a : ℝ} (ha : 0 < a)
    (ht : Rate m (height i ∘ w) a t) :
    Tendsto (fun x => L.trialPoint bg v (w x) (t x)) m (L.sampleBorder y bg i side) ∧
      ∀ j ≤ i,Tendsto (fun x => coord j (L.trialPoint bg v (w x) (t x))-coord j (w x)) m (𝓝 0) := by
  have hb := ht _ (half_lt_self ha)
  constructor
  · intro S hS
    change ∀ᶠ x in m,L.trialPoint bg v (w x) (t x) ∈ S
    filter_upwards [hw.eventually (sample_translate hg hs (half_pos ha) v hS one_pos),hb] with x hx ht
    exact (hx _ ht).1
  intro j hj
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hw.eventually (sample_translate hg hs (half_pos ha) v (L.sampleBorder y bg i side).univ_sets he),hb] with x hx ht
  rw [dist_zero_right];exact (hx _ ht).2 j hj
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.BorderMoves
section -- module Hilbert16.Flags.Variations.BorderDisplacement
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
variable [l.NeBot] (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
open scoped Classical
lemma rate_reheight {E : Type} [NormedAddCommGroup E] {U V : β → ℝ} {a : ℝ} {t : β → E}
    (hu : Tendsto U m atTop) (hd : Tendsto (fun x => V x-U x) m (𝓝 0))
    (ht : Rate m U a t) : Rate m V a t := by
  intro b hb
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  have hh := hd.const_mul b
  rw [mul_zero] at hh
  filter_upwards [ht c hc',(hu.const_mul_atTop (sub_pos.mpr hc)).eventually_ge_atTop 1,
    hh.eventually_le_const one_pos] with x hx hu hv
  exact hx.trans (Real.exp_le_exp.mpr (by linarith only [hu,hv]))
omit [l.NeBot] in
lemma trial_rebuild (w : (Point n (ι→ℂ))) (b v : ((ι→ℂ))) (t : ℂ) :
    L.trialPoint bg v (L.rebuild bg (w.1,b)) t = L.rebuild bg (w.1,b+t • v) := by
  unfold trialPoint
  refine (L.rebuild_balanced _ _).unique (L.rebuild_balanced _ _) rfl ?_
  intro j hj
  simp [rebuild,L.regenerated_free bg hj]
include hg hs
theorem sample_move {w : β → (Point n (ι→ℂ))} (hw : Tendsto w m (L.sampleBorder y bg i side)) {v : β → ((ι→ℂ))} {a : ℝ} (ha : 0 < a)
    (hv : Rate m (height i ∘ w) a v) :
    let z := fun x => L.rebuild bg ((w x).1,(w x).2+v x)
    Tendsto z m (L.sampleBorder y bg i side) ∧ ∀ j ≤ i,Tendsto (fun x => coord j (z x)-coord j (w x)) m (𝓝 0) := by
  let Z := fun (s:Finset ι) (x:β) => L.rebuild bg ((w x).1,(w x).2+∑ k ∈ s,Pi.single k (v x k))
  have hh (s:Finset ι) : Tendsto (Z s) m (L.sampleBorder y bg i side) ∧ ∀ j ≤ i,Tendsto (fun x => coord j (Z s x)-coord j (w x)) m (𝓝 0) := by
    induction s using Finset.induction with
    | empty =>
      have he : w =ᶠ[m] Z ∅ := by
        filter_upwards [hw.eventually sample_balanced] with x hx
        simp only [Z,Finset.sum_empty,add_zero,Prod.mk.eta,hx.fixed]
      refine ⟨hw.congr' he,fun _ _ => tendsto_const_nhds.congr' ?_⟩
      filter_upwards [he] with x hx;rw [hx,sub_self]
    | @insert k s hk ih =>
      have hv' := hv.of_le (g:=fun x => v x k) (.of_forall fun x => norm_le_pi_norm (v x) k)
      have hu := ((sample_overlap hg hs).pull hw).large i le_rfl
      have ht := continuous_re.continuousAt.tendsto.comp (ih.2 i le_rfl)
      have ht' : Rate m (height i ∘ Z s) a (fun x => v x k) := rate_reheight hu ht hv'
      have h₂ := sample_step hg hs ih.1 (Pi.single k 1) ha ht'
      have he (x) : L.trialPoint bg (Pi.single k 1) (Z s x) (v x k) = Z (insert k s) x := by
        simp only [Z,trial_rebuild,← Pi.single_smul,smul_eq_mul,mul_one,Finset.sum_insert hk]
        rw [add_assoc,add_comm (∑ j ∈ s,Pi.single j (v x j))]
      simp only [he] at h₂
      refine ⟨h₂.1,fun j hj => ?_⟩
      simpa only [sub_add_sub_cancel,zero_add] using (h₂.2 j hj).add (ih.2 j hj)
  simpa only [Z,Finset.univ_sum_single] using hh Finset.univ
theorem sample_displacement {w z : β → (Point n (ι→ℂ))} (hw : Tendsto w m (L.sampleBorder y bg i side)) {a : ℝ} (ha : 0 < a)
    (hv : Rate m (height i ∘ w) a (fun x => (z x).2-(w x).2))
    (he : ∀ᶠ x in m,L.Balanced bg (z x) ∧ ∀ j,¬ L.dep j → (w x).1 j=(z x).1 j) :
    Tendsto z m (L.sampleBorder y bg i side) ∧ ∀ j ≤ i,Tendsto (fun x => coord j (z x)-coord j (w x)) m (𝓝 0) := by
  let u := fun x => L.rebuild bg ((w x).1,(w x).2+((z x).2-(w x).2))
  have hh : u =ᶠ[m] z := by
    filter_upwards [he] with x hx
    dsimp only [u];rw [add_sub_cancel]
    exact (L.rebuild_balanced _ _).unique hx.1 rfl (fun j hj => (L.regenerated_free bg hj _).trans (hx.2 j hj))
  obtain ⟨h₁,h₂⟩ := sample_move hg hs hw ha hv
  exact ⟨h₁.congr' hh,fun j hj => (h₂ j hj).congr' (hh.mono fun x h =>
    congrArg (fun t => coord j t-coord j (w x)) h)⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.BorderDisplacement
section -- module Hilbert16.Flags.Variations.Overlap
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit Layout Transfer Asymptotics
variable {α κ Y : Type} {m : Filter α} {l : Filter κ} {f : Frame α} {n : ℕ}
  {L : Layout f m n} {i j : Fin (n+1)} {x z : κ → Point n Y} {t : κ → ℂ}
  {H : Site L i x t l} {U V W : κ → ℝ}
lemma Masks.Surplus.down {M : Masks l} (hg : M.Surplus U)
    (hv : Tendsto V l atTop) (h : CostsAtMost l V U) : M.Surplus V := by
  obtain ⟨b,_,hb⟩ := h
  intro c
  filter_upwards [hg (|c| * b),hb,hv.eventually_ge_atTop 0] with a ha hh hv d hd
  refine ((mul_le_mul_of_nonneg_right (le_abs_self _) hv).trans ?_).trans (ha d hd)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
theorem Site.parent_surplus (H : Site L i x t l) (hu : Tendsto U l atTop)
    (hx : CostsAtMost l U (height i ∘ x)) : H.masks.Surplus U := by
  obtain ⟨b,hb,hh⟩ := hx
  apply H.masks.surplus.down hu
  refine ⟨b,hb,hh.mono fun a ha => ha.trans (mul_le_mul_of_nonneg_left ?_ hb.le)⟩
  change ((x a).1 i).re ≤ 1 + ((x a).1 i).re + costHeight i (t a)
  linarith [costHeight_nonneg i (t a)]
theorem Overlap.child_surplus (h : Overlap L j z l) (H : Site L i x t l)
    (hi : i.val+1 = j.val) (hc : ∀ᶠ a in l,L.WeightCover i (x a) (z a)) :
    H.masks.Surplus (height j ∘ z) := by
  intro C
  have ht : ∀ᶠ a in l,∀ k s,allowed L i k s → (8*C)*height j (z a) ≤ compensated k s (z a) := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun s => ?_
    by_cases hk : allowed L i k s
    · obtain ⟨hd,hg,hl,hs⟩ := hk
      exact (h.cost k s hd (by omega) (by omega) (fun u hu => lt_of_le_of_lt (hs u hu) (by omega))
        (8*C)).mono fun _ h _ => h
    exact .of_forall fun _ h => (hk h).elim
  filter_upwards [ht,hc] with a ha hb d hd
  obtain ⟨k,s,hs,rfl⟩ := (weight_iff L i d (x a)).mp hd
  have hr := (ha k s hs).trans (hb k s hs.1 hs.2.2.1 hs.2.2.2)
  change C*height j (z a) ≤ _
  linarith
theorem Overlap.child_cost (h : Overlap L j z l) (H : Site L i x t l)
    (hi : i < j) (ht : Rate l (height j ∘ z) 0 (fun a => |(t a).im|⁻¹))
    (hx : CostsAtMost l (height i ∘ x) (height i ∘ z)) :
    CostsLess l H.masks.V (height j ∘ z) :=
  H.child_cost (h.large j le_rfl) ht ((CostsLess.of_little (h.large j le_rfl) (h.lower i hi)).down hx)
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.Variations.Overlap
section -- module Hilbert16.Flags.Variations.BorderCosts
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
variable [l.NeBot] (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
variable {j : Fin (n+1)} {u x : β → Point n (ι→ℂ)} {t : β → ℂ} {H : Site L j x t m}
omit [Fintype ι] [l.NeBot] in
lemma nearby_surplus (ho : Response.Overlap L i u m) (hi : j.val+1=i.val)
    (hn : Response.Nearby (b:=i) (x:=u) (m:=m) x) (hh : Coupled L i u m x) (H : Site L j x t m) :
    H.masks.Surplus (height i ∘ u) := by
  intro C
  have ht : ∀ᶠ a in m,∀ k s,allowed L j k s → C*height i (u a) ≤ compensated k s (x a) := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun s => ?_
    by_cases hk : allowed L j k s
    · obtain ⟨hd,hg,hl,hs⟩ := hk
      exact (ho.near_cost hn hh k s hd (by omega) (by omega) (fun v hv => lt_of_le_of_lt (hs v hv) (by omega)) C).mono fun _ h _ => h
    exact .of_forall fun _ h => (hk h).elim
  filter_upwards [ht] with a ha d hd
  obtain ⟨k,s,hs,rfl⟩ := (weight_iff L j d (x a)).mp hd
  exact ha k s hs
include hg hs
theorem border_costs (hu : Tendsto u m (L.sampleBorder y bg i side)) (hv : Rate m (height i ∘ u) 0 (fun a => |(t a).im|⁻¹))
    (hx : Active H bg (lift y)) (hj : j=i ∨ j.val+1=i.val)
    (he : ∀ k ≤ j,∃ C,∀ᶠ a in m,‖coord k (x a)-coord k (u a)‖ ≤ C) :
    H.masks.Surplus (height i ∘ u) ∧ CostsAtMost m H.masks.V (height i ∘ u) ∧ (j < i → CostsLess m H.masks.V (height i ∘ u)) := by
  have ho : Response.Overlap L i u m := (sample_overlap hg hs).pull hu
  have ht := ho.large i le_rfl
  obtain ⟨C,hC⟩ := he j le_rfl
  have ht' : ∀ᶠ a in m,|height j (x a)-height j (u a)| ≤ C :=
    hC.mono fun _ h => (abs_re_le_norm _).trans h
  have ha : CostsAtMost m (height j ∘ x) (height j ∘ u) :=
    CostsAtMost.of_close (ho.large j (by omega)) (b:=C)
      (ht'.mono fun a h => by change height j (x a) ≤ height j (u a)+C; linarith [le_of_abs_le h])
  rcases hj with rfl|hj
  · have hh : CostsAtMost m (height j ∘ u) (height j ∘ x) := by
      refine ⟨2,by norm_num,?_⟩
      filter_upwards [ht',ht.eventually_ge_atTop (2*C)] with a h hg
      change height j (u a) ≤ 2*height j (x a)
      change 2*C ≤ height j (u a) at hg
      linarith [neg_le_of_abs_le h]
    exact ⟨H.parent_surplus ht hh,H.parent_cost ht hv ha,fun h => (lt_irrefl _ h).elim⟩
  have hn : Response.Nearby (b:=i) (x:=u) (m:=m) x := fun k hk => he k (by omega)
  have hh : Coupled L i u m x := by
    refine hn.coupled (hu.eventually sample_balanced) hx.exacts ?_
    intro k hk
    have he := (((hg k hk).continuousAt.tendsto.comp (sample_center.comp hu)).sub
      ((hg k hk).continuousAt.tendsto.comp hx.base)).norm
    rw [sub_self,norm_zero] at he
    exact ⟨1,he.eventually_le_const one_pos⟩
  have hb := ho.child_cost H (by omega) hv ha
  exact ⟨nearby_surplus ho hj hn hh H,hb.bound,fun _ => hb⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.BorderCosts
section -- module Hilbert16.Flags.Variations.RecoveredPlace
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
public def recoveredPlace (z : (Point n (ι→ℂ))) := Complex.log (Complex.log (z.1 0))
omit [Fintype ι] [l.NeBot] in
theorem recover_angle (a : α) (b : Fin (n+1) → ℂ → ℂ) (t : ℂ) (ha : 0 < L.anchorLog 0 a)
    (ht : |t.im| ≤ 1) (hb : |(L.path a b 0 t).im| ≤ Real.pi/2) :
    (Complex.log (Complex.log (Complex.exp (L.path a b 0 t)))).im = t.im := by
  have hu := abs_le.mp hb
  have hv := abs_le.mp ht
  have hh : L.path a b 0 t = L.anchorLog 0 a * Complex.exp t := by
    rw [L.path_rule];simp [rule,L.zero_free,slow]
  rw [Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),hh,
    Complex.log_ofReal_mul ha (Complex.exp_ne_zero _),Complex.log_exp (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])]
  simp
include hc
theorem TargetFamily.TargetJets.part_place (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hA : M ≤ A) (hp : 2 ≤ p) (i : Fin (n+1)) {δ : ℝ} (hδ : δ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ x in P.part A p i δ,(recoveredPlace (P.point x)).im = (P.place x).im := by
  rcases m.eq_or_neBot with hm|hm
  · simp [TargetFamily.part,hm]
  obtain ⟨_,T,_⟩ := h.fixedTest ht hc.analytic hc.symm hc.fixed hA univ_mem 0 hp
  have he : P.part A p i δ ≤ m := inf_le_left
  have hu := (T.part i hδ).mono_right ((T.family.active_zone i δ 0).trans (T.family.zone_le (Fin.zero_le i) 0))
  have hv := (ht.height.congr' (h.place.mono fun _ h => congrArg im h)).abs
  rw [abs_zero] at hv
  filter_upwards [T.same_point.filter_mono he,T.same.filter_mono he,P.far.anchors.filter_mono he,
    hu.eventually (T.family.here 0 (T.family.zone 0)),(hv.eventually_le_const one_pos).filter_mono he] with x hx ha hb hu ht
  rw [← hx]
  refine recover_angle (L:=L) (T.family.a x) (T.family.b x) (P.place x) ?_ ht ?_
  · rw [ha.1];exact zero_lt_one.trans_le hb.2
  exact ((T.family.D x).zone_sector 0 hu.1).2.2
theorem TargetFamily.TargetJets.border_place (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hp : 2 ≤ p) (i : Fin (n+1)) (side : Bool) :
    ∀ᶠ x in P.border p i side,(recoveredPlace (P.point x)).im = (P.place x).im := by
  rcases m.eq_or_neBot with hm|hm
  · rw [show P.border p i side = ⊥ from bot_unique ((P.border_le ..).trans_eq hm)];simp
  obtain ⟨_,T,_⟩ := h.fixedTest ht hc.analytic hc.symm hc.fixed le_rfl univ_mem 0 hp
  exact (h.part_place hc ht le_rfl hp i ⟨one_pos,le_rfl⟩).filter_mono
    (T.border_part i side ⟨one_pos,le_rfl⟩ (.inl rfl))
theorem FreezeContext.recovered_height (i : Fin (n+1)) (side : Bool) :
    Rate (L.sampleBorder y bg i side) (height i) 0 (fun z => |(recoveredPlace z).im|⁻¹) ∧
    ∀ᶠ z in L.sampleBorder y bg i side,(recoveredPlace z).im ≠ 0 := by
  constructor
  · intro a ha β m _ d B C p P Q h ht hp
    filter_upwards [h.border_place hc ht hp i side,(h.border_height ht hc.analytic hc.symm hp i side).1 a ha] with x he hx
    change ‖|(recoveredPlace (P.point x)).im|⁻¹‖ ≤ _
    rw [he];exact hx
  intro β m _ d B C p P Q h ht hp
  filter_upwards [h.border_place hc ht hp i side,(h.border_height ht hc.analytic hc.symm hp i side).2] with x he hx
  rwa [he]
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.RecoveredPlace
section -- module Hilbert16.Flags.Variations.BorderSight
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
variable {j : Fin (n+1)} (hj : j=i ∨ j=prev i)
  {z : β → Point n (ι→ℂ)} {F : Point n (ι→ℂ) → ℂ} {S : RowFormula n (ι→ℂ)}
include hc hj
lemma border_priced (a : ℝ) : ∀ᶠ w in (L.sampleBorder y bg i side),L.Compensation j w 1 (jetPrice j w (recoveredPlace w) a) := by
  intro β m _ d B C p P Q h ht hp
  obtain ⟨_,T,_⟩ := h.fixedTest ht hc.analytic hc.symm hc.fixed le_rfl univ_mem 0 hp
  have he := T.border_part i side ⟨one_pos,le_rfl⟩ hj
  filter_upwards [h.border_place hc ht hp i side,
    (h.priced_cost ht hc.analytic hc.symm hc.fixed le_rfl hp ⟨one_pos,le_rfl⟩ one_pos j a).filter_mono he] with x hv hx
  simpa only [jetPrice,costHeight,hv] using hx
lemma border_size (k : Fin (n+1)) (hk : k ≤ j) :
    ∀ᶠ w in (L.sampleBorder y bg i side),‖w.1 k‖ ≤ Real.exp ((1+1/M)*(1+(w.1 j).re)) := by
  intro β m _ d B C p P Q h ht hp
  obtain ⟨_,T,_⟩ := h.fixedTest ht hc.analytic hc.symm hc.fixed le_rfl univ_mem 0 hp
  exact ((h.part_sizes ht hc.analytic hc.symm hc.fixed le_rfl hp ⟨one_pos,le_rfl⟩ j).2 k hk).filter_mono
    (T.border_part i side ⟨one_pos,le_rfl⟩ hj)
theorem FreezeContext.border_active (hz : Tendsto z m (L.sampleBorder y bg i side)) :
    ∃ H : Site L j z ((recoveredPlace ∘ z)) m,Active H bg (lift y) := by
  have hj' : j ≤ i := hj.elim le_of_eq fun h => by rw [h];change i.val-1 ≤ i.val;omega
  have hu := ((sample_overlap hc.analytic hc.symm).pull hz).large j hj'
  have H : Site L j z ((recoveredPlace ∘ z)) m := ⟨tendsto_atTop_mono (fun x => le_trans (le_add_of_nonneg_left zero_le_one)
    (le_add_of_nonneg_right (costHeight_nonneg j _))) hu,fun C => hz.eventually (border_priced hc hj C)⟩
  refine ⟨H,hz.eventually sample_balanced,fun k hk => ⟨1+1/M,?_⟩,sample_center.comp hz,hc.analytic⟩
  have hM : 0 < M := by linarith [hc.fixed.large]
  filter_upwards [hz.eventually (border_size hc hj k hk)] with x hx
  exact hx.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (costHeight_nonneg _ _)) (by positivity)))
theorem SingleBorder.uses (hz : L.SingleBorder y bg i side (map z m)) (hA : M ≤ A)
    (hf : L.RowFreezes bg y A j F S) : samples L j z ((recoveredPlace ∘ z)) bg F S m := by
  obtain ⟨γ,k,d,B,C,p,P,Q,h,ht,hp,hw⟩ := hz
  rcases k.eq_or_neBot with h₀|h₀
  · have he : P.border p i side = ⊥ := bot_unique ((P.border_le ..).trans_eq h₀)
    rw [he,map_bot,le_bot_iff,map_eq_bot_iff] at hw
    exact fun _ => ⟨1,one_pos,0,by simp [hw]⟩
  obtain ⟨_,T,_⟩ := h.fixedTest ht hc.analytic hc.symm hc.fixed hA univ_mem 0 hp
  obtain ⟨δ,hδ,hr⟩ := ((TestPath.small_parameters one_pos).and (hf P h ht hp)).exists
  intro N
  obtain ⟨r,hr,C,hC⟩ := hr N
  refine ⟨r,hr,C,?_⟩
  have hd : ∀ᶠ w in map P.point (P.border p i side),L.FrozenAt bg j F S N r (jetPrice j w (recoveredPlace w) C) w := by
    apply eventually_map.mpr
    filter_upwards [h.border_place hc ht hp i side,hC.filter_mono (T.border_part i side hδ hj)] with x he hx
    simpa only [jetPrice,costHeight,he] using hx
  exact eventually_map.mp (hd.filter_mono hw)
public def borderSight (hz : Tendsto z m (L.sampleBorder y bg i side)) : L.Sight bg y j :=
  ⟨β,z,((recoveredPlace ∘ z)),fun _ => m,.of_forall fun _ => hc.border_active hj hz⟩
theorem SingleBorder.first (hz : L.SingleBorder y bg i side (map z m)) (a : ℝ) :
    borderSight hc hj hz.le ∈ (Register.first L a bg y).active j := by
  rintro F ⟨S,hF⟩
  exact .of_forall fun _ => ⟨S,hz.uses hc hj (le_max_left M a) (hF _ (le_max_right M a))⟩
theorem Register.samples_border (C : L.Register bg y) (hz : Tendsto z m (L.sampleBorder y bg i side))
    (hs : borderSight hc hj hz ∈ C.active j) (hF : F ∈ C.panel.fields (j.val+1)) :
    ∃ S,samples L j z ((recoveredPlace ∘ z)) bg F S m := by
  obtain ⟨_,hv⟩ := (C.fields_at.mp hF _ hs).exists
  exact hv
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.BorderSight
section -- module Hilbert16.Flags.Variations.Retarget
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
open Asymptotics
namespace TargetFamily
variable (P bg) (w : β → (ι→ℂ))
public def retarget : L.TargetFamily m B (Y:=ι→ℂ) :=
  { P with ord := w
           background := fun x j z => if z=P.place x ∧ z.im ≠ 0 then bg j (w x) else P.background x j z }
public def alter (Q : β → Gaussian.Request ι d) (x : β) := { Q x with target := w x }
omit [l.NeBot] [Fintype ι] in
lemma retarget_real (x : β) (j : Fin (n+1)) (t : ℝ) : ((P.retarget bg w)).background x j t = P.background x j t := by
  simp [retarget]
variable {P bg w}
omit [l.NeBot] in
lemma Reaches.retarget {x : β} {u v : ((ι→ℂ))} (h : P.Reaches bg x u v)
    (h₀ : (P.place x).im = 0 → w x = P.ord x) : ((P.retarget bg w)).Reaches bg x u v := by
  refine ⟨fun j hj => ?_,fun j hj => ?_,fun j hj => ?_⟩
  · by_cases hz : (P.place x).im = 0
    · simpa [TargetFamily.retarget,hz,h₀ hz] using h.target j hj
    simp [TargetFamily.retarget,hz]
  · rw [P.retarget_real];exact h.center j hj
  rw [funext (P.retarget_real bg w x j)];exact h.speed j hj
include hc
theorem TargetJets.retarget (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    {k : ℕ} (hd : d ≤ k) (hw : ∀ᶠ x in m,‖w x-P.ord x‖ ≤ |(P.place x).im|^(k+3)) :
    ((P.retarget bg w)).TargetJets bg (alter w Q) ∧ Gaussian.Request.Receding (alter w Q) y (C+1) m ∧
      P.Shift (P.retarget bg w) k ∧ ((P.retarget bg w)).point =ᶠ[m] fun x => L.rebuild bg ((P.point x).1,w x) := by
  have hr : ∀ᶠ x in m,((P.retarget bg w)).Reaches bg x (lift (Q x).center) (lift ((Q x).jets 0)) := by
    filter_upwards [h.reach,hw] with x hx hw
    refine hx.retarget fun hz => ?_
    rw [hz,abs_zero,zero_pow (by omega)] at hw
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hw)
  have hv : (((P.retarget bg w)).ord-P.ord) =O[m] (fun x => |(P.place x).im|^(k+3)) :=
    IsBigO.of_bound 1 (by
      filter_upwards [hw] with x hx
      simpa [TargetFamily.retarget,Real.norm_eq_abs] using hx)
  refine ⟨⟨h.pos,h.place,.of_forall fun _ => rfl,hr⟩,⟨ht.value,ht.jets,ht.height,?_⟩,h.compare_shift (U:=P.retarget bg w) ht hc.analytic rfl rfl hr k hv,?_⟩
  · have hz := ht.height.abs
    rw [abs_zero] at hz
    filter_upwards [hw,h.place,h.target,ht.accurate,hz.eventually_le_const one_pos] with x hw he hu ha hb
    change ‖w x-(Q x).taylor‖ ≤ (C+1)*|(Q x).place.im|^(d+3)
    rw [← he,← hu] at hw
    have hh := hw.trans (pow_le_pow_of_le_one (abs_nonneg _) hb (Nat.add_le_add_right hd 3))
    rw [add_mul,one_mul,add_comm (C*_)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hh ha)
  filter_upwards [hr,h.reach] with x hx hy
  have hh : L.Balanced bg (((P.retarget bg w)).point x) := by rw [hx.point];exact L.joint_balanced _ _ _
  refine hh.unique (L.rebuild_balanced _ _) rfl fun j hj => ?_
  change Complex.exp (L.path (P.anchor x) (((P.retarget bg w)).background x) j (P.place x)) = _
  rw [L.free_path_independent _ _ (P.background x) _ hj]
  exact (L.regenerated_free bg hj ((P.point x).1,w x)).symm
end TargetFamily
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.Retarget
section -- module Hilbert16.Flags.Variations.RimShift
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
namespace TargetFamily
variable {U : L.TargetFamily m B (Y:=ι→ℂ)} {k : ℕ}
omit [l.NeBot] in
lemma TargetJets.pull_border {γ : Type} {s : Filter γ} {π : γ → β} (h : P.TargetJets bg Q)
    (hπ : Tendsto π s m) : (P.reindex hπ).TargetJets bg (Q ∘ π) :=
  ⟨h.pos,hπ.eventually h.place,hπ.eventually h.target,(hπ.eventually h.reach).mono fun _ h => ⟨h.target,h.center,h.speed⟩⟩
omit [l.NeBot] in
lemma receding_pull {γ : Type} {s : Filter γ} {π : γ → β} (h : Gaussian.Request.Receding Q y C m)
    (hπ : Tendsto π s m) : Gaussian.Request.Receding (Q ∘ π) y C s :=
  ⟨h.value.comp hπ,h.jets.comp hπ,h.height.comp hπ,hπ.eventually h.accurate⟩
include hc
theorem Shift.rims (h : P.Shift U k) (S : P.Attains bg univ)
    (hU : U.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hp : 2 ≤ p) (hk : p ≤ (k:ℝ)) (i : Fin (n+1)) : P.rim i p ≤ U.rim i (p+1) := by
  let r := P.rim i p
  have he : Tendsto id r m := tendsto_id.mono_left (P.rim_le i p)
  have hw (A : ℝ) (ha : M ≤ A) : ∀ᶠ x in r,U.place x ∈ L.targetZone (U.anchor x) (U.background x) A B (p+1) i :=
    ((h.reindex he).zone (S.reindex he) (by linarith [hc.fixed.large]) hp (lt_add_one p) hk (P.rim_zone i p A)).mono
      fun _ h => h.1
  have hv : ∀ᶠ x in r,∀ j < i,0 ≤ ((U.point x).1 j).re := by
    have hh := (hU.pull_border he).budget_zone (receding_pull ht he) hc.analytic hc.symm hc.fixed le_rfl
      (hp.trans (lt_add_one p).le) (hw M le_rfl)
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j < i
    · exact ((hh.large j hj.le).eventually_ge_atTop 0).mono fun _ h _ => h
    exact .of_forall fun _ h => (hj h).elim
  refine le_inf (le_inf (P.rim_le i p) (le_iInf fun A => le_principal_iff.mpr ?_)) (map_le_iff_le_comap.mp ?_)
  · filter_upwards [hw (max M A) (le_max_left _ _),hv] with x hx hy
    exact ⟨hx.1,hx.2.trans (U.wall_antitone i hy (p+1) (le_max_right ..))⟩
  have ha : Tendsto (fun x => U.margin i x-P.margin i x) r (𝓝 0) :=
    (h.reindex he).margin_close (S.reindex he) ((P.rim_zone i p M).mono fun _ h => h.1.2.1)
  change Tendsto (U.margin i) r (𝓝 0)
  simpa only [sub_add_cancel,add_zero] using ha.add (P.rim_margin i p)
omit hc [l.NeBot] [Fintype ι]
variable (P) {γ : Type} (u : γ → β)
theorem border_comap (p i side) :
    comap u (P.border p i side) ≤ (P.reindex (tendsto_comap (f:=u))).border p i side := by
  cases side
  · intro s hs
    apply eventually_comap.mpr
    apply eventually_bind.mpr
    filter_upwards [eventually_bind.mp hs] with ε he
    refine eventually_inf_principal.mpr ?_
    filter_upwards [eventually_comap.mp (eventually_inf_principal.mp he)] with x hx hw z hz
    subst x
    exact hx z rfl hw
  have h : Tendsto u (comap u (P.rim i p)) (P.rim i p) := tendsto_comap
  exact le_inf (le_inf (comap_mono (P.rim_le i p)) (le_iInf fun A => le_principal_iff.mpr (h.eventually (P.rim_zone i p A))))
    (map_le_iff_le_comap.mp ((P.rim_margin i p).comp h))
end TargetFamily
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.RimShift
section -- module Hilbert16.Flags.Variations.EnlargeBorder
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
variable {e : Filter (Point n (ι→ℂ))}
include hc
theorem SingleBorder.enlarge (h : L.SingleBorder y bg i side e) :
    ∃ k : ℕ,∃ r : Filter (Point n (ι→ℂ)),L.SingleBorder y bg i side r ∧
      ∀ s ∈ r,∀ᶠ w in e,∀ a : ((ι→ℂ)),‖a-w.2‖ ≤ |(recoveredPlace w).im|^k → L.rebuild bg (w.1,a) ∈ s := by
  obtain ⟨γ,u,d,B,C,p,P,Q,h,ht,hp,he⟩ := h
  obtain ⟨k,hk⟩ := exists_nat_gt p
  let K := max k d
  let π := (Prod.fst : γ × ((ι→ℂ)) → γ)
  have hπ : Tendsto π (comap π u) u := tendsto_comap
  let R := P.reindex hπ
  let a := fun z : γ × ((ι→ℂ)) => if ‖z.2-R.ord z‖ ≤ |(R.place z).im|^(K+3) then z.2 else R.ord z
  let T := R.retarget bg a
  have hw : ∀ᶠ z in comap π u,‖a z-R.ord z‖ ≤ |(R.place z).im|^(K+3) := by
    refine .of_forall fun z => ?_
    unfold a
    split_ifs with hh
    · exact hh
    rw [sub_self,norm_zero];positivity
  obtain ⟨hT,ht',hR,hv⟩ := (h.pull_border hπ).retarget hc (TargetFamily.receding_pull ht hπ) (le_max_right k d) hw
  obtain ⟨S⟩ := (h.pull_border hπ).attains (TargetFamily.receding_pull ht hπ) hc.analytic hc.symm univ_mem
  have hu : R.border p i side ≤ T.border (p+1) i side := by
    cases side
    · exact hR.joints S i
    exact hR.rims hc S hT ht' hp (hk.le.trans (by exact_mod_cast le_max_left k d)) i
  let r := map T.point (T.border (p+1) i side)
  refine ⟨K+3,r,hT.single ht' (hp.trans (lt_add_one p).le) i side,fun s hs => ?_⟩
  have h₁ : ∀ᶠ z in comap π (P.border p i side),L.rebuild bg ((R.point z).1,a z) ∈ s := by
    have h₀ : ∀ᶠ z in T.border (p+1) i side,T.point z ∈ s := hs
    have h₂ : comap π (P.border p i side) ≤ R.border p i side := P.border_comap π p i side
    filter_upwards [h₀.filter_mono (h₂.trans hu),hv.filter_mono (comap_mono (P.border_le ..))] with z hz he
    exact he ▸ hz
  apply Eventually.filter_mono he
  apply eventually_map.mpr
  filter_upwards [eventually_comap.mp h₁,h.border_place hc ht hp i side] with z hz he v hv
  have ha : a (z,v) = v := by
    apply if_pos
    rwa [he] at hv
  have h₀ := hz (z,v) rfl
  rwa [ha] at h₀
variable {w z : β → Point n (ι→ℂ)}
theorem SingleBorder.displaced (h : L.SingleBorder y bg i side (map w m))
    (hw : ∀ k : ℕ,∀ᶠ x in m,‖(z x).2-(w x).2‖ ≤ |(recoveredPlace (w x)).im|^k)
    (he : ∀ᶠ x in m,L.Balanced bg (z x) ∧ ∀ j,¬L.dep j → (w x).1 j=(z x).1 j) :
    L.SingleBorder y bg i side (map z m) := by
  obtain ⟨k,r,hr,hs⟩ := h.enlarge hc
  refine hr.mono fun s hv => ?_
  change ∀ᶠ x in m,z x ∈ s
  filter_upwards [eventually_map.mp (hs _ hv),hw k,he] with x ht hu he
  have ha : L.rebuild bg ((w x).1,(z x).2) = z x :=
    (L.rebuild_balanced _ _).unique he.1 rfl (fun j hj => (L.regenerated_free bg hj _).trans (he.2 j hj))
  rw [← ha];exact ht _ hu
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.EnlargeBorder
section -- module Hilbert16.Flags.Variations.Observed
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
variable {j : Junction n (ι→ℂ)} {k : Fin (n+1)}
namespace Register
variable (R : L.Register bg y)
public def upperSights (k : Fin (n+1)) : Set (L.Sight bg y k) :=
  {s | ∃ j ∈ R.edge k.val,∃ side, ∃ h : L.SingleBorder y bg k side (map j.before j.l),
    s = borderSight hc (.inl rfl) h.le}
public def lowerSights (k : Fin (n+1)) : Set (L.Sight bg y k) :=
  {s | ∃ i : Fin (n+1),∃ j ∈ R.edge i.val,k.val+1=i.val ∧
    ∃ hk : k=prev i,∃ side,∃ h : L.SingleBorder y bg i side (map j.after j.l),
      s = borderSight hc (.inr hk) h.le}
public def observed : L.Register bg y where
  active k := R.active k ∪ (R.upperSights hc k ∪ R.lowerSights hc k)
  edge := R.edge
theorem extra_observed : R.Fewer (R.observed hc) := ⟨fun _ _ h => .inl h,fun _ _ h => h⟩
theorem sees_upper (hj : j ∈ R.edge i.val) (h : L.SingleBorder y bg i side (map j.before j.l)) :
    borderSight hc (.inl rfl) h.le ∈ (R.observed hc).active i :=
  .inr (.inl ⟨j,hj,side,h,rfl⟩)
theorem sees_lower (hj : j ∈ R.edge i.val) (hk : k.val+1=i.val) (hk' : k=prev i)
    (h : L.SingleBorder y bg i side (map j.after j.l)) :
    borderSight hc (.inr hk') h.le ∈ (R.observed hc).active k :=
  .inr (.inr ⟨i,j,hj,hk,hk',side,h,rfl⟩)
variable {R} {R' : L.Register bg y}
theorem Fewer.observed (h : R.Fewer R') : (R.observed hc).Fewer (R'.observed hc) := by
  refine ⟨?_,h.2⟩
  rintro k s (hs|⟨j,hj,side,hb,rfl⟩|⟨i,j,hj,hk,hk',side,ha,rfl⟩)
  · exact .inl (h.1 k hs)
  · exact R'.sees_upper hc (h.2 _ hj) hb
  exact R'.sees_lower hc (h.2 _ hj) hk hk' ha
theorem Fewer.observed_first (h : R.Fewer (Register.first L A bg y)) :
    (R.observed hc).Fewer (Register.first L A bg y) := by
  refine ⟨?_,h.2⟩
  rintro k s (hs|⟨j,hj,side,hb,rfl⟩|⟨i,j,hj,hk,hk',side,ha,rfl⟩)
  · exact h.1 k hs
  · exact hb.first hc (.inl rfl) A
  exact ha.first hc (.inr hk') A
end Register
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.Observed
section -- module Hilbert16.Flags.Variations.Paired
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
variable {u v : β → Point n (ι→ℂ)} {a : ℝ}
public structure Paired (L : Layout f l n) (bg : Fin (n+1) → ((ι→ℂ)) → ℂ) (i : Fin (n+1)) (u v : β → (Point n (ι→ℂ))) (m : Filter β) : Prop where
  equalFree : ∀ᶠ x in m,L.Balanced bg (v x) ∧ ∀ j,¬L.dep j → (u x).1 j=(v x).1 j
  powers : ∀ k : ℕ,∀ᶠ x in m,‖(v x).2-(u x).2‖ ≤ |(recoveredPlace (u x)).im|^k
  close : ∀ j ≤ i,Tendsto (fun x => coord j (v x)-coord j (u x)) m (𝓝 0)
include hc in
theorem Paired.single (h : L.Paired bg i u v m) (hu : L.SingleBorder y bg i side (map u m)) :
    L.SingleBorder y bg i side (map v m) := hu.displaced hc h.powers h.equalFree
omit [l.NeBot] in
theorem Paired.place (h : L.Paired bg i u v m) : recoveredPlace ∘ u =ᶠ[m] recoveredPlace ∘ v :=
  h.equalFree.mono fun _ hx => congrArg (fun z => Complex.log (Complex.log z)) (hx.2 0 L.zero_free)
omit [l.NeBot] in
lemma Paired.pull {γ : Type} {r : Filter γ} {π : γ → β} (h : L.Paired bg i u v m) (he : Tendsto π r m) :
    L.Paired bg i (u ∘ π) (v ∘ π) r :=
  ⟨he.eventually h.equalFree,fun k => he.eventually (h.powers k),fun j hj => (h.close j hj).comp he⟩
include hc
omit [l.NeBot] in
lemma paired_of_growth (hu : Tendsto ((height i ∘ u)) m atTop) (ht : Rate m ((height i ∘ u)) 0 (fun x => (((fun x => |Complex.im (recoveredPlace (u x))|)) x)⁻¹))
    (hn : ∀ᶠ x in m,(recoveredPlace (u x)).im ≠ 0) (hy : Tendsto (Prod.snd ∘ u) m (𝓝 (lift y)))
    (hg : ∀ j ≤ i,Rate m ((height i ∘ u)) 0 (coord j ∘ u))
    (hu' : ∀ᶠ x in m,L.Balanced bg (u x)) (ha : 0 < a) (hv : Rate m ((height i ∘ u)) a (fun x => (v x).2-(u x).2))
    (he : ∀ᶠ x in m,L.Balanced bg (v x) ∧ ∀ j,¬L.dep j → (u x).1 j=(v x).1 j) : L.Paired bg i u v m := by
  refine ⟨he,fun k => ?_,?_⟩
  · have h : Rate m ((height i ∘ u)) a (fun x => ‖(v x).2-(u x).2‖*((((fun x => |Complex.im (recoveredPlace (u x))|)) x)⁻¹)^k) :=
      hv.mul_slow (ht.slow_pow hu _) (.of_forall fun _ => by rw [norm_mul,norm_norm])
    filter_upwards [(h.vanishesAt hu ha).eventually_le_const one_pos,hn] with x hx hn
    rwa [inv_pow,← div_eq_mul_inv,div_le_one (pow_pos (abs_pos.mpr hn) _)] at hx
  suffices hh : ∀ j ≤ i,Rate m ((height i ∘ u)) a (fun x => coord j (v x)-coord j (u x)) from
    fun j hj => (hh j hj).vanishesAt hu ha
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro hj
    by_cases hd : L.dep j
    · let g := fun w : (Point n (ι→ℂ)) => (∑ t,(L.coeff j t:ℂ)*w.1 t)+bg j w.2
      have hu₀ : coord j ∘ u =ᶠ[m] fun x => Complex.exp (g (u x)) := hu'.mono fun _ h => h j hd
      have hv₀ : coord j ∘ v =ᶠ[m] fun x => Complex.exp (g (v x)) := he.mono fun _ h => h.1 j hd
      have hb := hv.analytic_move hu ha hy (hc.analytic j hd)
      let F := fun t x => (L.coeff j t:ℂ)*((v x).1 t-(u x).1 t)
      have hh : ∀ t,Rate m ((height i ∘ u)) a (F t) := by
        intro t
        by_cases hk : L.coeff j t = 0
        · exact .zero (.of_forall fun x => by simp [F,hk])
        have h' := (L.coeff_le_child hk).trans_lt (L.child_lt hd)
        exact (ih _ h' (h'.le.trans hj)).affine_scale hu _
      have hh' : Rate m ((height i ∘ u)) a (fun x => g (v x)-g (u x)) := by
        refine ((Rate.summed hu Finset.univ (fun j _ => hh j)).add hb hu).congr (.of_forall fun x => ?_)
        simp only [F,g,mul_sub,Finset.sum_sub_distrib];abel
      exact (hh'.exp_move hu ha ((hg _ hj).congr hu₀)).congr (hv₀.sub hu₀).symm
    exact .zero (he.mono fun x h => sub_eq_zero.mpr (h.2 j hd).symm)
theorem FreezeContext.border_paired (hu : Tendsto u m (L.sampleBorder y bg i side)) (ha : 0 < a)
    (hv : Rate m ((height i ∘ u)) a (fun x => (v x).2-(u x).2))
    (he : ∀ᶠ x in m,L.Balanced bg (v x) ∧ ∀ j,¬L.dep j → (u x).1 j=(v x).1 j) : L.Paired bg i u v m := by
  have ho := (sample_overlap hc.analytic hc.symm).pull hu
  obtain ⟨ht,hn⟩ := hc.recovered_height i side
  exact paired_of_growth hc (ho.large i le_rfl) (fun _ ha => hu.eventually (ht _ ha))
    (hu.eventually hn) (sample_center.comp hu) ho.slow (hu.eventually sample_balanced) ha hv he
theorem SingleBorder.sweep (hu : L.SingleBorder y bg i side (map u m)) (ha : 0 < a)
    (hv : Rate m ((height i ∘ u)) a (fun x => (v x).2-(u x).2))
    (he : ∀ᶠ x in m,L.Balanced bg (v x) ∧ ∀ j,¬L.dep j → (u x).1 j=(v x).1 j) :
    L.SingleBorder y bg i side (map v m) ∧ L.Paired bg i u v m := by
  have h := hc.border_paired hu.le ha hv he
  exact ⟨h.single hc hu,h⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.Paired
section -- module Hilbert16.Flags.Variations.Linked
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
variable {u v : β → Point n (ι→ℂ)} {a : ℝ}
public def ExponentialGap (L : Layout f l n) (bg : Fin (n+1) → ((ι→ℂ)) → ℂ) (i : Fin (n+1)) (u v : β → (Point n (ι→ℂ))) (m : Filter β) :=
  ∃ t>0,∃ C,∀ᶠ a in m,L.Balanced bg (v a) ∧ (∀ j,¬L.dep j → (u a).1 j=(v a).1 j) ∧
    ‖(v a).2-(u a).2‖ ≤ Real.exp (C-t*height i (u a))
omit [l.NeBot] in
lemma ExponentialGap.mono {e : Filter β} (h : L.ExponentialGap bg i u v m) (he : e ≤ m) :
    L.ExponentialGap bg i u v e := by
  obtain ⟨t,ht,C,hC⟩ := h
  exact ⟨t,ht,C,hC.filter_mono he⟩
omit [l.NeBot] in
lemma ExponentialGap.congr {u' v' : β → (Point n (ι→ℂ))} (h : L.ExponentialGap bg i u v m)
    (hu : u =ᶠ[m] u') (hv : v =ᶠ[m] v') : L.ExponentialGap bg i u' v' m := by
  obtain ⟨t,ht,C,hC⟩ := h
  refine ⟨t,ht,C,?_⟩
  filter_upwards [hC,hu,hv] with x hx hu hv
  rwa [← hu,← hv]
omit [l.NeBot] in
theorem ExponentialGap.rate (h : L.ExponentialGap bg i u v m) (hu : Tendsto ((height i ∘ u)) m atTop) :
    (∀ᶠ x in m,L.Balanced bg (v x) ∧ ∀ j,¬L.dep j → (u x).1 j=(v x).1 j) ∧
      ∃ a>0,Rate m ((height i ∘ u)) a (fun x => (v x).2-(u x).2) := by
  obtain ⟨t,ht,C,hC⟩ := h
  refine ⟨hC.mono fun _ h => ⟨h.1,h.2.1⟩,t,ht,fun s hs => ?_⟩
  filter_upwards [hC,(hu.const_mul_atTop (sub_pos.mpr hs)).eventually_ge_atTop C] with x hx hu
  exact hx.2.2.trans (Real.exp_le_exp.mpr (by dsimp [comp] at hu ⊢; linarith only [hu]))
variable {U : ℝ} {r : Option ℝ}
public def Moving.Linked (T : L.Moving m A B U p r) (bg : Fin (n+1) → ((ι→ℂ)) → ℂ) (Z : ℕ → β × ℂ → (Point n (ι→ℂ))) :=
  ∀ i : Fin (n+1),i ≠ 0 → L.ExponentialGap bg i (Z (i.val+1)) (Z i.val) (T.flank i 0)
public def TestPath.FixedSet.Linked (P : TestPath.FixedSet L bg y) := P.OwnPhase ∧ P.T.moving.Linked bg P.inputs
namespace Deck
variable {D : L.Deck m ι} {k : ℕ} (H : D.Data bg y M A B p d k) {s : Filter (β × ℂ)}
    (base : β × ℂ → Point n (ι→ℂ))
include H
omit [l.NeBot] in
lemma Data.gap_pair (hi : i ≠ 0) (hs : ∀ η>0,s ≤ D.overlap bg B i A p η) :
    L.ExponentialGap bg i (D.raw bg i) (D.previous bg base i) s := by
  obtain ⟨η,hη,t,ht,C,hC⟩ := ((TestPath.small_parameters one_pos).and (H.rows.gap i hi)).exists
  rw [previous,if_neg hi]
  refine ⟨t,ht,C,?_⟩
  filter_upwards [hC.filter_mono (hs _ hη.1)] with x hx
  refine ⟨L.joint_balanced _ _ _,fun j hj => ?_,?_⟩
  · exact congrArg Complex.exp (L.free_path_independent _ _ _ _ hj)
  rw [norm_sub_rev];exact hx
variable [m.NeBot] {R q ε : ℝ} {T : L.Roaming m A R U q 0}
    (h : D.At bg ε T) (hR : R ≤ B) (G : D.Bounds bg y A B p U ε d)
include h hR G
lemma Bounds.linked : T.Linked bg (D.route bg ε base) := by
  intro i hi
  obtain ⟨hs,hu,hv,_⟩ := G.actual_pair (i:=i) h hR H base (.inr rfl)
  exact (H.gap_pair base hi hs).congr hu.symm hv.symm
end Deck
namespace Moving
variable {T : L.Moving m A B U p r} {Z : ℕ → β × ℂ → Point n (ι→ℂ)}
omit [Fintype ι] [l.NeBot] in
lemma flank_each {K : β × ℂ → Prop} (h : ∀ᶠ x in T.flank i 0,K x) :
    ∀ᶠ x in m,∀ᶠ z in (T.D x).moving.flank i 0,K (x,z.2) := by
  obtain ⟨δ,hd,hδ⟩ := h
  filter_upwards [T.fixed hδ] with a ha
  exact ⟨δ,hd,(T.D a).moving_far ha⟩
omit [l.NeBot] in
theorem Linked.each (h : T.Linked bg Z) : ∀ᶠ a in m,(T.D a).moving.Linked bg (fun j => restrictAt a (Z j)) := by
  refine eventually_all.mpr fun i => ?_
  by_cases hi : i=0
  · exact .of_forall fun _ h => (h hi).elim
  obtain ⟨t,ht,C,hC⟩ := h i hi
  exact (flank_each hC).mono fun _ he _ => ⟨t,ht,C,he⟩
end Moving
namespace Deck
variable [m.NeBot] {R q ε : ℝ} {D : L.Deck m ι} {k : ℕ} {T : L.Roaming m A R U q 0}
    (h : D.At bg ε T) (hR : R ≤ B) (H : D.Data bg y M A B p d k) (G : D.Bounds bg y A B p U ε d)
    (hU : 2 ≤ U) (base : β × ℂ → Point n (ι→ℂ))
include h hR H G hU
theorem Bounds.linked_packets : ∀ᶠ a in m,∀ v : OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base a,
    (v.packet H hU base).Linked :=
  (G.linked H base h hR).each.mono fun _ hv v => ⟨v.own H hU base,hv⟩
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.Linked
section -- module Hilbert16.Flags.Variations.FibreLinked
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {e : Filter γ}
  {f : Frame α} {n : ℕ} {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ}
  {T : L.Moving (m ×ˢ e) A B U p drift}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : ℕ → (β × γ) × ℂ → Point n (ι→ℂ)}
lemma flank_fibre {K : (β × γ) × ℂ → Prop} (h : ∀ᶠ x in T.flank i 0,K x) :
    ∀ᶠ x in m,∀ᶠ z in (T.fibre x).flank i 0,K ((x,z.1.1),z.2) := by
  obtain ⟨δ,hd,hδ⟩ := h
  filter_upwards [T.fibre_each hδ] with a ha
  exact ⟨δ,hd,ha⟩
theorem Linked.fibre (h : T.Linked bg g) : ∀ᶠ a in m,(T.fibre a).Linked bg (fun j => focus a (g j)) := by
  refine eventually_all.mpr fun i => ?_
  by_cases hi : i=0
  · exact .of_forall fun _ h => (h hi).elim
  obtain ⟨t,ht,C,hC⟩ := h i hi
  exact (flank_fibre hC).mono fun _ he _ => ⟨t,ht,C,he⟩
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Variations.FibreLinked
section -- module Hilbert16.Flags.Variations.RayLinked
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
namespace RaySet
variable (P : L.RaySet bg y)
public def Linked := P.T.Linked bg P.X
variable {P}
omit [l.NeBot] in
theorem Linked.delay (h : P.Linked) (d : ℕ) : (P.delay d).Linked := by
  intro i hi
  change L.ExponentialGap bg i (P.X (i.val+1)) (P.X i.val) ((P.T.delay d).flank i 0)
  rw [P.T.delay_flank,add_zero]
  exact (h i hi).mono (P.T.flank_later i (Nat.zero_le _))
end RaySet
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.RayLinked
section -- module Hilbert16.Flags.FibreReflection
noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β γ ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {e : Filter γ}
  {f : Frame α} {n : ℕ} {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ}
  (T : L.Moving (m ×ˢ e) A B U p drift)
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : (β × γ) × ℂ → Point n (ι→ℂ)}
variable {T}
omit [Fintype ι] in
lemma Reflects.fibre (h : T.Reflects i g) : ∀ᶠ a in m,(T.fibre a).Reflects i (focus a g) := by
  obtain ⟨δ,hd,h⟩ := ((TestPath.small_parameters one_pos).and h).exists
  filter_upwards [T.slicing h] with a ha
  filter_upwards [TestPath.small_parameters hd.1] with ε he
  exact ha.filter_mono ((T.fibre a).active_mono i 0 ⟨he.1,he.2.trans hd.2⟩ hd he.2)
end Hilbert16.Flags.Layout.Moving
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
include h hR H G hU
theorem Bounds.reflect_fibres (h₁ : base ∘ reflectArg =ᶠ[(late (SProd.sprod l m) B)] star ∘ base) :
    ∀ᶠ a in l,∀ f : (OnFibre (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base) a,∀ ha,(f.packet H hU base ha).Reflects := by
  have hb : T.Reflects 0 base := .of_forall fun δ => h₁.filter_mono
    ((T.active_zone 0 δ 0).trans (h.late hR))
  filter_upwards [hb.fibre,eventually_all.mpr (fun i => (G.reflect_actual h hR H i).fibre)] with a h₀ hi f ha
  exact ⟨h₀,hi⟩
theorem Bounds.linked_fibres :
    ∀ᶠ a in l,∀ f : (OnFibre (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base) a,∀ ha,(f.packet H hU base ha).Linked := by
  filter_upwards [(G.linked H base h hR).fibre] with a hl f ha
  exact hl
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FibreReflection
section -- module Hilbert16.Flags.Intrinsic.PanelGate
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
variable {α : Type} (l : Filter α)
public structure PanelGate where
  width : ℝ → ℝ → ℝ
  predictor : ℝ → ℝ → ℝ → ℕ
  restore : ℝ → ℝ → ℝ → ℕ → ℕ
  anchors : ℝ → ℝ → ℝ → Set α
  large : ∀ A B p,anchors A B p ∈ l
namespace PanelGate
variable {l} (a b c : PanelGate l)
public def basic (l : Filter α) (M : ℝ) : PanelGate l :=
  ⟨fun _ _ => M,fun _ _ _ => 0,fun _ _ _ _ => 0,fun _ _ _ => univ,fun _ _ _ => univ_mem⟩
public instance : Nonempty (PanelGate l) := ⟨basic l 0⟩
public instance : Preorder (PanelGate l) where
  le a b := a.width ≤ b.width ∧ a.predictor ≤ b.predictor ∧ a.restore ≤ b.restore ∧ b.anchors ≤ a.anchors
  le_refl _ := ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  le_trans _ _ _ h g := ⟨le_trans h.1 g.1,le_trans h.2.1 g.2.1,le_trans h.2.2.1 g.2.2.1,le_trans g.2.2.2 h.2.2.2⟩
public def join : PanelGate l :=
  ⟨a.width ⊔ b.width,a.predictor ⊔ b.predictor,a.restore ⊔ b.restore,a.anchors ⊓ b.anchors,
    fun A B p => inter_mem (a.large A B p) (b.large A B p)⟩
lemma join_left : a ≤ a.join b := ⟨le_sup_left,le_sup_left,le_sup_left,inf_le_left⟩
lemma join_right : b ≤ a.join b := ⟨le_sup_right,le_sup_right,le_sup_right,inf_le_right⟩
public instance : IsDirected (PanelGate l) (· ≤ ·) := ⟨fun a b => ⟨a.join b,a.join_left b,a.join_right b⟩⟩
public def Enables (A B p : ℝ) (d k : ℕ) :=
  a.width B p ≤ A ∧ a.predictor A B p ≤ d ∧ a.restore A B p d ≤ k
public def Admits (A B p : ℝ) (x : α) := a.width B p ≤ A ∧ x ∈ a.anchors A B p
variable {a b c} {A B p : ℝ} {d k : ℕ} {x : α}
lemma Enables.weaken (h : b.Enables A B p d k) (ha : a ≤ b) : a.Enables A B p d k :=
  ⟨(ha.1 _ _).trans h.1,(ha.2.1 _ _ _).trans h.2.1,(ha.2.2.1 _ _ _ _).trans h.2.2⟩
lemma Admits.weaken (h : b.Admits A B p x) (ha : a ≤ b) : a.Admits A B p x :=
  ⟨(ha.1 _ _).trans h.1,ha.2.2.2 _ _ _ h.2⟩
lemma admits_late (h : a.width B p ≤ A) : ∀ᶠ x in l,a.Admits A B p x :=
  Filter.Eventually.mono (a.large A B p) fun _ hx => ⟨h,hx⟩
theorem enables_late (a : PanelGate l) (B p : ℝ) :
    ∀ᶠ A in atTop,∀ᶠ d in atTop,∀ᶠ k in atTop,a.Enables A B p d k := by
  filter_upwards [eventually_ge_atTop (a.width B p)] with A hA
  filter_upwards [eventually_ge_atTop (a.predictor A B p)] with d hd
  exact (eventually_ge_atTop _).mono fun _ hk => ⟨hA,hd,hk⟩
end PanelGate
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Intrinsic.PanelGate
section -- module Hilbert16.Flags.Intrinsic.GateOrder
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.PanelGate
variable {α : Type} {l : Filter α}
private lemma late_cut {σ : Type} [LinearOrder σ] [Nonempty σ]
    (P : Prop) (Q : σ → Prop) (h : P → ∀ᶠ x in atTop,Q x) :
    ∃ a : σ,∀ b ≥ a,P → Q b := by
  by_cases hp : P
  · obtain ⟨a,ha⟩ := eventually_atTop.mp (h hp)
    exact ⟨a,fun b hb _ => ha b hb⟩
  exact ⟨Classical.arbitrary _,fun _ _ h => (hp h).elim⟩
theorem gate_of_late {Q : ℝ → ℝ → ℝ → ℕ → ℕ → Prop}
    (h : ∀ B p,2 ≤ p → ∀ᶠ A in atTop,∀ᶠ d in atTop,∀ᶠ k in atTop,Q A B p d k) :
    ∀ᶠ g : PanelGate l in atTop,∀ A B p d k,2 ≤ p → g.Enables A B p d k → Q A B p d k := by
  choose W hW using fun B p => late_cut _ _ (h B p)
  have hd (A B p : ℝ) : ∃ s,∀ d ≥ s,2 ≤ p ∧ W B p ≤ A → ∀ᶠ k in atTop,Q A B p d k :=
    late_cut _ _ fun hu => hW B p A hu.2 hu.1
  choose N hN using hd
  have hk (A B p : ℝ) (d : ℕ) : ∃ s,∀ k ≥ s,2 ≤ p ∧ W B p ≤ A ∧ N A B p ≤ d → Q A B p d k :=
    late_cut _ _ fun hu => hN A B p d hu.2.2 ⟨hu.1,hu.2.1⟩
  choose K hK using hk
  let b : PanelGate l := ⟨W,N,K,fun _ _ _ => univ,fun _ _ _ => univ_mem⟩
  filter_upwards [eventually_ge_atTop b] with g hg A B p d k hp he
  obtain ⟨hw,hd,hk⟩ := he.weaken hg
  exact hK A B p d k hk ⟨hp,hw,hd⟩
theorem gate_with_anchors {Q : ℝ → ℝ → ℝ → Set α → Prop}
    (h : ∀ B p,2 ≤ p → ∀ᶠ A in atTop,∃ V ∈ l,Q A B p V) :
    ∀ᶠ g : PanelGate l in atTop,∀ A B p,2 ≤ p → g.width B p ≤ A →
      ∃ V ∈ l,g.anchors A B p ⊆ V ∧ Q A B p V := by
  choose W hW using fun B p => late_cut _ _ (h B p)
  have ha (A B p : ℝ) : ∃ V ∈ l,2 ≤ p → W B p ≤ A → Q A B p V := by
    by_cases he : 2 ≤ p ∧ W B p ≤ A
    · obtain ⟨V,hV,hv⟩ := hW B p A he.2 he.1
      exact ⟨V,hV,fun _ _ => hv⟩
    exact ⟨univ,univ_mem,fun u v => (he ⟨u,v⟩).elim⟩
  choose V hv hQ using ha
  let b : PanelGate l := ⟨W,fun _ _ _ => 0,fun _ _ _ _ => 0,V,hv⟩
  filter_upwards [eventually_ge_atTop b] with g hg A B p hp he
  exact ⟨V A B p,hv A B p,hg.2.2.2 A B p,hQ A B p hp ((hg.1 B p).trans he)⟩
end Hilbert16.Flags.PanelGate
end
end -- module Hilbert16.Flags.Intrinsic.GateOrder
section -- module Hilbert16.Flags.Intrinsic.MirrorSingles
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {M : ℝ}
  {side : Bool} {i : Fin (n+1)} {e : Filter (Point n (ι→ℂ))}
theorem SingleBorder.reflect (h : L.SingleBorder y bg i side e)
    (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u)) :
    L.SingleBorder y bg i side (map star e) := by
  obtain ⟨β,m,d,B,C,p,P,Q,h,ht,hp,hv⟩ := h
  refine ((h.reflect ht hs).single ht.reflect hp i side).mono ((map_mono hv).trans ?_)
  rw [map_map,← map_congr ((h.reflect_point hs ht).filter_mono (P.border_le p i side))]
  exact map_mono (h.reflect_border hs ht i side)
namespace Outward
variable {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
  [l.NeBot] (hs : ∀ P ∈ S,P.Reflects) (he : ∀ P ∈ E,P.Reflects)
include hs he
theorem single_mirrored (hc : L.FreezeContext M y bg)
    (hm : ∀ P ∈ S,∀ᶠ x in Deck.late P.m P.B,(P.base x).1 0=(P.D.raw bg 0 x).1 0)
    (hf : ∀ P ∈ E,∀ᶠ x in P.T.moving.flank 0 0,(P.inputs 0 x).1 0=(P.inputs 1 x).1 0) :
    (single S E).Mirrored := by
  refine Register.Mirrored.of_raw hc.symm ?_ ?_ (fun j hj => mixed_avoids hc hm hf j ((single_fewer S E).2 0 hj))
  · rintro i _ (⟨P,hp,rfl⟩|⟨P,hp,rfl⟩)
    · exact ⟨_,.inl ⟨P,hp,rfl⟩,(he P hp).sight i⟩
    exact ⟨_,.inr ⟨P,hp,rfl⟩,P.H.reflect_sight i⟩
  rintro q j ⟨((⟨P,hp,i,hi,rfl⟩|⟨P,hp,hj⟩)|⟨i,hi,hj⟩),k,hk,σ,hb⟩
  · exact ⟨_,⟨.inl (.inl ⟨P,hp,i,hi,rfl⟩),k,hk,σ,hb⟩,(he P hp).joint i⟩
  · obtain ⟨i,hi,s,hr,h,rfl⟩ := hj
    let e := P.D.junction bg P.base i (map reflectArg s) (Deck.SampleSet.mapped_rises h.1 hr)
    have hu := ((sampleBorder_reflect hc.symm i false).comp h.2).congr' (Deck.SampleSet.mapped_raw h.1).symm
    have hj : e ∈ P.joints q := ⟨i,hi,_,_,⟨Deck.SampleSet.mapped_overlap h.1,tendsto_map'_iff.mpr hu⟩,rfl⟩
    have hf : L.SingleBorder y bg k σ (map (P.D.raw bg i) (map reflectArg s)) := by
      rw [map_map,map_congr (Deck.SampleSet.mapped_raw h.1),← map_map]
      exact hb.reflect hc.symm
    exact ⟨e,⟨.inl (.inr ⟨P,hp,hj⟩),k,hk,σ,hf⟩,((hs P hp).mapped_junction h.1 hr).refines⟩
  have hu := hb.reflect hc.symm
  rw [map_map] at hu
  exact ⟨_,⟨.inr ⟨i,hi,hj.reflect (mixed_reflect hs he i) hc.symm⟩,k,hk,σ,hu⟩,le_rfl⟩
end Outward
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.MirrorSingles
section -- module Hilbert16.Flags.Intrinsic.GateRegister
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ)
lemma Register.Fewer.trans {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P Q R : L.Register bg y} (h : P.Fewer Q) (g : Q.Fewer R) :
    P.Fewer R := ⟨fun i => (h.1 i).trans (g.1 i),fun i => (h.2 i).trans (g.2 i)⟩
public structure GateRegister where
  moving : ℕ → Set (Deck.SampleSet L bg y)
  fixed : ℕ → ℕ → Set (TestPath.FixedSet L bg y)
namespace GateRegister
variable {L bg y} (R : L.GateRegister bg y) (g b : PanelGate l)
public def samples : Set (Deck.SampleSet L bg y) :=
  {P | ∃ k,P ∈ R.moving k ∧ g.Enables P.A P.B P.p P.d k}
public def individuals : Set (TestPath.FixedSet L bg y) :=
  {P | ∃ d k,P ∈ R.fixed d k ∧ g.Enables P.A P.B P.U d k ∧ P.a ∈ g.anchors P.A P.B P.U}
public def register [l.NeBot] := Outward.single (R.samples g) (R.individuals g)
variable {g b}
lemma samples_anti : Antitone R.samples := by
  rintro g b h P ⟨k,hP,hk⟩
  exact ⟨k,hP,hk.weaken h⟩
lemma individuals_anti : Antitone R.individuals := by
  rintro g b h P ⟨d,k,hP,hk,ha⟩
  exact ⟨d,k,hP,hk.weaken h,h.2.2.2 _ _ _ ha⟩
variable [l.NeBot]
lemma fewer (h : g ≤ b) : (R.register b).Fewer (R.register g) :=
  Outward.single_mono (R.samples_anti h) (R.individuals_anti h)
lemma checked {q : ℕ} {U : Tree n ((ι → ℂ)) q} (h : (R.register g).panel.Checked U) :
    ∀ᶠ b in atTop,(R.register b).panel.Checked U :=
  (eventually_ge_atTop g).mono fun _ hb => (R.fewer hb).checked h
public structure Symmetric : Prop where
  samples : ∀ k P,P ∈ R.moving k → P.Reflects ∧ ∀ᶠ x in Deck.late P.m P.B,(P.base x).1 0=(P.D.raw bg 0 x).1 0
  individuals : ∀ d k P,P ∈ R.fixed d k → P.Reflects ∧ ∀ᶠ x in P.T.moving.flank 0 0,(P.inputs 0 x).1 0=(P.inputs 1 x).1 0
public structure Diagonal : Prop where
  samples : ∀ k P,P ∈ R.moving k → ∀ i s,(∀ η>0,s ≤ P.D.overlap bg P.B i P.A P.p η) →
    P.D.previous bg P.base i =ᶠ[s] P.D.raw bg i
  individuals : ∀ d k P,P ∈ R.fixed d k → P.OwnPhase ∧ ∀ i,P.inputs i.val =ᶠ[P.T.moving.flank i 0] P.inputs (i.val+1)
variable {R} {M : ℝ}
theorem Symmetric.mirrored (h : R.Symmetric) (hc : L.FreezeContext M y bg) (g : PanelGate l) :
    (R.register g).Mirrored :=
  Outward.single_mirrored (fun _ ⟨_,hp,_⟩ => (h.samples _ _ hp).1)
    (fun _ ⟨_,_,hp,_⟩ => (h.individuals _ _ _ hp).1) hc
    (fun _ ⟨_,hp,_⟩ => (h.samples _ _ hp).2) (fun _ ⟨_,_,hp,_⟩ => (h.individuals _ _ _ hp).2)
theorem Diagonal.first (h : R.Diagonal) (M : ℝ) :
    ∀ᶠ g in atTop,(R.register g).Fewer (Register.first L M bg y) := by
  filter_upwards [eventually_ge_atTop (PanelGate.basic l M)] with g hg
  refine (Outward.single_fewer (R.samples g) (R.individuals g)).trans (Outward.mixed_first (M:=M) ?_ ?_)
  · rintro P ⟨k,hp,he⟩
    exact ⟨(he.weaken hg).1,h.samples k P hp⟩
  rintro P ⟨d,k,hp,he,_⟩
  exact ⟨(he.weaken hg).1,h.individuals d k P hp⟩
end GateRegister
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.GateRegister
section -- module Hilbert16.Flags.Intrinsic.RegisterTriple
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
namespace Register
variable (P Q : L.Register bg y)
public def join : L.Register bg y := ⟨fun i => P.active i ∪ Q.active i,fun i => P.edge i ∪ Q.edge i⟩
lemma join_left : P.Fewer (P.join Q) := ⟨fun _ => subset_union_left,fun _ => subset_union_left⟩
lemma join_right : Q.Fewer (P.join Q) := ⟨fun _ => subset_union_right,fun _ => subset_union_right⟩
variable {P Q} {R R' : L.Register bg y}
lemma Fewer.both (h : P.Fewer R) (g : Q.Fewer R) : (P.join Q).Fewer R :=
  ⟨fun i => union_subset (h.1 i) (g.1 i),fun i => union_subset (h.2 i) (g.2 i)⟩
lemma Fewer.join (h : P.Fewer R) (g : Q.Fewer R') : (P.join Q).Fewer (R.join R') :=
  (h.trans (R.join_left R')).both (g.trans (R.join_right R'))
end Register
namespace Outward
variable (S : Set (Deck.SampleSet L bg y)) (E : Set (TestPath.FixedSet L bg y)) (H : Set (L.RaySet bg y))
public def allSamples (i : Fin (n+1)) := samples S E i ∪ RaySet.cases H i
public def together : L.Outward bg y := collect (allSamples S E H)
variable [l.NeBot]
public def innerTriple := (Deck.SampleSet.register S (TestPath.FixedSet.register E)).join (RaySet.inner H)
public def triple := (together S E H).testing (innerTriple S E H)
omit [l.NeBot] in
lemma together_left (i) : (mixed S E).pool i ≤ (together S E H).pool i :=
  collect_mono L bg y _ (fun _ => subset_union_left) i
omit [l.NeBot] in
lemma together_right (i) : (RaySet.outer H).pool i ≤ (together S E H).pool i :=
  collect_mono L bg y _ (fun _ => subset_union_right) i
lemma triple_left : (single S E).Fewer (triple S E H) :=
  testing_mono (together_left S E H) (Register.join_left ..)
lemma triple_right : (RaySet.register H).Fewer (triple S E H) :=
  testing_mono (together_right S E H) (Register.join_right ..)
variable {S E H} {S' : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)} {H' : Set (L.RaySet bg y)}
theorem triple_mono (hs : S' ⊆ S) (he : E' ⊆ E) (hr : H' ⊆ H) :
    (triple S' E' H').Fewer (triple S E H) := by
  have h : ∀ i,allSamples S' E' H' i ⊆ allSamples S E H i := by
    rintro i _ ((⟨P,hp,h⟩|⟨P,hp,h⟩)|⟨P,hp,h⟩)
    · exact .inl (.inl ⟨P,hs hp,h⟩)
    · exact .inl (.inr ⟨P,he hp,h⟩)
    exact .inr ⟨P,hr hp,h⟩
  have hx : (RaySet.inner H').Fewer (RaySet.inner H) :=
    ⟨fun _ _ ⟨P,hp,hx⟩ => ⟨P,hr hp,hx⟩,fun _ _ ⟨P,hp,hx⟩ => ⟨P,hr hp,hx⟩⟩
  exact testing_mono (S:=together S E H) (R:=together S' E' H') (collect_mono L bg y _ h)
    ((Deck.SampleSet.fewer hs (TestPath.FixedSet.fewer he)).join hx)
end Outward
variable {β : Type} {m : Filter β} {A B U p : ℝ} {r : Option ℝ} {T : L.Moving m A B U p r}
  {W : Fin (n+1) → β × ℂ → ℂ} {X : ℕ → β × ℂ → Point n (ι→ℂ)} {R S : L.Outward bg y}
lemma Moving.OutwardTest.extend (h : T.OutwardTest R W X) (he : ∀ i,R.pool i ≤ S.pool i) :
    T.OutwardTest S W X :=
  ⟨h.trials,h.phase,fun i => let ⟨t,ht⟩ := h.samples i; ⟨t,ht.mono_right (he i)⟩⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.RegisterTriple
section -- module Hilbert16.Flags.Intrinsic.GateTriple
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ)
public structure GateTriple extends L.GateRegister bg y where
  rays : ℕ → ℕ → Set (L.RaySet bg y)
namespace GateTriple
variable {L bg y} (R : L.GateTriple bg y) (t : PanelGate l)
public def groups : Set (L.RaySet bg y) := {P |
  ∃ F : L.RaySet bg y,∃ d k v,F ∈ R.rays d k ∧ t.Enables F.A F.B F.U d k ∧
    F.a ∈ t.anchors F.A F.B F.U ∧ t.predictor F.A F.B F.U ≤ v ∧ P=F.delay v}
public def register [l.NeBot] := Outward.triple (R.samples t) (R.individuals t) (R.groups t)
variable {t} {g : PanelGate l}
lemma groups_anti : Antitone R.groups := by
  rintro t b h _ ⟨P,d,k,v,hP,hk,ha,hv,rfl⟩
  exact ⟨P,d,k,v,hP,hk.weaken h,h.2.2.2 _ _ _ ha,(h.2.1 _ _ _).trans hv,rfl⟩
variable [l.NeBot]
lemma fewer (h : t ≤ g) : (R.register g).Fewer (R.register t) :=
  Outward.triple_mono (R.samples_anti h) (R.individuals_anti h) (R.groups_anti h)
lemma pair (t : PanelGate l) : (R.toGateRegister.register t).Fewer (R.register t) :=
  Outward.triple_left ..
lemma batch (t : PanelGate l) : (RaySet.register (R.groups t)).Fewer (R.register t) :=
  Outward.triple_right ..
lemma checked {q : ℕ} {U : Tree n (ι→ℂ) q} (h : (R.register t).panel.Checked U) :
    ∀ᶠ b in atTop,(R.register b).panel.Checked U :=
  (eventually_ge_atTop t).mono fun _ hb => (R.fewer hb).checked h
end GateTriple
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.GateTriple
section -- module Hilbert16.Flags.Intrinsic.MirrorTriple
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Outward
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {M : ℝ}
  {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)} {H : Set (L.RaySet bg y)}
  [l.NeBot] (hs : ∀ P ∈ S,P.Reflects) (he : ∀ P ∈ E,P.Reflects) (hr : ∀ P ∈ H,P.Reflects)
include hs he hr in
theorem together_reflect (i : Fin (n+1)) : Tendsto TracePoint.reflect ((together S E H).pool i) ((together S E H).pool i) := by
  apply reflect_gather
  rintro _ ((⟨P,hp,s,hu,hv,rfl⟩|⟨P,hp,ht,hx,rfl⟩)|⟨P,hp,rfl⟩)
  · exact ⟨_,.inl (.inl ⟨P,hp,_,_,Deck.SampleSet.mapped_overlap hv,rfl⟩),(hs P hp).copies hv hu⟩
  · exact ⟨_,.inl (.inr ⟨P,hp,ht,hx,rfl⟩),(he P hp).copies i ht hx⟩
  exact ⟨_,.inr ⟨P,hp,rfl⟩,(hr P hp).copies i⟩
variable (hc : L.FreezeContext M y bg)
  (hm : ∀ P ∈ S,∀ᶠ x in Deck.late P.m P.B,(P.base x).1 0=(P.D.raw bg 0 x).1 0)
  (hf : ∀ P ∈ E,∀ᶠ x in P.T.moving.flank 0 0,(P.inputs 0 x).1 0=(P.inputs 1 x).1 0)
  (hg : ∀ P ∈ H,∀ᶠ x in P.T.flank 0 0,(P.X 0 x).1 0=(P.X 1 x).1 0)
include hc hm hf hg
theorem triple_avoids (j : Junction n (ι→ℂ)) (hj : j ∈ (triple S E H).edge 0) :
    ∀ᶠ x in j.l,((j.after x).1 0).im ≠ 0 := by
  rcases hj.1 with ((h|⟨P,hp,i,hi,t,ht,ha,rfl⟩)|⟨i,hi,h⟩)
  · exact mixed_avoids hc hm hf j (.inl h)
  · have hu : i=0 := Fin.ext hi
    subst i
    change ∀ᶠ x in t,((P.X 0 x).1 0).im ≠ 0
    filter_upwards [(hg P hp).filter_mono ht,
      (show Tendsto _ _ _ from ha.le).eventually (hc.off_axis 0 false)] with x he hx
    rwa [he]
  have hu : i=0 := Fin.ext hi
  subst i
  have ha : ∀ᶠ x in (together S E H).pool 0,x.after.1 0 = x.before.1 0 := by
    refine (gathered (allSamples S E H)).mpr ?_
    rintro _ ((⟨P,hp,s,hr,hu,rfl⟩|⟨P,hp,ht,hx,rfl⟩)|⟨P,hp,rfl⟩)
    · change ∀ᶠ x in s,(P.D.previous bg P.base 0 x).1 0=(P.D.raw bg 0 x).1 0
      rw [Deck.previous,if_pos rfl]
      exact (hm P hp).filter_mono (((hu 1 one_pos).trans inf_le_left).trans inf_le_left)
    · exact hf P hp
    exact hg P hp
  obtain ⟨e,ht⟩ := h.2
  filter_upwards [(ht.mono_right inf_le_left).eventually ha,h.arrives.eventually (hc.off_axis 0 true)] with x he hx
  change (j.after x).1 0 = _ at he
  rwa [he]
include hs he hr
theorem triple_mirrored : (triple S E H).Mirrored := by
  refine Register.Mirrored.of_raw hc.symm ?_ ?_ (triple_avoids hc hm hf hg)
  · rintro i _ ((⟨P,hp,rfl⟩|⟨P,hp,rfl⟩)|⟨P,hp,rfl⟩)
    · exact ⟨_,.inl (.inl ⟨P,hp,rfl⟩),(he P hp).sight i⟩
    · exact ⟨_,.inl (.inr ⟨P,hp,rfl⟩),P.H.reflect_sight i⟩
    exact ⟨_,.inr ⟨P,hp,rfl⟩,(hr P hp).sight i⟩
  rintro q j ⟨((hj|⟨P,hp,i,hi,t,ht,ha,rfl⟩)|⟨i,hi,hj⟩),k,hk,σ,hb⟩
  · obtain ⟨p,hp,he⟩ := (single_mirrored hs he hc hm hf).edges q j ⟨.inl hj,k,hk,σ,hb⟩
    exact ⟨p,(triple_left S E H).2 q hp,he⟩
  · have hs' := (P.T.reflect_flank i 0).mono_left ht
    let w := P.front i (map reflectArg t) hs'
    have hu := ((hr P hp).upper i).smaller (fun _ hd => ht.trans (P.T.flank_active i 0 hd))
    have hl := ((hr P hp).lower i).smaller (fun _ hd => ht.trans (P.T.flank_child_active i 0 hd))
    have he : L.SingleBorder y bg i false (map (P.X (i.val+1)) (map reflectArg t)) := by
      rw [map_map,map_congr hu,← map_map]
      exact ha.reflect hc.symm
    have hm : (P.front i t ht).MapsReflection w reflectArg :=
      ⟨tendsto_map,hu,hl,hu.fun_comp (coord i)⟩
    exact ⟨w,⟨.inl (.inr ⟨P,hp,i,hi,_,_,he,rfl⟩),i,hi,false,he⟩,hm.refines⟩
  have hu := hb.reflect hc.symm
  rw [map_map] at hu
  exact ⟨_,⟨.inr ⟨i,hi,hj.reflect (together_reflect hs he hr i) hc.symm⟩,k,hk,σ,hu⟩,le_rfl⟩
end Hilbert16.Flags.Layout.Outward
end
end -- module Hilbert16.Flags.Intrinsic.MirrorTriple
section -- module Hilbert16.Flags.FibreControl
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
omit [l.NeBot] [m.NeBot] in
lemma forward_slice {P : (α × β) × ℂ→Prop} (h : ∀ᶠ x in (late (SProd.sprod l m) B),P x) :
    ∀ᶠ a in l,∀ᶠ z in m ×ˢ onward,P ((a,z.1),z.2) := by
  have hh : Tendsto (fun x : α × β × ℂ => ((x.1,x.2.1),x.2.2)) (l ×ˢ (m ×ˢ onward)) (late (SProd.sprod l m) B) :=
    late.arrives (tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd))
      ((onward.real.comp (tendsto_snd.comp tendsto_snd)).eventually_ge_atTop (-B))
      (onward.height.comp (tendsto_snd.comp tendsto_snd))
  exact (hh.eventually h).curry
public structure ForwardAt (D : L.Deck (l ×ˢ m) ι) (bg : Fin (n+1)→(ι→ℂ)→ℂ)
    (T : L.Roaming (l ×ˢ m) A R₀ U q 0) (ε : ℝ) (d : ℕ) (a : α) : Prop where
  master : ∀ᶠ x in m,T.a (a,x)=a ∧ T.b (a,x)=background bg (D.shift bg ε 0) (a,x)
  gap : ∃ C,∀ᶠ x in m ×ˢ onward,‖D.shift bg ε 0 (a,x.1) x.2 - D.seed (a,x.1) x.2‖ ≤ C*|x.2.im|^(d+3)
  axis : ∀ᶠ x in m ×ˢ onward,D.shift bg ε 0 (a,x.1) ∘ ofReal =ᶠ[𝓝 x.2.re] D.seed (a,x.1) ∘ ofReal
include h H G he h₀
omit [m.NeBot] in
lemma Bounds.forward_at : ∀ᶠ a in l,D.ForwardAt bg T ε d a := by
  obtain ⟨C,hC,hg⟩ := he
  have hs := H.draft.axis H.analytic H.symmetry H.rows H.fixed H.ample H.low G.small
  filter_upwards [h.curry,forward_slice hg,forward_slice hs] with a ha hg hs
  refine ⟨ha.mono (fun x h => ⟨h.1.trans (congrFun h₀ _),h.2⟩),⟨C,?_⟩,?_⟩
  · exact hg.mono fun _ h => h 0 (.inl rfl)
  exact hs.mono fun _ h => (h 0).2
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FibreControl
section -- module Hilbert16.Flags.OriginSelection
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
variable {γ : Type} {μ : Filter γ} {π : γ→β} {δ : ℝ}
theorem Origin.reindex (h : P.Origin bg y T φ d) (ha : Tendsto π μ m) :
    P.Origin bg y (T.reindex ha) (φ ∘ π) d := by
  obtain ⟨C,hC⟩ := h.seed.accurate
  exact ⟨h.far.comp ha,ha.eventually h.trace,⟨ha.eventually h.seed.regular,h.seed.value.comp ha,
    fun k hk hd => (h.seed.jets k hk hd).comp ha,h.seed.height.comp ha,C,ha.eventually hC⟩,
      h.target.pos,ha.eventually h.target.place,ha.eventually h.target.target,(ha.eventually h.target.reach).mono fun _ ht => ⟨ht.target,ht.center,ht.speed⟩⟩
omit [Fintype ι] in
theorem reindex_here (ha : Tendsto π μ m) {s : Filter γ} (hs : s ≤ μ)
    (ht : Tendsto π s (T.part A p i δ)) : s ≤ (T.reindex ha).part A p i δ :=
  le_inf hs (le_principal_iff.mpr (ht.eventually part_here))
public def Carries (T : L.TargetFamily m B (Y:=ι→ℂ)) (A p : ℝ) (i : Fin (n+1)) (e : Filter β) :=
  ∀ δ>0,e ≤ T.part A p i δ
omit [Fintype ι] in
theorem Carries.base (h : Carries T A p i e) : e ≤ m := (h 1 one_pos).trans part_le
omit [Fintype ι] in
theorem Carries.reindex (h : Carries T A p i e) (ha : Tendsto π μ e) :
    Carries (T.reindex (ha.mono_right h.base)) A p i μ :=
  fun _ hδ => reindex_here _ le_rfl (ha.mono_right (h _ hδ))
omit [Fintype ι] in
theorem Carries.apply {G : β → Prop} (h : Carries T A p i e)
    (hG : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in T.part A p i δ,G x) : ∀ᶠ x in e,G x := by
  obtain ⟨δ,hδ,h₁⟩ := (eventually_mem_nhdsWithin.and hG).exists
  exact h₁.filter_mono (h _ hδ)
open scoped ComplexConjugate
variable [l.NeBot] (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
    (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
include hg hs
theorem Carries.sweep (h : Carries T A p i e) (hp : P.Origin bg y T φ s)
    (hA : 0 ≤ A) (hu : 2 ≤ p) (hps : p ≤ (s:ℝ)) (v : ((ι → ℂ))) :
    Carries (T.sweep bg v ((T.heightPow) s)) A (p+1) i (discs e ((T.heightPow) s)) := by
  intro δ hδ
  have hh := hp.discs_le (v:=v) (i:=i) hg hs hA hu hps hδ
  obtain ⟨t,ht,hh⟩ := (eventually_mem_nhdsWithin.and hh).exists
  exact (discs.mono_base (h t ht)).trans hh
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.OriginSelection
section -- module Hilbert16.Flags.ProfileLanding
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
public structure Landing (P : Profile n ι) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ) (y : ι → ℝ)
    (T : L.TargetFamily m B (Y:=ι→ℂ)) (φ : β → ℂ → ((ι → ℂ))) (d : ℕ) : Prop where
  trace : ∀ᶠ x in m,∀ᶠ t : ℝ in 𝓝 (T.place x).re,P.solves (n+1) (L.jointPoint bg (T.anchor x) (t,φ x t))
  seed : Seeded m y d φ T.place T.ord
  target : T.TargetJets bg (fun x => request d (φ x) (T.place x) (T.ord x))
theorem Origin.landing (h : P.Origin bg y T φ d) : P.Landing bg y T φ d :=
  ⟨h.trace,h.seed,h.target⟩
theorem Landing.origin (h : P.Landing bg y T φ d) (hf : Tendsto T.anchor m l) : P.Origin bg y T φ d :=
  ⟨hf,h.trace,h.seed,h.target⟩
theorem Landing.lower (h : P.Landing bg y T φ d) (hk : 0 < k) (hd : k ≤ d) : P.Landing bg y T φ k :=
  ⟨h.trace,h.seed.lower hd,hk,.of_forall fun _ => rfl,.of_forall fun _ => rfl,h.target.reach⟩
theorem Landing.previous (h : (P.step v D).Landing bg y T φ d) : P.Landing bg y T φ d :=
  ⟨h.trace.mono fun _ ha => ha.mono fun _ h => h.1,h.seed,h.target⟩
theorem Landing.reindex {γ : Type} {μ : Filter γ} {π : γ→β}
    (h : P.Landing bg y T φ d) (ha : Tendsto π μ m) :
    P.Landing bg y (T.reindex ha) (φ ∘ π) d := by
  obtain ⟨C,hC⟩ := h.seed.accurate
  exact ⟨ha.eventually h.trace,⟨ha.eventually h.seed.regular,h.seed.value.comp ha,
    fun k hk hd => (h.seed.jets k hk hd).comp ha,h.seed.height.comp ha,C,ha.eventually hC⟩,
      h.target.pos,ha.eventually h.target.place,ha.eventually h.target.target,
      (ha.eventually h.target.reach).mono fun _ ht => ⟨ht.target,ht.center,ht.speed⟩⟩
theorem Landing.sweep (h : P.Landing bg y T φ d) (v : ((ι → ℂ))) :
    P.Landing bg y (T.sweep bg v (T.heightPow d)) (φ ∘ Prod.fst) d := by
  have hr : ∀ᶠ x in m,T.heightPow d x ≤ 1*|(T.place x).im|^(d+3) :=
    .of_forall fun _ => by rw [one_mul];exact le_rfl
  exact ⟨discs.base.eventually h.trace,h.seed.disc hr v,h.target.sweep v hr⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileLanding
section -- module Hilbert16.Flags.SeamGerm
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Complexify
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
variable {d k : ℕ} {ψ : β→ℂ→ι→ℂ} {ha : Tendsto a m l} {A p ε : ℝ}
lemma germ_of_axis {G H : ℂ→ι→ℂ} {u : ℝ} (hg : AnalyticAt ℂ G u) (hh : AnalyticAt ℂ H u)
    (he : G ∘ ofReal =ᶠ[𝓝 u] H ∘ ofReal) : G =ᶠ[𝓝 (u:ℂ)] H := by
  have ht : Tendsto ofReal (𝓝[≠] u) (𝓝[≠] (u:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto u).mono_left nhdsWithin_le_nhds,
      Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[≠] u,t ≠ u) fun t hu => ofReal_injective.ne hu⟩
  apply (hg.frequently_eq_iff_eventually_eq hh).mp
  by_contra! hn
  obtain ⟨t,ht,he⟩ := ((ht.eventually hn).and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ht he
omit [Fintype ι] in
lemma route_last (D₀ : L.Deck m ι) (base : β × ℂ→Point n ((ι → ℂ))) :
    D₀.route bg ε base (n+1) = D₀.raw bg (Fin.last n) := by
  have he : D₀.shift bg ε (n+1)=D₀.row (Fin.last n) := by
    funext x t i
    unfold shift fullBlend
    rw [stageBlend,dif_pos (Nat.lt_succ_self n),if_pos (Nat.lt_succ_self n)]
    rfl
  simp only [route,actual,raw,he]
lemma Rows.germ (h : ((restored P L bg a ha d k φ ψ)).Rows bg B A p d) (hp : SeamJets m B y φ) :
    ∀ᶠ x in late m B,((restored P L bg a ha d k φ ψ)).row (Fin.last n) x.1 =ᶠ[𝓝 (x.2.re:ℂ)] φ x.1 := by
  filter_upwards [h.axis,hp.regular] with x hx hp
  exact germ_of_axis hx.1 hp.1 (hx.2.trans (.of_forall fun u => predict_axis d (φ x.1) u))
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.SeamGerm
section -- module Hilbert16.Flags.SeamPilot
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
variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
variable (h : Carrier L B y bg P g y') (ha : Tendsto a m l)
include h ha
lemma Carrier.solved (hp : SeamJets m B y φ)
    (hd : ∃ r ∈ Ioc (0:ℝ) 1,∃ K ≥ 0,∀ᶠ x in late m B,
      ∀ z ∈ closedBall (x.2.re:ℂ) r,AnalyticAt ℂ (φ x.1) z ∧ ‖φ x.1 z‖ ≤ K) :
    SolvedTrace P L bg a m B y' (state g a φ) φ := by
  have he := h.trace ha hp
  have hu : ∀ᶠ x in late m B,∀ᶠ t:ℝ in 𝓝 x.2.re,
      Solved L bg P (a x.1) (arc (φ x.1) t) (state g a φ x.1 t) := by
    filter_upwards [he] with x he
    exact (continuous_ofReal.tendsto _).eventually he
  exact ⟨h.seam ha hp,⟨hd,hp.regular.mono fun _ h => h.2,hu.mono fun _ h => h.mono fun _ h => h.1⟩,
    hu.mono fun _ h => h.mono fun _ h => h.2⟩
omit h ha in
lemma gaussian_disc (hq : Gaussian.Request.Receding Q y C m) :
    ∃ r ∈ Ioc (0:ℝ) 1,∃ K ≥ 0,∀ᶠ x in late m B,
      ∀ z ∈ closedBall (x.2.re:ℂ) r,AnalyticAt ℂ (((fun x => Gaussian.Request.path (Q x) y 1 0)) x.1) z ∧ ‖((fun x => Gaussian.Request.path (Q x) y 1 0)) x.1 z‖ ≤ K := by
  refine ⟨1,⟨one_pos,le_rfl⟩,1+‖lift y‖,by positivity,?_⟩
  filter_upwards [late.far.eventually (hq.uniform 0 one_pos)] with x hx z hz
  have ht : |z.im| ≤ 1 := by
    simpa using (abs_im_le_norm (z-(x.2.re:ℂ))).trans
      (show ‖z-(x.2.re:ℂ)‖ ≤ 1 by simpa only [mem_closedBall,dist_eq_norm] using hz)
  specialize hx z ht
  simp only [ite_true] at hx
  refine ⟨(Q x.1).analytic y 1 0 z,?_⟩
  exact (sub_le_iff_le_add).mp ((norm_sub_norm_le _ _).trans hx.le)
theorem Carrier.gaussian (hq : Gaussian.Request.Receding Q y C m) :
    SolvedTrace P L bg a m B y' (state g a ((fun x => Gaussian.Request.path (Q x) y 1 0))) ((fun x => Gaussian.Request.path (Q x) y 1 0)) :=
  h.solved ha (hq.seamJets B) (gaussian_disc hq)
theorem Carrier.gaussian_rays (N : ℕ) :
    ∀ᶠ x in m,RayJets y' (state g a ((fun x => Gaussian.Request.path (Q x) y 1 0)) x) N :=
  h.rays ha (.of_forall fun x => (Q x).rayJets y N)
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamPilot
section -- module Hilbert16.Flags.SeamTrace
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
open Transfer
variable {J : Set (ι→ℂ)} {D : Tree n (ι→ℂ) (n+1)}
  {Q : β→Gaussian.Request ι d} {A B' U p : ℝ} {drift : Option ℝ}
  {T : L.Moving m A B' U p drift}
  {X : ℕ → β × ℂ → Point n (ι→ℂ)} {W : Fin (n+1)→β × ℂ→ℂ}
public structure Trace (T : L.Moving m A B' U p drift) (X : ℕ→β × ℂ→Point n (ι→ℂ))
    (D : Tree n (ι→ℂ) (n+1)) (F : α→(ℂ × (ι → ℂ))→ℂ) (P : ((ι → ℂ))→ℂ) (a : β→α) (φ : β→ℂ→((ι → ℂ))) (u : β→ℝ) : Prop where
  reaches : ∀ᶠ x in m,T.a x=a x ∧ T.stage (2*D.trimCost+1) x ≤ u x
  terminal : ∀ x,D.centerValue (X 0 x).2=P (φ x.1 x.2)
  reads : ∀ᶠ x in m,Layout.Moving.sectionAt x (D.root ∘ X (n+1)) =ᶠ[𝓝 (u x:ℂ)] readArc F a φ x
lemma Trace.estimate [m.NeBot]
    (ht : Trace T X D F P a ((fun x => Gaussian.Request.path (Q x) y 1 0)) ((fun x => re (Gaussian.Request.place (Q x))))) (hr : Gaussian.Request.Receding Q y 0 m)
    (ha : Tendsto a m l) (hb : ∀ᶠ x in m,-B ≤ (Q x).place.re)
    (hf : ∀ᶠ x in moving l B ×ˢ 𝓝 y,AnalyticAt ℂ (F x.1.1) (enter (parameter x)))
    (hp : AnalyticAt ℂ P (lift y))
    (hh : T.Traversal W X J D) (hc : D.Cleared J 0) (hs : T.SidePhase W)
    (he : T.EdgeDecay W X 0 D le_rfl) :
    ∀ᶠ x in m,TinyJet (F (a x) ∘ arc (((fun x => Gaussian.Request.path (Q x) y 1 0)) x) - P ∘ ((fun x => Gaussian.Request.path (Q x) y 1 0)) x) N (clock L (a x,((fun x => re (Gaussian.Request.place (Q x)))) x)) (((fun x => re (Gaussian.Request.place (Q x)))) x:ℂ) := by
  have hz : T.Pilot (fun x => D.centerValue (X 0 x).2) (P (lift y)) := by
    simp only [ht.terminal]
    exact hr.pilot T hp
  refine read_estimate (φ:=((fun x => Gaussian.Request.path (Q x) y 1 0))) (hh.seam hc hs he hz N) ht.reaches ?_ ?_
  · filter_upwards [ht.reads] with x hx
    filter_upwards [hx] with t hu
    exact congrArg₂ (·-·) hu (ht.terminal (x,t))
  have hr' : Tendsto (fun x => ((a x,((fun x => re (Gaussian.Request.place (Q x)))) x),(Q x).center)) m (moving l B ×ˢ 𝓝 y) :=
    (ha.prodMk (tendsto_principal.mpr hb)).prodMk hr.value
  have hu := ((analytic_lift y).continuousAt.tendsto.comp hr.value).eventually hp.eventually_analyticAt
  filter_upwards [hr'.eventually hf,hu] with x hx hu
  have hφ := (Q x).analytic y 1 0 (((fun x => re (Gaussian.Request.place (Q x)))) x:ℂ)
  have hh := (Q x).first y 1
  exact (hx.comp_of_eq (analyticAt_id.prod hφ) (Prod.ext rfl hh)).sub (hu.comp_of_eq hφ hh)
public def Traces (L : Layout f l n) (B : ℝ) (y : ι→ℝ) (F : α→(ℂ × (ι → ℂ))→ℂ) (P : ((ι → ℂ))→ℂ) (d : ℕ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {a : β→α} {Q : β→Gaussian.Request ι d},
    Tendsto a m l → (∀ᶠ x in m,-B ≤ (Q x).place.re) → (∀ x,(Q x).place.im=0) →
    Gaussian.Request.Receding Q y 0 m →
    ∃ (J : Set (ι→ℂ)) (D : Tree n (ι→ℂ) (n+1)) (A B' U p : ℝ) (drift : Option ℝ)
      (T : L.Moving m A B' U p drift)
      (X : ℕ→ β × ℂ → Point n (ι→ℂ)) (W : Fin (n+1)→β × ℂ→ℂ),
        Trace T X D F P a (fun x => (Q x).path y 1 0) (fun x => (Q x).place.re) ∧
        T.Traversal W X J D ∧ D.Cleared J 0 ∧ T.SidePhase W ∧ T.EdgeDecay W X 0 D le_rfl
lemma Traces.bounds (h : Traces L B y F P d)
    (hf : ∀ᶠ x in moving l B ×ˢ 𝓝 y,AnalyticAt ℂ (F x.1.1) (enter (parameter x)))
    (hp : AnalyticAt ℂ P (lift y)) : Bounds L B y F P N d := by
  intro β m _ a Q ha hb hz hr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ht,h,hc,hs,he⟩ := h ha hb hz hr
  exact ht.estimate hr ha hb hf hp h hc hs he
lemma Traces.measured (h : ∀ N : ℕ,∃ d ≥ N,Traces L B y F P d)
    (hf : ∀ᶠ x in moving l B ×ˢ 𝓝 y,AnalyticAt ℂ (F x.1.1) (enter (parameter x)))
    (hp : AnalyticAt ℂ P (lift y)) (N : ℕ) : Measured L B y F (P (lift y)) N := by
  obtain ⟨d,hd,ht⟩ := h N
  exact ⟨hf,P,hp,rfl,d,hd,Traces.bounds ht hf hp⟩
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamTrace
section -- module Hilbert16.Flags.SeamVisit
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
variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : β→ℝ}
    {ha : Tendsto a m l} {T : L.Roaming m A R₀ U q 0}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
public def base (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (a : β→α) (φ : β→ℂ→((ι → ℂ)))
    (b : ((ι → ℂ))→((ι → ℂ))) (x : β × ℂ) := L.jointPoint bg (a x.1) (x.2,b (φ x.1 x.2))
public def Agreement (e : Filter (α × ℝ)) (y : ι→ℝ) (H G : α→(ℂ × (ι → ℂ))→ℂ) :=
  ∀ᶠ x in e ×ˢ 𝓝 y,H x.1.1 =ᶠ[𝓝 (enter (parameter x))] G x.1.1
variable (hv : (restored P L bg a ha r k (state g a φ) φ).At bg ε T)
include hv
lemma seam_anchors : ∀ᶠ x in m,T.a x=a x := by
  filter_upwards [hv] with x hx
  exact hx.1
lemma zero_agrees :
    ∀ᶠ x in T.points 0 (T.zone 0),(base L bg a φ b x).1 0 = T.Z 0 x := by
  filter_upwards [(T.anchor _ _).eventually (seam_anchors hv)] with x hx
  change Complex.exp (L.jointPath (a x.1) bg 0 _) = Complex.exp (L.path (T.a x.1) (T.b x.1) 0 x.2)
  have he : T.a x.1=a x.1 := hx
  rw [he,L.jointPath_free L.zero_free (T.b x.1)]
  rfl
lemma restored_trace (hR : ((restored P L bg a ha r k (state g a φ) φ)).Rows bg B A p r) (hφ : SeamJets m B y φ)
    (hg : SeamJets m B y' (state g a φ)) (hB : ∀ᶠ x in m,-B ≤ u x)
    (hs : ∀ᶠ x in m,T.stage (2*D.trimCost+1) x ≤ u x)
    (he : Agreement (moving l B) y (field L bg g D) H) :
    Trace T (route (restored P L bg a ha r k (state g a φ) φ) bg ε (base L bg a φ b)) D H (D.centerValue ∘ b) a φ u := by
  have ht : Tendsto (fun x => (x,(u x:ℂ))) m (late m B) :=
    late.arrives tendsto_id hB tendsto_const_nhds
  have hu : Curves m u φ y 0 :=
    ⟨ht.eventually hφ.regular,hφ.limit.comp ht,fun j hj hu => (by omega)⟩
  have hj := hu.reaches (ha.prodMk (tendsto_principal.mpr hB))
  refine ⟨(seam_anchors hv).and hs,fun _ => rfl,?_⟩
  rw [route_last]
  filter_upwards [ht.eventually (hR.germ hg),hu.regular,hj.eventually he,hu.enter (a:=a)]
    with x hg hφ he hs
  rw [hs] at he
  have hγ : ContinuousAt (arc (φ x)) (u x:ℂ) := continuousAt_id.prodMk hφ.1.continuousAt
  filter_upwards [hg,hγ.tendsto.eventually he] with w hg he
  change D.root (L.jointPoint bg (a x) (w,((restored P L bg a ha r k (state g a φ) φ)).row (Fin.last n) x w)) = _
  rw [hg]
  exact he
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamVisit
section -- module Hilbert16.Flags.SeamArrival
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
open Layout.Deck Metric
variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : β→ℝ}
    {ha : Tendsto a m l} {T : L.Roaming m A R₀ U q 0}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
lemma individual {p : β × ℂ→Prop} (hp : ∀ᶠ x in late m B,p x) :
    ∀ᶠ x in m,∀ᶠ z in onward,p (x,z) := by
  have ht : m ×ˢ onward ≤ late m B :=
    tendsto_id'.mp (late.arrives tendsto_fst (tendsto_snd.eventually (onward.real.eventually_ge_atTop (-B)))
      (onward.height.comp tendsto_snd) : Tendsto id (m ×ˢ onward) (late m B))
  exact (hp.filter_mono ht).curry
public structure Pilot (m : Filter β) (B : ℝ) (y : ι→ℝ) (φ : β→ℂ→((ι → ℂ))) : Prop where
  seam : SeamJets m B y φ
  rays : ∀ N,∀ᶠ x in m,RayJets y (φ x) N
  disc : ∃ r ∈ Ioc (0:ℝ) 1,∃ K ≥ 0,∀ᶠ x in late m B,
    ∀ z ∈ closedBall (x.2.re:ℂ) r,AnalyticAt ℂ (φ x.1) z ∧ ‖φ x.1 z‖ ≤ K
lemma Pilot.gaussian (h : Gaussian.Request.Receding Q y C m) : Pilot m B y ((fun x => Gaussian.Request.path (Q x) y 1 0)) :=
  ⟨h.seamJets B,fun N => .of_forall fun x => (Q x).rayJets y N,gaussian_disc h⟩
variable (h : Pilot m B y φ)
include h
lemma Pilot.trace : PilotTrace (.empty : Profile n ι) m B φ φ :=
  ⟨h.disc,h.seam.regular.mono fun _ h => h.2,.of_forall fun _ => .of_forall fun _ => sub_self _⟩
lemma Pilot.mirror : ∀ᶠ x in late m B,φ x.1 (conj x.2) = star (φ x.1 x.2) := by
  simpa only [predictFrom,sub_self,add_zero] using (h.trace (n:=0)).reflect h.seam 0
lemma Pilot.seeded (d : ℕ) : Seeded (late m B) y d (φ ∘ Prod.fst) Prod.snd (uncurry φ) := by
  have hh := (h.trace (n:=0)).seeded h.seam (le_refl d)
  have he : (fun x => predictFrom d (φ x) (φ x))=φ := by
    funext x t;rw [predictFrom,sub_self,add_zero]
  rwa [he] at hh
lemma Pilot.limit : Tendsto (uncurry φ) (late m B) (𝓝 (lift y)) := by
  obtain ⟨C,hc⟩ := (h.seeded 0).recedes
  exact hc.target_limit
lemma Pilot.returns : ∀ᶠ x in m,Tendsto (φ x) onward (𝓝 (lift y)) := by
  obtain ⟨C,hC⟩ := (h.seeded 0).accurate
  filter_upwards [individual hC,h.rays 2] with x hx hr
  have hs : Seeded onward y 0 (fun _ => φ x) id (φ x) :=
    ⟨onward.real.eventually hr.regular,hr.limit.comp onward.real,
      fun k hk hu => (hr.jets k hk hu).comp onward.real,onward.height,C,hx⟩
  obtain ⟨C,hc⟩ := hs.recedes
  exact hc.target_limit
lemma Carrier.fromPilot (hg : Carrier L B y bg P g y') (ha : Tendsto a m l) :
    SolvedTrace P L bg a m B y' (state g a φ) φ ∧ ∀ N,∀ᶠ x in m,RayJets y' (state g a φ x) N :=
  ⟨hg.solved ha h.seam h.disc,fun N => hg.rays ha (h.rays N)⟩
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamArrival
section -- module Hilbert16.Flags.SeamLanding
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer RealProfile
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
namespace Deck
variable {P : Profile n ι} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {M : ℝ} {k : ℕ}
    (hc : L.FreezeContext M y bg) (hk : 0 < k) [l.NeBot]
include hc hk
section
variable {φ ψ : β→ℂ→ι→ℂ} {a : β→α} (ha : Tendsto a m l)
    (h : SolvedTrace P L bg a m B y φ ψ)
include h ha
theorem SolvedTrace.land_rays (hv : ∀ᶠ x in m,RayJets y (φ x) (k+2)) :
    ∀ᶠ x in m,∃ ht : L.FixedAnchor (a x), (∀ R:ℝ,P.Landing bg y (address ht R bg (((fun x => predictFrom k (φ x) (ψ x))) x)) (fun _ => φ x) k) ∧
      ∀ᶠ z in onward,∀ᶠ w in 𝓝 z,((fun x => predictFrom k (φ x) (ψ x))) x w-ψ x w ∈ P.offsets := by
  have ho := h.origin (d:=k) (ha:=ha) hc hk
  obtain ⟨C,hC⟩ := ho.seed.accurate
  filter_upwards [ha.eventually L.fixed_anchors,hv,individual ho.trace,individual hC,individual ho.target.reach,
    individual (h.pilot.within h.seam k)] with x hx hv ht hC he hw
  refine ⟨hx,?_,hw⟩
  intro R
  refine ⟨ht,⟨onward.real.eventually hv.regular,hv.limit.comp onward.real,
    fun j hj ht => (hv.jets j hj ht).comp onward.real,onward.height,C,hC⟩,
    hk,.of_forall fun _ => rfl,.of_forall fun _ => rfl,?_⟩
  exact he.mono fun _ hh => ⟨hh.target,hh.center,hh.speed⟩
end
section
variable {φ ψ : α × β→ℂ→ι→ℂ} (h : SolvedTrace P L bg Prod.fst (l ×ˢ m) B y φ ψ)
include h
theorem SolvedTrace.land_batches (hv : ∀ᶠ a in l,Batch m y (fun x => φ (a,x)) (k+2)) :
    ∀ᶠ a in l,∃ ht : L.FixedAnchor a,(∀ R:ℝ,P.Landing bg y (addressFamily (e:=m) ht R bg (((fun a x => predictFrom k (φ (a,x)) (ψ (a,x)))) a)) (fun x => φ (a,x.1)) k) ∧
      ∀ᶠ x in m ×ˢ onward,∀ᶠ w in 𝓝 x.2,((fun a x => predictFrom k (φ (a,x)) (ψ (a,x)))) a x.1 w-ψ (a,x.1) w ∈ P.offsets := by
  have ho := h.origin (d:=k) (ha:=tendsto_fst) hc hk
  obtain ⟨C,hC⟩ := ho.seed.accurate
  filter_upwards [L.fixed_anchors,hv,forward_slice ho.trace,forward_slice hC,forward_slice ho.target.reach,
    forward_slice (h.pilot.within h.seam k)] with a hx hv ht hC he hw
  refine ⟨hx,?_,hw⟩
  intro R
  refine ⟨ht,⟨hv.regular,hv.limit,hv.stops,onward.height.comp tendsto_snd,C,hC⟩,
    hk,.of_forall fun _ => rfl,.of_forall fun _ => rfl,?_⟩
  exact he.mono fun _ hh => ⟨hh.target,hh.center,hh.speed⟩
end
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SeamLanding
section -- module Hilbert16.Flags.Intrinsic.ForwardLanding
noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Moving
open Transfer Complexify Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {r : Option ℝ} (T : L.Moving m A B U p r)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ) (P : Profile n ι) (a : α) (k : ℕ)
  (χ ψ : β→ℂ→ι→ℂ)
public def ForwardLanding :=
  Tendsto (Complex.re ∘ Prod.snd) (T.points 0 (T.zone 0)) atTop ∧
  ∃ X : L.TargetFamily (T.points 0 (T.zone 0)) B (Y:=ι→ℂ),X.anchor = (fun _ => a) ∧ X.place=Prod.snd ∧ X.ord=uncurry ((fun x => predictFrom k (χ x) (ψ x))) ∧
    X.background = (fun x j => bg j ∘ ((fun x => predictFrom k (χ x) (ψ x))) x.1) ∧ P.Landing bg y X (χ ∘ Prod.fst) k ∧
    (∀ᶠ x in (T.points 0 (T.zone 0)),∀ᶠ z in 𝓝 x.2,((fun x => predictFrom k (χ x) (ψ x))) x.1 z-ψ x.1 z ∈ P.offsets) ∧
    ∀ i δ,δ ∈ Ioc (0:ℝ) 1 → ∀ η,δ < η → T.points 0 (T.active i δ) ≤ X.part A (U+1) i η
variable [m.NeBot] {T bg y P a k χ ψ} {X S : L.TargetFamily (T.points 0 (T.zone 0)) B (Y:=ι→ℂ)} {M C : ℝ} {d : ℕ}
lemma ForwardLanding.delay (h : T.ForwardLanding bg y P a k χ ψ) (v : ℕ) :
    (T.delay v).ForwardLanding bg y P a k χ ψ := by
  obtain ⟨hu,X,ha,hp,ho,hb,hl,hv,hx⟩ := h
  let e : Tendsto id ((T.delay v).points 0 ((T.delay v).zone 0)) (T.points 0 (T.zone 0)) := tendsto_id.mono_left (T.delay_le v _ _)
  refine ⟨hu.comp e,X.reindex e,ha,hp,ho,hb,hl.reindex e,e.eventually hv,?_⟩
  intro i δ hd η he
  exact le_inf (((T.delay v).active_zone i δ 0).trans ((T.delay v).zone_le (Fin.zero_le i) 0))
    ((T.delay_le v _ _).trans ((hx i δ hd η he).trans inf_le_right))
variable [l.NeBot] (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hU : 2 ≤ U) (hd : U ≤ (d:ℝ))
include hc hA hU hd
lemma Origin.raw_part (h : T.Origin 0 S) (hs : S.Sampling bg y d) (hr : S.Shift X d)
    (i : Fin (n+1)) {δ η : ℝ} (hδ : δ ∈ Ioc (0:ℝ) 1) (he : δ < η) :
    T.points 0 (T.active i δ) ≤ X.part A (U+1) i η := by
  obtain ⟨w⟩ := hs.attains hc.analytic hc.symm
  have he' := T.zone_le (Fin.zero_le i) 0
  have hr' := (T.active_zone i δ 0).trans he'
  let π := tendsto_id.mono_left he'
  have hs : T.Origin i (S.reindex π) := h.filter_mono he'
  let τ := tendsto_id.mono_left hr'
  exact le_inf hr' (le_principal_iff.mpr ((hr.reindex τ).active (w.reindex τ)
    (hc.fixed.pos.le.trans hA) hU (lt_add_one U) hd hδ.1.le he (hs.active hδ)))
theorem forwardLanding_of_held (hk : d ≤ k) (u : β→ℂ→((ι→ℂ)))
    (ha : X.anchor = fun _ => a) (hp : X.place=Prod.snd) (ho : X.ord=uncurry ((fun x => predictFrom k (χ x) (ψ x)))) (hb : X.background=fun x j => bg j ∘ ((fun x => predictFrom k (χ x) (ψ x))) x.1)
    (hl : P.Landing bg y X (χ ∘ Prod.fst) k)
    (h₀ : T.Origin 0 S) (hs : S.anchor=X.anchor) (ht : S.place=X.place)
    (h₁ : S.ord=uncurry u) (h₂ : S.background=fun x j => bg j ∘ u x.1)
    (hv : Tendsto (Complex.re ∘ Prod.snd) (T.points 0 (T.zone 0)) atTop)
    (hw : ∀ᶠ x in (T.points 0 (T.zone 0)),∀ᶠ z in 𝓝 x.2,((fun x => predictFrom k (χ x) (ψ x))) x.1 z-ψ x.1 z ∈ P.offsets)
    (he : ∀ᶠ x in (T.points 0 (T.zone 0)),‖u x.1 x.2-predict d (χ x.1) x.2‖ ≤ C*|x.2.im|^(d+3) ∧
       u x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] predict d (χ x.1) ∘ ofReal) :
    T.ForwardLanding bg y P a k χ ψ := by
  have hd' : 0 < d := Nat.cast_pos.mp (show 0 < (d:ℝ) by linarith)
  have h := hl.lower hd' hk
  obtain ⟨F,hF⟩ := h.seed.recedes
  have hx : X.Sampling bg y d := ⟨_,F,hF,h.target⟩
  obtain ⟨C',hC⟩ := h.seed.accurate
  have hh : (S.ord-X.ord) =O[(T.points 0 (T.zone 0))] (fun x => |(X.place x).im|^(d+3)) := by
    rw [hp,h₁]
    rw [hp] at hC
    refine IsBigO.of_bound (C+C') ?_
    filter_upwards [he,hC] with x he hC
    rw [Real.norm_of_nonneg (by positivity),add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (predict d (χ x.1) x.2) _).trans
      (add_le_add he.1 ((norm_sub_rev _ _).trans_le hC))
  have hs' : S.Sampling bg y d ∧ X.Shift S d := by
    refine hx.retarget hc.analytic hs ht ?_ ?_ hh
    · rw [h₁,h₂,ht,hp];exact .of_forall fun _ _ _ => rfl
    rw [h₂,hb,hp]
    filter_upwards [he] with x he j _
    filter_upwards [he.2] with t he
    change bg j (u x.1 t) = bg j (predictFrom k (χ x.1) (ψ x.1) t)
    simp only [comp_apply,predict_axis] at he
    rw [he,predictFrom_axis]
  exact ⟨hv,X,ha,hp,ho,hb,hl,hw,fun i _ hδ _ he => h₀.raw_part hc hA hU hd hs'.1 hs'.2.symm i hδ he⟩
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Intrinsic.ForwardLanding
section -- module Hilbert16.Flags.Intrinsic.HeldLanding
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify Moving RealProfile
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p M R q ε : ℝ} {d k N : ℕ} {P : Profile n ι}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
variable [l.NeBot]
section
variable {T : L.Roaming m A R U q 0} {D : L.Deck m ι}
  (h : D.At bg ε T) (hR : R ≤ B) (H : D.Data bg y M A B p d N)
  (G : D.Bounds bg y A B p U ε d) (he : D.Held bg A B p ε d) (hu : U < p) (hU : 2 ≤ U)
include h hR H G he
lemma Held.master_near : ∃ C,∀ᶠ x in T.points 0 (T.zone 0),‖(D.shift bg ε 0) x.1 x.2-D.seed x.1 x.2‖ ≤ C*|x.2.im|^(d+3) ∧
    (D.shift bg ε 0) x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] D.seed x.1 ∘ ofReal := by
  obtain ⟨C,_,hC⟩ := he
  have hv := H.draft.axis H.analytic H.symmetry H.rows H.fixed H.ample H.low G.small
  exact ⟨C,((hC.and hv).filter_mono (h.late hR)).mono fun _ hx => ⟨hx.1 0 (.inl rfl),(hx.2 0).2⟩⟩
variable {χ ψ : β→ℂ→ι→ℂ} (hχ : D.seed=fun x => predict d (χ x))
  (ht : SolvedTrace P L bg D.a m B y χ ψ) (hk : d ≤ k)
include hu hU hχ ht hk
theorem Held.forward_rays (hv : ∀ᶠ x in m,RayJets y (χ x) (k+2)) :
    ∀ᶠ x in m,(T.D x).moving.ForwardLanding bg y P (D.a x) k (fun _ => χ x) (fun _ => ψ x) := by
  have hk' : 0<k := by have := H.reserve;omega
  obtain ⟨C,hC⟩ := he.master_near h hR H G
  rw [hχ] at hC
  filter_upwards [ht.land_rays H.context hk' D.far hv,h,T.each hC] with x hx ha he
  obtain ⟨a,hx,hw⟩ := hx
  let π := onward.arrives (T.D x) 0
  let X := (address a R bg (predictFrom k (χ x) (ψ x))).reindex π
  let S := (address a R bg ((D.shift bg ε 0) x)).reindex π
  have hS : (T.D x).moving.Origin 0 S := .of_forall fun _ => ⟨ha.1.symm,ha.2.symm,rfl⟩
  exact forwardLanding_of_held (X:=X) H.context H.ample hU (by linarith [H.room] : U ≤ (d:ℝ))
    hk (fun _ => (D.shift bg ε 0) x) rfl rfl rfl rfl ((hx R).reindex π) hS rfl rfl rfl rfl
    (onward.real.comp π) (π.eventually hw) he
end
section
variable [m.NeBot] {T : L.Roaming (l ×ˢ m) A R U q 0} {D : L.Deck (l ×ˢ m) ι}
  (h : D.At bg ε T) (hR : R ≤ B) (H : D.Data bg y M A B p d N)
  (G : D.Bounds bg y A B p U ε d) (he : D.Held bg A B p ε d) (hu : U < p) (hU : 2 ≤ U)
  {χ ψ : α × β→ℂ→ι→ℂ} (hχ : D.seed=fun x => predict d (χ x))
  (h₀ : D.a=Prod.fst) (ht : SolvedTrace P L bg Prod.fst (l ×ˢ m) B y χ ψ) (hk : d ≤ k)
include h hR H G he hu hU hχ h₀ ht hk
theorem Held.forward_fibres (hv : ∀ᶠ a in l,Batch m y (fun x => χ (a,x)) (k+2)) :
    ∀ᶠ a in l,(T.fibre a).ForwardLanding bg y P a k (fun x => χ (a,x.1)) (fun x => ψ (a,x.1)) := by
  have hk' : 0<k := by have := H.reserve;omega
  obtain ⟨C,hC⟩ := he.master_near h hR H G
  rw [hχ] at hC
  filter_upwards [ht.land_batches H.context hk' hv,Moving.outer h,T.fibre_each hC] with a hx ha he
  obtain ⟨a',hx,hw⟩ := hx
  let W := T.fibre a
  have π : Tendsto (fun x : (β × ℝ) × ℂ => (x.1.1,x.2)) (W.points 0 (W.zone 0)) (m ×ˢ onward) :=
    (tendsto_fst.comp (W.anchor _ _)).prodMk (T.fibre_onward a 0)
  let X := (addressFamily a' R bg (fun x => predictFrom k (χ (a,x)) (ψ (a,x)))).reindex π
  let S := (addressFamily a' R bg (fun x => (D.shift bg ε 0) (a,x))).reindex π
  have hS : W.Origin 0 S := by
    filter_upwards [(W.anchor _ _).eventually ha] with x ha
    exact ⟨(congrFun h₀ _).symm.trans ha.1.symm,ha.2.symm,rfl⟩
  exact forwardLanding_of_held (X:=X) H.context H.ample hU (by linarith [H.room] : U ≤ (d:ℝ))
    hk (fun x => (D.shift bg ε 0) (a,x.1)) rfl rfl rfl rfl ((hx R).reindex π) hS rfl rfl rfl rfl
    (onward.real.comp (T.fibre_onward a 0)) (π.eventually hw) he
end
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Intrinsic.HeldLanding
section -- module Hilbert16.Flags.SeamEnds
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
open Layout.Deck Metric
variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : β→ℝ}
    {ha : Tendsto a m l} {T : L.Roaming m A R₀ U q 0}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
variable {J : Set (ι→ℂ)} (h : Pilot m B y φ) (hb : AnalyticAt ℂ b (lift y))
include h hb
lemma Pilot.end_limit : Tendsto (Prod.snd ∘ (base L bg a φ b)) (late m B) (𝓝 (b (lift y))) :=
  hb.continuousAt.tendsto.comp h.limit
lemma Pilot.end_returns : ∀ᶠ x in m,Tendsto (fun z => ((base L bg a φ b) (x,z)).2) onward (𝓝 (b (lift y))) :=
  h.returns.mono fun _ ht => hb.continuousAt.tendsto.comp ht
lemma Pilot.compact (hj : b ⁻¹' J ∈ 𝓝 (lift y)) :
    ∃ K ⊆ J,IsCompact K ∧ (∀ᶠ x in late m B,((base L bg a φ b) x).2∈K) ∧ (∀ᶠ x in m,∀ᶠ z in onward,((base L bg a φ b) (x,z)).2∈K) := by
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hj hb.eventually_analyticAt)
  have hv : ∀ᶠ x in late m B,((base L bg a φ b) x).2∈b '' closedBall (lift y) r := by
    filter_upwards [h.limit.eventually (closedBall_mem_nhds (lift y) hr)] with x hx
    exact ⟨_,hx,rfl⟩
  exact ⟨_,image_subset_iff.mpr fun _ hx => (hu hx).1,
    (isCompact_closedBall _ _).image_of_continuousOn (fun _ hx => (hu hx).2.continuousAt.continuousWithinAt),hv,individual hv⟩
lemma Pilot.endpoints [l.NeBot] (ht : ((restored P L bg a ha r k (state g a φ) φ)).At bg ε T) (hR : R₀ ≤ B)
    (hj : b ⁻¹' J ∈ 𝓝 (lift y)) : ∃ K ⊆ J,T.Endpoints (route (restored P L bg a ha r k (state g a φ) φ) bg ε (base L bg a φ b)) K := by
  obtain ⟨K,hK,hc,hx,_⟩ := h.compact (L:=L) (bg:=bg) (a:=a) hb hj
  exact ⟨K,hK,hc,hx.filter_mono (ht.late hR)⟩
variable (hr : ∀ᶠ z in 𝓝 (lift y),b (star z)=star (b z))
    (hs : ∀ᶠ z in 𝓝 (b (lift y)),∀ j,L.dep j → bg j (star z)=star (bg j z))
include hr hs
lemma Pilot.end_mirror : ∀ᶠ x in late m B,(base L bg a φ b) (x.1,conj x.2)=star ((base L bg a φ b) x) := by
  filter_upwards [h.mirror,h.limit.eventually hr,(h.end_limit (L:=L) (a:=a) (bg:=bg) hb).eventually hs] with x hm hr hs
  change b (star (φ x.1 x.2))=star (b (φ x.1 x.2)) at hr
  unfold base
  rw [hm,hr]
  exact L.joint_mirror bg (a x.1) hs
lemma Pilot.end_reflect : ∀ᶠ x in m,∀ᶠ z in onward,(base L bg a φ b) (x,conj z)=star ((base L bg a φ b) (x,z)) :=
  individual (h.end_mirror hb hr hs)
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamEnds
section -- module Hilbert16.Flags.SeamLift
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
variable {F : α→ℂ × (ι→ℂ) → ℂ} {u : β→ℝ}
open Layout.Deck Metric
public def liftArc (v : ι→ℝ) (φ : β→ℂ→((ι → ℂ))) (t : β→ℂ→ℂ) (x : β) (z : ℂ) := φ x z + t x z • lift v
lemma Curves.liftArc {t : β→ℂ→ℂ} (h : Curves m u φ y N)
    (ht : QuietThrough m (ofReal ∘ u) t 0 N) (hr : ∀ᶠ x in m,∀ᶠ z:ℝ in 𝓝 (u x),(t x z).im=0) :
    Curves m u (RealProfile.liftArc v φ t) y N := by
  constructor
  · filter_upwards [h.regular,ht.hol,hr] with x hx ha hr
    refine ⟨hx.1.add (ha.smul analyticAt_const),?_⟩
    filter_upwards [hx.2,hr] with z hz he
    funext j
    change ((φ x z j + t x z * (v j:ℂ)).re:ℂ) = φ x z j + t x z * (v j:ℂ)
    have hh : ((φ x z j).re:ℂ) = φ x z j := congrFun hz j
    rw [←hh,←recover he,←ofReal_mul,←ofReal_add];rfl
  · simpa only [RealProfile.liftArc,comp_apply,zero_smul,add_zero] using h.limit.add (ht.limit.smul_const (lift v))
  intro k hk hN
  have hs := (h.stops k hk hN).add ((ht.positive k hk hN).smul_const (lift v))
  rw [zero_smul,add_zero] at hs
  refine hs.congr' ?_
  filter_upwards [h.regular,ht.hol] with x hx ha
  change _ = iteratedDeriv k (φ x + fun z => t x z • lift v) (u x:ℂ)
  have hz : AnalyticAt ℂ (fun w => t x w • lift v) (u x:ℂ) := ha.smul analyticAt_const
  change AnalyticAt ℂ (t x) (u x:ℂ) at ha
  rw [iteratedDeriv_add hx.1.contDiffAt hz.contDiffAt,
    iteratedDeriv_smul_const ha.contDiffAt]
  rfl
lemma state_lift : state (inheritState v F g) a φ = state g a (liftArc v φ (readArc (root v F) a φ)) := by
  funext x z
  change g (a x) (displace v ((z,φ x z),root v F (a x) (z,φ x z))) = _
  rw [show displace v ((z,φ x z),root v F (a x) (z,φ x z)) =
    arc (liftArc v φ (readArc (root v F) a φ) x) z from Prod.ext (displace_fst _) rfl]
  rfl
lemma State.step (h : State e y g y' N) (hp : Pivot e y v F c) (hs : Senses e y v F N) :
    State e y (inheritState v F g) y' N := by
  refine ⟨fun i => hp.inherit (h.field i),?_⟩
  intro i β m a u φ ha hφ
  have hi := h.quiet i ha (hφ.liftArc (v:=v) (hp.quiet hs ha hφ) ((hp.realField.arcs hφ ha).mono fun _ h => h.2))
  have he : readArc (project (inheritState v F g) i) a φ = readArc (project g i) a (liftArc v φ (readArc (root v F) a φ)) :=
    congrArg (fun f : β→ℂ→((ι → ℂ)) => fun x z => f x z i) state_lift
  rw [he]
  exact hi
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamLift
section -- module Hilbert16.Flags.SeamSlope
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
open scoped Classical
variable {H : Point n (ι→ℂ)→ℂ} {s b : ι→ℂ}
public def diff (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (a : α) (w : (ℂ × (ι → ℂ))) (H : Point n ((ι → ℂ))→ℂ) : ((ι → ℂ)) →L[ℂ] ℂ :=
  (fderiv ℂ (H ∘ L.jointPoint bg a) w).comp (.inr ℂ _ _)
lemma joint_sense (h : DifferentiableAt ℂ (H ∘ (Layout.jointPoint L bg a)) w) (s : ((ι → ℂ))) :
    Response.sense L bg (0,s) H ((Layout.jointPoint L bg a) w) = diff L bg a w H s := by
  have ht (t : ℝ) : L.rebuild bg ((Layout.jointPoint L bg a) w + t • (0,s)) = (Layout.jointPoint L bg a) (w+t • (0,s)) := by
    obtain ⟨z,y⟩ := w
    simp only [Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero]
    change L.rebuild bg (((Layout.jointPoint L bg a) (z,y)).1+0,y+t • s) = _
    rw [add_zero,L.joint_rebuild]
  simp only [Response.sense,ht]
  have hn : HasDerivAt (fun t : ℝ => w+t • (0,s)) (0,s) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const ((0:ℂ),s)).const_add w
  exact ((h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hn (by simp)).deriv
public def column (T : GraphTangent n ι) (x : Point n ((ι → ℂ))) (j : ι) := T.row n j x
lemma tangent_sense (h : DifferentiableAt ℂ (H ∘ (Layout.jointPoint L bg a)) w) (T : GraphTangent n ι) :
    T.sense L bg (n+1) H ((Layout.jointPoint L bg a) w) = diff L bg a w H (column T ((Layout.jointPoint L bg a) w)) := by
  rw [CauchyGreen.eval_complex]
  simp only [GraphTangent.sense,Finset.sum_apply,Pi.mul_apply,joint_sense h,column,mul_comm]
lemma tangent_pivot (h : DifferentiableAt ℂ (D.root ∘ (Layout.jointPoint L bg a)) w) (T : GraphTangent n ι) :
    T.partialRow L bg D (n+1) ((Layout.jointPoint L bg a) w) = diff L bg a w D.root (column T ((Layout.jointPoint L bg a) w)) := by
  rw [GraphTangent.partialRow,Tree.centralBranch_self,tangent_sense h]
lemma analytic_diff (h : AnalyticAt ℂ (H ∘ (Layout.jointPoint L bg a)) w) (s : ((ι → ℂ))) :
    AnalyticAt ℂ (Response.sense L bg (0,s) H ∘ (Layout.jointPoint L bg a)) w := by
  have he : Response.sense L bg (0,s) H ∘ (Layout.jointPoint L bg a) =ᶠ[𝓝 w] fun u => fderiv ℂ (H ∘ (Layout.jointPoint L bg a)) u (0,s) :=
    h.eventually_analyticAt.mono fun _ hu => joint_sense hu.differentiableAt s
  exact (((h.fderiv.contDiffAt (n:=⊤)).clm_apply contDiffAt_const).analyticAt).congr he.symm
public def Healthy (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (a : α) (w : (ℂ × (ι → ℂ))) : Profile n ι→Prop
  | .empty => True
  | .step P v D => Healthy L bg a w P ∧ AnalyticAt ℂ (D.root ∘ L.jointPoint bg a) w ∧
      (P.motion L bg v).partialRow L bg D (n+1) (L.jointPoint bg a w) ≠ 0
public def tangentMap (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (a : α) (w : (ℂ × (ι → ℂ))) : Profile n ι→((ι → ℂ)) →ₗ[ℂ] ((ι → ℂ))
  | .empty => LinearMap.id
  | .step P v D =>
    let A := tangentMap L bg a w P
    let B := (diff L bg a w D.root).toLinearMap.comp A
    A - B.smulRight ((B v)⁻¹ • A v)
lemma Healthy.column (h : Healthy L bg a w P) (s : ((ι → ℂ))) :
    tangentMap L bg a w P s=RealProfile.column (P.motion L bg s) ((Layout.jointPoint L bg a) w) := by
  induction P generalizing s with
  | empty => rfl
  | step P v D ih =>
    obtain ⟨hp,ha,hu⟩ := h
    let A := tangentMap L bg a w P
    let B := diff L bg a w D.root
    change A s-B (A s) • ((B (A v))⁻¹ • A v)=_
    dsimp only [A,B]
    rw [ih hp,ih hp,←tangent_pivot ha.differentiableAt,←tangent_pivot ha.differentiableAt,←mul_smul]
    rfl
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamSlope
section -- module Hilbert16.Flags.SeamNormal
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
open scoped Classical
variable {H : Point n (ι→ℂ)→ℂ} {s b : ι→ℂ}
public def Normal (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (a : α) (w : (ℂ × (ι → ℂ))) (s : ((ι → ℂ))) : Profile n ι→Prop
  | .empty => True
  | .step P _ D => Normal L bg a w s P ∧ diff L bg a w D.root s=0
lemma Healthy.project (h : Healthy L bg a w P) (hn : Normal L bg a w b P) (hb : b-s ∈ P.offsets) :
    b = tangentMap L bg a w P s := by
  induction P generalizing s with
  | empty => exact sub_eq_zero.mp hb
  | step P v D ih =>
    obtain ⟨hp,ha,hc⟩ := h
    obtain ⟨hr,hz⟩ := hn
    obtain ⟨t,ht⟩ := hb
    have hu := ih hp hr (s:=s+t • v) (by rwa [sub_add_eq_sub_sub])
    rw [map_add,map_smul] at hu
    let T := tangentMap L bg a w P
    let K := diff L bg a w D.root
    have hd : K (T v) ≠ 0 := by
      simp only [T,K,hp.column,←tangent_pivot ha.differentiableAt]
      exact hc
    have he : K (T s)+t*K (T v)=0 := by
      rw [hu,map_add,map_smul] at hz;exact hz
    have he' : t= -(K (T s)*(K (T v))⁻¹) := by
      rw [←neg_mul,←div_eq_mul_inv,eq_div_iff hd]
      exact eq_neg_of_add_eq_zero_right he
    change b = T s - K (T s) • ((K (T v))⁻¹ • T v)
    rw [hu,he',neg_smul,mul_smul,sub_eq_add_neg]
lemma read_chain (hg : AnalyticAt ℂ (g a) w) (h : AnalyticAt ℂ (H ∘ (Layout.jointPoint L bg a)) ((Prod.fst w,g a w))) (s : ((ι → ℂ))) :
    fderiv ℂ (H ∘ onState L bg g a) w (0,s) = diff L bg a ((Prod.fst w,g a w)) H (((fderiv ℂ (g a) w)) (0,s)) := by
  have hv := (hasFDerivAt_fst (𝕜:=ℂ) (p:=w)).prodMk hg.differentiableAt.hasFDerivAt
  have hs := (h.differentiableAt.hasFDerivAt.comp w hv).fderiv
  exact congrArg (fun k : (ℂ × (ι → ℂ)) →L[ℂ] ℂ => k (0,s)) hs
lemma Healthy.normal (h : Healthy L bg a ((Prod.fst w,g a w)) P) (hg : AnalyticAt ℂ (g a) w)
    (hz : ∀ᶠ x in 𝓝 w,P.solves (n+1) (onState L bg g a x)) (s : ((ι → ℂ))) : Normal L bg a ((Prod.fst w,g a w)) (((fderiv ℂ (g a) w)) (0,s)) P := by
  induction P with
  | empty => trivial
  | step P v D ih =>
    refine ⟨ih h.1 (hz.mono fun _ he => he.1),?_⟩
    have he : D.root ∘ onState L bg g a =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [hz] with x hx
      simpa only [Tree.centralBranch_self,comp_apply] using hx.2
    rw [←read_chain hg h.2.1,he.fderiv_eq,fderiv_const_apply,zero_apply]
lemma Chart.velocity (h : Chart L bg P g a w) (hv : Healthy L bg a ((Prod.fst w,g a w)) P) (s : ((ι → ℂ))) :
    ((fderiv ℂ (g a) w)) (0,s) = column (P.motion L bg s) ((Layout.jointPoint L bg a) ((Prod.fst w,g a w))) := by
  rw [←hv.column]
  refine hv.project (hv.normal h.analytic (h.near.mono fun _ hu => hu.2) s) ?_
  let γ := fun t:ℝ => w+t • (0,s)
  have ht : HasDerivAt γ (0,s) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const ((0:ℂ),s)).const_add w
  have he : w=γ 0 := by simp [γ]
  have hd := (h.analytic.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 ht he
  have hh := (hasFDerivAt_snd (𝕜:=ℝ) (p:=γ 0)).comp_hasDerivAt 0 ht
  have hr := ht.continuousAt.tendsto
  rw [←he] at hr
  exact Profile.deriv_offset (hd.sub hh) ((hr.eventually h.near).mono fun _ hx => hx.1)
theorem Chart.partialSlot (h : Chart L bg P g a w) (hv : Healthy L bg a ((Prod.fst w,g a w)) P)
    (hh : AnalyticAt ℂ (H ∘ (Layout.jointPoint L bg a)) ((Prod.fst w,g a w))) (v : ι→ℝ) :
    RealProfile.partialSlot v (H ∘ onState L bg g a) w =
      (P.motion L bg (lift v)).sense L bg (n+1) H ((Layout.jointPoint L bg a) ((Prod.fst w,g a w))) := by
  rw [RealProfile.partialSlot,direction,read_chain h.analytic hh,h.velocity hv,tangent_sense hh.differentiableAt]
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamNormal
section -- module Hilbert16.Flags.SeamHealth
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
open scoped Classical
variable {H : Point n (ι→ℂ)→ℂ} {s b : ι→ℂ}
lemma analytic_sense (T : GraphTangent n ι) (hh : AnalyticAt ℂ (H ∘ (Layout.jointPoint L bg a)) w)
    (ht : ∀ i,AnalyticAt ℂ (T.row n i ∘ (Layout.jointPoint L bg a)) w) :
    AnalyticAt ℂ (T.sense L bg (n+1) H ∘ (Layout.jointPoint L bg a)) w := by
  simp only [GraphTangent.sense,comp_def,Finset.sum_apply,Pi.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun i _ => (ht i).mul (analytic_diff hh _)
lemma Healthy.analytic (h : Healthy L bg a w P) (s : ((ι → ℂ))) (i : ι) :
    AnalyticAt ℂ ((P.motion L bg s).row n i ∘ (Layout.jointPoint L bg a)) w := by
  induction P generalizing s i with
  | empty => exact analyticAt_const
  | step P v D ih =>
    obtain ⟨hp,hD,hn⟩ := h
    have hk (v : ((ι → ℂ))) : AnalyticAt ℂ ((P.motion L bg v).partialRow L bg D (n+1) ∘ (Layout.jointPoint L bg a)) w := by
      rw [GraphTangent.partialRow,Tree.centralBranch_self]
      exact analytic_sense _ hD (ih hp v)
    exact (ih hp s i).sub (((hk s).mul ((hk v).inv hn)).mul (ih hp v i))
lemma Healthy.sense (h : Healthy L bg a w P) (s : ((ι → ℂ))) (hh : AnalyticAt ℂ (H ∘ (Layout.jointPoint L bg a)) w) :
    AnalyticAt ℂ ((P.motion L bg s).sense L bg (n+1) H ∘ (Layout.jointPoint L bg a)) w :=
  analytic_sense _ hh (h.analytic s)
lemma Healthy.near (h : Healthy L bg a w P) : ∀ᶠ z in 𝓝 w,Healthy L bg a z P := by
  induction P with
  | empty => exact .of_forall fun _ => trivial
  | step P v D ih =>
    obtain ⟨hp,hD,hn⟩ := h
    have hh : AnalyticAt ℂ ((P.motion L bg v).partialRow L bg D (n+1) ∘ (Layout.jointPoint L bg a)) w := by
      rw [GraphTangent.partialRow,Tree.centralBranch_self]
      exact hp.sense v hD
    filter_upwards [ih hp,hD.eventually_analyticAt,hh.continuousAt.eventually_ne hn] with z hz ha he
    exact ⟨hz,ha,he⟩
lemma Chart.propagate (h : Chart L bg P g a w) : ∀ᶠ x in 𝓝 w,Chart L bg P g a x := by
  filter_upwards [h.analytic.eventually_analyticAt,(continuousAt_id.prodMk h.analytic.continuousAt).eventually h.graph.eventually_nhds]
    with x ha hg
  exact ⟨ha,hg⟩
public def reads (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) (H : Point n ((ι → ℂ))→ℂ) (a : α) :=
  H ∘ onState L bg g a
public def repeated (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (P : Profile n ι) (s : ((ι → ℂ)))
    (H : Point n ((ι → ℂ))→ℂ) (j : ℕ) := ((P.motion L bg s).sense L bg (n+1))^[j] H
lemma Healthy.repeated (h : Healthy L bg a w P) (s : ((ι → ℂ))) (hh : AnalyticAt ℂ (H ∘ (Layout.jointPoint L bg a)) w) (j : ℕ) :
    AnalyticAt ℂ (RealProfile.repeated L bg P s H j ∘ (Layout.jointPoint L bg a)) w := by
  induction j with
  | zero => exact hh
  | succ j ih =>
    rw [RealProfile.repeated,iterate_succ_apply']
    exact h.sense s ih
lemma Chart.slots (h : Chart L bg P g a w) (hv : Healthy L bg a (w.1,g a w) P)
    (hh : AnalyticAt ℂ (H ∘ (Layout.jointPoint L bg a)) (w.1,g a w)) (v : ι→ℝ) (j : ℕ) :
    slot v (reads L bg g H) j a =ᶠ[𝓝 w] reads L bg g (repeated L bg P (lift v) H j) a := by
  induction j with
  | zero => exact .rfl
  | succ j ih =>
    have ht := (continuousAt_fst.prodMk h.analytic.continuousAt).tendsto
    filter_upwards [ih.eventually_nhds,h.propagate,ht.eventually hv.near,ht.eventually hh.eventually_analyticAt] with z he hc hp hq
    rw [slot,iterate_succ_apply',repeated,iterate_succ_apply']
    have hk := hc.partialSlot hp (hp.repeated (lift v) hq j) v
    exact (congrArg (fun b : (ℂ × (ι → ℂ))→L[ℂ] ℂ => b (direction v)) (Filter.EventuallyEq.fderiv_eq he)).trans hk
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamHealth
section -- module Hilbert16.Flags.SeamReplay
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
lemma choose_here {K N : Type} [RCLike K] {H : N × K→K} {p : N→K} {x : N}
    (h : H (x,p x)=0) : chooseRoot H p x = p x := by
  have he : nearestZero (fun s => H (x,p x+s)) = 0 :=
    nearestZero_eq (r:=0) (by simp) (by simpa) (fun _ ht _ => norm_le_zero_iff.mp ht)
  rw [chooseRoot,he,add_zero]
lemma root_here {F : α→ℂ × (ι→ℂ)→ℂ} {x : ℝ × (ι→ℝ)}
    (hz : F a (enter x)=0) : root v F a (enter x)=0 := by
  let H := jointTrial v (F a)
  have he : H (enter x,0)=0 := by simpa [H,jointTrial,displace] using hz
  have hf : realRoot 0 (reField enter H) x = 0 :=
    choose_here (p:=fun _ => 0) (congrArg re he)
  let p := ofReal ∘ realRoot 0 (reField enter H) ∘ leave
  have hp : p (enter x)=0 := by rw [show p (enter x)=(realRoot 0 (reField enter H) x:ℂ) from rfl,hf,ofReal_zero]
  exact (choose_here (p:=p) (hp.symm ▸ he)).trans hp
public def Retracts (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (P : Profile n ι) (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) :=
  ∀ a (x : (ℝ × (ι → ℝ))),P.solves (n+1) (L.jointPoint bg a (enter x)) → g a (enter x) = lift x.2
lemma Retracts.empty : Retracts L bg .empty starts := fun _ _ _ => rfl
theorem Retracts.step (h : Retracts L bg P g) :
    Retracts L bg (P.step (lift v) D) (inheritState v (field L bg g D) g) := by
  intro a x ⟨hx,he⟩
  rw [Tree.centralBranch_self] at he
  have hg := h a x hx
  have hp : field L bg g D a (enter x)=0 := by
    rw [field,comp_apply,onState,hg]
    exact he
  rw [inheritState,comp_apply,next,root_here hp,displace,zero_smul,add_zero,hg]
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamReplay
section -- module Hilbert16.Flags.SeamSturdy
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
variable {H : Point n (ι→ℂ)→ℂ}
public def output (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) (x : ((α × ℝ) × (ι → ℝ))) := ((x.1.2:ℂ),g x.1.1 (enter (parameter x)))
public def Sound (e : Filter (α × ℝ)) (y : ι→ℝ) (L : Layout f l n)
    (bg : Fin (n+1)→((ι → ℂ))→ℂ) (P : Profile n ι) (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) :=
  ∀ᶠ x in e ×ˢ 𝓝 y,Healthy L bg x.1.1 (output g x) P
public def Hol (e : Filter (α × ℝ)) (y : ι→ℝ) (L : Layout f l n)
    (bg : Fin (n+1)→((ι → ℂ))→ℂ) (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) (H : Point n ((ι → ℂ))→ℂ) :=
  ∀ᶠ x in e ×ˢ 𝓝 y,AnalyticAt ℂ (H ∘ L.jointPoint bg x.1.1) (output g x)
lemma Charts.analytic (h : Charts e y L bg P g) (hh : Hol e y L bg g H) :
    ∀ᶠ x in (SProd.sprod e (𝓝 y)),AnalyticAt ℂ (reads L bg g H x.1.1) (enter (parameter x)) := by
  filter_upwards [h,hh] with x hg ha
  exact ha.comp_of_eq (analyticAt_fst.prod hg.analytic) rfl
lemma Sound.agree (h : Sound e y L bg P g) (hg : Charts e y L bg P g) (hh : Hol e y L bg g H)
    (v : ι→ℝ) (j : ℕ) :
    Agreement e y (reads L bg g (repeated L bg P (lift v) H j)) (slot v (reads L bg g H) j) := by
  filter_upwards [h,hg,hh] with x hp hg hh
  exact (hg.slots hp hh v j).symm
lemma Pivot.output (h : Pivot e y v (field L bg g D) c) : ∀ᶠ x in (SProd.sprod e (𝓝 y)),RealProfile.output (inheritState v (field L bg g D) g) x =
    RealProfile.output g (RealProfile.forward v (field L bg g D) x) := by
  filter_upwards [h.fixed] with x hx
  exact Prod.ext rfl (congrArg (g x.1.1) hx)
lemma Sound.step (h : Sound e y L bg P g) (hg : Charts e y L bg P g)
    (hd : Hol e y L bg g D.root) (hf : Pivot e y v (field L bg g D) c) : Sound e y L bg (Profile.step P (lift v) D) (inheritState v (field L bg g D) g) := by
  have hv : ∀ᶠ x in (SProd.sprod e (𝓝 y)),Healthy L bg x.1.1 (output g x) (Profile.step P (lift v) D) := by
    filter_upwards [h,hg,hd,hf.speed.eventually_ne (ofReal_ne_zero.mpr hf.unit)] with x hp hg hd hh
    refine ⟨hp,hd,?_⟩
    have he := hg.partialSlot hp hd v
    rw [GraphTangent.partialRow,Tree.centralBranch_self]
    exact he ▸ hh
  filter_upwards [hf.forward.eventually hv,hf.output] with x hv he
  rwa [he]
lemma Hol.step (h : Hol e y L bg g H) (hf : Pivot e y v (field L bg g D) c) : Hol e y L bg (inheritState v (field L bg g D) g) H := by
  filter_upwards [hf.forward.eventually h,hf.output] with x hv he
  rwa [he]
public structure Section (L : Layout f l n) (B : ℝ) (y : ι→ℝ)
    (bg : Fin (n+1)→((ι → ℂ))→ℂ) (P : Profile n ι) (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) (y' : ι→ℝ)
    : Prop extends Carrier L B y bg P g y' where
  sound : Sound (moving l B) y L bg P g
  retracts : Retracts L bg P g
lemma Section.empty : Section L B y bg .empty starts y :=
  ⟨Carrier.empty,.of_forall fun _ => trivial,Retracts.empty⟩
lemma Section.step [l.NeBot] (h : Section L B y bg P g y')
    (hf : Preparation L B y v (field L bg g D) c g y') (hd : Hol (moving l B) y L bg g D.root) :
    Section L B y bg (Profile.step P (lift v) D) (inheritState v (field L bg g D) g) y' :=
  ⟨h.toCarrier.step hf,h.sound.step h.charts hd (hf.extensions 0).1.pivot,h.retracts.step⟩
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamSturdy
section -- module Hilbert16.Flags.SeamAdvance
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
variable {H : Point n (ι→ℂ)→ℂ}
public structure Advance (L : Layout f l n) (B : ℝ) (y v : ι→ℝ)
    (bg : Fin (n+1)→((ι → ℂ))→ℂ) (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) (D : Tree n ((ι → ℂ)) (n+1)) (c : ℝ) : Prop where
  hol : Hol (moving l B) y L bg g D.root
  value : Measured L B y (field L bg g D) 0 0
  speed : Measured L B y (fun a => partialSlot v (field L bg g D a)) c 0
  unit : c ≠ 0
  reads : ∀ N,Readable L B y v (field L bg g D) N
variable [l.NeBot] (hf : Advance L B y v bg g D c)
include hf
lemma Advance.pivots : Pivot (moving l B) y v (field L bg g D) c ∧ ∀ᶠ x in l,Pivot (fixed x) y v (field L bg g D) c := by
  have hh := (hf.reads 0).both
  have hu := hf.value.both
  have hv := hf.speed.both
  refine ⟨⟨hh.1.regular,Observes.value hu.1,Observes.value hv.1,hf.unit⟩,?_⟩
  filter_upwards [hh.2,hu.2,hv.2] with x hh hu hv
  exact ⟨hh.regular,hu.value,hv.value,hf.unit⟩
lemma Carrier.advance (h : Carrier L B y bg P g y') :
    Carrier L B y bg (Profile.step P (lift v) D) (inheritState v (field L bg g D) g) y' := by
  have hp := hf.pivots
  refine ⟨h.charts.step hp.1,fun N => (h.states N).step hp.1 (hf.reads N).both.1,fun N => ?_⟩
  filter_upwards [h.fixedStates N,hp.2,(hf.reads N).both.2] with a hg hp hs
  exact hg.step hp hs
theorem Section.advance (h : Section L B y bg P g y') :
    Section L B y bg (Profile.step P (lift v) D) (inheritState v (field L bg g D) g) y' :=
  ⟨h.toCarrier.advance hf,h.sound.step h.charts hf.hol hf.pivots.1,h.retracts.step⟩
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamAdvance
section -- module Hilbert16.Flags.SeamSurvey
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
variable {H : Point n (ι→ℂ)→ℂ}
variable {D' : Tree n (ι→ℂ) (n+1)} {b : (ι→ℂ)→ι→ℂ}
  {C : L.Register bg y'} {J : Set (ι→ℂ)}
public def Survey (L : Layout f l n) (B : ℝ) (y : ι→ℝ) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (g : α→(ℂ × (ι → ℂ))→((ι → ℂ)))
    (b : ((ι → ℂ))→((ι → ℂ))) (C : L.Register bg y') (J : Set ((ι → ℂ))) :=
    ∀ (D : Tree n ((ι → ℂ)) (n+1)),C.panel.Fits J D → D.Clean → ∀ (H : α→(ℂ × (ι → ℂ))→ℂ),
      Agreement (moving l B) y (field L bg g D) H →
      ∀ N,∃ d ≥ N,Traces L B y H (D.centerValue ∘ b) d
lemma successive (hp : (Panels.Differentiates (Register.panel C) J (GraphTangent.sense L bg (Profile.motion L bg P (lift v))) (GraphTangent.atTip (Profile.motion L bg P (lift v))) (n+1))) (hD : C.panel.Fits J D) (hc : D.Clean) (j : ℕ) :
    ∃ D' : Tree n ((ι → ℂ)) (n+1),C.panel.Fits J D' ∧ D'.Clean ∧ D'.root=repeated L bg P (lift v) D.root j ∧
      D'.centerValue=(GraphTangent.atTip (Profile.motion L bg P (lift v)))^[j] D.centerValue := by
  induction j with
  | zero => exact ⟨D,hD,hc,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨U,hU,hc,he,hv⟩ := ih
    obtain ⟨V,hV,hr,hi⟩ := hp U hU
    obtain ⟨hv',ht,-⟩ := hi hc
    refine ⟨V,hV,hv',?_,?_⟩
    · simp only [hr,he,repeated,iterate_succ_apply']
    rw [ht,hv,iterate_succ_apply']
variable (h : Section L B y bg P g y') (hr : Survey L B y bg g b C J)
    (hb : AnalyticAt ℂ b (lift y)) (hj : b (lift y)∈J) (hd : C.panel.Fits J D) (hc : D.Clean)
    (hh : Hol (moving l B) y L bg g D.root)
include h hr hb hj hd hc hh
lemma Survey.slots (hp : (Panels.Differentiates (Register.panel C) J (GraphTangent.sense L bg (Profile.motion L bg P (lift v))) (GraphTangent.atTip (Profile.motion L bg P (lift v))) (n+1))) (j N : ℕ) : Measured L B y (slot v (field L bg g D) j)
    (((GraphTangent.atTip (Profile.motion L bg P (lift v)))^[j] D.centerValue) (b (lift y))) N := by
  obtain ⟨U,hU,hu,he,hv⟩ := successive hp hd hc j
  have ha : Agreement (moving l B) y (field L bg g U) (slot v (field L bg g D) j) := by
    change Agreement (moving l B) y (reads L bg g U.root) (slot v (field L bg g D) j)
    rw [he]
    exact h.sound.agree h.charts hh v j
  have ht : AnalyticAt ℂ (U.centerValue ∘ b) (lift y) := by
    rw [Tree.center_array]
    exact (hU.legal.analytic_array _ _ hj).comp hb
  have hk := Traces.measured (hr U hU hu _ ha)
    ((h.charts.analytic hh).mono fun _ ht => slot_analytic ht j) ht N
  rw [hv] at hk
  exact hk
lemma Survey.pivot (hp : (Panels.Differentiates (Register.panel C) J (GraphTangent.sense L bg (Profile.motion L bg P (lift v))) (GraphTangent.atTip (Profile.motion L bg P (lift v))) (n+1))) (hf : RealField (moving l B) y (field L bg g D)) (hu : D.centerValue (b (lift y))=0)
    (hv : ((Profile.motion L bg P (lift v))).partialTip D (b (lift y)) = (c:ℂ)) (hn : c≠0) : Advance L B y v bg g D c := by
  have ha := hr.slots h hb hj hd hc hh hp
  have h₀ : Measured L B y (field L bg g D) (D.centerValue (b (lift y))) 0 := ha 0 0
  have h₁ : Measured L B y (fun a => partialSlot v ((field L bg g D) a)) (((Profile.motion L bg P (lift v))).partialTip D (b (lift y))) 0 := ha 1 0
  exact ⟨hh,hu ▸ h₀,hv ▸ h₁,hn,fun k => ⟨hf,fun j _ => ⟨_,ha j (k-j)⟩⟩⟩
theorem Section.solve [l.NeBot] (hp : (Panels.Differentiates (Register.panel C) J (GraphTangent.sense L bg (Profile.motion L bg P (lift v))) (GraphTangent.atTip (Profile.motion L bg P (lift v))) (n+1))) (hf : RealField (moving l B) y (field L bg g D)) (hu : D.centerValue (b (lift y))=0)
    (hv : ((Profile.motion L bg P (lift v))).partialTip D (b (lift y)) = (c:ℂ)) (hn : c≠0) :
    Section L B y bg (Profile.step P (lift v) D) (inheritState v (field L bg g D) g) y' :=
  h.advance (hr.pivot h hb hj hd hc hh hp hf hu hv hn)
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamSurvey
section -- module Hilbert16.Flags.Variations.CommonFlanks
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
theorem common_fences {s : Set (Point n (ι→ℂ))} (he : s ∈ L.commonRim y bg B i p) :
    ∀ᶠ A in atTop, ∃ S ∈ l,∀ {β : Type} {m : Filter β} {d : ℕ} {C : ℝ}
      (P : L.TargetFamily m B (Y:=ι→ℂ)) {Q : β → Gaussian.Request ι d},
      (∀ᶠ x in m,P.anchor x ∈ S) → P.TargetJets bg Q → Gaussian.Request.Receding Q y C m → 2 ≤ d →
        ∀ᶠ x in P.fence i p A,P.point x ∈ s := by
  let U := allScenes L B y bg
  have hr : ∀ᶠ x in U.rim i p,U.point x ∈ s :=
    he
  filter_upwards [eventually_bind.mp (hr.filter_mono (U.fences i p))] with A hA
  rw [allScenes_fence] at hA
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_inf_iff.mp hA
  obtain ⟨S,hS,hSW⟩ := mem_comap.mp hW
  refine ⟨S,hS,fun {β} {m} {d} {C} P {Q} ha h ht hd => ?_⟩
  obtain ⟨R,hR,hd⟩ := h.cubic ht hd
  have h₀ : P.fence i p A ≤ m := inf_le_left.trans inf_le_left
  filter_upwards [(hR.fence_collect hd i p A).eventually hV,ha.filter_mono h₀] with x hv ha
  have hw : P.capture R x ∈ W := hSW ha
  have hu : P.capture R x ∈ V ∩ W := ⟨hv,hw⟩
  rwa [← hVW] at hu
end Hilbert16.Flags.Layout.TargetFamily
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
variable [l.NeBot] {g : β × ℂ → Point n (ι→ℂ)}
    (hc : L.FreezeContext M y bg) (hp : 2 ≤ U)
include hc hp in
theorem common_flanks {s : Set (Point n (ι→ℂ))} (he : s ∈ L.commonRim y bg B i (U+1)) :
    ∀ᶠ A in atTop, ∃ S ∈ l,∀ {β : Type} {m : Filter β} {p : ℝ} {drift : Option ℝ}
      (T : L.Moving m A B U p drift) {g : β × ℂ → Point n (ι→ℂ)},
        (∀ᶠ x in m,T.a x ∈ S) → T.MasterTrial y bg i g → ∀ᶠ x in T.flank i 0,g x ∈ s := by
  filter_upwards [common_fences he,eventually_ge_atTop M] with A hA hu
  obtain ⟨S,hS,hA⟩ := hA
  refine ⟨S,hS,fun {β} {m} {p} {drift} T {g} ha h => ?_⟩
  obtain ⟨X,_,_,_,hd,hR,hr,he',he,hx⟩ := h.reaches_fence hc hp hu
  have ha' : ∀ᶠ x in T.points 0 (T.zone i),X.anchor x ∈ S := by
    filter_upwards [(T.anchor _ _).eventually ha,he'] with x ha he
    rw [he]
    exact ha
  filter_upwards [(hA X ha' hR hr hd).filter_mono he,hx] with x hx he using he ▸ hx
end Hilbert16.Flags.Layout.Moving
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι H : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
variable {drift : Option ℝ} (T : L.Moving m A B U p drift)
  (S : L.Outward bg y H) (W : Fin (n+1) → β × ℂ → ℂ) (Z : ℕ → β × ℂ → Point n (ι→ℂ))
variable {T S W Z} [l.NeBot] (hc : L.FreezeContext M y bg) (hU : 2 ≤ U)
open Expansion
include hc hU
theorem Outward.common_estimate {D : Tree n ((ι → ℂ)) (i.val+1)} (h : (S.commonJoint B i (U+1)).crosses D) (d : ℝ) :
    ∃ r>d,∀ᶠ A in atTop,∃ V ∈ l,∀ {β : Type} {m : Filter β} {p : ℝ} {drift : Option ℝ}
      (T : L.Moving m A B U p drift) {W : Fin (n+1) → β × ℂ → ℂ} {Z : ℕ → β × ℂ → (Point n (ι → ℂ))},
      (∀ᶠ x in m,T.a x ∈ V) → T.OutwardTest S W Z →
        Expansion.Estimate (T.flank i 0) (re ∘ W i) (Tree.crossingError (Z (i.val+1)) (Z i.val) (W i) D d) r := by
  obtain ⟨r,hr,he⟩ := D.support.right_gap d
  obtain ⟨C,hC⟩ := (Tree.crossing_iff _ _ _).mp h r
  change ∀ᶠ x in S.commonBand B i (U+1),‖Tree.crossingError TracePoint.before TracePoint.after (TracePhase i) D r x‖ ≤
    Real.exp (C-r*(TracePhase i x).re) at hC
  obtain ⟨V,hV,W₀,hW,hVW⟩ := mem_inf_iff.mp hC
  obtain ⟨s,hs,ht⟩ := mem_comap.mp hW
  have hu : ∀ᶠ x in S.pool i,x.before ∈ s → ‖Tree.crossingError TracePoint.before TracePoint.after (TracePhase i) D r x‖ ≤
      Real.exp (C-r*(TracePhase i x).re) := by
    filter_upwards [hV] with x hx hz
    have hw : x ∈ V ∩ W₀ := ⟨hx,ht hz⟩
    rwa [← hVW] at hw
  refine ⟨r,hr,?_⟩
  filter_upwards [Moving.common_flanks hc hU hs] with A hA
  obtain ⟨V,hV,hA⟩ := hA
  refine ⟨V,hV,fun {β} {m} {p} {drift} T {W} {Z} ha hh => ?_⟩
  obtain ⟨e,ht⟩ := hh.samples i
  refine ⟨C,?_⟩
  filter_upwards [hA T ha (hh.trials i),ht.eventually hu,hh.phase i] with x hx hu hz
  specialize hu hx
  simpa only [mem_ofPred_eq,Tree.crossingError,Collars.errorAt,comp_apply,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,
    weight,he,hz,TracePhase] using hu
theorem Outward.common_decay {D : Tree n ((ι → ℂ)) q} {Q : L.Register bg y} {J : Set ((ι → ℂ))}
    (h : (S.testing Q).panel.Fits J D) (hq : q ≤ n+1) (B : ℝ) :
    ∀ᶠ A in atTop,∃ V ∈ l,∀ {β : Type} {m : Filter β} {p : ℝ} {drift : Option ℝ}
      (T : L.Moving m A B U p drift) {W : Fin (n+1) → β × ℂ → ℂ} {Z : ℕ → β × ℂ → (Point n (ι → ℂ))},
      (∀ᶠ x in m,T.a x ∈ V) → T.OutwardTest S W Z → T.EdgeDecay W Z 0 D hq := by
  induction q with
  | zero => exact .of_forall fun _ => ⟨univ,univ_mem,fun {_} {_} {_} {_} _ {_} {_} _ _ => trivial⟩
  | succ q ih =>
    obtain ⟨r,hr,h₁⟩ := Outward.common_estimate (i:=top hq) hc hU (h.checked.2.1 _ (S.registered_common Q B (top hq) (hU.trans (lt_add_one U).le))) 0
    filter_upwards [h₁,ih (h.next 0) ((Nat.le_succ _).trans hq)] with A ha hb
    obtain ⟨V,hV,ha⟩ := ha
    obtain ⟨N,hN,hb⟩ := hb
    exact ⟨V ∩ N,inter_mem hV hN,fun {_} {_} {_} {_} T {_} {_} ht hh => ⟨⟨r,hr,ha T (ht.mono fun _ hv => hv.1) hh⟩,
      hb T (ht.mono fun _ hv => hv.2) hh⟩⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.CommonFlanks
section -- module Hilbert16.Flags.SeamVoyage
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
open Layout.Deck Metric
variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : β→ℝ}
    {ha : Tendsto a m l} {T : L.Roaming m A R₀ U q 0}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y')} {E' : Set (TestPath.FixedSet L bg y')}
public structure Voyage (D₀ : L.Deck m ι) (x : β × ℂ→Point n ((ι → ℂ))) (ht : D₀.Data bg y' M A B₀ p r N)
    (T : L.Roaming m A R₀ U q 0) (ε : ℝ)
    (S : Set (Deck.SampleSet L bg y')) (E' : Set (TestPath.FixedSet L bg y')) : Prop where
  small : ε∈Ioc (0:ℝ) (1/5)
  back : R₀ ≤ B₀
  low : 2 ≤ U
  room : U < p
  site : D₀.At bg ε T
  bounds : D₀.Bounds bg y' A B₀ p U ε r
  charges : D₀.Charges bg A B₀ p ε
  sample : ht.packet x ∈ S
  paths : ∀ᶠ a in m,∃ f : OnPath (D:=D₀) (T:=T) (ε:=ε) (bg:=bg) (y:=y') x a,f.packet ht low x ∈ E'
variable [m.NeBot]
    {ht : (restored P L bg a ha r k (state g a φ) φ).Data bg y' M A B₀ p r N}
    (h : Voyage (restored P L bg a ha r k (state g a φ) φ) (base L bg a φ b) ht T ε S E')
include h
lemma Voyage.outward : T.OutwardTest (Outward.mixed S E') (phase (restored P L bg a ha r k (state g a φ) φ) bg ε) (route (restored P L bg a ha r k (state g a φ) φ) bg ε (base L bg a φ b)) :=
  h.bounds.outward h.site h.back ht h.room h.charges (base L bg a φ b) h.sample
lemma Voyage.side : T.SidePhase (phase (restored P L bg a ha r k (state g a φ) φ) bg ε) := (h.bounds.phases h.site h.back ht h.room h.charges).2.1
lemma Voyage.traversal (hf : ((Outward.single S E')).panel.Fits J D) (hv : Pilot m B₀ y φ)
    (hb : AnalyticAt ℂ b (lift y)) (hj : b ⁻¹' J ∈ 𝓝 (lift y)) : T.Traversal (phase (restored P L bg a ha r k (state g a φ) φ) bg ε) (route (restored P L bg a ha r k (state g a φ) φ) bg ε (base L bg a φ b)) J D :=
  h.bounds.single_traverse h.site h.back ht h.room h.low h.charges (base L bg a φ b) h.sample h.paths
    (hv.endpoints hb h.site h.back hj) (zero_agrees h.site) hf
omit [l.NeBot] [m.NeBot] in
lemma Voyage.trace (hv : Pilot m B₀ y φ) (hg : Carrier L B₀ y bg P g y')
    (hB : ∀ᶠ x in m,-B ≤ u x) (hs : ∀ᶠ x in m,T.stage (2*D.trimCost+1) x ≤ u x)
    (he : Agreement (moving l B) y (field L bg g D) H) :
    Trace T (route (restored P L bg a ha r k (state g a φ) φ) bg ε (base L bg a φ b)) D H (D.centerValue ∘ b) a φ u := by
  have hu : ∀ᶠ x in m,-B₀ ≤ u x := hs.mono fun x hx =>
    ((neg_le_neg h.back).trans_lt (T.back _ x)).le.trans hx
  have ht' := restored_trace (b:=b) (D:=D) h.site ht.rows hv.seam (hg.seam ha hv.seam) hu hs
    (H:=(field L bg g D)) (.of_forall fun _ => .rfl)
  have hm : Tendsto (fun x => (x,(u x:ℂ))) m (late m B₀) :=
    late.arrives tendsto_id hu tendsto_const_nhds
  have hh : Curves m u φ y 0 :=
    ⟨hm.eventually hv.seam.regular,hv.seam.limit.comp hm,fun j hj hu => (by omega)⟩
  have hj := hh.reaches (ha.prodMk (tendsto_principal.mpr hB))
  refine ⟨ht'.reaches,ht'.terminal,?_⟩
  filter_upwards [ht'.reads,hh.regular,hj.eventually he,hh.enter (a:=a)] with x hf hφ he hs
  rw [hs] at he
  have hγ : ContinuousAt (arc (φ x)) (u x:ℂ) := continuousAt_id.prodMk hφ.1.continuousAt
  exact hf.trans (hγ.tendsto.eventually he)
omit h in
lemma clean_cleared (hc : D.Clean) (hv : D.Legal J) : D.Cleared J 0 :=
  (hc.first_zero hv).choose_spec.cleared
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamVoyage
section -- module Hilbert16.Flags.SeamRegister
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
open Layout.Deck Metric
variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : β→ℝ}
    {ha : Tendsto a m l} {T : L.Roaming m A R₀ U q 0}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y')} {E' : Set (TestPath.FixedSet L bg y')}
variable {s : ℝ} {i : Fin (n+1)}
public structure Access (D₀ : L.Deck m ι) (x : β × ℂ→Point n ((ι → ℂ))) (ht : D₀.Data bg y' M A B₀ p r N)
    (R₀ U q : ℝ) (hU : 2 ≤ U)
    (S : Set (Deck.SampleSet L bg y')) (E' : Set (TestPath.FixedSet L bg y')) : Prop where
  sample : ht.packet x ∈ S
  paths : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ T : L.Roaming m A R₀ U q 0,
    D₀.At bg ε T → D₀.Bounds bg y' A B₀ p U ε r → D₀.Charges bg A B₀ p ε →
    ∀ᶠ a in m,∀ f : OnPath (D:=D₀) (T:=T) (ε:=ε) (bg:=bg) (y:=y') x a, f.packet ht hU x ∈ E'
theorem Access.held_voyage [m.NeBot] {hU : 2 ≤ U}
    {ht : ((restored P L bg a ha r k (state g a φ) φ)).Data bg y' M A B₀ p r N}
    (h : Access (restored P L bg a ha r k (state g a φ) φ) (base L bg a φ b) ht R₀ U q hU S E')
    (hr : R₀+2 ≤ B₀) (hq : 2 ≤ q) (hu : q < U) (hp : U < p)
    (hv : ∀ᶠ x in m,RayJets y' (state g a φ x) (r+2)) (hs : -R₀ < s) :
    ∃ ε,∃ T : L.Roaming m A R₀ U q 0,T.d=(fun _ => s) ∧ ((restored P L bg a ha r k (state g a φ) φ)).Held bg A B₀ p ε r ∧ Voyage (restored P L bg a ha r k (state g a φ) φ) (base L bg a φ b) ht T ε S E' := by
  have ht' := ht.transport hp hr hq hu (fun _ => s) (fun _ => hs)
  obtain ⟨ε,he,hf,hh,T,hm,hd,h₀,h₁,h₂,_⟩ :=
    ((TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)).and (h.paths.and (ht.holds.and ht'))).exists
  have hR : R₀≤B₀ := by linarith
  have hk : 0<r := by have := ht.reserve;omega
  have hA' : ((restored P L bg a ha r k (state g a φ) φ)).Reaches bg y' r := Deck.reaches hk ht.analytic rfl hv
  have h₃ := h₁.profiles h₀ hR ht hp h₂ (base L bg a φ b) hh hA'
  refine ⟨ε,T,hd,hh,he,hR,hU,hp,h₀,h₁,h₂,h.sample,?_⟩
  filter_upwards [h₃,hf T h₀ h₁ h₂] with x hx hf
  exact ⟨hx,hf hx⟩
theorem Access.voyage [m.NeBot] {hU : 2 ≤ U}
    {ht : ((restored P L bg a ha r k (state g a φ) φ)).Data bg y' M A B₀ p r N}
    (h : Access (restored P L bg a ha r k (state g a φ) φ) (base L bg a φ b) ht R₀ U q hU S E')
    (hr : R₀+2 ≤ B₀) (hq : 2 ≤ q) (hu : q < U) (hp : U < p)
    (hv : ∀ᶠ x in m,RayJets y' (state g a φ x) (r+2)) (hs : -R₀ < s) :
    ∃ ε,∃ T : L.Roaming m A R₀ U q 0,T.d=(fun _ => s) ∧ Voyage (restored P L bg a ha r k (state g a φ) φ) (base L bg a φ b) ht T ε S E' := by
  obtain ⟨ε,T,hd,_,ht⟩ := h.held_voyage hr hq hu hp hv hs
  exact ⟨ε,T,hd,ht⟩
public def Accepts (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (P : Profile n ι)
    (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) (b : ((ι → ℂ))→((ι → ℂ))) (y y' : ι→ℝ)
    (S : Set (Deck.SampleSet L bg y')) (E' : Set (TestPath.FixedSet L bg y'))
    (M A B₀ p R₀ U q : ℝ) (r k N : ℕ) (hU : 2 ≤ U) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {a : β→α} (ha : Tendsto a m l) {φ : β→ℂ→((ι → ℂ))},
    (∀ B,Pilot m B y φ) →
    let H := restored P L bg a ha r k (state g a φ) φ
    ∃ ht : H.Data bg y' M A B₀ p r N,Access H (base L bg a φ b) ht R₀ U q hU S E'
public def Stability (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (P : Profile n ι)
    (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) (b : ((ι → ℂ))→((ι → ℂ))) (y y' : ι→ℝ)
    (S : Set (Deck.SampleSet L bg y')) (E' : Set (TestPath.FixedSet L bg y'))
    (M A B₀ p R₀ U q : ℝ) (r k N : ℕ) (hU : 2 ≤ U) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {a : β→α} (ha : Tendsto a m l) {φ : β→ℂ→((ι → ℂ))},
    (∀ B,Pilot m B y φ) →
    let H := restored P L bg a ha r k (state g a φ) φ
    ∀ ht : H.Data bg y' M A B₀ p r N,Access H (base L bg a φ b) ht R₀ U q hU S E'
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamRegister
section -- module Hilbert16.Flags.Intrinsic.RawRegister
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ) (P : Profile n ι)
variable (g : α → ℂ × (ι→ℂ) → ι→ℂ) (b : (ι→ℂ) → (ι→ℂ)) (d k : ℕ)
public def inputRow (a : α) (φ : ℂ → ((ι → ℂ))) (i : Fin (n+1)) (z : ℂ) : (Point n (ι → ℂ)) :=
  L.jointPoint bg a (z,P.rayRow L bg i a (predictFrom k (g a ∘ arc φ) φ) z)
public def Generates (F : SampleSet L bg y) :=
  ∃ φ : F.β → ℂ → ((ι → ℂ)),F.m.NeBot ∧ (∀ B,Pilot F.m B y φ) ∧
    F.D = restored P L bg F.D.a F.D.far F.d k (state g F.D.a φ) φ ∧ F.base = base L bg F.D.a φ b
public def GeneratesRay (F : TestPath.FixedSet L bg y) :=
  F.Reflects ∧ F.Linked ∧ ∃ φ : ℂ → ((ι → ℂ)),Tendsto φ onward (𝓝 (lift y)) ∧ RayJets y φ (k+2) ∧
    F.X 0 = (fun z => L.jointPoint bg F.a (z,b (φ z))) ∧
    F.T.moving.ForwardLanding bg y P F.a k (fun _ => g F.a ∘ arc φ) (fun _ => φ) ∧
    F.T.moving.ProfileTest bg y F.phases F.inputs (fun i => inputRow L bg P g k F.a φ i ∘ Prod.snd)
public def rawGate : L.GateRegister bg y :=
  ⟨fun k => {F | Generates L bg y P g b k F},fun _ k => {F | GeneratesRay L bg y P g b k F}⟩
variable {L bg y P g b d k} {M A B p U q ε R₀ : ℝ} {a : β→α} {ha : Tendsto a m l}
  {φ : β→ℂ→ι→ℂ} {F : SampleSet L bg y} {E : TestPath.FixedSet L bg y} {N : ℕ}
variable [l.NeBot] [m.NeBot] (ht : (restored P L bg a ha d k (state g a φ) φ).Data bg y M A B p d N)
omit [l.NeBot] in
lemma generates_sample (hf : ∀ B,Pilot m B y φ) : ht.packet (base L bg a φ b) ∈ ((rawGate L bg y P g b)).moving k :=
  ⟨φ,(inferInstance : m.NeBot),hf,rfl,rfl⟩
variable {T : L.Roaming m A R₀ U q 0} (hU : 2 ≤ U) (hs : (restored P L bg a ha d k (state g a φ) φ).At bg ε T)
  (hw : (restored P L bg a ha d k (state g a φ) φ).Bounds bg y A B p U ε d) (hR : R₀ ≤ B)
  (hb : AnalyticAt ℂ b (lift y)) (hc : b (lift y)=lift y)
  (hr : ∀ᶠ z in 𝓝 (lift y),b (star z)=star (b z))
variable (hg : Carrier L B y bg P g y) (hu : U < p)
include hs hw hR hb hc hr hg hu
theorem generates_rays (hh : ((restored P L bg a ha d k (state g a φ) φ)).Held bg A B p ε d) (hk : d ≤ k) (hf : Pilot m B y φ) :
    ∀ᶠ x in m,∀ f : OnPath (D:=(restored P L bg a ha d k (state g a φ) φ)) (T:=T) (ε:=ε) (bg:=bg) (y:=y) (base L bg a φ b) x,
      f.packet ht hU (base L bg a φ b) ∈ ((rawGate L bg y P g b)).fixed d k := by
  have hz : ∀ᶠ z in 𝓝 (b (lift y)),∀ j,L.dep j → bg j (star z) = star (bg j z) := hc.symm ▸ ht.symmetry
  have he := hw.reflect_packets hs hR ht hU (base L bg a φ b) (hf.end_mirror hb hr hz)
  have hj := hg.fromPilot hf ha
  have hv := hh.forward_rays hs hR ht hw hu hU rfl hj.1 hk (hj.2 (k+2))
  filter_upwards [hv,hw.linked_packets hs hR ht hU (base L bg a φ b),he,seam_anchors hs,hf.returns,hf.rays (k+2)] with x hv hl hm ha hp hj f
  refine ⟨hm f,hl f,φ x,hp,hj,?_,?_,?_⟩
  · change _ = fun z => L.jointPoint bg (T.a x) (z,b (φ x z))
    rw [ha];rfl
  · have e : (T.D x).moving.ForwardLanding bg y P (a x) k (fun _ => g (a x) ∘ arc (φ x)) (fun _ => φ x) := hv
    rw [← ha] at e
    exact e
  change (T.D x).moving.ProfileTest bg y _ _ (fun i => inputRow L bg P g k (T.a x) (φ x) i ∘ Prod.snd)
  rw [congrArg (inputRow L bg P g k) ha];exact f
omit hs hw [m.NeBot] in
theorem rawGate_stability (hk : d ≤ k) (t : PanelGate l) (hs : t.Enables A B p d k) (hf : t.Enables A R₀ U d k) :
    Stability L bg P g b y y (((rawGate L bg y P g b)).samples t) (((rawGate L bg y P g b)).individuals t) M A B p R₀ U q d k N hU := by
  intro β m hm a ha φ hφ D' ht
  refine ⟨⟨k,generates_sample ht hφ,hs⟩,ht.holds.mono fun _ hh T hz hv _ => ?_⟩
  filter_upwards [generates_rays ht hU hz hv hR hb hc hr hg hu hh hk (hφ B),
    seam_anchors hz,ha.eventually (t.large A R₀ U)] with x hg hz hx f
  refine ⟨d,k,hg f,hf,?_⟩
  change T.a x ∈ t.anchors A R₀ U
  rwa [hz]
omit hs hw [m.NeBot] in
theorem rawGate_stable (t : PanelGate l) :
    ∀ᶠ A in atTop,∀ᶠ d in atTop,∀ᶠ k in atTop,
    Stability L bg P g b y y (((rawGate L bg y P g b)).samples t) (((rawGate L bg y P g b)).individuals t) M A B p R₀ U q d k N hU := by
  filter_upwards [t.enables_late B p,t.enables_late R₀ U] with A hA hR'
  filter_upwards [hA,hR'] with d hA hR'
  filter_upwards [hA,hR',eventually_ge_atTop d] with k hA hR' hk
  exact rawGate_stability hU hR hb hc hr hg hu hk t hA hR'
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.Intrinsic.RawRegister
section -- module Hilbert16.Flags.RequestFilter
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Gaussian.Request
open Complexify
variable {ι β : Type} [Fintype ι] {d : ℕ} {y : ι→ℝ} {Q : β→Request ι d} {C : ℝ} {m : Filter β}
public def requests (y : ι→ℝ) (d : ℕ) (C : ℝ) : Filter (Request ι d) :=
  comap center (𝓝 y) ⊓ comap jets (𝓝 0) ⊓ comap (im ∘ place) (𝓝 0) ⊓ 𝓟 {q | q.close C}
lemma tendsto_requests : Tendsto Q m (requests y d C) ↔ Receding Q y C m := by
  unfold requests
  constructor
  · intro h
    exact ⟨tendsto_comap_iff.mp (h.mono_right ((inf_le_left.trans inf_le_left).trans inf_le_left)),
      tendsto_comap_iff.mp (h.mono_right ((inf_le_left.trans inf_le_left).trans inf_le_right)),
      (show Tendsto ((im ∘ place) ∘ Q) m (𝓝 0) from tendsto_comap_iff.mp (h.mono_right (inf_le_left.trans inf_le_right))),
      tendsto_principal.mp (h.mono_right inf_le_right)⟩
  intro h
  exact le_inf (le_inf (le_inf (tendsto_comap_iff.mpr h.value) (tendsto_comap_iff.mpr h.jets))
    (tendsto_comap_iff.mpr h.height)) (tendsto_principal.mpr h.accurate)
lemma Receding.requests (h : Receding Q y C m) : Tendsto Q m (Request.requests y d C) :=
  tendsto_requests.mpr h
lemma requests.receding (y : ι→ℝ) (d : ℕ) (C : ℝ) : Receding id y C (requests y d C) :=
  tendsto_requests.mp tendsto_id
public instance requests.neBot (y : ι→ℝ) (d : ℕ) (C : ℝ) : (requests y d C).NeBot := by
  let q : Request ι d := ⟨0,lift y,y,0⟩
  have ht : q.taylor=q.target := by
    ext i
    simp [q,taylor,Complexify.lift]
  have h : Receding (fun _ : Unit => q) y C (pure ()) :=
    ⟨tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds,.of_forall fun _ => by rw [close,ht];simp [q]⟩
  exact h.requests.neBot
end Hilbert16.Flags.Gaussian.Request
end
end -- module Hilbert16.Flags.RequestFilter
section -- module Hilbert16.Flags.SeamFibre
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
open Layout.Deck Metric
variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : β→ℝ}
    {ha : Tendsto a m l} {T : L.Roaming (l ×ˢ m) A R₀ U q 0}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y')} {E' : Set (TestPath.FixedSet L bg y')}
variable {s : ℝ} {i : Fin (n+1)}
variable {u' : ℝ} {U₁ : ι→ℂ}
variable [m.NeBot]
    {ht : (restored P L bg (Prod.fst : α × β→α) (tendsto_fst : Tendsto Prod.fst (l ×ˢ m) l)
      r k (state g Prod.fst (φ ∘ Prod.snd)) (φ ∘ Prod.snd)).Data bg y' M A B₀ p r N}
public structure FamilyVoyage (D₀ : L.Deck (l ×ˢ m) ι) (x : (α × β) × ℂ→Point n ((ι → ℂ))) (ht : D₀.Data bg y' M A B₀ p r N)
    (T : L.Roaming (l ×ˢ m) A R₀ U q 0) (ε : ℝ)
    (S : Set (Deck.SampleSet L bg y')) (E' : Set (TestPath.FixedSet L bg y')) : Prop
    extends Voyage D₀ x ht T ε S E' where
  first : D₀.a=Prod.fst
  held : D₀.Held bg A B₀ p ε r
  batches : D₀.Batches bg y' r
omit [m.NeBot] in
lemma Carrier.batches (h : Carrier L B y bg P g y') (hr : 0 < r)
    (hs : SeamJets m B y φ) (hc : L.FreezeContext M y' bg) : ((restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) ((φ ∘ ((Prod.snd : α × β→β))))) ((φ ∘ ((Prod.snd : α × β→β)))))).Batches bg y' r := by
  refine Deck.batches hr hc.analytic rfl ?_
  filter_upwards [h.fixedStates (r+2)] with a ha
  exact (Batch.of_seam hs (r+2)).state ha
lemma FamilyVoyage.fibres (h : FamilyVoyage (restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) ((φ ∘ ((Prod.snd : α × β→β))))) ((φ ∘ ((Prod.snd : α × β→β))))) (base L bg ((Prod.fst : α × β→α)) ((φ ∘ ((Prod.snd : α × β→β)))) b) ht T ε S E') :
    ∀ᶠ a in l, OnFibre (D:=(restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) ((φ ∘ ((Prod.snd : α × β→β))))) ((φ ∘ ((Prod.snd : α × β→β)))))) (T:=T) (ε:=ε) (bg:=bg) (y:=y') (base L bg ((Prod.fst : α × β→α)) ((φ ∘ ((Prod.snd : α × β→β)))) b) a :=
  h.bounds.fibres h.site h.back ht h.room h.charges (base L bg ((Prod.fst : α × β→α)) ((φ ∘ ((Prod.snd : α × β→β)))) b) h.held h.batches h.first
omit [l.NeBot] [m.NeBot] in
lemma FamilyVoyage.same (h : FamilyVoyage (restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) ((φ ∘ ((Prod.snd : α × β→β))))) ((φ ∘ ((Prod.snd : α × β→β))))) (base L bg ((Prod.fst : α × β→α)) ((φ ∘ ((Prod.snd : α × β→β)))) b) ht T ε S E') :
    ∀ᶠ a in l, ∀ᶠ x in m ×ˢ (atTop : Filter ℝ),(T.fibre a).a x = a :=
  Moving.outer (seam_anchors h.site)
lemma Access.family {hU : 2 ≤ U} (h : Access (restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) ((φ ∘ ((Prod.snd : α × β→β))))) ((φ ∘ ((Prod.snd : α × β→β))))) (base L bg ((Prod.fst : α × β→α)) ((φ ∘ ((Prod.snd : α × β→β)))) b) ht R₀ U q hU S E')
    (hg : Carrier L B₀ y bg P g y') (hv : Pilot m B₀ y φ)
    (hr : R₀+2 ≤ B₀) (hq : 2 ≤ q) (hu : q < U) (hp : U < p) (hs : -R₀ < s) :
    ∃ ε,∃ T : L.Roaming (SProd.sprod l m) A R₀ U q 0,T.d=(fun _ => s) ∧ FamilyVoyage (restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) ((φ ∘ ((Prod.snd : α × β→β))))) ((φ ∘ ((Prod.snd : α × β→β))))) (base L bg ((Prod.fst : α × β→α)) ((φ ∘ ((Prod.snd : α × β→β)))) b) ht T ε S E' := by
  have hv' := hg.rays ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) (tendsto_snd.eventually (hv.rays (r+2)))
  obtain ⟨ε,T,hd,he,hv'⟩ := h.held_voyage hr hq hu hp hv' hs
  exact ⟨ε,T,hd,hv',rfl,he,hg.batches (by have := ht.reserve;omega) hv.seam ht.context⟩
lemma Accepts.family {hU : 2 ≤ U} (h : (Accepts L bg P g b y y' S E') M A B₀ p R₀ U q r k N hU)
    (hg : Carrier L B₀ y bg P g y') (hv : Gaussian.Request.Receding Q y C m) (hφ : φ=((fun x => Gaussian.Request.path (Q x) y 1 0)))
    (hr : R₀+2 ≤ B₀) (hq : 2 ≤ q) (hu : q < U) (hp : U < p) (hs : -R₀ < s) :
    ∃ ht : ((restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) ((φ ∘ ((Prod.snd : α × β→β))))) ((φ ∘ ((Prod.snd : α × β→β)))))).Data bg y' M A B₀ p r N,∃ ε,∃ T : L.Roaming (SProd.sprod l m) A R₀ U q 0,
      T.d=(fun _ => s) ∧ FamilyVoyage (restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) ((φ ∘ ((Prod.snd : α × β→β))))) ((φ ∘ ((Prod.snd : α × β→β))))) (base L bg ((Prod.fst : α × β→α)) ((φ ∘ ((Prod.snd : α × β→β)))) b) ht T ε S E' := by
  subst φ
  have hs' : Gaussian.Request.Receding (Q ∘ ((Prod.snd : α × β→β))) y C (SProd.sprod l m) :=
    Gaussian.Request.tendsto_requests.mp (hv.requests.comp tendsto_snd)
  obtain ⟨ht,h⟩ := h ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) (fun _ => Pilot.gaussian hs')
  exact ⟨ht,Access.family (φ:=((fun x => Gaussian.Request.path (Q x) y 1 0))) h hg (Pilot.gaussian hv) hr hq hu hp hs⟩
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamFibre
section -- module Hilbert16.Flags.Intrinsic.RawTriple
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ) (P : Profile n ι)
variable (g : α → ℂ × (ι→ℂ) → ι→ℂ) (b : (ι→ℂ) → (ι→ℂ)) (d k : ℕ)
variable [l.NeBot]
public def GeneratesBatch (F : L.RaySet bg y) :=
  F.Reflects ∧ F.Linked ∧
  (∃ φ : F.β → ℂ → ((ι → ℂ)),Tendsto (uncurry φ) (F.T.points 0 (F.T.zone 0)) (𝓝 (lift y)) ∧
    F.X 0 = base L bg (fun _ => F.a) φ b ∧
    F.input = (fun i x => inputRow L bg P g k F.a (φ x.1) i x.2) ∧
    F.T.ForwardLanding bg y P F.a k (state g (fun _ => F.a) φ) φ) ∧
  (∀ t : PanelGate l,t.Enables F.A F.B F.U d k → F.a ∈ t.anchors F.A F.B F.U →
    ∀ J : Set ((ι → ℂ)),(∃ K ⊆ J,F.T.Endpoints F.X K) → F.T.TravelsIndividually F.W F.X (((rawGate L bg y P g b)).register t).panel J)
public def rawTriple : L.GateTriple bg y :=
  ⟨(rawGate L bg y P g b),fun d k => {F | GeneratesBatch L bg y P g b d k F}⟩
variable {L bg y P g b d k} {M A B p U q ε R₀ : ℝ} {φ : β→ℂ→ι→ℂ}
  {N : ℕ} {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
variable [m.NeBot] {T : L.Roaming (l ×ˢ m) A R₀ U q 0}
  {ht : (restored P L bg (Prod.fst : α × β→α) (tendsto_fst : Tendsto Prod.fst (l ×ˢ m) l)
    d k (state g Prod.fst (φ ∘ Prod.snd)) (φ ∘ Prod.snd)).Data bg y M A B p d N}
  (hb : AnalyticAt ℂ b (lift y)) (hc : b (lift y)=lift y)
  (hr : ∀ᶠ z in 𝓝 (lift y),b (star z)=star (b z))
  (hg : Carrier L B y bg P g y) (hk : d ≤ k) (hf : Pilot m B y φ)
  (hh : Pilot (l ×ˢ m) B y (φ ∘ Prod.snd))
include hb hc hr hg hk hf hh
theorem generates_fibres (h : FamilyVoyage (restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) d k (state g ((Prod.fst : α × β→α)) ((φ ∘ (Prod.snd : α × β→β)))) ((φ ∘ (Prod.snd : α × β→β)))) (base L bg ((Prod.fst : α × β→α)) ((φ ∘ (Prod.snd : α × β→β))) b) ht T ε S E) :
    ∀ᶠ a in l,∀ u : OnFibre (D:=(restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) d k (state g ((Prod.fst : α × β→α)) ((φ ∘ (Prod.snd : α × β→β)))) ((φ ∘ (Prod.snd : α × β→β))))) (T:=T) (ε:=ε) (bg:=bg) (y:=y) (base L bg ((Prod.fst : α × β→α)) ((φ ∘ (Prod.snd : α × β→β))) b) a,
      ∀ ha,u.packet ht h.low (base L bg ((Prod.fst : α × β→α)) ((φ ∘ (Prod.snd : α × β→β))) b) ha ∈ ((rawTriple L bg y P g b)).rays d k := by
  have hz : ∀ᶠ z in 𝓝 (b (lift y)),∀ j,L.dep j → bg j (star z) = star (bg j z) := hc.symm ▸ ht.symmetry
  have hm := h.bounds.reflect_fibres h.site h.back ht h.low (base L bg ((Prod.fst : α × β→α)) ((φ ∘ (Prod.snd : α × β→β))) b) (hh.end_mirror hb hr hz)
  have hj := (hg.fromPilot hh ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l))).1
  have hv := h.held.forward_fibres h.site h.back ht h.bounds h.room h.low rfl rfl hj hk
    ((hg.fixedStates (k+2)).mono fun _ hs => (Batch.of_seam hf.seam (k+2)).state hs)
  have hF := generates_rays ht h.low h.site h.bounds h.back hb hc hr hg h.room h.held hk hh
  filter_upwards [hv,h.bounds.linked_fibres h.site h.back ht h.low (base L bg ((Prod.fst : α × β→α)) ((φ ∘ (Prod.snd : α × β→β))) b),hm,Moving.outer (h.paths.and hF)] with a hv hl hm he u ha
  let W := T.fibre a
  have π : Tendsto (fun x : (β × ℝ) × ℂ => (x.1.1,x.2)) (W.points 0 (W.zone 0)) (late m B) :=
    late.arrives (tendsto_fst.comp (W.anchor _ _))
      ((onward.real.comp (T.fibre_onward a 0)).eventually_ge_atTop (-B))
      (onward.height.comp (T.fibre_onward a 0))
  refine ⟨hm u ha,hl u ha,⟨fun x => φ x.1,hf.limit.comp π,rfl,rfl,hv⟩,?_⟩
  intro t hA hx J hJ
  apply OnFibre.individuals (S:=((rawGate L bg y P g b)).samples t) (E':=((rawGate L bg y P g b)).individuals t) ht h.low (base L bg ((Prod.fst : α × β→α)) ((φ ∘ (Prod.snd : α × β→β))) b) u _ hJ
  filter_upwards [he,ha] with x hx' ha
  obtain ⟨⟨w,_⟩,hw⟩ := hx'
  refine ⟨w,d,k,hw w,hA,?_⟩
  change (T.fibre a).a x ∈ t.anchors A R₀ U
  rwa [ha]
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.Intrinsic.RawTriple
section -- module Hilbert16.Flags.Intrinsic.RawArrival
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {r : Option ℝ} (T : L.Moving m A B U p r)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ) (P : Profile n ι) (a : α)
  (b : (ι→ℂ) → (ι→ℂ)) (Z : ℕ → β × ℂ → Point n (ι→ℂ)) (k : ℕ)
public structure Arrival where
  target : L.TargetFamily (T.points 0 (T.zone 0)) B (Y:=ι→ℂ)
  pilot : β × ℂ → ((ι→ℂ))
  arc : β × ℂ → ℂ → ((ι→ℂ))
  forward : Tendsto (Complex.re ∘ target.place) (T.points 0 (T.zone 0)) atTop
  anchor : target.anchor = fun _ => a
  place : target.place=Prod.snd
  near : Tendsto pilot (T.points 0 (T.zone 0)) (𝓝 (lift y))
  offset : ∀ᶠ x in (T.points 0 (T.zone 0)),target.ord x - pilot x ∈ P.offsets
  landing : P.Landing bg y target arc k
  bottom : Z 0 = fun x => L.jointPoint bg a (x.2,b (pilot x))
  read : ∀ i : Fin (n+1),T.AgreesAt i (Z (i.val+1)) (P.regained bg target i)
  active : ∀ i δ,δ ∈ Ioc (0:ℝ) 1 → ∀ η,δ < η → T.points 0 (T.active i δ) ≤ target.part A (U+1) i η
variable {T bg y P a b Z k} {g : α→ℂ×(ι→ℂ)→ι→ℂ} {φ : β→ℂ→ι→ℂ}
lemma Arrival.make (h : T.ForwardLanding bg y P a k (state g (fun _ => a) φ) φ)
    (he : Tendsto (uncurry φ) (T.points 0 (T.zone 0)) (𝓝 (lift y))) (hw : Z 0 = base L bg (fun _ => a) φ b)
    (hr : ∀ i : Fin (n+1),T.AgreesAt i (Z (i.val+1)) (fun x => inputRow L bg P g k a (φ x.1) i x.2)) :
    Nonempty (Arrival T bg y P a b Z k) := by
  obtain ⟨hu,X,ha,hp,ho,_,hl,hv,hx⟩ := h
  refine ⟨X,uncurry φ,_,by rwa [hp],ha,hp,he,?_,hl,hw,?_,hx⟩
  · rw [ho];exact hv.mono fun _ h => h.self_of_nhds
  intro i
  have hi : P.regained bg X i = fun x => inputRow L bg P g k a (φ x.1) i x.2 := by
    funext x
    rw [Profile.regained,Profile.proposed,ha,hp,ho]
    rfl
  rw [hi];exact hr i
lemma GeneratesRay.arrives {F : TestPath.FixedSet L bg y} (h : GeneratesRay L bg y P g b k F) :
    Nonempty (Arrival F.T.moving bg y P F.a b F.inputs k) := by
  obtain ⟨_,_,φ,hφ,_,hb,hf,ht⟩ := h
  exact Arrival.make (φ:=fun _ => φ) (g:=g) hf (hφ.comp (onward.arrives F.T 0))
    (congrArg (fun f => f ∘ Prod.snd) hb) ht.read
lemma GeneratesBatch.arrives [l.NeBot] {F : L.RaySet bg y} {d : ℕ} (h : GeneratesBatch L bg y P g b d k F) (v : ℕ) :
    Nonempty (Arrival (F.T.delay v) bg y P F.a b F.X k) := by
  obtain ⟨φ,hφ,hb,he,hf⟩ := h.2.2.1
  have ht := F.tests.delay v
  rw [he] at ht
  exact Arrival.make (hf.delay v) (hφ.mono_left (F.T.delay_le v _ _)) hb ht.read
variable [m.NeBot] (h : Arrival T bg y P a b Z k)
include h
lemma Arrival.overlap (i : Fin (n+1)) (η : ℝ) (hη : 0<η) :
    T.flank i 0 ≤ h.target.part A (U+1) i η ⊓ h.target.part A (U+1) (prev i) η := by
  let δ := min 1 (η/2)
  have hd : δ ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos (half_pos hη),min_le_left ..⟩
  have he : δ<η := (min_le_right ..).trans_lt (half_lt_self hη)
  exact le_inf ((T.flank_active i 0 hd).trans (h.active _ _ hd _ he))
    ((T.flank_child_active i 0 hd).trans (h.active _ _ hd _ he))
lemma Arrival.zero_slot : ∀ᶠ x in T.flank 0 0,(Z 0 x).1 0=(Z 1 x).1 0 := by
  rw [h.bottom]
  filter_upwards [(h.read 0).joint (.inl rfl) (.inr rfl)] with x hx
  change Z 1 x=_ at hx
  rw [hx,Profile.regained,h.anchor,h.place]
  simp only [Layout.jointPoint,L.jointPath_free L.zero_free (fun _ _ => 0),comp_apply]
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.Intrinsic.RawArrival
section -- module Hilbert16.Flags.Intrinsic.DeckArrival
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  (F : SampleSet L bg y) (P : Profile n ι) (b : (ι→ℂ) → (ι→ℂ)) (k : ℕ)
public structure DeckArrival where
  target : L.TargetFamily (late F.m F.B) F.B (Y:=ι→ℂ)
  pilot : F.β × ℂ → ((ι→ℂ))
  arc : F.β × ℂ → ℂ → ((ι→ℂ))
  anchor : target.anchor=F.D.a ∘ Prod.fst
  place : target.place=Prod.snd
  near : Tendsto pilot (late F.m F.B) (𝓝 (lift y))
  offset : ∀ᶠ x in (late F.m F.B),target.ord x - pilot x ∈ P.offsets
  origin : P.Origin bg y target arc k
  bottom : F.base = fun x => L.jointPoint bg (F.D.a x.1) (x.2,b (pilot x))
  read : ∀ i : Fin (n+1),F.D.raw bg i=P.regained bg target i
  active : ∀ i δ η,0 ≤ δ → δ < η → F.D.active bg F.B i F.A F.p δ ≤ target.part F.A (F.p+1) i η
variable {F P b k} {g : α→ℂ×(ι→ℂ)→ι→ℂ}
theorem Generates.arrives [l.NeBot] (h : Generates L bg y P g b k F)
    (hg : Carrier L F.B y bg P g y) (hk : F.d ≤ k) : Nonempty (DeckArrival F P b k) := by
  obtain ⟨φ,hm,hφ,hD,hb⟩ := h
  let χ := state g F.D.a φ
  let D := restored P L bg F.D.a F.D.far F.d k χ φ
  let T := D.scene bg F.B (fun x => predictFrom k (χ x) (φ x))
  have ht := (hg.fromPilot (hφ F.B) F.D.far).1
  have hp : 0 < k := by have := F.H.reserve;omega
  have he : F.D = D := hD
  refine ⟨T,uncurry φ,χ ∘ Prod.fst,rfl,rfl,(hφ _).limit,?_,ht.origin F.H.context hp,hb,?_,?_⟩
  · exact (ht.pilot.within ht.seam k).mono fun _ h => h.self_of_nhds
  · intro i;rw [he];rfl
  intro i δ η hd hu
  rw [he]
  exact ht.active F.H.context F.H.ample F.H.low (by linarith [F.H.room]) hk (lt_add_one F.p) hd hu
lemma DeckArrival.overlap (h : (DeckArrival F P b k)) (i : Fin (n+1)) {s : Filter (F.β × ℂ)}
    (hs : ∀ η>0,s ≤ F.D.overlap bg F.B i F.A F.p η) (η : ℝ) (hη : 0<η) :
    s ≤ h.target.part F.A (F.p+1) i η ⊓ h.target.part F.A (F.p+1) (prev i) η := by
  refine (hs _ (half_pos hη)).trans (inf_le_inf ?_ ?_)
  · exact h.active _ _ _ (half_pos hη).le (half_lt_self hη)
  exact h.active _ _ _ (half_pos hη).le (half_lt_self hη)
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.Intrinsic.DeckArrival
section -- module Hilbert16.Flags.Intrinsic.RawFlank
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {r : Option ℝ} {T : L.Moving m A B U p r}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι} {a : α}
  {b : (ι→ℂ) → (ι→ℂ)} {Z : ℕ → β × ℂ → Point n (ι→ℂ)} {k : ℕ}
variable (h : Arrival T bg y P a b Z k)
include h
lemma Arrival.margin (ha : ∀ᶠ x in m,T.a x = a) : Tendsto (h.target.margin 0) (T.flank 0 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  refine ⟨ε,he,?_⟩
  filter_upwards [(T.anchor _ _).eventually ha,T.here 0 (T.zone 0)] with x hx ht hu
  have hb := (T.D x.1).zone_sector 0 ht.1
  have hv : 0 ≤ (T.D x.1).margin 0 x.2 :=
    mul_nonneg ((T.D x.1).rate_pos _ hb.1).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp hb.2.2))
  change dist (h.target.margin 0 x) 0 < ε
  rw [TargetFamily.margin,h.anchor,h.place]
  change dist (L.rate a _ 0 x.2.re*Real.cos (L.path a _ 0 x.2).im) 0 < ε
  simp only [← hx,
    L.free_path_independent _ (h.target.background x) (T.b x.1) _ L.zero_free]
  rw [L.zero_rate_eq _ (h.target.background x) (T.b x.1)]
  change dist ((T.D x.1).margin 0 x.2) 0 < ε
  rwa [dist_zero_right,Real.norm_of_nonneg hv]
lemma Arrival.ground (ha : ∀ᶠ x in m,T.a x = a) :
    ∀ᶠ x in (T.points 0 (T.zone 0)),(Z 0 x).1 0 = T.Z 0 x := by
  rw [h.bottom]
  filter_upwards [(T.anchor _ _).eventually ha] with x hx
  change Complex.exp (L.jointPath a bg 0 _) = Complex.exp (L.path (T.a x.1) (T.b x.1) 0 x.2)
  rw [hx,L.jointPath_free L.zero_free (T.b x.1)]
  rfl
lemma Arrival.endpoints {J : Set (ι→ℂ)} (hb : AnalyticAt ℂ b (lift y))
    (hj : b ⁻¹' J ∈ 𝓝 (lift y)) : ∃ K ⊆ J,T.Endpoints Z K := by
  obtain ⟨q,hq,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hj hb.eventually_analyticAt)
  refine ⟨b '' Metric.closedBall (lift y) q,image_subset_iff.mpr fun _ hx => (hu hx).1,
    (isCompact_closedBall _ _).image_of_continuousOn (fun _ hx => (hu hx).2.continuousAt.continuousWithinAt),?_⟩
  rw [h.bottom]
  exact (h.near.eventually (Metric.closedBall_mem_nhds _ hq)).mono fun _ hx => ⟨_,hx,rfl⟩
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.Intrinsic.RawFlank
section -- module Hilbert16.Flags.Variations.ObservedLimit
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
variable {j : Junction n (ι→ℂ)} {k : Fin (n+1)}
namespace Register
variable (R : L.Register bg y)
open Expansion
variable {R} {q : ℕ} {D : Tree n (ι→ℂ) q} {J : Set (ι→ℂ)} {c : ℂ}
omit [l.NeBot] in
theorem Limits.front (h : R.Limits D c) (hD : R.panel.Fits J D) (hi : i.val+1 ≤ q) (hj : j ∈ R.edge i.val) :
    Tendsto ((D.centralBranch (i.val+1)).root ∘ j.before) j.l (𝓝 c) := by
  let V := D.centralBranch (i.val+1)
  let G := Tree.crossingTerm j.after j.phase V
  have hV : R.panel.Fits J V := Tree.branch_fits hD hi
  let a := V.support.cut 0
  obtain ⟨d,hd,he⟩ := V.support.right_gap 0
  have hx : Expansion.Estimate j.l (re ∘ j.phase) (V.root ∘ j.before-∑ t ∈ a,G t) d := by
    have hv := hV.checked.2.1 j hj d
    rw [he] at hv
    exact hv
  have hl : Tendsto (V.root ∘ j.before-∑ t ∈ a,G t) j.l (𝓝 0) := Decays.tendsto ⟨d,hd,hx⟩ j.large
  have hn : Tendsto (∑ t ∈ a.erase 0,G t) j.l (𝓝 0) := by
    apply Decays.tendsto _ j.large
    refine Decays.sum ?_ (j.large.eventually_ge_atTop 0)
    intro t ht
    obtain ⟨hne,ht⟩ := Finset.mem_erase.mp ht
    obtain ⟨ht,hlt⟩ := Support.mem_cut.mp ht
    exact ⟨1,one_pos,h.exclude i hi j hj t ht (hlt.lt_of_ne hne) 1⟩
  have he : (∑ t ∈ a,G t) = (∑ t ∈ a.erase 0,G t) + G 0 := by
    by_cases he : 0 ∈ a
    · exact (Finset.sum_erase_add _ _ he).symm
    have hu : V.next 0=0 := hV.legal.unroll.1 0 (fun h => he (Support.mem_cut.mpr ⟨h,le_rfl⟩))
    have hg : G 0 = 0 := by ext x; simp [G,Tree.crossingTerm,hu]
    simp [he,hg]
  have hu : G 0 = (D.centralBranch i.val).root ∘ j.after := by
    ext x
    simp [G,V,Tree.crossingTerm,Expansion.weight,Tree.centralBranch_next D hi]
  have h₀ := h.edge i hi j hj
  rw [← hu] at h₀
  have ha : Tendsto (∑ t ∈ a,G t) j.l (𝓝 c) := by
    rw [he]
    change Tendsto (fun x => (∑ t ∈ a.erase 0,G t) x + G 0 x) j.l (𝓝 c)
    simpa only [zero_add] using hn.add h₀
  simpa only [V,Pi.sub_apply,sub_add_cancel,zero_add] using hl.add ha
theorem Limits.observed {D : Tree n (ι→ℂ) (n+1)} (h : R.Limits D c) (hD : R.panel.Fits J D) :
    (R.observed hc).Limits D c := by
  refine ⟨?_,h.edge,h.exclude⟩
  rintro k hk s (hs|⟨j,hj,side,hb,rfl⟩|⟨i,j,hj,he,hk',side,ha,rfl⟩)
  · exact h.active k hk s hs
  · exact .of_forall fun _ => h.front hD hk hj
  have hl := h.edge i i.isLt j hj
  rw [← he] at hl
  exact .of_forall fun _ => hl
end Register
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.ObservedLimit
section -- module Hilbert16.Flags.Variations.SideGrowth
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
variable {u v : β → Point n (ι→ℂ)} {r : Filter β}
public structure SideGrowth (y : ι→ℝ) (i : Fin (n+1)) (u : β → (Point n (ι→ℂ))) (r : Filter β) : Prop where
  large : Tendsto (height i ∘ u) r atTop
  center : Tendsto (Prod.snd ∘ u) r (𝓝 (lift y))
  scales : ∀ j ≤ i,Rate r (height i ∘ u) 0 (coord j ∘ u)
  cost : Rate r (height i ∘ u) 0 (fun x => |(recoveredPlace (u x)).im|⁻¹)
  off : ∀ᶠ x in r,(recoveredPlace (u x)).im ≠ 0
omit [l.NeBot] [Fintype ι] in
lemma SideGrowth.congr (h : SideGrowth y i u r) (he : u =ᶠ[r] v) : SideGrowth y i v r := by
  refine ⟨h.large.congr' (he.fun_comp _),h.center.congr' (he.fun_comp _),fun j hj c h' => ?_,fun c h' => ?_,?_⟩
  · filter_upwards [h.scales j hj c h',he] with x hx he
    simpa only [comp_apply,he] using hx
  · filter_upwards [h.cost c h',he] with x hx he
    simpa only [comp_apply,he] using hx
  filter_upwards [h.off,he] with x hx he
  rwa [← he]
namespace TargetFamily
variable {K : Set (ι→ℂ)} {T : P.Tested bg univ K 0 A p p}
  (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m) (hA : M ≤ A) (hp : 2 ≤ p)
include hc h ht hA hp
lemma TargetJets.flank_growth [m.NeBot] (hr : r ≤ m) (hv : Tendsto P.select r (T.family.flank i 0)) :
    SideGrowth y i P.point r := by
  have he := T.same_point.filter_mono hr
  have hu := T.coordinateBudget (hc.fixed.pos.trans_le hA) hr (hv.mono_right (T.family.flank_le i 0))
  have h₀ := hu.large i le_rfl
  have hδ : r ≤ P.part A p i 1 := by
    refine le_inf hr (le_principal_iff.mpr ?_)
    have hz := hv.mono_right (T.family.flank_active i 0 ⟨one_pos,le_rfl⟩)
    filter_upwards [T.same.filter_mono hr,T.stage.filter_mono hr,P.lower.filter_mono hr,
      hz.eventually (T.family.here _ _)] with x hx ht hB hs
    have hv := (T.family.back _ _).le.trans ht
    have hh := (Matches.active T.family x hx.2.1 hv i ⟨one_pos,le_rfl⟩).mp hs.1
    rw [hx.1] at hh
    refine ⟨⟨⟨hB,hh.1.1.2⟩,hh.1.2⟩,fun j hj h => ?_⟩
    exact hh.2 j hj ⟨⟨hv,h.1.2⟩,h.2⟩
  have hP := (h.part_place hc ht hA hp i ⟨one_pos,le_rfl⟩).filter_mono hδ
  have hb := T.family.flank_border i 0
  refine ⟨h₀,(ht.target_limit.congr' h.target).mono_left hr,fun j hj a ha => ?_,fun a ha => ?_,?_⟩
  · have h' := hu.growth j hj (-a/2) (by linarith)
    exact h'.absorb h₀ (by linarith)
  · filter_upwards [hv.eventually (borderHeight hb a ha),he,hP] with x hx he hP
    have h' := congrArg (height i) he
    change T.family.re i (P.select x) = height i (P.point x) at h'
    rw [h'] at hx
    change ‖|(recoveredPlace (P.point x)).im|⁻¹‖ ≤ _
    rwa [hP]
  filter_upwards [hv.eventually (hb.height 1 one_pos),hP] with x hx he
  rw [he];intro hn
  change 1 ≤ |(P.place x).im|^1 * _ at hx
  norm_num [hn] at hx
lemma TargetJets.fence_growth (hr : r ≤ P.fence i p A) : SideGrowth y i P.point r := by
  have he := hr.trans (show P.fence i p A ≤ m from inf_le_left.trans inf_le_left)
  rcases m.eq_or_neBot with hm|hm
  · rw [bot_unique (he.trans_eq hm)]
    exact ⟨tendsto_bot,tendsto_bot,fun _ _ _ _ => by simp,fun _ _ => by simp,by simp⟩
  obtain ⟨_,T,_⟩ := h.fixedTest ht hc.analytic hc.symm hc.fixed hA univ_mem 0 hp
  apply h.flank_growth (T:=T) hc ht hA hp he
  rintro s ⟨ε,hε,hs⟩
  change ∀ᶠ x in r,P.select x ∈ s
  have hz : ∀ᶠ x in r,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i ∧
      ∀ j < i,0 ≤ height j (P.point x) := le_principal_iff.mp ((hr.trans inf_le_left).trans inf_le_right)
  have hh := (show Tendsto (P.margin i) r (𝓝 0) from tendsto_comap.mono_left (hr.trans inf_le_right))
  filter_upwards [T.same.filter_mono he,T.stage.filter_mono he,(T.family.every.mp hs).filter_mono he,
    hz,(T.margin i).filter_mono he,hh.eventually_lt_const hε] with x hx ht h hz hm he
  refine h _ ?_ ht (hm.trans_lt he)
  have hu := (T.family.back _ _).le.trans ht
  apply (hx.2.1.zone (T.family.D x) hu i).mpr
  rw [hx.1]
  exact ⟨⟨hu,hz.1.1.2⟩,hz.1.2⟩
lemma TargetJets.adjacent_growth (hi : i ≠ 0) (hr : ∀ δ>0,r ≤ P.overlap A p i δ) : SideGrowth y i P.point r := by
  have he := ((hr 1 one_pos).trans inf_le_left).trans part_le
  rcases m.eq_or_neBot with hm|hm
  · rw [bot_unique (he.trans_eq hm)]
    exact ⟨tendsto_bot,tendsto_bot,fun _ _ _ _ => by simp,fun _ _ => by simp,by simp⟩
  obtain ⟨_,T,_⟩ := h.fixedTest ht hc.analytic hc.symm hc.fixed hA univ_mem 0 hp
  apply h.flank_growth (T:=T) hc ht hA hp he
  rintro Z ⟨e,he,hZ⟩
  change ∀ᶠ x in r,P.select x ∈ Z
  let η := min 1 e
  have hη : η ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos he,min_le_left ..⟩
  have h₁ := ((T.part i hη).mono_left ((hr η hη.1).trans inf_le_left)).mono_right (T.family.active_zone _ _ _)
  have h₂ := (T.part (prev i) hη).mono_left ((hr η hη.1).trans inf_le_right)
  filter_upwards [h₁.eventually hZ,h₁.eventually (T.family.here _ _),h₂.eventually (T.family.here _ _)] with x hx h₁ h₂
  apply hx
  refine (lt_of_not_ge fun hm => ?_).trans_le (min_le_right 1 e)
  exact h₂.1.2 i (prev_lt hi) (((T.family.D x).core_iff hη).mpr ⟨(T.family.D x).zone_sector _ h₁.1,hm⟩)
end TargetFamily
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.SideGrowth
section -- module Hilbert16.Flags.Variations.SidePaired
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
variable {u v : β → Point n (ι→ℂ)} {a : ℝ}
include hc
omit [l.NeBot] in
theorem ExponentialGap.paired (h : L.ExponentialGap bg i u v m) (hs : SideGrowth y i u m)
    (hb : ∀ᶠ x in m,L.Balanced bg (u x)) : L.Paired bg i u v m := by
  obtain ⟨he,a,ha,hh⟩ := h.rate hs.large
  exact paired_of_growth hc hs.large hs.cost hs.off hs.center hs.scales hb ha hh he
variable {U : ℝ} {w : Option ℝ} {T : L.Moving m A B U p w} {Z : ℕ → β × ℂ → Point n (ι→ℂ)}
theorem Moving.Linked.paired (h : T.Linked bg Z) (hA : M ≤ A) (hU : 2 ≤ U)
    (hj : T.MasterTrial y bg i (Z (i.val+1))) (hi : i ≠ 0) :
    L.Paired bg i (Z (i.val+1)) (Z i.val) (T.flank i 0) := by
  obtain ⟨P,_,_,_,_,hQ,hr,_,he,hx⟩ := hj.reaches_fence hc hU hA
  have hb : ∀ᶠ x in T.flank i 0,L.Balanced bg (Z (i.val+1) x) := by
    filter_upwards [hQ.reach.filter_mono (T.flank_le i 0),hx] with x hq hx
    rw [← hx,hq.point];exact L.joint_balanced _ _ _
  have hs := (hQ.fence_growth hc hr hA (hU.trans (lt_add_one U).le) he).congr hx
  exact (h i hi).paired hc hs hb
omit hc
namespace Deck
variable {D : L.Deck m ι} {k : ℕ} (H : D.Data bg y M A B p d k) {s : Filter (β × ℂ)}
    (base : β × ℂ → Point n (ι→ℂ)) (hi : i ≠ 0) (hs : ∀ η>0,s ≤ D.overlap bg B i A p η)
include H hi hs
theorem Data.side_growth : SideGrowth y i (D.raw bg i) s := by
  obtain ⟨ε,hε,he,hx⟩ := ((TestPath.small_parameters one_pos).and
    ((H.rows.echo_sample (i:=i) H.analytic H.draft).and (H.rows.echo_same (i:=i)))).exists
  have h₀ : s ≤ D.active bg B i A p ε := (hs ε hε.1).trans inf_le_left
  have h₁ : Tendsto id (D.active bg B i A p ε) (late m B) := tendsto_id.mono_left TargetFamily.part_le
  let Z := (D.echo bg B i).reindex h₁
  obtain ⟨S⟩ := (H.draft.sampling.reindex h₁).attains H.analytic H.symmetry
  have hz : Z.point =ᶠ[s] D.raw bg i := (hx.mono fun _ h => h.2).filter_mono h₀
  have hs' : ∀ η>0,s ≤ Z.overlap A (p+1) i η := by
    intro η hη
    have hh (j : Fin (n+1)) (hj : s ≤ D.active bg B j A p (η/2)) :
        s ≤ Z.part A (p+1) j η := by
      have h₂ : Tendsto id s (D.active bg B i A p ε) := tendsto_id.mono_left h₀
      refine le_inf h₀ (le_principal_iff.mpr ?_)
      exact (he.2.reindex h₂).active (S.reindex h₂) (H.fixed.pos.le.trans H.ample) H.low
        (lt_add_one p) (by linarith [H.room] : p ≤ (d:ℝ)) (half_pos hη).le (half_lt_self hη)
        (le_principal_iff.mp (hj.trans inf_le_right))
    exact le_inf (hh i ((hs _ (half_pos hη)).trans inf_le_left)) (hh (prev i) ((hs _ (half_pos hη)).trans inf_le_right))
  obtain ⟨Q,C,hr,hQ⟩ := he.1
  exact (hQ.adjacent_growth H.context hr H.ample (H.low.trans (lt_add_one p).le) hi hs').congr hz
theorem Data.paired : L.Paired bg i (D.raw bg i) (D.previous bg base i) s :=
  (H.gap_pair base hi hs).paired H.context (H.side_growth hi hs) (.of_forall fun _ => L.joint_balanced _ _ _)
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.SidePaired
section -- module Hilbert16.Flags.Variations.LinkedPair
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
variable {E : Set (TestPath.FixedSet L bg y)} {S : Set (Deck.SampleSet L bg y)} {j : Junction n (ι→ℂ)}
omit [l.NeBot] in
lemma Paired.mono {s : Filter β} {u v : β → (Point n (ι→ℂ))} (h : L.Paired bg i u v m) (he : s ≤ m) :
    L.Paired bg i u v s := h.pull (tendsto_id.mono_left he)
public def Matched (L : Layout f l n) (bg : Fin (n+1) → ((ι→ℂ)) → ℂ) (i : Fin (n+1)) (j : Junction n ((ι→ℂ))) :=
  j.phase =ᶠ[j.l] coord i ∘ j.before ∧ (i ≠ 0 → L.Paired bg i j.before j.after j.l)
public def Register.Linked (R : L.Register bg y) :=
  ∀ i : Fin (n+1),∀ j ∈ R.edge i.val,L.Matched bg i j ∧ ∃ side,L.SingleBorder y bg i side (map j.before j.l)
theorem Register.Linked.observed {R : L.Register bg y} (h : R.Linked) : (R.observed hc).Linked := h
namespace TestPath.FixedSet
variable {P : TestPath.FixedSet L bg y}
theorem Linked.flank_paired (h : P.Linked) (hi : i≠0) :
    L.Paired bg i (P.inputs (i.val+1)) (P.inputs i.val) (P.T.moving.flank i 0) :=
  h.2.paired P.hc P.hA P.hU (P.hv i) hi
theorem Linked.matched (h : P.Linked) (i : Fin (n+1)) : L.Matched bg i (P.joint i) :=
  ⟨(h.1 i).filter_mono (P.T.moving.narrow_flank i 0),fun hi => (h.flank_paired hi).mono (P.T.moving.narrow_flank i 0)⟩
end TestPath.FixedSet
namespace Outward
variable {γ : Type} {T : ∀ i : Fin (n+1),Set (Traced i (ι→ℂ) γ)}
omit [l.NeBot] in
theorem Projects.paired (h : (collect (L:=L) (bg:=bg) (y:=y) T).Projects i j)
    (ht : ∀ e ∈ T i,L.Paired bg i e.j.before e.j.after e.j.l) :
    L.Paired bg i j.before j.after j.l := by
  have hp : L.Paired bg i (TracePoint.before : (TracePoint n (ι→ℂ) γ) → (Point n (ι→ℂ))) TracePoint.after (gather T i) := by
    refine ⟨(gathered T).mpr fun e he => (ht e he).equalFree,
      fun k => (gathered T).mpr fun e he => (ht e he).powers k,?_⟩
    intro k hk s hs
    exact (gathered T).mpr fun e he => (ht e he).close k hk hs
  obtain ⟨t,h⟩ := h.2
  exact hp.pull (h.mono_right inf_le_left)
theorem mixed_paired (hr : ∀ P ∈ E,P.Linked) (hi : i≠0) :
    ∀ e ∈ samples S E i,L.Paired bg i e.j.before e.j.after e.j.l := by
  rintro e (⟨P,hp,s,hs,ht,rfl⟩|⟨P,hp,hs,ht,rfl⟩)
  · exact P.H.paired P.base hi ht
  exact (hr P hp).flank_paired hi
theorem inner_matched (hr : ∀ P ∈ E,P.Linked)
    (h : j ∈ (Deck.SampleSet.register S (TestPath.FixedSet.register E)).edge i.val) : L.Matched bg i j := by
  rcases h with ⟨P,hp,k,hk,rfl⟩|⟨P,hp,k,hk,s,hs,ht,rfl⟩
  · have he := Fin.ext hk
    subst k;exact (hr _ hp).matched i
  have he := Fin.ext hk
  subst k;exact ⟨.rfl,fun hi => P.H.paired P.base hi ht.1⟩
omit [l.NeBot] in
theorem testing_linked {R : L.Register bg y}
    (hr : ∀ i : Fin (n+1),∀ j ∈ R.edge i.val,L.Matched bg i j)
    (ht : ∀ i : Fin (n+1),i≠0 → ∀ e ∈ T i,L.Paired bg i e.j.before e.j.after e.j.l) :
    ((collect (L:=L) (bg:=bg) (y:=y) T).testing R).Linked := by
  rintro i j ⟨hj,k,hk,side,ha⟩
  have he := Fin.ext hk
  subst k
  refine ⟨?_,side,ha⟩
  rcases hj with hj|⟨k,hk,hp⟩
  · exact hr _ _ hj
  have he := Fin.ext hk
  subst k;exact ⟨hp.1,fun hi => hp.paired (ht _ hi)⟩
theorem single_paired (hr : ∀ P ∈ E,P.Linked) : (single S E).Linked :=
  testing_linked (fun _ _ => inner_matched hr) (fun _ => mixed_paired hr)
end Outward
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.LinkedPair
section -- module Hilbert16.Flags.Variations.TriplePair
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
variable {E : Set (TestPath.FixedSet L bg y)} {S : Set (Deck.SampleSet L bg y)}
  {G : Set (L.RaySet bg y)}
namespace RaySet
theorem Linked.paired {R : L.RaySet bg y} (h : R.Linked) (hi : i≠0) :
    L.Paired bg i (R.X (i.val+1)) (R.X i.val) (R.T.flank i 0) :=
  (show R.T.Linked bg R.X from h).paired R.hc R.hA R.hU (R.tests.trial i) hi
end RaySet
theorem Outward.triple_paired (hr : ∀ P ∈ E,P.Linked) (hg : ∀ P ∈ G,P.Linked) :
    (Outward.triple S E G).Linked := by
  refine Outward.testing_linked ?_ ?_
  · rintro i j (hj|⟨P,hp,k,hk,s,hs,_,rfl⟩)
    · exact Outward.inner_matched hr hj
    have he := Fin.ext hk
    subst k
    exact ⟨.rfl,fun hi => ((hg _ hp).paired hi).mono hs⟩
  rintro i hi e (he|⟨P,hp,rfl⟩)
  · exact Outward.mixed_paired hr hi e he
  exact (hg _ hp).paired hi
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.TriplePair
section -- module Hilbert16.Flags.Intrinsic.RawSymmetry
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {b : (ι→ℂ) → (ι→ℂ)} {g : α→ℂ×(ι→ℂ)→ι→ℂ} {k : ℕ} {M : ℝ}
variable [l.NeBot] (t : PanelGate l)
theorem rawTriple_linked : (((rawTriple L bg y P g b)).register t).Linked := by
  refine Outward.triple_paired ?_ ?_
  · rintro _ ⟨_,_,h,_,_⟩;exact h.2.1
  rintro _ ⟨F,d,k,v,h,_,_,_,rfl⟩
  exact h.2.1.delay v
variable (hb : AnalyticAt ℂ b (lift y)) (hc : b (lift y)=lift y) (hr : ∀ᶠ z in 𝓝 (lift y),b (star z)=star (b z))
include hb hc hr
omit [l.NeBot] in
theorem rawGate_symmetric : ((rawGate L bg y P g b)).Symmetric := by
  refine ⟨?_,?_⟩
  · rintro k F ⟨φ,hm,hφ,_,he⟩
    have hz : ∀ᶠ z in 𝓝 (b (lift y)),∀ j,L.dep j → bg j (star z) = star (bg j z) := hc.symm ▸ F.H.symmetry
    have ht := (hφ F.B).end_mirror (a:=F.D.a) hb hr hz
    refine ⟨?_,?_⟩
    · unfold SampleSet.Reflects
      rw [he]
      exact .of_forall fun _ => ht.filter_mono inf_le_left
    rw [he]
    exact .of_forall fun x => congrArg Complex.exp (L.free_path_independent _ _ _ _ L.zero_free)
  rintro d k F h
  obtain ⟨u⟩ := GeneratesRay.arrives h
  exact ⟨h.1,u.zero_slot⟩
theorem rawTriple_mirrored (hM : L.FreezeContext M y bg) : (((rawTriple L bg y P g b)).register t).Mirrored := by
  have h : ((rawGate L bg y P g b)).Symmetric := rawGate_symmetric hb hc hr
  refine Outward.triple_mirrored (fun _ ⟨k,hp,_⟩ => (h.samples k _ hp).1)
    (fun _ ⟨d,k,hp,_,_⟩ => (h.individuals d k _ hp).1) ?_ hM
    (fun _ ⟨k,hp,_⟩ => (h.samples k _ hp).2) (fun _ ⟨d,k,hp,_,_⟩ => (h.individuals d k _ hp).2) ?_
  · rintro _ ⟨F,d,k,v,hp,_,_,_,rfl⟩
    exact hp.1.delay v
  rintro _ ⟨F,d,k,v,hp,_,_,_,rfl⟩
  obtain ⟨u⟩ := GeneratesBatch.arrives hp v
  exact u.zero_slot
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.Intrinsic.RawSymmetry
section -- module Hilbert16.Flags.Intrinsic.TipSymmetry
noncomputable section
open Function Filter Set Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {D : Tree n (ι→ℂ) (n+1)}
public def TipSymmetry (P : Profile n ι) := P.Each fun _ _ F => ∀ w,F.centerValue (star w)=conj (F.centerValue w)
omit [Fintype ι] in
lemma TipSymmetry.pilot (h : P.TipSymmetry) (hD : D.Clean) (v : ((ι→ℂ))) : (P.step v D.pilot).TipSymmetry := by
  refine ⟨h,fun w => ?_⟩
  rw [Tree.pilot,hD.reflectMix_value]
  simp [map_ofNat,add_comm]
lemma TipSymmetry.reflect (h : P.TipSymmetry) (ho : P.OrdinaryReady (lift y))
    {u w : (Point n (ι→ℂ))} (he : w.2=star u.2) (hs : P.solves 0 u) : P.solves 0 w := by
  induction P with
  | empty => trivial
  | step P v D ih =>
    refine ⟨ih h.1 ho.1 hs.1,?_⟩
    have ht := hs.2
    rw [zero_branch_eq ho.2.1] at ht ⊢
    rw [he,h.2,ht,map_zero]
theorem TipSymmetry.ordinary (h : P.TipSymmetry) (ho : P.OrdinaryReady (lift y)) (hr : P.Reflects y) :
    ∀ᶠ z in 𝓝 (lift y),(P.ordinary L bg) (star z)=star ((P.ordinary L bg) z) := by
  have hh : star (lift y)=lift y := funext fun _ => Complex.conj_ofReal _
  have ht : Tendsto star (𝓝 (lift y)) (𝓝 (lift y)) := by
    simpa only [hh] using continuous_star.tendsto (lift y)
  have hu : Tendsto (P.ordinary L bg) (𝓝 (lift y)) (𝓝 (lift y)) := by
    simpa only [ho.value] using (ho.analytic (L:=L) (bg:=bg)).continuousAt.tendsto
  have hv := (ho.section (L:=L) (bg:=bg) (x:=(0,lift y))).1.graph
  filter_upwards [ho.near (L:=L) (bg:=bg),
    ((tendsto_const_nhds.prodMk_nhds ht |>.prodMk_nhds (ht.comp hu)).eventually hv)] with z hz he
  refine (he.mp ⟨?_,h.reflect ho (u:=point L bg (0,z) ((P.ordinary L bg) z)) rfl hz.2⟩).symm
  change star ((P.ordinary L bg) z)-star z ∈ P.offsets
  rw [← star_sub];exact hr.offsets hz.1
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Intrinsic.TipSymmetry
section -- module Hilbert16.Flags.Intrinsic.Readiness
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {g : α → ℂ × (ι→ℂ) → ι→ℂ} {M : ℝ}
public structure Readiness (L : Layout f l n) (bg : Fin (n+1) → ((ι→ℂ)) → ℂ)
    (y : ι → ℝ) (P : Profile n ι) (g : α → ℂ × ((ι→ℂ)) → ((ι→ℂ))) (M : ℝ) : Prop where
  context : L.FreezeContext M y bg
  reflects : P.Reflects y
  tip : P.TipSymmetry
  sectionAt : ∀ B,Section L B y bg P g y
  ready : P.OrdinaryReady (lift y)
  prepared : Prepared P L bg y
namespace Readiness
variable (h : Readiness L bg y P g M)
include h
lemma symm : ∀ᶠ z in 𝓝 (lift y),(P.ordinary L bg) (star z)=star ((P.ordinary L bg) z) :=
  h.tip.ordinary h.ready h.reflects
lemma carrier (B : ℝ) : Carrier L B y bg P g y := (h.sectionAt B).toCarrier
variable [l.NeBot] (t : PanelGate l)
omit h in
theorem empty (hc : L.FreezeContext M y bg) : Readiness L bg y .empty starts M :=
  ⟨hc,trivial,trivial,fun _ => Section.empty,trivial,Prepared.empty hc⟩
theorem step {v : ((ι→ℂ))} {D : Tree n ((ι→ℂ)) (n+1)} {u : α→ℂ×((ι→ℂ))→((ι→ℂ))} {F : ((ι→ℂ))→L[ℂ]ℂ}
    (hr : (P.step v D).Reflects y) (ht : (P.step v D).TipSymmetry)
    (hs : ∀ B,Section L B y bg (P.step v D) u y) (ho : (P.step v D).OrdinaryReady (lift y))
    (hp : PivotPrepared P L bg y v D) (hf : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets) :
    Readiness L bg y (P.step v D) u M :=
  ⟨h.context,hr,ht,hs,ho,Prepared.step h.context h.prepared hp hf⟩
theorem mirrored : (((rawTriple L bg y P g (P.ordinary L bg))).register t).Mirrored :=
  rawTriple_mirrored t h.ready.analytic h.ready.value h.symm h.context
variable {B p B₀ U q : ℝ} {N : ℕ} (hu : 2 ≤ U) (hb : B₀ ≤ B) (hp : U < p)
include hu hb hp
theorem stable : ∀ᶠ A in atTop,∀ᶠ d in atTop,∀ᶠ k in atTop,
    Stability L bg P g (P.ordinary L bg) y y (((rawGate L bg y P g (P.ordinary L bg))).samples t) (((rawGate L bg y P g (P.ordinary L bg))).individuals t) M A B p B₀ U q d k N hu :=
  rawGate_stable hu hb h.ready.analytic h.ready.value h.symm (h.carrier B) hp t
theorem accepts (hn : p ≤ (N:ℝ)) : ∀ᶠ A in atTop,∀ᶠ d in atTop,∀ᶠ k in atTop,
    Accepts L bg P g (P.ordinary L bg) y y (((rawGate L bg y P g (P.ordinary L bg))).samples t) (((rawGate L bg y P g (P.ordinary L bg))).individuals t) M A B p B₀ U q d k N hu := by
  filter_upwards [h.stable (N:=N) (q:=q) t hu hb hp,Prepared.data h.context h.prepared h.reflects B p (hu.trans hp.le) N hn] with A hg hd
  filter_upwards [hg,hd] with d hg hd
  filter_upwards [hg,hd] with k hg hd
  intro β m hm a ha φ hφ
  have hv := hd ha ((h.carrier (B+2)).fromPilot (hφ (B+2)) ha).1
  exact ⟨hv,hg ha hφ hv⟩
end Readiness
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.Intrinsic.Readiness
section -- module Hilbert16.Flags.Intrinsic.OriginSelect
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d k : ℕ}
  {L : Layout f l n} {B : ℝ} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile n ι}
  {φ ψ : β → ℂ → ι→ℂ} {T : L.TargetFamily m B (Y:=ι→ℂ)} {D : L.Deck m ι}
  (h : P.Origin bg y T φ d) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (ha : D.a = T.anchor)
include h hg ha
theorem Origin.selects
    (ht : ∀ᶠ x in m,D.seed x (T.place x)=T.ord x)
    (he : ∀ᶠ x in m,D.seed x ∘ Complex.ofReal =ᶠ[𝓝 (T.place x).re] ψ x ∘ Complex.ofReal)
    (hc : ∀ᶠ x in m,Contact k (ψ x) (φ x) (T.place x).re) (hk : 1 ≤ k) :
    D.Selects bg T := by
  refine ⟨ha,ht,?_,h.seed.height⟩
  have hs := ArcCenters.near_background hg h.seed.value
  filter_upwards [ht,he,hc,h.target.reach,h.seed.regular,hs] with x ht he hc hu hr hs
  let Q := request d (φ x) (T.place x) (T.ord x)
  have h₀ : lift Q.center = φ x (T.place x).re := hr.2.self_of_nhds
  have h₁ : lift (Q.jets 0) = deriv (φ x) ((T.place x).re:ℂ) := by
    change Complexify.lift (retract (iteratedDeriv 1 _ _)) = _
    rw [living_jet hr.1 hr.2,iteratedDeriv_one]
  change T.Reaches bg x (lift Q.center) (lift (Q.jets 0)) at hu
  rw [h₀,h₁] at hu
  refine ⟨fun i hi => (congrArg (bg i) ht).trans (hu.target i hi),
    fun i hi => (congrArg (bg i) (he.self_of_nhds.trans hc.base)).trans (hu.center i hi),fun i hi => ?_⟩
  have hd : HasDerivAt (ψ x) (deriv (φ x) ((T.place x).re:ℂ)) ((T.place x).re:ℂ) := by
    have hh := hc.agrees 1 hk
    rw [iteratedDeriv_one,iteratedDeriv_one] at hh
    rw [← hh];exact hc.left.differentiableAt.hasDerivAt
  have hh := (hs i hi).differentiableAt.hasFDerivAt
  rw [← hc.base] at hh
  have hj := (hh.comp_hasDerivAt _ hd).comp_ofReal
  rw [hc.base] at hj
  exact ⟨_,hj.congr_of_eventuallyEq (he.fun_comp (bg i)),hu.speed i hi⟩
omit h hg ha in
public def interpolant (y : ι→ℝ) (T : L.TargetFamily m B (Y:=ι→ℂ)) (φ : β→ℂ→ι→ℂ) (d : ℕ) (x : β) :=
  (request d (φ x) (T.place x) (T.ord x)).path y 1 0
theorem Origin.interpolated (hd : k+2 ≤ d)
    (hc : ∀ᶠ x in m,Contact (k+2) (ψ x) (φ x) (T.place x).re)
    (he : D.seed = fun x => predictFrom k (ψ x) (interpolant y T φ d x)) :
    D.Selects bg T := by
  refine h.selects hg ha ?_ (.of_forall fun x => .of_forall fun t => ?_) hc (by omega)
  · obtain ⟨C,hC⟩ := h.seed.accurate
    filter_upwards [h.seed.regular,hC,hc] with x hx hC hc
    have hu := request_contact (d:=d) (y:=y) (b:=T.ord x) hx.1 hx.2
    have hv : Contact (k+2) (interpolant y T φ d x) (φ x) (T.place x).re :=
      ⟨hu.left,hu.right,fun j hj => hu.agrees j (hj.trans hd)⟩
    simp only [he,(hc.trans hv.symm).hit le_rfl]
    exact (request d (φ x) (T.place x) (T.ord x)).hits y 1 one_ne_zero (request_close hx.1 hx.2 hC)
  change D.seed x t=ψ x t
  simp only [he,predictFrom_axis]
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Intrinsic.OriginSelect
section -- module Hilbert16.Flags.Intrinsic.RestoredSelection
noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d k t : ℕ}
  {L : Layout f l n} {A B p q M : ℝ} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile n ι}
  {φ ψ : β → ℂ → ι→ℂ} {T : L.TargetFamily m B (Y:=ι→ℂ)}
  (h : P.Origin bg y T φ d)
public def Origin.packet (h : P.Origin bg y T φ d) (ψ : β → ℂ → ι→ℂ) (t k : ℕ) : L.Deck m ι :=
  restored P L bg T.anchor h.far t k ψ (interpolant y T φ d)
private def Origin.atPilot (h : P.Origin bg y T φ d) (ψ : β → ℂ → ι→ℂ) (k : ℕ) : L.Deck m ι :=
  { h.packet ψ k k with seed := fun x => predictFrom k (ψ x) (interpolant y T φ d x) }
variable (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hc : ∀ᶠ x in m,Contact (k+2) (ψ x) (φ x) (T.place x).re) (hd : k+2 ≤ d)
include h hg hc hd
private theorem Origin.pilot : ((h.atPilot ψ k)).Selects bg T := h.interpolated hg rfl hd hc rfl
theorem Origin.raw_packet (i : Fin (n+1)) : ((h.packet ψ t k)).raw bg i ∘ T.select =ᶠ[m] P.regained bg T i := by
  filter_upwards [(h.pilot hg hc hd).targets] with x hx
  change predictFrom k (ψ x) ((interpolant y T φ d) x) (T.place x) = T.ord x at hx
  change L.jointPoint bg (T.anchor x) (T.place x,
    P.restore L bg (i.val+1) (lowerPoint i (L.jointPoint bg (T.anchor x) (T.place x,predictFrom k (ψ x) ((interpolant y T φ d) x) (T.place x))))) = _
  rw [hx];rfl
theorem Origin.shift_packet [l.NeBot] (ht : t ≤ k) (hl : Tendsto T.select m (late m B)) :
    T.Shift ((((h.packet ψ t k)).sample bg B).reindex hl) t := by
  let Q := fun x => request d (φ x) (T.place x) (T.ord x)
  let X := (((h.packet ψ t k)).sample bg B).reindex hl
  obtain ⟨C,hC⟩ := h.seed.recedes
  refine h.target.compare_shift (U:=X) hC hg rfl rfl ?_ t ?_
  · filter_upwards [h.target.reach,(h.pilot hg hc hd).jets] with x hx he
    have ha (j) : X.background x j ∘ Complex.ofReal = Deck.background bg ((h.atPilot ψ k)).seed x j ∘ Complex.ofReal := by
      funext u
      change bg j (predict t (ψ x) u) = bg j (predictFrom k (ψ x) ((interpolant y T φ d) x) u)
      rw [predict_axis,predictFrom_axis]
    refine ⟨fun _ _ => rfl,fun j hj => ?_,fun j hj => ?_⟩
    · exact (hx.center j hj).trans ((he.center j hj).symm.trans (congrFun (ha j) _).symm)
    obtain ⟨v,hv,hw⟩ := he.speed j hj
    change HasDerivAt (X.background x j ∘ Complex.ofReal) _ (T.place x).re
    rw [ha,(hx.speed j hj).unique hw]
    exact hv
  obtain ⟨c,hc'⟩ := (h.seed.lower (by omega : t ≤ d)).accurate
  refine IsBigO.of_bound c ?_
  filter_upwards [hc',hc] with x hx hc
  change ‖predict t (ψ x) (T.place x) - T.ord x‖ ≤ c * ‖|(T.place x).im|^(t+3)‖
  rw [hc.forecast (by omega : t+2 ≤ k+2),norm_sub_rev,Real.norm_eq_abs,abs_pow,abs_abs];exact hx
theorem Origin.contains_packet [l.NeBot] (ht : t ≤ k)
    (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u))
    (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hu : p ≤ (t:ℝ)) : ((h.packet ψ t k)).Contains bg T A p q := by
  obtain ⟨C,hC⟩ := h.seed.recedes
  obtain ⟨V⟩ := h.target.attains hC hg hs univ_mem
  have hl := (h.pilot hg hc hd).late
  exact contains_of_shift hl (h.shift_packet hg hc hd ht hl) V hA hp hq hu
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Intrinsic.RestoredSelection
section -- module Hilbert16.Flags.SeamPacket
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
variable {H : Point n (ι→ℂ)→ℂ}
variable {d k t : ℕ} {B' : ℝ} {T : L.TargetFamily m B (Y:=ι→ℂ)}
    (h : P.Origin bg y T φ d)
include h
lemma origin_curves : Curves m (re ∘ TargetFamily.place T) φ y (d+2) := ⟨h.seed.regular,h.seed.value,h.seed.jets⟩
lemma Retracts.axis (hg : Retracts L bg P g) :
    ∀ᶠ x in m,∀ᶠ t:ℝ in 𝓝 ((re ∘ TargetFamily.place T) x),g ((TargetFamily.anchor T) x) (t,φ x t)=φ x t := by
  filter_upwards [h.trace,h.seed.regular] with x hx hh
  filter_upwards [hx,hh.2] with t ht he
  rw [←he] at ht ⊢
  exact hg ((TargetFamily.anchor T) x) (t,retract (φ x t)) ht
lemma Section.contact (hg : Section L B y bg P g y) :
    ∀ᶠ x in m,Contact d ((state g (TargetFamily.anchor T) (Profile.interpolant y T φ d)) x) (φ x) ((re ∘ TargetFamily.place T) x) := by
  have he : Tendsto (fun x => ((TargetFamily.anchor T) x,(re ∘ TargetFamily.place T) x)) m (moving l B) :=
    h.far.prodMk (tendsto_principal.mpr T.lower)
  have hs := origin_curves h
  filter_upwards [hs.regular,hg.retracts.axis h,(hs.reaches he).eventually hg.charts,hs.enter (a:=(TargetFamily.anchor T))] with x hx hr hg he
  rw [he] at hg
  have ha := (request_contact (y:=y) (d:=d) (b:=T.ord x) hx.1 hx.2).through hg.analytic
  exact ha.trans (.axis ha.right hx.1 hr)
lemma Section.packet (hg : Section L B' y bg P g y) :
    SolvedTrace P L bg (TargetFamily.anchor T) m B' y (state g (TargetFamily.anchor T) (Profile.interpolant y T φ d)) (Profile.interpolant y T φ d) ∧ ∀ N,∀ᶠ x in m,RayJets y ((state g (TargetFamily.anchor T) (Profile.interpolant y T φ d)) x) N := by
  obtain ⟨C,hC⟩ := h.seed.recedes
  exact ⟨hg.toCarrier.gaussian h.far hC,fun N => hg.toCarrier.gaussian_rays h.far N⟩
theorem Section.repilot (hg : ∀ B,Section L B y bg P g y) (hd : k+2 ≤ d) :
    (∀ᶠ x in m,Contact (k+2) ((state g (TargetFamily.anchor T) (Profile.interpolant y T φ d)) x) (φ x) ((re ∘ TargetFamily.place T) x)) ∧
    (∀ B',SolvedTrace P L bg (TargetFamily.anchor T) m B' y (state g (TargetFamily.anchor T) (Profile.interpolant y T φ d)) (Profile.interpolant y T φ d)) ∧ ∀ N,∀ᶠ x in m,RayJets y ((state g (TargetFamily.anchor T) (Profile.interpolant y T φ d)) x) N := by
  refine ⟨?_,fun B' => ((hg B').packet h).1,((hg B).packet h).2⟩
  filter_upwards [(hg B).contact h] with x hx
  exact ⟨hx.left,hx.right,fun j hj => hx.agrees j (hj.trans hd)⟩
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamPacket
section -- module Hilbert16.Flags.Intrinsic.RawJumps
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α β Y : Type} {l : Filter α} {f : Frame α} {n q k a : ℕ} {m : Filter β}
  {L : Layout f l n} {A B V p : ℝ} {r : Option ℝ} {T : L.Moving m A B V p r}
  {X : ℕ → β × ℂ → Point n Y} {W : Fin (n+1) → β × ℂ → ℂ} {b : q ≤ n+1}
  {c : ℂ} {U : Tree n Y q}
lemma EdgeDecay.branch (h : T.EdgeDecay W X k U b) (ha : a ≤ q) :
    T.EdgeDecay W X k (U.centralBranch a) (ha.trans b) := by
  induction q with
  | zero =>
    have : a=0 := by omega
    subst a
    rwa [Tree.centralBranch_self]
  | succ q ih =>
    by_cases he : a=q+1
    · subst a;rwa [Tree.centralBranch_self]
    rw [Tree.centralBranch_step U (by omega)]
    exact ih h.2 (by omega)
end Hilbert16.Flags.Layout.Moving
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ}
  {A B C M p q U r ε δ η R : ℝ} {d k t : ℕ} {i : Fin (n+1)}
  {T : L.Roaming m A R U q 0}
  {J : Set (ι→ℂ)} {base : β × ℂ → Point n (ι→ℂ)} {V : Tree n (ι→ℂ) (n+1)}
public def Jumps (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (C A r : ℝ) (V : Tree n (ι→ℂ) (n+1)) :=
  ∀ i : Fin n,∃ e>0,∀ᶠ δ in 𝓝[>] (0:ℝ),Implicit.Rate (D.overlap bg C i.succ A r δ)
    (Complex.re ∘ coord i.succ ∘ D.raw bg i.succ) e
    ((V.centralBranch (i.val+2)).root ∘ D.raw bg i.succ - (V.centralBranch (i.val+1)).root ∘ D.raw bg i.castSucc)
lemma overlap_bind (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (C A r : ℝ) (i : Fin (n+1))
    (η : ℝ) (he : 0 < η) : (𝓝[>] (0:ℝ)).bind (D.overlap bg C i A r) ≤ D.overlap bg C i A r η := by
  intro S hS
  refine eventually_bind.mpr ((TestPath.small_parameters he).mono fun δ hδ => ?_)
  exact (inf_le_inf ((D.sample bg C).part_mono hδ.2) ((D.sample bg C).part_mono hδ.2)) hS
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (H : D.Data bg y M A B p d k)
  (G : D.Bounds bg y A B p U ε d) (hC : C ≤ B) (hR : R ≤ B)
  (hr : 2 ≤ r) (hq : r < q) (hd : r ≤ (d:ℝ)) (hs : ∀ᶠ x in m,T.stage t x ≤ -C)
include h H G hC hR hr hq hd hs
theorem Bounds.jumps {F : Panels n (ι→ℂ)} (hv : F.Fits J V) (hc : V.Clean)
    (hp : T.SidePhase (D.phase bg ε)) (he : T.EdgeDecay (D.phase bg ε) (D.route bg ε base) t V le_rfl) :
    D.Jumps bg C A r V := by
  intro i
  let j := i.succ
  let s := (𝓝[>] (0:ℝ)).bind (D.overlap bg C j A r)
  let W := V.centralBranch (j.val+1)
  have hj : j ≠ 0 := Fin.succ_ne_zero _
  have hl : s ≤ T.flank j t := G.flank_of_overlap h H hC hr hq hd hs hj (D.overlap_bind bg C A r j)
  have hl' := hl.trans (T.flank_later _ (Nat.zero_le _))
  obtain ⟨_,h₁,h₂,h₃⟩ := G.actual_pair (i:=j) h hR H base (.inr rfl)
  rw [previous,if_neg hj,show prev j = i.castSucc by apply Fin.ext;rfl] at h₂
  have hg : Expansion.Decays (T.flank j t) (fun x => (D.phase bg ε j x).re)
      (Tree.crossingError ((D.route bg ε base) (j.val+1)) ((D.route bg ε base) j.val) (D.phase bg ε j) W 0) := (he.branch j.isLt).1
  have hj' : W.Legal J := (Tree.branch_fits hv j.isLt).legal
  have hz : W.Clean := hc.branch j.isLt
  rw [Moving.cut_at_origin hj' hz.1 j,show W.next 0=V.centralBranch j.val from Tree.centralBranch_next _ j.isLt] at hg
  obtain ⟨e,he,hg⟩ := hg
  have ha := hp.large j t
  have hh : ∀ᶠ x in s,0 ≤ (coord j (D.raw bg j x)).re ∧
      ‖W.root (D.raw bg j x)-(V.centralBranch j.val).root (D.raw bg i.castSucc x)‖ ≤
      Real.exp (-(e/2)*(coord j (D.raw bg j x)).re) := by
    filter_upwards [(hg.absorb ha (half_lt_self he)).filter_mono hl,
      (ha.eventually_ge_atTop 0).filter_mono hl,h₁.filter_mono hl',h₂.filter_mono hl',h₃.filter_mono hl']
      with x hx ha hb hc hd
    simp only [Pi.sub_apply,comp_apply,hb,hc,hd] at hx ha
    exact ⟨ha,hx⟩
  refine ⟨e/2,half_pos he,(eventually_bind.mp hh).mono fun δ hh c hce => ?_⟩
  exact hh.mono fun x hx => hx.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hce.le) hx.1))
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Intrinsic.RawJumps
section -- module Hilbert16.Flags.Intrinsic.PacketGap
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d k t a : ℕ} [l.NeBot]
  {L : Layout f l n} {A B p q M : ℝ} {i : Fin (n+1)} {U : Tree n (ι→ℂ) (n+1)}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile n ι} {v : ι→ℂ}
  {φ ψ : β → ℂ → ι→ℂ} {T : L.TargetFamily m B (Y:=ι→ℂ)}
  (h : P.Origin bg y T φ d)
public def JumpPacket (h : P.Origin bg y T φ d) (A p : ℝ) (U : Tree n (ι→ℂ) (n+1)) :=
  ∃ t k : ℕ,∃ ψ : β→ℂ→ι→ℂ,∃ q > p,p ≤ (t:ℝ) ∧ t ≤ k ∧ k+2 ≤ d ∧
    (∀ᶠ x in m,Contact (k+2) (ψ x) (φ x) (T.place x).re) ∧ (h.packet ψ t k).Jumps bg B A q U
variable (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u))
  (hA : 0 ≤ A) (hp : 2 ≤ p)
include hg hs hA hp
theorem Origin.gap_packet (hr : JumpPacket h A p U) (i : Fin (n+1)) (hi : i ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),P.PivotGap bg T U i (T.overlap A p i δ) := by
  obtain ⟨t,k,ψ,q,hq,hu,ht,hd,hc,hm⟩ := hr
  have hw := h.contains_packet hg hc hd ht hs hA hp hq hu
  have hv := h.raw_packet (t:=t) hg hc hd
  induction i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ i =>
    obtain ⟨e,he,hj⟩ := hm i
    obtain ⟨η,hη,hh⟩ := ((TestPath.small_parameters one_pos).and hj).exists
    filter_upwards [TestPath.small_parameters (half_pos hη.1)] with δ hδ
    have hw := hw.overlap (i:=i.succ) hδ.1 (hδ.2.trans_lt (half_lt_self hη.1))
    have hl : T.overlap A p i.succ δ ≤ m := inf_le_left.trans inf_le_left
    unfold PivotGap
    rw [show prev i.succ = i.castSucc by apply Fin.ext;rfl]
    refine ⟨e/2,half_pos he,0,?_⟩
    filter_upwards [hw.eventually (hh _ (half_lt_self he)),(hv i.succ).filter_mono hl,
      (hv i.castSucc).filter_mono hl] with x hx hn hp
    simp only [comp_apply] at hn hp
    simp only [Pi.sub_apply,comp_apply,hn,hp] at hx
    rw [zero_sub,← neg_mul];exact hx
theorem PivotGaps.of_packets {bounds : ℝ → ℝ}
    (hr : ∃ d > 0,∀ {β : Type} {m : Filter β} [m.NeBot] {B : ℝ}
      {T : L.TargetFamily m (bounds B) (Y:=ι→ℂ)} {φ : β→ℂ→ι→ℂ}
      (h : P.Origin bg y T φ d),JumpPacket h A p U) :
    P.PivotGaps L bg y A p U bounds := by
  obtain ⟨d,hd,hh⟩ := hr
  refine ⟨d,hd,fun {β m B} T φ h i hi => ?_⟩
  rcases m.eq_or_neBot with hm|hm
  · refine .of_forall fun δ => ⟨1,one_pos,1,?_⟩
    rw [show T.overlap A p i δ = ⊥ from bot_unique ((inf_le_left.trans inf_le_left).trans_eq hm)]
    simp
  exact h.gap_packet hg hs hA hp (hh h) i hi
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Intrinsic.PacketGap
section -- module Hilbert16.Flags.ContactError
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
namespace Deck
variable {φ ψ ξ : ℂ → ι → ℂ} {z : ℂ} {a : ℝ} {d k : ℕ}
open DiscEstimate
variable {b : ℂ} {ε : ℝ}
theorem Contact.residual (h : Contact k φ ψ z.re) {H : ℂ × (ι→ℂ) → ℂ}
    (ha : AnalyticAt ℂ H ((z.re:ℂ),ψ z.re))
    (he : ∀ᶠ t : ℝ in 𝓝 z.re,H (t,ψ t) = 0)
    (ht : TinySpan (fun t => H (t,φ t)) b d ε z) (hd : d ≤ k+1) :
    ‖b‖ ≤ ε*|z.im|^d := by
  have hg : AnalyticAt ℂ (fun t => H (t,ψ t)) (z.re:ℂ) := ha.comp_of_eq (analyticAt_id.prod h.right) rfl
  have hc (j) (hj : j<d) : iteratedDeriv j (fun t => H (t,φ t)) (z.re:ℂ) = 0 := by
    rw [h.scalar ha (by omega : j ≤ k)]
    have hr : (fun t => H (t,ψ t)) ∘ Complex.ofReal =ᶠ[𝓝 z.re] 0 := he
    have hu := hr.iteratedDeriv_eq (n:=j)
    rw [iteratedDeriv_line (s:=Complex.ofReal) (e:=1) (fun _ => Complex.ofRealCLM.hasDerivAt) hg,
      one_pow,one_mul] at hu
    simpa using hu
  have hz : poly (fun t => H (t,φ t)) z.re d z = 0 := by
    exact Finset.sum_eq_zero fun j hj => by rw [hc j (Finset.mem_range.mp hj),zero_div,mul_zero]
  simpa only [hz,sub_zero] using ht.taylor
theorem TinySpan.transfer {F G : ℂ → ℂ} (ht : TinySpan F b d ε z) (hg : AnalyticAt ℂ G z.re)
    (he : F ∘ Complex.ofReal =ᶠ[𝓝 z.re] G ∘ Complex.ofReal) : TinySpan G b d ε z := by
  have hu (j : ℕ) : iteratedDeriv j F (z.re:ℂ) = iteratedDeriv j G (z.re:ℂ) := by
    have hh := he.iteratedDeriv_eq (n:=j)
    rw [iteratedDeriv_line (s:=Complex.ofReal) (e:=1) (fun _ => Complex.ofRealCLM.hasDerivAt) ht.analytic,
      iteratedDeriv_line (s:=Complex.ofReal) (e:=1) (fun _ => Complex.ofRealCLM.hasDerivAt) hg,one_pow,one_mul,one_mul] at hh
    exact hh
  exact ⟨hg,fun j hj => by rw [← hu];exact ht.coeff j hj,by simpa only [poly,hu] using ht.taylor⟩
end Deck
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ContactError
section -- module Hilbert16.Flags.Intrinsic.RawSpans
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ}
  {A B C M p q U r ε δ η R : ℝ} {d k t : ℕ} {i : Fin (n+1)}
  {T : L.Roaming m A R U q 0}
  {J : Set (ι→ℂ)} {base : β × ℂ → Point n (ι→ℂ)} {V : Tree n (ι→ℂ) (n+1)}
public def Measured (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (C A r : ℝ) (V : Tree n (ι→ℂ) (n+1)) :=
  ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N : ℕ,∀ ρ > 0,∀ᶠ x in D.active bg C i A r δ,∀ g : ℂ → ℂ,
    AnalyticAt ℂ g (x.2.re:ℂ) →
    (∀ᶠ u : ℝ in 𝓝 x.2.re,V.root (L.jointPoint bg (D.a x.1) (u,D.seed x.1 u)) = g u) →
    TinySpan g (V.centerRow i (D.raw bg i x)) N ρ x.2
variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (H : D.Data bg y M A B p d k)
  (G : D.Bounds bg y A B p U ε d) (hC : C ≤ B) (hR : R ≤ B)
  (hr : 2 ≤ r) (hq : r < q) (hd : r ≤ (d:ℝ)) (hs : ∀ᶠ x in m,T.stage t x ≤ -C)
  (he : ε ∈ Ioc (0:ℝ) (1/5))
include h H G hC hR hr hq hd hs he
theorem Bounds.measured (hp : T.Spans (D.route bg ε base) t V 0) : D.Measured bg C A r V := by
  intro i
  obtain ⟨η,hη,hu,ha⟩ := ((TestPath.small_parameters one_pos).and ((hp i).and (G.read h hR H (i:=i)))).exists
  filter_upwards [TestPath.small_parameters (half_pos hη.1)] with δ hδ N ρ hρ
  have hh := G.guarded (i:=i) h H hC hr hq hd hs hδ.1.le (hδ.2.trans_lt (half_lt_self hη.1)) hη
  have hl := hh.trans (T.later (Nat.zero_le _))
  have hx := (hl.trans (T.active_zone i η 0)).trans (h.late hR)
  filter_upwards [(hu N ρ hρ).filter_mono hh,ha.filter_mono hl,(H.axis he).filter_mono hx] with x hu ha hx g hg he
  change ((D.route bg ε base) (i.val+1)) x = D.raw bg i x at ha
  rw [ha,sub_zero] at hu
  refine TinySpan.transfer hu hg ?_
  filter_upwards [(hx (n+1)).2,he] with u hu he
  change V.root (L.jointPoint bg (D.a x.1) (u,D.shift bg ε (n+1) x.1 u))-0 = g u
  change D.shift bg ε (n+1) x.1 u = D.seed x.1 u at hu
  rw [hu,sub_zero,he]
end Hilbert16.Flags.Layout.Deck
end
end -- module Hilbert16.Flags.Intrinsic.RawSpans
section -- module Hilbert16.Flags.Intrinsic.PacketResidual
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d k t a : ℕ} [l.NeBot]
  {L : Layout f l n} {A B p q M : ℝ} {i : Fin (n+1)} {U : Tree n (ι→ℂ) (n+1)}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile n ι} {v : ι→ℂ}
  {φ ψ : β → ℂ → ι→ℂ} {T : L.TargetFamily m B (Y:=ι→ℂ)}
  (h : (P.step v U).Origin bg y T φ d)
public def MeasuredPacket (h : (P.step v U).Origin bg y T φ d) (A p : ℝ) (a : ℕ) :=
  ∃ t k : ℕ,∃ ψ : β→ℂ→ι→ℂ,∃ q > p,p ≤ (t:ℝ) ∧ t ≤ k ∧ a ≤ k ∧ k+2 ≤ d ∧
    (∀ᶠ x in m,Contact (k+2) (ψ x) (φ x) (T.place x).re) ∧
    (∀ᶠ x in m,AnalyticAt ℂ (U.root ∘ L.jointPoint bg (T.anchor x)) (((T.place x).re:ℂ),φ x (T.place x).re)) ∧
    (h.previous.packet ψ t k).Measured bg B A q U
variable (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u))
  (hA : 0 ≤ A) (hp : 2 ≤ p)
include hg hs hA hp
theorem Origin.measured (hr : MeasuredPacket h A p a) (i : Fin (n+1)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in T.part A p i δ,
      ‖(U.centralBranch (i.val+1)).root (P.regained bg T i x)‖ ≤ T.heightPow a x := by
  obtain ⟨t,k,ψ,q,hq,hu,ht,ha,hd,hc,hn,hm⟩ := hr
  let W := h.previous.packet ψ t k
  have hw := h.previous.contains_packet hg hc hd ht hs hA hp hq hu
  have hv := h.previous.raw_packet (t:=t) hg hc hd i
  obtain ⟨η,hη,hh⟩ := ((TestPath.small_parameters one_pos).and (hm i)).exists
  filter_upwards [TestPath.small_parameters (half_pos hη.1)] with δ hδ
  have he := hw i δ η hδ.1 (hδ.2.trans_lt (half_lt_self hη.1))
  have hl : T.part A p i δ ≤ m := inf_le_left
  filter_upwards [he.eventually (hh (a+3) 1 one_pos),hc.filter_mono hl,hn.filter_mono hl,
      hv.filter_mono hl,h.equation.filter_mono hl] with x hx hc hn hv he
  let H := U.root ∘ L.jointPoint bg (T.anchor x)
  have hb : AnalyticAt ℂ (fun z => H (z,ψ x z)) ((T.place x).re:ℂ) :=
    hn.comp_of_eq (analyticAt_id.prod hc.left) (by simp [hc.base])
  have hz := hx _ hb (.of_forall fun u => show H (u,predict t (ψ x) u)=H (u,ψ x u) by rw [predict_axis])
  change W.raw bg i (T.select x) = _ at hv
  have hs : TinySpan (fun z => H (z,ψ x z)) (U.centerRow i (W.raw bg i (T.select x))) (a+3) 1 (T.place x) := hz
  have hh := hc.residual hn he hs (by omega)
  rw [one_mul,hv,← Tree.centralBranch_row] at hh
  exact hh
theorem Residual.of_packets {bounds : ℝ → ℝ}
    (hr : ∀ a,∃ d > 0,∀ {β : Type} {m : Filter β} [m.NeBot] {B : ℝ}
      {T : L.TargetFamily m (bounds B) (Y:=ι→ℂ)} {φ : β→ℂ→ι→ℂ}
      (h : (P.step v U).Origin bg y T φ d),MeasuredPacket h A p a) :
    P.Residual L bg y A p v U bounds := by
  intro a
  obtain ⟨d,hd,hh⟩ := hr a
  refine ⟨d,hd,fun {β m B} T φ h i => ?_⟩
  rcases m.eq_or_neBot with hm|hm
  · exact .of_forall fun δ => by rw [show T.part A p i δ = ⊥ from bot_unique (inf_le_left.trans_eq hm)];simp
  exact h.measured hg hs hA hp (hh h) i
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Intrinsic.PacketResidual
section -- module Hilbert16.Flags.Intrinsic.PacketGuards
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck DiscEstimate Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d k t a : ℕ} [l.NeBot]
  {L : Layout f l n} {A B p q M : ℝ} {i : Fin (n+1)} {U : Tree n (ι→ℂ) (n+1)}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile n ι} {v : ι→ℂ}
  {φ ψ : β → ℂ → ι→ℂ} {T : L.TargetFamily m B (Y:=ι→ℂ)}
  (h : P.Origin bg y T φ d)
variable {W : L.Deck m ι}
public def Checked (P : Profile n ι) (W : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (y : ι→ℝ) (B A p : ℝ) (v : ι→ℂ) (U : Tree n (ι→ℂ) (n+1)) :=
  ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
    (∃ H : Site L i (W.raw bg i) Prod.snd (W.active bg B i A p δ),Active H bg (lift y)) ∧
    (P.step v U).Guarded L bg i (W.raw bg i) Prod.snd (W.active bg B i A p δ) ∧
    ∃ C ≥ (0:ℝ),∀ᶠ x in W.active bg B i A p δ,‖P.speed L bg i v (W.raw bg i x)‖ ≤ C
theorem Checked.of_deck (H : W.Data bg y M A B p d k)
    (hr : ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
      (P.step v U).Guarded L bg i (W.raw bg i) Prod.snd (W.active bg B i A p δ) ∧
      ∃ C ≥ (0:ℝ),∀ᶠ x in W.active bg B i A p δ,‖P.speed L bg i v (W.raw bg i x)‖ ≤ C) :
    P.Checked W bg y B A p v U := fun i => H.site.and (hr i)
public def CheckedPacket (h : P.Origin bg y T φ d) (A p : ℝ) (v : ι→ℂ) (U : Tree n (ι→ℂ) (n+1)) :=
  ∃ t k : ℕ,∃ ψ : β→ℂ→ι→ℂ,∃ q > p,p ≤ (t:ℝ) ∧ t ≤ k ∧ k+2 ≤ d ∧
    (∀ᶠ x in m,Contact (k+2) (ψ x) (φ x) (T.place x).re) ∧ P.Checked (h.packet ψ t k) bg y B A q v U
omit [l.NeBot] in
theorem Guarded.bot {z : β → Point n (ι→ℂ)} {u : β → ℂ} : P.Guarded L bg i z u ⊥ := by
  induction P with
  | empty => trivial
  | step _ _ _ ih =>
    exact ⟨ih,⟨.holo (fun _ => 0),fun _ => ⟨1,one_pos,1,by simp⟩⟩,1,(DiscEstimate.window one_ne_zero).some,by simp⟩
omit [l.NeBot] in
theorem Inspected.bot (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y)) : P.Inspected bg T i v U y ⊥ := by
  refine ⟨⟨⟨tendsto_bot,fun _ => by simp⟩,⟨by simp,fun _ _ => ⟨0,by simp⟩,tendsto_bot,hg⟩⟩,Guarded.bot,0,le_rfl,by simp⟩
variable (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u))
  (hA : 0 ≤ A) (hp : 2 ≤ p)
include hg hs hA hp
theorem Origin.checked_packet (hr : CheckedPacket h A p v U) (i : Fin (n+1)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),P.Inspected bg T i v U y (T.part A p i δ) := by
  obtain ⟨t,k,ψ,q,hq,hu,ht,hd,hc,hm⟩ := hr
  have hw := h.contains_packet hg hc hd ht hs hA hp hq hu
  have hv := h.raw_packet (t:=t) hg hc hd i
  obtain ⟨η,hη,⟨H,hh⟩,hg',C,hC,hb⟩ := ((TestPath.small_parameters one_pos).and (hm i)).exists
  filter_upwards [TestPath.small_parameters (half_pos hη.1)] with δ hδ
  have he := hw i δ η hδ.1 (hδ.2.trans_lt (half_lt_self hη.1))
  have hv := hv.filter_mono (show T.part A p i δ ≤ m from inf_le_left)
  refine ⟨⟨_,reindex_active he hv .rfl hh⟩,Guarded.reindex he hv .rfl hg',C,hC,?_⟩
  filter_upwards [he.eventually hb,hv] with x hx hv
  rw [← hv];exact hx
theorem Revisits.of_packets {bounds : ℝ → ℝ}
    (hr : ∃ d > 0,∀ {β : Type} {m : Filter β} [m.NeBot] {B : ℝ}
      {T : L.TargetFamily m (bounds B) (Y:=ι→ℂ)} {φ : β→ℂ→ι→ℂ}
      (h : P.Origin bg y T φ d),CheckedPacket h A p v U) :
    P.Revisits L bg y A p v U bounds := by
  obtain ⟨d,hd,hh⟩ := hr
  refine ⟨d,hd,fun {β m B} T φ h i => ?_⟩
  rcases m.eq_or_neBot with hm|hm
  · exact .of_forall fun δ => by
      rw [show T.part A p i δ = ⊥ from bot_unique (inf_le_left.trans_eq hm)]
      exact Inspected.bot hg
  exact h.checked_packet hg hs hA hp (hh h) i
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Intrinsic.PacketGuards
section -- module Hilbert16.Flags.ProfileCoordinate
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
public def coordRow (j : ι) (x : (Point n (ι → ℂ))) := x.2 j
theorem coordRow_sense (v : (Point n (ι → ℂ))) (j : ι) (x : (Point n (ι → ℂ))) : Response.sense L bg v (coordRow j) x = v.2 j := by
  change deriv (fun t : ℝ => x.2 j + t • (v.2 j)) 0 = _
  simpa using (((hasDerivAt_id (0:ℝ)).smul_const (v.2 j)).const_add (x.2 j)).deriv
theorem coordRow_tangent (T : GraphTangent n ι) (j : ι) :
    T.sense L bg (q+1) (coordRow j) = T.row q j := by
  ext x
  simp [GraphTangent.sense,coordRow_sense,Pi.single_apply]
public def Coordinate (E : Tree n ((ι → ℂ)) (n+1)) (j : ι) :=
  E.Clean ∧ E.centerValue = (fun b => b j) ∧
    ∀ i : Fin (n+1),(E.centralBranch (i.val+1)).root = coordRow j
variable {J K : Set (ι→ℂ)} {C H : L.Register bg y} {j : ι} {E : Tree n (ι→ℂ) (n+1)}
theorem Coordinate.carry (he : Coordinate E j) (hd : C.panel.Fits J E)
    (ht : C.panel.Transports H.panel J K (n+1)) :
    ∃ U,H.panel.Fits K U ∧ Coordinate U j := by
  obtain ⟨U,hu,h₁,_,h₂⟩ := ht _ hd
  obtain ⟨hc,hy,h₂⟩ := h₂ he.1
  exact ⟨U,hu,hc,hy.trans he.2.1,fun i => (h₂.branch h₁ i.isLt).trans (he.2.2 i)⟩
theorem Coordinate.velocity (he : Coordinate E j)
    (A : (P.motion L bg v).Derivative L bg E C J) (i : Fin (n+1)) (x : (Point n (ι → ℂ))) :
    (A.tree.centralBranch (i.val+1)).root x = P.speed L bg i v x j := by
  rw [A.rows _ i.isLt,GraphTangent.partialRow,he.2.2,coordRow_tangent];rfl
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileCoordinate
section -- module Hilbert16.Flags.ProfileControl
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
open DiscEstimate
variable {J K : Set (ι→ℂ)} {C H : L.Register bg y} {j : ι} {E : Tree n (ι→ℂ) (n+1)}
    {a : ℂ} {W : Window a} {S : Set ℂ} {ξ : Sight L bg y i}
theorem inside_test (h : C.Inside S D) (hs : ξ ∈ C.active i) :
    ∀ᶠ δ in ((𝓝[>] (0:ℝ))),∀ᶠ x in ξ.region δ,(Tree.root (D.centralBranch (i.val+1))) (ξ.point x) ∈ S := by
  have ht := (GraphTangent.inside_branch h i.isLt).1 i rfl ξ hs
  filter_upwards [ht] with δ hδ
  obtain ⟨_,hK,_,hK'⟩ := hδ
  exact hK'.mono fun _ h => hK h
public def SafeAt (P : Profile n ι) (C : L.Register bg y) (v : ((ι → ℂ))) (D : Tree n ((ι → ℂ)) (n+1)) :=
  ∀ i,∀ ξ ∈ C.active i,∀ᶠ δ in ((𝓝[>] (0:ℝ))),
    (∃ S,samples L i ξ.point ξ.place bg (D.centralBranch (i.val+1)).root S (ξ.region δ)) ∧
      ∃ a,∃ W : Window a,∀ᶠ x in ξ.region δ,P.slope L bg v D i (ξ.point x) ∈ safe W
theorem safeAt_of_derivative (hd : C.panel.Fits J D) (A : (P.motion L bg v).Derivative L bg D H K)
    (hh : C.Inside (safe W) A.tree) : P.SafeAt C v D := by
  intro i ξ hs
  have hf := C.fields_at.mp (Tree.branch_fits hd i.isLt).root ξ hs
  have ht := inside_test hh hs
  rw [A.rows _ i.isLt] at ht
  exact hf.and (ht.mono fun _ hv => ⟨_,W,hv⟩)
public def Safety (P : Profile n ι) (C : L.Register bg y) :=
  P.Each fun Q w U => Q.SafeAt C w U
theorem Safety.guarded (h : P.Safety C) (hs : ξ ∈ C.active i) :
    ∀ᶠ δ in ((𝓝[>] (0:ℝ))),P.Guarded L bg i ξ.point ξ.place (ξ.region δ) := by
  induction P with
  | empty => exact .of_forall fun _ => trivial
  | step Q w U ih => exact (ih h.1).and (h.2 i ξ hs)
public def Limited (P : Profile n ι) (C : L.Register bg y) (v : ((ι → ℂ))) :=
  ∃ M ≥ (0:ℝ),∀ i,∀ ξ ∈ C.active i,∀ᶠ δ in ((𝓝[>] (0:ℝ))),∀ᶠ x in ξ.region δ,‖P.speed L bg i v (ξ.point x)‖ ≤ M
theorem limited_of_derivatives {U : ι → Tree n (ι→ℂ) (n+1)}
    (hc : ∀ j,Coordinate (U j) j) (A : ∀ j,(P.motion L bg v).Derivative L bg (U j) H K)
    (hh : ∀ j,C.Inside {z | ‖z‖ < M} (A j).tree) (hm : 0 ≤ M) : P.Limited C v := by
  refine ⟨M,hm,fun i ξ hs => ?_⟩
  have ht := eventually_all.mpr (fun j => inside_test (hh j) hs)
  filter_upwards [ht] with δ hδ
  filter_upwards [eventually_all.mpr hδ] with x hx
  refine (pi_norm_le_iff_of_nonneg hm).mpr fun j => ?_
  rw [← (hc j).velocity (A j)]
  exact (hx j).le
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileControl
section -- module Hilbert16.Flags.ProfileChecked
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
open DiscEstimate
variable {J K : Set (ι→ℂ)} {C H : L.Register bg y} {j : ι} {E : Tree n (ι→ℂ) (n+1)}
    {a : ℂ} {W : Window a} {S : Set ℂ} {ξ : Sight L bg y i}
theorem Safety.checked [l.NeBot] {Z : L.Deck m ι} {d k : ℕ}
    (h : (P.step v D).Safety C) (hv : P.Limited C v)
    (hd : Z.Data bg y M A B p d k) (ht : ∀ i,hd.sight i ∈ C.active i) :
    P.Checked Z bg y B A p v D := by
  obtain ⟨b,hb,hv⟩ := hv
  refine .of_deck hd fun i => ?_
  filter_upwards [h.guarded (ht i),hv i _ (ht i)] with δ hg hv
  exact ⟨hg,b,hb,hv⟩
public def Checks (P : Profile n ι) (C : L.Register bg y) (v : ((ι → ℂ))) (D : Tree n ((ι → ℂ)) (n+1)) :=
  (P.step v D).Safety C ∧ P.Limited C v
theorem Checks.packet [l.NeBot] (h : P.Checks C v D)
    {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ ψ : β → ℂ → ι→ℂ} {d k t e : ℕ} {p' : ℝ}
    (ho : P.Origin bg y T φ d) (hq : p < p') (hp : p ≤ (t:ℝ)) (ht : t ≤ k) (hk : k+2 ≤ d)
    (hc : ∀ᶠ x in m,Deck.Contact (k+2) (ψ x) (φ x) (T.place x).re)
    (hd : (ho.packet ψ t k).Data bg y M A B p' t e) (hg : ∀ i,hd.sight i ∈ C.active i) :
    CheckedPacket ho A p v D :=
  ⟨t,k,ψ,p',hq,hp,ht,hk,hc,h.1.checked h.2 hd hg⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileChecked
section -- module Hilbert16.Flags.SeamTestsProfile
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
open Layout.Deck Metric
variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : β→ℝ}
    {ha : Tendsto a m l} {T : L.Roaming m A R₀ U q 0}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y')} {E' : Set (TestPath.FixedSet L bg y')}
variable {s : ℝ} {i : Fin (n+1)}
public def EdgeTest (S : Set (Deck.SampleSet L bg y')) (E' : Set (TestPath.FixedSet L bg y'))
    (D : Tree n ((ι → ℂ)) (n+1)) (A R₀ U : ℝ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {q : ℝ} (T : L.Roaming m A R₀ U q 0)
    {W : Fin (n+1)→β × ℂ→ℂ} {X : ℕ→β × ℂ→Point n ((ι → ℂ))},
    Tendsto T.a m l → T.OutwardTest (Outward.mixed S E') W X → T.EdgeDecay W X 0 D le_rfl
lemma EdgeTest.eventually (hc : L.FreezeContext M y' bg) (hU : 2 ≤ U) (h : ((Outward.single S E')).panel.Fits J D) (R₀ : ℝ) :
    ∀ᶠ A in atTop,EdgeTest S E' D A R₀ U := by
  filter_upwards [Outward.common_decay (S:=Outward.mixed S E') hc hU h le_rfl R₀] with A h
  obtain ⟨V,hV,h⟩ := h
  intro β m _ q T W₁ X₁ ha hh
  exact h T (ha.eventually hV) hh
public def back (B : ℝ) (D : Tree n ((ι → ℂ)) (n+1)) := B+10*(2*D.trimCost+1:ℕ)+1
omit [Fintype ι] [l.NeBot] in
lemma back_stage (h : back B D ≤ R₀) (ht : T.d=(fun _ => -R₀+1)) (x : β) :
    T.stage (2*D.trimCost+1) x ≤ -B := by
  unfold back at h
  rw [Moving.stage,ht];dsimp
  linarith
lemma Accepts.test {hU : 2 ≤ U} (hp : (Accepts L bg P g b y y' S E') M A B₀ p R₀ U q r k N hU)
    (hg : Carrier L B₀ y bg P g y') (ha : AnalyticAt ℂ b (lift y)) (hj : b ⁻¹' J ∈ 𝓝 (lift y))
    (hs : R₀+2≤B₀) (hu : 2≤q) (hq : q<U) (hw : U<p)
    (hf : ((Outward.single S E')).panel.Fits J D) (hc : D.Cleared J 0) (hD : back B D ≤ R₀)
    (hφ : EdgeTest S E' D A R₀ U) (he : Agreement (moving l B) y (field L bg g D) H) (d : ℕ) :
    Traces L B y H (D.centerValue ∘ b) d := by
  intro β m _ a Q ha' hB _ hQ
  have hv (B : ℝ) := Pilot.gaussian (B:=B) hQ
  obtain ⟨ht,hx⟩ := hp ha' hv
  obtain ⟨ε,T,h₀,h⟩ := hx.voyage hs hu hq hw (hg.gaussian_rays ha' (r+2)) (lt_add_one (-R₀))
  have hb := hB.mono (fun x hx => (back_stage hD h₀ x).trans hx)
  exact ⟨J,D,A,R₀,U,q,some 0,T,_,_,h.trace (hv _) hg hB hb he,
    h.traversal hf (hv _) ha hj,hc,h.side,hφ T (ha'.congr' ((seam_anchors h.site).mono fun _ h => h.symm)) h.outward⟩
public def OpenTests (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (P : Profile n ι)
    (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) (b : ((ι → ℂ))→((ι → ℂ))) (y y' : ι→ℝ)
    (S : Set (Deck.SampleSet L bg y')) (E' : Set (TestPath.FixedSet L bg y')) :=
  ∀ R₁,∃ R₀≥R₁,∃ U q : ℝ,∃ hU : 2≤U,2≤q ∧ q<U ∧
    ∃ᶠ A in atTop,∃ M B₀ p : ℝ,∃ r k N,R₀+2≤B₀ ∧ U<p ∧ Accepts L bg P g b y y' S E' M A B₀ p R₀ U q r k N hU
theorem OpenTests.survey (h : OpenTests L bg P g b y y' S E')
    (hc : L.FreezeContext M y' bg) (hg : ∀ B,Carrier L B y bg P g y')
    (ha : AnalyticAt ℂ b (lift y)) (hj : b ⁻¹' J ∈ 𝓝 (lift y)) (B : ℝ) :
    Survey L B y bg g b (Outward.single S E') J := by
  intro D hD hE H he N
  obtain ⟨R₀,hR,U,q,hU,hq,hu,hh⟩ := h (back B D)
  obtain ⟨A,⟨M',B',p,r,k,n',hB,hp,ht⟩,hv⟩ := (hh.and_eventually (EdgeTest.eventually hc hU hD R₀)).exists
  exact ⟨N,le_rfl,Accepts.test ht (hg B') ha hj hB hq hu hp hD (clean_cleared hE hD.legal) hR hv he N⟩
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamTestsProfile
section -- module Hilbert16.Flags.SeamChecked
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
open Layout.Deck Metric
variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : β→ℝ}
    {ha : Tendsto a m l} {T : L.Roaming m A R₀ U q 0}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y')} {E' : Set (TestPath.FixedSet L bg y')}
variable {s : ℝ} {i : Fin (n+1)}
variable {D₀ : L.Deck m ι} {δ : ℝ} {w₁ : ι→ℂ}
omit [Fintype ι] [l.NeBot] in
lemma active_back (hB : B≤B₀) : D₀.active bg B i A p δ ≤ D₀.active bg B₀ i A p δ := by
  refine inf_le_inf (late.mono hB) (principal_mono.mpr ?_)
  intro x hx
  have hr := hx.1.1.1
  refine ⟨⟨⟨(neg_le_neg hB).trans hr,hx.1.1.2⟩,hx.1.2⟩,fun j hj h => ?_⟩
  exact hx.2 j hj ⟨⟨hr,h.1.2⟩,h.2⟩
omit [l.NeBot] in
lemma checked_back (h : P.Checked D₀ bg y' B₀ A p w₁ D) (hB : B≤B₀) : P.Checked D₀ bg y' B A p w₁ D := by
  intro i
  filter_upwards [h i] with δ hi
  obtain ⟨⟨H₀,hH⟩,hg,C,hC,hv⟩ := hi
  have hr := active_back (D₀:=D₀) (bg:=bg) (i:=i) (A:=A) (p:=p) (δ:=δ) hB
  have hk := tendsto_id.mono_left hr
  exact ⟨⟨Profile.reindex_site hk .rfl .rfl H₀,Profile.reindex_active hk .rfl .rfl hH⟩,
    hg.reindex hk .rfl .rfl,C,hC,hv.filter_mono hr⟩
lemma Access.check {hU : 2 ≤ U}
    {ht : ((restored P L bg a ha r k (state g a φ) φ)).Data bg y' M A B₀ p r N}
    (h : Access (restored P L bg a ha r k (state g a φ) φ) (base L bg a φ b) ht R₀ U q hU S E') (hc : P.Checks (Outward.single S E') w₁ D) (hB : B≤B₀) :
    P.Checked (restored P L bg a ha r k (state g a φ) φ) bg y' B A p w₁ D := by
  have ht' := ((ht.packet (base L bg a φ b)).accepted (TestPath.FixedSet.register E') h.sample).1
  exact checked_back (hc.1.checked hc.2 ht ht') hB
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamChecked
section -- module Hilbert16.Flags.SeamReports
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
open Layout.Deck Metric
variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : β→ℝ}
    {ha : Tendsto a m l} {T : L.Roaming m A R₀ U q 0}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y')} {E' : Set (TestPath.FixedSet L bg y')}
variable {s : ℝ} {i : Fin (n+1)}
variable {u' : ℝ} {U₁ : ι→ℂ}
variable [m.NeBot]
    {ht : (restored P L bg a ha r k (state g a φ) φ).Data bg y' M A B₀ p r N}
    (h : Voyage (restored P L bg a ha r k (state g a φ) φ) (base L bg a φ b) ht T ε S E')
include h
omit [m.NeBot] in
lemma Voyage.analytic (hp : Pilot m B₀ y φ) (hg : Section L B₀ y bg P g y')
    (hh : Hol (moving l B₀) y L bg g D.root) :
    ∀ᶠ x in T.points 0 (T.zone 0),AnalyticAt ℂ (Moving.sectionAt x.1 (D.root ∘ (route (restored P L bg a ha r k (state g a φ) φ) bg ε (base L bg a φ b)) (n+1))) (x.2.re:ℂ) := by
  let u : β × ℂ→ℝ := re ∘ Prod.snd
  let b' := a ∘ (Prod.fst : β × ℂ → β)
  have he : Tendsto (fun z => (b' z,u z)) (late m B₀) (moving l B₀) :=
    (ha.comp late.far).prodMk (tendsto_principal.mpr late.low)
  have hs : Curves (late m B₀) u (φ ∘ Prod.fst) y 0 := ⟨hp.seam.regular,hp.seam.limit,fun j hj _ => hp.seam.jets j hj⟩
  have hv := (hs.reaches he).eventually (hg.charts.analytic hh)
  rw [route_last]
  refine Filter.Eventually.filter_mono (h.site.late h.back) ?_
  filter_upwards [hv,hs.enter (a:=b'),hp.seam.regular,ht.rows.germ (hg.toCarrier.seam ha hp.seam)] with x hv he hφ hr
  rw [he] at hv
  have hu : AnalyticAt ℂ (readArc (field L bg g D) a φ x.1) (x.2.re:ℂ) := hv.comp_of_eq (analyticAt_id.prod hφ.1) rfl
  refine hu.congr ?_
  filter_upwards [hr] with z hz
  exact congrArg (fun w => D.root (L.jointPoint bg (a x.1) (z,w))) hz.symm
lemma Voyage.reports (hf : ((Outward.single S E')).panel.Fits J D) (hc : D.Clean) (hp : Pilot m B₀ y φ)
    (hg : Section L B₀ y bg P g y') (hh : Hol (moving l B₀) y L bg g D.root)
    (hb : AnalyticAt ℂ b (lift y)) (hj : b ⁻¹' J ∈ 𝓝 (lift y))
    (he : EdgeTest S E' D A R₀ U)
    (hz : T.Pilot (fun x => D.centerValue (b (φ x.1 x.2))) 0)
    (hB : B≤B₀) (hu : 2≤u') (hq : u' < q) (hr : u' ≤ (r:ℝ))
    (hs : ∀ᶠ x in m,T.stage (2*D.trimCost+1) x ≤ -B) :
    ((restored P L bg a ha r k (state g a φ) φ)).Measured bg B A u' D ∧ ((restored P L bg a ha r k (state g a φ) φ)).Jumps bg B A u' D := by
  have ht' := h.traversal hf hp hb hj
  have ha' := ha.congr' ((seam_anchors h.site).mono fun _ h => h.symm)
  have he' := he T ha' h.outward
  have hsp := ht'.spans (clean_cleared hc hf.legal) h.side he' hz (h.analytic hp hg hh)
  exact ⟨h.bounds.measured h.site ht hB h.back hu hq hr hs h.small hsp,
    h.bounds.jumps h.site ht hB h.back hu hq hr hs hf hc h.side (he'.later (Nat.zero_le _))⟩
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamReports
section -- module Hilbert16.Flags.SeamConditions
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {φ : β→ℂ→ι→ℂ} {N : ℕ}
open Layout.Deck Metric
variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : ℝ}
    {ha : Tendsto a m l}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
variable {s : ℝ} {i : Fin (n+1)}
variable {u' : ℝ} {U₁ : ι→ℂ}
variable {T : L.TargetFamily m B (Y:=ι→ℂ)}
omit [l.NeBot] in
lemma Hol.origin (hh : Hol (moving l B) y L bg g D.root) (hg : Retracts L bg P g)
    (h : P.Origin bg y T φ d) :
    ∀ᶠ x in m,AnalyticAt ℂ (D.root ∘ L.jointPoint bg (T.anchor x)) (((T.place x).re:ℂ),φ x (T.place x).re) := by
  have he : Tendsto (fun x => (T.anchor x,(T.place x).re)) m (moving l B) :=
    h.far.prodMk (tendsto_principal.mpr T.lower)
  have hs := origin_curves h
  filter_upwards [(hs.reaches he).eventually hh,hs.enter (a:=T.anchor),hg.axis h] with x hx he hr
  rw [output,he] at hx
  change AnalyticAt ℂ (D.root ∘ L.jointPoint bg (T.anchor x)) (((T.place x).re:ℂ),g (T.anchor x) ((T.place x).re,φ x (T.place x).re)) at hx
  have hr' := mem_of_mem_nhds hr
  simp only [Function.comp_apply] at hr'
  rwa [hr'] at hx
public structure Pivotal (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (P : Profile n ι)
    (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) (b : ((ι → ℂ))→((ι → ℂ))) (y v : ι→ℝ)
    (S : Set (Deck.SampleSet L bg y)) (E' : Set (TestPath.FixedSet L bg y))
    (J : Set ((ι → ℂ))) (D : Tree n ((ι → ℂ)) (n+1)) : Prop where
  sections : ∀ B,Section L B y bg P g y
  analytic : ∀ B,Hol (moving l B) y L bg g D.root
  terminal : AnalyticAt ℂ b (lift y)
  targets : b ⁻¹' J ∈ 𝓝 (lift y)
  fits : (Outward.single S E').panel.Fits J D
  clean : D.Clean
  zero : D.centerValue (b (lift y))=0
  tests : P.Checks (Outward.single S E') (lift v) D
lemma Pivotal.packet [m.NeBot] (hv : Pivotal L bg P g b y v S E' J D)
    (hu : 2 ≤ u) (hu' : u+1 < q) (hq : q < U) {hU : 2 ≤ U} (hp : U < p)
    (hb : back B D ≤ R₀) (hs : R₀+2 ≤ B₀) (hd : k+2 ≤ d)
    (ht : (Accepts L bg P g b y y S E') M A B₀ p R₀ U q r k N hU) (he : EdgeTest S E' D A R₀ U)
    (h : P.Origin bg y T φ d) :
    u ≤ (r:ℝ) ∧ (∀ᶠ x in m,Contact (k+2) ((state g (TargetFamily.anchor T) (Profile.interpolant y T φ d)) x) (φ x) (T.place x).re) ∧
      P.Checked (h.packet (state g (TargetFamily.anchor T) (Profile.interpolant y T φ d)) r k) bg y B A p (lift v) D ∧
      (h.packet (state g (TargetFamily.anchor T) (Profile.interpolant y T φ d)) r k).Measured bg B A (u+1) D ∧ (h.packet (state g (TargetFamily.anchor T) (Profile.interpolant y T φ d)) r k).Jumps bg B A (u+1) D := by
  obtain ⟨hc,_,hg⟩ := Section.repilot h hv.sections hd
  obtain ⟨C,hC⟩ := h.seed.recedes
  have hh (B : ℝ) := Pilot.gaussian (B:=B) hC
  obtain ⟨hd,hx⟩ := ht h.far hh
  obtain ⟨ε,T',h₀,ht'⟩ := hx.voyage hs (by linarith) hq hp (hg (r+2)) (lt_add_one (-R₀))
  have ha : AnalyticAt ℂ (D.centerValue ∘ b) (lift y) := by
    rw [Tree.center_array]
    exact (hv.fits.legal.analytic_array _ _ (show lift y ∈ b ⁻¹' J from mem_of_mem_nhds hv.targets)).comp hv.terminal
  have hz := hC.pilot T' ha
  simp only [Function.comp_apply,hv.zero] at hz
  have hB : B ≤ B₀ := by
    unfold back at hb
    have hN := Nat.cast_nonneg (α:=ℝ) (2*D.trimCost+1)
    linarith
  have hr : u+1 ≤ (r:ℝ) := by linarith [hd.room]
  refine ⟨by linarith,hc,hx.check hv.tests hB,?_⟩
  exact ht'.reports hv.fits hv.clean (hh _) (hv.sections _) (hv.analytic _)
    hv.terminal hv.targets he hz hB (by linarith) hu' hr (.of_forall (back_stage hb h₀))
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamConditions
section -- module Hilbert16.Flags.SeamPrepared
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {φ : β→ℂ→ι→ℂ} {N : ℕ}
open Layout.Deck Metric
variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : ℝ}
    {ha : Tendsto a m l}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
variable {s : ℝ} {i : Fin (n+1)}
variable {u' : ℝ} {U₁ : ι→ℂ}
public def Adequate (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (P : Profile n ι)
    (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) (b : ((ι → ℂ))→((ι → ℂ))) (y : ι→ℝ)
    (S : Set (Deck.SampleSet L bg y)) (E' : Set (TestPath.FixedSet L bg y)) (M : ℝ) :=
  ∀ R₀ q : ℝ,2 ≤ q → ∃ U > q, ∃ p > U, ∃ B₀ ≥ R₀+2, ∃ N : ℕ, ∃ hU : 2 ≤ U,
    ∀ᶠ A in atTop,∃ r : ℕ,∀ᶠ k in atTop,Accepts L bg P g b y y S E' M A B₀ p R₀ U q r k N hU
public def StableTests (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (P : Profile n ι)
    (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) (b : ((ι → ℂ))→((ι → ℂ))) (y : ι→ℝ)
    (S : Set (Deck.SampleSet L bg y)) (E' : Set (TestPath.FixedSet L bg y)) (M : ℝ) :=
  ∀ R₀ q : ℝ,2 ≤ q → ∃ U > q, ∃ p > U, ∃ B₀ ≥ R₀+2, ∃ N : ℕ, ∃ hU : 2 ≤ U,p ≤ (N:ℝ) ∧
    ∀ᶠ A in atTop,∀ᶠ r in atTop,∀ᶠ k in atTop,Stability L bg P g b y y S E' M A B₀ p R₀ U q r k N hU
theorem StableTests.adequate (h : StableTests L bg P g b y S E' M) (hc : L.FreezeContext M y bg)
    (hg : ∀ B,Carrier L B y bg P g y) (hp : Prepared P L bg y) (hr : P.Reflects y) :
    Adequate L bg P g b y S E' M := by
  intro R₀ q hq
  obtain ⟨U,hU,p,hp',B,hB,N,hu,hN,hs⟩ := h R₀ q hq
  refine ⟨U,hU,p,hp',B,hB,N,hu,?_⟩
  filter_upwards [hs,hp.data hc hr B p (hu.trans hp'.le) N hN] with A hs hd
  obtain ⟨r,hs,hd⟩ := (hs.and hd).exists
  refine ⟨r,?_⟩
  filter_upwards [hs,hd] with k hs hd
  intro β m _ a ha φ hφ
  have hv := hd ha ((hg (B+2)).fromPilot (hφ _) ha).1
  exact ⟨hv,hs ha hφ hv⟩
omit [l.NeBot] in
theorem Adequate.opens (h : Adequate L bg P g b y S E' M) : OpenTests L bg P g b y y S E' := by
  intro R₀
  obtain ⟨U,hU,p,hp,B₀,hB,N,hu,hs⟩ := h R₀ 2 le_rfl
  refine ⟨R₀,le_rfl,U,2,hu,le_rfl,hU,Filter.Eventually.frequently ?_⟩
  filter_upwards [hs] with A hs
  obtain ⟨r,hs⟩ := hs
  obtain ⟨k,hk⟩ := hs.exists
  exact ⟨M,B₀,p,r,k,N,hB,hp,hk⟩
theorem Pivotal.prepared (hv : Pivotal L bg P g b y v S E' J D) (hc : L.FreezeContext M y bg)
    (h : Adequate L bg P g b y S E' M) : PivotPrepared P L bg y (lift v) D := by
  intro B u hu
  obtain ⟨U,hq,p,hp,B₀,hB,N,hU,hs⟩ := h (back B D) (u+2) (by linarith)
  have hu' : u+1 < u+2 := by linarith
  filter_upwards [hs,EdgeTest.eventually hc hU hv.fits (back B D),eventually_ge_atTop (0:ℝ)] with A hs he hA
  obtain ⟨r,hs⟩ := hs
  obtain ⟨k,ht,hk⟩ := (hs.and (eventually_ge_atTop r)).exists
  refine ⟨Profile.Revisits.of_packets hc.analytic hc.symm hA hu ?_,
    Profile.Residual.of_packets hc.analytic hc.symm hA hu ?_,Profile.PivotGaps.of_packets hc.analytic hc.symm hA hu ?_⟩
  · refine ⟨k+2,by omega,?_⟩
    intro β m _ B' T φ hh
    obtain ⟨h₀,h₁,h₂,_⟩ := hv.packet hu hu' hq hp le_rfl hB le_rfl ht he hh
    exact ⟨r,k,_,p,by linarith,h₀,hk,le_rfl,h₁,h₂⟩
  · intro a
    obtain ⟨k,ht,hk,ha⟩ := (hs.and ((eventually_ge_atTop r).and (eventually_ge_atTop a))).exists
    refine ⟨k+2,by omega,?_⟩
    intro β m _ B' T φ hh
    obtain ⟨h₀,h₁,_,h₂,_⟩ := hv.packet hu hu' hq hp le_rfl hB le_rfl ht he hh.previous
    exact ⟨r,k,_,u+1,lt_add_one u,h₀,hk,ha,le_rfl,h₁,(hv.analytic B).origin (hv.sections B).retracts hh.previous,h₂⟩
  · refine ⟨k+2,by omega,?_⟩
    intro β m _ B' T φ hh
    obtain ⟨h₀,h₁,_,_,h₂⟩ := hv.packet hu hu' hq hp le_rfl hB le_rfl ht he hh
    exact ⟨r,k,_,u+1,lt_add_one u,h₀,hk,le_rfl,h₁,h₂⟩
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamPrepared
section -- module Hilbert16.Flags.SeedUniform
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
theorem predict_increment (g : ℂ → ((ι → ℂ))) (z : ℂ) (d : ℕ) (ha : AnalyticAt ℂ g z.re)
    (ht : ‖iteratedDeriv (d+3) g (z.re:ℂ)‖ ≤ 1) :
    ‖predict (d+1) g z-predict d g z‖ ≤ |z.im|^(d+3) := by
  refine (pi_norm_le_iff_of_nonneg (pow_nonneg (abs_nonneg _) _)).mpr fun j => ?_
  have h₁ := (norm_le_pi_norm (iteratedDeriv (d+3) g (z.re:ℂ)) j).trans ht
  have he : (predict (d+1) g z - predict d g z) j =
      Vertical.term (traceAxis g j) (Complex.I^(d+3)) (d+3) (d+3) z := by
    change Vertical.field _ (d+3) z - Vertical.field _ (d+2) z = _
    rw [Vertical.field,Finset.sum_range_succ,Pi.add_apply,Vertical.field,add_sub_cancel_left]
  rw [he,Vertical.term,traceAxis.jet j ha,norm_smul,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,
    TrialSegment.divided,norm_div,norm_pow,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
  have h₂ : (1:ℝ) ≤ (d+3).factorial := by exact_mod_cast Nat.factorial_pos (d+3)
  exact (mul_le_mul (div_le_self (by positivity) h₂) h₁ (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
theorem seed_uniform {z : β → ℂ} {b : β → ι→ℂ} (h : Seeded m y (d+1) φ z b) :
    ∀ᶠ x in m,‖b x-predict d (φ x) (z x)‖ ≤ 2*|(z x).im|^(d+3) := by
  obtain ⟨C,hC⟩ := h.accurate
  have ht := (h.jets (d+3) (by omega) (by omega)).norm.eventually_le_const (by simp : ‖(0:((ι → ℂ)))‖ < 1)
  have hh : Tendsto (fun x => C*|(z x).im|) m (𝓝 0) := by simpa using h.height.abs.const_mul C
  filter_upwards [h.regular,ht,hC,hh.eventually_le_const zero_lt_one] with x ha ht hC hh
  have hp := predict_increment (φ x) (z x) d ha.1 ht
  have hq := dist_triangle (b x) (predict (d+1) (φ x) (z x)) (predict d (φ x) (z x))
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at hq
  rw [show d+1+3=(d+3)+1 by omega,pow_succ',← mul_assoc] at hC
  have he := mul_le_mul_of_nonneg_right hh (pow_nonneg (abs_nonneg (z x).im) (d+3))
  linarith only [hp,hq,hC,he]
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SeedUniform
section -- module Hilbert16.Flags.FibreLanding
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck RealProfile
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {μ : Filter γ}
    {n d k r : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {y : ι→ℝ}
    {P : Profile n ι} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {φ : γ→ℂ→ι→ℂ} {g : α→ℂ × (ι→ℂ)→ι→ℂ}
    {X : L.TargetFamily μ B («Y»:=ι→ℂ)} {a : α} {i : Fin (n+1)}
lemma Landing.uniform (h : P.Landing bg y X φ (d+1)) :
    Tendsto ((fun x => request d (φ x) ((TargetFamily.place X) x) ((TargetFamily.ord X) x))) μ (Gaussian.Request.requests y d 2) := by
  obtain ⟨C,hC⟩ := (h.seed.lower (Nat.le_succ d)).recedes
  refine Gaussian.Request.Receding.requests ⟨hC.value,hC.jets,hC.height,?_⟩
  filter_upwards [h.seed.regular,seed_uniform h.seed] with x hx he
  exact request_close hx.1 hx.2 he
variable (h : P.Landing bg y X φ d) (ha : X.anchor =ᶠ[μ] (fun _ => a)) (ht : Tendsto (re ∘ X.place) μ atTop)
include h
lemma Landing.curves : Curves μ (re ∘ (TargetFamily.place X)) φ y (d+2) := ⟨h.seed.regular,h.seed.value,h.seed.jets⟩
include ha ht
lemma Landing.restored (hg : Retracts L bg P g) (hs : State (fixed a) y g y 0) (hk : k+2 ≤ d) :
    ∀ᶠ x in μ,Contact d ((state g (fun _ => a) (interpolant y X φ d)) x) (φ x) ((re ∘ (TargetFamily.place X)) x) ∧ predictFrom k ((state g (fun _ => a) (interpolant y X φ d)) x) ((interpolant y X φ d) x) ((TargetFamily.place X) x)=(TargetFamily.ord X) x := by
  have he : Tendsto (fun x => (a,(re ∘ (TargetFamily.place X)) x)) μ (fixed a) := tendsto_map.comp ht
  have hv := h.curves
  have hr : ∀ᶠ x in μ,AnalyticAt ℂ (g a) (((re ∘ (TargetFamily.place X)) x:ℂ),φ x ((re ∘ (TargetFamily.place X)) x)) := by
    filter_upwards [(hv.reaches he).eventually (eventually_all.mpr hs.field),hv.enter (a:=fun _ => a)] with x hx he
    refine AnalyticAt.pi fun j => ?_
    have hj := (hx j).1
    rw [he] at hj
    exact hj
  obtain ⟨C,hC⟩ := h.seed.accurate
  filter_upwards [ha,hr,h.trace,hv.regular,hC] with x ha hr hx hφ hC
  refine request_restored (y:=y) hφ.1 hφ.2 hC hk hr ?_
  filter_upwards [hx,hφ.2] with t hx he
  rw [ha,←he] at hx
  rw [←he]
  exact hg a (t,retract (φ x t)) hx
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.FibreLanding
section -- module Hilbert16.Flags.FibreEmbed
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck RealProfile
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {μ : Filter γ}
    {n d k r : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {y : ι→ℝ}
    {P : Profile n ι} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {φ : γ→ℂ→ι→ℂ} {g : α→ℂ × (ι→ℂ)→ι→ℂ}
    {X : L.TargetFamily μ B («Y»:=ι→ℂ)} {a : α} {i : Fin (n+1)}
variable {A p R₀ U q δ η : ℝ} {τ : γ→β × ℂ} {drift : Option ℝ} {T : L.Moving m A R₀ U q drift}
    {Z : ℕ→β × ℂ→Point n (ι→ℂ)} {b : (ι→ℂ)→ι→ℂ} {s : Filter γ} {t : ℕ}
public def bottom (X : L.TargetFamily μ B (Y:=((ι→ℂ)))) (bg : Fin (n+1)→((ι→ℂ))→ℂ) (b : ((ι→ℂ))→((ι→ℂ))) (x : γ) :=
  L.jointPoint bg (X.anchor x) (X.place x,b (X.ord x))
public structure Embeds (P : Profile n ι) (bg : Fin (n+1)→((ι→ℂ))→ℂ) (X : L.TargetFamily μ B (Y:=((ι→ℂ))))
    (b : ((ι→ℂ))→((ι→ℂ))) (p : ℝ) (T : L.Moving m A R₀ U q drift) (Z : ℕ→β × ℂ→Point n ((ι→ℂ))) (τ : γ→β × ℂ) : Prop where
  place : Prod.snd ∘ τ = X.place
  same : T.a ∘ Prod.fst ∘ τ =ᶠ[μ] X.anchor
  terminal : Z 0 ∘ τ =ᶠ[μ] bottom X bg b
  row : ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),Z (i.val+1) ∘ τ =ᶠ[X.part A p i δ] P.regained bg X i
  active : ∀ {δ η:ℝ},0 ≤ δ → δ < η → η ≤ 1 → ∀ i t,Tendsto τ (X.part A p i δ) (T.points t (T.active i η))
variable (h : Embeds P bg X b p T Z τ)
include h
lemma Embeds.carries (hs : Carries X A p i s) (hη : η ∈ Ioc (0:ℝ) 1) (t : ℕ) :
    Tendsto τ s (T.points t (T.active i η)) :=
  (h.active (half_pos hη.1).le (half_lt_self hη.1) hη.2 i t).mono_left (hs _ (half_pos hη.1))
lemma Embeds.upper (hs : Carries X A p i s) :
    Z (i.val+1) ∘ τ =ᶠ[s] P.regained bg X i := hs.apply (h.row i)
lemma Embeds.lower (hi : i ≠ 0) (hs : Carries X A p (prev i) s) :
    Z i.val ∘ τ =ᶠ[s] P.regained bg X (prev i) := by
  have hu : i.val=(prev i).val+1 := by
    have hz : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi
    change _ = i.val-1+1;omega
  rw [hu]
  exact h.upper hs
theorem Embeds.flank (hi : i ≠ 0) (hs : Carries X A p i s) (hs' : Carries X A p (prev i) s) (t : ℕ) :
    Tendsto τ s (T.flank i t) := by
  rintro V ⟨ε,he,hV⟩
  let η := min 1 ε
  have hη : η ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos he,min_le_left ..⟩
  have h₁ := (h.carries hs hη t).mono_right (T.active_zone _ _ _)
  have h₂ := h.carries hs' hη t
  change ∀ᶠ x in s,τ x ∈ V
  filter_upwards [h₁.eventually hV,h₁.eventually (T.here _ _),h₂.eventually (T.here _ _)] with x hx h₁ h₂
  apply hx
  refine (lt_of_not_ge fun hm => ?_).trans_le (min_le_right 1 ε)
  exact h₂.1.2 i (prev_lt hi) (((T.D (τ x).1).core_iff hη).mpr ⟨(T.D (τ x).1).zone_sector _ h₁.1,hm⟩)
lemma Embeds.slow_flank (hs : Carries X A p 0 s) (hm : Tendsto (X.margin 0) s (𝓝 0)) (t : ℕ) :
    Tendsto τ s (T.flank 0 t) := by
  have he : (fun x => (T.D (τ x).1).margin 0 (τ x).2) =ᶠ[s] X.margin 0 := by
    filter_upwards [h.same.filter_mono hs.base] with x hx
    have hz : (τ x).2=X.place x := congrFun h.place x
    change T.a (τ x).1=X.anchor x at hx
    unfold TestPath.margin TargetFamily.margin Layout.cosine
    rw [hz,hx,L.zero_rate_eq _ _ (X.background x),L.free_path_independent _ _ (X.background x) _ L.zero_free]
  rintro V ⟨δ,hd,hV⟩
  have ha := (h.carries hs ⟨one_pos,le_rfl⟩ t).mono_right (T.active_zone _ _ _)
  change ∀ᶠ x in s,τ x ∈ V
  filter_upwards [ha.eventually hV,(hm.congr' he.symm).eventually_lt_const hd] with x hx hu
  exact hx hu
lemma Embeds.cross (hs : Carries X A p i s) (hs' : Carries X A p (prev i) s)
    (hm : i=0 → Tendsto (X.margin 0) s (𝓝 0)) (t : ℕ) : Tendsto τ s (T.flank i t) := by
  by_cases hi : i=0
  · subst i;exact h.slow_flank hs (hm rfl) t
  exact h.flank hi hs hs' t
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.FibreEmbed
section -- module Hilbert16.Flags.ProfileReturns
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck RealProfile
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {μ : Filter γ}
    {n d k r : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {y : ι→ℝ}
    {P : Profile n ι} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {φ : γ→ℂ→ι→ℂ} {g : α→ℂ × (ι→ℂ)→ι→ℂ}
    {X : L.TargetFamily μ B («Y»:=ι→ℂ)} {a : α} {i : Fin (n+1)}
variable {A p R₀ U q δ η : ℝ} {τ : γ→β × ℂ} {T : L.Roaming m A R₀ U q 0}
    {Z : ℕ→β × ℂ→Point n (ι→ℂ)} {b : (ι→ℂ)→ι→ℂ} {s : Filter γ} {t : ℕ}
variable [l.NeBot]
    {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)} {H : Set (L.RaySet bg y)}
public def lowerAt (P : Profile n ι) (bg : Fin (n+1)→((ι→ℂ))→ℂ) (X : L.TargetFamily μ B (Y:=((ι→ℂ)))) (i : Fin (n+1)) :=
  if i=0 then bottom X bg (P.ordinary L bg) else P.regained bg X (prev i)
public def recordAt (P : Profile n ι) (bg : Fin (n+1)→((ι→ℂ))→ℂ) (X : L.TargetFamily μ B (Y:=((ι→ℂ)))) (i : Fin (n+1))
    (x : γ) : TracePoint n ((ι→ℂ)) (α × ℂ) := ⟨P.regained bg X i x,P.lowerAt bg X i x,(X.anchor x,X.place x)⟩
public def jointAt (P : Profile n ι) (bg : Fin (n+1)→((ι→ℂ))→ℂ) (X : L.TargetFamily μ B (Y:=((ι→ℂ)))) (i : Fin (n+1))
    (s : Filter γ) (hr : Tendsto (Complex.re ∘ coord i ∘ P.regained bg X i) s atTop) : Junction n ((ι→ℂ)) :=
  ⟨γ,s,coord i ∘ P.regained bg X i,hr,P.regained bg X i,P.lowerAt bg X i⟩
public structure Returned (P : Profile n ι) (bg : Fin (n+1)→((ι→ℂ))→ℂ) (X : L.TargetFamily μ B (Y:=((ι→ℂ))))
    (y : ι→ℝ) (A p : ℝ) (S : Set (Deck.SampleSet L bg y)) (E : Set (TestPath.FixedSet L bg y))
    (H : Set (L.RaySet bg y)) : Prop where
  sights : ∀ i,∃ ξ ∈ (Outward.triple S E H).active i,∀ᶠ η in 𝓝[>] (0:ℝ),∀ᶠ δ in 𝓝[>] (0:ℝ),
    map (fun x => (P.regained bg X i x,X.place x)) (X.part A p i δ) ≤ ξ.inputs η
  pool : ∀ {i s},Carries X A p i s → Carries X A p (prev i) s →
    (i=0 → ¬ Tendsto X.anchor μ l → Tendsto (X.margin 0) s (𝓝 0)) → Tendsto (P.recordAt bg X i) s ((Outward.together S E H).pool i)
  edge : ∀ {i s},Carries X A p i s → Carries X A p (prev i) s →
    (i=0 → ¬ Tendsto X.anchor μ l → Tendsto (X.margin 0) s (𝓝 0)) → ∀ hr,L.SingleBorder y bg i false (map (P.regained bg X i) s) →
    ∃ j ∈ (Outward.triple S E H).edge i.val,(P.jointAt bg X i s hr).Refines j
public def Returns (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1)→((ι→ℂ))→ℂ) (y : ι→ℝ) (B A p : ℝ) (d : ℕ)
    (W : Set α) (S : Set (Deck.SampleSet L bg y)) (E : Set (TestPath.FixedSet L bg y))
    (H : Set (L.RaySet bg y)) :=
  ∀ {γ : Type} {μ : Filter γ} [μ.NeBot] {X : L.TargetFamily μ B (Y:=((ι→ℂ)))} {φ : γ→ℂ→((ι→ℂ))},
    P.Landing bg y X φ d → (∀ᶠ x in μ,X.anchor x∈W) → P.Returned bg X y A p S E H
lemma Returned.sight (h : P.Returned bg X y A p S E H) (hs : Carries X A p i s) :
    ∃ ξ ∈ (Outward.triple S E H).active i,∀ᶠ η in 𝓝[>] (0:ℝ),map (fun x => (P.regained bg X i x,X.place x)) s ≤ ξ.inputs η := by
  obtain ⟨ξ,hξ,h₀⟩ := h.sights i
  refine ⟨ξ,hξ,?_⟩
  filter_upwards [h₀] with η hη
  obtain ⟨δ,hδ,hh⟩ := (eventually_mem_nhdsWithin.and hη).exists
  exact (map_mono (hs δ hδ)).trans hh
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.ProfileReturns
section -- module Hilbert16.Flags.FibreRegistered
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck RealProfile
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {μ : Filter γ}
    {n d k r : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {y : ι→ℝ}
    {P : Profile n ι} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {φ : γ→ℂ→ι→ℂ} {g : α→ℂ × (ι→ℂ)→ι→ℂ}
    {X : L.TargetFamily μ B («Y»:=ι→ℂ)} {a : α} {i : Fin (n+1)}
variable {A p R₀ U q δ η : ℝ} {T : L.Roaming m A R₀ U q 0}
    {Z : ℕ→β × ℂ→Point n (ι→ℂ)} {b : (ι→ℂ)→ι→ℂ} {s : Filter γ} {t : ℕ}
variable [l.NeBot]
    {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)} {H : Set (L.RaySet bg y)}
variable {V : L.RaySet bg y} {τ : γ→V.β × ℂ}
    (h : P.Embeds bg X (P.ordinary L bg) p V.T V.X τ)
    (ha : X.anchor =ᶠ[μ] (fun _ => V.a)) (hV : V ∈ H)
include h
omit [l.NeBot] in
lemma Embeds.previousAt (hs : Carries X V.A p (prev i) s) :
    V.X i.val ∘ τ =ᶠ[s] P.lowerAt bg X i := by
  unfold lowerAt
  split
  · subst i;exact h.terminal.filter_mono hs.base
  exact h.lower (by assumption) hs
include hV ha
theorem Embeds.returned (h₀ : ¬ Tendsto X.anchor μ l) : P.Returned bg X y V.A p S E H := by
  have he := Outward.triple_right S E H
  constructor
  · intro i
    refine ⟨V.sight i,he.1 i ((V.accepted hV).1 i),?_⟩
    filter_upwards [TestPath.small_parameters one_pos] with δ hd
    filter_upwards [TestPath.small_parameters (half_pos hd.1),h.row i] with η hη hr
    intro R hR
    change ∀ᶠ x in V.T.points 0 (V.T.active i δ),(V.X (i.val+1) x,x.2)∈R at hR
    change ∀ᶠ x in X.part V.A p i η,(P.regained bg X i x,X.place x)∈R
    filter_upwards [(h.active hη.1.le (hη.2.trans_lt (half_lt_self hd.1)) hd.2 i 0).eventually hR,hr] with x hx he
    have ht : (τ x).2=X.place x := congrFun h.place x
    rw [← he,←ht];exact hx
  · intro i s hs hl hm
    have he : V.trace i ∈ Outward.allSamples S E H i := .inr ⟨V,hV,rfl⟩
    refine ((Outward.enters he).comp (h.cross hs hl (fun hz => hm hz h₀) 0)).congr' ?_
    filter_upwards [h.upper hs,h.previousAt hl,ha.filter_mono hs.base] with x hb ha' ha
    change TracePoint.mk ((V.X (i.val+1) ∘ τ) x) ((V.X i.val ∘ τ) x) (V.a,(τ x).2) = _
    rw [hb,ha',show V.a = X.anchor x from ha.symm,show (τ x).2=X.place x from congrFun h.place x];rfl
  · intro i s hs hl hm hr hu
    have ht := h.cross hs hl (fun hz => hm hz h₀) 0
    have hu' : L.SingleBorder y bg i false (map (V.X (i.val+1)) (map τ s)) := by
      rwa [map_map,map_congr (h.upper hs)]
    refine ⟨V.front i (map τ s) ht,he.2 _ (V.front_mem i hV _ ht hu'),?_⟩
    intro R hR
    change ∀ᶠ x in s,(coord i ((V.X (i.val+1) ∘ τ) x),(V.X (i.val+1) ∘ τ) x,(V.X i.val ∘ τ) x)∈R at hR
    change ∀ᶠ x in s,(coord i (P.regained bg X i x),P.regained bg X i x,P.lowerAt bg X i x)∈R
    filter_upwards [hR,h.upper hs,h.previousAt hl] with x hx hb ha
    rwa [hb,ha] at hx
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.FibreRegistered
section -- module Hilbert16.Flags.FibreAligned
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck RealProfile
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {μ : Filter γ}
    {n d k r : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {y : ι→ℝ}
    {P : Profile n ι} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {φ : γ→ℂ→ι→ℂ} {g : α→ℂ × (ι→ℂ)→ι→ℂ}
    {X : L.TargetFamily μ B («Y»:=ι→ℂ)} {a : α} {i : Fin (n+1)}
variable {η : γ→ℂ→ι→ℂ} {C : ℝ}
public def aligned (X : L.TargetFamily μ B (Y:=((ι→ℂ)))) (bg : Fin (n+1)→((ι→ℂ))→ℂ) (η : γ→ℂ→((ι→ℂ))) :
    L.TargetFamily μ B (Y:=((ι→ℂ))) :=
  {X with background := Deck.background bg η,ord := fun x => η x (X.place x)}
variable (h : P.Landing bg y X φ d) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
include h hg
lemma Landing.align {ξ : γ→ℂ→ι→ℂ} (he : ∀ᶠ x in μ,η x ∘ ofReal =ᶠ[𝓝 ((re ∘ (TargetFamily.place X)) x)] ξ x ∘ ofReal)
    (hc : ∀ᶠ x in μ,Contact d (ξ x) (φ x) ((re ∘ (TargetFamily.place X)) x)) (hk : 1≤d) :
    ∀ᶠ x in μ,((aligned X bg η)).Reaches bg x (lift (((fun x => request d (φ x) ((TargetFamily.place X) x) ((TargetFamily.ord X) x))) x).center) (lift ((((fun x => request d (φ x) ((TargetFamily.place X) x) ((TargetFamily.ord X) x))) x).jets 0)) := by
  have hs := ArcCenters.near_background hg h.seed.value
  filter_upwards [he,hc,h.seed.regular,hs] with x he hc hr hs
  have h₀ : lift (((fun x => request d (φ x) ((TargetFamily.place X) x) ((TargetFamily.ord X) x))) x).center = φ x ((re ∘ (TargetFamily.place X)) x) := hr.2.self_of_nhds
  have h₁ : lift ((((fun x => request d (φ x) ((TargetFamily.place X) x) ((TargetFamily.ord X) x))) x).jets 0) = deriv (φ x) ((re ∘ (TargetFamily.place X)) x:ℂ) := by
    change Complexify.lift (retract (iteratedDeriv 1 _ _)) = _
    rw [living_jet hr.1 hr.2,iteratedDeriv_one]
    rfl
  rw [h₀,h₁]
  refine ⟨fun _ _ => rfl,fun j _ => (congrArg (bg j) (he.self_of_nhds.trans hc.base)).symm,fun j hj => ?_⟩
  have hd : HasDerivAt (ξ x) (deriv (φ x) ((re ∘ (TargetFamily.place X)) x:ℂ)) ((re ∘ (TargetFamily.place X)) x:ℂ) := by
    have hh := hc.agrees 1 hk
    rw [iteratedDeriv_one,iteratedDeriv_one] at hh
    rw [← hh];exact hc.left.differentiableAt.hasDerivAt
  have hh : HasFDerivAt (bg j) (fderiv ℂ (bg j) (φ x ((re ∘ (TargetFamily.place X)) x))) (φ x ((re ∘ (TargetFamily.place X)) x)) := (hs j hj).differentiableAt.hasFDerivAt
  rw [← hc.base] at hh
  have hj := (hh.comp_hasDerivAt _ hd).comp_ofReal
  rw [hc.base] at hj
  exact hj.congr_of_eventuallyEq (he.fun_comp (bg j))
lemma Landing.shifted [l.NeBot] {ξ : γ→ℂ→ι→ℂ} (he : ∀ᶠ x in μ,η x ∘ ofReal =ᶠ[𝓝 ((re ∘ (TargetFamily.place X)) x)] ξ x ∘ ofReal)
    (hc : ∀ᶠ x in μ,Contact d (ξ x) (φ x) ((re ∘ (TargetFamily.place X)) x)) (hd : r+2 ≤ d)
    (ht : ∀ᶠ x in μ,‖η x ((TargetFamily.place X) x)-predict r (ξ x) ((TargetFamily.place X) x)‖ ≤ C*|((TargetFamily.place X) x).im|^(r+3)) : X.Shift (aligned X bg η) r := by
  obtain ⟨C₀,hC₀⟩ := h.seed.recedes
  refine h.target.compare_shift (U:=(aligned X bg η)) hC₀ hg rfl rfl (h.align hg he hc (by omega)) r ?_
  obtain ⟨c,hu⟩ := (h.seed.lower (by omega : r ≤ d)).accurate
  refine IsBigO.of_bound (C+c) ?_
  filter_upwards [hu,hc,ht] with x hu hc ht
  change ‖η x ((TargetFamily.place X) x) - (TargetFamily.ord X) x‖ ≤ (C+c)*‖|((TargetFamily.place X) x).im|^(r+3)‖
  rw [Real.norm_of_nonneg (by positivity),add_mul]
  have hs := dist_triangle (η x ((TargetFamily.place X) x)) (predict r (φ x) ((TargetFamily.place X) x)) ((TargetFamily.ord X) x)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev (predict r (φ x) ((TargetFamily.place X) x))] at hs
  rw [hc.forecast hd] at ht
  exact hs.trans (add_le_add ht hu)
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.FibreAligned
section -- module Hilbert16.Flags.FibreLocate
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck RealProfile
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {μ : Filter γ}
    {n d k r : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {y : ι→ℝ}
    {P : Profile n ι} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {φ : γ→ℂ→ι→ℂ} {g : α→ℂ × (ι→ℂ)→ι→ℂ}
    {X : L.TargetFamily μ B («Y»:=ι→ℂ)} {a : α} {i : Fin (n+1)}
variable [l.NeBot] {D : L.Deck (l ×ˢ m) ι} {A M p R₀ U q s ε δ η : ℝ}
    {T : L.Roaming (l ×ˢ m) A R₀ U q 0} {t : ℕ} {π : γ→β}
open Moving TargetFamily
public def locate (X : L.TargetFamily μ B (Y:=((ι→ℂ)))) (π : γ→β) (x : γ) :=
  ((π x,(X.place x).re / 2),X.place x)
variable (ha : X.anchor =ᶠ[μ] (fun _ => a)) (ht : Tendsto (Complex.re ∘ X.place) μ atTop)
    (hπ : Tendsto π μ m) (h₀ : T.d=(fun _ => s)) (hf : D.ForwardAt bg T ε r a)
omit [Fintype ι] [l.NeBot] in
include hπ ht in
lemma locate_arrives : Tendsto (Prod.fst ∘ (locate X π)) μ (SProd.sprod m (atTop : Filter ℝ)) := hπ.prodMk (ht.atTop_div_const two_pos)
omit [Fintype ι] [l.NeBot] in
include h₀ ht in
lemma locate_stage (t : ℕ) : ∀ᶠ x in μ,((Moving.fibre T a)).stage t ((locate X π) x).1 ≤ ((TargetFamily.place X) x).re := by
  filter_upwards [ht.eventually_ge_atTop (max (2*s) (20*t))] with x hx
  change max (T.d (a,π x)) (((TargetFamily.place X) x).re / 2) + 10*t ≤ ((TargetFamily.place X) x).re
  rw [h₀]
  change max s (((TargetFamily.place X) x).re / 2) + 10*t ≤ ((TargetFamily.place X) x).re
  change max (2*s) (20*t) ≤ ((TargetFamily.place X) x).re at hx
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  rw [max_eq_right (by linarith)]
  linarith
include hf ha ht hπ h₀
lemma locate_active (h : P.Landing bg y X φ d) (hc : L.FreezeContext M y bg)
    (hv : X.Shift (aligned X bg ((fun x => Deck.shift D bg ε 0 (a,π x)))) r) (hA : M ≤ A) (hp : 2≤p) (hq : p<q) (hr : p ≤ (r:ℝ))
    (hδ : 0 ≤ δ) (hη : δ < η) (hη' : η ≤ 1) (i : Fin (n+1)) (t : ℕ) :
    Tendsto (locate X π) (X.part A p i δ) (((Moving.fibre T a)).points t (((Moving.fibre T a)).active i η)) := by
  obtain ⟨C,hC⟩ := h.seed.recedes
  obtain ⟨H⟩ := h.target.attains hC hc.analytic hc.symm univ_mem
  have hs : X.part A p i δ ≤ μ := inf_le_left
  have hh : Tendsto id (X.part A p i δ) μ := tendsto_id.mono_left hs
  have hg := (hv.reindex hh).active (H.reindex hh) (hc.fixed.pos.le.trans hA) hp hq hr hδ hη
    (part_here («P»:=X) (i:=i))
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ((locate_arrives ht hπ).mono_left hs),tendsto_principal.mpr ?_⟩
  filter_upwards [hg,ha.filter_mono hs,(hπ.eventually hf.master).filter_mono hs,
    (locate_stage (a:=a) (π:=π) ht h₀ t).filter_mono hs] with x hg ha hm ht
  change (TargetFamily.place X) x ∈ L.targetActive ((TargetFamily.anchor X) x) (Deck.background bg (D.shift bg ε 0) (a,π x)) A B q i η at hg
  rw [ha] at hg
  change (TargetFamily.place X) x ∈ L.targetActive a _ _ _ _ _ _ at hg
  have h' : (TargetFamily.place X) x ∈ L.targetActive (((Moving.fibre T a)).a ((locate X π) x).1) (((Moving.fibre T a)).b ((locate X π) x).1) A B q i η := by
    change (TargetFamily.place X) x ∈ L.targetActive (T.a (a,π x)) (T.b (a,π x)) A B q i η
    rw [hm.1,hm.2];exact hg
  have hu := (((Moving.fibre T a)).back _ _).le.trans ht
  refine ⟨⟨(((Moving.fibre T a)).D _).zone_of ⟨hu,h'.1.1.2⟩ h'.1.2,fun j hj hz => ?_⟩,ht⟩
  have hz := ((((Moving.fibre T a)).D _).core_iff ⟨hδ.trans_lt hη,hη'⟩).mp hz
  exact h'.2 j hj ⟨⟨h'.1.1.1,hz.1.2⟩,hz.2⟩
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.FibreLocate
section -- module Hilbert16.Flags.FibreMatch
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck RealProfile
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {μ : Filter γ}
    {n d k r : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {y : ι→ℝ}
    {P : Profile n ι} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {φ : γ→ℂ→ι→ℂ} {g : α→ℂ × (ι→ℂ)→ι→ℂ}
    {X : L.TargetFamily μ B («Y»:=ι→ℂ)} {a : α} {i : Fin (n+1)}
variable [l.NeBot] {D : L.Deck (l ×ˢ m) ι} {A M p R₀ U q s ε δ η : ℝ}
    {T : L.Roaming (l ×ˢ m) A R₀ U q 0} {t : ℕ} {π : γ→β}
open Moving TargetFamily
variable {pilot : β→ℂ→ι→ℂ}
theorem Landing.fixed_match (h : P.Landing bg y X φ d) (hi : pilot ∘ π=(interpolant y X φ d))
    (hπ : Tendsto π μ m) (ha : (TargetFamily.anchor X) =ᶠ[μ] (fun _ => a)) (ht : Tendsto (Complex.re ∘ (TargetFamily.place X)) μ atTop)
    (hf : ((Deck.restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) (pilot ∘ ((Prod.snd : α × β→β)))) (pilot ∘ ((Prod.snd : α × β→β))))).ForwardAt bg T ε r a) (hg : Retracts L bg P g) (hS : State (fixed a) y g y 0)
    (hc : L.FreezeContext M y bg) (hd : k+2 ≤ d) (hr : r ≤ k) :
    X.Shift (aligned X bg ((fun x => Deck.shift (Deck.restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) (pilot ∘ ((Prod.snd : α × β→β)))) (pilot ∘ ((Prod.snd : α × β→β)))) bg ε 0 (a,π x)))) r ∧ (∀ i,((Deck.restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) (pilot ∘ ((Prod.snd : α × β→β)))) (pilot ∘ ((Prod.snd : α × β→β))))).raw bg i ∘ ((fun x => ((a,π x),(TargetFamily.place X) x))) =ᶠ[μ] P.regained bg X i) := by
  have hi' (x) : pilot (π x)=(interpolant y X φ d) x := congrFun hi x
  have he : Tendsto (fun x => (π x,(TargetFamily.place X) x)) μ (m ×ˢ onward) :=
    hπ.prodMk (tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ht,tendsto_comap_iff.mpr h.seed.height⟩)
  have hu := h.restored ha ht hg hS hd
  have hσ (x) : ((Deck.restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) (pilot ∘ ((Prod.snd : α × β→β)))) (pilot ∘ ((Prod.snd : α × β→β))))).seed (a,π x) = predict r ((state g (fun _ => a) (interpolant y X φ d)) x) := by
    change predict r (g a ∘ RealProfile.arc (pilot (π x))) = predict r (g a ∘ RealProfile.arc ((interpolant y X φ d) x))
    rw [hi']
  constructor
  · obtain ⟨C,hC⟩ := hf.gap
    refine h.shifted hc.analytic ?_ (hu.mono fun _ h => h.1) (by omega) (C:=C) ?_
    · filter_upwards [he.eventually hf.axis] with x hx
      change ((fun x => Deck.shift (Deck.restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) (pilot ∘ ((Prod.snd : α × β→β)))) (pilot ∘ ((Prod.snd : α × β→β)))) bg ε 0 (a,π x))) x ∘ ofReal =ᶠ[𝓝 ((Complex.re ∘ (TargetFamily.place X)) x)] ((Deck.restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) (pilot ∘ ((Prod.snd : α × β→β)))) (pilot ∘ ((Prod.snd : α × β→β))))).seed (a,π x) ∘ ofReal at hx
      rw [hσ] at hx
      exact hx.trans (.of_forall fun _ => predict_axis _ _ _)
    filter_upwards [he.eventually hC] with x hx
    change ‖((fun x => Deck.shift (Deck.restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) (pilot ∘ ((Prod.snd : α × β→β)))) (pilot ∘ ((Prod.snd : α × β→β)))) bg ε 0 (a,π x))) x ((TargetFamily.place X) x) - ((Deck.restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) (pilot ∘ ((Prod.snd : α × β→β)))) (pilot ∘ ((Prod.snd : α × β→β))))).seed (a,π x) ((TargetFamily.place X) x)‖ ≤ _ at hx
    rwa [hσ] at hx
  intro i
  filter_upwards [hu,ha] with x hu ha
  change L.jointPoint bg a ((TargetFamily.place X) x,
    P.restore L bg (i.val+1) (lowerPoint i (L.jointPoint bg a ((TargetFamily.place X) x,predictFrom k (g a ∘ RealProfile.arc (pilot (π x))) (pilot (π x)) ((TargetFamily.place X) x))))) = _
  rw [hi']
  change L.jointPoint bg a ((TargetFamily.place X) x,
    P.restore L bg (i.val+1) (lowerPoint i (L.jointPoint bg a ((TargetFamily.place X) x,predictFrom k ((state g (fun _ => a) (interpolant y X φ d)) x) ((interpolant y X φ d) x) ((TargetFamily.place X) x))))) = _
  rw [hu.2,show a=(TargetFamily.anchor X) x from ha.symm];rfl
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.FibreMatch
section -- module Hilbert16.Flags.FibreRestore
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck RealProfile
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {μ : Filter γ}
    {n d k r : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {y : ι→ℝ}
    {P : Profile n ι} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {φ : γ→ℂ→ι→ℂ} {g : α→ℂ × (ι→ℂ)→ι→ℂ}
    {X : L.TargetFamily μ B («Y»:=ι→ℂ)} {a : α} {i : Fin (n+1)}
variable [l.NeBot] {D : L.Deck (l ×ˢ m) ι} {A M p R₀ U q s ε δ η : ℝ}
    {T : L.Roaming (l ×ˢ m) A R₀ U q 0} {t : ℕ} {π : γ→β}
open Moving TargetFamily
variable {pilot : β→ℂ→ι→ℂ}
variable {b : (ι→ℂ)→ι→ℂ} [m.NeBot]
omit [m.NeBot] in
lemma Landing.embeds (h : P.Landing bg y X φ d) (hi : pilot ∘ π=(interpolant y X φ d))
    (hπ : Tendsto π μ m) (ha : (TargetFamily.anchor X) =ᶠ[μ] (fun _ => a)) (ht : Tendsto (Complex.re ∘ (TargetFamily.place X)) μ atTop)
    (hf : ((Deck.restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) (pilot ∘ ((Prod.snd : α × β→β)))) (pilot ∘ ((Prod.snd : α × β→β))))).ForwardAt bg T ε r a) (hg : Retracts L bg P g) (hS : State (fixed a) y g y 0)
    (hc : L.FreezeContext M y bg) (hd : k+2 ≤ d) (hr : r ≤ k)
    (hA : M ≤ A) (hp : 2 ≤ p) (hq : p<q) (hr' : p ≤ (r:ℝ))
    (h₀ : T.d=(fun _ => s))
    (hm : OnFibre (D:=(Deck.restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) (pilot ∘ ((Prod.snd : α × β→β)))) (pilot ∘ ((Prod.snd : α × β→β))))) (T:=T) (ε:=ε) (bg:=bg) (y:=y) (RealProfile.base L bg ((Prod.fst : α × β→α)) (pilot ∘ ((Prod.snd : α × β→β))) b) a) : Embeds P bg X b p (Moving.fibre T a) ((fun j => focus a (Deck.route (Deck.restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) (pilot ∘ ((Prod.snd : α × β→β)))) (pilot ∘ ((Prod.snd : α × β→β)))) bg ε (RealProfile.base L bg ((Prod.fst : α × β→α)) (pilot ∘ ((Prod.snd : α × β→β))) b) j))) (locate X π) := by
  obtain ⟨h₁,h₂⟩ := h.fixed_match hi hπ ha ht hf hg hS hc hd hr
  have hv {δ η:ℝ} (hd : 0 ≤ δ) (he : δ < η) (hη : η ≤ 1) (i) (t) :=
    locate_active ha ht hπ h₀ hf h hc h₁ hA hp hq hr' hd he hη i t
  refine ⟨rfl,?_,?_,?_,fun hd he hη i t => hv hd he hη i t⟩
  · filter_upwards [hπ.eventually hf.master,ha] with x hm ha
    exact hm.1.trans ha.symm
  · obtain ⟨C,hC⟩ := h.seed.recedes
    filter_upwards [hC.accurate,ha] with x hx ha
    change L.jointPoint bg a ((TargetFamily.place X) x,b (pilot (π x) ((TargetFamily.place X) x))) = L.jointPoint bg ((TargetFamily.anchor X) x) ((TargetFamily.place X) x,b ((TargetFamily.ord X) x))
    rw [ha,show pilot (π x) = (interpolant y X φ d) x from congrFun hi x,
      show (interpolant y X φ d) x ((TargetFamily.place X) x)=(TargetFamily.ord X) x from (((fun x => request d (φ x) ((TargetFamily.place X) x) ((TargetFamily.ord X) x))) x).hits y 1 one_ne_zero hx]
  intro i
  obtain ⟨η,hη,he⟩ := ((TestPath.small_parameters one_pos).and (hm.read i)).exists
  filter_upwards [TestPath.small_parameters (half_pos hη.1)] with δ hδ
  have hv := hv hδ.1.le (hδ.2.trans_lt (half_lt_self hη.1)) hη.2 i 0
  filter_upwards [hv.eventually he,(h₂ i).filter_mono (show X.part A p i δ ≤ μ from inf_le_left)] with x he h₂
  exact he.eq_of_nhds.trans h₂
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.FibreRestore
section -- module Hilbert16.Flags.FibreBundle
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck RealProfile
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {μ : Filter γ}
    {n d k r : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {y : ι→ℝ}
    {P : Profile n ι} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {φ : γ→ℂ→ι→ℂ} {g : α→ℂ × (ι→ℂ)→ι→ℂ}
    {X : L.TargetFamily μ B («Y»:=ι→ℂ)} {a : α} {i : Fin (n+1)}
variable [l.NeBot] {D : L.Deck (l ×ˢ m) ι} {A M p R₀ U q s ε δ η : ℝ}
    {T : L.Roaming (l ×ˢ m) A R₀ U q 0} {t : ℕ} {π : γ→β}
open Moving TargetFamily
variable {pilot : β→ℂ→ι→ℂ}
variable {b : (ι→ℂ)→ι→ℂ} [m.NeBot]
variable {t₀ : PanelGate l}
    {D₀ : L.Deck (l ×ˢ m) ι} {x₀ : (α×β) × ℂ→Point n (ι→ℂ)}
    {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)} {H : Set (L.RaySet bg y)}
    {B₀ q₀ : ℝ} {N : ℕ} {hU : 2≤U}
omit [l.NeBot] [m.NeBot] in
lemma Embeds.delay {drift : Option ℝ} {T₁ : L.Moving m A R₀ U q drift}
    {rows : ℕ→β × ℂ→Point n ((ι→ℂ))} {loc : γ→β × ℂ}
    (h : P.Embeds bg X b p T₁ rows loc) (j : ℕ) :
    P.Embeds bg X b p (T₁.delay j) rows loc := by
  refine ⟨h.place,h.same,h.terminal,h.row,fun hδ hη he i t => ?_⟩
  rw [T₁.delay_points]
  exact h.active hδ hη he i _
public def CoversLandings (P : Profile n ι) (bg : Fin (n+1)→((ι→ℂ))→ℂ) (y : ι→ℝ) (b : ((ι→ℂ))→((ι→ℂ)))
    (p : ℝ) (d : ℕ) (V : L.RaySet bg y) :=
  ∀ {B : ℝ} {γ : Type} {μ : Filter γ} {X : L.TargetFamily μ B (Y:=((ι→ℂ)))} {φ : γ→ℂ→((ι→ℂ))},
    P.Landing bg y X φ d → X.anchor =ᶠ[μ] (fun _ => V.a) → Tendsto (Complex.re ∘ X.place) μ atTop →
    ∃ π,P.Embeds bg X b p V.T V.X π
public def Universal (m : Filter β) (pilot : β→ℂ→((ι→ℂ))) (y : ι→ℝ) (d : ℕ) :=
  ∀ {γ : Type} {μ : Filter γ} {Q' : γ→Gaussian.Request ι d},
    Tendsto Q' μ (Gaussian.Request.requests y d 2) →
    ∃ π : γ→β,Tendsto π μ m ∧ pilot ∘ π=(fun x => (Q' x).path y 1 0)
theorem covers_fibres {ht : ((restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) (pilot ∘ ((Prod.snd : α × β→β)))) (pilot ∘ ((Prod.snd : α × β→β))))).Data bg y M A B₀ q₀ r N}
    (h : FamilyVoyage (restored P L bg ((Prod.fst : α × β→α)) ((tendsto_fst : Tendsto ((Prod.fst : α × β→α)) (SProd.sprod l m) l)) r k (state g ((Prod.fst : α × β→α)) (pilot ∘ ((Prod.snd : α × β→β)))) (pilot ∘ ((Prod.snd : α × β→β)))) (RealProfile.base L bg ((Prod.fst : α × β→α)) (pilot ∘ ((Prod.snd : α × β→β))) b) ht T ε S E) (h₀ : T.d=(fun _ => s))
    (hp : 2 ≤ p) (hq : p<q) (hr : p≤(r:ℝ)) (hk : r ≤ k) (hd : k+2 ≤ d)
    (hg : RealProfile.Section L B₀ y bg P g y) (hb : AnalyticAt ℂ b (lift y)) (hc : b (lift y)=lift y)
    (hs : ∀ᶠ x in 𝓝 (lift y),b (star x)=star (b x))
    (he : t₀.Enables A R₀ U r k) (hf : RealProfile.Pilot m B₀ y pilot)
    (hf' : RealProfile.Pilot (l ×ˢ m) B₀ y (pilot ∘ ((Prod.snd : α × β→β)))) (hu : Universal m pilot y d) :
    ∀ᶠ a in l,∃ V ∈ ((rawTriple L bg y P g b)).groups t₀,V.A=A ∧ V.a=a ∧ P.CoversLandings bg y b p (d+1) V := by
  have hv := generates_fibres hb hc hs hg.toCarrier hk hf hf' h
  filter_upwards [h.fibres,h.same,hv,t₀.large A R₀ U,hg.fixedStates 0,
    h.bounds.forward_at h.site ht h.held h.first] with a hm ha hv hmem hS hF
  let V := hm.packet ht h.low (RealProfile.base L bg ((Prod.fst : α × β→α)) (pilot ∘ ((Prod.snd : α × β→β))) b) ha
  let t := t₀.predictor A R₀ U
  refine ⟨V.delay t,⟨V,r,k,t,hv hm ha,he,hmem,le_rfl,rfl⟩,rfl,rfl,?_⟩
  intro B γ μ X φ h' ha' ht'
  obtain ⟨π,hπ,hi⟩ := hu h'.uniform
  have hv := (h'.lower (by omega : 0 < d) (by omega)).embeds hi hπ ha' ht' hF
    hg.retracts hS ht.context hd hk ht.ample hp hq hr h₀ hm
  exact ⟨locate X π,hv.delay t⟩
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.FibreBundle
section -- module Hilbert16.Flags.SampleReturned
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck RealProfile
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {μ : Filter γ}
    {n d k r : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {y : ι→ℝ}
    {P : Profile n ι} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {φ : γ→ℂ→ι→ℂ} {g : α→ℂ × (ι→ℂ)→ι→ℂ}
    {X : L.TargetFamily μ B («Y»:=ι→ℂ)} {a : α} {i : Fin (n+1)}
variable {A p R₀ U q δ η : ℝ} {τ : γ→β × ℂ} {T : L.Roaming m A R₀ U q 0}
    {Z : ℕ→β × ℂ→Point n (ι→ℂ)} {b : (ι→ℂ)→ι→ℂ} {s : Filter γ} {t : ℕ}
variable [l.NeBot]
    {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)} {H : Set (L.RaySet bg y)}
variable {D : L.Deck μ ι} {B₀ M : ℝ} {k : ℕ} {x₀ : γ × ℂ→Point n (ι→ℂ)}
lemma sample_rises (h : D.Data bg y M A B₀ q d k) {e : Filter (γ × ℂ)}
    (he : ∀ δ>0,e ≤ D.active bg B₀ i A q δ) :
    Tendsto (Complex.re ∘ coord i ∘ D.raw bg i) e atTop := by
  obtain ⟨s,V,⟨Q,K,hQ,hV⟩,_,hv,ht⟩ := h.attests (i:=i)
  obtain ⟨δ,hδ,h₀⟩ := ((TestPath.small_parameters one_pos).and (ht 1 one_pos)).exists
  have h₁ := (he δ hδ.1).trans h₀
  have h₂ := (hV.part_sizes hQ h.analytic h.symmetry h.fixed h.ample (by linarith [h.low] : 2≤q+1) ⟨one_pos,le_rfl⟩ i).1
  exact (h₂.mono_left h₁).congr' ((hv.filter_mono (h₁.trans inf_le_left)).fun_comp (Complex.re ∘ coord i))
theorem sample_returned (hB : B ≤ B₀) (h : D.Data bg y M A B₀ q d k) (hh : h.packet x₀ ∈ S)
    (hv : D.Contains bg X A p q) (ha : D.a = X.anchor)
    (hr : ∀ i,D.raw bg i ∘ X.select =ᶠ[μ] P.regained bg X i)
    (ht : x₀ ∘ X.select =ᶠ[μ] bottom X bg (P.ordinary L bg)) :
    P.Returned bg X y A p S E H := by
  have hu {i s} (hs : Carries X A p i s) (δ : ℝ) (hd : 0 < δ) :
      map X.select s ≤ D.active bg B₀ i A q δ :=
    ((hv i _ _ (half_pos hd) (half_lt_self hd)).mono_left (hs _ (half_pos hd))).mono_right (active_longer hB)
  have hl {i s} (hs : Carries X A p (prev i) s) :
      D.previous bg x₀ i ∘ X.select =ᶠ[s] P.lowerAt bg X i := by
    unfold previous lowerAt
    split
    · exact ht.filter_mono hs.base
    exact (hr _).filter_mono hs.base
  constructor
  · intro i
    refine ⟨h.sight i,.inl (.inr ⟨h.packet x₀,hh,rfl⟩),?_⟩
    filter_upwards [TestPath.small_parameters one_pos] with δ hd
    filter_upwards [TestPath.small_parameters (half_pos hd.1)] with η hη
    intro R hR
    change ∀ᶠ x in D.active bg B₀ i A q δ,(D.raw bg i x,x.2)∈R at hR
    change ∀ᶠ x in X.part A p i η,(P.regained bg X i x,X.place x)∈R
    have hm := (hv i η δ hη.1 (hη.2.trans_lt (half_lt_self hd.1))).mono_right (active_longer hB)
    filter_upwards [hm.eventually hR,(hr i).filter_mono (show X.part A p i η ≤ μ from inf_le_left)] with x hx he
    rw [←he];exact hx
  · intro i s hs hs' _
    have hj := sample_rises h (hu hs)
    have he : (h.packet x₀).trace i (map X.select s) hj ∈ Outward.allSamples S E H i :=
      .inl (.inl ⟨_,hh,_,hj,fun δ hd => le_inf (hu hs δ hd) (hu hs' δ hd),rfl⟩)
    refine ((Outward.enters he).comp tendsto_map).congr' ?_
    filter_upwards [(hr i).filter_mono hs.base,hl hs'] with x hb he
    change TracePoint.mk ((D.raw bg i ∘ X.select) x) ((D.previous bg x₀ i ∘ X.select) x) (D.a x,X.place x) = _
    rw [ha,hb,he];rfl
  · intro i s hs hs' _ hr' hz
    have hj := sample_rises h (hu hs)
    have hz' : L.SingleBorder y bg i false (map (D.raw bg i) (map X.select s)) := by
      rwa [map_map,map_congr ((hr i).filter_mono hs.base)]
    have hv : D.Inward bg y B₀ A q i (map X.select s) :=
      ⟨fun δ hd => le_inf (hu hs δ hd) (hu hs' δ hd),hz'.le⟩
    refine ⟨D.junction bg x₀ i (map X.select s) hj,
      ⟨.inl (.inl (.inr ⟨h.packet x₀,hh,i,rfl,_,hj,hv,rfl⟩)),i,rfl,false,hz'⟩,?_⟩
    intro R hR
    change ∀ᶠ x in s,(coord i ((D.raw bg i ∘ X.select) x),(D.raw bg i ∘ X.select) x,(D.previous bg x₀ i ∘ X.select) x)∈R at hR
    change ∀ᶠ x in s,(coord i (P.regained bg X i x),P.regained bg X i x,P.lowerAt bg X i x)∈R
    filter_upwards [hR,(hr i).filter_mono hs.base,hl hs'] with x hx hb ha
    rwa [hb,ha] at hx
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.SampleReturned
section -- module Hilbert16.Flags.SeamReturns
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {φ : β→ℂ→ι→ℂ} {N : ℕ}
open Layout.Deck Metric
variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : ℝ}
    {ha : Tendsto a m l}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
variable {s : ℝ} {i : Fin (n+1)}
variable {t : PanelGate l} {hU : 2≤U}
variable {u' : ℝ} {U₁ : ι→ℂ}
variable {X' : L.TargetFamily m B (Y:=ι→ℂ)}
lemma Accepts.sample [m.NeBot] (h : (Accepts L bg P g b y y (GateRegister.samples (rawGate L bg y P g b) t) (GateRegister.individuals (rawGate L bg y P g b) t)) M A B₀ p R₀ U q r k N hU)
    (hb : b=P.ordinary L bg) (hg : Section L B y bg P g y)
    (hB : B ≤ B₀) (hp : 2≤u) (hu : u<p) (hr : u≤(r:ℝ)) (hk : r ≤ k) (hd : k+2 ≤ d)
    (hX : P.Origin bg y X' φ d) : P.Returned bg X' y A u (GateRegister.samples (rawGate L bg y P g b) t) (GateRegister.individuals (rawGate L bg y P g b) t) (GateTriple.groups (rawTriple L bg y P g b) t) := by
  let ψ := Profile.interpolant y X' φ d
  let χ := state g X'.anchor ψ
  obtain ⟨C,hC⟩ := hX.seed.recedes
  obtain ⟨ht,hv⟩ := h hX.far (fun B => Pilot.gaussian (B:=B) hC)
  have hh : ∀ᶠ x in m,Contact (k+2) (χ x) (φ x) (X'.place x).re := by
    filter_upwards [hg.contact hX] with x hx
    exact ⟨hx.left,hx.right,fun j hj => hx.agrees j (hj.trans hd)⟩
  refine Profile.sample_returned hB ht hv.sample
    (hX.contains_packet ht.analytic hh hd hk ht.symmetry (ht.fixed.pos.le.trans ht.ample) hp hu hr)
    rfl (hX.raw_packet ht.analytic hh hd) ?_
  filter_upwards [hC.accurate] with x hx
  have he : ψ x (X'.place x)=X'.ord x := (request d (φ x) (X'.place x) (X'.ord x)).hits y 1 one_ne_zero hx
  change L.jointPoint bg (X'.anchor x) (X'.place x,b (ψ x (X'.place x)))=_
  rw [he,hb];rfl
lemma Accepts.batch (h : (Accepts L bg P g b y y (GateRegister.samples (rawGate L bg y P g b) t) (GateRegister.individuals (rawGate L bg y P g b) t)) M A B₀ p R₀ U q r k N hU)
    (hg : Section L B₀ y bg P g y) (hb : AnalyticAt ℂ b (lift y)) (hc : b (lift y)=lift y)
    (hs : ∀ᶠ x in 𝓝 (lift y),b (star x)=star (b x))
    (hB : R₀+2 ≤ B₀) (hp : 2≤u) (hu : u<q) (hq : q<U) (hw : U<p)
    (hr : u≤(r:ℝ)) (hk : r ≤ k) (hd : k+2 ≤ d) (ht : t.Enables A R₀ U r k) :
    ∀ᶠ a in l,∃ F' ∈ (GateTriple.groups (rawTriple L bg y P g b) t),F'.A=A ∧ F'.a=a ∧ P.CoversLandings bg y b u (d+1) F' := by
  let C₀ := Gaussian.Request.requests y d 2
  let ψ := fun x : Gaussian.Request ι d => x.path y 1 0
  have hv := Gaussian.Request.requests.receding y d 2
  have he : Gaussian.Request.Receding Prod.snd y 2 (l ×ˢ C₀) := Gaussian.Request.tendsto_requests.mp tendsto_snd
  obtain ⟨D₀,ε,T,hd',hh⟩ := Accepts.family (φ:=ψ) h hg.toCarrier hv rfl hB (hp.trans hu.le) hq hw (lt_add_one (-R₀))
  have hz : Profile.Universal C₀ ψ y d := fun {_ _ Q} hQ => ⟨Q,hQ,rfl⟩
  exact Profile.covers_fibres hh hd' hp hu hr hk hd hg hb hc hs ht (Pilot.gaussian hv) (Pilot.gaussian he) hz
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamReturns
section -- module Hilbert16.Flags.SeamReady
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {φ : β→ℂ→ι→ℂ} {N : ℕ}
open Layout.Deck Metric
variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : ℝ}
    {ha : Tendsto a m l}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
variable {s : ℝ} {i : Fin (n+1)}
variable {t : PanelGate l} {hU : 2≤U}
variable {u' : ℝ} {U₁ : ι→ℂ}
public structure Ready (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (P : Profile n ι)
    (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) (b : ((ι → ℂ))→((ι → ℂ))) (y : ι→ℝ) (M : ℝ) : Prop where
  context : L.FreezeContext M y bg
  sections : ∀ B,Section L B y bg P g y
  prepared : Prepared P L bg y
  reflects : P.Reflects y
  ordinary : b=P.ordinary L bg
  analytic : AnalyticAt ℂ b (lift y)
  fixes : b (lift y)=lift y
  mirror : ∀ᶠ x in 𝓝 (lift y),b (star x)=star (b x)
variable (h : Ready L bg P g b y M) (t)
include h
lemma Ready.stable : StableTests L bg P g b y (GateRegister.samples (rawGate L bg y P g b) t) (GateRegister.individuals (rawGate L bg y P g b) t) M := by
  intro R₀ q hq
  obtain ⟨N,hN⟩ := exists_nat_gt (q+2)
  have hU : 2 ≤ q+1 := by linarith
  refine ⟨q+1,lt_add_one q,q+2,by linarith,R₀+2,le_rfl,N,hU,hN.le,?_⟩
  exact rawGate_stable hU (by linarith) h.analytic h.fixes h.mirror (h.sections _).toCarrier (by linarith) t
lemma Ready.adequate : Adequate L bg P g b y (GateRegister.samples (rawGate L bg y P g b) t) (GateRegister.individuals (rawGate L bg y P g b) t) M :=
  (h.stable t).adequate h.context (fun B => (h.sections B).toCarrier) h.prepared h.reflects
lemma Ready.enables (hU : 2 ≤ U) (hR : R₀ ≤ B₀) (hp : U < p) (hN : p ≤ (N:ℝ)) :
    ∀ᶠ A in atTop,∀ᶠ r in atTop,∀ᶠ k in atTop,
      (Accepts L bg P g b y y (GateRegister.samples (rawGate L bg y P g b) t) (GateRegister.individuals (rawGate L bg y P g b) t)) M A B₀ p R₀ U q r k N hU ∧ t.Enables A R₀ U r k ∧ r ≤ k ∧ p ≤ (r:ℝ) := by
  have h₀ := h.prepared.data h.context h.reflects B₀ p (hU.trans hp.le) N hN
  have hs := rawGate_stable (q:=q) (M:=M) (N:=N) hU hR h.analytic h.fixes h.mirror (h.sections _).toCarrier hp t
  filter_upwards [hs,h₀,t.enables_late R₀ U] with A hs hd he
  filter_upwards [hs,hd,he,eventually_ge_atTop N] with r hs hd he hr
  filter_upwards [hs,hd,he,eventually_ge_atTop r] with k hs hd he hk
  refine ⟨?_,he,hk,hN.trans (Nat.cast_le.mpr hr)⟩
  intro β m _ a ha φ hφ
  have hv := hd ha ((h.sections (B₀+2)).toCarrier.fromPilot (hφ _) ha).1
  exact ⟨hv,hs ha hφ hv⟩
theorem Ready.registrations (B u : ℝ) (hu : 2≤u) :
    ∀ᶠ A in atTop,∃ d>0,∃ W' ∈ l,
      (∀ a ∈ W',∃ F' ∈ (GateTriple.groups (rawTriple L bg y P g b) t),F'.A=A ∧ F'.a=a ∧ P.CoversLandings bg y b u d F') ∧
      P.Returns L bg y B A u d W' (GateRegister.samples (rawGate L bg y P g b) t) (GateRegister.individuals (rawGate L bg y P g b) t) (GateTriple.groups (rawTriple L bg y P g b) t) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (u+3)
  have hU : 2≤u+2 := by linarith
  have h₀ := h.enables t (q:=u+1) (R₀:=B) (B₀:=B+2) hU (by linarith) (by linarith) hN.le
  filter_upwards [h₀] with A h₀
  obtain ⟨r,h₀⟩ := h₀.exists
  obtain ⟨k,ha,he,hk,hr⟩ := h₀.exists
  have hr' : u ≤ (r:ℝ) := by linarith
  have hW := ha.batch (h.sections _) h.analytic h.fixes h.mirror le_rfl hu (by linarith) (by linarith)
    (by linarith) hr' hk (d:=k+2) le_rfl he
  refine ⟨k+2+1,by omega,_,hW,fun _ h => h,?_⟩
  intro γ μ _ T φ hl hW'
  by_cases hm : Tendsto T.anchor μ l
  · exact ha.sample h.ordinary (h.sections B) (by linarith) hu (by linarith) hr' hk (by omega) (hl.origin hm)
  obtain ⟨a,_,ha',ht⟩ := T.far.resolve_left hm
  obtain ⟨x,hx,hx'⟩ := (hW'.and ha').exists
  rw [hx'] at hx
  obtain ⟨V',hV,hA,hv,hs⟩ := hx
  change V'.a=a at hv
  rw [←hv] at ha'
  obtain ⟨π,hπ⟩ := hs hl ha' ht
  rw [h.ordinary] at hπ
  have h₁ := hπ.returned (S:=(GateRegister.samples (rawGate L bg y P g b) t)) (E:=(GateRegister.individuals (rawGate L bg y P g b) t)) ha' hV hm
  rwa [hA] at h₁
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamReady
section -- module Hilbert16.Flags.SeamReadiness
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {φ : β→ℂ→ι→ℂ} {N : ℕ}
open Layout.Deck Metric
variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : ℝ}
    {ha : Tendsto a m l}
    {H : α→ℂ × (ι→ℂ)→ℂ}
variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
variable {s : ℝ} {i : Fin (n+1)}
variable {t : PanelGate l} {hU : 2≤U}
variable {u' : ℝ} {U₁ : ι→ℂ}
variable (h : Readiness L bg y P g M) (t)
include h
omit [l.NeBot] in
lemma Readiness.packet : Ready L bg P g (P.ordinary L bg) y M :=
  ⟨h.context,h.sectionAt,h.prepared,h.reflects,rfl,h.ready.analytic,h.ready.value,h.symm⟩
theorem Readiness.returns (B u : ℝ) (hu : 2≤u) :
    ∀ᶠ A in atTop,∃ d>0,∃ W' ∈ l,
      (∀ a ∈ W',∃ F' ∈ (GateTriple.groups (rawTriple L bg y P g (P.ordinary L bg)) t),F'.A=A ∧ F'.a=a ∧ P.CoversLandings bg y (P.ordinary L bg) u d F') ∧
      P.Returns L bg y B A u d W' (GateRegister.samples (rawGate L bg y P g (P.ordinary L bg)) t) (GateRegister.individuals (rawGate L bg y P g (P.ordinary L bg)) t) (GateTriple.groups (rawTriple L bg y P g (P.ordinary L bg)) t) := by
  exact h.packet.registrations t B u hu
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.SeamReadiness
section -- module Hilbert16.Flags.AxisAnalytic
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {s : Filter (Point n (ι→ℂ))} {H : Point n (ι→ℂ)→ℂ} {M : ℝ}
lemma State.center (hg : State e y g v 0) :
    Tendsto (fun x => (output g x).2) (SProd.sprod e (𝓝 y)) (𝓝 (lift v)) := by
  let u : ((α × ℝ) × (ι → ℝ))→ℝ := fun x => x.1.2
  let a : ((α × ℝ) × (ι → ℝ))→α := fun x => x.1.1
  let φ : ((α × ℝ) × (ι → ℝ))→ℂ→((ι → ℂ)) := fun x _ => lift x.2
  have hφ : Curves (SProd.sprod e (𝓝 y)) u φ y 0 :=
    ⟨.of_forall (fun _ => ⟨analyticAt_const,.of_forall fun _ => rfl⟩),
      (analytic_lift _).continuousAt.tendsto.comp tendsto_snd,fun _ hk hu => (by omega)⟩
  exact (hg.curves (a:=a) hφ tendsto_fst).limit
theorem Readiness.hol [l.NeBot] (h : Readiness L bg y P g M)
    (hs : Tendsto (fun x => L.jointPoint bg x.1.1 (output g x)) (moving l B ×ˢ 𝓝 y) s)
    (hh : ∀ᶠ x in s,AnalyticAt ℂ H x) : Hol (moving l B) y L bg g H := by
  have hb : L.Holo B 0 (fun _ _ => 0) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  have ha := ArcCenters.near_background h.context.analytic ((h.carrier B).states 0).center
  have hd : Tendsto (fun x : ((α × ℝ) × (ι → ℝ)) => x.1.1) (moving l B ×ˢ 𝓝 y) l := tendsto_fst.comp tendsto_fst
  have hu : ∀ᶠ x in moving l B ×ˢ 𝓝 y,-B ≤ x.1.2 :=
    (tendsto_snd.comp tendsto_fst).eventually (eventually_mem_principal (Ici (-B)))
  filter_upwards [hs.eventually hh,ha,hu,hd.eventually (L.holomorphic_strip B 0 0 (Fin.last n))] with x hx ha hu hd
  exact hx.comp_of_eq (L.jointPoint_analytic bg (b:=fun _ _ => 0) ha (fun j _ => by
    simpa only [point_zero] using (hd _ hb _ hu 0 (by simp)).2.2 _ (Fin.le_last j))) rfl
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.AxisAnalytic
section -- module Hilbert16.Flags.Intrinsic.ProfileAxis
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (g : α → ℂ × (ι→ℂ) → ι→ℂ)
public def axisPoint (x : (α × ℝ) × (ι → ℝ)) := L.jointPoint bg x.1.1 (output g x)
public def axisFilter (y : ι→ℝ) := ⨆ B : ℝ,map (axisPoint L bg g) (moving l B ×ˢ 𝓝 y)
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.Intrinsic.ProfileAxis
section -- module Hilbert16.Flags.AxisFilter
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {P' : Profile n ι} {g' : α → ℂ × (ι→ℂ)→ι→ℂ} {M N : ℝ}
omit [Fintype ι] in
lemma axis_moves (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) (y : ι→ℝ) (B : ℝ) :
    Tendsto (axisPoint L bg g) (moving l B ×ˢ 𝓝 y) (axisFilter L bg g y) :=
  le_iSup (fun B => map (axisPoint L bg g) (moving l B ×ˢ 𝓝 y)) B
omit [Fintype ι] in
lemma axis_fixed (L : Layout f l n) (bg : Fin (n+1)→((ι → ℂ))→ℂ) (g : α→(ℂ × (ι → ℂ))→((ι → ℂ))) (y : ι→ℝ) :
    l.bind (fun a => map (axisPoint L bg g) (fixed a ×ˢ 𝓝 y)) ≤ axisFilter L bg g y := by
  intro S hS
  exact fixed_prod ((axis_moves L bg g y 0).eventually hS)
lemma State.real (h : State e y g v 0) :
    ∀ᶠ x in (SProd.sprod e (𝓝 y)),lift (retract (output g x).2) = (output g x).2 := by
  filter_upwards [eventually_all.mpr h.field] with x hx
  exact funext fun i => Complex.ext rfl (hx i).2.self_of_nhds.symm
theorem Retracts.axis_le (h : Retracts L bg P g)
    (hp : ∀ w,P'.solves (n+1) w → P.solves (n+1) w) (hg : ∀ B,Carrier L B y bg P' g' y) :
    axisFilter L bg g' y ≤ axisFilter L bg g y := by
  refine iSup_le fun B => ?_
  let w (x : ((α × ℝ) × (ι → ℝ))) := (x.1,retract (output g' x).2)
  have hr : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
  have ht : Tendsto w (moving l B ×ˢ 𝓝 y) (moving l B ×ˢ 𝓝 y) :=
    tendsto_fst.prodMk (hr.continuousAt.tendsto.comp ((hg B).states 0).center)
  refine ((axis_moves L bg g y B).comp ht).congr' ?_
  filter_upwards [(hg B).charts,((hg B).states 0).real] with x hx hr
  have he : enter (parameter (w x))=output g' x := Prod.ext rfl hr
  have hs : P.solves (n+1) (L.jointPoint bg x.1.1 (enter (parameter (w x)))) := by
    rw [he];exact hp _ hx.here.2
  have hu : output g (w x)=output g' x := Prod.ext rfl ((h _ _ hs).trans hr)
  exact congrArg (L.jointPoint bg x.1.1) hu
theorem Readiness.axis_step (h : Readiness L bg y P g M)
    (hg : Readiness L bg y (P.step (lift v) D) g' N) :
    axisFilter L bg g' y ≤ axisFilter L bg g y :=
  (h.sectionAt 0).retracts.axis_le (P':=P.step (lift v) D) (fun _ hs => hs.1) hg.carrier
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.AxisFilter
section -- module Hilbert16.Flags.PilotDisc
noncomputable section
open Function Set Filter Topology Complex Metric
namespace Hilbert16.Flags.RealProfile
open Layout Deck Complexify
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {s : Filter γ}
    {n : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {P : Profile n ι}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {y : ι→ℝ} {φ : β→ℂ→ι→ℂ} {U : β→ℝ→ℝ}
theorem Pilot.plus (y : ι→ℝ) (ha : ∀ x z,AnalyticAt ℂ (φ x) z)
    (hr : ∀ x (u : ℝ),lift (retract (φ x u)) = φ x u)
    (hb : ∀ᶠ x in m,∀ u : ℝ,∀ z ∈ closedBall (u:ℂ) 1,‖φ x z‖ ≤ U x u)
    (ht : Tendsto (fun x => U x.1 x.2.re) (late m B) (𝓝 0))
    (hf : ∀ᶠ x in m,Tendsto (U x) atTop (𝓝 0)) :
    Pilot m B y (fun x z => lift y+φ x z) := by
  let ψ x z := lift y+φ x z
  have hh (x : β) (z : ℂ) : AnalyticAt ℂ (ψ x) z := analyticAt_const.add (ha x z)
  have he (x : β) (u : ℝ) : lift (retract (ψ x u))=ψ x u := by
    unfold ψ
    rw [← hr x u]
    ext j;exact ofReal_add _ _
  have hjet (x : β) (u : ℝ) (k : ℕ) (hk : 0 < k)
      (hc : ∀ z ∈ closedBall (u:ℂ) 1,‖φ x z‖ ≤ U x u) :
      ‖iteratedDeriv k (ψ x) (u:ℂ)‖ ≤ k.factorial * U x u := by
    rw [show ψ x = fun z => lift y+φ x z from rfl,iteratedDeriv_const_add hk]
    have hd : DiffContOnCl ℂ (φ x) (ball (u:ℂ) 1) :=
      ⟨fun _ _ => (ha x _).differentiableAt.differentiableWithinAt,fun _ _ => (ha x _).continuousAt.continuousWithinAt⟩
    simpa only [one_pow,div_one] using norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k one_pos hd
      (fun _ h => hc _ (sphere_subset_closedBall h))
  have hc := (late.far (B:=B)).eventually hb
  have hp : Tendsto (fun x => φ x.1 (x.2.re:ℂ)) (late m B) (𝓝 0) :=
    squeeze_zero_norm' (hc.mono fun _ h => h _ _ (mem_closedBall_self zero_le_one)) ht
  change Pilot m B y ψ
  refine ⟨⟨.of_forall (fun x => ⟨hh _ _,.of_forall (he x.1)⟩),?_,?_⟩,?_,?_⟩
  · simpa only [add_zero] using hp.const_add (lift y)
  · intro k hk
    refine squeeze_zero_norm' (hc.mono fun x h => hjet _ _ k hk (h _)) ?_
    simpa only [mul_zero] using ht.const_mul (k.factorial:ℝ)
  · intro N
    filter_upwards [hf,hb] with x hf hb
    refine ⟨.of_forall (fun u => ⟨hh x u,.of_forall (he x)⟩),?_,?_⟩
    · have hp' : Tendsto (fun u : ℝ => φ x u) atTop (𝓝 0) :=
        squeeze_zero_norm' (.of_forall (fun u => hb u _ (mem_closedBall_self zero_le_one))) hf
      simpa only [add_zero] using hp'.const_add (lift y)
    intro k hk _
    refine squeeze_zero_norm' (.of_forall (fun u => hjet x u k hk (hb u))) ?_
    simpa only [mul_zero] using hf.const_mul (k.factorial:ℝ)
  refine ⟨1,⟨one_pos,le_rfl⟩,‖lift y‖+1,by positivity,?_⟩
  filter_upwards [ht.eventually_le_const one_pos,hc] with x ht hc z hz
  exact ⟨hh _ _,(norm_add_le _ _).trans (add_le_add_right ((hc _ z hz).trans ht) _)⟩
lemma Pilot.window (C : P.Columns E) {b : E} (hy : C.prj (lift y) = incline E b)
    (w : β→E) {t : β→ℂ→ℂ} (ha : ∀ x z,AnalyticAt ℂ (t x) z)
    (hr : ∀ x (u : ℝ),(t x u).im=0)
    (hb : ∀ᶠ x in m,∀ u : ℝ,∀ z ∈ closedBall (u:ℂ) 1,‖t x z‖ * ‖C.inc (incline E (w x))‖ ≤ U x u)
    (ht : Tendsto (fun x => U x.1 x.2.re) (late m B) (𝓝 0))
    (hf : ∀ᶠ x in m,Tendsto (U x) atTop (𝓝 0)) :
    Pilot m B y (fun x z => C.window y (radial b (w x) (t x z))) := by
  simp only [Profile.Columns.window,radial,hy,add_sub_cancel_left,map_smul]
  refine Pilot.plus y (fun x z => (ha x z).smul analyticAt_const) ?_ ?_ ht hf
  · intro x u
    rw [← C.real (w x)]
    have he : t x u = ((t x u).re:ℂ) := Complex.ext rfl (hr x u)
    rw [he]
    ext j;simp [Complexify.lift,retract,mul_re]
  filter_upwards [hb] with x h u z hz
  rw [norm_smul]
  exact h u z hz
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.PilotDisc
section -- module Hilbert16.Flags.PilotLines
noncomputable section
open Function Set Filter Topology Complex Metric
namespace Hilbert16.Flags.RealProfile
open Layout Deck Complexify
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {s : Filter γ}
    {n : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {P : Profile n ι}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {y : ι→ℝ} {φ : β→ℂ→ι→ℂ} {U : β→ℝ→ℝ}
lemma disc_low {u : ℝ} {z : ℂ} (hz : z ∈ closedBall (u:ℂ) 1) :
    u-1 ≤ z.re ∧ |z.im|≤1 := by
  rw [mem_closedBall,dist_eq_norm] at hz
  have hr := (abs_le.mp ((abs_re_le_norm _).trans hz)).1
  rw [sub_re,ofReal_re] at hr
  exact ⟨by linarith,by simpa using (abs_im_le_norm _).trans hz⟩
variable (C : P.Columns E) {b : E} (hy : C.prj (lift y)=incline E b) (L)
include hy
lemma Pilot.radial_line [l.NeBot] (w : E) (B : ℝ) :
    Pilot l B y (fun a z => C.window y (radial b w (L.inverseLeast a z))) := by
  let d a u := L.slow 0 a*(Real.exp (u-1)/2)
  let K := ‖C.inc (incline E w)‖
  have hs := L.slow_grows L.zero_free
  have h' (u : ℝ) : 0 < Real.exp (u-1)/2 := half_pos (Real.exp_pos _)
  have ht : Tendsto (fun x => d x.1 x.2.re) (late l B) atTop := by
    refine tendsto_atTop_mono' _ ?_ ((hs.atTop_mul_const (h' (-B))).comp late.far)
    filter_upwards [late.low,late.far.eventually (hs.eventually_ge_atTop 0)] with x h h₀
    change L.slow 0 x.1*(Real.exp (-B-1)/2) ≤ L.slow 0 x.1*(Real.exp (x.2.re-1)/2)
    gcongr
  refine Pilot.window C hy (fun _ => w) (U:=fun a u => Real.exp (-d a u)*K) ?_ ?_ ?_ ?_ ?_
  · intro a z;unfold inverseLeast;fun_prop
  · intro a u;simp [inverseLeast,← ofReal_exp,← ofReal_mul,← ofReal_neg]
  · filter_upwards [hs.eventually_ge_atTop 0] with a ha u z hz
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [inverseLeast,Complex.norm_exp,Complex.neg_re,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
      Real.exp_le_exp,neg_le_neg_iff,Complex.exp_re]
    apply mul_le_mul_of_nonneg_left _ ha
    obtain ⟨h₁,h₂⟩ := disc_low hz
    have h₃ := abs_le.mp h₂
    have h₄ : 1/2 ≤ Real.cos z.im := by
      nlinarith [Real.one_sub_sq_div_two_le_cos (x:=z.im),h₃.1,h₃.2]
    rw [div_eq_mul_one_div]
    exact mul_le_mul (Real.exp_le_exp.mpr h₁) h₄ (by norm_num) (Real.exp_pos _).le
  · simpa only [zero_mul,comp_apply] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).mul_const K
  filter_upwards [hs.eventually_gt_atTop 0] with a ha
  have he : Tendsto (fun u : ℝ => u-1) atTop atTop := tendsto_id.atTop_add (tendsto_const_nhds (x:=(-1:ℝ)))
  have hv : Tendsto (d a) atTop atTop :=
    ((Real.tendsto_exp_atTop.comp he).atTop_div_const two_pos).const_mul_atTop ha
  simpa only [zero_mul,comp_apply] using
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hv)).mul_const K
lemma Pilot.ordinary_line {w : β→E} (hw : Tendsto w m (𝓝 b)) (B : ℝ) :
    Pilot m B y (fun x z => C.window y (radial b (w x-b) (Complex.exp (-z)))) := by
  let K x := ‖C.inc (incline E (w x-b))‖
  have ht : Tendsto K m (𝓝 0) := by
    have hv := (C.inc.continuous.tendsto _).comp (((incline E).continuous.tendsto _).comp (hw.sub_const b))
    simpa only [sub_self,map_zero,norm_zero,comp_apply] using hv.norm
  refine Pilot.window C hy (fun x => w x-b) (U:=fun x u => Real.exp (-u+1)*K x)
    (fun x z => analyticAt_id.neg.cexp) (fun x u => by rw [← ofReal_neg,← ofReal_exp,ofReal_im]) ?_ ?_ ?_
  · refine .of_forall fun x u z hz => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_exp,Complex.neg_re,Real.exp_le_exp]
    linarith [(disc_low hz).1]
  · have hv := (ht.comp (late.far (B:=B))).const_mul (Real.exp (B+1))
    rw [mul_zero] at hv
    refine squeeze_zero' (.of_forall fun x => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) ?_ hv
    filter_upwards [late.low] with x hx
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)
  refine .of_forall fun x => ?_
  have he : Tendsto (fun u : ℝ => -u+1) atTop atBot :=
    tendsto_neg_atTop_atBot.atBot_add (tendsto_const_nhds (x:=(1:ℝ)))
  simpa only [zero_mul,comp_apply] using (Real.tendsto_exp_atBot.comp he).mul_const (K x)
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.PilotLines
section -- module Hilbert16.Flags.VoyageReal
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
open Layout.Deck Metric
variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : β→ℝ}
    {ha : Tendsto a m l} {T : L.Roaming m A R₀ U q 0}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y')} {E' : Set (TestPath.FixedSet L bg y')}
variable {s : ℝ} {i : Fin (n+1)}
variable {u' : ℝ} {U₁ : ι→ℂ}
variable [m.NeBot]
    {ht : (restored P L bg a ha r k (state g a φ) φ).Data bg y' M A B₀ p r N}
    (h : Voyage (restored P L bg a ha r k (state g a φ) φ) (base L bg a φ b) ht T ε S E')
include h
omit [m.NeBot] in
theorem Voyage.ray (hp : Pilot m B₀ y φ) (hg : Section L B₀ y bg P g y')
    (hh : Hol (moving l B₀) y L bg g D.root) (hs : ∀ᶠ x in m,T.stage 0 x ≤ 0) :
    ∀ᶠ x in m,AnalyticOnNhd ℝ (fun t : ℝ => D.root ((route (restored P L bg a ha r k (state g a φ) φ) bg ε (base L bg a φ b)) (n+1) (x,t))) (Ici 0) := by
  filter_upwards [hs,T.every.mp (h.analytic hp hg hh)] with x hx ha u hu
  have hu' := hx.trans hu
  have hh := ha (u:ℂ) ((T.D x).ray_zone _ ((T.back 0 x).le.trans hu')) hu'
  exact (hh.restrictScalars (𝕜:=ℝ)).comp (ofRealCLM.analyticAt _)
omit [m.NeBot] in
theorem Voyage.at_zero (hB : 0 ≤ B₀) :
    ∀ᶠ x in m,∀ i : Fin (n+1),(route (restored P L bg a ha r k (state g a φ) φ) bg ε (base L bg a φ b)) (i.val+1) (x,0) = L.jointPoint bg (a x) (0,g (a x) (0,φ x 0)) := by
  have hm : Tendsto (fun x => (x,(0:ℂ))) m (late m B₀) :=
    late.arrives tendsto_id (.of_forall fun _ => neg_nonpos.mpr hB) tendsto_const_nhds
  filter_upwards [hm.eventually (ht.axis h.small)] with x hx i
  have he := (hx (i.val+1)).2.eq_of_nhds
  change ((restored P L bg a ha r k (state g a φ) φ)).shift bg ε (i.val+1) x (0:ℝ)=predict r (state g a φ x) (0:ℝ) at he
  rw [predict_axis,ofReal_zero] at he
  exact congrArg (fun w => L.jointPoint bg (a x) (0,w)) he
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.VoyageReal
section -- module Hilbert16.Flags.AxisGeometry
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β ι : Type} [Fintype ι] {B : Box} {D : System α}
    {G : StateGraph D B} {m : Filter β} {l : Filter α} {L : Layout D.f l D.n}
    {bg : Fin (D.n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile D.n ι}
    {g : α→ℂ × (ι→ℂ)→ι→ℂ} {C : P.Columns B.Y}
    {view : B.X × B.Y → Point D.n (ι→ℂ)} {s : Filter (Point D.n (ι→ℂ))}
    {V : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar} {u : Exponent (D.n+1)}
    {M : ℝ} {O : Set (ComplexSpace B.Y)} {t : PanelGate l}
public structure AxisGeometry (G : StateGraph D B) (L : Layout D.f l D.n) (bg : Fin (D.n+1)→((ι→ℂ))→ℂ)
    (y : ι→ℝ) (P : Profile D.n ι) (g : α→ℂ × ((ι→ℂ))→((ι→ℂ))) (C : P.Columns B.Y)
    (view : (B.X × B.Y)→Point D.n ((ι→ℂ))) (s : Filter (Point D.n ((ι→ℂ)))) : Prop where
  center : C.prj (Complexify.lift y)=incline B.Y B.b
  analytic : ∀ᶠ x in B.blurred,AnalyticAt ℝ view x
  reaches : Tendsto view B.blurred s
  states : ∀ R : ℝ,Tendsto (fun x => L.jointPoint bg x.1.1 (RealProfile.output g x))
    (RealProfile.moving l R ×ˢ 𝓝 y) s
  first : ∀ᶠ x in B.blurred,(view x).1 0=(G.W.Z (Fin.last D.n) x:ℂ)
  scales : ∀ᶠ x in B.nearby,∀ i,(view x).1 i=(G.W.Z i.rev x:ℂ)
  samples : ∃ a,Tendsto a B.blurred l ∧
    ∀ᶠ x in B.blurred,L.jointPoint bg (a x) (0,g (a x) (0,C.window y (incline B.Y x.2)))=view x
namespace AxisGeometry
variable (h : G.AxisGeometry L bg y P g C view s)
include h
lemma monomial (u : Exponent (D.n+1)) :
    powerFn u ∘ view =ᶠ[B.nearby] Complex.ofReal ∘ G.W.monomial u := by
  filter_upwards [h.scales] with x hx
  change Complex.exp (-∑ i : Fin (D.n+1),(ofLex u i:ℂ)*(view x).1 i.rev)=_
  simp [hx,Scales.monomial,Scales.charge,Finset.sum_apply]
omit h in
public def normalized (view : (B.X × B.Y)→Point D.n ((ι→ℂ))) (V : Tree D.n ((ι→ℂ)) (D.n+1)) (u : Exponent (D.n+1)) :=
  (V.root / powerFn u) ∘ view
lemma normal (hv : ∀ᶠ x in s,AnalyticAt ℂ V.root x)
    (hf : V.root ∘ view =ᶠ[B.nearby] Complex.ofReal ∘ f) (u : Exponent (D.n+1)) :
    (∀ᶠ x in B.blurred,AnalyticAt ℝ (normalized view V u) x) ∧
      (normalized view V u =ᶠ[B.nearby] Complex.ofReal ∘ G.W.normalize u f) := by
  constructor
  · filter_upwards [h.reaches.eventually hv,h.analytic] with x hx ha
    exact ((hx.div (analytic_powerFn _ u) (Complex.exp_ne_zero _)).restrictScalars (𝕜:=ℝ)).comp ha
  filter_upwards [hf,h.monomial u] with x hx he
  exact (congrArg₂ (·/·) hx he).trans (Complex.ofReal_div ..).symm
omit h [Fintype ι] in
lemma products {W : Fin (D.n+1)→β × ℂ→ℂ} {z : β × ℂ} {w : Point D.n (ι→ℂ)}
    (hw : ∀ i,W i z=w.1 i) (u : Exponent (D.n+1)) :
    Moving.products W (Moving.coefficients u) (Fin.last D.n) z=(powerFn u w)⁻¹ := by
  have he : Finset.Iic (Fin.last D.n)=Finset.univ := by ext j;simp [Fin.le_last]
  rw [Moving.products,he]
  change (∏ i : Fin (D.n+1), Complex.exp ((ofLex u i.rev:ℂ)*W i z)) =
    (Complex.exp (-∑ i : Fin (D.n+1),(ofLex u i:ℂ)*w.1 i.rev))⁻¹
  simp only [hw,Complex.exp_neg,inv_inv,Complex.exp_sum]
  simpa only [Fin.revPerm_apply,Fin.rev_rev] using
    (Equiv.prod_comp Fin.revPerm (fun j : Fin (D.n+1) => Complex.exp ((ofLex u j:ℂ)*w.1 j.rev)))
end AxisGeometry
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.AxisGeometry
section -- module Hilbert16.Flags.AxisLimitSlope
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : B.Scalar}
  {U : Tree D.n Y (D.n+1)} {O : Set (ComplexSpace B.Y)} {ρ : ComplexSpace B.Y → Y}
  {g : B.Y→ℝ}
theorem SeamTests.targets (h : G.SeamTests U ρ O f) (hc : U.Cleared (ρ '' O) 0) :
    ∀ᶠ w in 𝓝 B.b,Tendsto (fun i => (f (B.x i,w):ℂ)) atTop (𝓝 (U.centerValue (ρ (incline B.Y w)))) := by
  obtain ⟨d,_,hd⟩ := hc.first_cost
  obtain ⟨g,hg,he,ha⟩ := hd.pair_lead h.radial.legal
  obtain ⟨a,_,hr,⟨S⟩⟩ := h.real d 0
  rw [Scales.normalize_zero] at hr
  have ht := S.precise h.radial hg ha
  rw [he] at ht
  filter_upwards [B.blur_near ht,Box.ordinary_near (hr.filter_mono B.ranges_le_nearby)] with w ht hr
  have hs := B.hx.prodMk (tendsto_const_nhds (x:=w))
  have hv := hs.mono_right (prod_mono B.free_le_blur le_rfl)
  have hu : ∀ᶠ i in atTop,‖a (B.x i,w)-U.centerValue (ρ (incline B.Y w))‖ ≤ (G.W.Z (Fin.last D.n) (B.x i,w))⁻¹ :=
    hv.eventually ht
  have he := squeeze_zero_norm' hu (tendsto_inv_atTop_zero.comp ((G.terminal_blur w).comp hv))
  exact (tendsto_sub_nhds_zero_iff.mp he).congr' (hs.eventually hr)
theorem target_slope {a : B.Y→ℝ} (h : B.Limits f g) (ha : AnalyticAt ℝ a B.b)
    (ht : ∀ᶠ w in 𝓝 B.b,Tendsto (fun i => f (B.x i,w)) atTop (𝓝 (a w))) (v : B.Y) :
    axial a 1 v B.b = axial g 1 v B.b := by
  have hs : B.VanishesAtTargets (Box.residual f a 0 v) := by
    rw [Box.residual_zero]
    filter_upwards [ht] with w ht
    simpa only [sub_self] using ht.sub_const (a w)
  have hd := (h.jets 1 v).sub ((axial_analytic ha 1 v).continuousAt.tendsto.comp tendsto_snd)
  by_contra hn
  let c := |axial g 1 v B.b-axial a 1 v B.b|
  have hc : 0<c := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))
  have hb : ∀ᶠ q in B.ranges,c/2 ≤ |Box.residual f a 1 v q| :=
    hd.abs.eventually_const_le (half_lt_self hc)
  exact (Box.residual_along h.analytic ha 0 v).not_away hs
    ((Box.ordinary_near hb).frequently.mono fun _ hh => ⟨_,half_pos hc,hh⟩)
theorem SeamTests.slope (h : G.SeamTests U ρ O f) (hc : U.Cleared (ρ '' O) 0)
    (hl : B.Limits f g) (v : B.Y) :
    HasDerivAt (fun t : ℝ => U.centerValue (ρ (incline B.Y (B.b+t • v))))
      (axial g 1 v B.b:ℂ) 0 := by
  let a := U.centerValue ∘ ρ ∘ incline B.Y
  have ha : AnalyticAt ℝ a B.b := by
    have hb := mem_of_mem_nhds h.radial.near
    have hh : AnalyticAt ℂ (U.centerValue ∘ ρ) (incline B.Y B.b) := by
      rw [Tree.center_array]
      exact (h.radial.legal.analytic_array _ _ (mem_image_of_mem _ hb)).comp (h.radial.analytic _ hb)
    exact (hh.restrictScalars (𝕜:=ℝ)).comp ((incline B.Y).analyticAt _)
  have hr := (Complex.reCLM.analyticAt _).comp ha
  have ht := h.targets hc
  have he := target_slope hl hr (ht.mono fun _ ht => Complex.continuous_re.continuousAt.tendsto.comp ht) v
  have hz : Complex.ofReal ∘ Complex.re ∘ a =ᶠ[𝓝 B.b] a := by
    filter_upwards [ht] with w ht
    exact tendsto_nhds_unique (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Complex.continuous_re.continuousAt.tendsto.comp ht)) ht
  have hv : Tendsto (fun t : ℝ => B.b+t • v) (𝓝 0) (𝓝 B.b) := by
    have he : Continuous (fun t : ℝ => B.b+t • v) := by fun_prop
    simpa using he.tendsto 0
  have hd := axial_deriv hr 0 v
  simp only [axial_zero,zero_add,he] at hd
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ hd).congr_of_eventuallyEq (hv.eventually hz.symm)
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.AxisLimitSlope
section -- module Hilbert16.Flags.PilotTravel
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {φ : β→ℂ→ι→ℂ} {N : ℕ}
open Layout.Deck Metric
variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : ℝ}
    {ha : Tendsto a m l}
     {H : α→ℂ × (ι→ℂ)→ℂ}
variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
variable {s : ℝ} {i : Fin (n+1)}
variable {t : PanelGate l} {hU : 2≤U}
variable {u' : ℝ} {U₁ : ι→ℂ}
variable [m.NeBot]
theorem Readiness.travel (h : Readiness L bg y P g M)
    (hf : (((rawTriple L bg y P g (P.ordinary L bg))).register t).panel.Fits J D) (hj : (P.ordinary L bg) ⁻¹' J ∈ 𝓝 (lift y))
    (ha : Tendsto a m l) (hφ : ∀ B,Pilot m B y φ) (d : ℕ) :
    ∃ A B U R₀ : ℝ,∃ T : L.Roaming m A R₀ U 2 0,
    ∃ W' : Fin (n+1)→β × ℂ→ℂ,∃ X' : ℕ→β × ℂ→Point n ((ι → ℂ)),
      T.Traversal W' X' J D ∧ T.a =ᶠ[m] a ∧ (∀ x,T.stage d x ≤ 0) ∧
      T.points 0 (T.zone 0) ≤ late m B ∧ X' 0 = (base L bg a φ (P.ordinary L bg)) ∧
      (∀ i,W' i = coord i ∘ X' (i.val+1)) ∧
      (∀ᶠ x in m,∀ i : Fin (n+1),X' (i.val+1) (x,0)=L.jointPoint bg (a x) (0,g (a x) (0,φ x 0))) ∧
      (Hol (moving l B) y L bg g D.root →
        ∀ᶠ x in m,AnalyticOnNhd ℝ (fun u : ℝ => D.root (X' (n+1) (x,u))) (Ici 0)) := by
  let H := h.packet
  let R₀ : ℝ := 10*d+1
  obtain ⟨U,hq,p,hp,B,hB,N,hU,ht⟩ := H.adequate t R₀ 2 le_rfl
  obtain ⟨A,r,ht⟩ := ht.exists
  obtain ⟨k,ht⟩ := ht.exists
  obtain ⟨hv,hs⟩ := ht ha hφ
  have he := (h.carrier B).rays ha ((hφ B).rays (r+2))
  obtain ⟨ε,T,hT,ht⟩ := hs.voyage hB le_rfl hq hp he (lt_add_one (-R₀))
  have hf' : (Outward.single (GateRegister.samples (rawGate L bg y P g (P.ordinary L bg)) t) (GateRegister.individuals (rawGate L bg y P g (P.ordinary L bg)) t)).panel.Fits J D := ⟨hf.legal,(((rawTriple L bg y P g (P.ordinary L bg))).pair t).checked hf.checked⟩
  have hd (x) : T.stage d x ≤ 0 := by rw [Moving.stage,hT];dsimp [R₀];linarith
  have hb : 0 ≤ B := le_trans (by unfold R₀;positivity) hB
  exact ⟨A,B,U,R₀,T,_,_,ht.traversal hf' (hφ B) H.analytic hj,seam_anchors ht.site,hd,
    ht.site.late ht.back,rfl,fun _ => rfl,ht.at_zero hb,
    fun hh => ht.ray (hφ B) (h.sectionAt B) hh (.of_forall fun x => (T.stage_mono (Nat.zero_le d) x).trans (hd x))⟩
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.PilotTravel
section -- module Hilbert16.Flags.AxisRadial
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β ι : Type} [Fintype ι] {B : Box} {D : System α}
    {G : StateGraph D B} {m : Filter β} {l : Filter α} {L : Layout D.f l D.n}
    {bg : Fin (D.n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile D.n ι}
    {g : α→ℂ × (ι→ℂ)→ι→ℂ} {C : P.Columns B.Y}
    {view : B.X × B.Y → Point D.n (ι→ℂ)} {s : Filter (Point D.n (ι→ℂ))}
    {V : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar} {u : Exponent (D.n+1)}
    {M : ℝ} {O : Set (ComplexSpace B.Y)} {t : PanelGate l}
namespace AxisGeometry
variable [l.NeBot] (h : G.AxisGeometry L bg y P g C view s)
    (hr : RealProfile.Readiness L bg y P g M) (hv : ((RealProfile.rawTriple L bg y P g (P.ordinary L bg)).register t).panel.Fits (C.embed L bg y '' O) V)
    (ho : O ∈ 𝓝 (incline B.Y B.b))
include h hr hv ho
omit [l.NeBot] hv in
lemma domain : (P.ordinary L bg) ⁻¹' ((C.embed L bg y) '' O) ∈ 𝓝 (Complexify.lift y) := by
  rw [←h.center] at ho
  exact C.domain hr.ready ho
theorem radial_tests (hc : IsPreconnected O) (ha : AnalyticOnNhd ℂ (C.embed L bg y) O) :
    RadialTests (C.embed L bg y) O V := by
  refine ⟨ho,hc,ha,fun w => ?_⟩
  have hφ := RealProfile.Pilot.radial_line L C h.center w
  obtain ⟨A,B',U,R,T,W,X,ht,ha,hd,he,hx,_⟩ := hr.travel hv (h.domain hr ho) tendsto_id hφ 0
  let S : Survey (D:=D) l ((C.embed L bg y) '' O) V := ⟨l,inferInstance,L,A,R,U,2,some 0,T,W,X,ht⟩
  refine ⟨α,l,inferInstance,S,?_⟩
  change ∀ᶠ x in T.points 0 (T.zone 0),(X 0 x).2=(C.embed L bg y) (radial B.b w (T.Z 0 x)⁻¹)
  rw [hx]
  filter_upwards [(T.anchor _ _).eventually ha] with x ha
  have he : L.inverseLeast x.1 x.2=(T.Z 0 x)⁻¹ := by
    change _ = (Complex.exp (L.path (T.a x.1) (T.b x.1) 0 x.2))⁻¹
    rw [show T.a x.1=x.1 from ha,L.inverseLeast_eq x.1 (T.b x.1)]
  exact congrArg (fun u => (C.embed L bg y) (radial B.b w u)) he
end AxisGeometry
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.AxisRadial
section -- module Hilbert16.Flags.AxisReal
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β ι : Type} [Fintype ι] {B : Box} {D : System α}
    {G : StateGraph D B} {m : Filter β} {l : Filter α} {L : Layout D.f l D.n}
    {bg : Fin (D.n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile D.n ι}
    {g : α→ℂ × (ι→ℂ)→ι→ℂ} {C : P.Columns B.Y}
    {view : B.X × B.Y → Point D.n (ι→ℂ)} {s : Filter (Point D.n (ι→ℂ))}
    {V : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar} {u : Exponent (D.n+1)}
    {M : ℝ} {O : Set (ComplexSpace B.Y)} {t : PanelGate l}
namespace AxisGeometry
variable [l.NeBot] (h : G.AxisGeometry L bg y P g C view s)
    (hr : RealProfile.Readiness L bg y P g M) (hv : ((RealProfile.rawTriple L bg y P g (P.ordinary L bg)).register t).panel.Fits (C.embed L bg y '' O) V)
    (ho : O ∈ 𝓝 (incline B.Y B.b))
include h hr hv ho
theorem read (ha : ∀ᶠ x in s,AnalyticAt ℂ V.root x) (d : ℕ) (u : Exponent (D.n+1)) :
    Nonempty (G.ReadSeam V (C.embed L bg y) O d u (normalized view V u)) := by
  have : B.blurred.NeBot := (B.hits.mono_right B.ranges_le_blurred).neBot
  obtain ⟨a,h₁,h₂⟩ := h.samples
  let q (x : (B.X × B.Y)) (z : ℂ) := radial B.b (x.2-B.b) (Complex.exp (-z))
  let φ (x : (B.X × B.Y)) (z : ℂ) := C.window y (q x z)
  have he (x : (B.X × B.Y)) : q x 0 = incline B.Y x.2 := by simp [q,radial]
  have hφ (R : ℝ) : RealProfile.Pilot B.blurred R y φ :=
    RealProfile.Pilot.ordinary_line C h.center tendsto_snd R
  obtain ⟨A,B',U,R,T,W,X,ht,h₃,hd,hb,hx,hw,hv',ht'⟩ := hr.travel hv (h.domain hr ho) h₁ hφ d
  let S : Survey (D:=D) B.blurred ((C.embed L bg y) '' O) V := ⟨l,inferInstance,L,A,R,U,2,some 0,T,W,X,ht⟩
  have hZ : ∀ᶠ x in B.blurred,∀ i : Fin (D.n+1),X (i.val+1) (x,0)=view x := by
    filter_upwards [h₂,hv'] with x h₂ hv' i
    rw [hv',show φ x 0 = C.window y (incline B.Y x.2) from congrArg (C.window y) (he x),h₂]
  have hq : Tendsto (uncurry q) (T.points 0 (T.zone 0)) (𝓝 (incline B.Y B.b)) := by
    rw [←h.center]
    refine ((C.prj.continuous.tendsto _).comp ((hφ B').limit.mono_left hb)).congr' ?_
    exact .of_forall fun _ => C.window_left y _
  have hq' (x : (B.X × B.Y)) (z : ℂ) : AnalyticAt ℂ (q x) z := (radial_analytic ..).comp analyticAt_id.neg.cexp
  have hz₀ : ∀ᶠ x in B.blurred,T.Z 0 (x,0)=(G.W.Z (Fin.last D.n) x:ℂ) := by
    filter_upwards [h₂,h.first,h₃] with x hx hz ha
    rw [←hz,←hx]
    change Complex.exp (L.path (T.a x) (T.b x) 0 0) = Complex.exp (L.jointPath _ bg 0 _)
    rw [ha,L.jointPath_free L.zero_free (T.b x)]
    rfl
  have hz : ∀ᶠ x in B.blurred,Moving.surveyed W X V u (x,0)=normalized view V u x := by
    filter_upwards [hZ] with x hx
    have hj (i : Fin (D.n+1)) : W i (x,0)=(view x).1 i := by rw [hw,comp_apply,hx];rfl
    have h₀ : X (D.n+1) (x,0) = view x := hx (Fin.last D.n)
    rw [Moving.surveyed,Pi.mul_apply,comp_apply,h₀,products hj u]
    exact (div_eq_inv_mul _ _).symm
  have he' : ∀ᶠ x in T.points 0 (T.zone 0),(X 0 x).2=(C.embed L bg y) (uncurry q x) := by
    rw [hx]
    exact .of_forall fun _ => rfl
  exact ⟨⟨S,fun _ => 0,.of_forall hd,.of_forall fun _ => le_rfl,uncurry q,hq,
    .of_forall (fun _ => hq' _ _),he',.of_forall he,hz₀,hz,ht' (hr.hol (h.states B') ha)⟩⟩
end AxisGeometry
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.AxisReal
section -- module Hilbert16.Flags.Intrinsic.FolioOperation
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Elimination Transfer Complexify
variable {α ι I : Type} [Fintype ι] [Fintype I] {B : Box} {D : System α} {G : StateGraph D B}
  {P : G.Folio ι} {q : ℕ} {U : I → Tree D.n (ι→ℂ) q}
  {g : (I→ℂ) → ℂ} {c : I→ℂ}
theorem Fits.operation [DecidableEq I] (hu : ∀ i,P.Fits (U i)) (hc : ∀ i,(U i).Clean)
    (he : ∀ i,(U i).centerValue P.center = c i)
    (hi : ∀ i,∀ S ∈ 𝓝 (c i),∀ᶠ t in P.m,(P.regs t).Inside S (U i))
    (hg : AnalyticAt ℂ g c) : P.Fits (Tree.operation U hc g) := by
  obtain ⟨r,hr,hg⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  let s := fun i => Metric.ball (c i) r
  let S := Set.pi univ s
  have hs : S = Metric.ball c r := by
    ext x
    simp [S,s,dist_pi_lt_iff hr]
  have ha : AnalyticOnNhd ℂ g S := fun _ hx => hg (hs ▸ hx)
  obtain ⟨O,ho,hl⟩ := Fits.common hu
  have ht := Tree.analytic_tipFeed U hl _ (mem_image_of_mem _ (mem_of_mem_nhds ho))
  have h₀ : Tree.tipFeed U P.center = c := by rw [Tree.center_feed];exact funext he
  let W := O ∩ (Tree.tipFeed U ∘ P.ρ) ⁻¹' S
  have hw : W ∈ 𝓝 (incline B.Y B.b) := by
    refine inter_mem ho ((ht.comp P.analytic).continuousAt.tendsto ?_)
    change S ∈ 𝓝 (Tree.tipFeed U P.center)
    rw [h₀,hs];exact Metric.ball_mem_nhds _ hr
  have hL (i) : (U i).Legal (P.ρ '' W) := (hl i).restrict (image_mono inter_subset_left)
  have hT : MapsTo (Tree.tipFeed U) (P.ρ '' W) S := by rintro _ ⟨z,hz,rfl⟩;exact hz.2
  refine ⟨⟨W,hw,Tree.legal_operation U hc g hL hT ha⟩,?_⟩
  filter_upwards [eventually_all.mpr (fun i => (hu i).eventually (hL i)),
    eventually_all.mpr (fun i => hi i (s i) (Metric.ball_mem_nhds _ hr))] with t ht hi
  exact ((Register.Inside.tuple hi).operation ht hc hT ha).checked
theorem Tests.operates (h : P.Tests) (hc : P.Controls) : P.algebra.Operates := by
  classical
  intro I _ F b s hf ht hs
  choose U hu hd he hv hi using fun i => h.bounded hc (hf i) (tendsto_pi_nhds.mp (ht.mono_left B.ranges_le_nearby) i)
  obtain ⟨V,hV,hv'⟩ := Complexify.exists_local hs
  refine ⟨Tree.operation U hd V,Fits.operation hu hd hv hi hV,?_⟩
  rw [Tree.operation_root]
  filter_upwards [eventually_all.mpr he,ht.eventually hv'] with w hw hh
  exact (congrArg V (funext hw)).trans hh
end Hilbert16.Insertion.StateGraph.Folio
end
end -- module Hilbert16.Flags.Intrinsic.FolioOperation
section -- module Hilbert16.Flags.Intrinsic.AxisRing
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Elimination Transfer Complexify
variable {α ι : Type} [Fintype ι] {B : Box} {D : System α} {G : StateGraph D B}
  (P : G.Folio ι) (s : Filter (Point D.n (ι→ℂ)))
  {U V : Tree D.n (ι→ℂ) (D.n+1)} {F H : B.X × B.Y → ℂ} {f : B.Scalar}
public def OnAxis (U : Tree D.n (ι→ℂ) (D.n+1)) := P.Fits U ∧ ∀ᶠ a in s,AnalyticAt ℂ U.root a
public def AxisRead (F : B.X × B.Y → ℂ) := ∃ U,P.OnAxis s U ∧ U.root ∘ P.view =ᶠ[B.nearby] F
lemma AxisRead.constant (c : ℂ) : P.AxisRead s (fun _ => c) := by
  let U := Panels.constant D.n (ι→ℂ) c (D.n+1)
  have he : U.root = fun _ => c := Panels.constant_root _
  exact ⟨U,⟨Fits.constant P c,by rw [he];exact .of_forall fun _ => analyticAt_const⟩,by rw [he];rfl⟩
variable {P s}
lemma AxisRead.congr (hf : P.AxisRead s F) (he : F =ᶠ[B.nearby] H) : P.AxisRead s H :=
  ⟨_,hf.choose_spec.1,hf.choose_spec.2.trans he⟩
lemma AxisRead.add (hf : P.AxisRead s F) (hg : P.AxisRead s H) : P.AxisRead s (F+H) := by
  obtain ⟨U,⟨hu,hU⟩,he⟩ := hf
  obtain ⟨V,⟨hv,hV⟩,hh⟩ := hg
  refine ⟨_,⟨hu.add hv,?_⟩,?_⟩
  · rw [Tree.plus_root]
    exact (hU.and hV).mono fun _ h => h.1.add h.2
  rw [Tree.plus_root]
  exact he.add hh
lemma AxisRead.mul (hf : P.AxisRead s F) (hg : P.AxisRead s H) : P.AxisRead s (F*H) := by
  obtain ⟨U,⟨hu,hU⟩,he⟩ := hf
  obtain ⟨V,⟨hv,hV⟩,hh⟩ := hg
  refine ⟨_,⟨hu.mul hv,?_⟩,?_⟩
  · rw [Tree.product_root]
    exact (hU.and hV).mono fun _ h => h.1.mul h.2
  rw [Tree.product_root]
  exact he.mul hh
variable (P s)
public def axisRing : B.GermRing where
  ring :=
    { carrier := {f | P.AxisRead s (Complex.ofReal ∘ f)}
      zero_mem' := AxisRead.constant P s 0
      one_mem' := AxisRead.constant P s 1
      neg_mem' := fun hf => ((AxisRead.constant P s (-1)).mul hf).congr (Eventually.of_forall fun _ => by simp)
      add_mem' := fun hf hg => (AxisRead.add hf hg).congr (Eventually.of_forall fun _ => (Complex.ofReal_add ..).symm)
      mul_mem' := fun hf hg => (AxisRead.mul hf hg).congr (Eventually.of_forall fun _ => (Complex.ofReal_mul ..).symm) }
  germ := fun hf he => AxisRead.congr hf (he.fun_comp Complex.ofReal)
  constants := fun c => AxisRead.constant P s c
public structure AxisTests : Prop where
  real : ∀ {U : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar},P.OnAxis s U →
    U.root ∘ P.view =ᶠ[B.nearby] Complex.ofReal ∘ f → ∃ O,G.SeamTests U P.ρ O f
  controls : ∀ {U : Tree D.n (ι→ℂ) (D.n+1)} {O : Set (ComplexSpace B.Y)},P.OnAxis s U →
    O ∈ 𝓝 (incline B.Y B.b) → U.Cleared (P.ρ '' O) 0 →
    Tendsto U.root s (𝓝 (U.centerValue P.center)) ∧ ∀ S ∈ 𝓝 (U.centerValue P.center),
    ∀ᶠ t in P.m,(P.regs t).EndsIn (P.ρ '' O) ∧ (P.regs t).Excludes U ∧ (P.regs t).Inside S U
variable {P s}
lemma axis_le : (P.axisRing s).ring ≤ P.algebra.ring := by
  rintro f ⟨U,hU,he⟩;exact ⟨U,hU.1,he⟩
theorem AxisTests.reports (h : P.AxisTests s) : G.Reports (P.axisRing s) := by
  intro f hf
  obtain ⟨U,hU,he⟩ := Box.GermRing.mem hf
  exact (h.real hU he).choose_spec.report
theorem AxisTests.bounded (h : P.AxisTests s) (hf : f ∈ (P.axisRing s).ring) {c : ℝ}
    (ht : Tendsto f B.ranges (𝓝 c)) :
    ∃ U : Tree D.n (ι→ℂ) (D.n+1),P.OnAxis s U ∧ U.Clean ∧
      (U.root ∘ P.view =ᶠ[B.nearby] Complex.ofReal ∘ f) ∧ U.centerValue P.center = c ∧
      Tendsto U.root s (𝓝 (c:ℂ)) ∧ ∀ S ∈ 𝓝 (c:ℂ),∀ᶠ t in P.m,(P.regs t).Inside S U := by
  obtain ⟨U,hu,he⟩ := hf
  obtain ⟨O,ho⟩ := h.real hu he
  have hv : U.centerValue P.center = c := ho.value ht
  have hc := ho.trim (Box.bounded_of_limit ht)
  obtain ⟨ht,hh⟩ := h.controls hu ho.radial.near hc
  rw [hv] at ht hh
  obtain ⟨J,hj,hl⟩ := hu.1.legal
  refine ⟨U.settle,⟨⟨⟨J,hj,hl.settle⟩,?_⟩,hu.2⟩,U.settle_clean,he,by rwa [Tree.settle_centerValue],ht,fun S hs => ?_⟩
  · filter_upwards [hu.1.eventually hl,hh univ univ_mem] with t hu hh
    exact (hh.2.1.settle hu hc hh.1).checked
  filter_upwards [hh S hs] with t hh
  exact hh.2.2.settle hc hh.1
end Hilbert16.Insertion.StateGraph.Folio
end
end -- module Hilbert16.Flags.Intrinsic.AxisRing
section -- module Hilbert16.Flags.AxisRecord
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β ι : Type} [Fintype ι] {B : Box} {D : System α}
    {G : StateGraph D B} {m : Filter β}
    {bg : Fin (D.n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile D.n ι}
    {g : α→ℂ × (ι→ℂ)→ι→ℂ} {C : P.Columns B.Y}
    {view : B.X × B.Y → Point D.n (ι→ℂ)} {s : Filter (Point D.n (ι→ℂ))}
    {V : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar} {u : Exponent (D.n+1)}
    {M : ℝ} {O : Set (ComplexSpace B.Y)} {t : PanelGate D.swell}
namespace Folio
variable (h : G.AxisGeometry D.wide bg y P g C view s)
  (hr : RealProfile.Readiness D.wide bg y P g M)
include h hr
public def record : G.Folio ι where
  y := y
  bg := bg
  ρ := C.embed D.wide bg y
  analytic := h.center ▸ C.analytic hr.ready
  view := view
  τ := PanelGate D.swell
  m := atTop
  regs := fun t => ((RealProfile.rawTriple D.wide bg y P g (P.ordinary D.wide bg)).register t).observed hr.context
lemma record_center : (record h hr).center = Complexify.lift y := by
  change (C.embed (D.wide) bg y) (incline B.Y B.b) = _
  rw [←h.center,C.center hr.ready]
lemma record_checked {q : ℕ} {U : Tree D.n ((ι→ℂ)) q} (hu : (record h hr).Fits U) :
    ∃ t : PanelGate D.swell,(((RealProfile.rawTriple (D.wide) bg y P g (P.ordinary (D.wide) bg))).register t).panel.Checked U := by
  have he : ∀ᶠ t in atTop,((((RealProfile.rawTriple (D.wide) bg y P g (P.ordinary (D.wide) bg))).register t).observed hr.context).panel.Checked U := hu.checked
  obtain ⟨t,ht⟩ := he.exists
  exact ⟨t,((((RealProfile.rawTriple (D.wide) bg y P g (P.ordinary (D.wide) bg))).register t).extra_observed hr.context).checked ht⟩
end Folio
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.AxisRecord
section -- module Hilbert16.Flags.AxisSample
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β ι : Type} [Fintype ι] {B : Box} {D : System α}
    {G : StateGraph D B} {m : Filter β} {l : Filter α} {L : Layout D.f l D.n}
    {bg : Fin (D.n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile D.n ι}
    {g : α→ℂ × (ι→ℂ)→ι→ℂ} {C : P.Columns B.Y}
    {view : B.X × B.Y → Point D.n (ι→ℂ)} {s : Filter (Point D.n (ι→ℂ))}
    {V : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar} {u : Exponent (D.n+1)}
    {M : ℝ} {O : Set (ComplexSpace B.Y)} {t : PanelGate l}
namespace AxisGeometry
variable (C : P.Columns B.Y) (hc : C.prj (Complexify.lift y) = incline B.Y B.b)
    {a : B.X × B.Y→α} (ha : Tendsto a B.blurred l)
    (hs : ∀ᶠ x in B.blurred,L.jointPoint bg (a x) (0,g (a x) (0,C.window y (incline B.Y x.2)))=view x)
include hc ha hs
theorem sampled : Tendsto view B.blurred (RealProfile.axisFilter L bg g y) := by
  let w (x : (B.X × B.Y)) := C.window y (incline B.Y x.2)
  let q (x : (B.X × B.Y)) := ((a x,(0:ℝ)),retract (w x))
  have ht : Tendsto w B.blurred (𝓝 (Complexify.lift y)) := by
    have hw := (C.window_analytic y (incline B.Y B.b)).continuousAt.tendsto
    rw [show C.window y (incline B.Y B.b) = Complexify.lift y by rw [←hc,C.window_center]] at hw
    exact hw.comp (((incline B.Y).continuous.tendsto _).comp tendsto_snd)
  have hr : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
  have hq : Tendsto q B.blurred (RealProfile.moving l 0 ×ˢ 𝓝 y) :=
    (ha.prodMk (tendsto_principal.mpr (.of_forall fun _ => by simp))).prodMk (hr.continuousAt.tendsto.comp ht)
  refine ((RealProfile.axis_moves L bg g y 0).comp hq).congr' ?_
  filter_upwards [hs] with x hx
  change L.jointPoint bg (a x) (0,g (a x) (0,Complexify.lift (retract (w x))))=view x
  rw [show Complexify.lift (retract (w x))=w x from C.window_real y x.2]
  exact hx
theorem of_samples (hv : ∀ᶠ x in B.blurred,AnalyticAt ℝ view x)
    (h₀ : ∀ᶠ x in B.blurred,(view x).1 0=(G.W.Z (Fin.last D.n) x:ℂ))
    (hz : ∀ᶠ x in B.nearby,∀ i,(view x).1 i=(G.W.Z i.rev x:ℂ)) :
    G.AxisGeometry L bg y P g C view (RealProfile.axisFilter L bg g y) :=
  ⟨hc,hv,sampled C hc ha hs,RealProfile.axis_moves L bg g y,h₀,hz,_,ha,hs⟩
end AxisGeometry
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.AxisSample
section -- module Hilbert16.Flags.AxisTests
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β ι : Type} [Fintype ι] {B : Box} {D : System α}
    {G : StateGraph D B} {m : Filter β} {l : Filter α} {L : Layout D.f l D.n}
    {bg : Fin (D.n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile D.n ι}
    {g : α→ℂ × (ι→ℂ)→ι→ℂ} {C : P.Columns B.Y}
    {view : B.X × B.Y → Point D.n (ι→ℂ)} {s : Filter (Point D.n (ι→ℂ))}
    {V : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar} {u : Exponent (D.n+1)}
    {M : ℝ} {O : Set (ComplexSpace B.Y)} {t : PanelGate l}
namespace AxisGeometry
variable [l.NeBot] (h : G.AxisGeometry L bg y P g C view s)
    (hr : RealProfile.Readiness L bg y P g M) (hv : ((RealProfile.rawTriple L bg y P g (P.ordinary L bg)).register t).panel.Fits (C.embed L bg y '' O) V)
    (ho : O ∈ 𝓝 (incline B.Y B.b))
include h hr hv ho
theorem tested (hc : IsPreconnected O) (ha : AnalyticOnNhd ℂ (C.embed L bg y) O)
    (he : ∀ᶠ x in s,AnalyticAt ℂ V.root x)
    (hf : V.root ∘ view =ᶠ[B.nearby] Complex.ofReal ∘ f) : G.SeamTests V (C.embed L bg y) O f := by
  refine ⟨h.radial_tests hr hv ho hc ha,fun d u => ?_⟩
  obtain ⟨hu,hu'⟩ := h.normal he hf u
  exact ⟨_,hu,hu',h.read hr hv ho he d u⟩
theorem tests (he : ∀ᶠ x in s,AnalyticAt ℂ V.root x)
    (hf : V.root ∘ view =ᶠ[B.nearby] Complex.ofReal ∘ f) : ∃ O,G.SeamTests V (C.embed L bg y) O f := by
  have ha : AnalyticAt ℂ (C.embed L bg y) (incline B.Y B.b) := h.center ▸ C.analytic hr.ready
  obtain ⟨r,hr',hu⟩ := Metric.mem_nhds_iff.mp (inter_mem ho ha.eventually_analyticAt)
  let Q := ball (incline B.Y B.b) r
  have hO : Q ⊆ O := fun _ hx => (hu hx).1
  have hQ : AnalyticOnNhd ℂ (C.embed L bg y) Q := fun _ hx => (hu hx).2
  exact ⟨Q,h.tested hr (⟨hv.legal.restrict (image_mono hO),hv.checked⟩) (ball_mem_nhds _ hr')
    (convex_ball _ _).isPreconnected hQ he hf⟩
end AxisGeometry
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.AxisTests
section -- module Hilbert16.Flags.AxisResult
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β ι : Type} [Fintype ι] {B : Box} {D : System α}
    {G : StateGraph D B} {m : Filter β}
    {bg : Fin (D.n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile D.n ι}
    {g : α→ℂ × (ι→ℂ)→ι→ℂ} {C : P.Columns B.Y}
    {view : B.X × B.Y → Point D.n (ι→ℂ)} {s : Filter (Point D.n (ι→ℂ))}
    {V : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar} {u : Exponent (D.n+1)}
    {M : ℝ} {O : Set (ComplexSpace B.Y)} {t : PanelGate D.swell}
namespace Folio
variable (h : G.AxisGeometry D.wide bg y P g C view s)
  (hr : RealProfile.Readiness D.wide bg y P g M)
include h hr
theorem record_real (hh : (record h hr).OnAxis s V)
    (he : V.root ∘ (record h hr).view =ᶠ[B.nearby] Complex.ofReal ∘ f) :
    ∃ O,G.SeamTests V (record h hr).ρ O f := by
  obtain ⟨O,ho,h₁⟩ := hh.1.legal
  obtain ⟨t,h₂⟩ := record_checked h hr hh.1
  exact h.tests hr (t:=t) ⟨h₁,h₂⟩ ho hh.2 he
theorem record_reports : G.Reports ((record h hr).axisRing s) := by
  intro f hf
  obtain ⟨V,hV,he⟩ := Box.GermRing.mem hf
  exact (record_real h hr hV he).choose_spec.report
end Folio
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.AxisResult
section -- module Hilbert16.Flags.AxisSymmetric
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}
variable {M : ℝ}
lemma reflects_field (hc : L.FreezeContext M y bg) (hd : RealLayers D y) :
    ∀ᶠ t in 𝓝 (lift y),∀ a (u : ℝ),conj ∘ t=t → (D.root (L.jointPoint bg a (u,t))).im=0 := by
  filter_upwards [hc.symm,hd] with t hs hd a u he
  let w := L.jointPoint bg a (u,t)
  have hm : mirrorSample w=w := by
    rw [←L.joint_mirror bg a hs,conj_ofReal,he]
  have hz := hd w.1 (Fin.last n)
  rw [D.centerRow_last] at hz
  change D.root (mirrorSample w)=conj (D.root w) at hz
  rw [hm] at hz
  exact conj_eq_iff_im.mp hz.symm
theorem Readiness.real [l.NeBot] (h : Readiness L bg y P g M) (hd : RealLayers D y)
    (hh : ∀ᶠ x in axisFilter L bg g y,AnalyticAt ℂ D.root x) (B : ℝ) :
    RealField (moving l B) y (field L bg g D) := by
  have hg := h.carrier B
  have hs := hg.states 0
  have he := hs.center.eventually ((reflects_field h.context hd).eventually_nhds)
  have ht := hg.charts.analytic (h.hol (axis_moves L bg g y B) hh)
  filter_upwards [ht,hg.charts,he,eventually_all.mpr hs.field] with x ht hc he hr
  have hw : ContinuousAt (g x.1.1 ∘ enter) (parameter x) :=
    hc.analytic.continuousAt.comp enter.continuous.continuousAt
  refine ⟨ht,?_⟩
  filter_upwards [hw.tendsto.eventually he,eventually_all.mpr (fun j => (hr j).2)] with w he hr
  exact he x.1.1 w.1 (funext fun j => conj_eq_iff_im.mpr (hr j))
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.AxisSymmetric
section -- module Hilbert16.Flags.AxisTipSlope
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {P : Profile n ι}
    {D : Tree n (ι→ℂ) (n+1)} {y : ι→ℝ} {v : ι→ℂ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem OrdinaryReady.ordinary_slope (h : P.OrdinaryReady (Complexify.lift y)) (ha : AnalyticAt ℂ D.centerValue (Complexify.lift y)) :
    HasDerivAt (fun t : ℝ => D.centerValue (P.ordinary L bg ((Complexify.lift y)+t • v))) ((P.motion L bg v).partialTip D (Complexify.lift y)) 0 := by
  let p : Point n ((ι→ℂ)) := (0,(Complexify.lift y))
  let b := P.restore L bg 0
  obtain ⟨hs,hb⟩ := h.section (L:=L) (bg:=bg) (x:=p)
  have he : b p = (Complexify.lift y) := hs.base
  have hg : P.OrdinaryGuard (b p) := by rw [he];exact (h.guards L bg).self_of_nhds
  have h' := hg.derivative hb.differentiableAt hs.near (0,v)
  rw [he,tipMap_apply L bg] at h'
  let q (t : ℝ) : Point n ((ι→ℂ)) := (0,(Complexify.lift y)+t • v)
  have hq : q 0=p := by simp [p,q]
  have hd : HasDerivAt q (0,v) 0 := by
    have hh := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (Complexify.lift y)
    rw [one_smul] at hh
    exact (hasDerivAt_const _ _).prodMk hh
  have hh := (hb.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hd hq.symm
  have h₀ : (Complexify.lift y) = (b ∘ q) 0 := by rw [comp_apply,hq,he]
  have hu := (ha.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hh h₀
  change HasDerivAt _ (fderiv ℂ D.centerValue (Complexify.lift y) (fderiv ℂ b p (0,v))) _ at hu
  rw [h'] at hu
  exact hu
theorem Columns.ordinary_slope (C : P.Columns E) {w : E} (h : P.OrdinaryReady (Complexify.lift y))
    (he : C.prj (Complexify.lift y)=incline E w) (ha : AnalyticAt ℂ D.centerValue (Complexify.lift y)) (u : E) :
    HasDerivAt (fun t : ℝ => D.centerValue (C.embed L bg y (incline E (w+t • u))))
      ((P.motion L bg (C.inc (incline E u))).partialTip D (Complexify.lift y)) 0 := by
  simp only [Columns.embed,comp_apply,Columns.window,he,map_add,add_sub_cancel_left,map_smul]
  have hu (t : ℝ) : C.inc (t • incline E u)=t • C.inc (incline E u) :=
    (C.inc.restrictScalars ℝ).map_smul _ _
  simp only [hu]
  exact h.ordinary_slope ha
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.AxisTipSlope
section -- module Hilbert16.Transfer.Freeze.Clock
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.View.Clock
open Transfer
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {i s r : Fin (n+1)} {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {V : L.View bg J r} (D : V.Clock)
public def vector (s : Fin (n+1)) (ρ : ℝ) (j : Fin (n+1)) := if j = s then ρ else if j < s then D.c j else 0
lemma vector_le {ρ : ℝ} {j : Fin (n+1)} (h : D.vector s ρ j ≠ 0) : j ≤ s := by
  by_contra! hn
  simp [vector,hn.ne',hn.not_gt] at h
lemma high_eq_affine (s) (ρ) : D.high s ρ = affineValue (D.vector s ρ) D.a := by
  funext z
  let c := D.vector s ρ
  have he : ∑ j,(c j:ℂ)*z.1 j = ∑ j ∈ insert s (Finset.Iio s),(c j:ℂ)*z.1 j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp only [Finset.mem_insert,Finset.mem_Iio,not_or] at hj
    simp [c,vector,hj.1,hj.2]
  have hh : ∑ j ∈ Finset.Iio s,(c j:ℂ)*z.1 j = ∑ j ∈ Finset.Iio s,(D.c j:ℂ)*z.1 j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have ht := Finset.mem_Iio.mp hj
    simp [c,vector,ht,ht.ne]
  change _ = (∑ j,(c j:ℂ)*z.1 j)+_
  rw [he,Finset.sum_insert (by simp),hh,show c s = ρ by simp [c,vector],add_assoc]
  rfl
lemma high_lowerPoint (hi : s ≤ i) (ρ : ℝ) (z : Point n Y) :
    D.high s ρ (lowerPoint i z) = D.high s ρ z := by
  rw [D.high_eq_affine,affine_lower (fun _ h => (D.vector_le h).trans hi)]
lemma high_analytic {z : Point n Y} (hz : z.2 ∈ J) (s) (ρ) : AnalyticAt ℂ (D.high s ρ) z := by
  rw [D.high_eq_affine]
  exact affine_analytic (D.analytic _ hz)
variable [m.NeBot] (h : T.Inputs bg J K ord) (hi : s ≤ i) (ρ e : ℝ)
include h hi
lemma high_change : Change (T.halo ord i e) (fun v => T.re i v.1)
    (fun v => D.high s ρ v.2) (fun v => T.eval ord (D.high s ρ) v.1) := by
  rw [D.high_eq_affine]
  exact h.affine_change i e (fun _ h => (D.vector_le h).trans hi) D.analytic
lemma high_gap : Tendsto (fun v => D.high s ρ v.2 - T.eval ord (D.high s ρ) v.1)
    (T.halo ord i e) (𝓝 0) :=
  (D.high_change h hi ρ e).gap (T.halo_large ord i e)
lemma high_halo : ∀ᶠ v in T.halo ord i e,AnalyticAt ℂ (D.high s ρ) v.2 ∧
    ‖D.high s ρ v.2 - T.eval ord (D.high s ρ) v.1‖ ≤ 1 := by
  obtain ⟨_,ha⟩ := h.halo_ord_bound i e D.analytic
  filter_upwards [ha,(D.high_gap h hi ρ e).norm.eventually_le_const (by simp : ‖(0:ℂ)‖<1)] with v ha hg
  refine ⟨?_,hg⟩
  rw [D.high_eq_affine]
  exact affine_analytic ha.1
end Hilbert16.Flags.Layout.View.Clock
end
end -- module Hilbert16.Transfer.Freeze.Clock
section -- module Hilbert16.Transfer.Comparable.Centered
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open Exponent
open scoped Classical
variable {q : ℕ} {P I : Type} [Fintype P] [Fintype I] {g : Y → ℂ}
theorem center_generated (h : q ≤ n+1) (a : Generators q P I) (u : P) (hu : ∀ p, p = u)
    (hz : a.shift u=0) {F : P → Space Y I ℂ → ℂ} (hf : ∀ y, F u (y,0) = g y)
    (ha : ∀ y ∈ J, ∀ i, AnalyticAt ℂ (F i) (y,0)) :
    (Tree.generated h a F).Clean ∧ (Tree.generated h a F).centerValue = g ∧
    ∀ A > (0:ℝ), (∀ j, Buffers A (extend h (a.step j))) →
      L.ConcentratesAll A bg J (Tree.generated h a F) h := by
  induction q generalizing P I with
  | zero =>
    refine ⟨rfl,?_,fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩
    change (fun y => ∑ p, F p (y,0)) = g
    funext y
    rw [Finset.sum_eq_single u (fun i _ hi => (hi (hu i)).elim) (by simp),hf]
  | succ q ih =>
    let h' := (Nat.le_succ q).trans h
    let D := Tree.generated h a F
    have he : a.level (u,[]) = 0 := by simp [Generators.level,Generators.index,Generators.advance,Generators.front,hz]
    have hm : 0 ∈ range a.level := ⟨(u,[]),he⟩
    let v : ↥(a.pieces 0) := ⟨(u,[]),a.mem_pieces.mpr he⟩
    have hv (p : ↥(a.pieces 0)) : p = v := by
      refine Subtype.ext (Prod.ext (hu _) (a.level_eq _ ?_))
      rw [a.mem_pieces.mp p.2,hu p.1.1,hz,head_zero]
    have hz' : (a.child 0).shift v = 0 := by
      simp [Generators.child,v,Generators.index,Generators.advance,Generators.front,hz]
    have hf' (y) : a.fn F 0 v (y,0) = g y := by
      have hb : a.flatten ((y,0),0) = (y,(0:I → ℂ)) := by ext <;> simp [Generators.flatten]
      have hh (b : Fin 0 → Space (Space Y a.Dormant ℂ) a.Active ℂ) :
          iteratedFDeriv ℂ 0 (a.mixed F u) ((y,0),0) b / ((0:ℕ).factorial:ℂ) = g y := by
        rw [iteratedFDeriv_zero_apply,Generators.mixed]
        simp only [Nat.factorial_zero,Nat.cast_one,div_one,Function.comp_apply,hb,hf]
      exact hh _
    have hi := ih h' (a.child 0) v hv hz' hf' (fun y hy => a.fn_analytic (ha y hy) 0)
    have hd : D.next 0 = Tree.generated h' (a.child 0) (a.fn F 0) := by
      unfold D
      rw [Tree.generated,Tree.next,if_pos hm]
    rw [← hd] at hi
    have hc : D.centerValue=g := hi.2.1
    refine ⟨⟨?_,hi.1⟩,hc,?_⟩
    · rintro _ ⟨p,rfl⟩
      simpa only [hu p.1,hz,head_zero] using a.level_le p
    intro A hA hb β m _ B U p T ord K hK
    refine ⟨?_,hi.2.2 A hA (fun j => ?_) T hK⟩
    · intro k hk y hy ht
      have hr : Tendsto (a.inputs (character (T.stack h))) k (𝓝 0) :=
        tendsto_pi_nhds.mpr fun j => (T.character_small h hA (a.pos j) (hb j) 0).mono_left (hk.trans (T.annulus_zone _ _))
      have ht' := (ha _ (hK.subset hy) u).continuousAt.tendsto.comp (ht.prodMk_nhds hr)
      rw [hf] at ht'
      change Tendsto _ k (𝓝 (D.centerValue y))
      rw [hc,T.generated_eval]
      refine ht'.congr' (.of_forall fun x => ?_)
      unfold Moving.read Generators.read
      rw [Finset.sum_eq_single u (fun i _ hi => (hi (hu i)).elim) (by simp),hz]
      simp
    change Buffers A (extend h' (tail (a.step j.val)))
    rw [extend_tail h j.2]
    exact hb j.val
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Comparable.Centered
section -- module Hilbert16.Transfer.Clusters.Kernel
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
public abbrev Charge := ℝ × ℝ
public def value (a : Charge) (c : ℂ) := a.1 + a.2*c
@[simp] lemma value_add (a b : Charge) (c : ℂ) : value (a+b) c = value a c+value b c := by
  simp [value]; ring
@[simp] lemma value_sub (a b : Charge) (c : ℂ) : value (a-b) c = value a c-value b c := by
  simp [value]; ring
@[simp] lemma value_zero (c : ℂ) : value 0 c = 0 := by simp [value]
public def source (a : Charge) (f : ℂ × ℂ → ℂ) (w : ℂ × ℂ) := Complex.exp (value a w.1*w.2) * f w
public def kernel : List Charge → ℂ × ℂ → ℂ
  | [] => 0
  | a::l => fun w => Complex.exp (-value a w.1*w.2) *
      ((if l = [] then 1 else 0)+line (source a (kernel l)) w)
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
lemma analytic_value (a : Charge) (c : ℂ) : AnalyticAt ℂ (value a) c :=
  analyticAt_const.add (analyticAt_const.mul analyticAt_id)
lemma analytic_source (a : Charge) {f : ℂ × ℂ → ℂ} {w} (h : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (source a f) w :=
  ((((analytic_value a _).comp analyticAt_fst).mul analyticAt_snd).cexp).mul h
theorem entire (l : List Charge) (w) : AnalyticAt ℂ (kernel l) w := by
  induction l generalizing w with
  | nil => exact analyticAt_const
  | cons a l ih =>
    have he := line_hol (p := w.1) (z := w.2) (fun _ => analytic_source a (ih _))
    exact ((((analytic_value a _).comp analyticAt_fst).neg.mul analyticAt_snd).cexp).mul (analyticAt_const.add he)
@[simp] lemma start (a : Charge) (l) (c) : kernel (a::l) (c,0) = if l = [] then 1 else 0 := by
  simp [kernel,line]
theorem differential (a : Charge) (l) (c z) :
    HasDerivAt (fun z => kernel (a::l) (c,z)) (kernel l (c,z)-value a c*kernel (a::l) (c,z)) z := by
  have hd := line_deriv (p := c) (z := z) (fun _ => analytic_source a (entire l _))
  refine ((((hasDerivAt_id' z).const_mul (-value a c)).cexp).mul
    (hd.const_add (if l=[] then 1 else 0))).congr_deriv ?_
  rw [source,kernel]
  have he : Complex.exp (-value a c*z)*Complex.exp (value a c*z) = 1 := by
    rw [← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero]
  linear_combination kernel l (c,z)*he
lemma uniqueness {f g h : ℂ → ℂ} {u : ℂ} (hf : ∀ z, HasDerivAt f (h z-u*f z) z)
    (hg : ∀ z, HasDerivAt g (h z-u*g z) z) (he : f 0 = g 0) (z : ℂ) : f z = g z := by
  let F := fun w => Complex.exp (u*w)*(f w-g w)
  have hd (w : ℂ) : HasDerivAt F 0 w := by
    refine ((((hasDerivAt_id' w).const_mul u).cexp).mul ((hf w).sub (hg w))).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have ht := is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt) (fun w => (hd w).deriv) z 0
  simpa [F,he,sub_eq_zero] using ht
@[simp] lemma single (a : Charge) (c z : ℂ) : kernel [a] (c,z) = Complex.exp (-value a c*z) := by
  refine uniqueness (g := fun z => Complex.exp (-value a c*z)) (differential a [] c) (fun z => ?_) (by simp) z
  simpa [kernel,mul_comm] using ((hasDerivAt_id' z).const_mul (-value a c)).cexp
lemma cons_congr (h : value a c = value b c) (hn : l = [] ↔ k = [])
    (he : ∀ z, kernel l (c,z) = kernel k (c,z)) (z : ℂ) : kernel (a::l) (c,z) = kernel (b::k) (c,z) := by
  refine uniqueness (g := fun z => kernel (b::k) (c,z)) (differential a l c) (fun z => ?_) (by simp [hn]) z
  rw [he,h]
  exact differential b k c z
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Kernel
section -- module Hilbert16.Transfer.Clusters.Deletion
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
theorem delete (a b : Charge) (l : List Charge) (c z : ℂ) :
    (value b c-value a c)*kernel (a::b::l) (c,z) = kernel (a::l) (c,z)-kernel (b::l) (c,z) := by
  let u := value b c-value a c
  let f := fun z => u*kernel (a::b::l) (c,z)
  let g := fun z => kernel (a::l) (c,z)-kernel (b::l) (c,z)
  let h := fun z => u*kernel (b::l) (c,z)
  have hf (z) : HasDerivAt f (h z-value a c*f z) z := by
    exact ((differential a (b::l) c z).const_mul u).congr_deriv (by unfold h f; ring)
  have hg (z) : HasDerivAt g (h z-value a c*g z) z := by
    exact ((differential a l c z).sub (differential b l c z)).congr_deriv (by unfold h g u; ring)
  exact uniqueness hf hg (by simp [f,g]) z
theorem swap (a b : Charge) (l : List Charge) (c z : ℂ) :
    kernel (a::b::l) (c,z) = kernel (b::a::l) (c,z) := by
  rcases eq_or_ne (value b c) (value a c) with h|h
  · exact cons_congr h.symm (by simp) (fun w => cons_congr h Iff.rfl (fun _ => rfl) w) z
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linear_combination delete a b l c z + delete b a l c z
theorem perm (h : l.Perm k) (c z : ℂ) : kernel l (c,z) = kernel k (c,z) := by
  induction h generalizing z with
  | nil => rfl
  | cons a h ih => exact cons_congr rfl (by rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,h.length_eq]) ih z
  | swap => exact swap _ _ _ _ _
  | trans _ _ ih hk => exact (ih z).trans (hk z)
theorem shift (l : List Charge) (a : Charge) (c z : ℂ) :
    kernel (l.map (·+a)) (c,z) = Complex.exp (-value a c*z)*kernel l (c,z) := by
  induction l generalizing z with
  | nil => simp [kernel]
  | cons b l ih =>
    let g := fun t => Complex.exp (-value a c*t)*kernel (b::l) (c,t)
    apply uniqueness (g := g) (differential (b+a) (l.map (·+a)) c) (fun t => ?_) (by simp [g]) z
    refine ((((hasDerivAt_id' t).const_mul (-value a c)).cexp.mul (differential b l c t))).congr_deriv ?_
    dsimp only [g]
    rw [ih,value_add]
    ring
theorem repeated (a : Charge) (m : ℕ) (c z : ℂ) :
    kernel (List.replicate (m+1) a) (c,z) = Complex.exp (-value a c*z)*z^m / m.factorial := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    let g := fun t => Complex.exp (-value a c*t)*t^(m+1) / (m+1).factorial
    rw [List.replicate_succ]
    refine uniqueness (g := g) (differential a (List.replicate (m+1) a) c)
      (fun t => ?_) (by simp [g]) z
    refine (((((hasDerivAt_id' t).const_mul (-value a c)).cexp.mul ((hasDerivAt_id' t).pow (m+1))).div_const _)).congr_deriv ?_
    simp only [g,ih,Pi.pow_apply,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul]
    have h₁ : (↑(m+1):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h₂ : (m.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    field_simp
    ring
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Deletion
section -- module Hilbert16.Transfer.Clusters.Simplex
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
lemma integral_power {u : Arc} {C : ℝ} {n : ℕ} (h : ∀ t : Time, ‖u t‖ ≤ C*(t:ℝ)^n) :
    ‖integral u‖ ≤ C/(n+1) := by
  have ht : ∀ s ∈ Ioc (0:ℝ) 1, ‖run u s‖ ≤ C*s^n := by
    intro s hs
    let a : Time := ⟨s,hs.1.le,hs.2⟩
    change ‖run u a‖ ≤ _
    rw [run_eq]
    exact h a
  have hc : Continuous (fun t : ℝ => C*t^n) := by fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall ht)
    (hc.intervalIntegrable _ _)).trans_eq ?_
  simp [intervalIntegral.integral_const_mul,integral_pow,div_eq_mul_inv]
public def total (a : Charge) (c z : ℂ) := (value a c*z).re
@[simp] lemma total_time (a : Charge) (c z : ℂ) (t : Time) :
    total a c (z*clock t) = total a c z*(t:ℝ) := by
  change (value a c * (z*(t:ℝ))).re = _
  simp [total,← mul_assoc,Complex.mul_re]
lemma exp_total (a : Charge) (c z : ℂ) : ‖Complex.exp (-value a c*z)‖ = Real.exp (-total a c z) := by
  rw [Complex.norm_exp,neg_mul,Complex.neg_re]
  rfl
theorem simplex {d : ℝ} (h : ∀ u ∈ a::l, d ≤ total u c z) :
    ‖kernel (a::l) (c,z)‖ ≤ Real.exp (-d)*‖z‖^l.length/l.length.factorial := by
  induction l generalizing a z d with
  | nil =>
    rw [single,exp_total]
    simpa using neg_le_neg (h a (by simp))
  | cons b l ih =>
    have ha := h a (by simp)
    let n := l.length
    let C := Real.exp (total a c z-d)*‖z‖^n/n.factorial
    let u := pull clock (source a (kernel (b::l))) (c,z)
    have hs (t : Time) := analytic_source a (entire (b::l) (c,z*clock t))
    have hu (t : Time) : ‖u t‖ ≤ C*(t:ℝ)^n := by
      have hi (v : Charge) (hv : v ∈ b::l) : d*t ≤ total v c (z*clock t) := by
        rw [total_time]
        exact mul_le_mul_of_nonneg_right (h _ (List.mem_cons_of_mem _ hv)) t.2.1
      have hb := ih hi
      have hd := mul_le_of_le_one_right (sub_nonneg.mpr ha) t.2.2
      have he : Real.exp (total a c z*t)*Real.exp (-(d*t)) ≤ Real.exp (total a c z-d) := by
        rw [← Real.exp_add,Real.exp_le_exp]; linarith
      unfold u
      rw [pull_eq hs,source,norm_mul,Complex.norm_exp,← total,total_time]
      refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
      rw [norm_mul,show ‖clock t‖ = (t:ℝ) by change ‖(↑(t:ℝ):ℂ)‖ = _; simp [abs_of_nonneg t.2.1],mul_pow]
      unfold C n
      have hp := t.2.1
      calc
        _ = (Real.exp (total a c z*t)*Real.exp (-(d*t))) * (‖z‖^l.length*(t:ℝ)^l.length/l.length.factorial) := by ring
        _ ≤ Real.exp (total a c z-d) * (‖z‖^l.length*(t:ℝ)^l.length/l.length.factorial) := by gcongr
        _ = _ := by ring
    have hv := integral_power hu
    change ‖Complex.exp (-value a c*z)*(0+line (source a (kernel (b::l))) (c,z))‖ ≤ _
    rw [zero_add,line,mean,one_mul,← mul_assoc,norm_mul,norm_mul,exp_total]
    refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_
    unfold C n
    rw [List.length_cons,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    have he : Real.exp (-total a c z)*Real.exp (total a c z-d) = Real.exp (-d) := by rw [← Real.exp_add]; congr 1; ring
    rw [← he,← div_div]
    ring
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Simplex
section -- module Hilbert16.Transfer.Clusters.Cone
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
public def margin (A : ℝ) := max 1 (4/A)
public structure Cone (c z : ℂ) (A T : ℝ) (l : List Charge) : Prop where
  pos : 0 < A
  axis : 0 ≤ T
  small : ‖z‖ ≤ margin A*Real.exp (T*A/4)
  angle : ∀ a ∈ l, T*‖value a c‖ ≤ total a c z
  spread : ∀ b k, (b::k).Subperm l → ∃ a ∈ b::k, A*k.length ≤ ‖value a c‖
lemma margin_ge (A : ℝ) : 1 ≤ margin A := le_max_left _ _
lemma margin_pos (A : ℝ) : 0 < margin A := zero_lt_one.trans_le (margin_ge A)
lemma separate (ha : a ∈ l) (hb : b ∈ l) (h : b ≠ a) : ∃ k, l.Perm (a::b::k) := by
  classical
  have he := List.perm_cons_erase ha
  have hu := (List.mem_cons.mp (he.mem_iff.mp hb)).resolve_left h
  exact ⟨_,he.trans ((List.perm_cons_erase hu).cons _)⟩
namespace Cone
variable {A T d : ℝ}
lemma restrict (h : Cone c z A T l) (hk : k.Subperm l) : Cone c z A T k :=
  ⟨h.pos,h.axis,h.small,fun a ha => h.angle a (hk.subset ha),fun _ _ ht => h.spread _ _ (ht.trans hk)⟩
lemma large (h : Cone c z A T (a::l)) (hd : ∀ u ∈ a::l, d ≤ total u c z)
    (hm : ∀ u ∈ a::l, A*l.length/2 ≤ ‖value u c‖) :
    ‖kernel (a::l) (c,z)‖ ≤ Real.exp (-d/2)*margin A^l.length/l.length.factorial := by
  have he (u) (hu : u ∈ a::l) : d/2 + (l.length:ℝ)*(T*A/4) ≤ total u c z := by
    linarith [(mul_le_mul_of_nonneg_left (hm u hu) h.axis).trans (h.angle u hu),hd u hu]
  refine (simplex he).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  calc
    _ ≤ Real.exp (-(d/2+(l.length:ℝ)*(T*A/4)))*(margin A*Real.exp (T*A/4))^l.length := by gcongr; exact h.small
    _ = _ := by
      rw [mul_pow,mul_comm (margin A ^ _),← mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
      congr 2
      ring
lemma separated (hA : 0 < A) (hm : A*((l.length:ℝ)+1)/2 ≤ ‖value b c-value a c‖)
    (h₁ : ‖kernel (a::l) (c,z)‖ ≤ Real.exp (-d/2)*margin A^l.length/l.length.factorial)
    (h₂ : ‖kernel (b::l) (c,z)‖ ≤ Real.exp (-d/2)*margin A^l.length/l.length.factorial) :
    ‖kernel (a::b::l) (c,z)‖ ≤ Real.exp (-d/2)*margin A^(l.length+1)/(l.length+1).factorial := by
  let v := kernel (a::b::l) (c,z)
  let X := Real.exp (-d/2)*margin A^l.length/l.length.factorial
  have hh : A*((l.length:ℝ)+1)/2*‖v‖ ≤ X+X := by
    refine (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans ?_
    unfold v
    rw [← norm_mul,delete]
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  have hi : ‖v‖ ≤ (X+X)/(A*((l.length:ℝ)+1)/2) :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hh)
  have hX : 0 ≤ X := (norm_nonneg _).trans h₁
  calc
    _ ≤ (X+X)/(A*((l.length:ℝ)+1)/2) := hi
    _ = (4/A)*(X/((l.length:ℝ)+1)) := by field_simp; ring
    _ ≤ margin A*(X/((l.length:ℝ)+1)) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = _ := by unfold X; rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ,div_div]; ring
theorem factorial (h : Cone c z A T (a::l)) (hd : ∀ u ∈ a::l, d ≤ total u c z) :
    ‖kernel (a::l) (c,z)‖ ≤ Real.exp (-d/2)*margin A^l.length/l.length.factorial := by
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing a l with
  | h n ih =>
    by_cases he : ∀ u ∈ a::l, A*l.length/2 ≤ ‖value u c‖
    · rw [← hn]; exact h.large hd he
    push Not at he
    obtain ⟨u,hu,hu'⟩ := he
    obtain ⟨v,hv,hv'⟩ := h.spread a l (.refl _)
    have hm : A*l.length/2 ≤ ‖value v c-value u c‖ := by
      linarith [norm_sub_norm_le (value v c) (value u c)]
    have he : v ≠ u := by rintro rfl; linarith [norm_nonneg (value v c)]
    obtain ⟨k,hk⟩ := separate hu hv he
    have hi : l.length = k.length+1 := by simpa using hk.length_eq
    have hc (w) (hw : (w::k).Subperm (a::l)) :
        ‖kernel (w::k) (c,z)‖ ≤ Real.exp (-d/2)*margin A^k.length/k.length.factorial :=
      ih k.length (by omega) (h.restrict hw) (fun x hx => hd _ (hw.subset hx)) rfl
    rw [perm hk,← hn,hi]
    rw [hi,Nat.cast_add,Nat.cast_one] at hm
    exact separated h.pos hm
      (hc u ((List.Sublist.cons_cons u (List.sublist_cons_self v k)).subperm.trans hk.symm.subperm))
      (hc v (List.subperm_cons_self.trans hk.symm.subperm))
end Cone
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Cone
section -- module Hilbert16.Transfer.Clusters.Words
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
public def linear (c : ℂ) : Charge →+ ℂ := {
  toFun := fun a => value a c
  map_add' := fun a b => value_add a b c
  map_zero' := value_zero c
}
public def height (c : ℂ) : Charge →+ ℝ := Complex.reCLM.toLinearMap.toAddMonoidHom.comp (linear c)
public structure Letters (I : Type) where
  damp : Charge
  left : I → Charge
  right : I → Charge
  degree : I → ℕ
namespace Letters
variable (L : Letters I)
public def order (L : Letters I) : List I → ℕ
  | [] => 1
  | i::w => L.order w-1+L.degree i
public def charge (w : List I) := (w.map L.left).sum
public def lead (w : List I) := L.order w • L.damp + L.charge w
public def rest (L : Letters I) : List I → List Charge
  | [] => []
  | i::w => (L.lead w::L.rest w).map (·+L.right i)
public def costs (w : List I) := L.lead w::L.rest w
@[simp] lemma charge_cons (i) (w) : L.charge (i::w) = L.left i + L.charge w := rfl
@[simp] lemma rest_length (w) : (L.rest w).length = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [rest,ih]
lemma shifted (i : I) (w : List I) (x : Charge) :
    (L.costs (i::w)).map (·+x) = (L.lead (i::w)+x) :: (L.costs w).map (·+(L.right i+x)) := by
  simp [costs,rest,List.map_map,Function.comp_def,add_assoc]
public structure Positive (H : Charge →+ ℝ) (A : ℝ) : Prop where
  damp : 0 ≤ H L.damp
  left : ∀ i, 0 ≤ H (L.left i)
  right : ∀ i, 0 ≤ H (L.right i)
  fast : ∀ i, 2*A ≤ H (L.left i) + H (L.right i)
namespace Positive
variable {L} {H : Charge →+ ℝ} {A : ℝ} (h : L.Positive H A)
include h
lemma charge (w : List I) : 0 ≤ H (L.charge w) := by
  induction w with
  | nil => simp [Letters.charge]
  | cons i w ih => rw [charge_cons,map_add]; exact add_nonneg (h.left i) ih
lemma head (w : List I) : H (L.charge w) ≤ H (L.lead w) := by
  rw [lead,map_add,map_nsmul]
  exact le_add_of_nonneg_left (nsmul_nonneg h.damp _)
lemma first (w : List I) : 0 ≤ H (L.lead w) := (h.charge w).trans (h.head w)
theorem spaced (w : List I) (x : Charge) {a : Charge} {k : List Charge}
    (hk : (a::k).Sublist ((L.costs w).map (·+x))) :
    ∃ u ∈ a::k, A*k.length + H x ≤ H u ∧ 2*A*k.length+H x ≤ H u + H (L.charge w) := by
  induction w generalizing x a k with
  | nil =>
    have he : a::k = [L.lead []+x] := by simpa [costs,rest] using hk
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    refine ⟨_,List.mem_cons_self,?_⟩
    simp only [List.length_nil,Nat.cast_zero,mul_zero,zero_add,map_add]
    constructor <;> linarith [h.first [],h.charge []]
  | cons i w ih =>
    rw [shifted,List.cons_sublist_cons'] at hk
    rcases hk with hk|⟨rfl,hk⟩
    · obtain ⟨u,hu,h₁,h₂⟩ := ih _ hk
      rw [map_add] at h₁ h₂
      rw [charge_cons,map_add]
      exact ⟨u,hu,by linarith [h.right i],by linarith [h.left i,h.right i]⟩
    cases k with
    | nil =>
      refine ⟨_,List.mem_cons_self,?_⟩
      simp only [List.length_nil,Nat.cast_zero,mul_zero,zero_add,map_add]
      constructor <;> linarith [h.first (i::w),h.charge (i::w)]
    | cons b k =>
      obtain ⟨v,hv,_,h₂⟩ := ih _ hk
      let a := L.lead (i::w)+x
      have ha : H (L.charge (i::w))+H x ≤ H a := by unfold a; rw [map_add]; linarith [h.head (i::w)]
      have he : 2*A*(b::k).length+H x ≤ H v + H (L.charge (i::w)) := by
        rw [map_add] at h₂
        rw [List.length_cons,Nat.cast_add,Nat.cast_one,charge_cons,map_add]
        linarith [h.fast i]
      rcases le_total (H a) (H v) with hh|hh
      · exact ⟨v,List.mem_cons_of_mem _ hv,by linarith,he⟩
      exact ⟨a,List.mem_cons_self,by linarith,by linarith⟩
theorem spread (w : List I) (a k) (hk : (a::k).Subperm (L.costs w)) :
    ∃ u ∈ a::k, A*k.length ≤ H u := by
  obtain ⟨m,hm,he⟩ := hk
  cases m with
  | nil => simpa using hm.length_eq
  | cons b l =>
    have hh : (b::l).Sublist ((L.costs w).map (·+0)) := by simpa using he
    obtain ⟨u,hu,h₁,_⟩ := h.spaced w 0 hh
    have hl : l.length = k.length := by simpa using hm.length_eq
    exact ⟨u,hm.mem_iff.mp hu,by simpa [hl] using h₁⟩
end Positive
end Letters
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Words
section -- module Hilbert16.Transfer.Clusters.Axis
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
public def sector (c z : ℂ) (T : ℝ) (hT : 0 ≤ T) : AddSubmonoid Charge where
  carrier := {u | T*‖value u c‖ ≤ total u c z}
  zero_mem' := by simp [total]
  add_mem' {a b} ha hb := by
    change T*‖value (a+b) c‖ ≤ total (a+b) c z
    rw [value_add,total,value_add,add_mul,Complex.add_re]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hT).trans (by rw [mul_add]; exact add_le_add ha hb)
lemma real_sector (c z : ℝ) (hz : 0 ≤ z) {a : Charge} (h : 0 ≤ height c a) : a ∈ sector c z z hz := by
  have he : value a c = (↑(height c a):ℂ) := by
    change value a c = ↑(value a c).re
    simp [value,Complex.mul_re]
  change z * ‖value a c‖ ≤ total a c z
  rw [total,he,Complex.norm_real,Real.norm_of_nonneg h,← Complex.ofReal_mul,Complex.ofReal_re,mul_comm]
namespace Letters
variable (L : Letters I)
public structure Generators (S : AddSubmonoid Charge) : Prop where
  damp : L.damp ∈ S
  left : ∀ i, L.left i ∈ S
  right : ∀ i, L.right i ∈ S
namespace Generators
variable {L} {S : AddSubmonoid Charge} (h : L.Generators S)
include h
lemma charge (w : List I) : L.charge w ∈ S := by
  induction w with
  | nil => exact S.zero_mem
  | cons i w ih => exact S.add_mem (h.left i) ih
lemma head (w : List I) : L.lead w ∈ S := S.add_mem (S.nsmul_mem h.damp _) (h.charge w)
theorem costs (w : List I) : ∀ a ∈ L.costs w, a ∈ S := by
  induction w with
  | nil => simpa [Letters.costs,rest] using h.head []
  | cons i w ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h.head _
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact S.add_mem (ih _ hb) (h.right i)
end Generators
public structure Axis (c z : ℂ) (A T : ℝ) : Prop where
  pos : 0 < A
  axis : 0 ≤ T
  small : ‖z‖ ≤ margin A*Real.exp (T*A/4)
  angle : L.Generators (sector c z T axis)
  positive : L.Positive (height c) A
variable {L} {A T : ℝ}
lemma Positive.real {c z : ℝ} (h : L.Positive (height c) A) (hA : 0 < A) (hz : 0 ≤ z) :
    L.Axis c z A z := by
  refine ⟨hA,hz,?_,⟨real_sector _ _ _ h.damp,fun _ => real_sector _ _ _ (h.left _),
    fun _ => real_sector _ _ _ (h.right _)⟩,h⟩
  rw [Complex.norm_real,Real.norm_of_nonneg hz]
  calc
    _ = (4/A)*(z*A/4) := by field_simp
    _ ≤ margin A * Real.exp (z*A/4) := mul_le_mul (le_max_right _ _)
      (by linarith [Real.add_one_le_exp (z*A/4)]) (by positivity) (margin_pos _).le
theorem Axis.cone (h : L.Axis c z A T) (w : List I) : Cone c z A T (L.costs w) := by
  refine ⟨h.pos,h.axis,h.small,h.angle.costs w,fun a k hk => ?_⟩
  obtain ⟨u,hu,hv⟩ := h.positive.spread w a k hk
  exact ⟨u,hu,hv.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))⟩
theorem Axis.kernel (h : L.Axis c z A T) (w : List I) :
    ‖kernel (L.costs w) (c,z)‖ ≤ margin A^w.length/w.length.factorial := by
  have hi := h.cone w
  have he := hi.factorial (d := 0) (fun a ha => (mul_nonneg h.axis (norm_nonneg _)).trans (hi.angle a ha))
  simpa [costs] using he
end Letters
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Axis
section -- module Hilbert16.Transfer.Layer.Jets
noncomputable section
namespace Hilbert16.Transfer.AnalyticSeries
open Set Filter Topology Metric
open scoped NNReal ENNReal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
variable {f : E → ℂ} {x : E} {r M : ℝ}
lemma normalized {p : FormalMultilinearSeries ℂ E ℂ} {s : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f p x s) (n : ℕ) (y : E) :
    jet f x n (fun _ => y) = p n (fun _ => y) := by
  have hi : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [jet,smul_apply,smul_eq_mul,h.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [Fintype.card_perm,nsmul_eq_mul,hi]
public def rad (r : ℝ) := (r/Real.exp 1).toNNReal
lemma rad_pos (hr : 0 < r) : 0 < rad r := Real.toNNReal_pos.mpr (by positivity)
lemma rad_eq (hr : 0 < r) : (rad r:ℝ) = r/Real.exp 1 := Real.coe_toNNReal _ (by positivity)
lemma radius {p : FormalMultilinearSeries ℂ E ℂ} (hr : 0 < r)
    (h : ∀ n, ‖p n‖ ≤ M*(Real.exp 1/r)^n) : (rad r:ℝ≥0∞) ≤ p.radius := by
  refine p.le_radius_of_bound M fun n => (mul_le_mul_of_nonneg_right (h n) (by positivity)).trans_eq ?_
  rw [rad_eq hr,mul_assoc,← mul_pow,show Real.exp 1/r*(r/Real.exp 1)=1 by field_simp,one_pow,mul_one]
lemma Bound.series (h : Bound f x r M) (hr : 0 < r) :
    HasFPowerSeriesOnBall f (jet f x) x (rad r) := by
  let p := jet f x
  have hs := radius hr (h.jet_norm hr)
  have hp : (0:ℝ≥0∞) < rad r := ENNReal.coe_pos.mpr (rad_pos hr)
  have hb := p.hasFPowerSeriesOnBall (hp.trans_le hs)
  let g := fun y => f (x+y)
  let V := ball (0:E) (rad r)
  have he (y : E) (hy : y ∈ V) : y ∈ eball 0 p.radius :=
    eball_subset_eball hs (by rwa [eball_coe])
  have hf : AnalyticOnNhd ℂ g V := by
    intro y hy
    have h₀ : x+y ∈ closedBall x r := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp hy).le.trans (by rw [rad_eq hr]; exact div_le_self hr.le (by simp))
    exact (h.hol _ h₀).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
  have hh : AnalyticOnNhd ℂ p.sum V := fun y hy => hb.analyticAt_of_mem (he y hy)
  have hi : g =ᶠ[𝓝 0] p.sum := by
    obtain ⟨q,s,hq⟩ := h.hol _ (mem_closedBall_self hr.le)
    filter_upwards [hq.hasFPowerSeriesAt.eventually_hasSum] with y hy
    rw [FormalMultilinearSeries.sum]
    change f (x+y) = ∑' n, jet f x n (fun _ => y)
    simp only [normalized hq]
    exact hy.tsum_eq.symm
  have hv := hf.eqOn_of_preconnected_of_eventuallyEq hh (convex_ball _ _).isPreconnected
    (mem_ball_self (rad_pos hr)) hi
  refine ⟨hs,hp,fun {y} hy => ?_⟩
  rw [eball_coe] at hy
  change HasSum _ (g y)
  rw [hv hy]
  simpa using hb.hasSum (he y hy)
end Hilbert16.Transfer.AnalyticSeries
end
end -- module Hilbert16.Transfer.Layer.Jets
section -- module Hilbert16.Transfer.Layer.Sums
noncomputable section
namespace Hilbert16.Transfer.AnalyticSeries
open Set Filter Topology Metric
open scoped NNReal ENNReal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
variable {I : Type} {f : I → E → ℂ} {x : E} {r : ℝ} {M : I → ℝ}
theorem analytic (hr : 0 < r) (hm : Summable M) (h : ∀ i, Bound (f i) x r (M i)) :
    AnalyticAt ℂ (fun z => ∑' i, f i z) x := by
  let p : FormalMultilinearSeries ℂ E ℂ := fun n => ∑' i, jet (f i) x n
  let a := Real.exp 1/r
  have hp (n : ℕ) : HasSum (fun i => jet (f i) x n) (p n) :=
    ((hm.mul_left (Real.exp 1) |>.mul_right (a^n)).of_norm_bounded (fun i => (h i).jet_norm hr n)).hasSum
  have hn (n : ℕ) : ‖p n‖ ≤ (Real.exp 1*∑' i, M i)*a^n :=
    (hp n).norm_le_of_bounded ((hm.hasSum.mul_left _).mul_right _) (fun i => (h i).jet_norm hr n)
  have hr' := radius hr hn
  have hs : (0:ℝ≥0∞) < rad r := ENNReal.coe_pos.mpr (rad_pos hr)
  refine ⟨p,rad r,hr',hs,fun {y} hy => ?_⟩
  have hy' : ‖y‖ < r/Real.exp 1 := by simpa [eball_coe,rad_eq hr] using hy
  have ha : 0 ≤ a := by unfold a; positivity
  have ht : a*‖y‖ < 1 := by
    unfold a
    rw [div_mul_eq_mul_div,div_lt_one hr,mul_comm]
    exact (lt_div_iff₀ (Real.exp_pos 1)).mp hy'
  let T := fun i n => jet (f i) x n (fun _ => y)
  have hl (i) (n) : ‖T i n‖ ≤ (Real.exp 1*M i)*(a*‖y‖)^n := by
    have hv := (jet (f i) x n).le_opNorm (fun _ => y)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hv
    rw [mul_pow,← mul_assoc]
    exact hv.trans (mul_le_mul_of_nonneg_right ((h i).jet_norm hr n) (by positivity))
  have hg : Summable (Function.uncurry T) :=
    ((hm.mul_left (Real.exp 1)).mul_of_nonneg (summable_geometric_of_lt_one (by positivity) ht)
    (fun i => mul_nonneg (Real.exp_pos _).le ((h i).nonneg hr.le)) (fun _ => by positivity)).of_norm_bounded
      (fun u => hl _ _)
  have hi (i) : ∑' n, T i n = f i (x+y) := ((h i).series hr |>.hasSum hy).tsum_eq
  have hk (n) : ∑' i, T i n = p n (fun _ => y) := by
    let L := ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) ℂ (fun _ => y)
    exact ((hp n).map L L.continuous).tsum_eq
  have he := hg.tsum_comm
  simp only [hi,hk] at he
  rw [← he]
  exact ((p.hasFPowerSeriesOnBall (hs.trans_le hr')).hasSum (eball_subset_eball hr' hy)).summable.hasSum
theorem on_open {U : Set E} (hU : IsOpen U) (hm : Summable M) (ha : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (hb : ∀ i x, x ∈ U → ‖f i x‖ ≤ M i) : AnalyticOnNhd ℂ (fun z => ∑' i, f i z) U := by
  intro x hx
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have hk := (closedBall_subset_ball (half_lt_self hr)).trans hs
  exact analytic (half_pos hr) hm (fun i => ⟨(ha i).mono hk,fun z hz => hb i z (hk hz)⟩)
end Hilbert16.Transfer.AnalyticSeries
end
end -- module Hilbert16.Transfer.Layer.Sums
section -- module Hilbert16.Transfer.Clusters.Alphabet
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
lemma word_nonneg {f : I → ℝ} (h : ∀ i, 0 ≤ f i) (w : List I) : 0 ≤ (w.map f).prod := by
  induction w with
  | nil => simp
  | cons i w ih => exact mul_nonneg (h i) ih
lemma positive_mul {J : Type} {f : I → ℝ} {g : J → ℝ} {a b : ℝ} (h : HasSum f a) (k : HasSum g b)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) : HasSum (fun x : I × J => f x.1*g x.2) (a*b) :=
  h.mul k (h.summable.mul_of_nonneg k.summable hf hg)
lemma tuple_sum {f : I → ℝ} {r : ℝ} (h : ∀ i, 0 ≤ f i) (hs : HasSum f r) (n : ℕ) :
    HasSum (fun u : Fin n → I => ((List.ofFn u).map f).prod) (r^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => I)
    apply e.hasSum_iff.mp
    have he := positive_mul hs ih h (fun x => word_nonneg h (List.ofFn x))
    rw [pow_succ']
    convert he using 1
    ext u
    change ((List.ofFn (Fin.cons u.1 u.2)).map f).prod = _
    rw [List.ofFn_cons,List.map_cons,List.prod_cons]
theorem summable_words {f : I → ℝ} {r : ℝ} (h : ∀ i, 0 ≤ f i) (hs : HasSum f r) (hr : r < 1) :
    Summable (fun w : List I => (w.map f).prod) := by
  apply List.equivSigmaTuple.symm.summable_iff.mp
  change Summable (fun u : Σ n : ℕ, Fin n → I => ((List.ofFn u.2).map f).prod)
  apply (summable_sigma_of_nonneg (fun _ => word_nonneg h _)).mpr
  refine ⟨fun n => (tuple_sum h hs n).summable,?_⟩
  simp only [(tuple_sum h hs _).tsum_eq]
  exact summable_geometric_of_lt_one (hs.nonneg h) hr
theorem tsum_cons {f : List I → ℂ} (h : Summable f) (he : f [] = 0) :
    ∑' w, ∑' i, f (i::w) = ∑' w, f w := by
  let g := fun p : List I × I => p.2::p.1
  have hi : Function.Injective g := fun _ _ h => Prod.ext (List.cons.inj h).2 (List.cons.inj h).1
  have ht : Function.support f ⊆ range g := by
    rintro (_|⟨i,w⟩) hh
    · exact (hh he).elim
    exact ⟨(w,i),rfl⟩
  exact (h.comp_injective hi).tsum_prod.symm.trans (hi.tsum_eq ht)
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Alphabet
section -- module Hilbert16.Transfer.Clusters.Budget
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
namespace Letters
variable (L : Letters I)
public def coeff (L : Letters I) (g : I → ℂ) : List I → ℂ
  | [] => 1
  | i::w => (L.order w:ℂ)*g i*L.coeff g w
public def size (w : List I) := (w.map L.degree).sum + 1
@[simp] lemma size_cons (i) (w) : L.size (i::w) = L.degree i + L.size w := by simp [size,add_assoc]
lemma one_size (w) : 1 ≤ L.size w := Nat.le_add_left _ _
lemma size_order (w) : L.order w ≤ L.size w := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih => rw [size_cons,order]; omega
public structure Budget (L : Letters I) (A M : ℝ) where
  pos : 0 < A
  large : margin A ≤ M
  weight : I → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  sum : Summable weight
  small : ∑' i, weight i < 1
namespace Budget
variable {L} {A M : ℝ} (H : L.Budget A M) {g : I → ℂ}
public def Fits (g : I → ℂ) := ∀ i, ‖g i‖*M*Real.exp (2*L.degree i) ≤ H.weight i
public def weightOf (w : List I) := Real.exp 2 * (w.map H.weight).prod
lemma wpos (w) : 0 ≤ H.weightOf w := mul_nonneg (Real.exp_pos _).le (word_nonneg H.nonneg w)
include H in
lemma one_le : 1 ≤ M := (margin_ge A).trans H.large
include H in
lemma mpos : 0 < M := (margin_pos _).trans_le H.large
lemma summable : Summable H.weightOf := (summable_words H.nonneg H.sum.hasSum H.small).mul_left _
lemma wcons (i) (w) : H.weightOf (i::w) = H.weight i*H.weightOf w := by simp [weightOf,mul_left_comm]
lemma fit_one (hg : H.Fits g) (i : I) : ‖g i‖ ≤ H.weight i := by
  have hp := H.mpos
  exact ((le_mul_of_one_le_right (norm_nonneg _) H.one_le).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity)))).trans (hg i)
lemma factors (hg : H.Fits g) (w : List I) :
    ‖L.coeff g w‖*M^w.length*Real.exp (2*L.size w) ≤ (L.size w:ℝ)^w.length*H.weightOf w := by
  have hp := H.mpos
  induction w with
  | nil => simp [coeff,size,weightOf]
  | cons i w ih =>
    have hv := H.nonneg i
    have hw := H.wpos w
    have he : (L.size w:ℝ) ≤ L.size (i::w) := by simp [size_cons]
    have ht := (Nat.cast_le.mpr (L.size_order w) : (L.order w:ℝ) ≤ L.size w).trans he
    calc
      _ = (L.order w:ℝ) * (‖g i‖*M*Real.exp (2*L.degree i)) *
        (‖L.coeff g w‖*M^w.length*Real.exp (2*L.size w)) := by
          rw [coeff,norm_mul,norm_mul,Complex.norm_natCast,List.length_cons,pow_succ,size_cons,
            Nat.cast_add,mul_add,Real.exp_add]
          ring
      _ ≤ (L.size (i::w):ℝ)*H.weight i*((L.size w:ℝ)^w.length*H.weightOf w) := by gcongr; exact hg i
      _ ≤ (L.size (i::w):ℝ)*H.weight i*((L.size (i::w):ℝ)^w.length*H.weightOf w) := by gcongr
      _ = _ := by rw [wcons,List.length_cons,pow_succ]; ring
theorem bounds (hg : H.Fits g) (w : List I) :
    ‖L.coeff g w‖*(M^w.length/w.length.factorial)*(L.size w:ℝ) ≤ H.weightOf w := by
  let N : ℝ := L.size w
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hh := H.factors hg w
  have hd : 0 < (w.length.factorial:ℝ) := Nat.cast_pos.mpr w.length.factorial_pos
  have hk : N^w.length/w.length.factorial*N ≤ Real.exp (2*N) := by
    rw [two_mul,Real.exp_add]
    exact mul_le_mul (Real.pow_div_factorial_le_exp N hn _) (by linarith [Real.add_one_le_exp N])
      hn (Real.exp_pos _).le
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (2*N))).mp
  calc
    _ = (‖L.coeff g w‖*M^w.length*Real.exp (2*N))*(N/w.length.factorial) := by unfold N; ring
    _ ≤ (N^w.length*H.weightOf w)*(N/w.length.factorial) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = H.weightOf w * (N^w.length/w.length.factorial*N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (H.wpos w)
lemma bound (hg : H.Fits g) (w : List I) : ‖L.coeff g w‖*(M^w.length/w.length.factorial) ≤ H.weightOf w := by
  have hp := H.mpos
  exact (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (L.one_size w))).trans (H.bounds hg w)
end Budget
end Letters
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Budget
end
namespace H16_SM
open scoped Classical Topology
public def m16 : Prop := type_of% @Hilbert16.Transfer.Cluster.integral_power
end H16_SM
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := H16CutA → H16_SM.m16
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → H16_SM.m5 → H16_SM.m6 → H16_SM.m7 → H16_SM.m8 → H16_SM.m9 → H16_SM.m10 → H16_SM.m11 → H16_SM.m12 → H16_SM.m13 → H16_SM.m14 → H16_SM.m15 → H16_SM.m16 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 (h1 hc)
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
