import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); v2[10] wrapped on R_A. -/
section
variable [_ca : H16CutA]
section
open scoped Classical Topology
open Hilbert16 Set Function Topology MeasureTheory
namespace Hilbert16.Elimination.Box
private theorem ordinary_near : ∀ {B : Elimination.Box} {p : Prod (X B) (Y B) → Prop},Filter.Eventually (fun (q : Prod (X B) (Y B)) => p q) (ranges B) → Filter.Eventually (fun (y : Y B) => Filter.Eventually (fun (q : Prod (X B) (Y B)) => p q) (SProd.sprod (free B) (nhds y))) (nhds (b B)) := @H16CutA.t49 _ca
private theorem ranges_le_nearby : ∀ (B : Elimination.Box),LE.le (ranges B) (nearby B) := @H16CutA.t50 _ca
end Hilbert16.Elimination.Box
namespace Hilbert16.Flags
private theorem correction_analytic : ∀ {z : Complex},LT.lt (0 : Real) (Complex.re z) → ∀ (K : Real),AnalyticAt Complex (correction K) z := @H16CutA.t403 _ca
private theorem iteratedDeriv_line : ∀ {f : Complex → Complex} {s : Real → Complex} {e : Complex} {v : Real},(∀ (t : Real),HasDerivAt s e t) → AnalyticAt Complex f (s v) → ∀ (k : Nat),Eq (iteratedDeriv k (comp f s) v) (HMul.hMul (HPow.hPow e k) (iteratedDeriv k f (s v))) := @H16CutA.t409 _ca
private theorem norm_correction : ∀ (K : Real) {z : Complex},LT.lt (0 : Real) (Norm.norm z) → Eq (Norm.norm (correction K z)) (HDiv.hDiv (Norm.norm (Complex.exp z)) (HPow.hPow (Norm.norm z) K)) := @H16CutA.t411 _ca
private theorem point_deriv : ∀ (u v : Real),HasDerivAt (point u) Complex.I v := @H16CutA.t412 _ca
@[simp] private theorem point_zero : ∀ (u : Real),Eq (point u (0 : Real)) (Complex.ofReal u) := @H16CutA.t413 _ca
end Hilbert16.Flags
namespace Hilbert16.Flags.Layout
private theorem exists_fixed : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n),Exists fun (M : Real) => Fixed L M := @H16CutA.t336 _ca
private theorem holomorphic_strip : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) [Filter.NeBot l] (B M C : Real) (i : Fin (HAdd.hAdd n (1 : Nat))),Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex),Holo L B M b → ∀ (u : Real),LE.le (Neg.neg B) u → ∀ (v : Real),LE.le (abs v) (HDiv.hDiv C (rate L a b i u)) → And (Membership.mem (Flags.window B) (Flags.point u v)) (And (LT.lt (0 : Real) (Complex.re (path L a b i (Flags.point u v)))) (∀ (j : Fin (HAdd.hAdd n (1 : Nat))),LE.le j i → AnalyticAt Complex (path L a b j) (Flags.point u v)))) l := @H16CutA.t348 _ca
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout.Ray
private theorem Z_pos : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} (R : Flags.Layout.Ray L g) (i : Fin (HAdd.hAdd n (1 : Nat))) (a : β),LT.lt (0 : Real) (Z R i a) := @H16CutA.t305 _ca
private theorem in_sector : ∀ {β : Type} {g : Filter β} {w : β → Real} {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i : Fin (HAdd.hAdd n (1 : Nat))} (R : Flags.Layout.Ray L g),Filter.Eventually (fun (p : Prod β Real) => LE.le (abs (angle R i p)) (HDiv.hDiv Real.pi (2 : Real))) (sector R w i) := @H16CutA.t306 _ca
private theorem sector_fst : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} (R : Flags.Layout.Ray L g),Filter.Tendsto Prod.fst (sector R w i) g := @H16CutA.t309 _ca
end Hilbert16.Flags.Layout.Ray
namespace Hilbert16.Flags.Layout.Ray.Smooth
private theorem angular : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Flags.Layout.Ray.Angular R w i := @H16CutA.t285 _ca
private theorem later_sum_nonneg : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Eventually (fun (p : Prod β Real) => LE.le (0 : Real) (Finset.sum (Finset.Iio i) fun (j : Fin (HAdd.hAdd n (1 : Nat))) => Flags.Layout.Ray.realZ R j p)) (Flags.Layout.Ray.sector R w i) := @H16CutA.t291 _ca
private theorem rates : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g},Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Layout.Ray.Rates R i := @H16CutA.t295 _ca
private theorem realZ_bounds : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Eventually (fun (p : Prod β Real) => And (LE.le (HMul.hMul (HDiv.hDiv (Flags.Layout.Ray.Z R i (Prod.fst p)) (2 : Real)) (Real.cos (Flags.Layout.Ray.angle R i p))) (Flags.Layout.Ray.realZ R i p)) (LE.le (Flags.Layout.Ray.realZ R i p) (HMul.hMul (HMul.hMul (2 : Real) (Flags.Layout.Ray.Z R i (Prod.fst p))) (Real.cos (Flags.Layout.Ray.angle R i p))))) (Flags.Layout.Ray.sector R w i) := @H16CutA.t296 _ca
private theorem side_buffer : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → ∀ (A U : Real),Filter.Eventually (fun (p : Prod β Real) => ∀ (K : Real),Membership.mem (Icc (2 : Real) U) K → LE.le (0 : Real) (Complex.re (Flags.sample (Flags.Layout.Ray.side R i A K) p)) → LE.le (HAdd.hAdd (HMul.hMul A (Finset.sum (Finset.Iio i) fun (j : Fin (HAdd.hAdd n (1 : Nat))) => Flags.Layout.Ray.realZ R j p)) (Flags.Layout.Ray.margin R i U (Prod.fst p))) (Flags.Layout.Ray.realZ R i p)) (Flags.Layout.Ray.sector R w i) := @H16CutA.t298 _ca
private theorem side_margin : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → ∀ (U V : Real),Filter.Eventually (fun (p : Prod β Real) => ∀ (K : Real),Membership.mem (Icc (2 : Real) U) K → ∀ (K' : Real),Membership.mem (Icc K V) K' → ∀ (A A' : Real),LE.le A' A → LE.le (HAdd.hAdd (HMul.hMul (HDiv.hDiv (HSub.hSub K' K) (HAdd.hAdd (1 : Real) (HMul.hMul (2 : Real) (HSub.hSub K' K)))) (Flags.Layout.Ray.margin R i U (Prod.fst p))) (Complex.re (Flags.sample (Flags.Layout.Ray.side R i A K) p))) (Complex.re (Flags.sample (Flags.Layout.Ray.side R i A' K') p))) (Flags.Layout.Ray.sector R w i) := @H16CutA.t301 _ca
private theorem width : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → ∀ (C : Real) (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Width g (fun (a : β) => HDiv.hDiv C (Flags.Layout.Ray.D R i a)) (Flags.Layout.Ray.D R i) := @H16CutA.t304 _ca
end Hilbert16.Flags.Layout.Ray.Smooth
namespace Hilbert16.Flags.Vertical
private theorem angle_error : ∀ {β : Type} {g : Filter β} {w x d : β → Real} {F : Flags.VPath β},Flags.Vertical g w F x d → Flags.Width g w d → Filter.Tendsto (fun (p : Prod β Real) => HSub.hSub (Complex.im (Flags.sample F p)) (HMul.hMul (Prod.snd p) (d (Prod.fst p)))) (Flags.slab g w) (nhds (0 : Real)) := @H16CutA.t392 _ca
private theorem real_error : ∀ {β : Type} {g : Filter β} {w : β → Real} {F : Flags.VPath β} {x d : β → Real},Flags.Vertical g w F x d → (Asymptotics.IsBigO g (HMul.hMul w d) fun (x : β) => (1 : Real)) → Filter.Tendsto (fun (p : Prod β Real) => HSub.hSub (Complex.re (Flags.sample F p)) (x (Prod.fst p))) (Flags.slab g w) (nhds (0 : Real)) := @H16CutA.t398 _ca
end Hilbert16.Flags.Vertical
namespace Hilbert16.Gluing
private theorem dbar_add : ∀ {f g : Complex → Complex} {z : Complex},DifferentiableAt Real f z → DifferentiableAt Real g z → Eq (CauchyGreen.dbar (fun (v : Complex) => HAdd.hAdd (f v) (g v)) z) (HAdd.hAdd (CauchyGreen.dbar f z) (CauchyGreen.dbar g z)) := @H16CutA.t430 _ca
end Hilbert16.Gluing
namespace Hilbert16.Flags.Exponent
private theorem inj {n : ℕ} {x y : Exponent (n + 1)} (h : head x = head y) (k : tail x = tail y) : x = y := by rw [← cons_head_tail x, ← cons_head_tail y, h, k]
end Hilbert16.Flags.Exponent
end
section -- module Hilbert16.Flags.TargetProfile
noncomputable section
open Function Set Filter Topology Metric
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer DiscEstimate Complexify
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ}
  {F : Point n Y → ℂ} {g : Y → ℂ} {y : Y} {P : L.TargetFamily m B (Y := Y)}
public def onPath (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (F : Point n Y → ℂ)
    (a : α) (φ : ℂ → Y) (z : ℂ) := F (L.jointPoint bg a (z,φ z))
theorem ProfileJets.target [l.NeBot] (h : L.ProfileJets bg y F g) (φ : β → ℂ → Y)
    (ha : ∀ J ∈ 𝓝 y,∃ K ⊆ J,IsCompact K ∧ ∃ S : P.Attains bg K,S.line = uncurry φ)
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B (Fin.last n) 1)
    (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in m,TinyJet (L.onPath bg F (P.anchor x) (φ x)-g ∘ φ x) N ε (P.place x) := by
  rcases m.eq_or_neBot with hm|hm
  · simp [hm]
  obtain ⟨J,hj,s,hs⟩ := h
  obtain ⟨K,hk,hK,S,hS⟩ := ha J hj
  obtain ⟨_,hs,U,hU⟩ := (hs.and (S.tested_line hK hk (s+1) (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩)).exists
  let T := U.family
  let G := fun x : β × ℂ => (L.onPath bg F (P.anchor x.1) (φ x.1)-g ∘ φ x.1) x.2
  have hg : T.eval U.line F - g ∘ U.line =ᶠ[T.points 0 (T.core (Fin.last n) 1)] G := by
    have hv := (T.core_zone (Fin.last n) 0 ⟨one_pos,le_rfl⟩).trans (T.zone_le (Fin.zero_le _) 0)
    filter_upwards [U.inputs.background.filter_mono hv,(T.anchor _ _).eventually U.same] with x hb hu
    have hd : T.point U.line x = L.jointPoint bg (T.a x.1) (x.2,U.line x) :=
      Prod.ext (funext fun i => congrArg Complex.exp (L.jointPath_at hb i).symm) rfl
    change F (T.point U.line x)-g (U.line x) = _
    rw [hd,hu.1,hU,hS];rfl
  have hd := (hs T U.inputs N ε he).filter_mono (T.later (Nat.le_succ s))
  exact (U.core _ ⟨one_pos,le_rfl⟩ hc).eventually (Moving.transfer_jet hg (by omega) hd)
variable {ι : Type} [Fintype ι] {d : ℕ} {C : ℝ} {b : ι → ℝ} {Q : β → Gaussian.Request ι d}
  {bG : Fin (n+1) → (ι → ℂ) → ℂ} {S : L.TargetFamily m B (Y := ι → ℂ)}
  {H : Point n (ι → ℂ) → ℂ} {s : (ι → ℂ) → ℂ}
theorem TargetFamily.TargetJets.profile [l.NeBot] (h : S.TargetJets bG Q)
    (ht : Gaussian.Request.Receding Q b C m)
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bG i) (lift b))
    (hs : ∀ᶠ w in 𝓝 (lift b),∀ i,L.dep i → bG i (conj ∘ w) = conj (bG i w))
    (hc : ∀ᶠ x in m,S.place x ∈ L.targetCore (S.anchor x) (S.background x) B (Fin.last n) 1)
    (hj : L.ProfileJets bG (lift b) H s) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in m,TinyJet (L.onPath bG H (S.anchor x) ((Q x).path b 1 0)-s ∘ (Q x).path b 1 0) N ε (S.place x) := by
  refine hj.target (fun x => (Q x).path b 1 0) ?_ hc N he
  intro J hJ
  obtain ⟨r,hr,hK⟩ := Metric.mem_nhds_iff.mp hJ
  exact ⟨_,(closedBall_subset_ball (half_lt_self hr)).trans hK,isCompact_closedBall _ _,
    h.attains_line ht hg hs (closedBall_mem_nhds _ (half_pos hr))⟩
end Hilbert16.Flags.Layout
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {F : Point D.n (ComplexSpace B.Y) → ℂ} {f : B.Scalar}
include h
theorem Linked.signed_jets (hs : D.M.TestSigned bg (incline B.Y B.b) F)
    (he : F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ f) (hb : B.BoundedValues f) :
    ∃ g,AnalyticAt ℂ g (incline B.Y B.b) ∧ Tendsto F (D.M.interiorFilter bg (incline B.Y B.b)) (𝓝 (g (incline B.Y B.b))) ∧ D.M.ProfileJets bg (incline B.Y B.b) F g := by
  obtain ⟨U,⟨J,hj,hU⟩,hu⟩ := hs.tree
  obtain ⟨r,hr,hj⟩ := Metric.mem_nhds_iff.mp hj
  have hk := ball_mem_nhds (incline B.Y B.b) hr
  have hz := hU.restrict hj
  have hv := h.probe.negative_development hk (convex_ball _ _).isPreconnected hz
    ((hu.comp_tendsto h.probe.interior).trans he) hb
  have ha : (powerFn (0:Exponent (D.n+1)) : Point D.n (ComplexSpace B.Y) → ℂ) = 1 := by simp [powerFn]
  have hd := hz.tree.interior_limit hv hk
  rw [ha,div_one,← Tree.center_array] at hd
  refine ⟨U.centerValue,?_,hd.congr' hu,hz.profile_jets hv hk hu⟩
  rw [Tree.center_array]
  exact hz.legal.analytic_array _ _ (mem_of_mem_nhds hk)
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.TargetProfile
section -- module Hilbert16.Flags.TrialTaylor
noncomputable section
open Function Filter Set Topology Metric
open scoped ComplexConjugate
namespace Hilbert16.Flags.DiscEstimate
variable {f g : ℂ → ℂ} {N : ℕ} {z : ℂ} {ε δ : ℝ}
lemma TinyJet.add (h : TinyJet f N ε z) (k : TinyJet g N δ z) : TinyJet (f+g) N (ε+δ) z := by
  have hh (j : ℕ) : iteratedDeriv j (f+g) (z.re:ℂ) = iteratedDeriv j f (z.re:ℂ)+iteratedDeriv j g (z.re:ℂ) :=
    iteratedDeriv_add h.analytic.contDiffAt k.analytic.contDiffAt
  refine ⟨h.analytic.add k.analytic,fun j hj => ?_,?_⟩
  · rw [hh,add_div]
    exact (norm_add_le _ _).trans (add_le_add (h.coeff _ hj) (k.coeff _ hj))
  have he : poly (f+g) z.re N z = poly f z.re N z + poly g z.re N z := by
    simp only [poly,hh,add_div,mul_add,Finset.sum_add_distrib]
  rw [Pi.add_apply,he,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add h.taylor k.taylor)
lemma TinyJet.vanishing (h : TinyJet f N ε z) (he : ∀ j < N,iteratedDeriv j f (z.re:ℂ) = 0) :
    ‖f z‖ ≤ ε*|z.im|^N := by
  have ht : poly f z.re N z = 0 := Finset.sum_eq_zero fun j hj => by simp [he j (Finset.mem_range.mp hj)]
  simpa only [ht,sub_zero] using h.taylor
end Hilbert16.Flags.DiscEstimate
namespace Hilbert16.Flags.Gaussian.Request
open Complexify DiscEstimate
variable {ι β : Type} [Fintype ι] {d : ℕ} {m : Filter β} {C ε : ℝ} {y : ι → ℝ}
  {Q : β → Request ι d} {g : (ι → ℂ) → ℂ}
theorem Receding.tiny (h : Receding Q y C m) (hg : AnalyticAt ℂ g (lift y)) (h₀ : g (lift y) = 0)
    (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in m,TinyJet (g ∘ (Q x).path y 1 0) N ε (Q x).place := by
  have ht := hg.continuousAt.tendsto.norm.const_mul ((DiscEstimate.cost 1)^N)
  rw [h₀,norm_zero,mul_zero] at ht
  have hh := h.in_strip (hg.eventually_analyticAt.and (ht.eventually_le_const he))
  filter_upwards [hh,h.height.abs.eventually_le_const (by simp : |(0:ℝ)|<1)] with x hh hw
  have hp {w} (hw : |w.im| ≤ 1) : AnalyticAt ℂ (g ∘ (Q x).path y 1 0) w :=
    (hh w hw).1.comp ((Q x).analytic _ _ _ w)
  refine tiny_disc one_pos le_rfl he.le (hp (by simp)) ?_ (hh _ hw).2
  intro w hw
  have hm : |w.im| ≤ 1 := by
    have he := (Complex.abs_im_le_norm (w-((Q x).place.re:ℂ))).trans (show ‖w-((Q x).place.re:ℂ)‖ ≤ 1 by simpa [dist_eq_norm] using hw)
    simpa using he
  refine ⟨(hp hm).restrictScalars.contDiffAt,(hh _ hm).2,?_⟩
  rw [CauchyGreen.dbar_eq_zero (hp hm).differentiableAt,norm_zero,mul_zero]
  positivity
end Hilbert16.Flags.Gaussian.Request
namespace Hilbert16.Flags.Layout.TargetFamily
open DiscEstimate Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} [l.NeBot] {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C : ℝ} {y : ι → ℝ} {Q : β → Gaussian.Request ι d}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {F : Point n (ι → ℂ) → ℂ} {g : (ι → ℂ) → ℂ}
theorem TargetJets.tiny (h : P.TargetJets bg Q)
    (ht : Gaussian.Request.Receding Q y C m)
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B (Fin.last n) 1)
    (hj : L.ProfileJets bg (lift y) F g) (ha : AnalyticAt ℂ g (lift y)) (hz : g (lift y) = 0)
    (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in m,TinyJet (L.onPath bg F (P.anchor x) ((Q x).path y 1 0)) N ε (P.place x) := by
  filter_upwards [h.profile ht hg hs hc hj N (half_pos he),ht.tiny ha hz N (half_pos he),h.place] with x h₁ h₂ h₃
  rw [h₃] at h₂
  simpa only [sub_add_cancel,add_halves] using h₁.add h₂
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.TrialTaylor
section -- module Hilbert16.Flags.ContactQuotient
noncomputable section
open Set Function Filter Topology Asymptotics
namespace Hilbert16.Flags.DiscEstimate
variable {a : ℂ} {f : ℂ → ℂ} {k : ℕ}
lemma rest_analytic (ha : AnalyticAt ℂ f a) (k : ℕ) : AnalyticAt ℂ (rest f a k) a :=
  ⟨_,ha.hasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope k⟩
theorem contact_quotient (ha : AnalyticAt ℂ f a)
    (hh : ∀ j < k,iteratedDeriv j f a = 0) :
    Tendsto (fun z => f z/(z-a)^k) (𝓝[≠] a) (𝓝 (iteratedDeriv k f a/(k.factorial:ℂ))) := by
  rw [← rest_coeff ha]
  refine ((rest_analytic ha k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  have hp : poly f a k z = 0 := Finset.sum_eq_zero fun j hj => by simp [hh _ (Finset.mem_range.mp hj)]
  have he := remainder ha k z
  rw [hp,sub_zero] at he
  rw [eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hz)),mul_comm]
  exact he.symm
theorem quotient_contact (ha : AnalyticAt ℂ f a) {c : ℂ} (ht : Tendsto (fun z => f z/(z-a)^k) (𝓝[≠] a) (𝓝 c)) :
    (∀ j < k,iteratedDeriv j f a = 0) ∧ iteratedDeriv k f a/(k.factorial:ℂ) = c := by
  have he : ∀ j < k,iteratedDeriv j f a = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hu := contact_quotient ha (fun i hi => ih i hi (hi.trans hj))
      have hv : Tendsto (fun z : ℂ => (z-a)^(k-j)) (𝓝[≠] a) (𝓝 0) := by
        have ht := ((tendsto_id : Tendsto id (𝓝 a) (𝓝 a)).sub_const a).pow (k-j)
        rw [sub_self,zero_pow (by omega)] at ht
        exact ht.mono_left nhdsWithin_le_nhds
      have hq : Tendsto (fun z => f z/(z-a)^j) (𝓝[≠] a) (𝓝 0) := by
        have hh := ht.mul hv
        rw [mul_zero] at hh
        refine hh.congr' ?_
        filter_upwards [eventually_mem_nhdsWithin] with z hz
        have he := sub_ne_zero.mpr (show z ≠ a from hz)
        have hw : (z-a)^k = (z-a)^j*(z-a)^(k-j) := by rw [← pow_add,Nat.add_sub_of_le hj.le]
        rw [hw,div_mul_eq_div_div,div_mul_cancel₀ _ (pow_ne_zero _ he)]
      exact (div_eq_zero_iff.mp (tendsto_nhds_unique hu hq)).resolve_right (by exact_mod_cast Nat.factorial_ne_zero j)
  exact ⟨he,tendsto_nhds_unique (contact_quotient ha he) ht⟩
theorem strict_division {E β : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : Filter β}
    {H : E → ℂ} {x y : β → E} {s : β → ℂ} {w v : E} (hH : HasStrictFDerivAt H (fderiv ℂ H w) w)
    (hx : Tendsto x m (𝓝 w)) (hy : Tendsto y m (𝓝 w))
    (ht : Tendsto (fun z => s z • (x z - y z)) m (𝓝 v)) :
    Tendsto (fun z => s z * (H (x z)-H (y z))) m (𝓝 (fderiv ℂ H w v)) := by
  let A := fderiv ℂ H w
  have he := hH.isLittleO.comp_tendsto (hx.prodMk_nhds hy)
  have hs : (fun z => s z*(H (x z)-H (y z)-A (x z-y z))) =o[m] (fun z => s z • (x z-y z)) := by
    refine isLittleO_iff.mpr fun c hc => ?_
    filter_upwards [he.bound hc] with z hz
    rw [norm_mul,norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  have hv := (isLittleO_one_iff ℝ).mp (hs.trans_isBigO (ht.isBigO_one ℝ))
  have hu := hv.add ((A.continuous.tendsto v).comp ht)
  rw [zero_add] at hu
  refine hu.congr' (.of_forall fun z => ?_)
  simp only [comp_apply,map_smul,smul_eq_mul,mul_sub,sub_add_cancel]
end Hilbert16.Flags.DiscEstimate
end
end -- module Hilbert16.Flags.ContactQuotient
section -- module Hilbert16.Flags.ArcContact
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.DiscEstimate
variable {ι : Type} [Fintype ι] {k : ℕ} {a : ℂ}
  {u v : ℂ → ι → ℂ} {H : ℂ × (ι → ℂ) → ℂ}
lemma project_jet (hu : AnalyticAt ℂ u a) (i : ι) (k : ℕ) :
    iteratedDeriv k (fun t => u t i) a = iteratedDeriv k u a i := by
  let p : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  change iteratedDeriv k (p ∘ u) a = _
  rw [iteratedDeriv_eq_iteratedFDeriv,p.iteratedFDeriv_comp_left (hu.contDiffAt (n := k)) le_rfl]
  rfl
lemma jet_quotient (hu : AnalyticAt ℂ u a) (hv : AnalyticAt ℂ v a)
    (hh : ∀ j < k,iteratedDeriv j u a = iteratedDeriv j v a) :
    Tendsto (fun z => ((z-a)^k)⁻¹ • (u z-v z)) (𝓝[≠] a)
      (𝓝 ((k.factorial:ℂ)⁻¹ • (iteratedDeriv k u a-iteratedDeriv k v a))) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  let p : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have h₁ : AnalyticAt ℂ (fun z => u z i) a := (p.analyticAt _).comp hu
  have h₂ : AnalyticAt ℂ (fun z => v z i) a := (p.analyticAt _).comp hv
  have ht (j : ℕ) : iteratedDeriv j ((fun z => u z i)-(fun z => v z i)) a =
      iteratedDeriv j u a i - iteratedDeriv j v a i := by
    rw [iteratedDeriv_sub h₁.contDiffAt h₂.contDiffAt,project_jet hu,project_jet hv]
  have he := contact_quotient (k := k) (h₁.sub h₂) (fun j hj => by rw [ht,hh _ hj,sub_self])
  simpa only [ht,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,div_eq_inv_mul] using he
theorem arc_contact (hu : AnalyticAt ℂ u a) (hv : AnalyticAt ℂ v a) (hH : AnalyticAt ℂ H (a,v a))
    (hk : 0 < k) (hh : ∀ j < k,iteratedDeriv j u a = iteratedDeriv j v a) :
    iteratedDeriv k (fun z => H (z,u z)) a - iteratedDeriv k (fun z => H (z,v z)) a =
      fderiv ℂ H (a,v a) (0,iteratedDeriv k u a-iteratedDeriv k v a) := by
  have ha : u a = v a := by simpa using hh 0 hk
  let s := fun z => ((z-a)^k)⁻¹
  let b := (k.factorial:ℂ)⁻¹
  let d := iteratedDeriv k u a-iteratedDeriv k v a
  have hd := jet_quotient hu hv hh
  have ht : Tendsto (fun z => s z • ((z,u z)-(z,v z))) (𝓝[≠] a) (𝓝 (b • ((0:ℂ),d))) := by
    have hp := (tendsto_const_nhds (x := (0:ℂ))).prodMk_nhds hd
    simpa only [s,b,d,Prod.mk_sub_mk,sub_self,Prod.smul_mk,smul_zero] using hp
  have hf : AnalyticAt ℂ (fun z => (z,u z)) a := analyticAt_id.prod hu
  have hg : AnalyticAt ℂ (fun z => (z,v z)) a := analyticAt_id.prod hv
  have hn : Tendsto (fun z => (z,u z)) (𝓝[≠] a) (𝓝 (a,v a)) := by
    rw [← ha];exact hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he := strict_division hH.hasStrictFDerivAt hn (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht
  let F := fun z => H (z,u z)
  let G := fun z => H (z,v z)
  have hF : AnalyticAt ℂ F a := hH.comp_of_eq hf (by simp [ha])
  have hG : AnalyticAt ℂ G a := hH.comp_of_eq hg rfl
  have ht : Tendsto (fun z => (F-G) z/(z-a)^k) (𝓝[≠] a)
      (𝓝 (fderiv ℂ H (a,v a) (0,d)/(k.factorial:ℂ))) := by
    simpa only [Pi.sub_apply,F,G,div_eq_inv_mul,s,b,map_smul,smul_eq_mul] using he
  have hp := (quotient_contact (hF.sub hG) ht).2
  rw [iteratedDeriv_sub hF.contDiffAt hG.contDiffAt] at hp
  exact (div_left_inj' (by exact_mod_cast Nat.factorial_ne_zero k)).mp hp
end Hilbert16.Flags.DiscEstimate
end
end -- module Hilbert16.Flags.ArcContact
section -- module Hilbert16.Flags.TrimmedJets
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Gaussian.Request
open Complexify
variable {ι β : Type} [Fintype ι] {d : ℕ} {m : Filter β} {C : ℝ} {y : ι → ℝ}
public def drop (Q : Request ι (d+1)) : Request ι d :=
  ⟨Q.place,Q.target,Q.center,fun j => Q.jets j.castSucc⟩
omit [Fintype ι] in
lemma taylor_drop (Q : Request ι (d+1)) (i : ι) :
    Q.taylor i = Q.drop.taylor i +
      TrialSegment.divided (d+3) Q.place.im • (Complex.I^(d+3) * (Q.jets (Fin.last (d+2)) i : ℂ)) := by
  unfold taylor
  rw [Fin.sum_univ_castSucc,← add_assoc]
  rfl
lemma drop_bound (Q : Request ι (d+1)) (hj : ‖Q.jets‖ ≤ 1) :
    ‖Q.taylor-Q.drop.taylor‖ ≤ |Q.place.im|^(d+3) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have he : 1 ≤ ((d+3).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (d+3)
  have ht := (norm_le_pi_norm (Q.jets (Fin.last (d+2))) i).trans ((norm_le_pi_norm Q.jets _).trans hj)
  rw [Pi.sub_apply,taylor_drop,add_sub_cancel_left,norm_smul,norm_mul,norm_pow,norm_I,one_pow,one_mul,norm_real]
  refine (mul_le_of_le_one_right (norm_nonneg _) ht).trans ?_
  rw [TrialSegment.divided,norm_div,norm_pow,Real.norm_eq_abs,Real.norm_of_nonneg (zero_le_one.trans he)]
  exact div_le_self (by positivity) he
theorem Receding.drop {Q : β → Request ι (d+1)} (h : Receding Q y C m) :
    Receding (Request.drop ∘ Q) y (|C|+1) m := by
  refine ⟨h.value,tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp h.jets j.castSucc,h.height,?_⟩
  have hu := h.jets.norm
  rw [norm_zero] at hu
  filter_upwards [h.accurate,hu.eventually_le_const one_pos,h.height.abs.eventually_le_const (by simp : |(0:ℝ)|<1)] with x hx hj hv
  have ht : ‖(Q x).target-(Q x).taylor‖ ≤ |C| * |(Q x).place.im|^(d+3) := by
    exact hx.trans (mul_le_mul (le_abs_self C) (pow_le_pow_of_le_one (abs_nonneg _) hv (by omega)) (by positivity) (abs_nonneg _))
  change ‖(Q x).target-(Q x).drop.taylor‖ ≤ (|C|+1)*|(Q x).place.im|^(d+3)
  rw [add_mul,one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht ((Q x).drop_bound hj))
end Hilbert16.Flags.Gaussian.Request
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B : ℝ} {Q : β → Gaussian.Request ι (d+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y := ι → ℂ)}
theorem TargetJets.drop (h : P.TargetJets bg Q) (hd : 0 < d) :
    P.TargetJets bg (Gaussian.Request.drop ∘ Q) := ⟨hd,h.place,h.target,h.reach⟩
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.TrimmedJets
section -- module Hilbert16.Flags.ProfileSolve
noncomputable section
open Function Filter Set Topology Metric Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  (L : Layout f l n) {B C : ℝ} (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℂ)
  (F : Point n (ι → ℂ) → ℂ)
public def originFilter := ⨆ B : ℝ, map (fun p : (α × (ι → ℝ)) × ℝ =>
  L.jointPoint bg p.1.1 (p.2,lift p.1.2)) ((l ×ˢ 𝓝 y) ×ˢ 𝓟 (Ici (-B)))
public structure PivotProfile (c : ℂ) (W₀ : Filter (Point n (ι → ℂ)) := L.interiorFilter bg (lift y)) : Prop where
  value : ∃ g,AnalyticAt ℂ g (lift y) ∧ g (lift y) = 0 ∧ L.ProfileJets bg (lift y) F g
  analytic : ∀ᶠ p in W₀,AnalyticAt ℂ F p
  unit : c ≠ 0
  speed : Tendsto (L.forced bg (0,w) F) W₀ (𝓝 c)
  cover : L.originFilter y bg ⊓ L.interiorFilter bg (lift y) ≤ W₀
  ordinary : Tendsto Prod.snd W₀ (𝓝 (lift y))
namespace TargetFamily
variable {L} (P : L.TargetFamily m B (Y := ι → ℂ)) {c : ℂ}
public def discSize (N : ℕ) (x : β) := |(P.place x).im|^N
public def Solves (s : β → ℂ) (N : ℕ) (W₀ : Filter (Point n (ι → ℂ)) := L.interiorFilter bg (lift y)) :=
  s =o[m] (P.discSize N) ∧
  Tendsto (fun x => L.trialPoint bg w (P.point x) (s x)) m W₀ ∧
  ∀ᶠ x in m,‖s x‖ ≤ P.discSize N x ∧ L.trialField bg w F (P.point x) (s x) = 0 ∧
    ∀ t,‖t‖ ≤ P.discSize N x → L.trialField bg w F (P.point x) t = 0 → t = s x
variable {P bg y w F} [l.NeBot] {Q : β → Gaussian.Request ι d}
  (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀)
public def Vanishes (P : L.TargetFamily m B (Y := ι → ℂ)) (Q : β → Gaussian.Request ι d)
    (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (F : Point n (ι → ℂ) → ℂ) (N : ℕ) :=
  ∀ᶠ x in m,∀ j < N,iteratedDeriv j (L.onPath bg F (P.anchor x) ((Q x).path y 1 0)) ((P.place x).re:ℂ) = 0
include h ht hg hs hp in
theorem TargetJets.residual {N : ℕ}
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B (Fin.last n) 1)
    (hv : P.Vanishes Q y bg F N) :
    (fun x => L.trialField bg w F (P.point x) 0) =o[m] (P.discSize N) := by
  obtain ⟨g,hg',hz,hj⟩ := hp.value
  refine isLittleO_iff.mpr fun ε he => ?_
  filter_upwards [h.tiny ht hg hs hc hj hg' hz N he,hv,h.place,h.target,h.reach,ht.accurate] with x h₁ h₂ h₃ h₄ h₅ h₆
  have he := h₁.vanishing h₂
  have hh : (Q x).path y 1 0 (P.place x) = P.ord x := by rw [← h₃,(Q x).hits _ _ one_ne_zero h₆,h₄]
  rw [onPath,hh] at he
  rw [trialField,h₅.point,L.joint_trial,zero_smul,add_zero,discSize,Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  exact he
include hp hg in
omit [l.NeBot] in
theorem solve_residual {N : ℕ}
    (hr : (fun x => L.trialField bg w F (P.point x) 0) =o[m] (P.discSize N))
    (hq : Tendsto (L.trialSweep bg w P.point) (discs m (P.discSize N)) W₀) :
    ∃ s,P.Solves y bg w F s N W₀ := by
  have ha : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → AnalyticAt ℂ (bg j) u := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : L.dep j
    · exact (hg j hj).eventually_analyticAt.mono fun _ h _ => h
    exact .of_forall fun _ h => (hj h).elim
  have hd : ∀ᶠ p in discs m (P.discSize N),HasDerivAt (L.trialField bg w F (P.point p.1))
      (L.forced bg (0,w) F (L.trialSweep bg w P.point p)) p.2 := by
    filter_upwards [hq.eventually hp.analytic,(hp.ordinary.comp hq).eventually ha] with p ha ht
    exact L.trial_deriv bg w ht ha
  have ht := discs.trial (H := fun x => L.trialField bg w F (P.point x)) hp.unit hd (hp.speed.comp hq)
  have hu := hr.const_mul_left (2*c⁻¹)
  have hd {ε : ℝ} (he : 0 < ε) : ∀ᶠ x in m,2*‖c⁻¹*L.trialField bg w F (P.point x) 0‖ ≤ ε*‖P.discSize N x‖ := by
    filter_upwards [hu.bound he] with x hx
    rw [mul_assoc,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at hx
    exact hx
  have he : ∀ᶠ x in m,2*‖c⁻¹*L.trialField bg w F (P.point x) 0‖ ≤ P.discSize N x :=
    (hd one_pos).mono fun _ h => by simpa [discSize] using h
  obtain ⟨s,hs⟩ := discs.solve ht he
  refine ⟨s,isLittleO_iff.mpr fun ε he => ?_,hq.comp (discs.select (hs.mono fun _ h => h.2.1)),hs.mono fun _ h => h.2⟩
  exact (hs.and (hd he)).mono fun _ h => h.1.1.trans h.2
include hg hs in
theorem solve_buffered (hp : L.PivotProfile y bg w F c) {Q : β → Gaussian.Request ι (d+2)} (hd : 0 < d)
    (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    {ε : ℝ} (he : 0 < ε)
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B (Fin.last n) (1+ε))
    (hv : P.Vanishes Q y bg F (d+3)) : ∃ s,P.Solves y bg w F s (d+3) := by
  have hu := (h.drop (by omega)).drop hd
  have hm := hc.mono fun _ h => (show _ ∈ L.targetCore _ _ B _ 1 from
    ⟨h.1,(le_add_of_nonneg_right he.le).trans h.2⟩)
  refine solve_residual hg hp (h.residual ht hg hs hp hm hv) (hu.trial_buffer ht.drop.drop hg hs w (R := 1) ?_ he hc)
  filter_upwards [hu.place] with x hx
  rw [one_mul,hx];exact le_rfl
end TargetFamily
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileSolve
section -- module Hilbert16.Flags.RealBackground
noncomputable section
open Function Set Filter Topology Metric
open scoped ComplexConjugate
namespace Hilbert16.Flags.Complexify
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
lemma reflection_line {w : ComplexSpace E} {t : ℂ} : line E w (conj t) = conj ∘ line E w t := by
  ext i
  simp [line,incline]
theorem reflection {y : E} {F : ComplexSpace E → ℂ}
    (hf : AnalyticAt ℂ F (incline E y)) (he : ∀ᶠ a in 𝓝 y,F (incline E a) = conj (F (incline E a))) :
    ∀ᶠ w in 𝓝 (incline E y),F (conj ∘ w) = conj (F w) := by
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
  have ha : AnalyticOnNhd ℂ g (ball 0 2) := fun _ hu =>
    (hw _ (ball_subset_closedBall hu)).comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
  let P := fun t : ℝ => project E Complex.reCLM w + t • project E Complex.imCLM w
  have hh : Tendsto P (𝓝 0) (𝓝 (project E Complex.reCLM w)) := by
    have hp : Continuous P := continuous_const.add (continuous_id.smul continuous_const)
    simpa [P] using hp.tendsto 0
  let f := conj ∘ g ∘ conj
  have hd : DifferentiableOn ℂ f (ball 0 2) := by
    intro t ht
    have hq : conj t ∈ ball 0 2 := by simpa using ht
    have hs := (ha _ hq).differentiableAt.conj_conj
    rw [Complex.conj_conj] at hs
    exact hs.differentiableWithinAt
  have hb : AnalyticOnNhd ℂ f (ball 0 2) := fun _ h => hd.analyticAt (isOpen_ball.mem_nhds h)
  have hz : ∀ᶠ t : ℝ in 𝓝 0, g t = f t := by
    filter_upwards [hh.eventually ht] with t ht
    simp only [f,g,comp_apply,Complex.conj_ofReal,line_real]
    exact ht
  have hi : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.Eventually.mono self_mem_nhdsWithin (fun _ ht => Complex.ofReal_ne_zero.mpr ht)⟩
  have hv : ∃ᶠ t in 𝓝[≠] (0:ℂ), g t = f t := hi.frequently ((hz.filter_mono nhdsWithin_le_nhds).frequently)
  have he := ha.eqOn_of_preconnected_of_frequently_eq hb (convex_ball _ _).isPreconnected
    (mem_ball_self (by norm_num)) hv (show conj Complex.I ∈ ball 0 2 by simp)
  simp only [g,f,comp_apply,Complex.conj_conj,reflection_line,line_I] at he
  exact he
end Hilbert16.Flags.Complexify
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
theorem Linked.symmetric (h : G.Linked bg) :
    ∀ᶠ w in 𝓝 (incline B.Y B.b),∀ i,D.M.dep i → bg i (conj ∘ w) = conj (bg i w) := by
  refine eventually_all.mpr fun i => ?_
  by_cases hi : D.M.dep i
  · have hs : ∀ᶠ y in 𝓝 B.b,bg i (incline B.Y y) = conj (bg i (incline B.Y y)) := by
      filter_upwards [Box.ordinary_near (h.agrees.filter_mono B.ranges_le_nearby)] with y hy
      obtain ⟨_,he⟩ := ((B.hx.prodMk (tendsto_const_nhds (x := y))).eventually hy).exists
      have he := he i hi
      simp only [he,Complex.conj_ofReal]
    exact (reflection (h.analytic i hi) hs).mono fun _ h _ => h
  exact .of_forall fun _ hj => (hi hj).elim
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.RealBackground
section -- module Hilbert16.Flags.PivotTargets
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {F : Point D.n (ComplexSpace B.Y) → ℂ} {f : B.Scalar} {A : B.Axis} {u : A.rest.Scalar}
  (hs : D.M.TestTerm bg (incline B.Y B.b) F)
  (he : F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ f) (hr : A.RootGraph f u)
include h hs he hr
theorem Linked.complex_pivot :
    ∃ c : ℝ,D.M.PivotProfile (realCoords B.Y B.b) bg (incline B.Y A.dir) F c := by
  obtain ⟨ht,c,hc,hu⟩ := h.pivot_limit hs he hr
  obtain ⟨g,hg,hv,hp⟩ := h.signed_jets hs.signed he (Box.bounded_of_limit hr.base)
  have : B.nearby.NeBot := (B.hits.mono_right B.ranges_le_nearby).neBot
  have : (D.M.interiorFilter bg (incline B.Y B.b)).NeBot := h.probe.interior.neBot
  exact ⟨c,⟨g,hg,tendsto_nhds_unique hv ht,hp⟩,hs.signed.analytic,Complex.ofReal_ne_zero.mpr hc,hu,inf_le_right,D.M.interiorFilter_snd _ _⟩
theorem Linked.solve_buffered {β : Type} {m : Filter β} {b C ε : ℝ} {d : ℕ}
    {Q : β → Gaussian.Request (Fin (Module.finrank ℝ B.Y)) (d+2)}
    {P : D.M.TargetFamily m b (Y := ComplexSpace B.Y)} (hd : 0 < d)
    (hp : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q (realCoords B.Y B.b) C m) (hε : 0 < ε)
    (hc : ∀ᶠ x in m,P.place x ∈ D.M.targetCore (P.anchor x) (P.background x) b (Fin.last D.n) (1+ε))
    (hv : P.Vanishes Q (realCoords B.Y B.b) bg F (d+3)) :
    ∃ s,P.Solves (realCoords B.Y B.b) bg (incline B.Y A.dir) F s (d+3) := by
  obtain ⟨c,hc'⟩ := h.complex_pivot hs he hr
  exact TargetFamily.solve_buffered h.analytic h.symmetric hc' hd hp ht hε hc hv
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.PivotTargets
section -- module Hilbert16.Flags.ArcRequest
noncomputable section
open Function Filter Set Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Gaussian.Request
open Complexify
variable {ι : Type} [Fintype ι] {d : ℕ} (Q : Request ι d) (y : ι → ℝ)
lemma complexJet (k : ℕ) : iteratedDeriv k (Q.path y 1 0) = Q.path y 1 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun z => (Q.deriv y 1 k z).deriv
omit [Fintype ι] in
lemma real_taylor (hz : Q.place.im = 0) : Q.taylor = lift Q.center := by
  funext i
  simp [taylor,TrialSegment.divided,hz,Complexify.lift]
end Hilbert16.Flags.Gaussian.Request
namespace Hilbert16.Flags.Layout
open Complexify Transfer DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  (L : Layout f l n) {B C : ℝ} {a : β → α}
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ) (Q : β → Gaussian.Request ι d)
  (ha : Tendsto a m l) (hb : ∀ᶠ x in m,-B ≤ (Q x).place.re)
public def requestFamily : L.TargetFamily m B (Y := ι → ℂ) :=
  ⟨a,fun x => (Q x).place,.inl ha,hb,fun x i => bg i ∘ (Q x).path y 1 0,fun x => (Q x).target⟩
variable {L bg y Q}
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (ht : Gaussian.Request.Receding Q y C m) (hd : 0 < d)
include hg ht hd
theorem request_jets : (L.requestFamily bg y Q ha hb).TargetJets bg Q := by
  have hp := (analytic_lift y).continuousAt.tendsto.comp ht.value
  have hA : ∀ᶠ x in m,∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift (Q x).center) := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : L.dep i
    · exact (hp.eventually (hg _ hi).eventually_analyticAt).mono fun _ h _ => h
    exact .of_forall fun _ hj => (hi hj).elim
  refine ⟨hd,.of_forall fun _ => rfl,.of_forall fun _ => rfl,?_⟩
  filter_upwards [ht.accurate,hA] with x hx hA
  refine ⟨fun i _ => congrArg (bg i) ((Q x).hits y 1 one_ne_zero hx).symm,
    fun i _ => congrArg (bg i) ((Q x).first y 1).symm,fun i hi => ?_⟩
  have he := (hA _ hi).differentiableAt.hasFDerivAt
  rw [← (Q x).first y 1] at he
  have ht := (he.comp_hasDerivAt _ ((Q x).speed y 1 one_ne_zero hd)).comp_ofReal
  rw [(Q x).first] at ht
  exact ht
variable [l.NeBot] (hr : ∀ᶠ x in m,(Q x).place.im = 0)
include ha hb hs hr
lemma request_core : ∀ᶠ x in m,(Q x).place ∈
    L.targetCore (a x) ((L.requestFamily bg y Q ha hb).background x) B (Fin.last n) 1 :=
  (request_jets ha hb hg ht hd).narrow ht hg hs (hr.mono fun _ h => by simp [requestFamily,h])
theorem request_interior :
    Tendsto (fun x => L.jointPoint bg (a x) ((Q x).place,(Q x).target)) m (L.interiorFilter bg (lift y)) := by
  rcases m.eq_or_neBot with hm|hm
  · simp [hm]
  have hp := request_jets ha hb hg ht hd
  exact (hp.interior ht hg hs (request_core ha hb hg hs ht hd hr)).congr' (hp.reach.mono fun _ h => h.point)
theorem request_tiny {F : Point n (ι → ℂ) → ℂ} {v : ι → ℂ} {c : ℂ}
    {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg v F c W₀) (k : ℕ) :
    Tendsto (fun x => iteratedDeriv k (L.onPath bg F (a x) ((Q x).path y 1 0)) ((Q x).place.re:ℂ)) m (𝓝 0) := by
  obtain ⟨g,hh,hg',hj⟩ := hp.value
  have ht' (ε : ℝ) (he : 0 < ε) := (request_jets ha hb hg ht hd).tiny ht hg hs
    (request_core ha hb hg hs ht hd hr) hj hh hg' k he
  let s := fun x => iteratedDeriv k (L.onPath bg F (a x) ((Q x).path y 1 0)) ((Q x).place.re:ℂ)
  have he : Tendsto (fun x => s x/(k.factorial:ℂ)) m (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [ht' _ (half_pos he)] with x hx
    rw [dist_zero_right]
    exact (hx.coeff k le_rfl).trans_lt (half_lt_self he)
  have hf : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  simpa only [zero_mul,div_mul_cancel₀ _ hf] using he.mul_const (k.factorial:ℂ)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ArcRequest
section -- module Hilbert16.Flags.ArcCenters
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) {B : ℝ} {y : ι → ℝ} (bg : Fin (n+1) → (ι → ℂ) → ℂ)
  {F : Point n (ι → ℂ) → ℂ} {w : ι → ℂ} {c : ℂ}
public structure ArcCenters (L : Layout f l n) (m : Filter β) (B : ℝ) (y : ι → ℝ) where
  a : β → α
  far : Tendsto a m l
  u : β → ℝ
  lower : ∀ᶠ x in m,-B ≤ u x
  val : β → ι → ℝ
  near : Tendsto val m (𝓝 y)
namespace ArcCenters
variable {L} (P : L.ArcCenters m B y) (q : ℕ → β → ι → ℝ) (d : ℕ)
public def base (x : β) : ℂ × (ι → ℂ) := (P.u x,lift (P.val x))
public def center (x : β) := L.jointPoint bg (P.a x) (P.base x)
public def field (F : Point n (ι → ℂ) → ℂ) (x : β) := F ∘ L.jointPoint bg (P.a x)
public def sample (x : β) : Gaussian.Request ι d :=
  ⟨P.u x,lift (P.val x),P.val x,fun j => q (j.val+1) x⟩
lemma receding (hq : ∀ j,0 < j → Tendsto (q j) m (𝓝 0)) :
    Gaussian.Request.Receding (P.sample q d) y 0 m := by
  refine ⟨P.near,tendsto_pi_nhds.mpr (fun j => hq _ (by omega)),tendsto_const_nhds,.of_forall fun x => ?_⟩
  rw [Gaussian.Request.close,(P.sample q d x).real_taylor rfl]
  simp [sample]
lemma iterated_sample (x : β) (k : ℕ) (hk : 0 < k) (hd : k ≤ d) :
    iteratedDeriv k ((P.sample q d x).path y 1 0) (P.u x:ℂ) = lift (q k x) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Gaussian.Request.complexJet]
  exact (P.sample q d x).jet y 1 one_ne_zero ⟨j,hd⟩
variable {bg} [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
include hg hs
theorem interior : Tendsto (P.center bg) m (L.interiorFilter bg (lift y)) := by
  let Q := P.sample (fun _ _ => 0) 1
  have ht := P.receding (fun _ _ => 0) 1 (fun _ _ => tendsto_const_nhds)
  exact request_interior (Q := Q) P.far P.lower hg hs ht Nat.one_pos (.of_forall fun _ => rfl)
omit [l.NeBot] hg hs [Fintype ι] in
lemma origin : Tendsto (P.center bg) m (L.originFilter y bg) := by
  intro S hS
  have h := eventually_iSup.mp hS B
  exact ((P.far.prodMk P.near).prodMk (tendsto_principal.mpr P.lower)).eventually h
lemma test {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀) : Tendsto (P.center bg) m W₀ :=
  (le_inf P.origin (P.interior hg hs)).trans hp.cover
theorem negligible (hd : 0 < d) (hq : ∀ j,0 < j → Tendsto (q j) m (𝓝 0))
    {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀) (k : ℕ) :
    Tendsto (fun x => iteratedDeriv k (L.onPath bg F (P.a x) ((P.sample q d x).path y 1 0)) (P.u x:ℂ)) m (𝓝 0) :=
  request_tiny (Q := P.sample q d) P.far P.lower hg hs (P.receding q d hq) hd (.of_forall fun _ => rfl) hp k
theorem regular {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀) :
    ∀ᶠ x in m,AnalyticAt ℂ (P.field bg F x) (P.base x) ∧
      fderiv ℂ (P.field bg F x) (P.base x) (0,w) = L.forced bg (0,w) F (P.center bg x) := by
  have hb : L.Holo B 0 (fun _ _ => 0) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  have ha : ∀ᶠ x in m,∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift (P.val x)) := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : L.dep i
    · exact (((analytic_lift y).continuousAt.tendsto.comp P.near).eventually (hg _ hi).eventually_analyticAt).mono fun _ h _ => h
    exact .of_forall fun _ hj => (hi hj).elim
  filter_upwards [ha,(P.test hg hs hp).eventually hp.analytic,P.lower,P.far.eventually (L.holomorphic_strip B 0 0 (Fin.last n))]
    with x ha hf hu hd
  have hh : AnalyticAt ℂ (P.field bg F x) (P.base x) := hf.comp_of_eq (L.jointPoint_analytic bg (b := fun _ _ => 0) ha (fun j _ => by
    simpa only [point_zero] using (hd _ hb _ hu 0 (by simp)).2.2 _ (Fin.le_last j))) rfl
  refine ⟨hh,?_⟩
  let S := fun t : ℂ => ((P.u x:ℂ),lift (P.val x)+t • w)
  have hS : S 0 = P.base x := by simp [S,base]
  have hD : HasDerivAt S (0,w) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0:ℂ) (P.u x:ℂ)).prodMk (((hasDerivAt_id' (0:ℂ)).smul_const w).const_add (lift (P.val x)))
  have he : P.field bg F x ∘ S = L.trialField bg w F (P.center bg x) :=
    funext fun t => congrArg F (L.joint_trial bg w _ _ _ t).symm
  have hw : L.trialPoint bg w (P.center bg x) 0 = P.center bg x := by rw [center,base,L.joint_trial,zero_smul,add_zero]
  have hu := hh.differentiableAt.hasFDerivAt
  rw [← hS] at hu
  have hv := hu.comp_hasDerivAt _ hD
  rw [hS,he] at hv
  have ht := L.trial_deriv bg w (F := F) (w := P.center bg x) (t := 0) (by rw [hw];exact ha) (by rw [hw];exact hf)
  rw [hw] at ht
  exact hv.unique ht
end ArcCenters
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ArcCenters
section -- module Hilbert16.Flags.PivotArcs
noncomputable section
open Function Filter Set Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℂ) (F : Point n (ι → ℂ) → ℂ)
public structure RootArc where
  path : β → ℂ → ι → ℂ
  jets : ℕ → β → ι → ℝ
  ordinary : ℕ → β → ι → ℝ
  solved : ℕ → β → ℂ
  regular : ∀ᶠ x in m,AnalyticAt ℂ (path x) (P.u x:ℂ)
  value : ∀ᶠ x in m,path x (P.u x:ℂ) = lift (P.val x)
  equation : ∀ᶠ x in m,L.onPath bg F (P.a x) (path x) =ᶠ[𝓝 (P.u x:ℂ)] 0
  deriv : ∀ j,0 < j → ∀ᶠ x in m,iteratedDeriv j (path x) (P.u x:ℂ) = lift (jets j x)
  split : ∀ j,0 < j → ∀ᶠ x in m,lift (jets j x) = lift (ordinary j x)+solved j x • w
  slow : ∀ j,0 < j → Tendsto (ordinary j) m (𝓝 0)
variable {P bg w F} {c : ℂ} [l.NeBot] (R : P.RootArc bg w F)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀)
include hg hs hp
theorem RootArc.limits (k : ℕ) (hk : 0 < k) :
    Tendsto (R.solved k) m (𝓝 0) ∧ Tendsto (R.jets k) m (𝓝 0) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let q := fun j => if j < k then R.jets j else R.ordinary j
    have hq (j : ℕ) (hj : 0 < j) : Tendsto (q j) m (𝓝 0) := by
      unfold q
      split
      · rename_i hu
        exact (ih _ hu hj).2
      exact R.slow _ hj
    let H := fun x => (P.sample q k x).path y 1 0
    have he := P.negligible q k hg hs hk hq hp k
    have hf := hp.speed.comp (P.test hg hs hp)
    have hv := he.neg.div hf hp.unit
    rw [neg_zero,zero_div] at hv
    have hb : ∀ᶠ x in m,∀ j < k,iteratedDeriv j (R.path x) (P.u x:ℂ) = iteratedDeriv j (H x) (P.u x:ℂ) := by
      have hh : ∀ᶠ x in m,∀ j : Fin k,iteratedDeriv j.val (R.path x) (P.u x:ℂ) = iteratedDeriv j.val (H x) (P.u x:ℂ) := by
        refine eventually_all.mpr fun j => ?_
        rcases j with ⟨j,hj⟩
        by_cases hu : j=0
        · subst j
          filter_upwards [R.value] with x hx
          simp only [iteratedDeriv_zero,hx]
          exact ((P.sample q k x).first y 1).symm
        filter_upwards [R.deriv j (by omega)] with x hx
        rw [hx,show H x = (P.sample q k x).path y 1 0 from rfl,P.iterated_sample _ _ _ _ (by omega) hj.le]
        simp [q,hj]
      exact hh.mono fun _ hh j hj => hh ⟨j,hj⟩
    have hroot : Tendsto (R.solved k) m (𝓝 0) := by
      refine hv.congr' ?_
      filter_upwards [P.regular hg hs hp,R.regular,R.equation,R.deriv k hk,R.split k hk,hb,
        hf.eventually_ne hp.unit] with x hr ha he hj hs hb hn
      have hc : (↑(P.u x),H x (P.u x:ℂ)) = P.base x := Prod.ext rfl ((P.sample q k x).first y 1)
      have ht := arc_contact ha ((P.sample q k x).analytic y 1 0 _) (hc.symm ▸ hr.1) hk hb
      change iteratedDeriv k (L.onPath bg F (P.a x) (R.path x)) _ -
        iteratedDeriv k (L.onPath bg F (P.a x) (H x)) _ =
        fderiv ℂ (P.field bg F x) ((P.u x:ℂ),H x _) (0,iteratedDeriv k (R.path x) _-iteratedDeriv k (H x) _) at ht
      have hq : iteratedDeriv k (H x) (P.u x:ℂ) = lift (R.ordinary k x) := by
        rw [show H x = (P.sample q k x).path y 1 0 from rfl,P.iterated_sample _ _ _ _ hk le_rfl]
        simp [q]
      have hz : iteratedDeriv k (L.onPath bg F (P.a x) (R.path x)) (P.u x:ℂ) = 0 := by
        rw [he.iteratedDeriv_eq];simp
      have hu : ((0:ℂ),R.solved k x • w) = R.solved k x • ((0:ℂ),w) := Prod.ext (by simp) rfl
      rw [hc,hj,hq,hs,add_sub_cancel_left,hu,map_smul,hr.2,hz,zero_sub] at ht
      exact (div_eq_iff hn).mpr ht
    refine ⟨hroot,?_⟩
    have he := (((analytic_lift (0:ι → ℝ)).continuousAt.tendsto.comp (R.slow k hk)).add
      (hroot.smul_const w)).congr' ((R.split k hk).mono fun _ h => h.symm)
    refine tendsto_pi_nhds.mpr fun j => ?_
    have ht := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_pi_nhds.mp he j)
    simpa only [comp_def,Complexify.lift,Pi.zero_apply,zero_smul,add_zero,Complex.ofReal_re] using ht
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.PivotArcs
section -- module Hilbert16.Flags.ArcSolution
noncomputable section
open Function Filter Set Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters.RootArc
open Complexify Transfer DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℂ} {F : Point n (ι → ℂ) → ℂ} {c : ℂ}
  (R : P.RootArc bg w F) (v : β → ℝ) (t : β → ι → ℂ)
public def request (d : ℕ) (x : β) : Gaussian.Request ι d :=
  { P.sample R.jets d x with place := Flags.point (P.u x) (v x),target := t x }
public def target (d : ℕ) : L.TargetFamily m B (Y := ι → ℂ) :=
  L.requestFamily bg y (R.request v t d) P.far (by simpa only [request,point_re] using P.lower)
lemma jet (x : β) (k : ℕ) (hk : 0 < k) (hd : k ≤ d) :
    iteratedDeriv k ((R.request v t d x).path y 1 0) (P.u x:ℂ) = lift (R.jets k x) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Gaussian.Request.complexJet]
  have hh := (R.request v t d x).jet y 1 one_ne_zero ⟨j,hd⟩
  rw [show (R.request v t d x).place.re = P.u x from point_re _ _] at hh
  exact hh
variable {v t} [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀)
include hg hs hp
theorem recedes {C : ℝ} (hv : Tendsto v m (𝓝 0)) (ht : ∀ᶠ x in m,(R.request v t d x).close C) :
    Gaussian.Request.Receding (R.request v t d) y C m := by
  refine ⟨P.near,tendsto_pi_nhds.mpr (fun j => (R.limits hg hs hp _ (by omega)).2),?_,ht⟩
  simpa only [request,point_im] using hv
theorem vanishes : (R.target v t d).Vanishes (R.request v t d) y bg F (d+1) := by
  have hv : ∀ᶠ x in m,∀ j : Fin d,iteratedDeriv (j.val+1) (R.path x) (P.u x:ℂ) = lift (R.jets (j.val+1) x) :=
    eventually_all.mpr fun j => R.deriv _ (by omega)
  filter_upwards [P.regular hg hs hp,R.regular,R.value,R.equation,hv] with x hr ha he hK hv j hj
  let Q := R.request v t d x
  let S := Q.path y 1 0
  have hq : Q.place.re = P.u x := point_re _ _
  change iteratedDeriv j (L.onPath bg F (P.a x) S) (Q.place.re:ℂ) = 0
  rw [hq]
  have ha' : S (P.u x:ℂ) = R.path x (P.u x:ℂ) := by
    rw [he,← hq]
    exact Q.first _ _
  have hi (k : ℕ) (hk : k ≤ d) : iteratedDeriv k S (P.u x:ℂ) = iteratedDeriv k (R.path x) (P.u x:ℂ) := by
    cases k with
    | zero => simpa using ha'
    | succ k => exact (R.jet _ _ _ _ (by omega) hk).trans (hv ⟨k,hk⟩).symm
  have hk : iteratedDeriv j (L.onPath bg F (P.a x) (R.path x)) (P.u x:ℂ) = 0 := by
    rw [hK.iteratedDeriv_eq];simp
  rw [← hk]
  by_cases hj' : j=0
  · simp only [hj',iteratedDeriv_zero,onPath,ha']
  have hc : AnalyticAt ℂ (P.field bg F x) ((P.u x:ℂ),R.path x (P.u x:ℂ)) := by rw [he];exact hr.1
  have ht := arc_contact (Q.analytic y 1 0 _) ha hc (Nat.pos_of_ne_zero hj') (fun k hk => hi _ (by omega))
  rw [hi j (by omega),sub_self,Prod.mk_zero_zero,map_zero,sub_eq_zero] at ht
  exact ht
omit hp in
theorem buffered (hp : L.PivotProfile y bg w F c) (hd : 0 < d) {C ε : ℝ} (hv : Tendsto v m (𝓝 0)) (ht : ∀ᶠ x in m,(R.request v t (d+2) x).close C)
    (he : 0 < ε) (hc : ∀ᶠ x in m,Flags.point (P.u x) (v x) ∈
      L.targetCore (P.a x) ((R.target v t (d+2)).background x) B (Fin.last n) (1+ε)) :
    ∃ s,(R.target v t (d+2)).Solves y bg w F s (d+3) := by
  have hr := R.recedes hg hs hp hv ht
  have hq : (R.target v t (d+2)).TargetJets bg (R.request v t (d+2)) := request_jets P.far _ hg hr (by omega)
  exact TargetFamily.solve_buffered hg hs hp hd hq hr he hc (R.vanishes hg hs hp)
end Hilbert16.Flags.Layout.ArcCenters.RootArc
end
end -- module Hilbert16.Flags.ArcSolution
section -- module Hilbert16.Flags.SimpleArc
noncomputable section
open Function Set Filter Topology Complex Metric
namespace Hilbert16.Flags.Complexify
variable {f : ℂ → ℂ} {u : ℝ}
theorem real_jet (ha : AnalyticAt ℂ f u) (hr : ∀ᶠ s : ℝ in 𝓝 u,(f s).im = 0) (j : ℕ) :
    (iteratedDeriv j f (u:ℂ)).im = 0 := by
  have hd : ContDiffAt ℝ j (f ∘ ofReal) u :=
    ((ha.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt _)).contDiffAt
  have hh : iteratedDeriv j (imCLM ∘ (f ∘ ofReal)) u = (iteratedDeriv j (f ∘ ofReal) u).im := by
    rw [iteratedDeriv_eq_iteratedFDeriv,imCLM.iteratedFDeriv_comp_left hd le_rfl]
    rfl
  have hs (s : ℝ) : HasDerivAt ofReal 1 s := ofRealCLM.hasDerivAt
  rw [iteratedDeriv_line hs ha,one_pow,one_mul] at hh
  change imCLM ∘ (f ∘ ofReal) =ᶠ[𝓝 u] 0 at hr
  rw [← hh,hr.iteratedDeriv_eq];simp
lemma recover {z : ℂ} (h : z.im = 0) : (z.re:ℂ) = z :=
  Complex.ext rfl h.symm
variable {H : ℂ × ℂ → ℂ}
theorem simple_arc (ha : AnalyticAt ℂ H ((u:ℂ),0)) (hz : H (u,0) = 0)
    (hd : deriv (fun t => H (u,t)) 0 ≠ 0)
    (hr : ∀ᶠ x : ℝ × ℝ in 𝓝 (u,0),(H (x.1,x.2)).im = 0) :
    ∃ g : ℂ → ℂ,g u = 0 ∧ AnalyticAt ℂ g u ∧ (∀ᶠ s in 𝓝 (u:ℂ),H (s,g s) = 0) ∧
      ∀ᶠ s : ℝ in 𝓝 u,(g s).im = 0 := by
  obtain ⟨r,hr',g,h₀,hg,hu⟩ := Transfer.RootContour.simple_implicit ha hz hd one_pos
  let F := fun x : ℝ × ℝ => (H (x.1,x.2)).re
  have hf : AnalyticAt ℝ F (u,0) := (reCLM.analyticAt _).comp
    ((ha.restrictScalars (𝕜 := ℝ)).comp_of_eq
      (((ofRealCLM.analyticAt _).comp analyticAt_fst).prod ((ofRealCLM.analyticAt _).comp analyticAt_snd)) rfl)
  have hv : AnalyticAt ℂ (fun t => H (u,t)) 0 := ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hr'' := ((tendsto_const_nhds (x := u)).prodMk_nhds tendsto_id).eventually hr
  have ht := real_jet (u := 0) hv hr'' 1
  simp only [ofReal_zero,iteratedDeriv_one] at ht
  have he : deriv (fun t => F (u,t)) 0 ≠ 0 := by
    have hh := hv.differentiableAt.hasDerivAt.real_of_complex (z := 0)
    intro he
    apply hd
    rw [← recover ht]
    exact Complex.ofReal_eq_zero.mpr (hh.deriv.symm.trans he)
  have hi : (fderiv ℝ F (u,0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [← (hf.differentiableAt.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right u (0:ℝ))).fderiv]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ he), by
      ext
      change (1:ℝ)*deriv (fun t => F (u,t)) 0 = _
      rw [one_mul];rfl⟩
  have hc : ContDiffAt ℝ ⊤ F (u,0) := hf.contDiffAt
  let v := hc.implicitFunction top_ne_bot hi
  have hq : v u = 0 := hc.implicitFunction_apply_self top_ne_bot hi
  have hv : Tendsto v (𝓝 u) (𝓝 0) := hq ▸ (hc.contDiffAt_implicitFunction top_ne_bot hi).continuousAt.tendsto
  have hj := continuous_ofReal.continuousAt.tendsto.comp hv
  refine ⟨g,h₀,hg,hu.mono fun _ h => h.zero,?_⟩
  filter_upwards [continuous_ofReal.continuousAt.tendsto.eventually hu,(tendsto_id.prodMk_nhds hv).eventually hr,
    hc.eventually_apply_implicitFunction top_ne_bot hi,hj.eventually (ball_mem_nhds _ hr'.1)] with s hu hr he hm
  have hh : H (s,v s) = 0 := Complex.ext (he.trans (congrArg re hz)) hr
  rw [← hu.unique _ (ball_subset_closedBall hm) hh]
  rfl
end Hilbert16.Flags.Complexify
end
end -- module Hilbert16.Flags.SimpleArc
section -- module Hilbert16.Flags.ActualArc
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Complexify
variable {ι : Type} [Fintype ι] {φ : ℂ → ι → ℂ} {u : ℝ}
public def retract (z : ι → ℂ) : ι → ℝ := fun i => (z i).re
omit [Fintype ι] in
lemma retract_lift (x : ι → ℝ) : retract (lift x) = x := rfl
omit [Fintype ι] in
lemma lift_move (p w : ι → ℝ) (s : ℝ) : lift (p+s • w) = lift p + (s:ℂ) • lift w := by
  ext i
  simp [lift]
lemma coordinate_jet (ha : AnalyticAt ℂ φ u) (j : ℕ) (i : ι) :
    iteratedDeriv j (fun z => φ z i) (u:ℂ) = iteratedDeriv j φ (u:ℂ) i := by
  let e : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  change iteratedDeriv j (e ∘ φ) _ = _
  rw [iteratedDeriv_eq_iteratedFDeriv,e.iteratedFDeriv_comp_left ha.contDiffAt le_rfl]
  rfl
lemma living_jet (ha : AnalyticAt ℂ φ u) (hr : ∀ᶠ t : ℝ in 𝓝 u,lift (retract (φ t)) = φ t) (j : ℕ) :
    lift (retract (iteratedDeriv j φ (u:ℂ))) = iteratedDeriv j φ (u:ℂ) := by
  funext i
  apply recover
  rw [← coordinate_jet ha j i]
  exact real_jet (((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt _).comp ha)
    (hr.mono fun _ he => (congrArg (fun w => (w i).im) he).symm) j
public def prolong (φ : ℂ → ι → ℂ) (w : ι → ℂ) (g : ℂ → ℂ) (z : ℂ) := φ z + g z • w
lemma prolong_jet {g : ℂ → ℂ} (ha : AnalyticAt ℂ φ u) (hg : AnalyticAt ℂ g u) (w : ι → ℂ) (j : ℕ) :
    iteratedDeriv j (prolong φ w g) (u:ℂ) = iteratedDeriv j φ (u:ℂ) + iteratedDeriv j g (u:ℂ) • w := by
  have hp : AnalyticAt ℂ (prolong φ w g) u := ha.add (hg.smul analyticAt_const)
  funext i
  rw [← coordinate_jet hp j i,Pi.add_apply,Pi.smul_apply,← coordinate_jet ha j i]
  have hφ : AnalyticAt ℂ (fun z => φ z i) u := ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt _).comp ha
  have hw : AnalyticAt ℂ (fun z => g z*w i) u := hg.mul analyticAt_const
  change iteratedDeriv j ((fun z => φ z i)+(fun z => g z*w i)) (u:ℂ) = _
  rw [iteratedDeriv_add hφ.contDiffAt hw.contDiffAt,iteratedDeriv_mul_const_field]
  rfl
lemma prolong_root {w p : ι → ℝ} {H : ℂ × (ι → ℂ) → ℂ}
    (ha : AnalyticAt ℂ φ u) (hr : ∀ᶠ t : ℝ in 𝓝 u,lift (retract (φ t)) = φ t) (hv : φ u = lift p)
    (hf : AnalyticAt ℂ H ((u:ℂ),lift p)) (hz : H (u,lift p) = 0)
    (hs : ∀ᶠ z : ℝ × (ι → ℝ) in 𝓝 (u,p),(H (z.1,lift z.2)).im = 0)
    (hd : fderiv ℂ H (u,lift p) (0,lift w) ≠ 0) :
    ∃ g : ℂ → ℂ,AnalyticAt ℂ g u ∧ g u = 0 ∧ (∀ᶠ s : ℝ in 𝓝 u,(g s).im = 0) ∧
      ∀ᶠ z in 𝓝 (u:ℂ),H (z,prolong φ (lift w) g z) = 0 := by
  let J := fun x : ℂ × ℂ => (x.1,φ x.1+x.2 • lift w)
  have h₀ : J (u,0) = ((u:ℂ),lift p) := by simp [J,hv]
  have hj : AnalyticAt ℂ J ((u:ℂ),0) :=
    analyticAt_fst.prod ((ha.comp_of_eq analyticAt_fst rfl).add (analyticAt_snd.smul analyticAt_const))
  have hp : AnalyticAt ℂ (H ∘ J) ((u:ℂ),0) := hf.comp_of_eq hj h₀
  have he : HasDerivAt (fun z : ℂ => J (u,z)) (0,lift w) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0:ℂ) (u:ℂ)).prodMk (((hasDerivAt_id' (0:ℂ)).smul_const (lift w)).const_add (φ u))
  have ht := hf.differentiableAt.hasFDerivAt
  rw [← h₀] at ht
  have hk := (ht.comp_hasDerivAt 0 he).deriv
  rw [h₀] at hk
  have hm : Tendsto (fun t : ℝ => retract (φ t)) (𝓝 u) (𝓝 p) := by
    have hc : Continuous (retract (ι := ι)) := by unfold retract;fun_prop
    have hh := (hc.continuousAt.tendsto.comp ha.continuousAt.tendsto).comp continuous_ofReal.continuousAt.tendsto
    rw [hv,retract_lift] at hh
    exact hh
  have hn : Tendsto (fun z : ℝ × ℝ => (z.1,retract (φ z.1)+z.2 • w)) (𝓝 (u,0)) (𝓝 (u,p)) := by
    have hj := (continuous_fst.tendsto (u,(0:ℝ))).prodMk_nhds
      ((hm.comp (continuous_fst.tendsto (u,(0:ℝ)))).add ((continuous_snd.tendsto (u,(0:ℝ))).smul_const w))
    simpa only [zero_smul,add_zero,comp_apply] using hj
  have hR : ∀ᶠ x : ℝ × ℝ in 𝓝 (u,0),((H ∘ J) (x.1,x.2)).im = 0 := by
    filter_upwards [hn.eventually hs,continuous_fst.continuousAt.eventually hr] with x hh hx
    rw [lift_move,hx] at hh
    exact hh
  obtain ⟨g,hg,ha,he,hr⟩ := simple_arc hp (by rw [comp_apply,h₀,hz]) (hk.symm ▸ hd) hR
  exact ⟨g,ha,hg,hr,he⟩
end Hilbert16.Flags.Complexify
end
end -- module Hilbert16.Flags.ActualArc
section -- module Hilbert16.Flags.DressedArc
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
public def RealField := ∀ᶠ x in m,∀ᶠ z : ℝ × (ι → ℝ) in 𝓝 (P.u x,P.val x),
  (P.field bg F x (z.1,lift z.2)).im = 0
public structure Data : Prop where
  analytic : ∀ᶠ x in m,AnalyticAt ℂ (φ x) (P.u x)
  real : ∀ᶠ x in m,∀ᶠ z : ℝ in 𝓝 (P.u x),lift (retract (φ x z)) = φ x z
  center : ∀ᶠ x in m,φ x (P.u x) = lift (P.val x)
  negligible : ∀ k,0 < k → Tendsto (fun x => iteratedDeriv k (φ x) (P.u x:ℂ)) m (𝓝 0)
public def Corrects (g : β → ℂ → ℂ) := ∀ᶠ x in m,AnalyticAt ℂ (g x) (P.u x) ∧ g x (P.u x) = 0 ∧
  (∀ᶠ z : ℝ in 𝓝 (P.u x),(g x z).im = 0) ∧
  ∀ᶠ z in 𝓝 (P.u x:ℂ),P.field bg F x (z,prolong (φ x) (lift w) (g x) z) = 0
variable {P bg w F φ} {g : β → ℂ → ℂ} {c : ℂ}
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg (lift w) F c W₀)
  (ha : P.Data φ)
include hg hs hp ha in
theorem Data.correct [l.NeBot] (hz : ∀ᶠ x in m,F (P.center bg x) = 0) (hr : P.RealField bg F) :
    ∃ g,P.Corrects bg w F φ g := by
  let Q := fun x (g : ℂ → ℂ) => AnalyticAt ℂ g (P.u x) ∧ g (P.u x) = 0 ∧
    (∀ᶠ z : ℝ in 𝓝 (P.u x),(g z).im = 0) ∧
    ∀ᶠ z in 𝓝 (P.u x:ℂ),P.field bg F x (z,prolong (φ x) (lift w) g z) = 0
  have hu := (hp.speed.comp (P.test hg hs hp)).eventually_ne hp.unit
  have ht : ∀ᶠ x in m,∃ g,Q x g := by
    filter_upwards [ha.analytic,ha.real,ha.center,hz,hr,hu,P.regular hg hs hp] with x ha hr hc hz hf hu hp
    exact prolong_root ha hr hc hp.1 hz hf (hp.2.symm ▸ hu)
  exact ⟨fun x => Classical.epsilon (Q x),ht.mono fun _ h => Classical.epsilon_spec h⟩
public def Corrects.arc (h : P.Corrects bg w F φ g) (ha : P.Data φ) : P.RootArc bg (lift w) F where
  path x := prolong (φ x) (lift w) (g x)
  jets j x := retract (iteratedDeriv j (φ x) (P.u x:ℂ)) + (iteratedDeriv j (g x) (P.u x:ℂ)).re • w
  ordinary j x := retract (iteratedDeriv j (φ x) (P.u x:ℂ))
  solved j x := iteratedDeriv j (g x) (P.u x:ℂ)
  regular := (ha.analytic.and h).mono fun _ ht => ht.1.add (ht.2.1.smul analyticAt_const)
  value := by
    filter_upwards [ha.center,h] with x ht hu
    simp only [prolong,ht,hu.2.1,zero_smul,add_zero]
  equation := h.mono fun _ h => h.2.2.2
  deriv j _ := by
    filter_upwards [ha.analytic,ha.real,h] with x ht hr hu
    rw [prolong_jet ht hu.1,lift_move,living_jet ht hr,recover (real_jet hu.1 hu.2.2.1 j)]
  split j _ := by
    filter_upwards [h] with x hu
    rw [lift_move,recover (real_jet hu.1 hu.2.2.1 j)]
  slow j hj := by
    have hc : Continuous (retract (ι := ι)) := by unfold retract;fun_prop
    exact hc.continuousAt.tendsto.comp (ha.negligible j hj)
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.DressedArc
section -- module Hilbert16.Flags.NearestZero
noncomputable section
open Function Filter Metric Set Topology
namespace Hilbert16.Flags
variable {E V : Type} [NormedAddCommGroup E] [Zero V]
public def nearestZero (v : E → V) : E :=
  Classical.epsilon (fun x => v x = 0 ∧ ∀ y,v y = 0 → ‖x‖ ≤ ‖y‖)
lemma nearestZero_eq {v : E → V} {x : E} {r : ℝ} (hx : ‖x‖ ≤ r) (hz : v x = 0)
    (hu : ∀ y,‖y‖ ≤ r → v y = 0 → y = x) : nearestZero v = x := by
  have hh : ∃ s,v s = 0 ∧ ∀ y,v y = 0 → ‖s‖ ≤ ‖y‖ := by
    refine ⟨x,hz,fun y hy => ?_⟩
    by_cases he : ‖y‖ ≤ r
    · rw [hu y he hy]
    exact hx.trans (le_of_not_ge he)
  have ht := Classical.epsilon_spec hh
  exact hu _ ((ht.2 x hz).trans hx) ht.1
namespace nearestZero
variable {β : Type} {m : Filter β} {H : β → ℝ → ℝ} {d : β × ℝ → ℝ} {c : ℝ}
theorem real_solve (hc : c ≠ 0) (ha : ∀ᶠ p in m ×ˢ 𝓝 0,HasDerivAt (H p.1) (d p) p.2)
    (hd : Tendsto d (m ×ˢ 𝓝 0) (𝓝 c)) (hz : Tendsto (fun x => H x 0) m (𝓝 0)) :
    Tendsto (fun x => nearestZero (H x)) m (𝓝 0) ∧
      (∀ᶠ x in m,H x (nearestZero (H x)) = 0) ∧
      ∀ᶠ p in m ×ˢ 𝓝 0,H p.1 p.2 = 0 → p.2 = nearestZero (H p.1) := by
  let A := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hu := ((hd.const_mul c⁻¹).const_sub 1).norm
  rw [inv_mul_cancel₀ hc,sub_self,norm_zero] at hu
  have hu := ha.and (hu.eventually_le_const (by norm_num : (0:ℝ)<1/2))
  obtain ⟨S,hS,T,hT,hu⟩ := mem_prod_iff.mp hu
  obtain ⟨r,hr,hT⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hT
  have hN (x) (hx : x ∈ S) : Elimination.Newton (H x) A 0 r := by
    have he (t : ℝ) (ht : t ∈ closedBall 0 r) := hu (show (x,t) ∈ S ×ˢ T from ⟨hx,hT ht⟩)
    refine ⟨hr,fun _ _ h => mul_left_cancel₀ (inv_ne_zero hc) h,fun _ ht => (he _ ht).1.differentiableAt,?_⟩
    intro t ht
    obtain ⟨h₁,h₂⟩ := he _ ht
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
    rw [h₁.hasFDerivAt.fderiv]
    change ‖z - c⁻¹*(z*d (x,t))‖ ≤ _
    rw [show z-c⁻¹*(z*d (x,t)) = (1-c⁻¹*d (x,t))*z by ring,norm_mul]
    exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg z)
  have he : Tendsto (fun x => ‖A (0-H x 0)‖) m (𝓝 0) := by
    simpa only [sub_self,map_zero,norm_zero,comp_apply] using
      (A.continuous.continuousAt.tendsto.comp (hz.const_sub 0)).norm
  have hv : ∀ᶠ x in m,‖nearestZero (H x)‖ ≤ 2*‖A (0-H x 0)‖ ∧ H x (nearestZero (H x)) = 0 ∧
      ∀ t ∈ closedBall 0 r,H x t = 0 → t = nearestZero (H x) := by
    filter_upwards [hS,he.eventually_lt_const (half_pos hr)] with x hx he
    obtain ⟨s,hs,hz,hb⟩ := (hN x hx).solve he
    have hq (t : ℝ) (ht : t ∈ closedBall 0 r) (hu : H x t = 0) :=
      (hN x hx).injOn ht (ball_subset_closedBall hs) (hu.trans hz.symm)
    rw [nearestZero_eq (r := r) (by simpa using (ball_subset_closedBall hs)) hz (fun t ht => hq t (by simpa using ht))]
    exact ⟨by simpa only [dist_zero_right] using hb,hz,hq⟩
  refine ⟨squeeze_zero_norm' (hv.mono fun _ h => h.1) ?_,hv.mono fun _ h => h.2.1,?_⟩
  · simpa only [mul_zero] using he.const_mul 2
  filter_upwards [tendsto_fst.eventually hv,tendsto_snd.eventually (closedBall_mem_nhds _ hr)] with p hv ht
  exact hv.2.2 _ ht
end nearestZero
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.NearestZero
section -- module Hilbert16.Flags.PivotLine
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
public def moved (s : β → ℝ) (ht : Tendsto s m (𝓝 0)) : L.ArcCenters m B y :=
  { P with val := fun x => P.val x + s x • w
           near := by simpa only [zero_smul,add_zero] using P.near.add (ht.smul_const w) }
public def varied : L.ArcCenters (m ×ˢ 𝓝 (0:ℝ)) B y where
  a := P.a ∘ Prod.fst
  far := P.far.comp tendsto_fst
  u := P.u ∘ Prod.fst
  lower := tendsto_fst.eventually P.lower
  val p := P.val p.1 + p.2 • w
  near := by
    have ht : Tendsto Prod.snd (m ×ˢ 𝓝 (0:ℝ)) (𝓝 0) := tendsto_snd
    simpa only [zero_smul,add_zero,comp_apply] using (P.near.comp tendsto_fst).add (ht.smul_const w)
public def transverse (x : β) (s : ℝ) := (P.field bg F x (P.u x,lift (P.val x+s • w))).re
public def move (x : β) := nearestZero (P.transverse bg w F x)
variable {bg w F} {c : ℝ} [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg (lift w) F c W₀)
include hg hs hp
theorem vanishing : Tendsto (F ∘ P.center bg) m (𝓝 0) := by
  let q := fun (_ : ℕ) (_ : β) => (0:ι → ℝ)
  have he := P.negligible q 1 hg hs Nat.one_pos (fun _ _ => tendsto_const_nhds) hp 0
  refine he.congr' (.of_forall fun x => ?_)
  have ht : (P.sample q 1 x).path y 1 0 (P.u x:ℂ) = lift (P.val x) := (P.sample q 1 x).first y 1
  rw [iteratedDeriv_zero,onPath,ht];rfl
theorem real_solve :
    Tendsto (P.move bg w F) m (𝓝 0) ∧
    (∀ᶠ x in m,P.transverse bg w F x (P.move bg w F x) = 0) ∧
    ∀ᶠ p in m ×ˢ 𝓝 0,P.transverse bg w F p.1 p.2 = 0 → p.2 = P.move bg w F p.1 := by
  let Q := P.varied w
  let d := fun p => (L.forced bg (0,lift w) F (Q.center bg p)).re
  have ht : Tendsto d (m ×ˢ 𝓝 0) (𝓝 c) := continuous_re.continuousAt.tendsto.comp (hp.speed.comp (Q.test hg hs hp))
  refine nearestZero.real_solve (ofReal_ne_zero.mp hp.unit) ?_ ht ?_
  · filter_upwards [Q.regular hg hs hp] with p hh
    let S := fun s : ℂ => ((P.u p.1:ℂ),lift (P.val p.1)+s • lift w)
    have hS : S (p.2:ℂ) = Q.base p := Prod.ext rfl (lift_move ..).symm
    have hD : HasDerivAt S (0,lift w) (p.2:ℂ) := by
      simpa only [one_smul] using (hasDerivAt_const (p.2:ℂ) (P.u p.1:ℂ)).prodMk
        (((hasDerivAt_id' (p.2:ℂ)).smul_const (lift w)).const_add (lift (P.val p.1)))
    have hv := hh.1.differentiableAt.hasFDerivAt
    rw [← hS] at hv
    have hc := hv.comp_hasDerivAt _ hD
    rw [hS,hh.2] at hc
    have he : (fun t : ℝ => ((Q.field bg F p ∘ S) t).re) = P.transverse bg w F p.1 := by
      funext t
      rw [transverse,lift_move];rfl
    rw [← he];exact hc.real_of_complex
  refine (continuous_re.continuousAt.tendsto.comp (P.vanishing hg hs hp)).congr' (.of_forall fun x => ?_)
  simp only [transverse,zero_smul,add_zero];rfl
public def solved : L.ArcCenters m B y := P.moved w (P.move bg w F) (P.real_solve hg hs hp).1
theorem solved_eq (hr : (P.solved hg hs hp).RealField bg F) :
    ∀ᶠ x in m,F ((P.solved hg hs hp).center bg x) = 0 := by
  filter_upwards [hr,(P.real_solve hg hs hp).2.1] with x hr he
  exact Complex.ext he hr.self_of_nhds
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.PivotLine
section -- module Hilbert16.Flags.RealForward
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) {B : ℝ} (y : ι → ℝ)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (F : Point n (ι → ℂ) → ℂ)
public def incoming := ∀ᶠ p in l ×ˢ 𝓝 y,∀ᶠ u : ℝ in 𝓝 0,(F (L.jointPoint bg p.1 (u,lift p.2))).im = 0
public def forwardCenters (B : ℝ) : L.ArcCenters ((l ×ˢ 𝓝 y) ×ˢ 𝓟 (Ici (-B))) B y where
  a p := p.1.1
  far := tendsto_fst.comp tendsto_fst
  u := Prod.snd
  lower := tendsto_snd.eventually (mem_principal_self _)
  val p := p.1.2
  near := tendsto_snd.comp tendsto_fst
variable {L y bg F} [l.NeBot] {c : ℂ} {w : ι → ℂ}
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀) (hi : L.incoming y bg F)
include hg hs hp hi
theorem incoming.ray (hB : 0 ≤ B) :
    ∀ᶠ p in l ×ˢ 𝓝 y,∀ u : ℝ,-B ≤ u → (F (L.jointPoint bg p.1 (u,lift p.2))).im = 0 := by
  have hu := (L.forwardCenters y B).regular hg hs hp
  obtain ⟨S,hS,V,hV,hu⟩ := mem_prod_iff.mp hu
  filter_upwards [hS,hi] with p hS hi
  let H := fun u : ℝ => (F (L.jointPoint bg p.1 (u,lift p.2))).im
  have ha : AnalyticOnNhd ℝ H (Ici (-B)) := by
    intro u hh
    have hw := (hu (show (p,u) ∈ S ×ˢ V from ⟨hS,hV hh⟩)).1
    exact (imCLM.analyticAt _).comp ((hw.restrictScalars (𝕜 := ℝ)).comp_of_eq
      ((ofRealCLM.analyticAt _).prod analyticAt_const) rfl)
  exact fun _ hu => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ici (neg_nonpos.mpr hB) hi hu
theorem ArcCenters.arrives (P : L.ArcCenters m B y) : P.RealField bg F := by
  have hh := hi.ray hg hs hp (B := |B|+1) (by positivity)
  obtain ⟨S,hS,V,hV,hh⟩ := mem_prod_iff.mp hh
  filter_upwards [P.far.eventually hS,P.near.eventually (eventually_eventually_nhds.mpr hV),P.lower] with x hs hv hl
  have he : -(|B|+1) < P.u x := by linarith [le_abs_self B]
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds he),continuous_snd.continuousAt.eventually hv]
    with z h₁ h₂
  exact hh (show (P.a x,z.2) ∈ S ×ˢ V from ⟨hs,h₂⟩) z.1 h₁.le
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.RealForward
section -- module Hilbert16.Flags.IncomingProbe
noncomputable section
open Function Set Filter Topology Complex
open scoped Classical
namespace Hilbert16.Insertion.System
open Flags Layout Complexify Transfer
variable {α : Type} (D : System α)
public def freeNumber (i : ↥D.f.free) : Fin (D.n+1) :=
  D.M.index.symm ⟨i.val,(Finset.mem_sdiff.mp i.property).1⟩
lemma freeNumber_spec (i : ↥D.f.free) : D.M.scale (D.freeNumber i) = i.val := by
  simp [Layout.scale,freeNumber]
lemma freeNumber_free (i : ↥D.f.free) : ¬ D.M.dep (D.freeNumber i) := by
  change D.M.scale (D.freeNumber i) ∉ D.f.dependent
  rw [freeNumber_spec]
  exact (Finset.mem_sdiff.mp i.property).2
lemma freeNumber_index {i : Fin (D.n+1)} (hi : ¬D.M.dep i) : D.freeNumber (D.index hi) = i := by
  exact D.M.index.symm_apply_apply i
public def axisFree (a : α) (u : ℝ) : X D.f :=
  fun i => Real.exp (D.M.realPath a (fun _ _ => 0) (D.freeNumber i) u)
lemma axisFree_eq {Y : Type} (bg : Fin (D.n+1) → Y → ℂ) (a : α) (u : ℝ) (y : Y)
    {i : Fin (D.n+1)} (hi : ¬ D.M.dep i) :
    (D.M.jointPoint bg a (u,y)).1 i = D.axisFree a u (D.index hi) := by
  simp only [axisFree,freeNumber_index,ofReal_exp,jointPoint,D.M.jointPath_free hi (fun _ _ => 0),comp_apply]
  rw [D.M.path_real u (by simp)]
lemma axisFree_origin : ∀ᶠ a in map D.x atTop,
    D.axisFree a 0 = (read D.f a).1 ∧ ContinuousAt (D.axisFree a) 0 := by
  have hb : D.M.Holo 0 0 (fun _ _ => 0) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  filter_upwards [D.M.eventually_ready,D.M.holomorphic_strip 0 0 0 (Fin.last D.n)] with a ha he
  constructor
  · funext i
    let b := fun j (_ : ℂ) => (D.M.background j a:ℂ)
    have he := (D.M.free_path_independent a (fun _ _ => 0) b 0 (D.freeNumber_free i)).trans
      (D.M.path_anchor ha (fun _ _ => rfl) _)
    change Real.exp (D.M.path a _ _ 0).re = i.val a
    rw [he,ofReal_re,show D.M.anchorLog (D.freeNumber i) a = Real.log (D.M.scale (D.freeNumber i) a) from rfl,
      Real.exp_log (ha.positive _),freeNumber_spec]
  refine continuousAt_pi.mpr fun i => ?_
  have hh := (he _ hb 0 (by simp) 0 (by simp)).2.2 _ (Fin.le_last (D.freeNumber i))
  rw [point_zero] at hh
  exact (Real.continuous_exp.continuousAt.comp (continuous_re.continuousAt.comp (hh.continuousAt.comp continuous_ofReal.continuousAt)))
end Hilbert16.Insertion.System
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B)
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
public def AdmitsAnchors := Tendsto (fun a => G.free.symm (read D.f a).1) (map D.x atTop) B.free
theorem initial_admits (h : D.Total) : (initial D h).AdmitsAnchors :=
  tendsto_map'_iff.mpr D.box.hx
lemma axisFree_joint (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ) (a : α) (u : ℝ) (y : B.Y) :
    D.M.jointPoint bg a (u,incline B.Y y) = D.M.rebuild bg (G.inputsCLM (G.free.symm (D.axisFree a u),y)) := by
  refine (D.M.joint_balanced _ _ _).unique (D.M.rebuild_balanced _ _) rfl (fun i hi => ?_)
  rw [D.axisFree_eq _ _ _ _ hi]
  simp only [Layout.rebuild,D.M.regenerated_free _ hi]
  simp only [inputsCLM,ContinuousLinearMap.prod_apply,ContinuousLinearMap.pi_apply,dif_neg hi,ContinuousLinearMap.comp_apply]
  change _ = (G.free (G.free.symm _) _ : ℂ)
  rw [G.free.apply_symm_apply]
variable {G} (h : G.Linked bg) {F : Point D.n (ComplexSpace B.Y) → ℂ} {f : B.Scalar}
include h
theorem Linked.incoming (ht : G.AdmitsAnchors) (hf : F ∘ G.testAt =ᶠ[B.nearby] ofReal ∘ f) :
    D.M.incoming (realCoords B.Y B.b) bg F := by
  let R := realCoords B.Y
  have hs : Tendsto R.symm (𝓝 (R B.b)) (𝓝 B.b) := by simpa only [R.symm_apply_apply] using R.symm.continuous.tendsto (R B.b)
  have he := (ht.prodMap hs).eventually (eventually_bind.mp ((h.test_rebuild.fun_comp F).trans hf))
  filter_upwards [he,tendsto_fst.eventually D.axisFree_origin] with p he hp
  have ha : ContinuousAt (fun u => (G.free.symm (D.axisFree p.1 u),R.symm p.2)) 0 :=
    (G.free.symm.continuous.continuousAt.comp hp.2).prodMk continuousAt_const
  have hb := ha.tendsto
  rw [hp.1] at hb
  have hi : Complexify.lift p.2 = incline B.Y (R.symm p.2) := congrArg Complexify.lift (R.apply_symm_apply p.2).symm
  filter_upwards [hb.eventually he] with u hu
  rw [hi,G.axisFree_joint]
  exact congrArg im hu
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.IncomingProbe
section -- module Hilbert16.Flags.PivotCorrection
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℝ} {F : Point n (ι → ℂ) → ℂ}
  {φ : β → ℂ → ι → ℂ} {c : ℝ}
public def translate (φ : β → ℂ → ι → ℂ) (w : ι → ℝ) (s : β → ℝ) (x : β) :=
  prolong (φ x) (lift w) (fun _ => (s x:ℂ))
theorem Data.moved (ha : P.Data φ) (w : ι → ℝ) (s : β → ℝ) (ht : Tendsto s m (𝓝 0)) :
    (P.moved w s ht).Data (translate φ w s) := by
  refine ⟨ha.analytic.mono (fun _ h => h.add analyticAt_const),?_,?_,?_⟩
  · filter_upwards [ha.real] with x hr
    filter_upwards [hr] with u hu
    unfold translate prolong
    rw [← hu,← lift_move,retract_lift]
  · filter_upwards [ha.center] with x hc
    change φ x (P.u x)+(s x:ℂ) • lift w = _
    rw [hc,← lift_move];rfl
  intro j hj
  refine (ha.negligible j hj).congr' ?_
  filter_upwards [ha.analytic] with x ha
  change _ = iteratedDeriv j (prolong (φ x) (lift w) (fun _ => (s x:ℂ))) (P.u x:ℂ)
  rw [prolong_jet ha analyticAt_const,iteratedDeriv_const,if_neg hj.ne',zero_smul,add_zero]
variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg (lift w) F c W₀) (hi : L.incoming y bg F)
include hg hs hp hi
theorem Data.branch (ha : P.Data φ) :
    ∃ g,(P.solved hg hs hp).Corrects bg w F (translate φ w (P.move bg w F)) g := by
  let Q := P.solved hg hs hp
  have hr := Q.arrives hg hs hp hi
  have hv := P.solved_eq hg hs hp hr
  have hr' : Q.Data (translate φ w (P.move bg w F)) := ha.moved _ _ (P.real_solve hg hs hp).1
  exact hr'.correct hg hs hp hv hr
end Hilbert16.Flags.Layout.ArcCenters
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {F : Point D.n (ComplexSpace B.Y) → ℂ} {f : B.Scalar} {A : B.Axis} {u : A.rest.Scalar}
  (ht : G.AdmitsAnchors) (hs : D.M.TestTerm bg (incline B.Y B.b) F)
  (he : F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ f) (hr : A.RootGraph f u)
include h ht hs he hr
theorem Linked.branch {β : Type} {m : Filter β} {b : ℝ}
    {P : D.M.ArcCenters m b (realCoords B.Y B.b)} {φ : β → ℂ → ComplexSpace B.Y} (ha : P.Data φ) :
    ∃ c : ℝ,∃ hp : D.M.PivotProfile (realCoords B.Y B.b) bg (incline B.Y A.dir) F c,
      ∃ g,(P.solved h.analytic h.symmetric hp).Corrects bg (realCoords B.Y A.dir) F
        (ArcCenters.translate φ (realCoords B.Y A.dir) (P.move bg (realCoords B.Y A.dir) F)) g := by
  obtain ⟨c,hc⟩ := h.complex_pivot hs he hr
  exact ⟨c,hc,ha.branch h.analytic h.symmetric hc (h.incoming ht he)⟩
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.PivotCorrection
section -- module Hilbert16.Flags.ArcPredictor
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters.RootArc
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℂ} {F : Point n (ι → ℂ) → ℂ} {c : ℂ}
  (R : P.RootArc bg w F) (v : β → ℝ) (t : β → ι → ℂ)
public def stream (d : ℕ) (x : β) : Gaussian.Request ι d :=
  { R.request v t d x with jets := fun j => R.ordinary (j.val+1) x }
public def piece (j : ℕ) (x : β) : ℂ := TrialSegment.divided j (v x) • (Complex.I^j * R.solved j x)
public def series (d : ℕ) (x : β) := ∑ j : Fin (d+2),R.piece v (j.val+1) x
public def pose (d : ℕ) (x : β) := t x + R.series v d x • w
public def predictor (d : ℕ) := R.target v (R.pose v t d) d
public def fiber (_R : P.RootArc bg w F) (v : β → ℝ) (t : β → ι → ℂ) (x : β) (s : ℂ) := P.field bg F x (Flags.point (P.u x) (v x),t x + s • w)
public def selection (d : ℕ) (x : β) := R.series v d x + nearestZero (fun s => R.fiber v t x (R.series v d x+s))
lemma taylor (d : ℕ) :
    ∀ᶠ x in m,(R.request v (R.pose v t d) d x).taylor = (R.stream v t d x).taylor + R.series v d x • w := by
  have hv : ∀ᶠ x in m,∀ j : Fin (d+2),lift (R.jets (j.val+1) x) = lift (R.ordinary (j.val+1) x)+R.solved (j.val+1) x • w :=
    eventually_all.mpr fun _ => R.split _ (by omega)
  filter_upwards [hv] with x hx
  funext i
  simp only [Gaussian.Request.taylor,request,stream,point_im,sample,Pi.add_apply,Pi.smul_apply,smul_eq_mul,series,Finset.sum_mul,
    add_assoc,← Finset.sum_add_distrib]
  apply congrArg (fun a => (P.val x i:ℂ)+a)
  refine Finset.sum_congr rfl fun j _ => ?_
  have hr : (R.jets (j.val+1) x i:ℂ) = R.ordinary (j.val+1) x i + R.solved (j.val+1) x * w i := congrFun (hx j) i
  rw [hr,piece]
  simp only [real_smul]
  ring
variable {v t}
theorem predicts {C : ℝ} (h : ∀ᶠ x in m,(R.stream v t d x).close C) :
    ∀ᶠ x in m,(R.request v (R.pose v t d) d x).close C := by
  filter_upwards [h,R.taylor v t d] with x hx he
  rw [Gaussian.Request.close,he]
  change ‖t x + R.series v d x • w - ((R.stream v t d x).taylor + R.series v d x • w)‖ ≤ _
  rw [add_sub_add_right_eq_sub]
  exact hx
variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀)
include hg hs hp
theorem reaches (hd : 0 < d) {C : ℝ} (hv : Tendsto v m (𝓝 0)) (ht : ∀ᶠ x in m,(R.stream v t d x).close C) :
    ∀ᶠ x in m,∀ s,L.trialPoint bg w ((R.predictor v t d).point x) s =
      L.jointPoint bg (P.a x) (Flags.point (P.u x) (v x),t x+(R.series v d x+s) • w) := by
  have hr := R.recedes hg hs hp hv (R.predicts ht)
  have hq : (R.predictor v t d).TargetJets bg _ := request_jets P.far _ hg hr hd
  filter_upwards [hq.reach] with x hx s
  rw [hx.point,L.joint_trial,add_smul,← add_assoc];rfl
end Hilbert16.Flags.Layout.ArcCenters.RootArc
end
end -- module Hilbert16.Flags.ArcPredictor
section -- module Hilbert16.Flags.ArcCapture
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters.RootArc
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℂ} {F : Point n (ι → ℂ) → ℂ} {c : ℂ}
  (R : P.RootArc bg w F) (v : β → ℝ) (t : β → ι → ℂ)
public def picked (d : ℕ) (x : β) :=
  L.jointPoint bg (P.a x) (Flags.point (P.u x) (v x),t x + R.selection v t d x • w)
public structure Captured (d N : ℕ) (W₀ : Filter (Point n (ι → ℂ)) := L.interiorFilter bg (lift y)) : Prop where
  residual : (R.selection v t d - R.series v d) =o[m] (fun x => |v x|^N)
  interior : Tendsto (R.picked v t d) m W₀
  zero : ∀ᶠ x in m,R.fiber v t x (R.selection v t d x) = 0
  unique : ∀ᶠ x in m,∀ s,dist s (R.series v d x) ≤ |v x|^N → R.fiber v t x s = 0 → s = R.selection v t d x
variable {v t}
public def Padded (v : β → ℝ) (t : β → ι → ℂ) (d : ℕ) :=
  ∃ ε > 0,∀ᶠ x in m,Flags.point (P.u x) (v x) ∈
    L.targetCore (P.a x) ((R.predictor v t d).background x) B (Fin.last n) (1+ε)
variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀)
include hg hs hp
theorem identify {C : ℝ} (hv : Tendsto v m (𝓝 0))
    (ht : ∀ᶠ x in m,(R.stream v t (d+2) x).close C)
    (hu : ∃ s,(R.predictor v t (d+2)).Solves y bg w F s (d+3) W₀) :
    R.Captured v t (d+2) (d+3) W₀ := by
  obtain ⟨s,hs',hi,hq⟩ := hu
  let X := R.predictor v t (d+2)
  have he := R.reaches hg hs hp (by omega) hv ht
  have ha : X.discSize (d+3) = fun x => |v x|^(d+3) := by
    funext x
    change |(Flags.point _ _).im|^_ = _
    rw [point_im]
  have hv : ∀ᶠ x in m,‖s x‖ ≤ |v x|^(d+3) ∧ R.fiber v t x (R.series v (d+2) x+s x) = 0 ∧
      ∀ u,‖u‖ ≤ |v x|^(d+3) → R.fiber v t x (R.series v (d+2) x+u) = 0 → u = s x := by
    filter_upwards [he,hq] with x he hq
    have hh (u : ℂ) : L.trialField bg w F (X.point x) u = R.fiber v t x (R.series v (d+2) x+u) := congrArg F (he u)
    exact ⟨(congrFun ha x) ▸ hq.1,(hh _).symm.trans hq.2.1,fun u h₁ h₂ => hq.2.2 u ((congrFun ha x).symm ▸ h₁) ((hh u).trans h₂)⟩
  have hu : R.selection v t (d+2) =ᶠ[m] R.series v (d+2) + s := by
    filter_upwards [hv] with x hx
    exact congrArg _ (nearestZero_eq hx.1 hx.2.1 hx.2.2)
  have h₀ : s =ᶠ[m] R.selection v t (d+2) - R.series v (d+2) := by
    filter_upwards [hu] with x hu
    simp only [Pi.sub_apply,hu,Pi.add_apply,add_sub_cancel_left]
  refine ⟨hs'.congr' h₀ (.of_forall (congrFun ha)),hi.congr' ?_,?_,?_⟩
  · filter_upwards [he,hu] with x he hu
    rw [picked,hu];exact he _
  · filter_upwards [hu,hv] with x hu hv
    rw [hu];exact hv.2.1
  filter_upwards [hu,hv] with x hu hv u h₁ h₂
  rw [dist_eq_norm] at h₁
  have hk := hv.2.2 _ h₁ (by rw [add_sub_cancel];exact h₂)
  rw [hu,Pi.add_apply,← hk,add_sub_cancel]
omit hp in
theorem capture (hp : L.PivotProfile y bg w F c) (hd : 0 < d) {C : ℝ} (hv : Tendsto v m (𝓝 0))
    (ht : ∀ᶠ x in m,(R.stream v t (d+2) x).close C) (hu : R.Padded v t (d+2)) :
    R.Captured v t (d+2) (d+3) := by
  obtain ⟨ε,he,hu⟩ := hu
  exact R.identify hg hs hp hv ht (R.buffered hg hs hp hd hv (R.predicts ht) he hu)
end Hilbert16.Flags.Layout.ArcCenters.RootArc
end
end -- module Hilbert16.Flags.ArcCapture
section -- module Hilbert16.Flags.TrialOverlap
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} [l.NeBot] {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C : ℝ} {i : Fin (n+1)} {y : ι → ℝ}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {P U : L.TargetFamily m B (Y := ι → ℂ)} {Q : β → Gaussian.Request ι d}
  (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
  (ha : U.anchor = P.anchor) (hp : U.place = P.place)
  (hu : ∀ᶠ x in m,U.Reaches bg x (lift (Q x).center) (lift ((Q x).jets 0)))
include h ha hp hu
theorem TargetJets.same_speed (i : Fin (n+1)) : U.speed i =ᶠ[m] P.speed i := by
  have hb : L.Holo B 0 (fun _ _ => 0) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  filter_upwards [h.reach,hu,P.front_strip 0 0 i,P.lower] with x hr hu hf hl
  have hh (j) (hj : L.dep j) := (hu.center _ hj).symm.trans (hr.center _ hj)
  rw [hp] at hh
  have he : L.Matches (U.background x) (P.background x) ((P.place x).re:ℂ) :=
    ⟨hh,hh,fun j hj => ⟨_,by rw [← hp];exact hu.speed _ hj,hr.speed _ hj⟩⟩
  unfold speed
  rw [ha,hp]
  refine he.rate i fun j hj hj' => ?_
  have hk : L.path (P.anchor x) (U.background x) j = L.path (P.anchor x) (fun _ _ => 0) j := funext fun z => L.free_path_independent _ _ _ z hj'
  rw [hk,ofReal_re]
  simpa only [point_zero] using (hf _ hb hl 0 (by simp)).2.2 _ hj
include ht hg hs in
theorem TargetJets.compare (k : ℕ)
    (he : (U.ord-P.ord) =O[m] (fun x => |(P.place x).im|^(k+3)))
    {t ε : ℝ} (ht' : 0 ≤ t) (hε : 0 < ε)
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i (t+ε)) :
    ∀ᶠ x in m,U.place x ∈ L.targetCore (U.anchor x) (U.background x) B i t := by
  obtain ⟨S⟩ := h.attains ht hg hs univ_mem
  have hw := hc.mono fun _ hh => hh.1.2.1
  have hf := S.forward_bounds hw
  have hz := ht.height.congr' (h.place.mono fun _ he => congrArg Complex.im he)
  have hd := hf.height_loss hw hz k
  have hh : Tendsto (U.ord-P.ord) m (𝓝 0) := he.trans_tendsto (by simpa using hz.abs.pow (k+3))
  have hv := ht.target_limit.congr' h.target
  have hj : Tendsto U.ord m (𝓝 (lift y)) := by simpa using hh.add hv
  refine hf.robust ha hp (h.same_speed ha hp hu i) ?_ hd ht' hε hc
  intro j hj'
  obtain ⟨K,J,hJ,hK⟩ := ((hg _ hj').contDiffAt (n := 1)).exists_lipschitzOnWith
  refine IsBigO.trans ?_ he
  refine IsBigO.of_bound K ?_
  filter_upwards [h.reach,hu,hj.eventually hJ,hv.eventually hJ] with x hP hU h₁ h₂
  simpa only [hP.target _ hj',hU.target _ hj',dist_eq_norm,Pi.sub_apply] using hK.dist_le_mul _ h₁ _ h₂
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.TrialOverlap
section -- module Hilbert16.Flags.ArcRefinement
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters.RootArc
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℂ} {F : Point n (ι → ℂ) → ℂ} {c : ℂ}
  (R : P.RootArc bg w F) (v : β → ℝ) (t : β → ι → ℂ)
lemma series_succ (e : ℕ) (x : β) : R.series v (e+1) x = R.series v e x+R.piece v (e+3) x := by
  unfold series
  rw [Fin.sum_univ_castSucc]
  rfl
lemma piece_le (x : β) (j : ℕ) : ‖R.piece v j x‖ ≤ |v x|^j * ‖R.solved j x‖ := by
  have hj : 1 ≤ (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [piece,norm_smul,norm_mul,norm_pow,norm_I,one_pow,one_mul,TrialSegment.divided,norm_div,norm_pow,
    Real.norm_eq_abs,Real.norm_of_nonneg (zero_le_one.trans hj)]
  exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hj) (norm_nonneg _)
variable {t v} {e : ℕ}
lemma height_dominates (hv : Tendsto v m (𝓝 0)) (h : d ≤ e) :
    (fun x => |v x|^e) =O[m] (fun x => |v x|^d) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hv.abs.eventually_le_const (by simp : |(0:ℝ)|<1)] with x hx
  simp only [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _),one_mul]
  exact pow_le_pow_of_le_one (abs_nonneg _) hx h
variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀)
include hg hs hp
theorem series_tail (hv : Tendsto v m (𝓝 0)) (h : d ≤ e) :
    (R.series v e - R.series v d) =o[m] (fun x => |v x|^(d+3)) := by
  induction e,h using Nat.le_induction with
  | base => rw [sub_self]; exact isLittleO_zero _ _
  | succ e he ih =>
    have hj := (R.limits hg hs hp (e+3) (by omega)).1.norm
    rw [norm_zero] at hj
    have he' : R.piece v (e+3) =o[m] (fun x => |v x|^(e+3)) := by
      refine isLittleO_iff.mpr fun ε hε => ?_
      filter_upwards [hj.eventually_le_const hε] with x hx
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _),mul_comm]
      exact (R.piece_le v _ _).trans (mul_le_mul_of_nonneg_left hx (by positivity))
    refine (ih.add (he'.trans_isBigO (height_dominates hv (by omega)))).congr ?_ (fun _ => rfl)
    intro x
    change R.series v e x-R.series v d x+R.piece v (e+3) x = R.series v (e+1) x-R.series v d x
    rw [series_succ];ring
theorem Padded.refine {C D : ℝ} (hv : Tendsto v m (𝓝 0)) (hd : 0 < d) (he : d ≤ e)
    (ht : ∀ᶠ x in m,(R.stream v t d x).close C) (hu : ∀ᶠ x in m,(R.stream v t e x).close D)
    (hr : R.Padded v t d) : R.Padded v t e := by
  let X := R.predictor v t d
  let Y := R.predictor v t e
  have ha := R.recedes hg hs hp hv (R.predicts ht)
  have hb := R.recedes hg hs hp hv (R.predicts hu)
  have hX : X.TargetJets bg _ := request_jets P.far _ hg ha hd
  have hY : Y.TargetJets bg _ := request_jets P.far _ hg hb (hd.trans_le he)
  obtain ⟨ε,hε,hh⟩ := hr
  have hj : (Y.ord-X.ord) =O[m] (fun x => |(X.place x).im|^(d+3)) := by
    refine IsBigO.of_bound ‖w‖ ?_
    filter_upwards [(R.series_tail hg hs hp hv he).bound one_pos] with x hx
    change ‖t x+R.series v e x • w-(t x+R.series v d x • w)‖ ≤ ‖w‖ * ‖|(Flags.point (P.u x) (v x)).im|^(d+3)‖
    rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,point_im,mul_comm]
    rw [one_mul] at hx
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg w)
  refine ⟨ε/2,half_pos hε,hX.compare (U := Y) ha hg hs rfl rfl hY.reach d hj (by positivity) (half_pos hε) ?_⟩
  rw [show 1+ε/2+ε/2=1+ε by ring]
  exact hh
theorem Captured.agree (hv : Tendsto v m (𝓝 0)) (he : d ≤ e)
    (h : R.Captured v t d (d+1) W₀) (h' : R.Captured v t e (e+1) W₀) :
    R.selection v t d =ᶠ[m] R.selection v t e := by
  have ha := h'.residual.trans_isBigO (height_dominates hv (show d+1 ≤ e+1 by omega))
  have hb := (R.series_tail hg hs hp hv he).trans_isBigO (height_dominates hv (show d+1 ≤ d+3 by omega))
  filter_upwards [h.unique,h'.zero,(ha.add hb).bound one_pos] with x hx hz hu
  refine (hx _ ?_ hz).symm
  rw [dist_eq_norm]
  simpa only [Pi.sub_apply,Pi.add_apply,sub_add_sub_cancel,one_mul,Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)] using hu
end Hilbert16.Flags.Layout.ArcCenters.RootArc
end
end -- module Hilbert16.Flags.ArcRefinement
section -- module Hilbert16.Flags.ImplicitSeam
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {H : E × ℂ → ℂ} {s q : E → ℂ} {r : E → ℝ} {x : E}
theorem trial_analytic (ha : AnalyticAt ℂ H (x,s x)) (hd : deriv (fun t => H (x,t)) (s x) ≠ 0)
    (hq : ContinuousAt q x) (hr : ContinuousAt r x)
    (hs : ∀ᶠ y in 𝓝 x,dist (s y) (q y) ≤ r y/2 ∧ H (y,s y) = 0 ∧
      ∀ t,dist t (q y) ≤ r y → H (y,t) = 0 → t = s y) :
    AnalyticAt ℂ s x := by
  have hu := hs.self_of_nhds
  obtain ⟨d,hd,g,hg,hg',ht⟩ := Transfer.RootContour.simple_implicit ha hu.2.1 hd one_pos
  apply hg'.congr
  by_cases he : r x ≤ 0
  · have hu' : s x = q x := dist_le_zero.mp (hu.1.trans (by linarith))
    have hv : ∀ᶠ y in 𝓝 x,r y/2+dist (q y) (s x) < d :=
      ((hr.div_const _).add (hq.dist continuousAt_const)).eventually_lt continuousAt_const (by
        change r x/2+dist (q x) (s x) < d
        rw [hu',dist_self]
        linarith [hd.1])
    filter_upwards [hs,ht,hv] with y hy ht hv
    have hq : dist (s y) (s x) ≤ d := by linarith [dist_triangle (s y) (q y) (s x),hy.1]
    exact (ht.unique _ hq hy.2.1).symm
  have hv : ∀ᶠ y in 𝓝 x,dist (g y) (q y) < r y := (hg'.continuousAt.dist hq).eventually_lt hr (by
    change dist (g x) (q x) < r x
    rw [hg]
    exact hu.1.trans_lt (half_lt_self (lt_of_not_ge he)))
  exact ((hs.and ht).and hv).mono fun y h => h.1.1.2.2 _ h.2.le h.1.2.zero
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.ImplicitSeam
section -- module Hilbert16.Flags.StreamTaylor
noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.Gaussian.Request
open DiscEstimate Complexify
variable {ι : Type} [Fintype ι] {d : ℕ} (Q : Request ι d) {φ : ℂ → ι → ℂ}
lemma taylor_poly (ha : AnalyticAt ℂ φ (Q.place.re:ℂ)) (h₀ : φ Q.place.re = lift Q.center)
    (hk : ∀ j : Fin (d+2),iteratedDeriv (j.val+1) φ (Q.place.re:ℂ) = lift (Q.jets j))
    (i : ι) : Q.taylor i = poly (fun z => φ z i) Q.place.re (d+3) Q.place := by
  have he : Q.place-(Q.place.re:ℂ) = (Q.place.im:ℂ)*Complex.I := sub_eq_iff_eq_add'.mpr (Complex.re_add_im _).symm
  let F := fun j : ℕ => (Q.place-(Q.place.re:ℂ))^j * (iteratedDeriv j (fun z => φ z i) (Q.place.re:ℂ)/(j.factorial:ℂ))
  change _ = ∑ j ∈ Finset.range (d+2+1),F j
  rw [← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ]
  have h' : F 0 = (Q.center i:ℂ) := by simp [F,h₀,Complexify.lift]
  change _ = F 0 + _
  rw [h',taylor]
  refine congrArg (fun t => (Q.center i:ℂ)+t) (Finset.sum_congr rfl fun j _ => ?_)
  simp only [F,Fin.val_succ,he,coordinate_jet ha,hk,Complexify.lift,TrialSegment.divided,real_smul,
    ofReal_div,ofReal_pow,ofReal_natCast,mul_pow]
  ring
lemma close_bounds {r K : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hK : 0 ≤ K)
    (h₀ : φ Q.place.re = lift Q.center)
    (hk : ∀ j : Fin (d+2),iteratedDeriv (j.val+1) φ (Q.place.re:ℂ) = lift (Q.jets j))
    (hp : φ Q.place = Q.target)
    (ha : ∀ z ∈ closedBall (Q.place.re:ℂ) r,AnalyticAt ℂ φ z ∧ ‖φ z‖ ≤ K)
    (hv : |Q.place.im| ≤ r) : Q.close ((DiscEstimate.cost r)^(d+3)*K) := by
  have hz : Q.place ∈ closedBall (Q.place.re:ℂ) r := by rwa [mem_closedBall,dist_eq_norm,vertical_norm]
  have ha' := (ha _ (mem_closedBall_self hr.le)).1
  have cost' := zero_le_one.trans (cost_one hr hr')
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  let e : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hh (z) (hz : z ∈ closedBall (Q.place.re:ℂ) r) : AnalyticAt ℂ (fun z => φ z i) z :=
    (e.analyticAt _).comp (ha z hz).1
  have hu : Bounds (fun z => φ z i) Q.place.re r (d+3) K := by
    refine ⟨hr,hr',hh _ (mem_closedBall_self hr.le),fun _ hz => (hh _ hz).restrictScalars.contDiffAt,
      fun _ hz => (norm_le_pi_norm _ _).trans (ha _ hz).2,?_⟩
    intro z hz
    rw [CauchyGreen.dbar_eq_zero (hh _ hz).differentiableAt,norm_zero]
    positivity
  have he := hu.remainder hz
  rw [← Q.taylor_poly ha' h₀ hk i,vertical_norm,mul_comm] at he
  rw [Pi.sub_apply,← hp];exact he
end Hilbert16.Flags.Gaussian.Request
end
end -- module Hilbert16.Flags.StreamTaylor
section -- module Hilbert16.Flags.ArcChoice
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters.RootArc
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℂ} {F : Point n (ι → ℂ) → ℂ} {c : ℂ}
  (R : P.RootArc bg w F) (v : β → ℝ) (t : β → ι → ℂ)
public def accurate := ∀ d,∃ C,∀ᶠ x in m,(R.stream v t d x).close C
public def chosen (x : β) := t x + R.selection v t 3 x • w
variable {v t}
theorem Captured.close {W₀ : Filter (Point n (ι → ℂ))} {k : ℕ} (h : R.Captured v t d k W₀) :
    ∀ᶠ x in m,dist (R.selection v t d x) (R.series v d x) ≤ |v x|^k/2 := by
  filter_upwards [h.residual.bound (by norm_num : (0:ℝ)<1/2)] with x hx
  rw [Pi.sub_apply,Real.norm_of_nonneg (by positivity)] at hx
  rw [dist_eq_norm]
  linarith
variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hp : L.PivotProfile y bg w F c)
  (hv : Tendsto v m (𝓝 0)) (ht : R.accurate v t) (hu : R.Padded v t 3)
include hg hs hp hv ht hu
theorem capture_all (hd : 3 ≤ d) : R.Captured v t d (d+1) := by
  obtain ⟨e,rfl⟩ : ∃ e,d = e+2 := ⟨d-2,by omega⟩
  have ha := Padded.refine R hg hs hp hv (by omega) hd (ht 3).choose_spec (ht (e+2)).choose_spec hu
  exact R.capture hg hs hp (d := e) (by omega) hv (ht (e+2)).choose_spec ha
theorem selected_error (d : ℕ) :
    (R.selection v t 3 - R.series v d) =o[m] (fun x => |v x|^(d+3)) := by
  have ha := R.capture_all hg hs hp hv ht hu (show 3 ≤ d+3 by omega)
  have hb := R.capture_all hg hs hp hv ht hu (d := 3) le_rfl
  have he := Captured.agree R hg hs hp hv (show 3 ≤ d+3 by omega) hb ha
  have h₁ := ha.residual.trans_isBigO (height_dominates hv (show d+3 ≤ d+3+1 by omega))
  have h₂ := R.series_tail hg hs hp hv (show d ≤ d+3 by omega)
  refine (h₁.add h₂).congr' ?_ .rfl
  filter_upwards [he] with x he
  simp only [Pi.sub_apply,sub_add_sub_cancel,he]
theorem chosen_close (d : ℕ) :
    ∃ C,Gaussian.Request.Receding (R.request v (R.chosen v t) d) y C m := by
  obtain ⟨C,hC⟩ := ht d
  refine ⟨‖w‖+C,R.recedes hg hs hp hv ?_⟩
  filter_upwards [R.predicts hC,(R.selected_error hg hs hp hv ht hu d).bound one_pos] with x hx hu
  let X := R.request v (R.pose v t d) d x
  change ‖R.chosen v t x-X.taylor‖ ≤ (‖w‖+C)*|(Flags.point _ _).im|^(d+3)
  rw [point_im,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (R.pose v t d x) _).trans (add_le_add ?_ ?_)
  · rw [chosen,pose,add_sub_add_left_eq_sub,← sub_smul,norm_smul,mul_comm]
    rw [Pi.sub_apply,one_mul,Real.norm_of_nonneg (by positivity)] at hu
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  change ‖R.pose v t d x-X.taylor‖ ≤ C*|(Flags.point _ _).im|^(d+3) at hx
  rwa [point_im] at hx
end Hilbert16.Flags.Layout.ArcCenters.RootArc
end
end -- module Hilbert16.Flags.ArcChoice
section -- module Hilbert16.Flags.TestBranch
noncomputable section
open Function Set Filter Topology Complex Metric
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℝ} {F : Point n (ι → ℂ) → ℂ}
  (φ : β → ℂ → ι → ℂ) {g : β → ℂ → ℂ} {a : β → ℝ}
public def Around := ∃ r ∈ Ioc (0:ℝ) 1,∃ K ≥ 0,∀ᶠ x in m,
  ∀ z ∈ closedBall (P.u x:ℂ) r,AnalyticAt ℂ (φ x) z ∧ ‖φ x z‖ ≤ K
public def observed (v : β → ℝ) (x : β) := φ x (Flags.point (P.u x) (v x))
variable {P φ}
theorem Around.moved (h : P.Around φ) (w : ι → ℝ) (ha : Tendsto a m (𝓝 0)) :
    (P.moved w a ha).Around (translate φ w a) := by
  obtain ⟨r,hr,K,hK,h⟩ := h
  refine ⟨r,hr,K+‖lift w‖,by positivity,?_⟩
  filter_upwards [h,ha.norm.eventually_le_const (by simp : ‖(0:ℝ)‖ < 1)] with x h ha z hz
  obtain ⟨hh,hk⟩ := h _ hz
  refine ⟨hh.add analyticAt_const,(norm_add_le _ _).trans (add_le_add hk ?_)⟩
  rw [norm_smul,norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) ha
theorem Corrects.accurate {v : β → ℝ} (h : P.Corrects bg w F φ g) (ha : P.Data φ)
    (hh : P.Around φ) (hv : Tendsto v m (𝓝 0)) : (h.arc ha).accurate v (P.observed φ v) := by
  obtain ⟨r,hr,K,hK,hh⟩ := hh
  intro d
  refine ⟨(DiscEstimate.cost r)^(d+3)*K,?_⟩
  filter_upwards [hh,ha.center,ha.real,ha.analytic,hv.abs.eventually_le_const (by simpa using hr.1)] with x hh hc he ha' hv
  let Q := (h.arc ha).stream v (P.observed φ v) d x
  have hq : Q.place.re = P.u x := point_re _ _
  refine Q.close_bounds (φ := φ x) hr.1 hr.2 hK (by rw [hq];exact hc) ?_ rfl (by rw [hq];exact hh) ?_
  · intro j
    rw [hq]
    exact (living_jet ha' he _).symm
  rw [show Q.place.im = v x from point_im _ _]
  exact hv
variable {d : ℕ} {Q : β → Gaussian.Request ι d} {C : ℝ} (hq : Gaussian.Request.Receding Q y C m)
include hq
theorem around_requests (P : L.ArcCenters m B y) : P.Around (fun x => (Q x).path y 1 0) := by
  refine ⟨1,⟨one_pos,le_rfl⟩,‖lift y‖+1,by positivity,?_⟩
  filter_upwards [hq.in_strip (continuous_norm.continuousAt.eventually (eventually_le_nhds (lt_add_one _)))]
    with x hx z hz
  have he := (abs_im_le_norm (z-(P.u x:ℂ))).trans (show ‖z-(P.u x:ℂ)‖ ≤ 1 by simpa only [mem_closedBall,dist_eq_norm] using hz)
  exact ⟨(Q x).analytic _ _ _ z,hx _ (by simpa using he)⟩
theorem requests (P : L.ArcCenters m B y)
    (he : ∀ᶠ x in m,(Q x).place.re = P.u x ∧ (Q x).center = P.val x) :
    P.Data (fun x => (Q x).path y 1 0) := by
  refine ⟨.of_forall fun x => (Q x).analytic _ _ _ _,.of_forall fun x => .of_forall fun u => ?_,?_,?_⟩
  · funext i
    have hh := congrFun ((Q x).symmetric y 1 0 (u:ℂ)) i
    rw [conj_ofReal,comp_apply] at hh
    exact recover (conj_eq_iff_im.mp hh.symm)
  · filter_upwards [he] with x hh
    rw [← hh.1,(Q x).first,hh.2]
  intro j hj
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hq.uniform j hε] with x hx
  rw [Gaussian.Request.complexJet,dist_eq_norm]
  simpa only [if_neg hj.ne'] using hx (P.u x:ℂ) (by simp)
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.TestBranch
section -- module Hilbert16.Flags.AnalyticExpJets
noncomputable section
open Function Filter Set Topology Metric Complex
namespace Hilbert16.Flags.ExpJets
variable {α X E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter α} {V W : α → ℝ} {x : α → X} {N : ℕ}
lemma right_linear (P : X →L[ℝ] E) {f : α → E → F}
    (h : ExpJets l V N f (P ∘ x)) (hv : Tendsto V l atTop) :
    ExpJets l V N (fun a => f a ∘ P) x := by
  obtain ⟨B,hB,hb⟩ := ((centered_id (x:=x) (N:=N) hv).linear hv P).common hv
  refine ((h.loss hv).comp_with (x:=x) (f:=fun _ => ⇑P) (.of_forall fun _ => P.contDiff.contDiffAt) hv hB ?_).unweighted
  filter_upwards [hb] with a hb k hk hN
  rw [← Transfer.Gevrey.jet_sub_const (P.contDiff.contDiffAt (n:=N)) hN (by omega) (P (x a))]
  simpa only [comp_def,map_sub] using hb k hN
variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] {f : ℂ → E} {z : ℂ}
lemma real_complex (hf : AnalyticAt ℂ f z) (k : ℕ) :
    ‖iteratedFDeriv ℝ k f z‖ ≤ ‖iteratedDeriv k f z‖ := by
  induction k generalizing f with
  | zero => rw [norm_iteratedFDeriv_zero,iteratedDeriv_zero]
  | succ k ih =>
    let A : E →L[ℝ] ℂ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℂ).flip
    have hA : ‖A‖ ≤ 1 := by
      refine A.opNorm_le_bound zero_le_one fun v => ?_
      rw [one_mul]
      refine (A v).opNorm_le_bound (norm_nonneg _) fun u => ?_
      change ‖u • v‖ ≤ _
      rw [norm_smul,mul_comm]
    have he : fderiv ℝ f =ᶠ[𝓝 z] A ∘ deriv f := by
      filter_upwards [hf.eventually_analyticAt] with w hw
      ext v
      rw [hw.differentiableAt.fderiv_restrictScalars ℝ]
      change fderiv ℂ f w v = v • deriv f w
      rw [fderiv_eq_smul_deriv]
    rw [← norm_iteratedFDeriv_fderiv,(he.iteratedFDeriv ℝ k).eq_of_nhds,iteratedDeriv_succ']
    have h := A.norm_iteratedFDeriv_comp_left (hf.deriv.restrictScalars.contDiffAt (n:=k)) le_rfl
    exact (h.trans (mul_le_of_le_one_left (norm_nonneg _) hA)).trans (ih hf.deriv)
lemma disc {u : α → ℂ} {f : α → ℂ → E} {r M : ℝ} (hv : Tendsto V l atTop) (hr : 0 < r)
    (h : ∀ᶠ a in l,∀ z ∈ closedBall (u a) r,AnalyticAt ℂ (f a) z ∧ ‖f a z‖ ≤ M) :
    ExpJets l V N f u := by
  refine ⟨h.mono (fun _ h => (h _ (mem_closedBall_self hr.le)).1.restrictScalars.contDiffAt),fun k _ => ?_⟩
  apply ExpBound.bounded hv (B:=(k.factorial:ℝ)*M/r^k)
  filter_upwards [h] with a h
  have hg : DiffContOnCl ℂ (f a) (ball (u a) r) :=
    ⟨fun _ hx => (h _ (ball_subset_closedBall hx)).1.differentiableAt.differentiableWithinAt,
      fun _ hx => (h _ (closure_ball_subset_closedBall hx)).1.continuousAt.continuousWithinAt⟩
  exact (real_complex (h _ (mem_closedBall_self hr.le)).1 k).trans
    (norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hg (fun _ hx => (h _ (sphere_subset_closedBall hx)).2))
end Hilbert16.Flags.ExpJets
end
end -- module Hilbert16.Flags.AnalyticExpJets
section -- module Hilbert16.Flags.BandRoot
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.BandRoot
variable (H : ℂ × ℂ → ℂ) (d : ℕ)
public def seam (u : ℝ) := nearestZero (fun s : ℝ => (H (u,s)).re)
public def along (u : ℝ) : ℂ := seam H u
public def seed (z : ℂ) := along H z.re + ∑ j : Fin (d+2),
  TrialSegment.divided (j.val+1) z.im • (Complex.I^(j.val+1) * iteratedDeriv (j.val+1) (along H) z.re)
public def solve (z : ℂ) := seed H 3 z + nearestZero (fun s => H (z,seed H 3 z+s))
lemma seed_axis (u : ℝ) : seed H d u = along H u := by
  simp [seed,TrialSegment.divided]
lemma solve_axis (u : ℝ) (hz : H (u,along H u) = 0) : solve H u = along H u := by
  have he : nearestZero (fun s => H (u,along H u+s)) = 0 :=
    nearestZero_eq (r := 0) (by simp) (by simpa) (fun y hy _ => norm_le_zero_iff.mp hy)
  rw [solve,seed_axis,he,add_zero]
public structure Germ (g : ℂ → ℂ) (u : ℝ) : Prop where
  analytic : AnalyticAt ℂ g u
  agrees : along H =ᶠ[𝓝 u] g ∘ ofReal
  zeros : ∀ᶠ z in 𝓝 (u:ℂ), H (z,g z) = 0
variable {H} {g : ℂ → ℂ} {u : ℝ}
namespace Germ
variable (h : Germ H g u)
include h
lemma regular : AnalyticAt ℝ (along H) u :=
  ((h.analytic.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt u)).congr h.agrees.symm
lemma agrees_on : solve H ∘ ofReal =ᶠ[𝓝 u] along H := by
  filter_upwards [h.agrees, continuous_ofReal.continuousAt.eventually h.zeros] with t he hz
  exact solve_axis H t (by rw [he];exact hz)
lemma jet (j : ℕ) : iteratedDeriv j (along H) u = iteratedDeriv j g (u:ℂ) := by
  rw [h.agrees.iteratedDeriv_eq,iteratedDeriv_line (s := ofReal) (e := 1) (fun _ => ofRealCLM.hasDerivAt) h.analytic,one_pow,one_mul]
lemma jet_regular (j : ℕ) : AnalyticAt ℝ (iteratedDeriv j (along H)) u := by
  induction j with
  | zero => rw [iteratedDeriv_zero];exact h.regular
  | succ j ih => rw [iteratedDeriv_succ];exact ih.deriv
lemma continuous_seed {z : ℂ} (hu : z.re = u) : ContinuousAt (seed H d) z := by
  subst u
  refine (h.regular.continuousAt.comp continuous_re.continuousAt).add (tendsto_finsetSum _ (fun j _ => ?_))
  exact ((continuous_im.continuousAt.pow _).div_const _).smul
    (continuousAt_const.mul ((h.jet_regular _).continuousAt.comp continuous_re.continuousAt))
end Germ
public def Safe (H : ℂ × ℂ → ℂ) (z : ℂ) :=
  dist (solve H z) (seed H 3 z) ≤ |z.im|^4/2 ∧ H (z,solve H z) = 0 ∧
    ∀ t,dist t (seed H 3 z) ≤ |z.im|^4 → H (z,t) = 0 → t = solve H z
theorem Germ.holomorphic {z : ℂ} (h : Germ H g z.re) (ha : AnalyticAt ℂ H (z,solve H z))
    (hd : deriv (fun t => H (z,t)) (solve H z) ≠ 0) (hs : ∀ᶠ s in 𝓝 z,Safe H s) :
    AnalyticAt ℂ (solve H) z :=
  trial_analytic ha hd (h.continuous_seed 3 rfl) (continuous_im.continuousAt.abs.pow 4) hs
end Hilbert16.Flags.BandRoot
end
end -- module Hilbert16.Flags.BandRoot
section -- module Hilbert16.Flags.ArcHover
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags
variable {β W Y : Type} [TopologicalSpace W] {m : Filter β} {z : β → W}
public def hover (m : Filter β) (z : β → W) :=
  m.bind fun x => Filter.map (Prod.mk x) (𝓝 (z x))
namespace hover
theorem every {P : β × W → Prop} : (∀ᶠ p in hover m z,P p) ↔ ∀ᶠ x in m,∀ᶠ w in 𝓝 (z x),P (x,w) := by
  rw [hover,eventually_bind];rfl
theorem fst : Tendsto Prod.fst (hover m z) m := fun _ h => every.mpr (Filter.Eventually.mono h fun _ hx => .of_forall fun _ => hx)
lemma nearby [TopologicalSpace Y] {g : β → W → Y} {y : Y} (ha : ∀ᶠ x in m,ContinuousAt (g x) (z x))
    (ht : Tendsto (fun x => g x (z x)) m (𝓝 y)) : Tendsto (uncurry g) (hover m z) (𝓝 y) := by
  intro s hs
  exact every.mpr ((ha.and (ht.eventually (eventually_eventually_nhds.mpr hs))).mono fun _ h => h.1.eventually h.2)
lemma map [TopologicalSpace Y] {g : W → Y} (hg : Continuous g) :
    Tendsto (Prod.map id g) (hover m z) (hover m (g ∘ z)) := by
  intro s hs
  exact every.mpr ((every.mp hs).mono fun _ h => hg.continuousAt.eventually h)
end hover
end Hilbert16.Flags
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y} {φ : β → ℂ → ι → ℂ}
  (ha : P.Data φ)
public def Data.nearby : L.ArcCenters (hover m P.u) (B+1) y where
  a p := P.a p.1
  far := P.far.comp hover.fst
  u := Prod.snd
  lower := hover.every.mpr (P.lower.mono fun x h => eventually_ge_nhds (show -(B+1)<P.u x by linarith))
  val p := retract (φ p.1 p.2)
  near := by
    have hr : Continuous (retract (ι := ι)) := by unfold retract;fun_prop
    have hc : ∀ᶠ x in m,ContinuousAt (fun s : ℝ => retract (φ x s)) (P.u x) :=
      ha.analytic.mono fun _ h => hr.continuousAt.comp (h.continuousAt.comp continuous_ofReal.continuousAt)
    exact hover.nearby hc (P.near.congr' (ha.center.mono fun _ he => (congrArg retract he).symm))
include ha
theorem Data.localizes : ha.nearby.Data (φ ∘ Prod.fst) := by
  refine ⟨hover.every.mpr (ha.analytic.mono fun _ h => continuous_ofReal.continuousAt.eventually h.eventually_analyticAt),
    hover.every.mpr (ha.real.mono fun _ h => eventually_eventually_nhds.mpr h),
    hover.every.mpr (ha.real.mono fun _ h => h.mono fun _ he => he.symm),?_⟩
  intro j hj
  have hc : ∀ᶠ x in m,ContinuousAt (fun s : ℝ => iteratedDeriv j (φ x) (s:ℂ)) (P.u x) := by
    filter_upwards [ha.analytic] with x hx
    have hh (k : ℕ) : AnalyticAt ℂ (iteratedDeriv k (φ x)) (P.u x:ℂ) := by
      induction k with
      | zero => rw [iteratedDeriv_zero];exact hx
      | succ k ih => rw [iteratedDeriv_succ];exact ih.deriv
    exact (hh j).continuousAt.comp continuous_ofReal.continuousAt
  exact hover.nearby hc (ha.negligible j hj)
theorem Around.localizes (hr : P.Around φ) : ha.nearby.Around (φ ∘ Prod.fst) := by
  obtain ⟨r,hr,K,hK,hh⟩ := hr
  refine ⟨r/2,⟨half_pos hr.1,(half_le_self hr.1.le).trans hr.2⟩,K,hK,hover.every.mpr ?_⟩
  filter_upwards [hh] with x hx
  filter_upwards [continuous_ofReal.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hr.1))] with u hu z hz
  change dist z (u:ℂ) ≤ r/2 at hz
  exact hx z ((dist_triangle z (u:ℂ) _).trans (by linarith))
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.ArcHover
section -- module Hilbert16.Flags.RealBand
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
public def equation (x : β) (z : ℂ × ℂ) := P.field bg F x (z.1,φ x z.1 + z.2 • lift w)
public def branchFn (g : β → ℂ → ℂ) (x : β) (z : ℂ) := (P.move bg w F x:ℂ) + g x z
variable {P bg w F φ} {c : ℝ} {g : β → ℂ → ℂ}
omit [Fintype ι] in
lemma axis_eq {x : β} (hv : φ x (P.u x) = lift (P.val x)) :
    (fun t : ℝ => (P.equation bg w F φ x (P.u x,t)).re) = P.transverse bg w F x := by
  funext t
  simp only [equation,transverse,hv,lift_move]
omit [Fintype ι] in
lemma move_eq {x : β} (hv : φ x (P.u x) = lift (P.val x)) :
    seam (P.equation bg w F φ x) (P.u x) = P.move bg w F x := congrArg nearestZero (axis_eq hv)
variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg (lift w) F c W₀)
  (ha : P.Data φ) (h : (P.solved hg hs hp).Corrects bg w F (translate φ w (P.move bg w F)) g)
include hg hs hp ha h
theorem Corrects.agrees :
    ∀ᶠ x in m,Germ (P.equation bg w F φ x) (P.branchFn bg w F g x) (P.u x) := by
  let G := P.branchFn bg w F g
  let H := P.equation bg w F φ
  have hu : ∀ᶠ x in m,AnalyticAt ℂ (G x) (P.u x) ∧ G x (P.u x) = P.move bg w F x ∧
      (∀ᶠ t : ℝ in 𝓝 (P.u x),(G x t).im = 0) ∧ ∀ᶠ z in 𝓝 (P.u x:ℂ),H x (z,G x z) = 0 := by
    filter_upwards [h] with x hh
    refine ⟨analyticAt_const.add hh.1,?_,?_,?_⟩
    · change _ + g x (P.u x) = _
      rw [show g x (P.u x) = 0 from hh.2.1,add_zero]
    · filter_upwards [hh.2.2.1] with t ht
      simp only [G,branchFn,add_im,ofReal_im,ht,add_zero]
    filter_upwards [hh.2.2.2] with z hz
    simp only [H,equation,G,branchFn,add_smul,← add_assoc]
    exact hz
  let s := fun (x : β) (t : ℝ) => (G x t).re
  have ht : Tendsto (uncurry s) (hover m P.u) (𝓝 0) :=
    hover.nearby (hu.mono fun _ hu => continuous_re.continuousAt.comp (hu.1.continuousAt.comp continuous_ofReal.continuousAt))
      ((P.real_solve hg hs hp).1.congr' (hu.mono fun _ h => (congrArg re h.2.1).symm))
  let Q := ha.nearby
  have hd := (tendsto_id.prodMk ht).eventually (Q.real_solve hg hs hp).2.2
  have he : ∀ᶠ x in m,along (H x) =ᶠ[𝓝 (P.u x)] G x ∘ ofReal := by
    filter_upwards [hu,hover.every.mp hd,hover.every.mp ha.localizes.center] with x hu hd hv
    filter_upwards [hd,hv,hu.2.2.1,continuous_ofReal.continuousAt.eventually hu.2.2.2] with t hd hv hi hz
    have ht : (s x t:ℂ) = G x t := recover hi
    have h₁ : Q.transverse bg w F (x,t) (s x t) = 0 := by
      rw [← axis_eq hv]
      change (H x (t,(s x t:ℂ))).re = 0
      rw [ht,hz];rfl
    have he : s x t = seam (H x) t := (hd h₁).trans (move_eq hv).symm
    rw [along,← he]
    exact ht
  exact (hu.and he).mono fun _ hu => ⟨hu.1.1,hu.2,hu.1.2.2.2⟩
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.RealBand
section -- module Hilbert16.Flags.BandSeed
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
public def provision (d : ℕ) (x : β) := prolong (φ x) (lift w) (seed (P.equation bg w F φ x) d)
public def landing (x : β) := prolong (φ x) (lift w) (BandRoot.solve (P.equation bg w F φ x))
public def atHeight (v : β → ℝ) (x : β) := Flags.point (P.u x) (v x)
variable {P bg w F φ} {c : ℝ} {g : β → ℂ → ℂ}
variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg (lift w) F c W₀)
  (ha : P.Data φ) (h : (P.solved hg hs hp).Corrects bg w F (translate φ w (P.move bg w F)) g)
include hg hs hp ha h
namespace Corrects
public abbrev proxy : (P.solved hg hs hp).RootArc bg (lift w) F :=
  h.arc (ha.moved _ _ (P.real_solve hg hs hp).1)
variable (v : β → ℝ)
lemma coefficient (j : ℕ) (hj : 0 < j) :
    ∀ᶠ x in m,iteratedDeriv j (along ((P.equation bg w F φ) x)) (P.u x) = ((proxy hg hs hp ha h)).solved j x := by
  filter_upwards [agrees hg hs hp ha h,h] with x hv h
  rw [hv.jet]
  change iteratedDeriv j ((fun _ : ℂ => (P.move bg w F x:ℂ))+g x) _ = _
  have hh : AnalyticAt ℂ (g x) (P.u x:ℂ) := h.1
  rw [iteratedDeriv_add contDiffAt_const hh.contDiffAt,iteratedDeriv_const,if_neg hj.ne',zero_add];rfl
lemma seed_eq (d : ℕ) :
    ∀ᶠ x in m,seed ((P.equation bg w F φ) x) d (P.atHeight v x) = (P.move bg w F x:ℂ)+((proxy hg hs hp ha h)).series v d x := by
  have hh : ∀ᶠ x in m,∀ j : Fin (d+2),iteratedDeriv (j.val+1) (along ((P.equation bg w F φ) x)) (P.u x) = ((proxy hg hs hp ha h)).solved (j.val+1) x :=
    eventually_all.mpr fun _ => coefficient hg hs hp ha h _ (by omega)
  filter_upwards [ha.center,hh] with x hc hh
  simp only [seed,atHeight,point_im,point_re,hh]
  rw [along,move_eq hc];rfl
lemma move_fiber (x : β) (s : ℂ) :
    (P.equation bg w F φ) x (P.atHeight v x,(P.move bg w F x:ℂ)+s) = ((proxy hg hs hp ha h)).fiber v (P.observed (translate φ w (P.move bg w F)) v) x s := by
  rw [equation,add_smul,← add_assoc];rfl
lemma select_eq :
    ∀ᶠ x in m,BandRoot.solve ((P.equation bg w F φ) x) (P.atHeight v x) = (P.move bg w F x:ℂ)+((proxy hg hs hp ha h)).selection v (P.observed (translate φ w (P.move bg w F)) v) 3 x := by
  filter_upwards [seed_eq hg hs hp ha h v 3] with x hx
  rw [BandRoot.solve,hx,add_assoc]
  simp only [add_assoc,move_fiber hg hs hp ha h]
  rfl
lemma reaches (d : ℕ) :
    ∀ᶠ x in m,P.provision bg w F φ d x (P.atHeight v x) = ((proxy hg hs hp ha h)).pose v (P.observed (translate φ w (P.move bg w F)) v) d x ∧
      P.landing bg w F φ x (P.atHeight v x) = ((proxy hg hs hp ha h)).chosen v (P.observed (translate φ w (P.move bg w F)) v) x := by
  filter_upwards [seed_eq hg hs hp ha h v d,select_eq hg hs hp ha h v] with x h₁ h₂
  simp only [provision,landing,prolong,h₁,h₂,add_smul,← add_assoc]
  exact ⟨rfl,rfl⟩
lemma safe (hc : ((proxy hg hs hp ha h)).Captured v (P.observed (translate φ w (P.move bg w F)) v) 3 4) : ∀ᶠ x in m,Safe ((P.equation bg w F φ) x) (P.atHeight v x) := by
  filter_upwards [seed_eq hg hs hp ha h v 3,select_eq hg hs hp ha h v,hc.close,hc.zero,hc.unique] with x h₁ h₂ h₃ h₄ h₅
  have hh : (P.atHeight v x).im = v x := point_im _ _
  rw [Safe,h₁,h₂,dist_add_left,hh,move_fiber hg hs hp ha h]
  refine ⟨h₃,h₄,fun t ht hz => ?_⟩
  let s := t - (P.move bg w F x:ℂ)
  have he : t = (P.move bg w F x:ℂ)+s := by simp [s]
  rw [he,dist_add_left] at ht
  rw [he,move_fiber hg hs hp ha h] at hz
  rw [he,h₅ s ht hz]
end Corrects
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.BandSeed
section -- module Hilbert16.Flags.BandScene
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
public def scene (v : β → ℝ) : L.TargetFamily m B (Y := ι → ℂ) :=
  ⟨P.a,P.atHeight v,.inl P.far,by simpa only [atHeight,point_re] using P.lower,fun x i => bg i ∘ φ x,P.observed φ v⟩
public def buffered (v : β → ℝ) :=
  ∃ ε > 0,∀ᶠ x in m,P.atHeight v x ∈
    L.targetCore (P.a x) (fun i => bg i ∘ P.provision bg w F φ 3 x) B (Fin.last n) (1+ε)
variable {P bg w F φ} {c : ℝ} {g : β → ℂ → ℂ}
variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg (lift w) F c W₀)
  (ha : P.Data φ) (h : (P.solved hg hs hp).Corrects bg w F (translate φ w (P.move bg w F)) g)
include hg hs hp ha h
namespace Corrects
variable (v : β → ℝ)
variable {ψ : β → ℂ → ι → ℂ}
lemma branch_path (x : β) (z : ℂ) :
    ((proxy hg hs hp ha h)).path x z = φ x z + P.branchFn bg w F g x z • lift w := by
  simp only [branchFn,add_smul,← add_assoc];rfl
lemma seam_identity (d : ℕ) :
    ∀ᶠ x in m,P.provision bg w F φ d x ∘ ofReal =ᶠ[𝓝 (P.u x)] ((proxy hg hs hp ha h)).path x ∘ ofReal ∧
      P.landing bg w F φ x ∘ ofReal =ᶠ[𝓝 (P.u x)] ((proxy hg hs hp ha h)).path x ∘ ofReal := by
  filter_upwards [agrees hg hs hp ha h] with x hh
  constructor
  · filter_upwards [hh.agrees] with u hu
    rw [comp_apply,comp_apply,branch_path,provision,prolong,seed_axis,hu];rfl
  filter_upwards [hh.agrees_on.trans hh.agrees] with u hu
  rw [comp_apply,comp_apply,branch_path,landing,prolong]
  exact congrArg (fun a => φ x u + a • lift w) hu
lemma scene_reach (he : ∀ᶠ x in m,ψ x ∘ ofReal =ᶠ[𝓝 (P.u x)] ((proxy hg hs hp ha h)).path x ∘ ofReal) :
    ∀ᶠ x in m,(P.scene bg ψ v).Reaches bg x (lift ((P.solved hg hs hp).val x)) (lift (((proxy hg hs hp ha h)).jets 1 x)) := by
  let Q := P.solved hg hs hp
  have hx : ∀ᶠ x in m,∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift (Q.val x)) := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : L.dep i
    · exact (((analytic_lift y).continuousAt.tendsto.comp Q.near).eventually (hg i hi).eventually_analyticAt).mono fun _ h _ => h
    exact .of_forall fun _ hj => (hi hj).elim
  filter_upwards [hx,he,((proxy hg hs hp ha h)).regular,((proxy hg hs hp ha h)).value,((proxy hg hs hp ha h)).deriv 1 one_pos] with x hx he hd hv hi
  change ((proxy hg hs hp ha h)).path x (P.u x:ℂ) = lift (Q.val x) at hv
  have hu : (P.scene bg ψ v).place x = Flags.point (P.u x) (v x) := rfl
  rw [iteratedDeriv_one] at hi
  have hw : HasDerivAt (((proxy hg hs hp ha h)).path x) (lift (((proxy hg hs hp ha h)).jets 1 x)) (P.u x:ℂ) := hi ▸ hd.differentiableAt.hasDerivAt
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro i _
    rw [hu,point_re]
    exact congrArg _ (he.self_of_nhds.trans hv).symm
  intro i hi
  rw [hu,point_re]
  have ht := (hx i hi).differentiableAt.hasFDerivAt
  rw [← hv] at ht
  have hj := (ht.comp_hasDerivAt _ hw).comp_ofReal
  rw [hv] at hj
  exact hj.congr_of_eventuallyEq (he.fun_comp (bg i))
lemma provision_jets (d : ℕ) (hd : 0 < d) :
    (P.scene bg (P.provision bg w F φ d) v).TargetJets bg (((proxy hg hs hp ha h)).request v (((proxy hg hs hp ha h)).pose v (P.observed (translate φ w (P.move bg w F)) v) d) d) :=
  ⟨hd,.of_forall fun _ => rfl,(reaches hg hs hp ha h v d).mono (fun _ h => h.1.symm),
    scene_reach hg hs hp ha h v ((seam_identity hg hs hp ha h d).mono fun _ h => h.1)⟩
lemma landing_jets (d : ℕ) (hd : 0 < d) :
    (P.scene bg (P.landing bg w F φ) v).TargetJets bg (((proxy hg hs hp ha h)).request v (((proxy hg hs hp ha h)).chosen v (P.observed (translate φ w (P.move bg w F)) v)) d) :=
  ⟨hd,.of_forall fun _ => rfl,(reaches hg hs hp ha h v d).mono (fun _ h => h.2.symm),
    scene_reach hg hs hp ha h v ((seam_identity hg hs hp ha h d).mono fun _ h => h.2)⟩
end Corrects
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.BandScene
section -- module Hilbert16.Flags.BandLanding
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
public def Inside (v : β → ℝ) :=
  (∀ᶠ x in m,Safe (P.equation bg w F φ x) (P.atHeight v x)) ∧
    Tendsto (P.scene bg (P.landing bg w F φ) v).point m (L.interiorFilter bg (lift y)) ∧
    ∀ d,0 < d → ∃ Q : β → Gaussian.Request ι d,∃ C,Gaussian.Request.Receding Q y C m ∧
      (P.scene bg (P.landing bg w F φ) v).TargetJets bg Q
variable {P bg w F φ} {c : ℝ} {g : β → ℂ → ℂ}
section
variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg (lift w) F c W₀)
  (ha : P.Data φ) (h : (P.solved hg hs hp).Corrects bg w F (translate φ w (P.move bg w F)) g)
include hg hs hp ha h
namespace Corrects
variable {v : β → ℝ}
variable (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
include hb hv
lemma entry : ((proxy hg hs hp ha h)).accurate v (P.observed (translate φ w (P.move bg w F)) v) := accurate h _ (hb.moved w (P.real_solve hg hs hp).1) hv
end Corrects
end
variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hp : L.PivotProfile y bg (lift w) F c)
  (ha : P.Data φ) (h : (P.solved hg hs hp).Corrects bg w F (translate φ w (P.move bg w F)) g)
include hg hs hp ha h
namespace Corrects
variable {v : β → ℝ}
variable (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
include hb hv
theorem predicted (hc : P.buffered bg w F φ v) : ((proxy hg hs hp ha h)).Padded v (P.observed (translate φ w (P.move bg w F)) v) 3 := by
  obtain ⟨C,ht⟩ := entry hg hs hp ha h hb hv 3
  let X := P.scene bg (P.provision bg w F φ 3) v
  let Y := ((proxy hg hs hp ha h)).predictor v (P.observed (translate φ w (P.move bg w F)) v) 3
  have hr := ((proxy hg hs hp ha h)).recedes hg hs hp hv (((proxy hg hs hp ha h)).predicts ht)
  have hX := provision_jets hg hs hp ha h v 3 (by omega)
  have hY : Y.TargetJets bg _ := request_jets P.far _ hg hr (by omega)
  have hu : (Y.ord-X.ord) =O[m] (fun x => |(X.place x).im|^3) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [hX.target,hY.target] with x hx hy
    change ‖Y.ord x-X.ord x‖ ≤ _
    rw [← hx,← hy,sub_self,norm_zero,zero_mul]
  obtain ⟨ε,he,hc⟩ := hc
  refine ⟨ε/2,half_pos he,hX.compare (U := Y) hr hg hs rfl rfl hY.reach 0 hu (by positivity) (half_pos he) ?_⟩
  rw [show 1+ε/2+ε/2=1+ε by ring]
  exact hc
theorem inside (hc : P.buffered bg w F φ v) : P.Inside bg w F φ v := by
  have he := entry hg hs hp ha h hb hv
  have ht := predicted hg hs hp ha h hb hv hc
  have hq := ((proxy hg hs hp ha h)).capture_all hg hs hp hv he ht le_rfl
  refine ⟨safe hg hs hp ha h v hq,hq.interior.congr' ?_,fun d hd => ?_⟩
  · let X := P.scene bg (P.landing bg w F φ) v
    have hj := landing_jets hg hs hp ha h v 1 one_pos
    filter_upwards [hj.target,hj.reach] with x hx hr
    rw [hr.point,← hx];rfl
  obtain ⟨C,hC⟩ := ((proxy hg hs hp ha h)).chosen_close hg hs hp hv he ht d
  exact ⟨_,C,hC,landing_jets hg hs hp ha h v d hd⟩
end Corrects
omit h in
theorem Data.inside {v : β → ℝ} (hi : L.incoming y bg F) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
    (hc : P.buffered bg w F φ v) : P.Inside bg w F φ v := by
  obtain ⟨g,h⟩ := ha.branch hg hs hp hi
  exact Corrects.inside hg hs hp ha h hb hv hc
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.BandLanding
section -- module Hilbert16.Flags.TargetOpen
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {bg : Fin (n+1) → Y → ℂ} {a : α} {i : Fin (n+1)}
lemma joint_path_comp (ψ : ℂ → Y) :
    L.path a (fun j => bg j ∘ ψ) i = fun z => L.jointPath a bg i (z,ψ z) :=
  funext fun _ => (L.jointPath_at (fun _ _ => rfl) _).symm
public def Tight (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (z : ℂ) :=
  |z.im| * L.rate a b i z.re < 2 ∧ |(L.path a b i z).im| < Real.pi/2 ∧
    ∀ j ≤ i,¬L.dep j → AnalyticAt ℂ (L.path a (fun _ _ => 0) j) z
lemma Tight.core {b : Fin (n+1) → ℂ → ℂ} {z : ℂ} {ε : ℝ}
    (h : L.Tight a b i z) (hu : -B < z.re) (hm : ε < L.rate a b i z.re*L.cosine a b i z)
    (hr : ContinuousAt (L.rate a b i) z.re) (hp : ContinuousAt (L.path a b i) z) :
    L.targetCore a b B i ε ∈ 𝓝 z := by
  have hs := hr.comp continuous_re.continuousAt
  have hi := continuous_im.continuousAt.comp hp
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hu),
      (continuous_im.continuousAt.abs.mul hs).eventually (gt_mem_nhds h.1),
      hi.abs.eventually (gt_mem_nhds h.2.1),
      (hs.mul (Real.continuous_cos.continuousAt.comp hi)).eventually (lt_mem_nhds hm)] with w hu hs hi hm
  exact ⟨⟨hu.le,hs.le,hi.le⟩,hm.le⟩
namespace TargetFamily
variable {P : L.TargetFamily m B (Y := Y)} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot]
  {K : Set Y} (h : P.Attains bg K)
include h
theorem Attains.tight {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i ε) :
    ∀ᶠ x in m,L.Tight (P.anchor x) (P.background x) i (P.place x) := by
  obtain ⟨M,hm⟩ := h.control B
  let δ := (2-Real.pi/2)/4
  have hd : 0 < δ := by unfold δ; linarith [Real.pi_lt_four]
  have hf := h.forward_bounds (hc.mono fun _ hx => hx.1.2.1)
  obtain ⟨k,_,hk⟩ := P.front_estimate M 2 0 (le_refl i)
  filter_upwards [hm,h.rates,h.matchAt,(hk δ hd),P.front_strip M 2 i,hc,
    (hf.grows i).eventually_gt_atTop 0] with x hm hr he hk ha hc hu
  have hs : |(P.place x).im| ≤ 2/L.rate (P.anchor x) (h.test x) i (P.place x).re := by
    rw [hr,le_div_iff₀ hu]
    exact hc.1.2.1
  have hv := (hk _ hm ⟨hc.1.1,hs⟩).phase_error
  rw [he.1.path,hr] at hv
  let s := (P.path i x).im
  let t := (P.place x).im * P.speed i x
  have ht : |t| = |(P.place x).im| * P.speed i x := by unfold t; rw [abs_mul,abs_of_pos hu]
  have hv' : |t|-|s| ≤ δ*2 := by
    rw [abs_sub_comm] at hv
    exact (abs_sub_abs_le_abs_sub t s).trans (hv.trans (mul_le_mul_of_nonneg_left hc.1.2.1 hd.le))
  have hq : |s| < Real.pi/2 := by
    refine lt_of_le_of_ne hc.1.2.2 ?_
    intro he
    have hw : ε ≤ P.speed i x * Real.cos s := hc.2
    rw [← Real.cos_abs,he,Real.cos_pi_div_two,mul_zero] at hw
    exact hε.not_ge hw
  refine ⟨?_,hq,fun j hj hj' => ?_⟩
  · change |(P.place x).im| * P.speed i x < 2
    rw [← ht];unfold δ at hv';linarith [Real.pi_lt_four]
  have hh := (ha _ hm hc.1.1 _ hs).2.2 _ hj
  have he : L.path (P.anchor x) (h.test x) j = L.path (P.anchor x) (fun _ _ => 0) j :=
    funext fun z => L.free_path_independent _ _ _ z hj'
  rwa [point_re_im,he] at hh
end TargetFamily
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.TargetOpen
section -- module Hilbert16.Flags.ArcOpen
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable {P bg w F φ} {v : β → ℝ} {c : ℝ} [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg (lift w) F c W₀) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
include hg in
omit [l.NeBot] in
lemma near_background {q : β → ι → ℂ} (hq : Tendsto q m (𝓝 (lift y))) :
    ∀ᶠ x in m,∀ i,L.dep i → AnalyticAt ℂ (bg i) (q x) := by
  refine eventually_all.mpr fun i => ?_
  by_cases hh : L.dep i
  · exact (hq.eventually (hg i hh).eventually_analyticAt).mono fun _ h _ => h
  exact .of_forall fun _ hj => (hh hj).elim
include hv in
omit [l.NeBot] in
lemma Around.regular (hb : P.Around φ) :
    ∀ᶠ x in m,AnalyticAt ℂ (φ x) (P.atHeight v x) := by
  obtain ⟨r,hr,_,_,h⟩ := hb
  filter_upwards [h,hv.abs.eventually_le_const (by simpa using hr.1)] with x hx hv
  refine (hx _ ?_).1
  have he := DiscEstimate.vertical_norm (P.atHeight v x)
  simp only [atHeight,point_re,point_im] at he
  simpa only [Metric.mem_closedBall,dist_eq_norm,atHeight,he] using hv
section
variable (d : ℕ)
include hg hs hp hi ha hb hv
theorem Data.regionsAt (hd : 0 < d) :
    (∃ Q : β → Gaussian.Request ι d,∃ C,Gaussian.Request.Receding Q y C m ∧ ((P.scene bg (P.provision bg w F φ d) v)).TargetJets bg Q) ∧
    (∀ᶠ x in m,ContinuousAt ((P.provision bg w F φ d) x) (P.atHeight v x) ∧ ∀ i,ContinuousAt (L.rate (P.a x) (((P.scene bg (P.provision bg w F φ d) v)).background x) i) (P.u x)) := by
  obtain ⟨g,h⟩ := ha.branch hg hs hp hi
  let R := Corrects.proxy hg hs hp ha h
  obtain ⟨C,hC⟩ := Corrects.entry hg hs hp ha h hb hv d
  have hr := R.recedes hg hs hp hv (R.predicts hC)
  refine ⟨⟨_,C,hr,Corrects.provision_jets hg hs hp ha h v d (by omega)⟩,?_⟩
  have hq := ((analytic_lift y).continuousAt.tendsto.comp (P.solved hg hs hp).near).congr'
    (R.value.mono fun _ h => h.symm)
  have h₀ : L.Holo B 0 (fun _ _ => 0) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  filter_upwards [Corrects.agrees hg hs hp ha h,Corrects.seam_identity hg hs hp ha h d,
    hb.regular hv,R.regular,near_background hg hq,P.far.eventually (L.holomorphic_strip B 0 0 (Fin.last n)),P.lower]
    with x he hh ht ha hg hf hl
  refine ⟨ht.continuousAt.add ((he.continuous_seed d (point_re _ _)).smul continuousAt_const),fun i => ?_⟩
  have hj : AnalyticAt ℂ (L.jointPath (P.a x) bg i) ((P.u x:ℂ),R.path x (P.u x:ℂ)) := by
    refine L.jointPath_analytic (b := fun _ _ => 0) (fun j _ => hg j) (fun j _ _ => ?_)
    simpa only [point_zero] using (hf _ h₀ _ hl 0 (by simp)).2.2 j (Fin.le_last _)
  have hv : AnalyticAt ℝ (L.realPath (P.a x) (((P.scene bg (P.provision bg w F φ d) v)).background x) i) (P.u x) := by
    have hd : AnalyticAt ℂ (fun z => L.jointPath (P.a x) bg i (z,R.path x z)) (P.u x:ℂ) :=
      hj.comp_of_eq (analyticAt_id.prod ha) rfl
    have hr := (reCLM.analyticAt _).comp ((hd.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt (P.u x)))
    refine hr.congr ?_
    filter_upwards [hh.1] with u he
    change _ = (L.path (P.a x) (fun j => bg j ∘ (P.provision bg w F φ d) x) i u).re
    rw [joint_path_comp]
    exact congrArg (fun a => (L.jointPath (P.a x) bg i (u,a)).re) he.symm
  exact hv.deriv.continuousAt
end
include hg hs hp hi ha hb hv
theorem Data.padded_open (hc : P.buffered bg w F φ v) : ∃ ε > 0,∀ᶠ x in m,
    L.Tight (P.a x) (((P.scene bg (P.provision bg w F φ 3) v)).background x) (Fin.last n) (P.atHeight v x) ∧
    L.targetCore (P.a x) (((P.scene bg (P.provision bg w F φ 3) v)).background x) (B+1) (Fin.last n) (1+ε) ∈ 𝓝 (P.atHeight v x) := by
  obtain ⟨ε,he,hc⟩ := hc
  obtain ⟨⟨Q,C,hr,hQ⟩,ht⟩ := ha.regionsAt hg hs hp hi hb hv 3 (by omega)
  obtain ⟨U⟩ := hQ.attains hr hg hs univ_mem
  have hu := U.tight (ε := 1+ε) (by linarith) hc
  refine ⟨ε/2,half_pos he,?_⟩
  filter_upwards [hc,ht,hu,near_background hg (hr.target_limit.congr' hQ.target)] with x hc ht hu hj
  have h₀ : (P.atHeight v x).re = P.u x := point_re _ _
  change L.Tight (P.a x) (((P.scene bg (P.provision bg w F φ 3) v)).background x) (Fin.last n) (P.atHeight v x) at hu
  refine ⟨hu,hu.core (by linarith [hc.1.1]) (lt_of_lt_of_le (by linarith) hc.2) ?_ ?_⟩
  · rw [h₀];exact ht.2 _
  change ContinuousAt (L.path (P.a x) (fun j => bg j ∘ (P.provision bg w F φ 3) x) _) _
  rw [joint_path_comp]
  exact (L.jointPath_analytic (fun j _ => hj j) hu.2.2).continuousAt.comp_of_eq (continuousAt_id.prodMk ht.1) rfl
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.ArcOpen
section -- module Hilbert16.Flags.ArcLocal
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable {γ : Type} {q : Filter γ} {π : γ → β}
public def reindex (hπ : Tendsto π q m) : L.ArcCenters q B y :=
  ⟨P.a ∘ π,P.far.comp hπ,P.u ∘ π,hπ.eventually P.lower,P.val ∘ π,P.near.comp hπ⟩
lemma Data.reindex {P : L.ArcCenters m B y} {φ : β → ℂ → ι → ℂ} (ha : P.Data φ) (hπ : Tendsto π q m) :
    (P.reindex hπ).Data (φ ∘ π) :=
  ⟨hπ.eventually ha.analytic,hπ.eventually ha.real,hπ.eventually ha.center,fun j hj => (ha.negligible j hj).comp hπ⟩
lemma Around.reindex {P : L.ArcCenters m B y} {φ : β → ℂ → ι → ℂ} (ha : P.Around φ) (hπ : Tendsto π q m) :
    (P.reindex hπ).Around (φ ∘ π) := by
  obtain ⟨r,hr,K,hK,h⟩ := ha
  exact ⟨r,hr,K,hK,hπ.eventually h⟩
omit [Fintype ι] in
lemma re_hover (v : β → ℝ) : Tendsto (Prod.map id re) (hover m (P.atHeight v)) (hover m P.u) := by
  have he : re ∘ P.atHeight v = P.u := funext fun _ => point_re _ _
  simpa only [he] using hover.map (m := m) (z := P.atHeight v) continuous_re
variable {P bg w F φ} {v : β → ℝ} {c : ℝ} [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hp : L.PivotProfile y bg (lift w) F c) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
include hg hs hp hi ha hb hv
theorem Data.safe_local (hc : P.buffered bg w F φ v) :
    ∀ᶠ x in m,∀ᶠ s in 𝓝 (P.atHeight v x),Safe ((P.equation bg w F φ) x) s := by
  let G := ha.nearby.reindex (P.re_hover v)
  let ψ := φ ∘ (Prod.fst : β × ℂ → β)
  let t := im ∘ (Prod.snd : β × ℂ → ℂ)
  have hψ : G.Data ψ := ha.localizes.reindex (P.re_hover v)
  have hψ' : G.Around ψ := (hb.localizes ha).reindex (P.re_hover v)
  have ht : Tendsto t (hover m (P.atHeight v)) (𝓝 0) := by
    refine hover.nearby (g := fun _ => im) (.of_forall fun _ => continuous_im.continuousAt) ?_
    exact hv.congr' (.of_forall fun _ => (point_im _ _).symm)
  have hpoint (p : β × ℂ) : G.atHeight t p = p.2 := point_re_im _
  obtain ⟨ε,he,hh⟩ := ha.padded_open hg hs hp hi hb hv hc
  have hr : G.buffered bg w F ψ t := by
    refine ⟨ε,he,hover.every.mpr ?_⟩
    filter_upwards [hh] with x hx
    filter_upwards [hx.2] with s hs
    rw [hpoint]
    exact hs
  have hu := (hψ.inside hg hs hp hi hψ' ht hr).1
  filter_upwards [hover.every.mp hu] with x hx
  filter_upwards [hx] with s hs
  rw [hpoint] at hs
  exact hs
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.ArcLocal
section -- module Hilbert16.Flags.ArcHolomorphic
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable {P bg w F φ} {v : β → ℝ} {c : ℝ} [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hp : L.PivotProfile y bg (lift w) F c) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
include hg hs hp hi ha hb hv
theorem Data.holomorphic (hc : P.buffered bg w F φ v) :
    ∀ᶠ x in m,AnalyticAt ℂ (BandRoot.solve ((P.equation bg w F φ) x)) (P.atHeight v x) ∧
      AnalyticAt ℂ (P.landing bg w F φ x) (P.atHeight v x) ∧
        ∀ᶠ z in 𝓝 (P.atHeight v x),(P.equation bg w F φ) x (z,BandRoot.solve ((P.equation bg w F φ) x) z) = 0 := by
  obtain ⟨g,h⟩ := ha.branch hg hs hp hi
  obtain ⟨ε,_,ht⟩ := ha.padded_open hg hs hp hi hb hv hc
  obtain ⟨_,hu,hr⟩ := ha.inside hg hs hp hi hb hv hc
  obtain ⟨Q,C,hh,hQ⟩ := hr 1 one_pos
  have hh := near_background hg (hh.target_limit.congr' hQ.target)
  filter_upwards [ha.safe_local hg hs hp hi hb hv hc,ht,hu.eventually hp.analytic,(hp.speed.comp hu).eventually_ne hp.unit,
    hh,hQ.reach,Corrects.agrees hg hs hp ha h,hb.regular hv] with x hq ht hf hd hg he hG hx
  let z := P.atHeight v x
  let r := BandRoot.solve ((P.equation bg w F φ) x) z
  let J := fun t : ℂ × ℂ => (t.1,φ x t.1 + t.2 • lift w)
  have hj : AnalyticAt ℂ J (z,r) := analyticAt_fst.prod ((hx.comp_of_eq analyticAt_fst rfl).add (analyticAt_snd.smul analyticAt_const))
  have hpoint : L.jointPoint bg (P.a x) (J (z,r)) = ((P.scene bg (P.landing bg w F φ) v)).point x := he.point.symm
  have hd' : AnalyticAt ℂ ((P.equation bg w F φ) x) (z,r) := by
    have hb : AnalyticAt ℂ (L.jointPoint bg (P.a x)) (J (z,r)) :=
      L.jointPoint_analytic bg hg (fun j => ht.1.2.2 j (Fin.le_last j))
    exact hf.comp_of_eq (hb.comp hj) hpoint
  let t := L.jointPoint bg (P.a x) (z,φ x z)
  have ht' (s : ℂ) : L.trialPoint bg (lift w) t s = L.jointPoint bg (P.a x) (J (z,s)) := L.joint_trial bg (lift w) _ _ _ s
  have he : (fun s => (P.equation bg w F φ) x (z,s)) = L.trialField bg (lift w) F t := funext fun s => congrArg F (ht' s).symm
  have hh : deriv (fun s => (P.equation bg w F φ) x (z,s)) r ≠ 0 := by
    have hg' := L.trial_deriv bg (lift w) (F := F) (w := t) (t := r)
      (by rw [ht',hpoint];exact hg) (by rw [ht',hpoint];exact hf)
    rw [he,hg'.deriv,ht',hpoint];exact hd
  have hu : z.re = P.u x := point_re _ _
  have hg := (hu.symm ▸ hG).holomorphic hd' hh hq
  exact ⟨hg,hx.add (hg.smul analyticAt_const),hq.mono fun _ h => h.2.1⟩
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.ArcHolomorphic
section -- module Hilbert16.Flags.FlankDefect
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Expansion
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {A B U p : ℝ} {i : Fin (n+1)} {J : Set Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma sideTail_center {D : Tree n Y (q+1)} (hl : D.Legal J) (i : Fin (n+1)) :
    sideTail i D.trim 0 = D.root-(D.next 0).root := by
  unfold sideTail
  rw [Tree.trim_root,Finset.sum_eq_single 0]
  · simp only [sidePiece,Tree.trim_center,Tree.trim_root,neg_zero]
    have ht : weight (coord i : Point n Y → ℂ) 0 = 1 := by simp [weight,funext_iff]
    rw [ht,one_mul]
  · intro t ht hn
    have hs := Support.mem_cut.mp ht
    exact (hn (le_antisymm hs.2 hs.1.2)).elim
  intro h
  have hh : 0 ∉ D.trim.support.set := fun ht => h (Support.mem_cut.mpr ⟨ht,le_rfl⟩)
  rw [sidePiece,hl.trim.unroll.1 0 hh,Tree.zero_root,mul_zero]
theorem Development.flank_gap [NormedSpace ℝ Y] {D : Tree n Y (n+1)} {bg : Fin (n+1) → Y → ℂ}
    (h : L.Development bg J D) (hv : D.Cleared J 0) (hc : IsCompact J) :
    ∃ k,∀ᶠ A in atTop,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
      (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord →
      Decays (T.flank (Fin.last n) k) (T.re (Fin.last n)) (T.eval ord D.root-T.eval ord (D.next 0).root) := by
  obtain ⟨c,hc,C,hC⟩ := ((h.trim hv).side.1 J Subset.rfl hc).surplus 0
  rw [sideTail_center h.legal] at hC
  obtain ⟨k,hk⟩ := hC
  refine ⟨k,?_⟩
  filter_upwards [hk] with A ha β m _ B U p T ord K hi
  exact ⟨c,hc,C,ha T hi⟩
namespace Moving
variable {drift : Option ℝ} {T : L.Moving m A B U p drift} {G : β × ℂ → ℂ} {k d : ℕ} {ε : ℝ}
lemma decay_flank_later (h : Decays (T.flank i k) (T.re i) G) (hk : k ≤ d) :
    Decays (T.flank i d) (T.re i) G := by
  obtain ⟨c,hc,C,h⟩ := h
  exact ⟨c,hc,C,h.filter_mono (T.flank_later _ hk)⟩
theorem decay_flank_height (h : Decays (T.flank i k) (T.re i) G) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.flank i k,‖G x‖ ≤ ε*|x.2.im|^N := by
  obtain ⟨c,hc,C,h⟩ := h
  have hl := T.flank_le i k
  have ht := ((T.re_large i k).mono_left hl).eventually_ge_atTop ((C-Real.log ε)/(c/2))
  filter_upwards [ht,h,T.flank_out i k ⟨one_pos,le_rfl⟩,(T.here _ _).filter_mono hl,
    (T.height_bound i k N (half_pos hc)).filter_mono hl] with x ht h hf hx hb
  have hu := (T.back _ _).le.trans hx.2
  have hw : 1/4 ≤ (T.D x.1).breadth i x.2 := le_of_not_gt fun hv => hf ((T.D x.1).small_core hu hv)
  have hh := hb ((by norm_num : (1:ℝ)/8 ≤ 1/4).trans hw)
  rw [div_le_iff₀ (half_pos hc)] at ht
  refine h.trans ((Real.exp_le_exp.mpr (show C-c*T.re i x ≤ Real.log ε - (c/2)*T.re i x by linarith)).trans ?_)
  rw [Real.exp_sub,Real.exp_log he,div_le_iff₀ (Real.exp_pos _),mul_assoc]
  exact le_mul_of_one_le_right he.le hh
end Moving
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FlankDefect
section -- module Hilbert16.Flags.WideTaylor
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.DiscEstimate
variable {f g : ℂ → ℂ} {ε δ : ℝ} {N : ℕ} {z : ℂ}
lemma TinyJet.error (h : TinyJet f N ε z) (he : f =ᶠ[𝓝 (z.re:ℂ)] g)
    (hd : 0 ≤ δ) (ht : ‖g z-f z‖ ≤ δ*|z.im|^N) : TinyJet g N (ε+δ) z := by
  refine ⟨h.analytic.congr he,fun k hk => ?_,?_⟩
  · rw [← he.iteratedDeriv_eq]
    exact (h.coeff k hk).trans (le_add_of_nonneg_right hd)
  simp only [poly,← he.iteratedDeriv_eq]
  rw [add_comm ε δ,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f z) _).trans (add_le_add ht h.taylor)
end Hilbert16.Flags.DiscEstimate
namespace Hilbert16.Flags.Layout.Moving
open DiscEstimate Expansion
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {i : Fin (n+1)} {k : ℕ} {v ε : ℝ} {F G : β × ℂ → ℂ} [m.NeBot]
public def Traced (G : β × ℂ → ℂ) (N : ℕ) (ε : ℝ) (x : β × ℂ) :=
  AnalyticAt ℂ (sectionAt x.1 G) (x.2.re:ℂ) → TinyJet (sectionAt x.1 G) N ε x.2
lemma CenterExtension.exterior (h : T.CenterExtension i k v 0 G F) (hv : 0 < v) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points (k+1) (T.zone i),
      (T.divisionCost 0 x)^N * ‖F x‖ ≤ ε/2 → ‖G x-F x‖ ≤ ε/2*|x.2.im|^N → Traced G N ε x := by
  refine T.every.mpr ?_
  filter_upwards [T.every.mp (h.damping hv N (half_pos he)),T.every.mp h.germ] with x hd hg z hz hu hval hdiff ha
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
  rw [← add_halves ε]
  refine TinyJet.error (f := sectionAt x F) ?_ hs (half_pos he).le hdiff
  refine tiny_disc (g.radius_pos hp) (g.radius_one hp) (half_pos he).le hf ?_ ?_
  · intro w hw
    obtain ⟨hw',hw,hb⟩ := D.divided_disc (T.back k x).le hh hw
    obtain ⟨hF,hG,hΔ⟩ := hd w hw hw'
    have hc := pow_le_pow_left₀ hcost hb N
    exact ⟨hF,(mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans hG,
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans hΔ⟩
  have hb := g.disc_cost hp hp (by simpa using (g.radius_pos hp).le)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcost hb N) (norm_nonneg _)).trans hval
lemma CenterExtension.higher (h : T.CenterExtension i k v 0 G F) (hv : 0 < v)
    (hi : i ≠ 0) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points (k+1) (T.zone i),‖G x-F x‖ ≤ ε/2*|x.2.im|^N → Traced G N ε x := by
  have hl : T.points (k+1) (T.zone i) ≤ T.points k (T.core 0 1) := by
    refine T.points_le (by omega) ?_
    exact (T.here _ _).mono fun x hx => (T.D x.1).core_nested (Fin.pos_iff_ne_zero.mpr hi) ((T.D x.1).zone_sector _ hx.1)
  filter_upwards [h.exterior hv N he,(h.damping hv N (half_pos he)).filter_mono hl] with x he hd
  exact he hd.2.1
omit [m.NeBot] in
lemma division_decay {q : Filter (β × ℂ)} (hq : q ≤ T.points k (T.zone i))
    (hd : Decays q (T.re i) G) (N : ℕ) (he : 0 < ε) : ∀ᶠ x in q,(T.divisionCost i x)^N * ‖G x‖ ≤ ε := by
  obtain ⟨c,hc,C,hd⟩ := hd
  have ht := (T.division_absorbed i k N hc (div_pos he (Real.exp_pos C))).filter_mono hq
  filter_upwards [hd,ht] with x hd ht
  rw [le_div_iff₀ (Real.exp_pos _)] at ht
  rw [show C-c*T.re i x = -c*T.re i x+C by ring,Real.exp_add] at hd
  rw [mul_assoc] at ht
  exact (mul_le_mul_of_nonneg_left hd (pow_nonneg (T.division_nonneg _ _) _)).trans ht
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.WideTaylor
section -- module Hilbert16.Flags.OuterExtension
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {i : Fin (n+1)} {k d : ℕ} {G : β × ℂ → ℂ} {δ : ℝ}
  [m.NeBot] {μ : Fin (n+1) → ℝ} {c c' : ℂ} {Y : Type} [Zero Y]
  {R : β → TestPath.Bands Y} {w : List ℝ}
theorem Leaf.extend_outer (hl : T.Leaf R μ c c' i w d) (hh : ∀ j,j ≠ 0 → μ j = 0)
    (h : T.Expands R) (hg : T.Passable R i k w G) (hd : T.ThinDefect k (T.zone i) G)
    (hi : i ≠ 0) (hδ : δ ∈ Ioc (0:ℝ) 1) :
    ∃ F,T.CenterExtension i (k+d) (μ 0) c G F ∧ F =ᶠ[T.points (k+d) (T.core i δ)] G ∧
      F =ᶠ[T.flank i (k+d)] child R w 0 := by
  cases hl with
  | terminal => exact (hi rfl).elim
  | step i w I hi hb d ht =>
    obtain ⟨ε,he,hP⟩ := ((TestPath.small_parameters (by linarith [hδ.1] : 0 < δ/4)).and
      (hg.advance_eventually hi hb h)).exists
    have he' : ε ∈ Ioc (0:ℝ) (1/4) := ⟨he.1,by linarith [hδ.2,he.2]⟩
    have hz : weight (T.Z i) (μ i) = 1 := by ext x;simp [weight,hh i hi]
    rw [hz,one_mul] at hP
    have hd := hd.patch he' hP.regular.costs (by omega)
    obtain ⟨F,hF⟩ := ht.extend_center hh h hP hd
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega]
    let j := k+3*I.card+1+d
    have hf : F =ᶠ[T.points j (T.sector i)] T.patch i ε G (child R w (μ i)) :=
      (hF.germ.filter_mono (sector_in_core hi)).mono fun _ h => h.eq_of_nhds
    refine ⟨F,⟨hF.smooth,hF.defect,hF.limit,?_⟩,?_,?_⟩
    · filter_upwards [hF.germ.filter_mono (T.inner hi _),T.here _ _] with x hf hx
      exact hf.trans (T.patch_germ he' ((T.back _ _).trans_le hx.2) hx.1)
    · filter_upwards [hf.filter_mono (T.core_sector _ _ hδ),T.here _ _] with x hf hx
      obtain ⟨hu,hm⟩ := ((T.D x.1).core_iff hδ).mp hx.1
      have hB : T.blend i ε x = 1 :=
        ((T.D x.1).blend_one (TestPath.full he') hu ((T.back _ _).trans_le hx.2) (by linarith [he.2,hδ.1])).eq_of_nhds
      exact hf.trans (T.patch_inner hB)
    rw [hh i hi] at hf
    exact (hf.filter_mono ((T.flank_le _ _).trans (T.sectors _ _))).trans (T.flank_patch _ _ (TestPath.full he'))
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.OuterExtension
section -- module Hilbert16.Flags.LeafTrace
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {i : Fin (n+1)} {k d : ℕ} {G : β × ℂ → ℂ} {δ : ℝ}
  [m.NeBot] {μ : Fin (n+1) → ℝ} {c c' : ℂ} {Y : Type} [Zero Y]
  {R : β → TestPath.Bands Y} {w : List ℝ}
public def FastTail (T : L.Moving m A B U p) (R : β → TestPath.Bands Y) (i : Fin (n+1)) (k : ℕ)
    (w : List ℝ) (G : β × ℂ → ℂ) :=
  Decays (T.flank i k) (T.re i) (if i=0 then G else G-child R w 0)
variable {ε : ℝ}
lemma Leaf.base_damping (hl : T.Leaf R μ 0 c' 0 w d) (hv : 0 < μ 0)
    (h : T.Expands R) (hg : T.Passable R 0 k w G) (hs : T.FastTail R 0 k w G)
    (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points (k+d) (T.zone 0),(T.divisionCost 0 x)^N * ‖G x‖ ≤ ε := by
  rw [FastTail,if_pos rfl] at hs
  refine T.flank_join (division_decay (T.flank_le _ _) (decay_flank_later hs (by omega)) N he) (fun δ hδ => ?_)
  have hn := hl.fixed_margin h hg hδ
  rw [T.factors_zero] at hn
  refine division_decay (T.core_zone _ _ hδ) ⟨_,hv,0,?_⟩ N he
  filter_upwards [hn.norm.eventually_le_const (by simp : ‖(0:ℂ)‖<1)] with x hx
  rw [zero_sub,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  simpa only [Pi.mul_apply,norm_mul,norm_weight,re] using hx
theorem Leaf.whole_trace (hl : T.Leaf R μ 0 c' i w d) (hh : ∀ j,j ≠ 0 → μ j = 0) (hv : 0 < μ 0)
    (h : T.Expands R) (hg : T.Passable R i k w G) (hd : T.ThinDefect k (T.zone i) G)
    (hs : T.FastTail R i k w G) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points (k+d+1) (T.zone i),Traced G N ε x := by
  by_cases hi : i=0
  · subst i
    have hn := hl.normalized h hg
    rw [T.factors_zero] at hn
    have hF : T.CenterExtension 0 (k+d) (μ 0) 0 G G :=
      ⟨(hg.later (by omega)).regular,hd.restrict (T.later (by omega)),hn.2,.of_forall fun _ => .rfl⟩
    filter_upwards [hF.exterior hv N he,(hl.base_damping hv h hg hs N (half_pos he)).filter_mono (T.later (Nat.le_succ _))]
      with x hF hu
    exact hF hu (by rw [sub_self,norm_zero];positivity)
  rw [FastTail,if_neg hi] at hs
  refine T.flank_join ?_ fun δ hδ => ?_
  · obtain ⟨F,hF,_,heq⟩ := hl.extend_outer hh h hg hd hi ⟨one_pos,le_rfl⟩
    have hG := decay_flank_height (decay_flank_later hs (show k ≤ k+d+1 by omega)) N (half_pos he)
    filter_upwards [(hF.higher hv hi N he).filter_mono (T.flank_le _ _),
      heq.filter_mono (T.flank_later _ (Nat.le_succ _)),hG] with x hF heq hG
    rw [heq] at hF
    exact hF hG
  obtain ⟨F,hF,heq,_⟩ := hl.extend_outer hh h hg hd hi hδ
  filter_upwards [(hF.higher hv hi N he).filter_mono (T.core_zone _ _ hδ),
    heq.filter_mono (T.later (Nat.le_succ _))] with x hF heq
  exact hF (by rw [heq,sub_self,norm_zero];positivity)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.LeafTrace
section -- module Hilbert16.Flags.BandTrace
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Expansion
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {A B U p : ℝ} {J K : Set Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {D : Tree n Y (n+1)} {bg : Fin (n+1) → Y → ℂ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {k : ℕ}
lemma Moving.fastTail_bands (hv : D.Cleared J 0) (hz : EqOn D.centerValue 0 J)
    (hi : T.Inputs bg J K ord)
    (hg : Decays (T.flank (Fin.last n) k) (T.re (Fin.last n)) (T.eval ord D.root-T.eval ord (D.next 0).root)) :
    T.FastTail (T.bands ord J D) (Fin.last n) k [] (T.eval ord D.root) := by
  unfold FastTail
  split
  · rename_i h
    have hh : n = 0 := congrArg Fin.val h
    subst n
    have hn : (D.next 0).Null J := hv.next.zero_terminal hz
    have he : T.eval ord (D.next 0).root =ᶠ[T.flank (Fin.last 0) k] 0 := by
      filter_upwards [hi.band.mem.filter_mono ((T.flank_le 0 k).trans (T.later (Nat.zero_le k)))] with x hx
      cases hu : D.next 0 with
      | pair G =>
        rw [hu] at hn
        exact hn [] _ (hi.subset hx) _
    obtain ⟨c,hc,C,hg⟩ := hg
    refine ⟨c,hc,C,?_⟩
    filter_upwards [hg,he] with x hx he
    simpa only [Pi.sub_apply,he,Pi.zero_apply,sub_zero] using hx
  rw [show child (T.bands ord J D) [] 0 = T.eval ord (D.next 0).root by
    cases D with | step F S H => exact (T.match_bands (.step F S H) J ord).child 0]
  exact hg
variable [NormedSpace ℝ Y]
theorem Development.band_trace (h : L.Development bg J D) (hv : D.Cleared J 0)
    (hz : EqOn D.centerValue 0 J) (hc : IsCompact J) :
    ∃ s,∀ᶠ A in atTop,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
      (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord →
      ∀ N : ℕ,∀ ε > 0,∀ᶠ x in T.points s (T.zone (Fin.last n)),Moving.Traced (T.eval ord D.root) N ε x := by
  obtain ⟨v,hv',d,hd⟩ := h.legal.slowest_gap hv hz
  obtain ⟨a,ha⟩ := h.tree.fits
  obtain ⟨b,hb⟩ := h.flank_gap hv hc
  let k := max a b
  refine ⟨k+(d+1),?_⟩
  filter_upwards [ha,hb] with A ha hb β m _ B U p T ord K hi N ε he
  let W := T.delay k
  let R := W.bands ord J D
  have hW := hi.delay k
  have hf := ha.later (le_max_left a b) T hi
  have hg : W.Passable R (Fin.last n) 0 [] (W.eval ord D.root) := by
    refine ⟨by simp,Eventually.of_forall fun _ => trivial,hf.1.whole,?_⟩
    rw [(W.match_bands D J ord).root]
    exact .of_forall fun _ _ _ _ => rfl
  have hs : W.FastTail R (Fin.last n) 0 [] (W.eval ord D.root) := by
    refine Moving.fastTail_bands hv hz hW ?_
    rw [T.delay_flank,add_zero]
    exact Moving.decay_flank_later (hb T hi) (le_max_right a b)
  have hh : ∀ σ, W.Lateral ((0 : Y → ℂ) ∘ ord) σ 0 :=
    fun _ => Eventually.of_forall fun _ => tendsto_const_nhds
  have hD := hg.regular.costs.thin_defect
  rw [W.annulus_last] at hD
  have ht := (hf.leaf h.legal hW.subset hW.band hh hd).whole_trace
    (fun j hj => by rw [Exponent.slowest_axis,if_neg hj]) (by rw [Exponent.slowest_axis,if_pos rfl];exact hv')
    (ha.expands h.legal hW) hg hD hs N he
  rw [zero_add,T.delay_points] at ht
  exact ht
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.BandTrace
section -- module Hilbert16.Flags.ZoneJets
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer DiscEstimate
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
namespace Moving
variable {i : Fin (n+1)} {k s : ℕ} {G F : β × ℂ → ℂ}
lemma at_ray {S : β → Set ℂ} {P : β × ℂ → Prop} (h : ∀ᶠ x in T.points k (T.core i 1),P x) (hk : k < s) :
    ∀ᶠ x in T.points s S,∀ᶠ w in 𝓝 (x.2.re:ℂ),P (x.1,w) := by
  refine T.every.mpr ?_
  filter_upwards [T.every.mp h] with x hx z hz hs
  have hv := (T.stage_mono (show k+1 ≤ s by omega) _).trans hs
  rw [T.shift] at hv
  have hp : -B ≤ z.re := (T.back _ _).le.trans hs
  filter_upwards [closedBall_mem_nhds (z.re:ℂ) (((T.D x).logRate i).radius_pos hp)] with w hw
  obtain ⟨hw,hh,_⟩ := (T.D x).divided_disc (T.back k x).le (by linarith) hw
  exact hx w hh hw
lemma transfer_zone_jet [m.NeBot] {N : ℕ} {ε : ℝ}
    (he : G =ᶠ[T.points k (T.zone i)] F) (hk : k < s)
    (h : ∀ᶠ x in T.points s (T.zone i),TinyJet (sectionAt x.1 G) N ε x.2) :
    ∀ᶠ x in T.points s (T.zone i),TinyJet (sectionAt x.1 F) N ε x.2 := by
  filter_upwards [h,at_ray (he.filter_mono (T.core_zone _ _ ⟨one_pos,le_rfl⟩)) hk,he.filter_mono (T.later hk.le)] with x h hh he
  exact h.congr hh he
end Moving
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {D : Tree n Y (n+1)}
  {y : Y} {F : Point n Y → ℂ} {g : Y → ℂ}
public def ZoneJets (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : Y)
    (F : Point n Y → ℂ) (g : Y → ℂ) : Prop :=
  ∃ J ∈ 𝓝 y,∃ s,∀ᶠ A in atTop,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
    (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord →
      ∀ N : ℕ,∀ ε > 0,∀ᶠ x in T.points s (T.zone (Fin.last n)),
        TinyJet (Moving.sectionAt x.1 (T.eval ord F - g ∘ ord)) N ε x.2
theorem Development.zone_jets [IsScalarTower ℝ ℂ Y] [ProperSpace Y] (h : L.Development bg J D) (hc : D.Cleared J 0)
    (hj : J ∈ 𝓝 y) : L.ZoneJets bg y D.root D.centerValue := by
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hj
  let K := closedBall y r
  let E := D.eraseAt le_rfl 0
  have hK := h.restrict hh
  have hE : L.Development bg K E := hK.plus (Development.atom _ ((hK.legal.analytic_array _).neg))
  have h₀ : EqOn E.centerValue 0 K := by rw [Tree.center_array,Tree.eraseAt_coeff];exact fun _ _ => rfl
  have hv : E.Cleared K 0 := (hc.mono hh).erase le_rfl
  obtain ⟨k,hk⟩ := hE.band_trace hv h₀ (isCompact_closedBall _ _)
  obtain ⟨d,hd⟩ := hE.tests
  let s := k+d+1
  refine ⟨K,closedBall_mem_nhds _ hr,s,?_⟩
  filter_upwards [hk,hd] with A hk hd β m _ B U p T ord O hi N ε he
  have hF := hk T hi N ε he
  have hg := (hd T hi).hol
  rw [T.delay_points,add_zero] at hg
  have hu := T.core_zone (Fin.last n) d ⟨one_pos,le_rfl⟩
  have hw := hu.trans (T.later (Nat.zero_le d))
  have hZ := eventually_all.mpr fun j => (T.Z_hol (Fin.le_last j) 0).filter_mono (T.sectors 0 _)
  have hb := hi.band.higher (Fin.zero_le (Fin.last n))
  have ha : ∀ᶠ x in T.points d (T.core (Fin.last n) 1),AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord E.root)) x.2 := by
    filter_upwards [hg.filter_mono hu,hZ.filter_mono hw,hb.hol.filter_mono hw] with x ha hz ho
    exact ha.comp_of_eq ((AnalyticAt.pi hz).prod ho) rfl
  have ht : T.eval ord E.root = T.eval ord D.root-D.centerValue ∘ ord := by
    rw [show E.root = _ from Tree.erase_zero_root D le_rfl];rfl
  rw [← ht]
  filter_upwards [hF.filter_mono (T.later (show k ≤ s by unfold s;omega)),Moving.at_ray ha (show d < s by unfold s;omega)]
    with x hF ha
  exact hF ha.self_of_nhds
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ZoneJets
section -- module Hilbert16.Flags.ZoneInputs
noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer Gaussian
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  (L : Layout f l n) {B C A p : ℝ} (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
public structure TargetFamily.BufferedZone {L : Layout f l n} (P : L.TargetFamily m B (Y := ι → ℂ))
    (A : ℝ) (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
    (Q : β → Gaussian.Request ι d) (C p : ℝ) : Prop where
  jets : P.TargetJets bg Q
  recedes : Gaussian.Request.Receding Q y C m
  order : 2 ≤ p
  zone : ∀ᶠ x in m,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p (Fin.last n)
  far : Tendsto P.anchor m l
public def zoneFilter (A : ℝ) : Filter (Point n (ι → ℂ)) where
  sets := {s | ∀ {β : Type} {m : Filter β} [m.NeBot] {d : ℕ} {B C p : ℝ}
    (P : L.TargetFamily m B (Y := ι → ℂ)) {Q : β → Gaussian.Request ι d}, P.BufferedZone A y bg Q C p →
      ∀ᶠ x in m,P.point x ∈ s}
  univ_sets  := @fun _ _ _ _ _ _ _ _ _ _ => univ_mem
  sets_of_superset  := @fun _ _ h he _ _ _ _ _ _ _ P _ hP => (h P hP).mono fun _ hx => he hx
  inter_sets  := @fun _ _ h g _ _ _ _ _ _ _ P _ hP => (h P hP).and (g P hP)
lemma zone_ordinary (A : ℝ) : Tendsto Prod.snd (L.zoneFilter y bg A) (𝓝 (lift y)) :=
  @fun _ h _ _ _ _ _ _ _ _ _ hp => (hp.recedes.target_limit.congr' hp.jets.target).eventually h
variable {L y bg} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {Q : β → Gaussian.Request ι d} (h : P.BufferedZone A y bg Q C p)
include h in
lemma TargetFamily.BufferedZone.arrives : Tendsto P.point m (L.zoneFilter y bg A) := by
  rcases m.eq_or_neBot with hm|hm
  · simp [hm]
  exact fun _ hs => hs P h
variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
include hg hs
include h in
lemma TargetFamily.BufferedZone.testing [m.NeBot] {M : ℝ} (hM : L.Fixed M) (hA : M ≤ A)
    {J : Set (ι → ℂ)} (hj : J ∈ 𝓝 (lift y)) (k : ℕ) :
    ∃ K,∃ T : P.Tested bg J K k A p p,T.line = fun z => (Q z.1).path y 1 0 z.2 := by
  obtain ⟨r,hr,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hj
  obtain ⟨S,hS⟩ := h.jets.attains_line h.recedes hg hs (Metric.closedBall_mem_nhds _ hr)
  obtain ⟨T,hT⟩ := S.tested_fixed hM hA (isCompact_closedBall _ _) hK k ⟨h.order,le_rfl⟩
  exact ⟨_,T,hT.trans hS⟩
theorem LocalSigned.zone_analytic {D : Tree n (ι → ℂ) (n+1)} (h : L.LocalSigned bg (lift y) D) :
    ∀ᶠ A in atTop,∀ᶠ w in L.zoneFilter y bg A,AnalyticAt ℂ D.root w := by
  obtain ⟨M,hM⟩ := L.exists_fixed
  obtain ⟨J,hj,hD⟩ := h
  obtain ⟨k,hk⟩ := hD.tests
  filter_upwards [hk,eventually_ge_atTop M] with A ha hA β m _ d B C p P Q hP
  obtain ⟨_,T,_⟩ := hP.testing hg hs hM hA hj k
  have hh := (ha T.family T.inputs).hol
  rw [T.family.delay_points,add_zero] at hh
  filter_upwards [T.same_point,(T.zone _ hP.zone).eventually hh] with x he hx
  rw [← he];exact hx
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ZoneInputs
section -- module Hilbert16.Flags.ZoneSamples
noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer Gaussian
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  (L : Layout f l n) {B C A p : ℝ} (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
open DiscEstimate
public def TestedJets (A : ℝ) (F : Point n (ι → ℂ) → ℂ) (g : (ι → ℂ) → ℂ) :=
  ∀ {β : Type} {m : Filter β} {d : ℕ} {B C p : ℝ}
    (P : L.TargetFamily m B (Y := ι → ℂ)) {Q : β → Gaussian.Request ι d},P.BufferedZone A y bg Q C p →
      ∀ N : ℕ,∀ ε > 0,∀ᶠ x in m,TinyJet (L.onPath bg F (P.anchor x) ((Q x).path y 1 0)-g ∘ (Q x).path y 1 0) N ε (P.place x)
variable {L y bg} {F : Point n (ι → ℂ) → ℂ} {g : (ι → ℂ) → ℂ}
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
include hg hs in
theorem ZoneJets.tested [l.NeBot] (h : L.ZoneJets bg (lift y) F g) : ∀ᶠ A in atTop,L.TestedJets y bg A F g := by
  obtain ⟨J,hj,s,hh⟩ := h
  obtain ⟨M,hM⟩ := L.exists_fixed
  filter_upwards [hh,eventually_ge_atTop M] with A hh hA β m d B C p P Q hP N ε he
  rcases m.eq_or_neBot with hm|hm
  · simp [hm]
  obtain ⟨_,U,hU⟩ := hP.testing hg hs hM hA hj (s+1)
  let T := U.family
  let φ := fun x => (Q x).path y 1 0
  let G := fun x : β × ℂ => (L.onPath bg F (P.anchor x.1) (φ x.1)-g ∘ φ x.1) x.2
  have hg : T.eval U.line F - g ∘ U.line =ᶠ[T.points 0 (T.zone (Fin.last n))] G := by
    filter_upwards [U.inputs.background.filter_mono (T.zone_le (Fin.zero_le _) 0),(T.anchor _ _).eventually U.same] with x hb hu
    have hd : T.point U.line x = L.jointPoint bg (T.a x.1) (x.2,U.line x) :=
      Prod.ext (funext fun i => congrArg Complex.exp (L.jointPath_at hb i).symm) rfl
    change F (T.point U.line x)-g (U.line x) = _
    rw [hd,hu.1,hU];rfl
  have hd := (hh T U.inputs N ε he).filter_mono (T.later (Nat.le_succ s))
  exact (U.zone _ hP.zone).eventually (Moving.transfer_zone_jet hg (by omega) hd)
theorem TestedJets.limit (h : L.TestedJets y bg A F g) (ha : ContinuousAt g (lift y)) :
    Tendsto F (L.zoneFilter y bg A) (𝓝 (g (lift y))) := by
  have ht : Tendsto (F-g ∘ Prod.snd) (L.zoneFilter y bg A) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he β m _ d B C p P Q hP => ?_
    filter_upwards [h P hP 0 _ (half_pos he),hP.jets.reach,hP.recedes.accurate,hP.jets.place,hP.jets.target]
      with x hx hh hc hp ht
    have hu := hx.taylor
    have hv : (Q x).path y 1 0 (P.place x) = P.ord x := by rw [← hp,(Q x).hits _ _ one_ne_zero hc,ht]
    simp only [poly,Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,mul_one,Pi.sub_apply,onPath,comp_apply,hv,← hh.point] at hu
    change dist (F (P.point x)-g (P.ord x)) 0 < ε
    rw [dist_zero_right]
    exact hu.trans_lt (half_lt_self he)
  simpa only [Pi.sub_apply,sub_add_cancel,zero_add] using ht.add (ha.tendsto.comp (L.zone_ordinary y bg A))
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ZoneSamples
section -- module Hilbert16.Flags.DerivativeAgreement
noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β Y ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (b : Fin (n+1) → Y → ℂ) (v : Point n Y) {z : Point n Y}
theorem flow_analytic (hg : ∀ i,L.dep i → AnalyticAt ℂ (b i) z.2) (i : Fin (n+1)) :
    AnalyticAt ℂ (L.flow b v i) z := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : L.dep i
    · rw [funext (L.flow_dep b v hi)]
      let p := ContinuousLinearMap.apply ℂ ℂ v.2
      have ht : AnalyticAt ℂ (fun t : Point n Y => fderiv ℂ (b i) t.2 v.2) z :=
        ((p.analyticAt _).comp (hg _ hi).fderiv).comp_of_eq analyticAt_snd rfl
      refine (((ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_fst).mul
        ((Finset.analyticAt_fun_sum _ (fun j _ => ?_)).add ht)
      by_cases hj : L.coeff i j = 0
      · simp only [hj,ofReal_zero,zero_mul];exact analyticAt_const
      exact analyticAt_const.mul (ih _ ((L.coeff_le_child hj).trans_lt (L.child_lt hi)))
    rw [funext (L.flow_free b v hi)];exact analyticAt_const
theorem forced_analytic [CompleteSpace Y] {F : Point n Y → ℂ} (hg : ∀ i,L.dep i → AnalyticAt ℂ (b i) z.2)
    (hf : AnalyticAt ℂ F z) : AnalyticAt ℂ (L.forced b v F) z :=
  ((hf.fderiv.contDiffAt (n := ⊤)).clm_apply (((AnalyticAt.pi fun i => L.flow_analytic b v hg i).prod analyticAt_const).contDiffAt)).analyticAt
variable {L} [l.NeBot] {B : ℝ} {y w : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {F G : Point n (ι → ℂ) → ℂ}
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
include hg hs
theorem ArcCenters.forced_agree (P : L.ArcCenters m B y) (w : ι → ℝ)
    (ha : ∀ᶠ p in L.interiorFilter bg (lift y),AnalyticAt ℂ F p ∧ AnalyticAt ℂ G p)
    (he : F =ᶠ[L.interiorFilter bg (lift y)] G) :
    L.forced bg (0,lift w) F ∘ P.center bg =ᶠ[m] L.forced bg (0,lift w) G ∘ P.center bg := by
  obtain ⟨S,hS,T,hT,h⟩ := mem_prod_iff.mp (((P.varied w).interior hg hs).eventually he)
  filter_upwards [(P.interior hg hs).eventually ha,hS,near_background hg ((analytic_lift y).continuousAt.tendsto.comp P.near)]
    with x ha hx hg
  let z := P.center bg x
  have hv : L.trialPoint bg (lift w) z 0 = z := by unfold z center base; rw [L.joint_trial,zero_smul,add_zero]
  have hd (f : Point n (ι → ℂ) → ℂ) (hf : AnalyticAt ℂ f z) :
      HasDerivAt (fun s : ℝ => L.trialField bg (lift w) f z s) (L.forced bg (0,lift w) f z) 0 := by
    have hh := L.trial_deriv bg (lift w) (w := z) (F := f) (t := 0) (by rw [hv];exact hg) (by rwa [hv])
    rw [hv] at hh
    exact hh.comp_ofReal (z := 0)
  have hi : (fun s : ℝ => L.trialField bg (lift w) F z s) =ᶠ[𝓝 0] (fun s : ℝ => L.trialField bg (lift w) G z s) := by
    filter_upwards [hT] with s hs
    simp only [trialField,z,center,base,L.joint_trial,← lift_move]
    exact h (show (x,s) ∈ S ×ˢ T from ⟨hx,hs⟩)
  exact (hd F ha.1).unique ((hd G ha.2).congr_of_eventuallyEq hi)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DerivativeAgreement
section -- module Hilbert16.Flags.ZoneIdentity
noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ} {L : Layout f l n}
  {A B U p : ℝ} {a : α} {b : Fin (n+1) → ℂ → ℂ}
lemma TestPath.vertical_identity (D : L.TestPath a b A B U p) {i : Fin (n+1)} {z : ℂ}
    {F G : ℂ → ℂ} (hz : z ∈ D.zone i)
    (ha : ∀ s ∈ D.zone i,s.re = z.re → AnalyticAt ℂ F s ∧ AnalyticAt ℂ G s)
    (he : ∀ᶠ u : ℝ in 𝓝 z.re,F u = G u) : F z = G z := by
  let W := Flags.point z.re '' Icc (-|z.im|) |z.im|
  have hc : IsPreconnected W := isPreconnected_Icc.image _ (fun t _ => (point_deriv _ t).continuousAt.continuousWithinAt)
  have h₀ : (z.re:ℂ) ∈ W := ⟨0,by simp,point_zero _⟩
  have h₁ : z ∈ W := ⟨z.im,abs_le.mp le_rfl,point_re_im z⟩
  have hh : ∀ s ∈ W,AnalyticAt ℂ F s ∧ AnalyticAt ℂ G s := by
    rintro _ ⟨u,hu,rfl⟩
    refine ha _ ?_ (point_re _ _)
    rw [D.zone_eq] at hz ⊢
    change -B ≤ _ ∧ _ ≤ _
    rw [point_re,point_im]
    exact ⟨hz.1,(abs_le.mpr hu).trans hz.2⟩
  have ht : Tendsto ofReal (𝓝[≠] z.re) (𝓝[≠] (z.re:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.Eventually.mono self_mem_nhdsWithin fun _ h => ofReal_injective.ne h⟩
  have hf : AnalyticOnNhd ℂ F W := fun _ h => (hh _ h).1
  exact hf.eqOn_of_preconnected_of_frequently_eq (fun _ h => (hh _ h).2) hc h₀
    (ht.frequently ((he.filter_mono nhdsWithin_le_nhds).frequently)) h₁
variable (L) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ) (F G : Point n (ι → ℂ) → ℂ)
public def SameAxis := ∀ {β : Type} {m : Filter β} {B : ℝ} (P : L.ArcCenters m B y),
  F ∘ P.center bg =ᶠ[m] G ∘ P.center bg
public def Staged (k : ℕ) (A : ℝ) (J : Set (ι → ℂ)) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → ι → ℂ} {K : Set (ι → ℂ)}, T.Inputs bg J K ord →
      ∀ᶠ x in T.points k (T.zone (Fin.last n)),AnalyticAt ℂ F (T.point ord x)
public def Continued := ∃ J ∈ 𝓝 (lift y),∃ k,∀ᶠ A in atTop,L.Staged bg F k A J
variable {L bg y F G}
theorem LocalSigned.continued {D : Tree n (ι → ℂ) (n+1)} (h : L.LocalSigned bg (lift y) D) : L.Continued bg y D.root := by
  obtain ⟨J,hj,h⟩ := h
  obtain ⟨k,hk⟩ := h.tests
  refine ⟨J,hj,k,?_⟩
  filter_upwards [hk] with A ha β m _ B U p T ord K hi
  have he := (ha T hi).hol
  rw [T.delay_points,add_zero] at he
  exact he
theorem Continued.forced (h : L.Continued bg y F) (v : Point n (ι → ℂ))
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y)) :
    L.Continued bg y (L.forced bg v F) := by
  obtain ⟨J,hj,k,hk⟩ := h
  have hu : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → AnalyticAt ℂ (bg i) w :=
    ArcCenters.near_background hg tendsto_id
  refine ⟨_,inter_mem hj hu,k,?_⟩
  filter_upwards [hk] with A ha β m _ B U p T ord K hi
  filter_upwards [ha T (hi.mono inter_subset_left),(hi.band.higher (Fin.zero_le (Fin.last n))).mem.filter_mono (T.later (Nat.zero_le k))]
    with x hx hu
  exact L.forced_analytic bg v (hi.subset hu).2 hx
lemma SameAxis.germ (he : L.SameAxis bg y F G) {P : L.ArcCenters m B y} {φ : β → ℂ → ι → ℂ}
    (ha : P.Data φ) :
    ∀ᶠ x in m,∀ᶠ u : ℝ in 𝓝 (P.u x),L.onPath bg F (P.a x) (φ x) u = L.onPath bg G (P.a x) (φ x) u := by
  filter_upwards [hover.every.mp (he ha.nearby),ha.real] with x he hr
  filter_upwards [he,hr] with u he hr
  unfold onPath
  rw [← hr]
  exact he
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ZoneIdentity
section -- module Hilbert16.Flags.ZoneAgreement
noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C A p : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {F G : Point n (ι → ℂ) → ℂ} {J K : Set (ι → ℂ)} {k : ℕ}
lemma Staged.composed [m.NeBot] (h : L.Staged bg F k A J)
    {U : ℝ} (T : L.Moving m A B U p) {ord : β × ℂ → ι → ℂ} (hi : T.Inputs bg J K ord) :
    ∀ᶠ x in T.points k (T.zone (Fin.last n)),AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord F)) x.2 := by
  have hZ := eventually_all.mpr fun j => (T.Z_hol (Fin.le_last j) k).filter_mono (T.sectors k _)
  filter_upwards [h T hi,hZ,(hi.band.higher (Fin.zero_le (Fin.last n))).hol.filter_mono (T.later (Nat.zero_le k))]
    with x hf hz ho
  exact hf.comp_of_eq ((AnalyticAt.pi hz).prod ho) rfl
variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
include hg hs
theorem SameAxis.zone (he : L.SameAxis bg y F G) (ha : L.Continued bg y F) (hb : L.Continued bg y G) :
    ∀ᶠ A in atTop,F =ᶠ[L.zoneFilter y bg A] G := by
  obtain ⟨J,hj,k,hk⟩ := ha
  obtain ⟨O,ho,s,hh⟩ := hb
  let t := k+s+1
  obtain ⟨M,hM⟩ := L.exists_fixed
  filter_upwards [hk,hh,eventually_ge_atTop M] with A hk hh hA β m _ d B C p P Q hP
  obtain ⟨_,U,hU⟩ := hP.testing hg hs hM hA (inter_mem hj ho) t
  let T := U.family
  let φ := fun x => (Q x).path y 1 0
  let S : L.ArcCenters m B y :=
    ⟨P.anchor,hP.far,fun x => (P.place x).re,P.lower,fun x => (Q x).center,hP.recedes.value⟩
  have hS : S.Data φ := ArcCenters.requests hP.recedes S (hP.jets.place.mono fun _ h => ⟨congrArg re h,rfl⟩)
  have hv := U.zone _ hP.zone
  have hr : ∀ᶠ x in T.points 0 (T.core (Fin.last n) 1),
      T.point U.line x = L.jointPoint bg (P.anchor x.1) (x.2,φ x.1 x.2) := by
    have hm := (T.core_zone (Fin.last n) 0 ⟨one_pos,le_rfl⟩).trans (T.zone_le (Fin.zero_le _) 0)
    filter_upwards [U.inputs.background.filter_mono hm,(T.anchor _ _).eventually U.same] with x hb he
    have he' : T.point U.line x = L.jointPoint bg (T.a x.1) (x.2,U.line x) :=
      Prod.ext (funext fun i => congrArg Complex.exp (L.jointPath_at hb i).symm) rfl
    rw [he',he.1,hU]
  have hw := hv.eventually (Moving.at_ray hr (show 0 < t by unfold t;omega))
  have h₁ := (hk.composed T (U.inputs.mono inter_subset_left)).filter_mono (T.later (show k ≤ t by unfold t;omega))
  have h₂ := (hh.composed T (U.inputs.mono inter_subset_right)).filter_mono (T.later (show s ≤ t by unfold t;omega))
  filter_upwards [U.same_point,hv.eventually (T.here _ _),T.every.mp (h₁.and h₂),he.germ hS,hw]
    with x h₀ hx ha he hw
  have hh : ∀ᶠ u : ℝ in 𝓝 (P.place x).re,T.eval U.line F (x,u) = T.eval U.line G (x,u) := by
    filter_upwards [he,continuous_ofReal.continuousAt.eventually hw] with u he hu
    change T.point U.line (x,u) = _ at hu
    change F (T.point U.line (x,u)) = G (T.point U.line (x,u))
    rw [hu]
    exact he
  have hu := (T.D x).vertical_identity (F := Moving.sectionAt x (T.eval U.line F))
    (G := Moving.sectionAt x (T.eval U.line G)) hx.1 (fun z hz hu => ha z hz (by rw [hu];exact hx.2)) hh
  rw [← h₀]
  exact hu
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ZoneAgreement
section -- module Hilbert16.Flags.AxisReading
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {F G : Point n (ι → ℂ) → ℂ}
lemma LocalSigned.tested_core {D : Tree n (ι → ℂ) (n+1)} (h : L.LocalSigned bg (lift y) D) :
    L.TestSigned bg (lift y) D.root := by
  refine ⟨?_,D,h,.rfl⟩
  obtain ⟨J,hj,h⟩ := h
  exact h.interior_hol hj
omit [Fintype ι] in
lemma SameAxis.origin (h : L.SameAxis bg y F G) : F =ᶠ[L.originFilter y bg] G :=
  eventually_iSup.mpr fun B => h (L.forwardCenters y B)
variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
include hg hs
lemma ArcCenters.analytic_field (P : L.ArcCenters m B y)
    (hF : ∀ᶠ p in L.interiorFilter bg (lift y),AnalyticAt ℂ F p) :
    ∀ᶠ x in m,AnalyticAt ℂ (P.field bg F x) (P.base x) := by
  have hb : L.Holo B 0 (fun _ _ => 0) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  have ha := near_background hg ((analytic_lift y).continuousAt.tendsto.comp P.near)
  filter_upwards [ha,(P.interior hg hs).eventually hF,P.lower,P.far.eventually (L.holomorphic_strip B 0 0 (Fin.last n))]
    with x ha hf hu hd
  exact hf.comp_of_eq (L.jointPoint_analytic bg (b := fun _ _ => 0) ha (fun j _ => by
    simpa only [point_zero] using (hd _ hb _ hu 0 (by simp)).2.2 _ (Fin.le_last j))) rfl
theorem axis_of_incoming
    (hF : ∀ᶠ p in L.interiorFilter bg (lift y),AnalyticAt ℂ F p)
    (hG : ∀ᶠ p in L.interiorFilter bg (lift y),AnalyticAt ℂ G p)
    (hi : ∀ᶠ p in l ×ˢ 𝓝 y,∀ᶠ u : ℝ in 𝓝 0,F (L.jointPoint bg p.1 (u,lift p.2)) = G (L.jointPoint bg p.1 (u,lift p.2))) :
    L.SameAxis bg y F G := by
  intro β m B P
  have hf := (L.forwardCenters y |B|).analytic_field hg hs hF
  have hk := (L.forwardCenters y |B|).analytic_field hg hs hG
  obtain ⟨S,hS,V,hV,hu⟩ := mem_prod_iff.mp (hf.and hk)
  filter_upwards [(P.far.prodMk P.near).eventually hS,(P.far.prodMk P.near).eventually hi,P.lower] with x hS hi hl
  let H := fun u : ℝ => (F-G) (L.jointPoint bg (P.a x) (u,lift (P.val x)))
  have ha : AnalyticOnNhd ℝ H (Ici (-|B|)) := by
    intro u hh
    have hw := hu (show ((P.a x,P.val x),u) ∈ S ×ˢ V from ⟨hS,hV hh⟩)
    exact ((hw.1.sub hw.2).restrictScalars (𝕜 := ℝ)).comp_of_eq
      ((ofRealCLM.analyticAt _).prod analyticAt_const) rfl
  have he : H =ᶠ[𝓝 0] 0 := hi.mono fun _ h => sub_eq_zero.mpr h
  exact sub_eq_zero.mp (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ici
    (neg_nonpos.mpr (abs_nonneg B)) he ((neg_le_neg (le_abs_self B)).trans hl))
end Hilbert16.Flags.Layout
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {F H : Point D.n (ComplexSpace B.Y) → ℂ}
include h
theorem Linked.axis (ht : G.AdmitsAnchors)
    (hF : ∀ᶠ p in D.M.interiorFilter bg (incline B.Y B.b),AnalyticAt ℂ F p)
    (hH : ∀ᶠ p in D.M.interiorFilter bg (incline B.Y B.b),AnalyticAt ℂ H p)
    (he : F ∘ G.testAt =ᶠ[B.nearby] H ∘ G.testAt) :
    D.M.SameAxis bg (realCoords B.Y B.b) F H := by
  have hi (c : ℂ) : D.M.incoming (realCoords B.Y B.b) bg (fun z => c*(F z-H z)) := by
    refine h.incoming ht (f := 0) ?_
    filter_upwards [he] with x hx
    change c*(F (G.testAt x)-H (G.testAt x)) = (0:ℂ)
    rw [show F (G.testAt x) = H (G.testAt x) from hx,sub_self,mul_zero]
  intro β m b P
  refine axis_of_incoming (y := realCoords B.Y B.b) h.analytic h.symmetric hF hH ?_ P
  filter_upwards [hi 1,hi I] with p hu hv
  filter_upwards [hu,hv] with u hu hv
  apply sub_eq_zero.mp
  exact Complex.ext (by simpa using hv) (by simpa using hu)
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.AxisReading
section -- module Hilbert16.Flags.WideField
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (A : ℝ)
public def wideFilter := (L.originFilter y bg ⊓ L.interiorFilter bg (lift y)) ⊔ L.zoneFilter y bg A
lemma wide_ordinary : Tendsto Prod.snd (L.wideFilter y bg A) (𝓝 (lift y)) :=
  ((L.interiorFilter_snd bg (lift y)).mono_left inf_le_right).sup (L.zone_ordinary y bg A)
variable {L y bg} {U : Tree n (ι → ℂ) (n+1)} (h : L.LocalResolved bg (lift y) U)
include h
lemma LocalResolved.core_jets : L.ProfileJets bg (lift y) U.root U.centerValue := by
  obtain ⟨J,hj,h⟩ := h
  obtain ⟨_,he⟩ := h.clean.first_zero h.signed.legal
  exact h.signed.profile_jets he.cleared hj .rfl
lemma LocalResolved.zone_jets : L.ZoneJets bg (lift y) U.root U.centerValue := by
  obtain ⟨J,hj,h⟩ := h
  obtain ⟨_,he⟩ := h.clean.first_zero h.signed.legal
  exact h.signed.zone_jets he.cleared hj
end Hilbert16.Flags.Layout
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {U : Tree D.n (ComplexSpace B.Y) (D.n+1)} {f : B.Scalar} {c : ℝ}
include h
lemma Linked.represent_limit (hf : f ∈ (G.presented bg).ring) (hc : Tendsto f B.ranges (𝓝 c)) :
    ∃ U,D.M.LocalResolved bg (incline B.Y B.b) U ∧ U.root ∘ G.testAt =ᶠ[B.nearby] ofReal ∘ f ∧ U.centerValue (incline B.Y B.b) = c := by
  obtain ⟨s,hs⟩ := h.probe.bounded_limit hf (Box.bounded_of_limit hc)
  have : B.ranges.NeBot := B.hits.neBot
  rw [tendsto_nhds_unique (hs.mono_left B.ranges_le_nearby) hc] at hs
  exact h.probe.finite_value hf hs
theorem Linked.axis_partial (ht : G.AdmitsAnchors) (hu : D.M.LocalSigned bg (incline B.Y B.b) U)
    (he : U.root ∘ G.testAt =ᶠ[B.nearby] ofReal ∘ f) (v : B.X × B.Y)
    (hf : Scales.diff f v ∈ (G.presented bg).ring) (hc : Tendsto (Scales.diff f v) B.ranges (𝓝 c)) :
    ∃ V,D.M.LocalResolved bg (incline B.Y B.b) V ∧ V.centerValue (incline B.Y B.b) = c ∧
      D.M.SameAxis bg (realCoords B.Y B.b) V.root (D.M.forced bg (G.inputsCLM v) U.root) := by
  obtain ⟨V,hV,hf,hc⟩ := h.represent_limit hf hc
  let K := D.M.forced bg (G.inputsCLM v) U.root
  have ha := hu.tested_core (y := (realCoords B.Y B.b))
  have hd : ∀ᶠ p in D.M.interiorFilter bg (incline B.Y B.b),AnalyticAt ℂ K p := by
    filter_upwards [ha.analytic,ArcCenters.near_background (y := (realCoords B.Y B.b)) h.analytic (D.M.interiorFilter_snd bg (incline B.Y B.b))] with p ha hb
    exact D.M.forced_analytic bg _ hb ha
  have hs : D.M.SameAxis bg (realCoords B.Y B.b) V.root K := fun P => h.axis ht hV.core.at_base.2.1 hd
    (hf.trans (h.signed_derivative ha he v).symm) P
  exact ⟨V,hV,hc,hs⟩
theorem Linked.wide_speed (ht : G.AdmitsAnchors) (hu : D.M.LocalSigned bg (incline B.Y B.b) U)
    (he : U.root ∘ G.testAt =ᶠ[B.nearby] ofReal ∘ f) (v : B.X × B.Y)
    (hf : Scales.diff f v ∈ (G.presented bg).ring) (hc : Tendsto (Scales.diff f v) B.ranges (𝓝 c)) :
    ∀ᶠ A in atTop,Tendsto (D.M.forced bg (G.inputsCLM v) U.root) (D.M.wideFilter (realCoords B.Y B.b) bg A) (𝓝 (c:ℂ)) := by
  obtain ⟨V,hV,hc,hs⟩ := h.axis_partial ht hu he v hf hc
  have hw := hs.zone h.analytic h.symmetric (hV.signed.continued (y := (realCoords B.Y B.b))) ((hu.continued (y := (realCoords B.Y B.b))).forced (G.inputsCLM v) h.analytic)
  have hv := hV.zone_jets (y := (realCoords B.Y B.b))
  filter_upwards [hw,hv.tested (y := (realCoords B.Y B.b)) h.analytic h.symmetric] with A hw hv
  rw [← hc]
  exact ((hV.core.at_base.2.2.mono_left inf_le_right).congr' (hs.origin.filter_mono inf_le_left)).sup
    ((hv.limit hV.analytic_center.continuousAt).congr' hw)
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.WideField
section -- module Hilbert16.Flags.WidePivot
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
  (w : ι → ℂ) (F : Point n (ι → ℂ) → ℂ) (c : ℂ) (A : ℝ)
public structure WidePivot : Prop where
  profile : L.PivotProfile y bg w F c (L.wideFilter y bg A)
  jets : ∃ g,AnalyticAt ℂ g (lift y) ∧ g (lift y) = 0 ∧ L.TestedJets y bg A F g
  pos : 0 ≤ A
end Hilbert16.Flags.Layout
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {f : B.Scalar} {X : B.Axis} {u : X.rest.Scalar}
include h
theorem Linked.wide_pivot (ht : G.AdmitsAnchors) (hf : f ∈ (G.presented bg).full) (hr : X.RootGraph f u) :
    ∃ U,D.M.LocalResolved bg (incline B.Y B.b) U ∧ U.root ∘ G.testAt =ᶠ[B.nearby] ofReal ∘ f ∧
      D.M.incoming (realCoords B.Y B.b) bg U.root ∧ ∃ c : ℝ,∀ᶠ A in atTop,D.M.WidePivot (realCoords B.Y B.b) bg (incline B.Y X.dir) U.root c A := by
  obtain ⟨U,hu,he,hc⟩ := h.represent_limit (mem hf) hr.base
  obtain ⟨c,hc',hd⟩ := hr.derivative_limit ((Box.GermRing.analytic hf).filter_mono B.ranges_le_nearby)
  have hp := h.wide_speed ht hu.signed he (0,X.dir) (mem (partials hf _)) (hd.mono_left B.ranges_le_nearby)
  rw [G.inputsCLM_ord] at hp
  refine ⟨U,hu,he,h.incoming ht he,c,?_⟩
  have hj := (hu.zone_jets (y := (realCoords B.Y B.b))).tested (y := (realCoords B.Y B.b)) h.analytic h.symmetric
  have ha := hu.signed.zone_analytic (y := (realCoords B.Y B.b)) h.analytic h.symmetric
  filter_upwards [hp,hj,ha,eventually_ge_atTop 0] with A hp hj ha hA
  refine ⟨?_,⟨U.centerValue,hu.analytic_center,hc,hj⟩,hA⟩
  exact ⟨⟨U.centerValue,hu.analytic_center,hc,hu.core_jets (y := (realCoords B.Y B.b))⟩,
    ⟨hu.core.at_base.2.1.filter_mono inf_le_right,ha⟩,ofReal_ne_zero.mpr hc',hp,
    le_sup_left,D.M.wide_ordinary (realCoords B.Y B.b) bg A⟩
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.WidePivot
section -- module Hilbert16.Flags.Zone.Reserve
noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {R : L.Ray m} {B A p q : ℝ} {i : Fin (n+1)} {d : ℕ}
public def strictZone (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (A B p : ℝ) (i : Fin (n+1)) : Set ℂ :=
  {z ∈ L.targetZone a b A B p i | |(L.path a b i z).im| < Real.pi/2 ∧
    0 < (L.sideFn a b i A p z).re ∧ |z.im| * L.rate a b i z.re < 2}
public def zoneReserve (p q : ℝ) (d : ℕ) := ((q-p)/(1+2*(q-p)))/(4*4^(d+1))
lemma zoneReserve_pos (hq : p < q) : 0 < zoneReserve p q d := by
  have := sub_pos.mpr hq
  unfold zoneReserve
  positivity
private lemma margin_loss {X D Z : ℝ} (hx : 1 ≤ X) (hl : X/2 ≤ D) (hz : 0 < Z)
    (hd : p ≤ (d:ℝ)) :
    Z / (4*4^(d+1)) ≤ (Z / (4*(2*X)^(p+1))) * D^(d+1) := by
  have ht : 0 < D := by linarith
  have hh : (2*X)^(p+1) ≤ (2*X)^(d+1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have hv := hh.trans (pow_le_pow_left₀ (by linarith) (show 2*X ≤ 4*D by linarith) _)
  rw [mul_pow] at hv
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hv hz.le]
theorem Ray.Smooth.zone_reserve [l.NeBot] (h : R.Smooth) {w : β → ℝ}
    (hw : Width m w (R.D i)) (hb : R.Controlled w i)
    (ha : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ)) :
    ∀ᶠ u in R.sector w i, 0 ≤ (sample (R.side i A p) u).re →
      |u.2| * R.D i u.1 < 2 ∧ 2 ≤ (sample (R.P i) u).re ∧
      zoneReserve p q d ≤ Real.cos (R.angle i u) * R.D i u.1^(d+1) ∧
      zoneReserve p q d * R.Z i u.1 ≤ (sample (R.side i A q) u).re * R.D i u.1^(d+1) := by
  have hv := (h.angular i hw hb).value
  have he : 0 < 2-Real.pi/2 := by linarith [Real.pi_lt_four]
  have hdiff := ((hv.angle_error hw).abs.eventually_lt_const (show |(0:ℝ)| < 2-Real.pi/2 by rwa [abs_zero]))
  filter_upwards [hdiff.filter_mono inf_le_left, R.in_sector,
    ((hv.real_error hw).eventually_const_le (by norm_num : (-1:ℝ)<0)).filter_mono inf_le_left,
    R.sector_fst.eventually ((R.grows i).1.eventually_ge_atTop 3),
    R.sector_fst.eventually (h.rates i).logRate.lower,
    h.realZ_bounds hw hb,h.later_sum_nonneg hw hb,h.side_margin hw hb p q,h.side_buffer hw hb A p]
    with u he ht hreal hx hl hz hh hm hb hside
  have hD : 0 ≤ R.D i u.1 := by linarith
  have hw' := abs_sub_abs_le_abs_sub (u.2*R.D i u.1) (R.angle i u)
  rw [abs_mul,abs_of_nonneg hD,abs_sub_comm] at hw'
  change |R.angle i u - u.2*R.D i u.1| < _ at he
  refine ⟨by linarith, by linarith, ?_⟩
  let t := (q-p)/(1+2*(q-p))
  have ht' : 0 < q-p := sub_pos.mpr hq
  have htp : 0 < t := by unfold t; positivity
  have hth : t ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hZ := R.Z_pos i u.1
  have hpow := pow_nonneg hD (d+1)
  have hsmall : R.Z i u.1 / (4*4^(d+1)) ≤ R.margin i p u.1 * R.D i u.1^(d+1) :=
    margin_loss (by linarith) hl hZ hd
  have hangle : R.margin i p u.1 ≤ 2 * R.Z i u.1 * Real.cos (R.angle i u) := by
    linarith [hb p ⟨hp,le_rfl⟩ hside,mul_nonneg ha hh,hz.2]
  have hbound : t * R.margin i p u.1 ≤ (sample (R.side i A q) u).re :=
    (le_add_of_nonneg_right hside).trans (hm p ⟨hp,le_rfl⟩ q ⟨hq.le,le_rfl⟩ A A le_rfl)
  constructor
  · apply le_of_mul_le_mul_right _ hZ
    calc
      _ = t * (R.Z i u.1 / (4*4^(d+1))) := by unfold zoneReserve t; ring
      _ ≤ (1/2)*(2*R.Z i u.1*Real.cos (R.angle i u) * R.D i u.1^(d+1)) :=
        mul_le_mul hth (hsmall.trans (mul_le_mul_of_nonneg_right hangle hpow)) (by positivity) (by norm_num)
      _ = _ := by ring
  calc
    _ = t * (R.Z i u.1 / (4*4^(d+1))) := by unfold zoneReserve t; ring
    _ ≤ t * (R.margin i p u.1 * R.D i u.1^(d+1)) := mul_le_mul_of_nonneg_left hsmall htp.le
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hbound hpow
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Zone.Reserve
section -- module Hilbert16.Flags.Zone.Bounds
noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β γ Y : Type} {l : Filter α} {m : Filter β} {e : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B A p q : ℝ} {i : Fin (n+1)} {d : ℕ} (P : L.TargetFamily m B (Y := Y))
public def side (i : Fin (n+1)) (A q : ℝ) (x : β) :=
  L.sideFn (P.anchor x) (P.background x) i A q (P.place x)
public structure ZoneBounds (i : Fin (n+1)) (A p q : ℝ) (d : ℕ) : Prop where
  forward : P.ForwardBounds i
  width : ∀ᶠ x in m, |(P.place x).im| * P.speed i x < 2
  angle : ∀ᶠ x in m, |(P.path i x).im| ≤ Real.pi/2
  large : ∀ᶠ x in m, 2 ≤ (P.path i x).re
  amplitude : ∀ j ≤ i, (Complex.exp ∘ P.path j) =O[m] P.weight i
  cosine : ∀ᶠ x in m, zoneReserve p q d ≤ Real.cos (P.path i x).im * P.speed i x^(d+1)
  reserve : ∀ᶠ x in m, zoneReserve p q d * P.weight i x ≤ (P.side i A q x).re * P.speed i x^(d+1)
variable {P}
lemma ZoneBounds.reindex (h : P.ZoneBounds i A p q d) {π : γ → β} (hπ : Tendsto π e m) :
    (P.reindex hπ).ZoneBounds i A p q d :=
  ⟨h.forward.reindex hπ,hπ.eventually h.width,hπ.eventually h.angle,hπ.eventually h.large,
    fun j hj => (h.amplitude j hj).comp_tendsto hπ,hπ.eventually h.cosine,hπ.eventually h.reserve⟩
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {K : Set Y} (h : P.Attains bg K)
include h
lemma Attains.weight_mono {j} (hj : j ≤ i) : P.weight j =O[m] P.weight i := by
  rcases hj.eq_or_lt with rfl|hj
  · exact isBigO_refl _ _
  obtain ⟨M,hm⟩ := h.control B
  have hh := P.front_packets ((((P.front.forward_smooth M).rates i).gaps j hj).grows.eventually_ge_atTop 0)
  refine IsBigO.of_bound' ?_
  filter_upwards [hh,hm,P.lower,h.matchAt] with x ha hb hu he
  simp only [weight, Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp,← he.1.ray]
  exact sub_nonneg.mp (ha _ hb hu)
theorem Attains.zone_bounds (ha : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ))
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i) :
    P.ZoneBounds i A p q d := by
  have hf := h.forward_bounds (hc.mono fun _ hh => hh.1.2.1)
  obtain ⟨M,hm⟩ := h.control B
  have hs := P.front.forward_smooth M
  have hw := hs.width 2 i
  have hx := hs.zone_reserve hw (P.front.forward_controlled hw) ha hp hq hd
  have hh := P.front_packets (slab_iff.mp (eventually_inf_principal.mp hx))
  have hv : ∀ᶠ x in m, |(P.place x).im| * P.speed i x < 2 ∧ 2 ≤ (P.path i x).re ∧
      zoneReserve p q d ≤ Real.cos (P.path i x).im * P.speed i x^(d+1) ∧
      zoneReserve p q d * P.weight i x ≤ (P.side i A q x).re * P.speed i x^(d+1) := by
    filter_upwards [hh,hm,h.rates,h.matchAt,hc,(hf.grows i).eventually_gt_atTop 0]
      with x hh hm hr he hc hi
    let a := P.anchor x
    let z := P.place x
    let b := h.test x
    have hy : |z.im| ≤ 2 / L.rate a b i z.re := by
      rw [hr,le_div_iff₀ hi]; exact hc.1.2.1
    have ht := hh b hm hc.1.1 z.im hy
    let v := Flags.point z.re z.im
    change |(L.path a b i v).im| ≤ Real.pi/2 → 0 ≤ (L.sideFn a b i A p v).re →
      |z.im| * L.rate a b i z.re < 2 ∧ 2 ≤ (L.path a b i v).re ∧
      zoneReserve p q d ≤ Real.cos (L.path a b i v).im * L.rate a b i z.re^(d+1) ∧
      zoneReserve p q d * Real.exp (L.realPath a b i z.re) ≤
        (L.sideFn a b i A q v).re * L.rate a b i z.re^(d+1) at ht
    simp only [v,point_re_im,a,b,z,hr,he.1.path,he.1.side,he.1.ray] at ht
    exact ht hc.1.2.2 hc.2
  exact ⟨hf,hv.mono fun _ hh => hh.1,hc.mono fun _ hh => hh.1.2.2,hv.mono fun _ hh => hh.2.1,
    fun j hj => (hf.size j hj).trans (h.weight_mono hj),
    hv.mono fun _ hh => hh.2.2.1,hv.mono fun _ hh => hh.2.2.2⟩
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Zone.Bounds
section -- module Hilbert16.Flags.Zone.Correction
noncomputable section
open Function Filter Set Topology Asymptotics Metric
namespace Hilbert16.Flags.Layout.TargetFamily
variable {β : Type} {m : Filter β} {f g : β → ℂ} {W t : β → ℝ} {q : ℝ}
private lemma log_step {x y : ℂ} (hx : 2 ≤ x.re) (hy : ‖y-x‖ ≤ 1) :
    ‖Complex.log y - Complex.log x‖ ≤ ‖y-x‖ := by
  have hu (z : ℂ) (hz : z ∈ closedBall x 1) : 0 < z.re ∧ 1 ≤ ‖z‖ := by
    rw [mem_closedBall,dist_eq_norm] at hz
    have hv : |z.re-x.re| ≤ 1 := (Complex.abs_re_le_norm (z-x)).trans hz
    have hh : 1 ≤ z.re := by linarith [(abs_le.mp hv).1]
    exact ⟨by linarith,hh.trans (Complex.re_le_norm z)⟩
  rw [← one_mul ‖y-x‖]
  refine (convex_closedBall x 1).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (Complex.hasDerivAt_log (.inl (hu z hz).1)).differentiableAt)
    ?_ (mem_closedBall_self zero_le_one) (by rwa [mem_closedBall,dist_eq_norm])
  intro z hz
  rw [(Complex.hasDerivAt_log (.inl (hu z hz).1)).deriv,norm_inv]
  exact inv_le_one_of_one_le₀ (hu z hz).2
lemma exp_change (hw : (Complex.exp ∘ f) =O[m] W) (hv : (g-f) =O[m] t)
    (ht : Tendsto t m (𝓝 0)) :
    ((Complex.exp ∘ g) - (Complex.exp ∘ f)) =O[m] (W*t) := by
  refine IsBigO.trans ?_ (hw.mul hv)
  refine IsBigO.of_bound 2 ?_
  filter_upwards [(hv.trans_tendsto ht).norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1)] with x hx
  rw [Pi.sub_apply] at hx
  have he : Complex.exp (g x) - Complex.exp (f x) = (Complex.exp (g x-f x)-1)*Complex.exp (f x) := by
    rw [sub_mul,one_mul,← Complex.exp_add,sub_add_cancel]
  simp only [Pi.sub_apply,comp_apply,he,norm_mul]
  exact (mul_le_mul_of_nonneg_right (Complex.norm_exp_sub_one_le hx) (norm_nonneg _)).trans_eq (by ring)
lemma correction_change (hq : 0 ≤ q) (hf : ∀ᶠ x in m, 2 ≤ (f x).re)
    (hw : (Complex.exp ∘ f) =O[m] W) (hv : (g-f) =O[m] t)
    (ht : Tendsto t m (𝓝 0)) :
    ((correction q ∘ g) - (correction q ∘ f)) =O[m] (W*t) := by
  let J := fun z : ℂ => z - (q:ℂ)*Complex.log z
  have hl : (Complex.log ∘ g - Complex.log ∘ f) =O[m] (g-f) := by
    refine IsBigO.of_bound' ?_
    filter_upwards [hf,(hv.trans_tendsto ht).norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1)] with x hx hy
    exact log_step hx hy
  have hj : (J ∘ g - J ∘ f) =O[m] t := by
    refine (hv.sub ((hl.trans hv).const_mul_left (q:ℂ))).congr_left fun x => ?_
    simp only [Pi.sub_apply,comp_apply,J]
    ring
  have hc : (correction q ∘ f) =O[m] (Complex.exp ∘ f) := by
    refine IsBigO.of_bound' ?_
    filter_upwards [hf] with x hx
    have hu : 1 ≤ ‖f x‖ := by linarith [Complex.re_le_norm (f x)]
    simp only [comp_apply,norm_correction q (lt_of_lt_of_le zero_lt_one hu)]
    exact div_le_self (norm_nonneg _) (Real.one_le_rpow hu hq)
  exact exp_change (hc.trans hw) hj ht
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Zone.Correction
section -- module Hilbert16.Flags.Zone.Robust
noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B A p q : ℝ} {i : Fin (n+1)} {d : ℕ} {P U : L.TargetFamily m B (Y := Y)}
  (h : P.ZoneBounds i A p q d) {δ : β → ℝ}
include h
lemma ZoneBounds.side_difference (hq : 0 ≤ q)
    (ha : U.anchor = P.anchor) (hp : U.place = P.place)
    (hb : ∀ j,L.dep j → (fun x => U.background x j (U.place x) - P.background x j (P.place x)) =O[m] δ)
    (hd : Tendsto (P.speed i * δ) m (𝓝 0)) :
    (U.side i A q - P.side i A q) =O[m] (P.weight i * (P.speed i * δ)) := by
  have hv (j) (hj : j ≤ i) := (h.forward.difference ha hp hb hd hj).trans (h.forward.smaller hj)
  have he (j) (hj : j ≤ i) := exp_change (h.amplitude j hj) (hv j hj) hd
  have hc := correction_change hq h.large (h.amplitude i le_rfl) (hv i le_rfl) hd
  have hu := IsBigO.sum (s := Finset.Iio i) fun j hj => he j (Finset.mem_Iio.mp hj).le
  refine (((he i le_rfl).sub (hu.const_mul_left (A:ℂ))).sub hc).congr_left fun x => ?_
  simp only [Pi.sub_apply,comp_apply,side,sideFn,path,Finset.sum_apply,Finset.sum_sub_distrib]
  ring
lemma ZoneBounds.height_loss (ht : Tendsto (fun x => (P.place x).im) m (𝓝 0)) :
    Tendsto (P.speed i^(d+1) * (P.speed i * (fun x => |(P.place x).im|^(d+3)))) m (𝓝 0) := by
  let v := fun x => |(P.place x).im|
  have hv : (fun x => (v x * P.speed i x)^(d+2)) =O[m] (fun _ => (1:ℝ)) := by
    refine IsBigO.of_bound (2^(d+2)) ?_
    filter_upwards [h.width,(h.forward.grows i).eventually_ge_atTop 0] with x hw hs
    have hh : 0 ≤ v x * P.speed i x := mul_nonneg (abs_nonneg _) hs
    rw [norm_one,mul_one,Real.norm_of_nonneg (pow_nonneg hh _)]
    exact pow_le_pow_left₀ hh hw.le _
  have hh : (P.speed i^(d+1) * (P.speed i * (fun x => |(P.place x).im|^(d+3)))) =O[m] v := by
    refine ((hv.mul (isBigO_refl v m)).congr_right fun _ => one_mul _).congr_left fun x => ?_
    simp only [Pi.pow_apply,Pi.mul_apply,v,mul_pow,pow_add]
    ring
  exact hh.trans_tendsto (by simpa using ht.abs)
omit h in
private lemma side_survives {a b : ℂ} {t W R x C : ℝ}
    (ht : 0 < t) (hW : 0 < W) (hr : R*W ≤ a.re*t)
    (he : ‖b-a‖ ≤ C * |W*x|) (hc : C*|t*x| < R) : 0 < b.re := by
  rw [abs_mul,abs_of_pos hW] at he
  rw [abs_mul,abs_of_pos ht] at hc
  have hu : a.re - b.re ≤ ‖b-a‖ := by
    rw [norm_sub_rev]; exact Complex.re_le_norm (a-b)
  have hh : (a.re-b.re)*t < a.re*t := calc
    _ ≤ C * (W*|x|) * t := mul_le_mul_of_nonneg_right (hu.trans he) ht.le
    _ = C * (t*|x|) * W := by ring
    _ < R*W := mul_lt_mul_of_pos_right hc hW
    _ ≤ _ := hr
  linarith [lt_of_mul_lt_mul_right hh ht.le]
theorem ZoneBounds.robust (hq : 0 ≤ q) (hpq : p < q)
    (ha : U.anchor = P.anchor) (hp : U.place = P.place)
    (hs : U.speed i =ᶠ[m] P.speed i)
    (hb : ∀ j,L.dep j → (fun x => U.background x j (U.place x) - P.background x j (P.place x)) =O[m] δ)
    (hd : Tendsto (P.speed i^(d+1) * (P.speed i * δ)) m (𝓝 0)) :
    ∀ᶠ x in m,U.place x ∈ L.strictZone (U.anchor x) (U.background x) A B q i := by
  have hk := zoneReserve_pos (d := d) hpq
  have hu : (P.speed i * δ) =O[m] (P.speed i^(d+1) * (P.speed i * δ)) := by
    refine IsBigO.of_bound' ?_
    filter_upwards [(h.forward.grows i).eventually_ge_atTop 1] with x hx
    change _ ≤ ‖P.speed i x^(d+1) * (P.speed i * δ) x‖
    rw [norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_pow₀ hx).trans (le_abs_self _))
  have ht := hu.trans_tendsto hd
  have hf := h.forward.difference ha hp hb ht le_rfl
  have he := ((isBigO_refl (P.speed i^(d+1)) m).mul hf.norm_left).trans_tendsto hd
  obtain ⟨C,hC⟩ := (h.side_difference hq ha hp hb ht).bound
  have hh : Tendsto (fun x => C*|(P.speed i^(d+1) * (P.speed i * δ)) x|) m (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using hd.abs.const_mul C
  filter_upwards [U.lower,hs,h.width,h.angle,h.cosine,h.reserve,hC,hh.eventually_lt_const hk,
    he.eventually_lt_const hk,(h.forward.grows i).eventually_gt_atTop 0] with x hl hs hw hv hc hr hC hh he ht
  have hD := pow_pos ht (d+1)
  have hy : 0 < (U.side i A q x).re := side_survives hD (Real.exp_pos _) hr hC hh
  have hz : |(U.path i x).im| < Real.pi/2 := by
    have hθ := (cos_right_angle (abs_nonneg _) hv).2
    rw [Real.cos_abs] at hθ
    have hd : ‖U.path i x - P.path i x‖ < Real.cos (P.path i x).im := by
      apply lt_of_mul_lt_mul_left _ hD.le
      exact he.trans_le (hc.trans_eq (mul_comm _ _))
    have ht : |(U.path i x).im-(P.path i x).im| ≤ ‖U.path i x-P.path i x‖ :=
      Complex.abs_im_le_norm (U.path i x-P.path i x)
    linarith [abs_sub_abs_le_abs_sub (U.path i x).im (P.path i x).im]
  have hw' : |(U.place x).im| * U.speed i x < 2 := by rwa [hs,hp]
  exact ⟨⟨⟨hl,hw'.le,hz.le⟩,hy.le⟩,hz,hy,hw'⟩
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Zone.Robust
section -- module Hilbert16.Flags.Zone.Shift
noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β γ Y : Type} {l : Filter α} {m : Filter β} {s : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {i : Fin (n+1)} {d : ℕ}
  (P U : L.TargetFamily m B (Y := Y))
public structure Shift (d : ℕ) : Prop where
  anchor : U.anchor = P.anchor
  place : U.place = P.place
  speed : ∀ i,U.speed i =ᶠ[m] P.speed i
  height : Tendsto (fun x => (P.place x).im) m (𝓝 0)
  bound : ∀ j,L.dep j → (fun x => U.background x j (U.place x) - P.background x j (P.place x))
    =O[m] (fun x => |(P.place x).im|^(d+3))
variable {P U}
lemma Shift.reindex (h : P.Shift U d) {π : γ → β} (hπ : Tendsto π s m) :
    (P.reindex hπ).Shift (U.reindex hπ) d :=
  ⟨congrArg (· ∘ π) h.anchor,congrArg (· ∘ π) h.place,fun i => hπ.eventually (h.speed i),
    h.height.comp hπ,fun j hj => (h.bound j hj).comp_tendsto hπ⟩
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {K : Set Y}
public def Attains.reindex (S : P.Attains bg K) {π : γ → β} (hπ : Tendsto π s m) : (P.reindex hπ).Attains bg K where
  test := S.test ∘ π
  line u := S.line (π u.1,u.2)
  real x := S.real (π x)
  control d := by obtain ⟨M,hM⟩ := S.control d; exact ⟨M,hπ.eventually hM⟩
  margin := by obtain ⟨δ,hδ,hh⟩ := S.margin;exact ⟨δ,hδ,hπ.eventually hh⟩
  matchAt := hπ.eventually S.matchAt
namespace Shift
variable [l.NeBot] (h : P.Shift U d) (S : P.Attains bg K)
include h S
lemma cost {i : Fin (n+1)} (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2) :
    Tendsto (fun x => P.speed i x * ‖U.path i x - P.path i x‖) m (𝓝 0) := by
  let δ := fun x => |(P.place x).im|^(d+3)
  have hf := S.forward_bounds hw
  have hd := hf.height_loss hw h.height d
  have hu := (hf.constant (δ := P.speed i * δ) i).trans_tendsto hd
  have hv := hf.difference h.anchor h.place h.bound hu le_rfl
  exact ((isBigO_refl (P.speed i) m).mul hv.norm_left).trans_tendsto hd
lemma reverse_core {t ε : ℝ} (ht : 0 ≤ t) (he : t < ε)
    (hc : ∀ᶠ x in m,U.place x ∈ L.targetCore (U.anchor x) (U.background x) B i ε) :
    ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i t := by
  have hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2 := by
    filter_upwards [hc,h.speed i] with x hc hs
    rw [← hs,← h.place]
    exact hc.1.2.1
  have hv := (h.cost S hw).eventually_le_const (sub_pos.mpr he)
  filter_upwards [P.lower,hc,h.speed i,hw,hv,((S.forward_bounds hw).grows i).eventually_gt_atTop 0]
    with x hl hc hs hw hv hd
  have he' : t+(ε-t) ≤ P.speed i x * Real.cos (U.path i x).im := by
    rw [← hs,add_sub_cancel]; exact hc.2
  rw [norm_sub_rev] at hv
  obtain ⟨hy,hm⟩ := phase_survives hd ht hc.1.2.2 he' hv
  exact ⟨⟨hl,hw,hy⟩,hm⟩
lemma reverse_if {t ε : ℝ} (ht : 0 ≤ t) (he : t < ε) (i : Fin (n+1)) :
    ∀ᶠ x in m,U.place x ∈ L.targetCore (U.anchor x) (U.background x) B i ε →
      P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i t := by
  let D := {x | U.place x ∈ L.targetCore (U.anchor x) (U.background x) B i ε}
  have hi : Tendsto id (m ⊓ 𝓟 D) m := tendsto_id.mono_left inf_le_left
  refine eventually_inf_principal.mp ((h.reindex hi).reverse_core (S.reindex hi) ht he (i := i) ?_)
  exact eventually_inf_principal.mpr (.of_forall fun _ hx => hx)
variable {A p q e e' : ℝ}
lemma zone (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ))
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i) :
    ∀ᶠ x in m,U.place x ∈ L.strictZone (U.anchor x) (U.background x) A B q i := by
  have hf := S.zone_bounds hA hp hq hd hc
  exact hf.robust (by linarith) hq h.anchor h.place (h.speed i) h.bound (hf.height_loss h.height)
lemma active (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ)) (he : 0 ≤ e) (he' : e < e')
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p i e) :
    ∀ᶠ x in m,U.place x ∈ L.targetActive (U.anchor x) (U.background x) A B q i e' := by
  have hv := h.zone S hA hp hq hd (hc.mono fun _ hh => hh.1)
  filter_upwards [hv,hc,eventually_all.mpr (h.reverse_if S he he')] with x hv hc hr
  exact ⟨hv.1,fun j hj hh => hc.2 j hj (hr j hh)⟩
end Shift
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Zone.Shift
section -- module Hilbert16.Flags.Zone.Swept
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} [l.NeBot] {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C p q : ℝ} {i : Fin (n+1)} {y : ι → ℝ}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {P U : L.TargetFamily m B (Y := ι → ℂ)} {Q : β → Gaussian.Request ι d}
  (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
include h ht hg
omit [l.NeBot] in
lemma TargetJets.sweep_shift {r : β → ℝ} {R : ℝ}
    (w : ι → ℂ) (hr : ∀ᶠ x in m,r x ≤ R*|(Q x).place.im|^(d+3)) :
    (P.reindex (discs.base (r := r))).Shift (P.sweep bg w r) d := by
  have hz := ht.height.congr' (h.place.mono fun _ he => congrArg Complex.im he)
  exact ⟨rfl,rfl,fun i => .of_forall fun p => congrFun (P.sweep_rate bg w r p i) _,
    hz.comp discs.base,fun j hj => h.sweep_cost ht hg w hr hj⟩
lemma TargetJets.compare_shift
    (ha : U.anchor = P.anchor) (hp : U.place = P.place)
    (hu : ∀ᶠ x in m,U.Reaches bg x (lift (Q x).center) (lift ((Q x).jets 0))) (k : ℕ)
    (he : (U.ord-P.ord) =O[m] (fun x => |(P.place x).im|^(k+3))) :
    P.Shift U k := by
  have hz := ht.height.congr' (h.place.mono fun _ he => congrArg Complex.im he)
  have hh : Tendsto (U.ord-P.ord) m (𝓝 0) := he.trans_tendsto (by simpa using hz.abs.pow (k+3))
  have hv := ht.target_limit.congr' h.target
  have hj : Tendsto U.ord m (𝓝 (lift y)) := by simpa using hh.add hv
  refine ⟨ha,hp,h.same_speed ha hp hu,hz,?_⟩
  intro j hj'
  obtain ⟨K,J,hJ,hK⟩ := ((hg _ hj').contDiffAt (n := 1)).exists_lipschitzOnWith
  refine IsBigO.trans ?_ he
  refine IsBigO.of_bound K ?_
  filter_upwards [h.reach,hu,hj.eventually hJ,hv.eventually hJ] with x hP hU h₁ h₂
  simpa only [hP.target _ hj',hU.target _ hj',dist_eq_norm,Pi.sub_apply] using hK.dist_le_mul _ h₁ _ h₂
include hs
theorem TargetJets.sweep_zone {r : β → ℝ} {R : ℝ}
    (w : ι → ℂ) (hr : ∀ᶠ x in m,r x ≤ R*|(Q x).place.im|^(d+3))
    (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ))
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i) :
    ∀ᶠ x in discs m r,P.place x.1 ∈ L.strictZone (P.anchor x.1) ((P.sweep bg w r).background x) A B q i := by
  obtain ⟨S⟩ := h.attains ht hg hs univ_mem
  exact (h.sweep_shift ht hg w hr).zone (S.reindex discs.base) hA hp hq hd (discs.base.eventually hc)
theorem TargetJets.sweep_active {r : β → ℝ} {R : ℝ}
    (w : ι → ℂ) (hr : ∀ᶠ x in m,r x ≤ R*|(Q x).place.im|^(d+3))
    (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ))
    {e e' : ℝ} (he₀ : 0 ≤ e) (he₁ : e < e')
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p i e) :
    ∀ᶠ x in discs m r,P.place x.1 ∈ L.targetActive (P.anchor x.1) ((P.sweep bg w r).background x) A B q i e' := by
  obtain ⟨S⟩ := h.attains ht hg hs univ_mem
  exact (h.sweep_shift ht hg w hr).active (S.reindex discs.base) hA hp hq hd he₀ he₁ (discs.base.eventually hc)
theorem TargetJets.compare_zone
    (ha : U.anchor = P.anchor) (hp : U.place = P.place)
    (hu : ∀ᶠ x in m,U.Reaches bg x (lift (Q x).center) (lift ((Q x).jets 0))) (k : ℕ)
    (he : (U.ord-P.ord) =O[m] (fun x => |(P.place x).im|^(k+3)))
    (hA : 0 ≤ A) (hp' : 2 ≤ p) (hq : p < q) (hd : p ≤ (k:ℝ))
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i) :
    ∀ᶠ x in m,U.place x ∈ L.strictZone (U.anchor x) (U.background x) A B q i := by
  obtain ⟨S⟩ := h.attains ht hg hs univ_mem
  exact (h.compare_shift ht hg ha hp hu k he).zone S hA hp' hq hd hc
theorem TargetJets.compare_active
    (ha : U.anchor = P.anchor) (hp : U.place = P.place)
    (hu : ∀ᶠ x in m,U.Reaches bg x (lift (Q x).center) (lift ((Q x).jets 0))) (k : ℕ)
    (he : (U.ord-P.ord) =O[m] (fun x => |(P.place x).im|^(k+3)))
    (hA : 0 ≤ A) (hp' : 2 ≤ p) (hq : p < q) (hd : p ≤ (k:ℝ))
    {e e' : ℝ} (he₀ : 0 ≤ e) (he₁ : e < e')
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p i e) :
    ∀ᶠ x in m,U.place x ∈ L.targetActive (U.anchor x) (U.background x) A B q i e' := by
  obtain ⟨S⟩ := h.attains ht hg hs univ_mem
  exact (h.compare_shift ht hg ha hp hu k he).active S hA hp' hq hd he₀ he₁ hc
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Zone.Swept
section -- module Hilbert16.Flags.ZoneSolve
noncomputable section
open Function Filter Set Topology Complex Metric Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C A p : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {w : ι → ℂ} {F : Point n (ι → ℂ) → ℂ} {c : ℂ}
  {P : L.TargetFamily m B (Y := ι → ℂ)} {Q : β → Gaussian.Request ι d}
  (h : P.BufferedZone A y bg Q C p) (hp : L.WidePivot y bg w F c A)
include h hp
lemma BufferedZone.tiny (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in m,TinyJet (L.onPath bg F (P.anchor x) ((Q x).path y 1 0)) N ε (P.place x) := by
  obtain ⟨g,ha,hz,hj⟩ := hp.jets
  filter_upwards [hj P h N _ (half_pos he),h.recedes.tiny ha hz N (half_pos he),h.jets.place] with x h₁ h₂ h₃
  rw [h₃] at h₂
  simpa only [sub_add_cancel,add_halves] using h₁.add h₂
theorem BufferedZone.residual {N : ℕ} (hv : P.Vanishes Q y bg F N) :
    (fun x => L.trialField bg w F (P.point x) 0) =o[m] (P.discSize N) := by
  refine isLittleO_iff.mpr fun ε he => ?_
  filter_upwards [h.tiny hp N he,hv,h.jets.place,h.jets.target,h.jets.reach,h.recedes.accurate] with x h₁ h₂ h₃ h₄ h₅ h₆
  have he := h₁.vanishing h₂
  have hh : (Q x).path y 1 0 (P.place x) = P.ord x := by rw [← h₃,(Q x).hits _ _ one_ne_zero h₆,h₄]
  rw [onPath,hh] at he
  rw [trialField,h₅.point,L.joint_trial,zero_smul,add_zero,discSize,Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  exact he
variable [l.NeBot] (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
include hg hs
theorem BufferedZone.swept (hd : p ≤ (d:ℝ)) :
    Tendsto (L.trialSweep bg w P.point) (discs m (P.discSize (d+3))) (L.wideFilter y bg A) := by
  let r := P.discSize (d+3)
  have hr : ∀ᶠ x in m,r x ≤ 1*|(Q x).place.im|^(d+3) := by
    filter_upwards [h.jets.place] with x hx
    rw [one_mul,hx];exact le_rfl
  have hh := h.jets.sweep_zone h.recedes hg hs w hr hp.pos h.order (lt_add_one p) hd h.zone
  have he := h.recedes.sweep w hr
  have ha := BufferedZone.mk (h.jets.sweep w hr) he (h.order.trans (lt_add_one p).le) (hh.mono fun _ h => h.1) (h.far.comp discs.base)
  exact (ha.arrives.congr' (h.jets.sweep_point w hr)).mono_right le_sup_right
omit h in
theorem solve_zone {Q : β → Gaussian.Request ι (d+2)} (h : P.BufferedZone A y bg Q C p) (hd : p ≤ (d:ℝ))
    (hv : P.Vanishes Q y bg F (d+3)) : ∃ s,P.Solves y bg w F s (d+3) (L.wideFilter y bg A) := by
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith [h.order])
  have hu := BufferedZone.mk ((h.jets.drop (by omega)).drop hd') h.recedes.drop.drop h.order h.zone h.far
  exact solve_residual hg hp.profile (h.residual hp hv) (hu.swept hp hg hs hd)
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.ZoneSolve
section -- module Hilbert16.Flags.ZoneOpen
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B A p q : ℝ} {a : α} {i : Fin (n+1)} {b : Fin (n+1) → ℂ → ℂ}
  {z : ℂ}
lemma side_continuousAt (ha : ∀ j ≤ i,ContinuousAt (L.path a b j) z) (hp : 0 < (L.path a b i z).re) :
    ContinuousAt (L.sideFn a b i A p) z := by
  have hi := ha i le_rfl
  exact (hi.cexp.sub (continuousAt_const.mul (tendsto_finsetSum _
    (fun j hj => (ha j (Finset.mem_Iio.mp hj).le).cexp)))).sub ((correction_analytic hp p).continuousAt.comp hi)
lemma neighbor_zone (h : z ∈ L.strictZone a b A B p i)
    (hr : ContinuousAt (L.rate a b i) z.re) (ha : ∀ j ≤ i,ContinuousAt (L.path a b j) z)
    (hp : 0 < (L.path a b i z).re) :
    L.targetZone a b A (B+1) p i ∈ 𝓝 z := by
  have hv := continuous_im.continuousAt.abs.mul (hr.comp continuous_re.continuousAt)
  have hi := (continuous_im.continuousAt.comp (ha i le_rfl)).abs
  have hs := continuous_re.continuousAt.comp (side_continuousAt (A := A) (p := p) ha hp)
  have hu : -(B+1) < z.re := by linarith [h.1.1.1]
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hu),
    hv.eventually (gt_mem_nhds h.2.2.2),hi.eventually (gt_mem_nhds h.2.1),hs.eventually (lt_mem_nhds h.2.2.1)]
    with w hu hv hi hs
  exact ⟨⟨hu.le,hv.le,hi.le⟩,hs.le⟩
namespace TargetFamily
variable [l.NeBot] {C : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {P : L.TargetFamily m B (Y := ι → ℂ)} {Q : β → Gaussian.Request ι d}
  (h : P.BufferedZone A y bg Q C p)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
include h hg hs
theorem BufferedZone.tight (hA : 0 ≤ A) (hq : p < q) (hd : p ≤ (d:ℝ)) :
    ∀ᶠ x in m,L.Tight (P.anchor x) (P.background x) (Fin.last n) (P.place x) ∧
      0 < (P.path (Fin.last n) x).re ∧ P.place x ∈ L.strictZone (P.anchor x) (P.background x) A B q (Fin.last n) := by
  obtain ⟨U⟩ := h.jets.attains h.recedes hg hs univ_mem
  obtain ⟨M,hm⟩ := U.control B
  let i := Fin.last n
  have hh := U.zone_bounds hA h.order hq hd h.zone
  have hj : (P.ord-P.ord) =O[m] (fun x => |(P.place x).im|^(d+3)) := by
    rw [sub_self];exact Asymptotics.isBigO_zero _ _
  have he := h.jets.compare_zone (U := P) h.recedes hg hs rfl rfl h.jets.reach d hj hA h.order hq hd h.zone
  filter_upwards [he,hh.large,hm,U.rates,P.front_strip M 2 i,
    (hh.forward.grows i).eventually_gt_atTop 0] with x he hh hm hr ha hu
  refine ⟨⟨he.2.2.2,he.2.1,fun j hj hf => ?_⟩,lt_of_lt_of_le (by norm_num) hh,he⟩
  have hs : |(P.place x).im| ≤ 2/L.rate (P.anchor x) (U.test x) i (P.place x).re := by
    rw [hr,le_div_iff₀ hu];exact he.2.2.2.le
  have hh := (ha _ hm he.1.1.1 _ hs).2.2 _ hj
  have he : L.path (P.anchor x) (U.test x) j = L.path (P.anchor x) (fun _ _ => 0) j :=
    funext fun z => L.free_path_independent _ _ _ z hf
  rwa [point_re_im,he] at hh
end TargetFamily
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ZoneOpen
section -- module Hilbert16.Flags.SideCapture
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters.RootArc
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℂ} {F : Point n (ι → ℂ) → ℂ} {c : ℂ}
  (R : P.RootArc bg w F) (v : β → ℝ) (t : β → ι → ℂ)
public def chosenAt (s : ℕ) (x : β) := t x + R.selection v t s x • w
public def InZone (A p : ℝ) (d : ℕ) :=
  ∀ᶠ x in m,Flags.point (P.u x) (v x) ∈ L.targetZone (P.a x) ((R.predictor v t d).background x) A B p (Fin.last n)
variable {v t} [l.NeBot] {A p q : ℝ} {e s : ℕ}
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hp : L.WidePivot y bg w F c A) (hv : Tendsto v m (𝓝 0)) (ht : R.accurate v t) (h₂ : 2 ≤ p)
include hg hs hp hv ht h₂
theorem InZone.larger (hd : p ≤ (d:ℝ)) (he : d ≤ e) (hq : p < q) (hr : R.InZone v t A p d) :
    R.InZone v t A q e := by
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith)
  let X := R.predictor v t d
  let Y := R.predictor v t e
  have ha := R.recedes hg hs hp.profile hv (R.predicts (ht d).choose_spec)
  have hb := R.recedes hg hs hp.profile hv (R.predicts (ht e).choose_spec)
  have hX : X.TargetJets bg _ := request_jets P.far _ hg ha hd'
  have hY : Y.TargetJets bg _ := request_jets P.far _ hg hb (hd'.trans_le he)
  have hj : (Y.ord-X.ord) =O[m] (fun x => |(X.place x).im|^(d+3)) := by
    refine IsBigO.of_bound ‖w‖ ?_
    filter_upwards [(R.series_tail hg hs hp.profile hv he).bound one_pos] with x hx
    change ‖t x+R.series v e x • w-(t x+R.series v d x • w)‖ ≤ ‖w‖ * ‖|(Flags.point (P.u x) (v x)).im|^(d+3)‖
    rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,point_im,mul_comm]
    rw [one_mul] at hx
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg w)
  exact (hX.compare_zone (U := Y) ha hg hs rfl rfl hY.reach d hj hp.pos h₂ hq hd hr).mono fun _ h => h.1
variable (hd : p+3 ≤ (s:ℝ)) (hu : R.InZone v t A p s)
include hd hu
theorem capture_zone (he : s ≤ e) : R.Captured v t e (e+1) (L.wideFilter y bg A) := by
  have he' : (s:ℝ) ≤ e := by exact_mod_cast he
  have h₃ : 2 ≤ e := by exact_mod_cast (show (2:ℝ) ≤ e by linarith)
  obtain ⟨d,rfl⟩ : ∃ d,e=d+2 := ⟨e-2,by omega⟩
  have hc := InZone.larger R hg hs hp hv ht h₂ (d := s) (by linarith) he (lt_add_one p) hu
  have hr := R.recedes hg hs hp.profile hv (R.predicts (ht (d+2)).choose_spec)
  have hq : (R.predictor v t (d+2)).TargetJets bg _ := request_jets P.far _ hg hr (by omega)
  have hh := TargetFamily.BufferedZone.mk hq hr (by linarith : 2 ≤ p+1) hc P.far
  have hd' : p+1 ≤ (d:ℝ) := by push_cast at he';linarith
  exact R.identify hg hs hp.profile hv (ht (d+2)).choose_spec
    (TargetFamily.solve_zone hp hg hs hh hd' (R.vanishes hg hs hp.profile))
theorem zone_error (d : ℕ) :
    (R.selection v t s - R.series v d) =o[m] (fun x => |v x|^(d+3)) := by
  have ha := R.capture_zone hg hs hp hv ht h₂ hd hu (show s ≤ s+d+3 by omega)
  have hb := R.capture_zone hg hs hp hv ht h₂ hd hu (e := s) le_rfl
  have he := Captured.agree R hg hs hp.profile hv (show s ≤ s+d+3 by omega) hb ha
  have h₁ := ha.residual.trans_isBigO (height_dominates hv (show d+3 ≤ s+d+3+1 by omega))
  have h₂ := R.series_tail hg hs hp.profile hv (show d ≤ s+d+3 by omega)
  refine (h₁.add h₂).congr' ?_ .rfl
  filter_upwards [he] with x he
  simp only [Pi.sub_apply,sub_add_sub_cancel,he]
theorem zone_close (d : ℕ) :
    ∃ C,Gaussian.Request.Receding (R.request v (R.chosenAt v t s) d) y C m := by
  obtain ⟨C,hC⟩ := ht d
  refine ⟨‖w‖+C,R.recedes hg hs hp.profile hv ?_⟩
  filter_upwards [R.predicts hC,(R.zone_error hg hs hp hv ht h₂ hd hu d).bound one_pos] with x hx hu
  let X := R.request v (R.pose v t d) d x
  change ‖R.chosenAt v t s x-X.taylor‖ ≤ (‖w‖+C)*|(Flags.point _ _).im|^(d+3)
  rw [point_im,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (R.pose v t d x) _).trans (add_le_add ?_ ?_)
  · rw [chosenAt,pose,add_sub_add_left_eq_sub,← sub_smul,norm_smul,mul_comm]
    rw [Pi.sub_apply,one_mul,Real.norm_of_nonneg (by positivity)] at hu
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  change ‖R.pose v t d x-X.taylor‖ ≤ C*|(Flags.point _ _).im|^(d+3) at hx
  rwa [point_im] at hx
end Hilbert16.Flags.Layout.ArcCenters.RootArc
end
end -- module Hilbert16.Flags.SideCapture
section -- module Hilbert16.Flags.ZoneSeed
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.BandRoot
variable (H : ℂ × ℂ → ℂ) (d : ℕ)
public def solveAt (z : ℂ) := seed H d z + nearestZero (fun s => H (z,seed H d z+s))
lemma solveAt_axis (u : ℝ) (hz : H (u,along H u) = 0) : solveAt H d u = along H u := by
  have he : nearestZero (fun s => H (u,along H u+s)) = 0 :=
    nearestZero_eq (r := 0) (by simp) (by simpa) (fun y hy _ => norm_le_zero_iff.mp hy)
  rw [solveAt,seed_axis,he,add_zero]
variable {H} {g : ℂ → ℂ} {u : ℝ}
namespace Germ
variable (h : Germ H g u)
include h
lemma agreesAt : solveAt H d ∘ ofReal =ᶠ[𝓝 u] along H := by
  filter_upwards [h.agrees, continuous_ofReal.continuousAt.eventually h.zeros] with t he hz
  exact solveAt_axis H d t (by rw [he];exact hz)
end Germ
public def SafeAt (H : ℂ × ℂ → ℂ) (d : ℕ) (z : ℂ) :=
  dist (solveAt H d z) (seed H d z) ≤ |z.im|^(d+1)/2 ∧ H (z,solveAt H d z) = 0 ∧
    ∀ t,dist t (seed H d z) ≤ |z.im|^(d+1) → H (z,t) = 0 → t = solveAt H d z
theorem Germ.holomorphicAt {z : ℂ} (h : Germ H g z.re) (ha : AnalyticAt ℂ H (z,solveAt H d z))
    (hd : deriv (fun t => H (z,t)) (solveAt H d z) ≠ 0) (hs : ∀ᶠ s in 𝓝 z,SafeAt H d s) :
    AnalyticAt ℂ (solveAt H d) z :=
  trial_analytic ha hd (h.continuous_seed d rfl) (continuous_im.continuousAt.abs.pow (d+1)) hs
end Hilbert16.Flags.BandRoot
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
public def landingAt (s : ℕ) (x : β) := prolong (φ x) (lift w) (BandRoot.solveAt (P.equation bg w F φ x) s)
variable {P bg w F φ} {c : ℝ} {g : β → ℂ → ℂ}
variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg (lift w) F c W₀)
  (ha : P.Data φ) (h : (P.solved hg hs hp).Corrects bg w F (translate φ w (P.move bg w F)) g)
include hg hs hp ha h
namespace Corrects
variable (v : β → ℝ)
variable (s : ℕ)
lemma select_at :
    ∀ᶠ x in m,BandRoot.solveAt ((P.equation bg w F φ) x) s (P.atHeight v x) = (P.move bg w F x:ℂ)+((proxy hg hs hp ha h)).selection v (P.observed (translate φ w (P.move bg w F)) v) s x := by
  filter_upwards [seed_eq hg hs hp ha h v s] with x hx
  rw [BandRoot.solveAt,hx,add_assoc]
  simp only [add_assoc,move_fiber hg hs hp ha h]
  rfl
lemma reaches_at (d : ℕ) :
    ∀ᶠ x in m,P.provision bg w F φ d x (P.atHeight v x) = ((proxy hg hs hp ha h)).pose v (P.observed (translate φ w (P.move bg w F)) v) d x ∧
      P.landingAt bg w F φ s x (P.atHeight v x) = ((proxy hg hs hp ha h)).chosenAt v (P.observed (translate φ w (P.move bg w F)) v) s x := by
  filter_upwards [seed_eq hg hs hp ha h v d,select_at hg hs hp ha h v s] with x h₁ h₂
  simp only [provision,landingAt,prolong,h₁,h₂,add_smul,← add_assoc]
  exact ⟨rfl,rfl⟩
lemma safe_at (hc : ((proxy hg hs hp ha h)).Captured v (P.observed (translate φ w (P.move bg w F)) v) s (s+1) W₀) : ∀ᶠ x in m,SafeAt ((P.equation bg w F φ) x) s (P.atHeight v x) := by
  filter_upwards [seed_eq hg hs hp ha h v s,select_at hg hs hp ha h v s,hc.close,hc.zero,hc.unique] with x h₁ h₂ h₃ h₄ h₅
  have hh : (P.atHeight v x).im = v x := point_im _ _
  rw [SafeAt,h₁,h₂,dist_add_left,hh,move_fiber hg hs hp ha h]
  refine ⟨h₃,h₄,fun t ht hz => ?_⟩
  let s := t - (P.move bg w F x:ℂ)
  have he : t = (P.move bg w F x:ℂ)+s := by simp [s]
  rw [he,dist_add_left] at ht
  rw [he,move_fiber hg hs hp ha h] at hz
  rw [he,h₅ s ht hz]
lemma seam_at (d : ℕ) :
    ∀ᶠ x in m,P.provision bg w F φ d x ∘ ofReal =ᶠ[𝓝 (P.u x)] ((proxy hg hs hp ha h)).path x ∘ ofReal ∧
      P.landingAt bg w F φ s x ∘ ofReal =ᶠ[𝓝 (P.u x)] ((proxy hg hs hp ha h)).path x ∘ ofReal := by
  filter_upwards [agrees hg hs hp ha h] with x hh
  constructor
  · filter_upwards [hh.agrees] with u hu
    rw [comp_apply,comp_apply,branch_path,provision,prolong,seed_axis,hu];rfl
  filter_upwards [(hh.agreesAt s).trans hh.agrees] with u hu
  rw [comp_apply,comp_apply,branch_path,landingAt,prolong]
  exact congrArg (fun a => φ x u + a • lift w) hu
lemma landAt_jets (d : ℕ) (hd : 0 < d) :
    (P.scene bg (P.landingAt bg w F φ s) v).TargetJets bg (((proxy hg hs hp ha h)).request v (((proxy hg hs hp ha h)).chosenAt v (P.observed (translate φ w (P.move bg w F)) v) s) d) :=
  ⟨hd,.of_forall fun _ => rfl,(reaches_at hg hs hp ha h v s d).mono (fun _ h => h.2.symm),
    scene_reach hg hs hp ha h v ((seam_at hg hs hp ha h s d).mono fun _ h => h.2)⟩
end Corrects
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.ZoneSeed
section -- module Hilbert16.Flags.ZoneEntry
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ) (v : β → ℝ) (A p : ℝ) (s : ℕ)
public def Zoned :=
  ∀ᶠ x in m,P.atHeight v x ∈ L.targetZone (P.a x) (fun i => bg i ∘ P.provision bg w F φ s x) A B p (Fin.last n)
public structure Admitted : Prop where
  safe : ∀ᶠ x in m,SafeAt (P.equation bg w F φ x) s (P.atHeight v x)
  tight : ∀ᶠ x in m,P.atHeight v x ∈ L.strictZone (P.a x) (fun i => bg i ∘ P.landingAt bg w F φ s x) A B (p+1) (Fin.last n)
  visits : Tendsto (P.scene bg (P.landingAt bg w F φ s) v).point m (L.wideFilter y bg A)
  jets : ∀ d,0 < d → ∃ Q : β → Gaussian.Request ι d,∃ C,
    (P.scene bg (P.landingAt bg w F φ s) v).BufferedZone A y bg Q C (p+1)
variable {P bg w F φ v A p s} {c : ℝ} {g : β → ℂ → ℂ}
variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hp : L.WidePivot y bg (lift w) F c A) (ha : P.Data φ)
  (h : (P.solved hg hs hp.profile).Corrects bg w F (translate φ w (P.move bg w F)) g)
  (hb : P.Around φ) (hv : Tendsto v m (𝓝 0)) (h₂ : 2 ≤ p) (hd : p+4 ≤ (s:ℝ))
  (hc : P.Zoned bg w F φ v A p s)
namespace Corrects
include hg hs hp ha h hb hv h₂ hd hc
theorem in_zone : ((proxy hg hs hp.profile ha h)).InZone v (P.observed (translate φ w (P.move bg w F)) v) A (p+1) s := by
  obtain ⟨C,ht⟩ := entry hg hs hp.profile ha h hb hv s
  have hd' : 0 < s := by exact_mod_cast (show (0:ℝ) < s by linarith)
  let Y := ((proxy hg hs hp.profile ha h)).predictor v (P.observed (translate φ w (P.move bg w F)) v) s
  have hr := ((proxy hg hs hp.profile ha h)).recedes hg hs hp.profile hv (((proxy hg hs hp.profile ha h)).predicts ht)
  have hX := provision_jets hg hs hp.profile ha h v s hd'
  have hY : Y.TargetJets bg _ := request_jets P.far _ hg hr hd'
  have hu : (Y.ord-((P.scene bg (P.provision bg w F φ s) v)).ord) =O[m] (fun x => |(((P.scene bg (P.provision bg w F φ s) v)).place x).im|^(s+3)) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [hX.target,hY.target] with x hx hy
    change ‖Y.ord x-((P.scene bg (P.provision bg w F φ s) v)).ord x‖ ≤ _
    rw [← hx,← hy,sub_self,norm_zero,zero_mul]
  exact (hX.compare_zone (U := Y) hr hg hs rfl rfl hY.reach s hu hp.pos h₂ (lt_add_one p) (by linarith) hc).mono fun _ h => h.1
theorem admitted : P.Admitted bg w F φ v A p s := by
  have hd' : 0 < s := by exact_mod_cast (show (0:ℝ) < s by linarith)
  have he := entry hg hs hp.profile ha h hb hv
  have h₃ := in_zone hg hs hp ha h hb hv h₂ hd hc
  have h₄ : 2 ≤ p+1 := by linarith
  have h₅ : p+1+3 ≤ (s:ℝ) := by linarith
  have hq := ((proxy hg hs hp.profile ha h)).capture_zone hg hs hp hv he h₄ h₅ h₃ le_rfl
  have hX := provision_jets hg hs hp.profile ha h v s hd'
  have hr := ((proxy hg hs hp.profile ha h)).recedes hg hs hp.profile hv (((proxy hg hs hp.profile ha h)).predicts (he s).choose_spec)
  have hZ := landAt_jets hg hs hp.profile ha h v s s hd'
  have hf : (((P.scene bg (P.landingAt bg w F φ s) v)).ord-((P.scene bg (P.provision bg w F φ s) v)).ord) =O[m] (fun x => |(((P.scene bg (P.provision bg w F φ s) v)).place x).im|^(s+3)) := by
    refine IsBigO.of_bound ‖lift w‖ ?_
    filter_upwards [hX.target,hZ.target,(((proxy hg hs hp.profile ha h)).zone_error hg hs hp hv he h₄ h₅ h₃ s).bound one_pos] with x hx hz hu
    change ‖((P.scene bg (P.landingAt bg w F φ s) v)).ord x-((P.scene bg (P.provision bg w F φ s) v)).ord x‖ ≤ ‖lift w‖*‖|(Flags.point (P.u x) (v x)).im|^(s+3)‖
    rw [← hx,← hz,point_im]
    change ‖((proxy hg hs hp.profile ha h)).chosenAt v (P.observed (translate φ w (P.move bg w F)) v) s x-((proxy hg hs hp.profile ha h)).pose v (P.observed (translate φ w (P.move bg w F)) v) s x‖ ≤ _
    rw [RootArc.chosenAt,RootArc.pose,add_sub_add_left_eq_sub,← sub_smul,norm_smul,mul_comm]
    rw [one_mul] at hu
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  have ht := hX.compare_zone (U := (P.scene bg (P.landingAt bg w F φ s) v)) hr hg hs rfl rfl hZ.reach s hf hp.pos h₂ (lt_add_one p) (by linarith) hc
  refine ⟨safe_at hg hs hp.profile ha h v s hq,ht,hq.interior.congr' ?_,fun d hd => ?_⟩
  · filter_upwards [hZ.target,hZ.reach] with x hx hr
    rw [hr.point,← hx];rfl
  obtain ⟨C,hC⟩ := ((proxy hg hs hp.profile ha h)).zone_close hg hs hp hv he h₄ h₅ h₃ d
  exact ⟨_,C,landAt_jets hg hs hp.profile ha h v s d hd,hC,h₄,ht.mono fun _ h => h.1,P.far⟩
end Corrects
include hg hs hp ha hb hv h₂ hd hc
theorem Data.admitted (hi : L.incoming y bg F) : P.Admitted bg w F φ v A p s := by
  obtain ⟨g,h⟩ := ha.branch hg hs hp.profile hi
  exact Corrects.admitted hg hs hp ha h hb hv h₂ hd hc
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.ZoneEntry
section -- module Hilbert16.Flags.ZoneHolomorphic
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable {P bg w F φ} {v : β → ℝ} {c A p : ℝ} {d : ℕ} [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hp : L.WidePivot y bg (lift w) F c A) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (h₂ : 2 ≤ p) (hd : p+5 ≤ (d:ℝ)) (hc : P.Zoned bg w F φ v A p d)
include hg hs hp hi ha hb hv h₂ hd hc
theorem Data.open_side :
    ∀ᶠ x in m,L.Tight (P.a x) (((P.scene bg (P.provision bg w F φ d) v)).background x) (Fin.last n) (P.atHeight v x) ∧
      L.targetZone (P.a x) (((P.scene bg (P.provision bg w F φ d) v)).background x) A (B+1) (p+1) (Fin.last n) ∈ 𝓝 (P.atHeight v x) := by
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith)
  obtain ⟨⟨Q,C,hr,hQ⟩,ht⟩ := ha.regionsAt hg hs hp.profile hi hb hv d hd'
  have hz := TargetFamily.BufferedZone.mk hQ hr h₂ hc P.far
  have hu := hz.tight hg hs hp.pos (lt_add_one p) (by linarith)
  filter_upwards [ht,hu,near_background hg (hr.target_limit.congr' hQ.target)] with x ht hu hj
  have h₀ : (P.atHeight v x).re = P.u x := point_re _ _
  refine ⟨hu.1,neighbor_zone hu.2.2 ?_ ?_ hu.2.1⟩
  · rw [h₀];exact ht.2 _
  intro j hj'
  change ContinuousAt (L.path (P.a x) (fun j => bg j ∘ (P.provision bg w F φ d) x) _) _
  rw [joint_path_comp]
  have he := L.jointPath_analytic (i := j) (fun k _ => hj k) (fun k hk => hu.1.2.2 _ (hk.trans hj'))
  exact he.continuousAt.comp_of_eq (continuousAt_id.prodMk ht.1) rfl
theorem Data.safe_side :
    ∀ᶠ x in m,∀ᶠ s in 𝓝 (P.atHeight v x),SafeAt ((P.equation bg w F φ) x) d s := by
  let G := ha.nearby.reindex (P.re_hover v)
  let ψ := φ ∘ (Prod.fst : β × ℂ → β)
  let t := im ∘ (Prod.snd : β × ℂ → ℂ)
  have hψ : G.Data ψ := ha.localizes.reindex (P.re_hover v)
  have hψ' : G.Around ψ := (hb.localizes ha).reindex (P.re_hover v)
  have ht : Tendsto t (hover m (P.atHeight v)) (𝓝 0) := by
    refine hover.nearby (g := fun _ => im) (.of_forall fun _ => continuous_im.continuousAt) ?_
    exact hv.congr' (.of_forall fun _ => (point_im _ _).symm)
  have hpoint (p : β × ℂ) : G.atHeight t p = p.2 := point_re_im _
  have hh := ha.open_side hg hs hp hi hb hv h₂ hd hc
  have hr : G.Zoned bg w F ψ t A (p+1) d := by
    refine hover.every.mpr ?_
    filter_upwards [hh] with x hx
    filter_upwards [hx.2] with s hs
    rw [hpoint]
    exact hs
  have hu := (hψ.admitted hg hs hp hψ' ht (by linarith) (by linarith) hr hi).safe
  filter_upwards [hover.every.mp hu] with x hx
  filter_upwards [hx] with s hs
  rw [hpoint] at hs
  exact hs
theorem Data.side_holomorphic :
    ∀ᶠ x in m,AnalyticAt ℂ (BandRoot.solveAt ((P.equation bg w F φ) x) d) (P.atHeight v x) ∧
      AnalyticAt ℂ (P.landingAt bg w F φ d x) (P.atHeight v x) ∧
        ∀ᶠ z in 𝓝 (P.atHeight v x),(P.equation bg w F φ) x (z,BandRoot.solveAt ((P.equation bg w F φ) x) d z) = 0 := by
  obtain ⟨g,h⟩ := ha.branch hg hs hp.profile hi
  have ht := ha.open_side hg hs hp hi hb hv h₂ hd hc
  have hs' := ha.admitted hg hs hp hb hv h₂ (by linarith) hc hi
  have hu := hs'.visits
  obtain ⟨Q,C,hQ⟩ := hs'.jets 1 one_pos
  have hh := near_background hg (hQ.recedes.target_limit.congr' hQ.jets.target)
  filter_upwards [ha.safe_side hg hs hp hi hb hv h₂ hd hc,ht,hu.eventually hp.profile.analytic,(hp.profile.speed.comp hu).eventually_ne hp.profile.unit,
    hh,hQ.jets.reach,Corrects.agrees hg hs hp.profile ha h,hb.regular hv] with x hq ht hf hd hg he hG hx
  let z := P.atHeight v x
  let r := BandRoot.solveAt ((P.equation bg w F φ) x) d z
  let J := fun t : ℂ × ℂ => (t.1,φ x t.1 + t.2 • lift w)
  have hj : AnalyticAt ℂ J (z,r) := analyticAt_fst.prod ((hx.comp_of_eq analyticAt_fst rfl).add (analyticAt_snd.smul analyticAt_const))
  have hpoint : L.jointPoint bg (P.a x) (J (z,r)) = ((P.scene bg (P.landingAt bg w F φ d) v)).point x := he.point.symm
  have hd' : AnalyticAt ℂ ((P.equation bg w F φ) x) (z,r) := by
    have hb : AnalyticAt ℂ (L.jointPoint bg (P.a x)) (J (z,r)) :=
      L.jointPoint_analytic bg hg (fun j => ht.1.2.2 j (Fin.le_last j))
    exact hf.comp_of_eq (hb.comp hj) hpoint
  let t := L.jointPoint bg (P.a x) (z,φ x z)
  have ht' (s : ℂ) : L.trialPoint bg (lift w) t s = L.jointPoint bg (P.a x) (J (z,s)) := L.joint_trial bg (lift w) _ _ _ s
  have he : (fun s => (P.equation bg w F φ) x (z,s)) = L.trialField bg (lift w) F t := funext fun s => congrArg F (ht' s).symm
  have hh : deriv (fun s => (P.equation bg w F φ) x (z,s)) r ≠ 0 := by
    have hg' := L.trial_deriv bg (lift w) (F := F) (w := t) (t := r)
      (by rw [ht',hpoint];exact hg) (by rw [ht',hpoint];exact hf)
    rw [he,hg'.deriv,ht',hpoint];exact hd
  have hu : z.re = P.u x := point_re _ _
  have hg := (hu.symm ▸ hG).holomorphicAt d hd' hh hq
  exact ⟨hg,hx.add (hg.smul analyticAt_const),hq.mono fun _ h => h.2.1⟩
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.ZoneHolomorphic
section -- module Hilbert16.Flags.IntermediateTrace
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.DiscEstimate
public structure TinySpan (f : ℂ → ℂ) (a : ℂ) (N : ℕ) (ε : ℝ) (z : ℂ) : Prop where
  analytic : AnalyticAt ℂ f (z.re:ℂ)
  coeff : ∀ j ≤ N,‖iteratedDeriv j f (z.re:ℂ)/(j.factorial:ℂ)‖ ≤ ε
  taylor : ‖a-poly f z.re N z‖ ≤ ε*|z.im|^N
variable {f g : ℂ → ℂ} {z a b : ℂ} {N : ℕ} {ε : ℝ}
lemma TinyJet.span (h : TinyJet f N ε z) : TinySpan f (f z) N ε z :=
  ⟨h.analytic,h.coeff,h.taylor⟩
lemma TinySpan.congr (h : TinySpan f a N ε z) (he : f =ᶠ[𝓝 (z.re:ℂ)] g) (ha : a = b) :
    TinySpan g b N ε z := by
  refine ⟨h.analytic.congr he,fun k hk => ?_,?_⟩
  · rw [← he.iteratedDeriv_eq];exact h.coeff k hk
  simpa only [poly,← he.iteratedDeriv_eq,← ha] using h.taylor
end Hilbert16.Flags.DiscEstimate
namespace Hilbert16.Flags.Layout.Moving
open DiscEstimate Expansion
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {δ : ℝ}
  {Y : Type} {R : β → TestPath.Bands Y} {w : List ℝ}
public def Shadows (k : ℕ) (i : Fin (n+1)) (G F : β × ℂ → ℂ) :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ),G =ᶠ[T.points k (T.active i δ)] F
public def TraceTo (k : ℕ) (i : Fin (n+1)) (G F : β × ℂ → ℂ) :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,∀ ε > 0,∀ᶠ x in T.points k (T.active i δ),
    AnalyticAt ℂ (sectionAt x.1 G) (x.2.re:ℂ) → TinySpan (sectionAt x.1 G) (F x) N ε x.2
public def CenterTails (T : L.Moving m A B U p) (R : β → TestPath.Bands Y) (k : ℕ) (w : List ℝ) (i : Fin (n+1)) :=
  ∀ j ≤ i,T.FastTail R j k (w++List.replicate (i.val-j.val) 0) (raw R (w++List.replicate (i.val-j.val) 0))
lemma patch_shadow (hi : i ≠ 0) (he : δ ∈ Ioc (0:ℝ) (1/4)) :
    T.Shadows k (prev i) (T.patch i δ G F) F := by
  filter_upwards [TestPath.small_parameters he.1] with ε hε
  filter_upwards [T.here _ _] with x hx
  exact T.patch_outer ((T.D x.1).blend_zero (TestPath.full he) (fun hz => hx.1.2 _ (prev_lt hi)
    ((T.D x.1).core_antitone (TestPath.full he) ⟨hε.1,hε.2.trans (TestPath.full he).2⟩ hε.2 hz))).eq_of_nhds
variable {T}
lemma FastTail.congr_shadow {T : L.Moving m A B U p} (h : T.FastTail R i k w F) (he : T.Shadows k i G F) :
    T.FastTail R i k w G := by
  obtain ⟨δ,he,hd⟩ := (he.and (TestPath.small_parameters one_pos)).exists
  obtain ⟨c,hc,C,h⟩ := h
  refine ⟨c,hc,C,?_⟩
  filter_upwards [h,he.filter_mono (T.flank_active i k hd)] with x h he
  by_cases hi : i=0 <;> simpa only [hi,↓reduceIte,Pi.sub_apply,he] using h
lemma center_cons (hi : i ≠ 0) (hj : j ≤ prev i) :
    w ++ List.replicate (i.val-j.val) (0:ℝ) = w ++ [0] ++ List.replicate ((prev i).val-j.val) 0 := by
  have he : (prev i).val+1 = i.val := by have ht := prev_lt hi;change i.val-1+1=_;change i.val-1 < i.val at ht;omega
  rw [show i.val-j.val = ((prev i).val-j.val)+1 by omega,List.replicate_succ,List.append_assoc]
  rfl
lemma CenterTails.lower {T : L.Moving m A B U p} (h : T.CenterTails R k w i) (hi : i ≠ 0) (hd : k ≤ d) :
    T.CenterTails R d (w++[0]) (prev i) := by
  intro j hj
  rw [← center_cons hi hj]
  exact decay_flank_later (h j (hj.trans (prev_lt hi).le)) hd
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.IntermediateTrace
section -- module Hilbert16.Flags.TraceBranch
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open DiscEstimate Expansion
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {i j : Fin (n+1)} {k d : ℕ} {G F H : β × ℂ → ℂ} {ε : ℝ}
  {Y : Type} {R : β → TestPath.Bands Y} {w : List ℝ}
lemma TraceTo.unpatch (h : T.TraceTo k j (T.patch i ε G H) F) (he : ε ∈ Ioc (0:ℝ) (1/4)) :
    T.TraceTo k j G F := by
  filter_upwards [h] with δ h N ξ hx
  filter_upwards [h N ξ hx,T.here _ _] with x h hx ha
  let D := T.D x.1
  have hu := (T.back _ _).trans_le hx.2
  have hz : (x.2.re:ℂ) ∈ D.core i 1 :=
    (D.core_iff ⟨one_pos,le_rfl⟩).mpr ⟨D.ray_sector i hu.le,D.ray_margin i hu.le⟩
  have hh := T.patch_germ (x := (x.1,x.2.re)) (G := G) (F := H) he hu hz
  exact (h (ha.congr hh.symm)).congr hh rfl
variable [m.NeBot] {μ : Fin (n+1) → ℝ} {c' : ℂ} [Zero Y]
  (hl : T.Leaf R μ 0 c' i w d) (hh : ∀ j,j ≠ 0 → μ j = 0) (hv : 0 < μ 0) (h : T.Expands R)
  (hg : T.Passable R i k w G) (hd : T.ThinDefect k (T.zone i) G)
  (ht : T.CenterTails R k w i) (hs : T.Shadows k i G (raw R w))
include hl hh hv h hg hd ht hs
lemma Leaf.trace_here : T.TraceTo (k+d+1) i G (raw R w) := by
  have hf : T.FastTail R i k w (raw R w) := by simpa using ht i le_rfl
  have hu (ε : ℝ) := hl.whole_trace (ε := ε) hh hv h hg hd (hf.congr_shadow hs)
  filter_upwards [hs] with δ hs N ε he
  filter_upwards [(hu ε N he).filter_mono (T.active_zone i δ _),hs.filter_mono (T.later (show k ≤ k+d+1 by omega))]
    with x hu hs ha
  exact (hu ha).span.congr .rfl hs
theorem Leaf.trace_branch (hj : j ≤ i) :
    T.TraceTo (k+d+1) j G (raw R (w++List.replicate (i.val-j.val) 0)) := by
  induction hl generalizing k G with
  | terminal w I hb hc hc' =>
    have hj' := le_antisymm hj (Fin.zero_le _)
    subst j
    simpa using (Leaf.terminal w I hb hc hc').trace_here hh hv h hg hd ht hs
  | step i w I hi hb d hu ih =>
    rcases hj.eq_or_lt with rfl|hj
    · simpa using (Leaf.step _ _ _ hi hb _ hu).trace_here hh hv h hg hd ht hs
    obtain ⟨δ,he,hP⟩ := ((TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)).and
      (hg.advance_eventually hi hb h)).exists
    have hz : weight (T.Z i) (μ i) = 1 := by ext x;simp [weight,hh i hi]
    rw [hz,one_mul,hh i hi] at hP
    rw [hh i hi] at ih
    have hd := hd.patch he hP.regular.costs (by omega)
    have hj' : j ≤ prev i := by change j.val ≤ i.val-1;omega
    have he' := ih hP hd (ht.lower hi (by omega)) (T.patch_shadow hi he) hj'
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega,center_cons hi hj']
    exact he'.unpatch he
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.TraceBranch
section -- module Hilbert16.Flags.CenterTails
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Expansion
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {A B U p : ℝ} {J K : Set Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {D : Tree n Y (q+1)} {bg : Fin (n+1) → Y → ℂ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {k : ℕ} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {h : q+1 ≤ n+1}
lemma Moving.Match.fastTail (hr : T.Match ord R w D) (hv : D.Cleared J 0) (hz : EqOn D.centerValue 0 J)
    (hi : T.Inputs bg J K ord)
    (hg : Decays (T.flank (top h) k) (T.re (top h)) (T.eval ord D.root-T.eval ord (D.next 0).root)) :
    T.FastTail R (top h) k w (Moving.raw R w) := by
  rw [hr.root,FastTail]
  split
  · rename_i he
    have hh : q = 0 := congrArg Fin.val he
    subst q
    have hn : (D.next 0).Null J := hv.next.zero_terminal hz
    have he : T.eval ord (D.next 0).root =ᶠ[T.flank (top h) k] 0 := by
      filter_upwards [hi.band.mem.filter_mono ((T.flank_le 0 k).trans (T.later (Nat.zero_le k)))] with x hx
      cases hu : D.next 0 with
      | pair G =>
        rw [hu] at hn
        exact hn [] _ (hi.subset hx) _
    obtain ⟨c,hc,C,hg⟩ := hg
    refine ⟨c,hc,C,?_⟩
    filter_upwards [hg,he] with x hx he
    simpa only [Pi.sub_apply,he,Pi.zero_apply,sub_zero] using hx
  cases D with
  | step F S H => rw [hr.child];exact hg
public def CenterFits (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (D : Tree n Y (q+1))
    (h : q+1 ≤ n+1) (k : ℕ) (A : ℝ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y},
    T.Inputs bg J K ord → ∀ {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ},T.Match ord R w D → T.CenterTails R k w (top h)
lemma SideTree.center_fits (hd : L.SideTree bg J D.trim h) (hl : D.Legal J)
    (hv : D.Cleared J 0) (hz : EqOn D.centerValue 0 J) (hJ : IsCompact J) :
    ∃ k,∀ᶠ A in atTop,L.CenterFits bg J D h k A := by
  induction q with
  | zero =>
    obtain ⟨c,hc,C,hC⟩ := (hd.1 J Subset.rfl hJ).surplus 0
    rw [sideTail_center hl] at hC
    obtain ⟨k,hk⟩ := hC
    refine ⟨k,?_⟩
    filter_upwards [hk] with A ha β m _ B U p T ord K hi R w hr j hj
    have hj' : j = top h := le_antisymm hj (Fin.zero_le _)
    subst j
    simpa using hr.fastTail (h := h) hv hz hi ⟨c,hc,C,ha T hi⟩
  | succ q ih =>
    obtain ⟨c,hc,C,hC⟩ := (hd.1 J Subset.rfl hJ).surplus 0
    rw [sideTail_center hl] at hC
    obtain ⟨k,hk⟩ := hC
    have hD := hd.2 0
    rw [Tree.trim_center] at hD
    have he : (D.next 0).centerValue = D.centerValue := by cases D;rfl
    obtain ⟨s,hs⟩ := ih hD (hl.unroll.2 0) hv.next (he.symm ▸ hz)
    refine ⟨max k s,?_⟩
    filter_upwards [hk,hs] with A ha hs β m _ B U p T ord K hi R w hr j hj
    rcases hj.eq_or_lt with rfl|hj
    · have hf := hr.fastTail (h := h) hv hz hi ⟨c,hc,C,ha T hi⟩
      simp only [Nat.sub_self,List.replicate_zero,List.append_nil]
      exact Moving.decay_flank_later hf (le_max_left _ _)
    have hi' : top h ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt hj)
    have hj' : j ≤ prev (top h) := by change j.val ≤ (top h).val-1;omega
    have hm : T.Match ord R (w++[0]) (D.next 0) := by cases D;exact hr.next 0
    rw [Moving.center_cons hi' hj']
    exact Moving.decay_flank_later (hs T hi hm j hj') (le_max_right _ _)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.CenterTails
section -- module Hilbert16.Flags.CenterTrace
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Flags
variable {Y : Type} {n q : ℕ}
public def centerRow (D : Tree n Y (n+1)) (i : Fin (n+1)) := D.rows (List.replicate (n-i.val) 0)
lemma rows_cons (D : Tree n Y (q+1)) (t : ℝ) (w : List ℝ) :
    D.rows (t::w) = (D.next t).rows w := by cases D;rfl
lemma erase_zero_rows (D : Tree n Y q) (h : q ≤ n+1) (d : ℕ) (hd : d ≤ q) :
    (D.eraseAt h 0).rows (List.replicate d 0) = D.rows (List.replicate d 0) - D.centerValue ∘ Prod.snd := by
  induction d generalizing q with
  | zero => simpa only [List.replicate_zero,rows] using D.erase_zero_root h
  | succ d ih =>
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    rw [List.replicate_succ,rows_cons,rows_cons,erase_zero_next,ih _ _ (by omega)]
    cases D;rfl
lemma erase_centerRow (D : Tree n Y (n+1)) (i : Fin (n+1)) :
    (D.eraseAt le_rfl 0).centerRow i = D.centerRow i-D.centerValue ∘ Prod.snd :=
  D.erase_zero_rows le_rfl _ (by omega)
end Hilbert16.Transfer.Tree
namespace Hilbert16.Flags.Layout
open Transfer Expansion
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {A B U p : ℝ} {J K : Set Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {D : Tree n Y (n+1)} {bg : Fin (n+1) → Y → ℂ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {k : ℕ}
variable [NormedSpace ℝ Y]
theorem Development.center_trace (h : L.Development bg J D) (hv : D.Cleared J 0)
    (hz : EqOn D.centerValue 0 J) (hc : IsCompact J) :
    ∃ s,∀ᶠ A in atTop,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
      (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord →
      ∀ i,T.TraceTo s i (T.eval ord D.root) (T.eval ord (D.centerRow i)) := by
  obtain ⟨v,hv',d,hd⟩ := h.legal.slowest_gap hv hz
  obtain ⟨a,ha⟩ := h.tree.fits
  obtain ⟨b,hb⟩ := (h.trim hv).side.center_fits h.legal hv hz hc
  let k := max a b
  refine ⟨k+(d+1),?_⟩
  filter_upwards [ha,hb] with A ha hb β m _ B U p T ord K hi i
  let W := T.delay k
  let R := W.bands ord J D
  have hW := hi.delay k
  have hf := ha.later (le_max_left a b) T hi
  have hg : W.Passable R (Fin.last n) 0 [] (W.eval ord D.root) := by
    refine ⟨by simp,Eventually.of_forall fun _ => trivial,hf.1.whole,?_⟩
    rw [(W.match_bands D J ord).root]
    exact .of_forall fun _ _ _ _ => rfl
  have hs : W.CenterTails R 0 [] (Fin.last n) := by
    intro j hj
    unfold Moving.FastTail
    rw [T.delay_flank,add_zero]
    exact Moving.decay_flank_later (hb T hi (T.match_bands D J ord) j hj) (le_max_right _ _)
  have he : W.Shadows 0 (Fin.last n) (W.eval ord D.root) (Moving.raw R []) := by
    rw [(W.match_bands D J ord).root]
    exact .of_forall fun _ => .rfl
  have hh : ∀ σ, W.Lateral ((0 : Y → ℂ) ∘ ord) σ 0 :=
    fun _ => Eventually.of_forall fun _ => tendsto_const_nhds
  have hD := hg.regular.costs.thin_defect
  rw [W.annulus_last] at hD
  have ht := (hf.leaf h.legal hW.subset hW.band hh hd).trace_branch
    (fun j hj => by rw [Exponent.slowest_axis,if_neg hj]) (by rw [Exponent.slowest_axis,if_pos rfl];exact hv')
    (ha.expands h.legal hW) hg hD hs he (Fin.le_last i)
  rw [Moving.TraceTo,zero_add,(W.match_bands D J ord).rows] at ht
  filter_upwards [ht] with δ ht N ε he
  specialize ht N ε he
  rw [T.delay_points] at ht
  exact ht
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.CenterTrace
section -- module Hilbert16.Flags.ZoneSpans
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer DiscEstimate
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {D : Tree n Y (n+1)}
  {y : Y} {F : Point n Y → ℂ} {g : Y → ℂ}
public def SpanJets (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : Y) (D : Tree n Y (n+1)) : Prop :=
  ∃ J ∈ 𝓝 y,∃ s,∀ᶠ A in atTop,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
    (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord →
      ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N : ℕ,∀ ε > 0,∀ᶠ x in T.points s (T.active i δ),
        TinySpan (Moving.sectionAt x.1 (T.eval ord D.root - D.centerValue ∘ ord))
          (T.eval ord (D.centerRow i) x - D.centerValue (ord x)) N ε x.2
theorem Development.span_jets [IsScalarTower ℝ ℂ Y] [ProperSpace Y] (h : L.Development bg J D) (hc : D.Cleared J 0)
    (hj : J ∈ 𝓝 y) : L.SpanJets bg y D := by
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hj
  let K := closedBall y r
  let E := D.eraseAt le_rfl 0
  have hK := h.restrict hh
  have hE : L.Development bg K E := hK.plus (Development.atom _ ((hK.legal.analytic_array _).neg))
  have h₀ : EqOn E.centerValue 0 K := by rw [Tree.center_array,Tree.eraseAt_coeff];exact fun _ _ => rfl
  have hv : E.Cleared K 0 := (hc.mono hh).erase le_rfl
  obtain ⟨k,hk⟩ := hE.center_trace hv h₀ (isCompact_closedBall _ _)
  obtain ⟨d,hd⟩ := hE.tests
  let s := k+d+1
  refine ⟨K,closedBall_mem_nhds _ hr,s,?_⟩
  filter_upwards [hk,hd] with A hk hd β m _ B U p T ord O hi i
  filter_upwards [hk T hi i] with δ hF N ε he
  have hF := hF N ε he
  have hg := (hd T hi).hol
  rw [T.delay_points,add_zero] at hg
  have hu := T.core_zone (Fin.last n) d ⟨one_pos,le_rfl⟩
  have hw := hu.trans (T.later (Nat.zero_le d))
  have hZ := eventually_all.mpr fun j => (T.Z_hol (Fin.le_last j) 0).filter_mono (T.sectors 0 _)
  have hb := hi.band.higher (Fin.zero_le (Fin.last n))
  have ha : ∀ᶠ x in T.points d (T.core (Fin.last n) 1),AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord E.root)) x.2 := by
    filter_upwards [hg.filter_mono hu,hZ.filter_mono hw,hb.hol.filter_mono hw] with x ha hz ho
    exact ha.comp_of_eq ((AnalyticAt.pi hz).prod ho) rfl
  have ht : T.eval ord E.root = T.eval ord D.root-D.centerValue ∘ ord := by
    rw [show E.root = _ from Tree.erase_zero_root D le_rfl];rfl
  have ht' : T.eval ord (E.centerRow i) = T.eval ord (D.centerRow i)-D.centerValue ∘ ord := by
    rw [show E = _ from rfl,Tree.erase_centerRow];rfl
  rw [ht'] at hF
  rw [← ht]
  filter_upwards [hF.filter_mono (T.later (show k ≤ s by unfold s;omega)),Moving.at_ray ha (show d < s by unfold s;omega)]
    with x hF ha
  exact hF ha.self_of_nhds
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ZoneSpans
section -- module Hilbert16.Flags.SpanSamples
noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer Gaussian DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  (L : Layout f l n) {B C A U p : ℝ} (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
namespace TargetFamily
variable {L y bg} {P : L.TargetFamily m B (Y := ι → ℂ)} {J K : Set (ι → ℂ)} {k : ℕ}
public def part (P : L.TargetFamily m B (Y := ι → ℂ)) (A p : ℝ) (i : Fin (n+1)) (δ : ℝ) :=
  m ⊓ 𝓟 {x | P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p i δ}
lemma Tested.part (T : P.Tested bg J K k A U p) (i : Fin (n+1)) {δ : ℝ} (he : δ ∈ Ioc (0:ℝ) 1) :
    Tendsto P.select (P.part A p i δ) (T.family.points k (T.family.active i δ)) := by
  intro s hs
  refine eventually_inf_principal.mpr ?_
  filter_upwards [T.same,T.stage,T.family.every.mp hs] with x hx ht h hs
  refine h _ ?_ ht
  have hu := (T.family.back _ _).le.trans ht
  apply (Matches.active T.family x hx.2.1 hu i he).mpr
  rw [hx.1]
  refine ⟨⟨⟨hu,hs.1.1.2⟩,hs.1.2⟩,fun j hj h => ?_⟩
  exact hs.2 j hj ⟨⟨hs.1.1.1,h.1.2⟩,h.2⟩
variable [l.NeBot] [m.NeBot] {Q : β → Gaussian.Request ι d}
lemma TargetJets.fixedTest (h : P.TargetJets bg Q) (ht : Request.Receding Q y C m)
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
    {M : ℝ} (hM : L.Fixed M) (hA : M ≤ A) (hj : J ∈ 𝓝 (lift y)) (k : ℕ) (hp : 2 ≤ p) :
    ∃ K,∃ T : P.Tested bg J K k A p p,T.line = fun z => (Q z.1).path y 1 0 z.2 := by
  obtain ⟨r,hr,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hj
  obtain ⟨S,hS⟩ := h.attains_line ht hg hs (Metric.closedBall_mem_nhds _ hr)
  obtain ⟨T,hT⟩ := S.tested_fixed hM hA (isCompact_closedBall _ _) hK k ⟨hp,le_rfl⟩
  exact ⟨_,T,hT.trans hS⟩
end TargetFamily
public def TestedSpans (A : ℝ) (D : Tree n (ι → ℂ) (n+1)) :=
  ∀ {β : Type} {m : Filter β} {d : ℕ} {B C p : ℝ}
    (P : L.TargetFamily m B (Y := ι → ℂ)) {Q : β → Gaussian.Request ι d},
    P.TargetJets bg Q → Request.Receding Q y C m → 2 ≤ p → ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
    ∀ N : ℕ,∀ ε > 0,∀ᶠ x in P.part A p i δ,TinySpan
      (L.onPath bg D.root (P.anchor x) ((Q x).path y 1 0)-D.centerValue ∘ (Q x).path y 1 0)
      (D.centerRow i (P.point x)-D.centerValue (P.ord x)) N ε (P.place x)
variable {L y bg} {D : Tree n (ι → ℂ) (n+1)}
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
include hg hs in
theorem SpanJets.tested [l.NeBot] (h : L.SpanJets bg (lift y) D) : ∀ᶠ A in atTop,L.TestedSpans y bg A D := by
  obtain ⟨J,hj,s,hh⟩ := h
  obtain ⟨M,hM⟩ := L.exists_fixed
  filter_upwards [hh,eventually_ge_atTop M] with A hh hA β m d B C p P Q hP ht hp i
  rcases m.eq_or_neBot with hm|hm
  · simp [TargetFamily.part,hm]
  obtain ⟨_,U,hU⟩ := hP.fixedTest ht hg hs hM hA hj (s+1) hp
  let T := U.family
  let φ := fun x => (Q x).path y 1 0
  let G := fun x : β × ℂ => (L.onPath bg D.root (P.anchor x.1) (φ x.1)-D.centerValue ∘ φ x.1) x.2
  have hg : T.eval U.line D.root - D.centerValue ∘ U.line =ᶠ[T.points 0 (T.core (Fin.last n) 1)] G := by
    have he := (T.core_zone (Fin.last n) 0 ⟨one_pos,le_rfl⟩).trans (T.zone_le (Fin.zero_le _) 0)
    filter_upwards [U.inputs.background.filter_mono he,(T.anchor _ _).eventually U.same] with x hb hu
    have hd : T.point U.line x = L.jointPoint bg (T.a x.1) (x.2,U.line x) :=
      Prod.ext (funext fun i => congrArg Complex.exp (L.jointPath_at hb i).symm) rfl
    change D.root (T.point U.line x)-D.centerValue (U.line x) = _
    rw [hd,hu.1,hU];rfl
  filter_upwards [hh T U.inputs i,TestPath.small_parameters one_pos] with δ hh hδ N ε he
  have hv := U.part i hδ
  have hd := (hh N ε he).filter_mono (T.later (Nat.le_succ s))
  filter_upwards [hv.eventually hd,hv.eventually (Moving.at_ray hg (by omega)),U.same_point.filter_mono inf_le_left]
    with x hx hr hu
  exact hx.congr hr (congrArg (fun t => D.centerRow i t-D.centerValue t.2) hu)
lemma LocalResolved.span_jets (h : L.LocalResolved bg (lift y) D) : L.SpanJets bg (lift y) D := by
  obtain ⟨J,hj,h⟩ := h
  obtain ⟨_,he⟩ := h.clean.first_zero h.signed.legal
  exact h.signed.span_jets he.cleared hj
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SpanSamples
section -- module Hilbert16.Flags.FrozenRows
noncomputable section
open Function Filter Set Topology Complex
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  (L : Layout f l n)
variable (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ) (A : ℝ)
public def RowFreezes (i : Fin (n+1)) (F : Point n (ι → ℂ) → ℂ) (S : RowFormula n (ι → ℂ)) :=
  ∀ {β : Type} {m : Filter β} {d : ℕ} {B C p : ℝ}
    (P : L.TargetFamily m B (Y := ι → ℂ)) {Q : β → Gaussian.Request ι d},
    P.TargetJets bg Q → Gaussian.Request.Receding Q y C m → 2 ≤ p →
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,∃ r > 0,∃ K,∀ᶠ x in P.part A p i δ,L.FrozenAt bg i F S N r (jetPrice i (P.point x) (P.place x) K) (P.point x)
public def FrozenRows (D : Tree n (ι → ℂ) (n+1)) :=
  ∀ i : Fin (n+1),∀ v : List ℝ,v.length+i.val = n →
    ∃ S,∀ᶠ a in atTop,L.RowFreezes bg y a i (D.rows v) S
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FrozenRows
section -- module Hilbert16.Flags.BalancedJets
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β E Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {i : Fin (n+1)} {V : β → ℝ} {q : β → E → Point n Y} {x : β → E} {y : Y}
  {bg : Fin (n+1) → Y → ℂ}
theorem balanced_jets (hv : Tendsto V m atTop)
    (he : ∀ᶠ a in m,∀ᶠ z in 𝓝 (x a),L.Balanced bg (q a z))
    (hy : Tendsto (fun a => (q a (x a)).2) m (𝓝 y)) (hb : ∀ j,L.dep j → ContDiffAt ℝ N (bg j) y)
    (hg : ExpJets m V N (fun a z => (q a z).2) x)
    (h₀ : ∀ j ≤ i,ExpBound m V (fun a => (q a (x a)).1 j))
    (hf : ∀ j ≤ i,¬L.dep j → ExpJets m V N (fun a z => (q a z).1 j) x) :
    ExpJets m V N (fun a z => lowerPoint i (q a z)) x := by
  have hs (j : Fin (n+1)) : j ≤ i → ExpJets m V N (fun a z => (q a z).1 j) x := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hj
      by_cases hd : L.dep j
      swap; exact hf j hj hd
      have h₁ (k : Fin (n+1)) : ExpJets m V N (fun a z => (L.coeff j k:ℂ)*(q a z).1 k) x := by
        by_cases h : L.coeff j k = 0
        · simpa [h] using ExpJets.const (N:=N) (x:=x) (fun _ => (0:ℂ)) (ExpBound.const hv 0)
        have hk := (L.coeff_le_child h).trans_lt (L.child_lt hd)
        exact (ih k hk (hk.le.trans hj)).smul _ hv
      have h₂ := ExpJets.fin_sum Finset.univ (fun k _ => h₁ k) hv
      have h₃ := (ExpJets.at_limit hv hy (hb j hd)).comp (x:=x) (f:=fun a z => (q a z).2) hg hv
      let H := fun a z => (∑ k,(L.coeff j k:ℂ)*(q a z).1 k) + bg j (q a z).2
      have hh : ExpJets m V N H x := h₂.add h₃ hv
      have hx : ∀ᶠ a in m,(fun z => Complex.exp (H a z)) =ᶠ[𝓝 (x a)] fun z => (q a z).1 j :=
        he.mono fun _ h => h.mono fun _ h => (h _ hd).symm
      exact (hh.exponential hv ((h₀ j hj).of_le (hx.mono fun _ h => (congrArg norm h.eq_of_nhds).le))).congr hx
  have hf (j : Fin (n+1)) : ExpJets m V N (fun a z => if j ≤ i then (q a z).1 j else 0) x := by
    by_cases hj : j ≤ i
    · simpa only [if_pos hj] using hs j hj
    simpa only [if_neg hj] using ExpJets.const (N:=N) (x:=x) (fun _ => (0:ℂ)) (ExpBound.const hv 0)
  exact (ExpJets.pi hf hv).prodMk hg hv
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.BalancedJets
section -- module Hilbert16.Flags.Drifting.Norm
noncomputable section
open Filter Function Set Complex Topology
namespace Hilbert16.CauchyGreen
variable {f g : ℂ → ℂ} {z : ℂ}
public def jetNorm (f : ℂ → ℂ) (z : ℂ) := ‖f z‖+‖fderiv ℝ f z‖
lemma jetNorm_nonneg (f : ℂ → ℂ) (z : ℂ) : 0 ≤ jetNorm f z := add_nonneg (norm_nonneg _) (norm_nonneg _)
lemma val_le_jetNorm (f : ℂ → ℂ) (z : ℂ) : ‖f z‖ ≤ jetNorm f z := le_add_of_nonneg_right (norm_nonneg _)
lemma deriv_le_jetNorm (f : ℂ → ℂ) (z : ℂ) : ‖fderiv ℝ f z‖ ≤ jetNorm f z := le_add_of_nonneg_left (norm_nonneg _)
lemma iterated_le_jetNorm (f : ℂ → ℂ) (z : ℂ) (k : ℕ) (hk : k ≤ 1) :
    ‖iteratedFDeriv ℝ k f z‖ ≤ jetNorm f z := by
  rcases (by omega : k=0 ∨ k=1) with rfl|rfl
  · rw [norm_iteratedFDeriv_zero]; exact val_le_jetNorm _ _
  rw [norm_iteratedFDeriv_one]; exact deriv_le_jetNorm _ _
lemma jetNorm_congr (he : f =ᶠ[𝓝 z] g) : jetNorm f z = jetNorm g z := by
  simp only [jetNorm,he.eq_of_nhds,he.fderiv_eq]
lemma jetNorm_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    jetNorm (fun w => f w+g w) z ≤ jetNorm f z + jetNorm g z := by
  unfold jetNorm
  rw [fderiv_fun_add hf hg]
  exact (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans_eq (by ring)
lemma jetNorm_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    jetNorm (fun w => f w*g w) z ≤ jetNorm f z * jetNorm g z := by
  unfold jetNorm
  rw [norm_mul,fderiv_fun_mul hf hg]
  have he := norm_add_le (f z • fderiv ℝ g z) (g z • fderiv ℝ f z)
  rw [norm_smul,norm_smul] at he
  nlinarith only [he,mul_nonneg (norm_nonneg (fderiv ℝ f z)) (norm_nonneg (fderiv ℝ g z))]
lemma calc_comp (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ g (f z)) :
    fderiv ℝ (g ∘ f) z = deriv g (f z) • fderiv ℝ f z := by
  have he := (hg.hasFDerivAt.restrictScalars ℝ).comp z hf.hasFDerivAt
  rw [he.fderiv]
  ext w
  change fderiv ℂ g (f z) (fderiv ℝ f z w) = deriv g (f z) * fderiv ℝ f z w
  rw [fderiv_eq_smul_deriv,smul_eq_mul,mul_comm]
lemma jetNorm_comp (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ g (f z)) :
    jetNorm (g ∘ f) z = ‖g (f z)‖ + ‖deriv g (f z)‖ * ‖fderiv ℝ f z‖ := by
  rw [jetNorm,calc_comp hf hg,norm_smul,comp_apply]
lemma dbar_analytic_comp (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ g (f z)) :
    dbar (g ∘ f) z = deriv g (f z) * dbar f z := by
  simp only [dbar,calc_comp hf hg,smul_apply,smul_eq_mul]
  ring
lemma dbar_jet_comp (hf : ContDiffAt ℝ 2 f z) (hg : AnalyticAt ℂ g (f z)) :
    jetNorm (dbar (g ∘ f)) z ≤ jetNorm (deriv g ∘ f) z * jetNorm (dbar f) z := by
  have he : dbar (g ∘ f) =ᶠ[𝓝 z] fun w => deriv g (f w) * dbar f w := by
    filter_upwards [hf.eventually (by norm_num),hf.continuousAt.eventually hg.eventually_analyticAt] with w hw hg
    exact dbar_analytic_comp (hw.differentiableAt (by norm_num)) hg.differentiableAt
  rw [jetNorm_congr he]
  exact jetNorm_mul ((hg.deriv.differentiableAt.restrictScalars ℝ).comp z (hf.differentiableAt (by norm_num)))
    ((dbar_contDiffAt (n := 1) hf).differentiableAt one_ne_zero)
lemma dbar_jet_zero (hf : AnalyticAt ℂ f z) : jetNorm (dbar f) z = 0 := by
  have he : dbar f =ᶠ[𝓝 z] fun _ => 0 := hf.eventually_analyticAt.mono fun _ hh => dbar_eq_zero hh.differentiableAt
  rw [jetNorm_congr he]; simp [jetNorm]
lemma norm_dbar (f : ℂ → ℂ) (z : ℂ) : ‖dbar f z‖ ≤ ‖fderiv ℝ f z‖ := by
  have h := norm_add_le (fderiv ℝ f z 1) (I*fderiv ℝ f z I)
  have h₁ := (fderiv ℝ f z).le_opNorm 1
  have h₂ := (fderiv ℝ f z).le_opNorm I
  simp only [norm_mul,norm_I,norm_one,one_mul,mul_one] at h h₁ h₂
  rw [dbar,norm_div,show ‖(2:ℂ)‖=2 by norm_num]
  linarith
lemma dbar_jet_add (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    jetNorm (dbar (fun w => f w+g w)) z ≤ jetNorm (dbar f) z + jetNorm (dbar g) z := by
  have he : dbar (fun w => f w+g w) =ᶠ[𝓝 z] fun w => dbar f w + dbar g w := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with w hw hh
    exact Gluing.dbar_add (hw.differentiableAt (by norm_num)) (hh.differentiableAt (by norm_num))
  rw [jetNorm_congr he]
  exact jetNorm_add ((dbar_contDiffAt (n := 1) hf).differentiableAt one_ne_zero)
    ((dbar_contDiffAt (n := 1) hg).differentiableAt one_ne_zero)
lemma opNorm_vertical (f : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ f z‖ ≤ ‖fderiv ℝ f z I‖ + 2*‖dbar f z‖ := by
  let F := fderiv ℝ f z
  refine F.opNorm_le_bound (by positivity) fun w => ?_
  have he : w = w.re • (1:ℂ) + w.im • I := by
    simpa only [real_smul,mul_one] using (re_add_im w).symm
  have hw : F w = w*(-I*F I) + (2:ℂ)*w.re*dbar f z := by
    conv_lhs => rw [he,map_add,map_smul,map_smul]
    change _ = _ + _*((F 1+I*F I)/2)
    simp only [real_smul]
    linear_combination -I*F I*(re_add_im w) + w.im*F I*I_sq
  rw [hw]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,norm_neg,norm_I,one_mul,show ‖(2:ℂ)‖=2 by norm_num,norm_real,Real.norm_eq_abs]
  nlinarith only [mul_le_mul_of_nonneg_right (abs_re_le_norm w) (norm_nonneg (dbar f z))]
end Hilbert16.CauchyGreen
end
end -- module Hilbert16.Flags.Drifting.Norm
section -- module Hilbert16.Flags.ReadFrozen
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer CauchyGreen
variable {α E Y : Type} {l : Filter α} {f : Frame α} {n N : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {i : Fin (n+1)} {bg : Fin (n+1) → Y → ℂ} {F : Point n Y → ℂ} {S : RowFormula n Y}
  {r C H : ℝ} {q : E → Point n Y} {x : E}
omit [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] in
lemma le_jetSize {k : ℕ} (hk : k ≤ N) (G : Point n Y → ℂ) (z : Point n Y) :
    ‖iteratedFDeriv ℝ k G z‖ ≤ jetSize N G z :=
  Finset.single_le_sum (f:=fun j => ‖iteratedFDeriv ℝ j G z‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ Y] in
lemma FrozenAt.read (h : L.FrozenAt bg i F S N r C (q x)) (hq : ContinuousAt (lowerPoint i ∘ q) x)
    (hb : ∀ᶠ t in 𝓝 x,L.Balanced bg (q t)) :
    F ∘ q =ᶠ[𝓝 x] S.live ∘ lowerPoint i ∘ q := by
  filter_upwards [hq.eventually h.reads,hb] with t ht hb
  exact ht _ hb rfl
omit [IsScalarTower ℝ ℂ Y] in
lemma FrozenAt.regular (h : L.FrozenAt bg i F S N r C (q x)) (hq : ContDiffAt ℝ N (lowerPoint i ∘ q) x)
    (hb : ∀ᶠ t in 𝓝 x,L.Balanced bg (q t)) : ContDiffAt ℝ N (F ∘ q) x :=
  (h.smooth.comp x hq).congr_of_eventuallyEq (h.read hq.continuousAt hb)
lemma FrozenAt.response_jet (h : L.FrozenAt bg i F S N r C (q x)) (hq : ContDiffAt ℝ N (lowerPoint i ∘ q) x)
    (hb : ∀ᶠ t in 𝓝 x,L.Balanced bg (q t)) (hH : 1 ≤ H)
    (hs : ∀ k ≤ N,‖iteratedFDeriv ℝ k (lowerPoint i ∘ q) x‖ ≤ H) {k : ℕ} (hk : k ≤ N) :
    ‖iteratedFDeriv ℝ k (F ∘ q - S.frozen (q x) ∘ lowerPoint i ∘ q) x‖ ≤
      (k.factorial:ℝ) * jetSize N (S.live-S.frozen (q x)) (lowerPoint i (q x)) * H^k := by
  have he : F ∘ q - S.frozen (q x) ∘ lowerPoint i ∘ q =ᶠ[𝓝 x]
      (S.live-S.frozen (q x)) ∘ (lowerPoint i ∘ q) := (h.read hq.continuousAt hb).sub .rfl
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  exact Gevrey.jet_comp hq (h.smooth.sub h.hol.restrictScalars.contDiffAt) hk
    (fun j hj hh => (hs j (hh.trans hk)).trans (by simpa using pow_le_pow_right₀ hH hj))
    (fun j hj => le_jetSize (hj.trans hk) _ _)
lemma dbar_size {G : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 2 G z) :
    jetNorm (dbar G) z ≤ ‖iteratedFDeriv ℝ 1 G z‖ + ‖iteratedFDeriv ℝ 2 G z‖ := by
  rw [jetNorm,norm_iteratedFDeriv_one]
  refine add_le_add (norm_dbar _ _) (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_)
  change ‖direction v (dbar G) z‖ ≤ _
  rw [← dbar_direction hg v,mul_comm]
  have he := norm_iteratedFDeriv_clm_apply_const (n:=1) (c:=v) (hg.fderiv_right (m:=1) (by norm_num)) le_rfl
  rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at he
  exact (norm_dbar _ _).trans he
lemma FrozenAt.defect [CompleteSpace Y] {q : ℂ → Point n Y} {z : ℂ} (h : L.FrozenAt bg i F S 2 r C (q z))
    (hq : AnalyticAt ℂ (lowerPoint i ∘ q) z) (hb : ∀ᶠ t in 𝓝 z,L.Balanced bg (q t)) (hH : 1 ≤ H)
    (hs : ∀ k ≤ 2,‖iteratedFDeriv ℝ k (lowerPoint i ∘ q) z‖ ≤ H) :
    jetNorm (dbar (F ∘ q)) z ≤ (H + 2*H^2)*jetSize 2 (S.live-S.frozen (q z)) (lowerPoint i (q z)) := by
  let g := S.frozen (q z) ∘ lowerPoint i ∘ q
  have ha : AnalyticAt ℂ g z := h.hol.comp_of_eq hq rfl
  have hd : ContDiffAt ℝ 2 (lowerPoint i ∘ q) z := hq.restrictScalars.contDiffAt
  have hh : ContDiffAt ℝ 2 (F ∘ q-g) z := (h.regular hd hb).sub ha.restrictScalars.contDiffAt
  have he := dbar_jet_add hh ha.restrictScalars.contDiffAt
  simp only [Pi.sub_apply,sub_add_cancel,dbar_jet_zero ha,add_zero] at he
  have h₁ := h.response_jet hd hb hH hs one_le_two
  have h₂ := h.response_jet hd hb hH hs le_rfl
  exact (he.trans (dbar_size hh)).trans ((add_le_add h₁ h₂).trans_eq (by norm_num;ring))
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ReadFrozen
section -- module Hilbert16.Flags.DampedJets
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer CauchyGreen
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {z : β → Point n Y} {i : Fin (n+1)} {V : β → ℝ} {r : ℝ}
public def CostControl (L : Layout f l n) (m : Filter β) (i : Fin (n+1)) (z : β → Point n Y) :=
  ∀ r > 0,∀ K,∀ᶠ x in m,L.Compensation i (z x) r K
public def expense (i : Fin (n+1)) (z : Point n Y) := 1+(z.1 i).re
lemma CostControl.vanishes (hc : L.CostControl m i z) (hr : 0 < r) {g : β → ℝ}
    (hv : Tendsto (expense i ∘ z) m atTop) (hg : ∀ᶠ x in m,0 ≤ g x)
    (hd : ∀ᶠ x in m,L.JetDamped i (z x) r (g x)) : Tendsto g m (𝓝 0) := by
  refine squeeze_zero' hg ?_ (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hv))
  filter_upwards [hd,hc r hr 1] with x hd hc
  generalize g x = v at hd ⊢
  cases hd with
  | zero => exact (Real.exp_pos _).le
  | cutoff j s hj ho hl hs hb =>
    refine hb.trans (Real.exp_le_exp.mpr ?_)
    simpa [expense] using neg_le_neg (hc.dominates j s hj ho hl hs).2
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {F : Point n Y → ℂ} {S : RowFormula n Y} {q : β → ℂ → Point n Y}
  {t : β → ℂ} {C : β → ℝ}
theorem CostControl.composition (hc : L.CostControl m i z) (hr : 0 < r)
    (he : ∀ᶠ x in m,z x = q x (t x)) (hb : ∀ᶠ x in m,∀ᶠ w in 𝓝 (t x),L.Balanced bg (q x w))
    (hv : Tendsto (expense i ∘ z) m atTop)
    (hg : ∀ᶠ x in m,L.FrozenAt bg i F S 2 r (C x) (z x))
    (ht : ExpJets m (expense i ∘ z) 2 (fun x => lowerPoint i ∘ q x) t)
    (ha : ∀ᶠ x in m,AnalyticAt ℂ (lowerPoint i ∘ q x) (t x)) :
    (∀ᶠ x in m, ContDiffAt ℝ 2 (F ∘ q x) (t x) ∧ L.JetDamped i (z x) (r/2) (((fun x => jetNorm (dbar (F ∘ q x)) (t x))) x)) ∧
      Tendsto (fun x => jetNorm (dbar (F ∘ q x)) (t x)) m (𝓝 0) := by
  obtain ⟨B,hB,h⟩ := ht.common hv
  have hh : ∀ᶠ x in m, ContDiffAt ℝ 2 (F ∘ q x) (t x) ∧ L.JetDamped i (z x) (r/2) (((fun x => jetNorm (dbar (F ∘ q x)) (t x))) x) := by
    filter_upwards [he,hb,hv.eventually_ge_atTop 2,hg,h,ha,hc _ (half_pos hr) (1+2*B)]
      with x he hb hv hg hs ha hc
    let v := expense i (z x)
    let H := Real.exp (B*v)
    have hu : 2 ≤ v := hv
    have hH : 1 ≤ H := Real.one_le_exp_iff.mpr (mul_nonneg hB (by linarith))
    have hf : L.FrozenAt bg i F S 2 r (C x) (q x (t x)) := he ▸ hg
    have h₁ := hf.defect ha hb hH hs
    rw [← he] at h₁
    have h₂ : H+2*H^2 ≤ Real.exp ((1+2*B)*v) := by
      have h₃ : 3 ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
      have h₄ : Real.exp ((1+2*B)*v) = Real.exp v * H^2 := by
        rw [show (1+2*B)*v = v+(B*v+B*v) by ring,Real.exp_add,Real.exp_add,pow_two]
      rw [h₄]
      nlinarith only [hH,mul_le_mul_of_nonneg_right h₃ (sq_nonneg H)]
    refine ⟨hf.regular ha.restrictScalars.contDiffAt hb,hc.absorb hg.error (jetNorm_nonneg _ _) ?_⟩
    exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  exact ⟨hh,hc.vanishes (half_pos hr) hv (.of_forall fun _ => jetNorm_nonneg _ _) (hh.mono fun _ h => h.2)⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DampedJets
section -- module Hilbert16.Flags.Freezing.Fixed
noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Generated Complexify
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (i : Fin (n+1))
  (F : Point n Y → ℂ) (S : RowFormula n Y)
variable {L bg J i F S}
variable {bb : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {E : Tree n (ι → ℂ) (n+1)}
  {J' : Set (ι → ℂ)} [l.NeBot]
lemma FreezingTestSince.rowFreezes {k : ℕ} {A M : ℝ} {F : Point n (ι → ℂ) → ℂ} {S : RowFormula n (ι → ℂ)}
    (hh : L.FreezingTestSince k bb J' i F S A) (hj : J' ∈ 𝓝 (lift y))
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bb i) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bb i (conj ∘ w) = conj (bb i w))
    (hM : L.Fixed M) (hA : M ≤ A) : L.RowFreezes bb y A i F S := by
  intro β m d B C p P Q hP ht hp
  rcases m.eq_or_neBot with hm|hm
  · exact Eventually.of_forall fun _ _ => ⟨1,one_pos,0,by simp [TargetFamily.part,hm]⟩
  obtain ⟨_,U,_⟩ := hP.fixedTest ht hg hs hM hA hj k hp
  filter_upwards [hh U.family U.inputs,TestPath.small_parameters one_pos] with δ hh hδ N
  obtain ⟨r,hr,K,hK⟩ := hh N
  refine ⟨r,hr,K,?_⟩
  filter_upwards [(U.part i hδ).eventually hK,U.same_point.filter_mono inf_le_left] with x hx he
  simp only [comp_apply] at he
  rwa [he] at hx
theorem FreezingTree.frozenRows (h : L.FreezingTree bb J' E le_rfl) (hj : J' ∈ 𝓝 (lift y))
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bb i) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bb i (conj ∘ w) = conj (bb i w)) :
    L.FrozenRows bb y E := by
  intro i v hv
  obtain ⟨S,_,hh⟩ := h.row (i := i) v (by omega)
  obtain ⟨M,hM⟩ := L.exists_fixed
  refine ⟨S,?_⟩
  filter_upwards [hh,eventually_ge_atTop M] with A hh hA
  exact FreezingTestSince.rowFreezes (k := 0) hh hj hg hs hM hA
theorem FreezingSinceTree.all_rows {k : ℕ} {M a : ℝ} (h : L.FreezingSinceTree k a bb J' E le_rfl)
    (hj : J' ∈ 𝓝 (lift y)) (hg : ∀ i,L.dep i → AnalyticAt ℂ (bb i) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bb i (conj ∘ w) = conj (bb i w)) (hM : L.Fixed M) :
    ∀ i : Fin (n+1),∀ v : List ℝ,v.length+i.val = n →
      ∃ S,S.Stationary ∧ ∀ A ≥ max a M,L.RowFreezes bb y A i (E.rows v) S := by
  intro i v hv
  obtain ⟨S,ht,hh⟩ := h.row (i := i) v (by omega)
  exact ⟨S,ht,fun A ha => FreezingTestSince.rowFreezes (hh _ ((le_max_left _ _).trans ha)) hj hg hs hM ((le_max_right _ _).trans ha)⟩
theorem FreezingSinceTree.frozenRows {k : ℕ} {a : ℝ} (h : L.FreezingSinceTree k a bb J' E le_rfl)
    (hj : J' ∈ 𝓝 (lift y)) (hg : ∀ i,L.dep i → AnalyticAt ℂ (bb i) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bb i (conj ∘ w) = conj (bb i w)) :
    L.FrozenRows bb y E := by
  obtain ⟨M,hM⟩ := L.exists_fixed
  intro i v hv
  obtain ⟨S,_,hh⟩ := h.all_rows hj hg hs hM i v hv
  exact ⟨S,(eventually_ge_atTop _).mono hh⟩
variable {d : ℕ} {M A B C p e r : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {Q : β → Gaussian.Request ι d}
theorem TargetFamily.TargetJets.compensated_cost (h : P.TargetJets bb Q)
    (ht : Gaussian.Request.Receding Q y C m)
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bb i) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bb i (conj ∘ w) = conj (bb i w))
    (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) (he : e ∈ Ioc (0:ℝ) 1)
    (hr : 0 < r) (i : Fin (n+1)) (K : ℝ) :
    ∀ᶠ x in P.part A p i e,L.Compensation i (P.point x) r K := by
  rcases m.eq_or_neBot with hm|hm
  · simp [TargetFamily.part,hm]
  obtain ⟨_,U,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  have hc := (U.family.compensation U.line i 0 hr K).filter_mono (U.family.active_zone i e 0)
  filter_upwards [(U.part i he).eventually hc,U.same_point.filter_mono inf_le_left] with x hx hu
  simp only [comp_apply] at hu
  rwa [hu] at hx
theorem TargetFamily.TargetJets.priced_cost (h : P.TargetJets bb Q)
    (ht : Gaussian.Request.Receding Q y C m)
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bb i) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bb i (conj ∘ w) = conj (bb i w))
    (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) (he : e ∈ Ioc (0:ℝ) 1)
    (hr : 0 < r) (i : Fin (n+1)) (K : ℝ) :
    ∀ᶠ x in P.part A p i e,L.Compensation i (P.point x) r (jetPrice i (P.point x) (P.place x) K) := by
  rcases m.eq_or_neBot with hm|hm
  · simp [TargetFamily.part,hm]
  obtain ⟨_,U,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  have hc := U.family.priced (i := i) U.line he 0 hr K
  filter_upwards [(U.part i he).eventually hc,U.same_point.filter_mono inf_le_left] with x hx hu
  simp only [comp_apply] at hu
  rwa [hu] at hx
theorem TargetFamily.TargetJets.part_sizes (h : P.TargetJets bb Q)
    (ht : Gaussian.Request.Receding Q y C m)
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bb i) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bb i (conj ∘ w) = conj (bb i w))
    (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) (he : e ∈ Ioc (0:ℝ) 1) (i : Fin (n+1)) :
    Tendsto (fun x => ((P.point x).1 i).re) (P.part A p i e) atTop ∧
    ∀ j ≤ i, ∀ᶠ x in P.part A p i e, ‖(P.point x).1 j‖ ≤ Real.exp ((1+1/A)*(1+((P.point x).1 i).re)) := by
  rcases m.eq_or_neBot with hm|hm
  · simp [TargetFamily.part,hm]
  obtain ⟨_,U,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  let T := U.family
  have hpos : 0 < A := by linarith [hM.large]
  have hpart := (U.part i he).mono_right (T.active_zone i e 0)
  have hsame := U.same_point.filter_mono (show P.part A p i e ≤ m from inf_le_left)
  refine ⟨tendsto_atTop.mpr fun c => ?_,fun j hj => ?_⟩
  · filter_upwards [hpart.eventually ((T.re_large i 0).eventually_ge_atTop c),hsame] with x hx hu
    rw [← hu];exact hx
  filter_upwards [hpart.eventually (T.re_buffer hpos hj 0),hsame,
    hpart.eventually ((T.log_small j 0 one_pos).filter_mono (T.zone_le hj 0))] with x hx hu hv
  rw [← hu]
  change ‖Complex.exp (T.logScale j (P.select x))‖ ≤ Real.exp ((1+1/A)*(1+T.re i (P.select x)))
  rw [Complex.norm_exp,Real.exp_le_exp]
  rw [one_mul] at hv
  exact (hv.trans ((le_abs_self _).trans hx)).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (by positivity))
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Fixed
section -- module Hilbert16.Flags.QuadraticSlice
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.DiscEstimate
variable {a : ℂ} {H : ℂ × ℂ → ℂ}
public def slice (H : ℂ × ℂ → ℂ) (p : ℂ × ℂ) := fderiv ℂ H p (0,1)
lemma analytic_slice {p : ℂ × ℂ} (ha : AnalyticAt ℂ H p) : AnalyticAt ℂ (slice H) p :=
  ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp ha.fderiv
lemma slice_deriv {z t : ℂ} (ha : AnalyticAt ℂ H (z,t)) :
    HasDerivAt (fun u => H (z,u)) (slice H (z,t)) t :=
  ha.differentiableAt.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const t z).prodMk (hasDerivAt_id' t))
theorem quadratic_slice (ha : AnalyticAt ℂ H (a,0)) :
    ∃ K ≥ 0,∀ᶠ p : ℂ × ℂ in 𝓝 (a,0),‖H p-H (p.1,0)-p.2*slice H (p.1,0)‖ ≤ K*‖p.2‖^2 := by
  obtain ⟨K,J,hj,hK⟩ := ((analytic_slice ha).contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨r,hr,hS⟩ := Metric.mem_nhds_iff.mp (inter_mem hj ha.eventually_analyticAt)
  refine ⟨K,K.coe_nonneg,?_⟩
  filter_upwards [ball_mem_nhds _ hr] with p hp
  obtain ⟨z,t⟩ := p
  let F := fun u : ℂ => H (z,u)-u*slice H (z,0)
  have h₀ := mem_closedBall_self (x := (0:ℂ)) (norm_nonneg t)
  have h₁ : t ∈ closedBall 0 ‖t‖ := by simp
  have h (u) (hu : u ∈ closedBall 0 ‖t‖) : (z,u) ∈ J ∧ AnalyticAt ℂ H (z,u) := by
    apply hS
    simp only [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right] at hp ⊢
    exact ⟨hp.1,(show ‖u‖ ≤ ‖t‖ by simpa using hu).trans_lt hp.2⟩
  have hd (u) (hu : u ∈ closedBall 0 ‖t‖) : HasDerivAt F (slice H (z,u)-slice H (z,0)) u := by
    have hD := (slice_deriv (h u hu).2).sub ((hasDerivAt_id' u).mul_const (slice H (z,0)))
    rw [one_mul] at hD;exact hD
  have hb (u) (hu : u ∈ closedBall 0 ‖t‖) : ‖deriv F u‖ ≤ (K:ℝ)*‖t‖ := by
    rw [(hd u hu).deriv,← dist_eq_norm]
    refine (hK.dist_le_mul _ (h u hu).1 _ (h 0 h₀).1).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    simpa [Prod.dist_eq] using hu
  have ht := (convex_closedBall 0 ‖t‖).norm_image_sub_le_of_norm_deriv_le (fun u hu => (hd u hu).differentiableAt) hb h₀ h₁
  simpa only [F,zero_mul,sub_zero,sub_right_comm,pow_two,mul_assoc] using ht
end Hilbert16.Flags.DiscEstimate
end
end -- module Hilbert16.Flags.QuadraticSlice
section -- module Hilbert16.Flags.SlopeSlice
noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y w : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {F : Point n (ι → ℂ) → ℂ}
  {φ : β → ℂ → ι → ℂ} {c : ℂ} {W : Filter (Point n (ι → ℂ))}
  [l.NeBot] (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hp : L.PivotProfile y bg (lift w) F c W) (ha : P.Data φ)
include hg hs hp ha
theorem Data.slice :
    ∀ᶠ x in m,AnalyticAt ℂ ((P.equation bg w F φ) x) ((P.u x:ℂ),0) ∧
      DiscEstimate.slice ((P.equation bg w F φ) x) (P.u x,0) = L.forced bg (0,lift w) F (P.center bg x) := by
  filter_upwards [P.regular hg hs hp,ha.analytic,ha.center] with x hr ha he
  let u := (P.u x:ℂ)
  let p := fun z : ℂ × ℂ => (z.1,φ x z.1+z.2 • lift w)
  have hi : AnalyticAt ℂ p (u,0) := analyticAt_fst.prod ((ha.comp_of_eq analyticAt_fst rfl).add (analyticAt_snd.smul analyticAt_const))
  have hu : p (u,0) = P.base x := by simp [p,base,u,he]
  have hv : AnalyticAt ℂ ((P.equation bg w F φ) x) (u,0) := hr.1.comp_of_eq hi hu
  have ht := (hasDerivAt_const (0:ℂ) u).prodMk (((hasDerivAt_id' (0:ℂ)).smul_const (lift w)).const_add (φ x u))
  rw [one_smul] at ht
  have hd := hr.1.differentiableAt.hasFDerivAt
  rw [← hu] at hd
  have hh := hd.comp_hasDerivAt _ ht
  rw [hu,hr.2] at hh
  exact ⟨hv,(slice_deriv hv).unique hh⟩
theorem Data.slice_limit :
    Tendsto (fun x => DiscEstimate.slice ((P.equation bg w F φ) x) (P.u x,0)) m (𝓝 c) :=
  (hp.speed.comp (P.test hg hs hp)).congr' ((ha.slice hg hs hp).mono fun _ h => h.2.symm)
theorem Data.mixed {V : Point n (ι → ℂ) → ℂ} (he : L.SameAxis bg y V (L.forced bg (0,lift w) F))
    (hV : ∀ᶠ p in L.interiorFilter bg (lift y),AnalyticAt ℂ V p) :
    ∀ᶠ x in m,deriv (fun z => DiscEstimate.slice ((P.equation bg w F φ) x) (z,0)) (P.u x:ℂ) =
      deriv (L.onPath bg V (P.a x) (φ x)) (P.u x:ℂ) := by
  have hi := ha.localizes.slice hg hs hp
  filter_upwards [hover.every.mp hi,hover.every.mp (he ha.nearby),ha.real,ha.center,ha.analytic,
      P.analytic_field hg hs hV,ha.slice hg hs hp] with x hi he hr he' ha hV hH
  let g := fun z => DiscEstimate.slice ((P.equation bg w F φ) x) (z,0)
  let v := L.onPath bg V (P.a x) (φ x)
  have hu : g ∘ ofReal =ᶠ[𝓝 (P.u x)] v ∘ ofReal := by
    filter_upwards [hi,he,hr] with u hi he hr
    change g u = V (L.jointPoint bg (P.a x) (u,φ x u))
    rw [← hr]
    exact hi.2.trans he.symm
  have hg : AnalyticAt ℂ g (P.u x:ℂ) := (analytic_slice hH.1).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hv : AnalyticAt ℂ v (P.u x:ℂ) := hV.comp_of_eq (analyticAt_id.prod ha) (Prod.ext rfl he')
  exact hg.differentiableAt.hasDerivAt.comp_ofReal.unique (hv.differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq hu)
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.SlopeSlice
section -- module Hilbert16.Flags.SliceContact
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.DiscEstimate
variable {a : ℂ} {F g : ℂ → ℂ} {k : ℕ}
lemma poly_divided (hF : AnalyticAt ℂ F a) (hg : AnalyticAt ℂ g a)
    (ht : Tendsto (fun z => (F z/(z-a)^k - g z)/(z-a)) (𝓝[≠] a) (𝓝 0)) (z : ℂ) :
    poly F a (k+2) z = (z-a)^k*(g a+(z-a)*deriv g a) := by
  have hp : Tendsto (fun z => F z/(z-a)^k) (𝓝[≠] a) (𝓝 (g a)) := by
    have hu := (ht.mul ((tendsto_id : Tendsto id (𝓝 a) (𝓝 a)).sub_const a |>.mono_left nhdsWithin_le_nhds)).add
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [zero_mul,zero_add] at hu
    refine hu.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    rw [id_eq,div_mul_cancel₀ _ (sub_ne_zero.mpr hz),sub_add_cancel]
  obtain ⟨hv,he⟩ := quotient_contact hF hp
  have hz (u : ℂ) : poly F a k u = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [hv _ (Finset.mem_range.mp hj)]
  let f := rest F a k
  have hd : Tendsto (fun z => (f-g) z/(z-a)^1) (𝓝[≠] a) (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with z h
    have hh := remainder hF k z
    rw [hz,sub_zero] at hh
    rw [hh,Pi.sub_apply,pow_one,mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h))]
  have hf : AnalyticAt ℂ f a := rest_analytic hF k
  have hu := (quotient_contact (hf.sub hg) hd).2
  simp only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one,
    deriv_sub hf.differentiableAt hg.differentiableAt,sub_eq_zero] at hu
  have hh : iteratedDeriv (k+1) F a/((k+1).factorial:ℂ) = deriv g a := by
    rw [← rest_coeff hF,rest,iterate_succ_apply']
    exact (dslope_same _ _).trans hu
  rw [poly,Finset.sum_range_succ,Finset.sum_range_succ,← poly,hz,he,hh,pow_succ]
  ring
variable {H : ℂ × ℂ → ℂ}
theorem slice_polynomial (ha : AnalyticAt ℂ H (a,0)) (hg : AnalyticAt ℂ g a) (hk : 2 ≤ k) (z : ℂ) :
    poly (fun t => H (t,(t-a)^k*g t)-H (t,0)) a (k+2) z =
      (z-a)^k*(g a*slice H (a,0)+(z-a)*deriv (fun t => g t*slice H (t,0)) a) := by
  let V := fun t => (t-a)^k*g t
  let G := fun t => g t*slice H (t,0)
  have hV : AnalyticAt ℂ V a := ((analyticAt_id.sub analyticAt_const).pow k).mul hg
  have hz : V a = 0 := by simp [V,show k ≠ 0 by omega]
  have hG : AnalyticAt ℂ G a := hg.mul ((analytic_slice ha).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  have hA : AnalyticAt ℂ (fun t => H (t,V t)-H (t,0)) a :=
    (ha.comp_of_eq (analyticAt_id.prod hV) (by simp [hz])).sub (ha.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  obtain ⟨K,_,hs⟩ := quadratic_slice ha
  have hv : Tendsto (fun t => (t,V t)) (𝓝[≠] a) (𝓝 (a,0)) := by
    rw [← hz];exact (tendsto_id.prodMk_nhds hV.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun t => K*‖t-a‖^(k-1)*‖g t‖^2) (𝓝[≠] a) (𝓝 0) := by
    have h := ((((tendsto_id : Tendsto id (𝓝 a) (𝓝 a)).sub_const a).norm.pow (k-1)).const_mul K).mul (hg.continuousAt.tendsto.norm.pow 2)
    simp only [sub_self,norm_zero,zero_pow (by omega : k-1 ≠ 0),mul_zero,zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine poly_divided hA hG (squeeze_zero_norm' ?_ hu) z
  filter_upwards [eventually_mem_nhdsWithin,hv.eventually hs] with t ht hs
  have he := sub_ne_zero.mpr (show t ≠ a from ht)
  have hr : ((H (t,V t)-H (t,0))/(t-a)^k-G t)/(t-a) = (H (t,V t)-H (t,0)-V t*slice H (t,0))/(t-a)^(k+1) := by
    rw [pow_succ];unfold V G;field_simp
  rw [hr,norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr he) _)]
  refine hs.trans_eq ?_
  rw [show ‖V t‖=‖t-a‖^k*‖g t‖ by simp only [V,norm_mul,norm_pow]]
  have hd : ‖t-a‖^(k-1)*‖t-a‖^(k+1) = (‖t-a‖^k)^2 := by rw [← pow_add,← pow_mul];congr 1;omega
  rw [mul_pow,← hd];ring
end Hilbert16.Flags.DiscEstimate
end
end -- module Hilbert16.Flags.SliceContact
section -- module Hilbert16.Flags.TrialLinearity
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Gaussian
open Complexify
variable {ι β : Type} [Fintype ι] {d : ℕ}
lemma weights_shift (k : ℕ) (h q : ℝ) (u t : ℂ) :
    weights k (h,u+t*q) = weights k (h,u)+q • weights k (h,t) := by
  have he : (u+t*q)/axis k h = u/axis k h+(q:ℂ)*(t/axis k h) := by ring
  apply Prod.ext <;> simp [weights,he,add_div,mul_div_assoc]
lemma amend_shift (j k : ℕ) (u q : ℝ) (a b : ℝ × ℝ) (z : ℂ) :
    amend j k u (a + q • b) z = amend j k u a z + amend j k u b z * q := by
  simp only [amend,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,ofReal_add,ofReal_mul]
  ring
public def coreFactor (u : ℂ) (a : ℝ × ℝ) (z : ℂ) :=
  (a.1+(z-u)*a.2)*Complex.exp (-(z-u)^2)
lemma coreFactor_analytic (u : ℂ) (a : ℝ × ℝ) (z : ℂ) : AnalyticAt ℂ (coreFactor u a) z := by
  unfold coreFactor;fun_prop
lemma coreFactor_base (u : ℂ) (a : ℝ × ℝ) : coreFactor u a u = a.1 := by simp [coreFactor]
lemma coreFactor_deriv (u : ℂ) (a : ℝ × ℝ) : HasDerivAt (coreFactor u a) (a.2:ℂ) u := by
  have h := (hasDerivAt_id' u).sub_const u
  have hh := ((h.mul_const (a.2:ℂ)).const_add (a.1:ℂ)).mul (h.pow 2).neg.cexp
  exact hh.congr_deriv (by simp)
lemma amend_factor (k : ℕ) (u : ℝ) (a : ℝ × ℝ) (z : ℂ) :
    amend 0 k u a z = (z-u)^k*coreFactor u a z := by
  simp only [amend,mono,jet,kernel,pow_zero,ofReal_one,one_mul,coreFactor,pow_succ]
  ring
namespace Request
variable (Q : β → Request ι d) (y w : ι → ℝ) (x : β × ℂ)
omit [Fintype ι] in
lemma path_shift (z : ℂ) :
    (sweep Q (lift w) x).path y 1 0 z = (Q x.1).path y 1 0 z +
      amend 0 (d+1) (Q x.1).place.re (weights (d+1) ((Q x.1).place.im,x.2)) z • lift w := by
  funext i
  let A := (Q x.1).scalar y 1 i
  let V := (sweep Q (lift w) x).scalar y 1 i
  have he : V.toData = A.toData := rfl
  have hc : V.change = A.change + w i • weights (d+1) (A.height,x.2) := by
    rw [Adjusted.change,he,show V.height = A.height from rfl,show V.target=A.target+x.2*w i from rfl,
      add_sub_right_comm,weights_shift]
    rfl
  change V.line 0 z = A.line 0 z + amend 0 (d+1) A.center (weights (d+1) (A.height,x.2)) z * w i
  rw [Adjusted.line,Pi.add_apply,hc,he,amend_shift,Adjusted.line,Pi.add_apply,add_assoc]
end Request
end Hilbert16.Flags.Gaussian
end
end -- module Hilbert16.Flags.TrialLinearity
section -- module Hilbert16.Flags.TrialPolynomial
noncomputable section
open Function Filter Set Topology Complex Asymptotics
namespace Hilbert16.Flags.Gaussian
open DiscEstimate
variable {z t : ℂ} {k : ℕ} {H : ℂ × ℂ → ℂ}
public def response (H : ℂ × ℂ → ℂ) (z t : ℂ) (k : ℕ) := fun w =>
  H (w,amend 0 k z.re (weights k (z.im,t)) w)-H (w,0)
theorem response_poly (hH : AnalyticAt ℂ H (↑z.re,0)) (hk : 2 ≤ k) (ht : z.im = 0 → t = 0) :
    poly (response H z t k) z.re (k+2) z =
      t * Complex.exp ((z-(z.re:ℂ))^2) * slice H (z.re,0) +
        (z-(z.re:ℂ))^(k+1) * (weights k (z.im,t)).1 * _root_.deriv (fun u => slice H (u,0)) (z.re:ℂ) := by
  let a := weights k (z.im,t)
  let u := (z.re:ℂ)
  have he : (z-u)^k*(a.1+(z-u)*a.2) = t*Complex.exp ((z-u)^2) := by
    have hv : amend 0 k z.re a z = t := by
      by_cases h : z.im = 0
      · have hu : z = u := Complex.ext rfl (by simpa [u] using h)
        rw [ht h,amend_factor,show (z-(z.re:ℂ)) = 0 from sub_eq_zero.mpr hu,zero_pow (by omega),zero_mul]
      simpa only [point_re_im] using amend_value k z.re h t
    rw [amend_factor,coreFactor,← mul_assoc,Complex.exp_neg,← div_eq_mul_inv,div_eq_iff (Complex.exp_ne_zero _)] at hv
    exact hv
  have hs : AnalyticAt ℂ (fun w => slice H (w,0)) u := (analytic_slice hH).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hd := (coreFactor_deriv u a).mul hs.differentiableAt.hasDerivAt
  rw [coreFactor_base] at hd
  have hh := slice_polynomial hH (coreFactor_analytic u a u) hk z
  have hf : response H z t k = (fun w => H (w,(w-u)^k*coreFactor u a w)-H (w,0)) := by
    funext w;rw [response,amend_factor]
  rw [hf,hh,← he,coreFactor_base,pow_succ]
  rw [show _root_.deriv (fun w => coreFactor u a w*slice H (w,0)) u = _ from hd.deriv]
  unfold u a
  ring
variable {β : Type} {m : Filter β} {Z T : β → ℂ} {Q : β → ℂ × ℂ → ℂ} {c : ℂ} {R : ℝ}
theorem response_linear (hk : 2 ≤ k) (hz : Tendsto (im ∘ Z) m (𝓝 0))
    (ht : ∀ᶠ x in m,‖T x‖ ≤ R*|(Z x).im|^(k+2))
    (hH : ∀ᶠ x in m,AnalyticAt ℂ (Q x) (↑(Z x).re,0))
    (hv : Tendsto (fun x => slice (Q x) (↑(Z x).re,0)) m (𝓝 c))
    (hd : Tendsto (fun x => _root_.deriv (fun u => slice (Q x) (u,0)) (↑(Z x).re:ℂ)) m (𝓝 0)) :
    (fun x => poly (response (Q x) (Z x) (T x) k) (Z x).re (k+2) (Z x)-T x*c)
      =o[m] (fun x => |(Z x).im|^(k+2)) := by
  let U := fun x => Z x - (↑(Z x).re:ℂ)
  let W := fun x => weights k ((Z x).im,T x)
  let g := fun x => |(Z x).im|^(k+2)
  have hU : Tendsto U m (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [U,vertical_norm,comp_apply,abs_zero] using hz.abs
  have hT : T =O[m] g := IsBigO.of_bound R (by simpa [g] using ht)
  have hW : (fun x => U x^(k+1)*(↑(W x).1:ℂ)) =O[m] g := by
    refine IsBigO.of_bound R ?_
    filter_upwards [ht,hz.abs.eventually_le_const (by simp : |(0:ℝ)| < 1)] with x ht hs
    simp only [norm_mul,norm_pow,U,vertical_norm,norm_real,g,Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    by_cases h : (Z x).im = 0
    · simp [h]
    have he : ‖W x‖ ≤ R*|(Z x).im| := by
      have hx := weights_error k 1 h hs (by simpa only [show 1+(k+1)=k+2 by omega] using ht)
      simpa only [pow_one] using hx
    calc
      _ ≤ |(Z x).im|^(k+1) * (R*|(Z x).im|) := mul_le_mul_of_nonneg_left ((norm_fst_le _).trans he) (by positivity)
      _ = _ := by rw [pow_succ _ (k+1)];ring
  have h₁ := (((hU.pow 2).cexp.mul hv).sub_const c)
  simp only [zero_pow two_ne_zero,Complex.exp_zero,one_mul,sub_self] at h₁
  have hp := (hT.mul_isLittleO ((isLittleO_one_iff ℝ).mpr h₁)).add
    (hW.mul_isLittleO ((isLittleO_one_iff ℝ).mpr hd))
  refine hp.congr' ?_ (.of_forall fun _ => mul_one _)
  filter_upwards [ht,hH] with x ht hH
  have hh (h : (Z x).im = 0) : T x=0 := by simpa [h] using ht
  rw [response_poly hH hk hh]
  unfold U W
  ring
end Hilbert16.Flags.Gaussian
end
end -- module Hilbert16.Flags.TrialPolynomial
section -- module Hilbert16.Flags.SpanEstimate
noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.DiscEstimate
variable {f g : ℂ → ℂ} {N : ℕ} {z a b : ℂ} {ε δ : ℝ}
lemma TinySpan.add (h : TinySpan f a N ε z) (k : TinySpan g b N δ z) : TinySpan (f+g) (a+b) N (ε+δ) z := by
  have hh (j : ℕ) : iteratedDeriv j (f+g) (z.re:ℂ) = iteratedDeriv j f (z.re:ℂ)+iteratedDeriv j g (z.re:ℂ) :=
    iteratedDeriv_add h.analytic.contDiffAt k.analytic.contDiffAt
  refine ⟨h.analytic.add k.analytic,fun j hj => ?_,?_⟩
  · rw [hh,add_div];exact (norm_add_le _ _).trans (add_le_add (h.coeff _ hj) (k.coeff _ hj))
  have he : poly (f+g) z.re N z = poly f z.re N z + poly g z.re N z := by
    simp only [poly,hh,add_div,mul_add,Finset.sum_add_distrib]
  rw [he,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add h.taylor k.taylor)
lemma poly_sub (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    poly (f-g) a N z = poly f a N z - poly g a N z := by
  have he (j : ℕ) : iteratedDeriv j (f-g) a = iteratedDeriv j f a-iteratedDeriv j g a :=
    iteratedDeriv_sub hf.contDiffAt hg.contDiffAt
  simp only [poly,he,sub_div,mul_sub,Finset.sum_sub_distrib]
end Hilbert16.Flags.DiscEstimate
namespace Hilbert16.Flags.Layout
open Complexify Transfer Gaussian DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C A p : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {P : L.TargetFamily m B (Y := ι → ℂ)} {Q : β → Gaussian.Request ι d} {D : Tree n (ι → ℂ) (n+1)}
  (h : L.TestedSpans y bg A D) (hg : AnalyticAt ℂ D.centerValue (lift y))
  (hQ : P.TargetJets bg Q) (ht : Request.Receding Q y C m) (hp : 2 ≤ p) (i : Fin (n+1))
include h hg hQ ht hp
lemma TestedSpans.absolute :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N : ℕ,∀ ε > 0,∀ᶠ x in P.part A p i δ,
      TinySpan (((fun x : β => L.onPath bg D.root (P.anchor x) (Gaussian.Request.path (Q x) y 1 0))) x - fun _ => (D.centerValue (lift y))) (D.centerRow i (P.point x)-(D.centerValue (lift y))) N ε (P.place x) := by
  let g := D.centerValue - fun _ => (D.centerValue (lift y))
  have h₀ : g (lift y) = 0 := sub_self _
  have ha : AnalyticAt ℂ g (lift y) := hg.sub analyticAt_const
  filter_upwards [h P hQ ht hp i] with δ hx N ε he
  have hl : P.part A p i δ ≤ m := inf_le_left
  filter_upwards [hx N _ (half_pos he),(ht.tiny ha h₀ N (half_pos he)).filter_mono hl,hQ.place.filter_mono hl,
    ht.accurate.filter_mono hl,hQ.target.filter_mono hl] with x hx hh hz hu hv
  have he := (Q x).hits y 1 one_ne_zero hu
  rw [hz] at hh he
  have hs := hx.add hh.span
  rw [add_halves,comp_apply,he,hv] at hs
  refine hs.congr (.of_forall fun _ => ?_) ?_ <;> exact sub_add_sub_cancel _ _ _
lemma TestedSpans.derivative :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),Tendsto (fun x => _root_.deriv (((fun x : β => L.onPath bg D.root (P.anchor x) (Gaussian.Request.path (Q x) y 1 0))) x) ((P.place x).re:ℂ)) (P.part A p i δ) (𝓝 0) := by
  filter_upwards [h.absolute hg hQ ht hp i] with δ h
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h 1 _ (half_pos he)] with x hx
  have hh := hx.coeff 1 le_rfl
  rw [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one] at hh
  change ‖_root_.deriv (fun z => ((fun x : β => L.onPath bg D.root (P.anchor x) (Gaussian.Request.path (Q x) y 1 0))) x z - (D.centerValue (lift y))) _‖ ≤ _ at hh
  rw [deriv_sub_const] at hh
  rw [dist_zero_right]
  exact hh.trans_lt (half_lt_self he)
lemma TestedSpans.residual (hc : D.centerValue (lift y) = 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,
      (fun x => D.centerRow i (P.point x)-poly (((fun x : β => L.onPath bg D.root (P.anchor x) (Gaussian.Request.path (Q x) y 1 0))) x) (P.place x).re N (P.place x)) =o[P.part A p i δ] (P.discSize N) := by
  have ha := h.absolute hg hQ ht hp i
  simp only [hc,show (fun _ : ℂ => (0:ℂ)) = 0 from rfl,sub_zero] at ha
  filter_upwards [ha] with δ h N
  refine isLittleO_iff.mpr fun ε he => ?_
  filter_upwards [h N ε he] with x hx
  rw [TargetFamily.discSize,Real.norm_of_nonneg (by positivity)]
  exact hx.taylor
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SpanEstimate
section -- module Hilbert16.Flags.RowPivot
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
  (w : ι → ℝ) (U V : Tree n (ι → ℂ) (n+1)) (c : ℂ) (A : ℝ)
public structure RowPivot : Prop where
  outer : L.WidePivot y bg (lift w) U.root c A
  value : L.LocalResolved bg (lift y) U
  speed : L.LocalResolved bg (lift y) V
  base : U.centerValue (lift y) = 0
  axis : L.SameAxis bg y V.root (L.forced bg (0,lift w) U.root)
  row : L.TestedSpans y bg A U
  slope : L.TestedSpans y bg A V
end Hilbert16.Flags.Layout
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {f : B.Scalar} {X : B.Axis} {u : X.rest.Scalar}
include h
theorem Linked.row_pivot (ht : G.AdmitsAnchors) (hf : f ∈ (G.presented bg).full) (hr : X.RootGraph f u) :
    ∃ U V,U.root ∘ G.testAt =ᶠ[B.nearby] ofReal ∘ f ∧ D.M.incoming (realCoords B.Y B.b) bg U.root ∧
      ∃ c : ℝ,∀ᶠ A in atTop,D.M.RowPivot (realCoords B.Y B.b) bg (realCoords B.Y X.dir) U V c A := by
  obtain ⟨U,hu,he,hi,c,hp⟩ := h.wide_pivot ht hf hr
  obtain ⟨d,_,hd⟩ := hr.derivative_limit ((Box.GermRing.analytic hf).filter_mono B.ranges_le_nearby)
  obtain ⟨V,hv,_,hv'⟩ := h.axis_partial ht hu.signed he (0,X.dir) (mem (partials hf _)) (hd.mono_left B.ranges_le_nearby)
  rw [G.inputsCLM_ord] at hv'
  have : B.ranges.NeBot := B.hits.neBot
  have hz := tendsto_nhds_unique (((hu.core.at_base.2.2.comp h.probe.interior).congr' he).mono_left B.ranges_le_nearby)
    (continuous_ofReal.continuousAt.tendsto.comp hr.base)
  refine ⟨U,V,he,hi,c,?_⟩
  filter_upwards [hp,(hu.span_jets (y := (realCoords B.Y B.b))).tested (y := (realCoords B.Y B.b)) h.analytic h.symmetric,
    (hv.span_jets (y := (realCoords B.Y B.b))).tested (y := (realCoords B.Y B.b)) h.analytic h.symmetric] with A hp h₁ h₂
  exact ⟨hp,hu,hv,hz,hv',h₁,h₂⟩
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.RowPivot
section -- module Hilbert16.Flags.ResponseData
noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C A p : ℝ} (P : L.TargetFamily m B (Y := ι → ℂ))
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y w : ι → ℝ) (U : Tree n (ι → ℂ) (n+1)) (Q : β → Gaussian.Request ι d)
public def equation (x : β) (p : ℂ × ℂ) :=
  U.root (L.jointPoint bg (P.anchor x) (p.1,(Q x).path y 1 0 p.1+p.2 • lift w))
public def lowerPath (x : β) := L.onPath bg U.root (P.anchor x) ((Q x).path y 1 0)
variable {P bg y w U Q} {c : ℂ} {V : Tree n (ι → ℂ) (n+1)}
  (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
public structure SliceControl (P : L.TargetFamily m B (Y := ι → ℂ)) (H : β → ℂ × ℂ → ℂ) (e : Filter β) (c : ℂ) : Prop where
  regular : ∀ᶠ x in e,AnalyticAt ℂ (H x) (↑(P.place x).re,0)
  unit : Tendsto (fun x => slice (H x) (↑(P.place x).re,0)) e (𝓝 c)
  mixed : Tendsto (fun x => deriv (fun u => slice (H x) (u,0)) (↑(P.place x).re:ℂ)) e (𝓝 0)
include h ht in
theorem TargetJets.slice_control [l.NeBot] (hfar : Tendsto P.anchor m l)
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
    (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
    (hp : L.RowPivot y bg w U V c A) (h₂ : 2 ≤ p) (i : Fin (n+1)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),P.SliceControl (P.equation bg y w U Q) (P.part A p i δ) c := by
  let S : L.ArcCenters m B y :=
    ⟨P.anchor,hfar,fun x => (P.place x).re,P.lower,fun x => (Q x).center,ht.value⟩
  let φ := fun x => (Q x).path y 1 0
  have hS : S.Data φ := ArcCenters.requests ht S (h.place.mono fun _ h => ⟨congrArg re h,rfl⟩)
  have ha := hS.slice hg hs hp.outer.profile
  have hb := hS.slice_limit hg hs hp.outer.profile
  have he := hS.mixed hg hs hp.outer.profile hp.axis hp.speed.core.at_base.2.1
  filter_upwards [TestedSpans.derivative hp.slope hp.speed.analytic_center h ht h₂ i] with δ hd
  refine ⟨(ha.mono fun _ h => h.1).filter_mono inf_le_left,hb.mono_left inf_le_left,?_⟩
  exact hd.congr' ((he.mono fun _ h => h.symm).filter_mono inf_le_left)
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.ResponseData
section -- module Hilbert16.Flags.PartDiscs
noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags
variable {β : Type} {m t : Filter β} {r : β → ℝ}
lemma discs.mono_base (h : t ≤ m) : discs t r ≤ discs m r :=
  inf_le_inf_right _ (comap_mono h)
namespace Layout.TargetFamily
open Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C A p q R δ ε : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i : Fin (n+1)}
omit [Fintype ι] in
lemma part_le : P.part A p i δ ≤ m := inf_le_left
omit [Fintype ι] in
lemma part_here : ∀ᶠ x in P.part A p i δ,
    P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p i δ :=
  eventually_inf_principal.mpr (.of_forall fun _ h => h)
omit [Fintype ι] in
lemma part_mono (h : δ ≤ ε) : P.part A p i δ ≤ P.part A p i ε := by
  refine le_inf part_le (le_principal_iff.mpr ?_)
  filter_upwards [part_here] with x hx
  exact ⟨hx.1,fun j hj hm => hx.2 j hj ⟨hm.1,h.trans hm.2⟩⟩
variable [l.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
include h ht hg hs
theorem TargetJets.part_discs (w : ι → ℂ) (hr : ∀ᶠ x in m,r x ≤ R*|(Q x).place.im|^(d+3))
    (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ)) (he : 0 ≤ δ) (he' : δ < ε) :
    discs (P.part A p i δ) r ≤ (P.sweep bg w r).part A q i ε := by
  have hv : Tendsto id (P.part A p i δ) m := tendsto_id.mono_left part_le
  let X := P.reindex hv
  have hX : X.TargetJets bg Q := ⟨h.pos,hv.eventually h.place,hv.eventually h.target,
    (hv.eventually h.reach).mono fun _ ⟨a,b,c⟩ => ⟨a,b,c⟩⟩
  have ht' : Gaussian.Request.Receding Q y C (P.part A p i δ) :=
    ⟨ht.value.comp hv,ht.jets.comp hv,ht.height.comp hv,hv.eventually ht.accurate⟩
  exact le_inf (discs.mono_base part_le) (le_principal_iff.mpr
    (hX.sweep_active ht' hg hs w (hr.filter_mono part_le) hA hp hq hd he he' (part_here (P := P))))
end Layout.TargetFamily
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.PartDiscs
section -- module Hilbert16.Flags.RowResponse
noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C A p : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y w : ι → ℝ} {U : Tree n (ι → ℂ) (n+1)}
  {Q : β → Gaussian.Request ι d} {r : β → ℝ} {x : β} {t : ℂ}
lemma lower_response (he : (Q x).place = P.place x)
    (hh : AnalyticAt ℂ ((P.equation bg y w U Q) x) (↑(P.place x).re,0)) (N : ℕ) :
    poly ((lowerPath (P.sweep bg (lift w) r) bg y U (Gaussian.Request.sweep Q (lift w))) (x,t)) (P.place x).re N (P.place x)-poly ((P.lowerPath bg y U Q) x) (P.place x).re N (P.place x) =
      poly (Gaussian.response ((P.equation bg y w U Q) x) (P.place x) t (d+1)) (P.place x).re N (P.place x) := by
  let a := ((P.place x).re:ℂ)
  let g := Gaussian.amend 0 (d+1) (P.place x).re (Gaussian.weights (d+1) ((P.place x).im,t))
  have hv : g a = 0 := Gaussian.amend_zero (by omega) _ _
  have h₁ : (lowerPath (P.sweep bg (lift w) r) bg y U (Gaussian.Request.sweep Q (lift w))) (x,t) = fun z => (P.equation bg y w U Q) x (z,g z) := by
    funext z;unfold lowerPath onPath
    rw [Gaussian.Request.path_shift,he]
    rfl
  have h₂ : (P.lowerPath bg y U Q) x = fun z => (P.equation bg y w U Q) x (z,0) := by funext z;simp [equation,lowerPath,onPath]
  have ha : AnalyticAt ℂ ((lowerPath (P.sweep bg (lift w) r) bg y U (Gaussian.Request.sweep Q (lift w))) (x,t)) a := by
    rw [h₁]
    have h : AnalyticAt ℂ g a := Gaussian.amend_analytic _ _ _ _ _
    exact hh.comp_of_eq (analyticAt_id.prod h) (by simp [hv,a])
  have hb : AnalyticAt ℂ ((P.lowerPath bg y U Q) x) a := by rw [h₂];exact hh.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  rw [← poly_sub ha hb,h₁,h₂]
  rfl
variable {V : Tree n (ι → ℂ) (n+1)} {R : ℝ} {c : ℂ}
  [l.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hp : L.RowPivot y bg w U V c A) (h₂ : 2 ≤ p) (hd : p ≤ (d:ℝ)) (i : Fin (n+1))
  (hr : ∀ᶠ x in m,r x ≤ R*|(Q x).place.im|^(d+3))
include h ht hg hs hp h₂ hd hr
theorem TargetJets.linearizes (hfar : Tendsto P.anchor m l) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (fun x => U.centerRow i (L.trialSweep bg (lift w) P.point x)-U.centerRow i (P.point x.1)-x.2*c)
        =o[discs (P.part A p i δ) r] (P.discSize (d+3) ∘ Prod.fst) := by
  have ha := TestedSpans.residual hp.row hp.value.analytic_center h ht h₂ i hp.base
  have he := TestedSpans.residual hp.row hp.value.analytic_center (h.sweep (lift w) hr) (ht.sweep _ hr)
    (h₂.trans (lt_add_one p).le) i hp.base
  obtain ⟨ε,hε,hS⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and he).exists
  filter_upwards [ha,h.slice_control ht hfar hg hs hp h₂ i,TestPath.small_parameters (half_pos hε)] with δ ha hh hδ
  let e := P.part A p i δ
  let s := discs e r
  have h₀ : Tendsto Prod.fst s e := discs.base
  have h₁ : Tendsto Prod.fst s m := h₀.mono_right part_le
  have hm : s ≤ ((P.sweep bg (lift w) r)).part A (p+1) i ε :=
    h.part_discs ht hg hs (lift w) hr hp.outer.pos h₂ (lt_add_one p) hd hδ.1.le (hδ.2.trans_lt (half_lt_self hε))
  have hx := (h₁.eventually h.place)
  have hz : Tendsto (im ∘ P.place ∘ Prod.fst) s (𝓝 0) :=
    (ht.height.comp h₁).congr' (hx.mono fun _ h => congrArg im h)
  have hw : ∀ᶠ x in s,‖x.2‖ ≤ R*|(P.place x.1).im|^(d+3) := by
    filter_upwards [hx,h₁.eventually hr,discs.width] with x hx hr hw
    rw [hx] at hr
    exact hw.trans hr
  have hu := Gaussian.response_linear (Q := (P.equation bg y w U Q) ∘ Prod.fst) (T := Prod.snd) (show 2 ≤ d+1 by have := h.pos;omega)
    hz hw (h₀.eventually hh.regular) (hh.unit.comp h₀) (hh.mixed.comp h₀)
  have hs := (((hS (d+3)).mono hm).sub ((ha (d+3)).comp_tendsto h₀)).add hu
  refine hs.congr' ?_ .rfl
  filter_upwards [hx,h₀.eventually hh.regular,(h.sweep_point (lift w) hr).filter_mono (discs.mono_base part_le)] with x hx ha hs
  obtain ⟨x,t⟩ := x
  change U.centerRow i (((P.sweep bg (lift w) r)).point (x,t))-poly ((lowerPath (P.sweep bg (lift w) r) bg y U (Gaussian.Request.sweep Q (lift w))) (x,t)) (P.place x).re (d+3) (P.place x) -
    (U.centerRow i (P.point x)-poly ((P.lowerPath bg y U Q) x) (P.place x).re (d+3) (P.place x)) +
      (poly (Gaussian.response ((P.equation bg y w U Q) x) (P.place x) t (d+1)) (P.place x).re (d+3) (P.place x)-t*c) = _
  rw [← lower_response (r := r) hx ha,hs]
  ring
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.RowResponse
section -- module Hilbert16.Flags.TrialJets
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  {i : Fin (n+1)} {V : β → ℝ} {z : β → Point n Y} {t : β → ℂ} {y : Y}
  (bg : Fin (n+1) → Y → ℂ) (w : Y)
omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
lemma lowerPoint_analytic (i : Fin (n+1)) (q : Point n Y) : AnalyticAt ℂ (lowerPoint i) q := by
  refine (AnalyticAt.pi fun j => ?_).prod analyticAt_snd
  by_cases h : j ≤ i
  · simp only [if_pos h]
    exact ((ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_fst
  simp only [if_neg h];exact analyticAt_const
omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
lemma trial_analytic {q : Point n Y} {v : ℂ}
    (h : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (L.trialPoint bg w q v).2) : AnalyticAt ℂ (L.trialPoint bg w q) v := by
  have hu : AnalyticAt ℂ (fun t : ℂ => q + t • (0,w)) v := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  exact (L.rebuild_analytic bg (w:=q+v • (0,w)) h).comp_of_eq hu rfl
theorem trial_jets (N : ℕ) (hv : Tendsto V m atTop) (ht : Tendsto t m (𝓝 0))
    (hy : Tendsto (fun a => (((fun a => L.trialPoint bg w (z a))) a (t a)).2) m (𝓝 y)) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) y)
    (h₀ : ∀ j ≤ i,ExpBound m V (fun a => (((fun a => L.trialPoint bg w (z a))) a (t a)).1 j)) :
    ExpJets m V N (fun a => lowerPoint i ∘ ((fun a => L.trialPoint bg w (z a))) a) t ∧ ∀ᶠ a in m,AnalyticAt ℂ (lowerPoint i ∘ ((fun a => L.trialPoint bg w (z a))) a) (t a) := by
  have ha : ∀ᶠ u in 𝓝 y,∀ j,L.dep j → AnalyticAt ℂ (bg j) u := by
    apply eventually_all.mpr;intro j
    by_cases h : L.dep j
    · exact (hg j h).eventually_analyticAt.mono fun _ h _ => h
    exact .of_forall fun _ h' => (h h').elim
  refine ⟨?_,(hy.eventually ha).mono fun a h => (lowerPoint_analytic _ _).comp (L.trial_analytic bg w h)⟩
  have hh : ∀ᶠ a in m,∀ᶠ u in 𝓝 (t a),L.Balanced bg (((fun a => L.trialPoint bg w (z a))) a u) :=
    .of_forall fun a => .of_forall fun u => L.rebuild_balanced bg _
  refine L.balanced_jets hv hh hy (fun j hj => (hg j hj).restrictScalars.contDiffAt) ?_ h₀ ?_
  · have hp : Tendsto (fun a => (z a).2) m (𝓝 y) := by
      have h := hy.sub (ht.smul_const w)
      change Tendsto (fun a => ((z a).2+t a • w)-t a • w) m (𝓝 (y-0 • w)) at h
      simpa only [add_sub_cancel_right,zero_smul,sub_zero] using h
    have hb : ExpBound m V (fun a => (z a).2) := ExpBound.bounded hv (hp.norm.eventually_le_const (lt_add_one _))
    have hc : AnalyticAt ℂ (fun u : ℂ => u • w) 0 := analyticAt_id.smul analyticAt_const
    exact (ExpJets.const (x:=t) _ hb).add (ExpJets.at_limit hv ht hc.restrictScalars.contDiffAt) hv
  intro j hj h
  have he (a) (u) : (((fun a => L.trialPoint bg w (z a))) a u).1 j = (z a).1 j := by simp [trialPoint,rebuild,L.regenerated_free bg h]
  exact (ExpJets.const (x:=t) _ (h₀ j hj)).congr (.of_forall fun a => .of_forall fun u => (he a _).trans (he a u).symm)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.TrialJets
section -- module Hilbert16.Flags.TrialCharts
noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer CauchyGreen
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C M p : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {Q : β → Gaussian.Request ι d} {i : Fin (n+1)}
  {S : RowFormula n (ι → ℂ)} {F : Point n (ι → ℂ) → ℂ}
  [l.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p)
include h ht hg hs hM hA hp
lemma TargetJets.active_height {δ : ℝ} (hd : δ ∈ Ioc (0:ℝ) 1) (hi : i < Fin.last n) :
    ∀ᶠ x in P.part A p i δ,(P.place x).im ≠ 0 := by
  rcases m.eq_or_neBot with hm|hm
  · simp [part,hm]
  obtain ⟨_,U,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  have he := (U.part i hd).mono_right (U.family.active_annulus i 0 hd)
  filter_upwards [he.eventually (U.family.here 0 (U.family.annulus i))] with x hx hv
  have hb := hx.1.2 _ hi
  change 1/4 ≤ |(P.place x).im| * _ at hb
  rw [hv,abs_zero,zero_mul] at hb
  linarith
variable (hf : L.RowFreezes bg y A i F S) (w : ι → ℂ)
  {z : β → Point n (ι → ℂ)} {t : β → ℂ} (hz : ∀ᶠ x in m,P.point x = L.trialPoint bg w (z x) (t x))
  (ht' : Tendsto t m (𝓝 0))
include hf hz ht' in
theorem TargetJets.trial_chart : ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ r > 0,
    (∀ᶠ x in P.part A p i δ,ContDiffAt ℝ 2 ((L.trialField bg w F) (z x)) (t x) ∧ L.JetDamped i (P.point x) r (((fun x => jetNorm (dbar ((L.trialField bg w F) (z x))) (t x))) x)) ∧
      Tendsto ((fun x => jetNorm (dbar ((L.trialField bg w F) (z x))) (t x))) (P.part A p i δ) (𝓝 0) := by
  filter_upwards [hf P h ht hp,TestPath.small_parameters one_pos] with δ hf he
  obtain ⟨r,hr,K,hf⟩ := hf 2
  let e := P.part A p i δ
  let V := expense i ∘ P.point
  let q := fun x => L.trialPoint bg w (z x)
  have h₁ : L.CostControl e i P.point := fun r hr K => h.compensated_cost ht hg hs hM hA hp he hr i K
  obtain ⟨hu,hv⟩ := h.part_sizes ht hg hs hM hA hp he i
  have hu : Tendsto V e atTop := tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) hu
  have hz' : ∀ᶠ x in e,P.point x = q x (t x) := hz.filter_mono part_le
  have hh : ∀ j ≤ i, ExpBound e V (fun x => (q x (t x)).1 j) := by
    intro j hj
    refine ⟨1+1/A,?_⟩
    filter_upwards [hv j hj,hz'] with x hx hz
    rw [← hz];exact hx
  have h₂ : Tendsto (fun x => (q x (t x)).2) e (𝓝 (lift y)) :=
    ((ht.target_limit.congr' h.target).mono_left part_le).congr' (hz'.mono fun _ h => congrArg Prod.snd h)
  obtain ⟨h₃,h₄⟩ := L.trial_jets bg w 2 hu (ht'.mono_left part_le) h₂ hg hh
  have hb : ∀ᶠ x in e,∀ᶠ s in 𝓝 (t x), L.Balanced bg (q x s) :=
    .of_forall fun _ => .of_forall fun _ => L.rebuild_balanced bg _
  exact ⟨_,half_pos hr,h₁.composition hr hz' hb hu hf h₃ h₄⟩
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.TrialCharts
section -- module Hilbert16.Flags.FreezeSite
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer CauchyGreen
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  {z : β → Point n Y} {i : Fin (n+1)} {t : β → ℂ}
  {bg : Fin (n+1) → Y → ℂ} {F : Point n Y → ℂ} {S : RowFormula n Y}
public def overhead (i : Fin (n+1)) (z : β → Point n Y) (t : β → ℂ) (x : β) := expense i (z x)+costHeight i (t x)
public structure FreezeSite (L : Layout f l n) (m : Filter β) (bg : Fin (n+1) → Y → ℂ)
    (i : Fin (n+1)) (F : Point n Y → ℂ) (S : RowFormula n Y)
    (z : β → Point n Y) (t : β → ℂ) (N : ℕ) : Prop where
  large : Tendsto (expense i ∘ z) m atTop
  costs : ∀ r > 0,∀ C,∀ᶠ x in m,L.Compensation i (z x) r (jetPrice i (z x) (t x) C)
  samples : ∃ r > 0,∃ C,∀ᶠ x in m,L.FrozenAt bg i F S N r (jetPrice i (z x) (t x) C) (z x)
public def frozenLoss (i : Fin (n+1)) (S : RowFormula n Y) (N : ℕ) (z : β → Point n Y) (x : β) :=
  jetSize N (S.live - S.frozen (z x)) (lowerPoint i (z x))
namespace FreezeSite
variable (h : L.FreezeSite m bg i F S z t N)
include h
omit [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
lemma late : Tendsto (overhead i z t) m atTop := tendsto_atTop_mono (fun x => le_add_of_nonneg_right (costHeight_nonneg i (t x))) h.large
omit [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
lemma absorb {w : β → ℝ} (hw : ∀ᶠ x in m,0 ≤ w x)
    (he : ∃ D,∀ᶠ x in m,w x ≤ Real.exp (D*(overhead i z t) x)*(frozenLoss i S N z) x) :
    ∃ r > 0,∀ᶠ x in m,L.JetDamped i (z x) r (w x) := by
  obtain ⟨r,hr,C,hf⟩ := h.samples
  obtain ⟨D,hd⟩ := he
  refine ⟨_,half_pos hr,?_⟩
  filter_upwards [hf,h.costs _ (half_pos hr) D,hw,hd] with x hf hc hw hd
  refine hc.absorb hf.error hw ?_
  rw [jetPrice_mul hc.nonneg]
  exact hd
omit [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
lemma live : ExpJets m (overhead i z t) N (fun _ => S.live) (lowerPoint i ∘ z) := by
  obtain ⟨r,hr,C,hf⟩ := h.samples
  refine ⟨hf.mono (fun _ h => h.smooth),fun k hk => ⟨C,?_⟩⟩
  filter_upwards [hf,h.costs _ hr C] with x hf hc
  have hg := hf.growth
  rw [jetPrice_mul hc.nonneg] at hg
  exact (le_jetSize hk _ _).trans hg
omit [CompleteSpace Y] in
lemma loss : JetLoss m (overhead i z t) (frozenLoss i S N z) N (fun a => S.live-S.frozen (z a)) (lowerPoint i ∘ z) := by
  obtain ⟨r,_,C,hf⟩ := h.samples
  refine ⟨hf.mono (fun _ h => h.smooth.sub h.hol.restrictScalars.contDiffAt),0,.of_forall fun a k hk => ?_⟩
  rw [zero_mul,Real.exp_zero,one_mul]
  exact le_jetSize hk _ _
end FreezeSite
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FreezeSite
section -- module Hilbert16.Flags.PartialRegion
noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer CauchyGreen
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C M p : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {Q : β → Gaussian.Request ι d} {i : Fin (n+1)}
  {S : RowFormula n (ι → ℂ)} {F : Point n (ι → ℂ) → ℂ}
  [l.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p)
include h ht hg hs hM hA hp
theorem TargetJets.active_free {δ : ℝ} (hd : δ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ x in P.part A p i δ,∀ j ≤ i,¬L.dep j → AnalyticAt ℂ (L.path (P.anchor x) (fun _ _ => 0) j) (P.place x) := by
  rcases m.eq_or_neBot with hm|hm
  · simp [part,hm]
  obtain ⟨_,U,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  have he := (U.part i hd).mono_right (U.family.active_zone i δ 0)
  filter_upwards [he.eventually (U.family.here 0 (U.family.zone i)),U.same.filter_mono part_le] with x hx hu j hj hf
  let D := U.family.D x
  have hi : P.place x ∈ D.sector i := D.zone_sector i hx.1
  have hh := ((D.geo i).strip (P.place x).re (by linarith [hi.1]) (P.place x).im (D.strip_mem hi).2).2 j hj
  rw [point_re_im] at hh
  have hm : L.path (U.family.a x) (U.family.b x) j = L.path (P.anchor x) (fun _ _ => 0) j := by
    rw [hu.1]
    exact funext fun z => L.free_path_independent _ _ _ _ hf
  rwa [hm] at hh
end Hilbert16.Flags.Layout.TargetFamily
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (bg : Fin (n+1) → Y → ℂ) {a : α} {z : ℂ} {y : Y} {i : Fin (n+1)}
lemma joint_lower (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) y)
    (hf : ∀ j ≤ i,¬L.dep j → AnalyticAt ℂ (L.path a (fun _ _ => 0) j) z) :
    AnalyticAt ℂ (lowerPoint i ∘ L.jointPoint bg a) (z,y) := by
  refine (AnalyticAt.pi fun j => ?_).prod analyticAt_snd
  by_cases hj : j ≤ i
  · simp only [if_pos hj]
    exact (L.jointPath_analytic (fun k _ => hg k) (fun k hk => hf k (hk.trans hj))).cexp
  simp only [if_neg hj];exact analyticAt_const
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.PartialRegion
section -- module Hilbert16.Flags.ActiveScales
noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer CauchyGreen
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C M p : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {Q : β → Gaussian.Request ι d} {i : Fin (n+1)}
  {S : RowFormula n (ι → ℂ)} {F : Point n (ι → ℂ) → ℂ}
  [l.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p)
include h ht hg hs hM hA hp
variable {δ : ℝ} (he : δ ∈ Ioc (0:ℝ) 1) {j : Fin (n+1)} (hj : j ≤ i) (hf : ¬ L.dep j)
include he hj hf
lemma TargetJets.free_strip : ∀ᶠ x in (P.part A p i δ), P.place x ∈ L.angularStrip (P.anchor x) ((fun _ _ => (0:ℂ))) j B 2 := by
  rcases m.eq_or_neBot with hm|hm
  · simp [part,hm]
  obtain ⟨_,U,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  let T := U.family
  have hu := (U.part i he).mono_right ((T.active_zone i δ 0).trans (T.zone_le hj 0))
  filter_upwards [hu.eventually (T.here 0 (T.zone j)),U.same.filter_mono part_le,P.lower.filter_mono part_le] with x hx hu hl
  let D := T.D x
  have hh := D.strip_mem (D.zone_sector j hx.1)
  have hh' : |(P.place x).im| ≤ 2/L.rate (U.family.a x) (U.family.b x) j (P.place x).re := hh.2
  have h₀ : L.realPath (U.family.a x) (U.family.b x) j = L.realPath (P.anchor x) ((fun _ _ => (0:ℂ))) j := by
    rw [hu.1]
    exact funext fun z => congrArg Complex.re (L.free_path_independent _ _ _ _ hf)
  unfold rate at hh'
  rw [h₀] at hh'
  exact ⟨hl,hh'⟩
theorem TargetJets.active_scales (N : ℕ) :
    ExpJets (P.part A p i δ) (overhead i P.point P.place) N (fun x => Complex.exp ∘ L.path (P.anchor x) ((fun _ _ => (0:ℂ))) j) P.place := by
  have ha := h.active_free (i:=i) ht hg hs hM hA hp he
  have hb := h.free_strip ht hg hs hM hA hp he hj hf
  have hc : L.Holo B 0 ((fun _ _ => (0:ℂ))) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  have h₀ : 0 < A := by linarith [hM.large]
  let C := 1+1/A
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨hu,hv⟩ := h.part_sizes ht hg hs hM hA hp he i
  obtain ⟨K,_,hh⟩ := P.front_estimate 0 2 0 (le_refl j)
  refine ⟨ha.mono (fun _ h => (h j hj hf).cexp.restrictScalars.contDiffAt),fun k _ => ⟨2*(C+1),?_⟩⟩
  have h₁ := (P.front_scale_estimate 0 2 k (le_refl j)).filter_mono
    (show (P.part A p i δ) ≤ m from part_le)
  filter_upwards [ha,hb,h₁,(hh 1 one_pos).filter_mono part_le,hv j hj,hu.eventually_ge_atTop 0]
    with x ha hb h₁ hh hv hu
  have ht := (hh _ hc hb).real_error
  have hv' : (L.path (P.anchor x) ((fun _ _ => (0:ℂ))) j (P.place x)).re ≤ C*expense i (P.point x) := by
    change ‖Complex.exp (L.path (P.anchor x) (P.background x) j (P.place x))‖ ≤ _ at hv
    rw [Complex.norm_exp,Real.exp_le_exp,L.free_path_independent _ _ ((fun _ _ => (0:ℂ))) _ hf] at hv
    exact hv
  have hs : 1 ≤ expense i (P.point x) := by unfold expense;linarith
  have ho : expense i (P.point x) ≤ (overhead i P.point P.place) x := le_add_of_nonneg_right (costHeight_nonneg _ _)
  refine ((ExpJets.real_complex (ha j hj hf).cexp k).trans (h₁ _ hc hb)).trans (Real.exp_le_exp.mpr ?_)
  nlinarith only [hs,ho,hv',(abs_le.mp ht).1,mul_le_mul_of_nonneg_left ho hC]
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.ActiveScales
section -- module Hilbert16.Flags.IndexedJets
noncomputable section
open Function Filter Topology
namespace Hilbert16.Implicit.Indexed
open Reexpansion (read derivative compose Near Agrees)
variable {ι : Type} {l : Filter ι}
variable {X E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
public structure Budget (l : Filter ι) where
  U : ι → ℝ
  large : Tendsto U l atTop
  a : ℝ
public def Jets (D : Budget l) (x y : ι → X) (k : ℕ)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f g : ι → X → Y) : Prop :=
  match k with
  | 0 => Implicit.Compared l D.U D.a (read f x) (read g y)
  | k+1 => Implicit.Compared l D.U D.a (read f x) (read g y) ∧ Near l x f ∧ Near l y g ∧
      Jets D x y k (derivative f) (derivative g)
variable {D : Budget l} {x y : ι → X} {k : ℕ}
  {f g h j : ι → X → E}
namespace Jets
theorem value (h : Jets D x y k f g) : Implicit.Compared l D.U D.a (read f x) (read g y) := by
  cases k with
  | zero => exact h
  | succ k => exact h.1
theorem lower (h : Jets D x y (k+1) f g) : Jets D x y k f g := by
  induction k generalizing E with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1,h.2.1,h.2.2.1,ih h.2.2.2⟩
theorem congr (hf : Jets D x y k f g) (he : Agrees l x f h) (he' : Agrees l y g j) :
    Jets D x y k h j := by
  induction k generalizing E with
  | zero => exact hf.value.congr (he.mono fun _ hi => hi.eq_of_nhds) (he'.mono fun _ hi => hi.eq_of_nhds)
  | succ k ih =>
    exact ⟨hf.1.congr (he.mono fun _ hi => hi.eq_of_nhds) (he'.mono fun _ hi => hi.eq_of_nhds),
      hf.2.1.congr he,hf.2.2.1.congr he',ih hf.2.2.2 he.deriv he'.deriv⟩
theorem construct {df dg : ι → X → X →L[ℝ] E} (h : Implicit.Compared l D.U D.a (read f x) (read g y))
    (hf : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), HasFDerivAt (f i) (df i z) z)
    (hg : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (y i), HasFDerivAt (g i) (dg i z) z)
    (hd : Jets D x y k df dg) : Jets D x y (k+1) f g :=
  ⟨h,(Reexpansion.Near.has hf).1,(Reexpansion.Near.has hg).1,hd.congr (Reexpansion.Near.has hf).2 (Reexpansion.Near.has hg).2⟩
theorem const (c : E) : Jets D x y k (fun _ _ => c) (fun _ _ => c) := by
  induction k generalizing E with
  | zero => exact Implicit.Compared.const D.large c
  | succ k ih =>
    exact construct (Implicit.Compared.const D.large c)
      (Eventually.of_forall fun i => Eventually.of_forall fun z => hasFDerivAt_const c z)
      (Eventually.of_forall fun i => Eventually.of_forall fun z => hasFDerivAt_const c z)
      (ih 0)
end Jets
end Hilbert16.Implicit.Indexed
end
end -- module Hilbert16.Flags.IndexedJets
section -- module Hilbert16.Flags.MaskTest
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι : Type} {l : Filter ι}
public structure Masks (l : Filter ι) where
  V : ι → ℝ
  large : Tendsto V l atTop
  weights : ι → Finset ℝ
  cheap : ∀ C : ℝ,∀ᶠ i in l,∀ d ∈ weights i,C*V i ≤ d
namespace Masks
variable (M : Masks l)
public def U (p : ι × ℝ) := p.2 * M.V p.1
public def within := {p : ι × ℝ | ∀ d ∈ M.weights p.1,M.U p ≤ d}
public def test := (l ×ˢ (atTop : Filter ℝ)) ⊓ 𝓟 M.within
theorem test_iff {P : ι × ℝ → Prop} :
    (∀ᶠ p in M.test,P p) ↔ ∃ A : ℝ,∀ᶠ i in l,∀ t ≥ A,(i,t) ∈ M.within → P (i,t) := by
  rw [test,eventually_inf_principal,eventually_prod_iff]
  constructor
  · rintro ⟨_,hs,_,ht,h⟩
    obtain ⟨A,ha⟩ := eventually_atTop.1 ht
    exact ⟨A,hs.mono fun i hi t ht => h hi (ha t ht)⟩
  rintro ⟨A,h⟩
  exact ⟨_,h,_,eventually_ge_atTop A,by intro i hi t ht; exact hi t ht⟩
theorem fst : Tendsto Prod.fst M.test l := tendsto_fst.mono_left inf_le_left
theorem snd : Tendsto Prod.snd M.test atTop := tendsto_snd.mono_left inf_le_left
theorem projects {P : ι → Prop} (h : ∀ᶠ p in M.test,P p.1) : ∀ᶠ i in l,P i := by
  obtain ⟨A,h⟩ := M.test_iff.1 h
  filter_upwards [h,M.cheap A] with i h hd
  exact h A le_rfl hd
theorem rises : Tendsto M.U M.test atTop := by
  refine tendsto_atTop_mono' M.test ?_ (M.large.comp M.fst)
  filter_upwards [M.snd.eventually_ge_atTop 1,(M.large.comp M.fst).eventually_ge_atTop 0] with p ho hp
  exact le_mul_of_one_le_left hp ho
public def budget (a : ℝ) : Indexed.Budget M.test := ⟨M.U,M.rises,a⟩
theorem moderate {Y : Type} [NormedAddCommGroup Y] {v : ι → Y} :
    Rate M.test M.U 0 (v ∘ Prod.fst) ↔ ∃ C : ℝ,∀ᶠ i in l,‖v i‖ ≤ Real.exp (C*M.V i) := by
  constructor
  · intro h
    obtain ⟨A,ha⟩ := M.test_iff.1 (h (-1) (by norm_num))
    refine ⟨A,?_⟩
    filter_upwards [ha,M.cheap A] with i hi hw
    simpa only [comp_apply,U,neg_neg,one_mul] using hi A le_rfl hw
  rintro ⟨C,h⟩ b hb
  apply M.test_iff.2
  refine ⟨C/(-b),?_⟩
  filter_upwards [h,M.large.eventually_ge_atTop 0] with i hi hv t ht _
  refine hi.trans (Real.exp_le_exp.mpr ?_)
  change C * M.V i ≤ -b*(t*M.V i)
  rw [← mul_assoc,mul_comm (-b) t]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (neg_pos.mpr hb)).mp ht) hv
end Masks
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.MaskTest
section -- module Hilbert16.Flags.MaskDamping
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι : Type} {l : Filter ι}
namespace Masks
variable (M : Masks l) {r b : ℝ} {v : ι → ℝ}
public def Damped (i : ι) (r v : ℝ) := v = 0 ∨ ∃ d ∈ M.weights i, v ≤ Real.exp (-r*d)
theorem rate (hr : 0 ≤ r) (hv : ∀ᶠ i in l,0 ≤ v i) (he : ∀ᶠ i in l,M.Damped i r (v i)) :
    Rate M.test M.U r (v ∘ Prod.fst) := by
  intro a ha
  have hw : ∀ᶠ p in M.test,p ∈ M.within := M.test_iff.mpr ⟨0,.of_forall fun _ _ _ h => h⟩
  filter_upwards [hw,M.fst.eventually hv,M.fst.eventually he,M.rises.eventually_ge_atTop 0] with p hw hv he hu
  rw [comp_apply,Real.norm_of_nonneg hv]
  rcases he with h | ⟨d,hd,he⟩
  · rw [h]; exact (Real.exp_pos _).le
  apply he.trans (Real.exp_le_exp.mpr ?_)
  exact (mul_le_mul_of_nonpos_left (hw _ hd) (neg_nonpos.mpr hr)).trans
    (mul_le_mul_of_nonneg_right (neg_le_neg ha.le) hu)
theorem damped (h : Rate M.test M.U r (v ∘ Prod.fst)) (hb : 0 < b) (hr : b < r) :
    ∀ᶠ i in l,M.Damped i b (v i) := by
  obtain ⟨A,ha⟩ := M.test_iff.1 (h b hr)
  filter_upwards [ha,M.cheap A,M.large.eventually_gt_atTop 0] with i hi hw hv
  by_cases he : (M.weights i).Nonempty
  · let d := (M.weights i).min' he
    have hd : d ∈ M.weights i := Finset.min'_mem _ _
    refine .inr ⟨d,hd,?_⟩
    have hz : M.U (i,d/M.V i) = d := div_mul_cancel₀ _ hv.ne'
    have hq := hi (d/M.V i) ((le_div_iff₀ hv).mpr (hw _ hd)) (fun t ht => hz.le.trans (Finset.min'_le _ _ ht))
    rw [hz] at hq
    exact (le_abs_self _).trans hq
  left
  have tz : Tendsto (fun t : ℝ => Real.exp (-b*(t*M.V i))) atTop (𝓝 0) := by
    have hl := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hb) hv))
    simpa only [comp_def,id_eq,mul_assoc,mul_comm (M.V i)] using hl
  refine norm_eq_zero.mp (le_antisymm (ge_of_tendsto tz ?_) (norm_nonneg _))
  exact (eventually_ge_atTop A).mono fun t ht => hi t ht fun d hd => (he ⟨d,hd⟩).elim
end Masks
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.MaskDamping
section -- module Hilbert16.Flags.IndexedOperations
noncomputable section
open Function Filter Topology
namespace Hilbert16.Implicit.Indexed.Jets
open Reexpansion (read derivative compose Near Agrees)
variable {ι : Type} {l : Filter ι}
variable {X E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {D : Budget l} {x y : ι → X} {k : ℕ} {f g h j : ι → X → E} {u v : ι → X → F}
theorem add (hf : Jets D x y k f g) (hh : Jets D x y k h j) :
    Jets D x y k (fun w z => f w z + h w z) (fun w z => g w z + j w z) := by
  induction k generalizing E with
  | zero => exact hf.value.add hh.value D.large
  | succ k ih =>
    refine construct (hf.1.add hh.1 D.large) ?_ ?_ (ih hf.2.2.2 hh.2.2.2)
    · filter_upwards [hf.2.1, hh.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z h₁ h₂
      exact h₁.hasFDerivAt.add h₂.hasFDerivAt
    · filter_upwards [hf.2.2.1, hh.2.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z h₁ h₂
      exact h₁.hasFDerivAt.add h₂.hasFDerivAt
theorem linear (hf : Jets D x y k f g) (L : E →L[ℝ] F) :
    Jets D x y k (fun w z => L (f w z)) (fun w z => L (g w z)) := by
  induction k generalizing E F with
  | zero => exact hf.value.linear D.large L
  | succ k ih =>
    refine construct (hf.1.linear D.large L) ?_ ?_ (ih hf.2.2.2 (ContinuousLinearMap.compL ℝ X E F L))
    · exact hf.2.1.mono fun i hi => hi.mono fun z hz => L.hasFDerivAt.comp z hz.hasFDerivAt
    · exact hf.2.2.1.mono fun i hi => hi.mono fun z hz => L.hasFDerivAt.comp z hz.hasFDerivAt
theorem neg (hf : Jets D x y k f g) :
    Jets D x y k (fun w z => -f w z) (fun w z => -g w z) :=
  hf.linear (-ContinuousLinearMap.id ℝ E)
theorem sub {h j : ι → X → E} (hf : Jets D x y k f g) (hh : Jets D x y k h j) :
    Jets D x y k (fun w z => f w z - h w z) (fun w z => g w z - j w z) := by
  simpa only [sub_eq_add_neg] using hf.add (hh.neg)
theorem bilin (hf : Jets D x y k f g) (hv : Jets D x y k u v)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Jets D x y k (fun w z => L (f w z) (u w z)) (fun w z => L (g w z) (v w z)) := by
  induction k generalizing E F G with
  | zero => exact hf.value.bilin hv.value D.large L
  | succ k ih =>
    have h₁ := ih (hf.lower.linear L) hv.2.2.2 (ContinuousLinearMap.compL ℝ X F G)
    have h₂ := ih (hv.lower.linear L.flip) hf.2.2.2 (ContinuousLinearMap.compL ℝ X E G)
    refine construct (hf.1.bilin hv.1 D.large L) ?_ ?_ (h₁.add h₂)
    · filter_upwards [hf.2.1,hv.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z hz hw
      exact (L.hasFDerivAt.comp z hz.hasFDerivAt).clm_apply hw.hasFDerivAt
    · filter_upwards [hf.2.2.1,hv.2.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z hz hw
      exact (L.hasFDerivAt.comp z hz.hasFDerivAt).clm_apply hw.hasFDerivAt
theorem clmComp {b c : ι → X → F →L[ℝ] G} {h j : ι → X → E →L[ℝ] F}
    (hb : Jets D x y k b c) (hh : Jets D x y k h j) :
    Jets D x y k (fun w z => (b w z).comp (h w z)) (fun w z => (c w z).comp (j w z)) :=
  hb.bilin hh (ContinuousLinearMap.compL ℝ E F G)
theorem clmProd {b c : ι → X → E →L[ℝ] F} {h j : ι → X → E →L[ℝ] G}
    (hb : Jets D x y k b c) (hh : Jets D x y k h j) :
    Jets D x y k (fun w z => (b w z).prod (h w z)) (fun w z => (c w z).prod (j w z)) := by
  let i := ContinuousLinearMap.inl ℝ F G
  let j' := ContinuousLinearMap.inr ℝ F G
  have he (b : ι → X → E →L[ℝ] F) (h : ι → X → E →L[ℝ] G) :
      (fun w z => (b w z).prod (h w z)) = fun w z => i.comp (b w z) + j'.comp (h w z) := by
    funext w z
    ext t <;> simp [i,j']
  rw [he,he]
  exact ((const i).clmComp hb).add ((const j').clmComp hh)
private theorem chain {b : ι → E → F} (hb : Near l (read f x) b) (hf : Near l x f) :
    ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i),
      HasFDerivAt (b i ∘ f i) ((fderiv ℝ (b i) (f i z)).comp (fderiv ℝ (f i) z)) z := by
  filter_upwards [hb,hf] with i h₁ h₂
  have hd : DifferentiableAt ℝ (f i) (x i) := h₂.self_of_nhds
  filter_upwards [hd.continuousAt.eventually h₁,h₂] with z hz hw
  exact hz.hasFDerivAt.comp z hw.hasFDerivAt
/-- No growth estimate is needed on the argument values. -/
theorem comp_succ {b c : ι → E → F} (hb : Jets D (read f x) (read g y) (k+1) b c)
    (hf : Near l x f) (hg : Near l y g)
    (hd : Jets D x y k (derivative f) (derivative g)) :
    Jets D x y (k+1) (compose b f) (compose c g) := by
  induction k generalizing F with
  | zero =>
    have h : Jets D x y 0 (compose (derivative b) f) (compose (derivative c) g) := hb.2.2.2
    exact construct hb.1 (chain hb.2.1 hf) (chain hb.2.2.1 hg) (h.clmComp hd)
  | succ k ih =>
    have h := ih hb.2.2.2 hd.lower
    exact construct hb.1 (chain hb.2.1 hf) (chain hb.2.2.1 hg) (h.clmComp hd)
theorem comp {b c : ι → E → F} (hb : Jets D (read f x) (read g y) k b c)
    (hf : Jets D x y k f g) :
    Jets D x y k (compose b f) (compose c g) := by
  cases k with
  | zero => exact hb
  | succ k => exact hb.comp_succ hf.2.1 hf.2.2.1 hf.2.2.2
end Hilbert16.Implicit.Indexed.Jets
end
end -- module Hilbert16.Flags.IndexedOperations
section -- module Hilbert16.Flags.IndexedEquation
noncomputable section
open Filter Function Topology
namespace Hilbert16.Implicit.Indexed
open Reexpansion (read derivative compose Near Agrees)
variable {ι : Type} {l : Filter ι} {D : Budget l}
variable {X E F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {x y : ι → X} {k : ℕ}
section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {f g : ι → X → R}
private theorem inverse_derivative (hf : Near l x f) (hu : ∀ᶠ i in l, IsUnit (f i (x i))) :
    ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i),
      HasFDerivAt (Ring.inverse ∘ f i)
        ((-ContinuousLinearMap.mulLeftRight ℝ R (Ring.inverse (f i z)) (Ring.inverse (f i z))).comp
          (fderiv ℝ (f i) z)) z := by
  filter_upwards [hf,hu] with i hi hu
  have hc : ContinuousAt (f i) (x i) := hi.self_of_nhds.continuousAt
  filter_upwards [hi,hc.eventually (Units.isOpen.eventually_mem hu)] with z hd hunit
  have hj : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ R (Ring.inverse (f i z)) (Ring.inverse (f i z))) (f i z) := by
    obtain ⟨v,hv⟩ := hunit
    rw [← hv,Ring.inverse_unit]
    exact hasFDerivAt_ringInverse v
  exact hj.comp z hd.hasFDerivAt
theorem Jets.inverse (h : Jets D x y k f g)
    (hu : ∀ᶠ i in l, IsUnit (f i (x i))) (hv : ∀ᶠ i in l, IsUnit (g i (y i)))
    (hr : Rate l D.U 0 (Ring.inverse ∘ read f x)) (hs : Rate l D.U 0 (Ring.inverse ∘ read g y)) :
    Jets D x y k (fun i => Ring.inverse ∘ f i) (fun i => Ring.inverse ∘ g i) := by
  induction k with
  | zero => exact h.value.inverse hu hv hr hs
  | succ k ih =>
    have hi := ih h.lower
    have hm := (hi.bilin hi (ContinuousLinearMap.mulLeftRight ℝ R)).neg
    exact construct hi.value (inverse_derivative h.2.1 hu) (inverse_derivative h.2.2.1 hv)
      (hm.clmComp h.2.2.2)
end
variable {s t : ι → X → E} {K L : ι → X × E → E}
theorem Jets.graph {b c : ι → X × E → F}
    (hb : Jets D (read (Reexpansion.graph s) x) (read (Reexpansion.graph t) y) k b c)
    (hs : Jets D x y k s t) :
    Jets D x y k (compose b (Reexpansion.graph s)) (compose c (Reexpansion.graph t)) := by
  cases k with
  | zero => exact hb
  | succ k =>
    obtain ⟨h₁,e₁⟩ := hs.2.1.graph
    obtain ⟨h₂,e₂⟩ := hs.2.2.1.graph
    exact hb.comp_succ h₁ h₂ (((const (ContinuousLinearMap.id ℝ X)).clmProd hs.2.2.2).congr e₁ e₂)
public structure Solved (D : Budget l) (x : ι → X) (K : ι → X × E → E) (s : ι → X → E) : Prop where
  regular : ∀ᶠ i in l, ∀ᶠ p in 𝓝 (x i), Implicit.RegularAt (K i) (s i) p
  loss : Rate l D.U 0 (fun i => Ring.inverse (ds (K i) (x i,s i (x i))))
theorem Solved.unit (h : Solved D x K s) : ∀ᶠ i in l, IsUnit (ds (K i) (x i,s i (x i))) :=
  h.regular.mono fun _ hi => hi.self_of_nhds.invertible
theorem Jets.implicit [CompleteSpace E] (hs : Solved D x K s) (ht : Solved D y L t)
    (h₀ : Implicit.Compared l D.U D.a (read s x) (read t y))
    (hK : Jets D (read (Reexpansion.graph s) x) (read (Reexpansion.graph t) y) k
      (derivative K) (derivative L)) : Jets D x y (k+1) s t := by
  have step (n : ℕ) (h : Jets D x y n s t)
      (hK : Jets D (read (Reexpansion.graph s) x) (read (Reexpansion.graph t) y) n
        (derivative K) (derivative L)) : Jets D x y (n+1) s t := by
    have hd := hK.graph h
    have hi := hd.clmComp (const (ContinuousLinearMap.inr ℝ X E))
    have hj := hd.clmComp (const (ContinuousLinearMap.inl ℝ X E))
    have ha := hi.inverse hs.unit ht.unit hs.loss ht.loss
    exact construct h₀ (hs.regular.mono fun _ hi => hi.mono fun _ h => h.derivative)
      (ht.regular.mono fun _ hi => hi.mono fun _ h => h.derivative) (ha.clmComp hj).neg
  induction k with
  | zero => exact step 0 h₀ hK
  | succ k ih => exact step (k+1) (ih hK.lower) hK
end Hilbert16.Implicit.Indexed
end
end -- module Hilbert16.Flags.IndexedEquation
section -- module Hilbert16.Flags.ResponseOrders
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
public structure Orders (l : Filter ι) (U : ι → ℝ) (a : ℝ) (n : ℕ) (x : ι → X) (f : ι → X → Y) : Prop where
  smooth : ∀ᶠ i in l, ContDiffAt ℝ n (f i) (x i)
  bound : ∀ k ≤ n, Rate l U a (fun i => iteratedFDeriv ℝ k (f i) (x i))
theorem Orders.congr {h : ι → X → Y} (hf : Orders l U a n x f)
    (he : ∀ᶠ i in l, f i =ᶠ[𝓝 (x i)] h i) : Orders l U a n x h :=
  ⟨(hf.smooth.and he).mono fun _ h => h.1.congr_of_eventuallyEq h.2.symm,fun k hk =>
    (hf.bound k hk).congr (he.mono fun _ h => (h.iteratedFDeriv ℝ k).eq_of_nhds)⟩
theorem Orders.uniform (h : Orders l U a n x f) {b : ℝ} (hb : b < a) :
    ∀ᶠ i in l, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (f i) (x i)‖ ≤ Real.exp (-b*U i) := by
  filter_upwards [(eventually_all_finset (Finset.range (n+1))).mpr
    (fun k hk => h.bound k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) _ hb)] with i hi k hk
  exact hi _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
include hu in
theorem Orders.comp (hg : Orders l U a n (fun i => f i (x i)) g) (hf : Orders l U 0 n x f) :
    Orders l U a n x (fun i => g i ∘ f i) := by
  refine ⟨(hg.smooth.and hf.smooth).mono fun i h => h.1.comp (x i) h.2,fun k hk b hb => ?_⟩
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  let d := (c-b) / (k+1)
  have hd : 0 < d := div_pos (sub_pos.mpr hc) (by positivity)
  have he : d * (k+1) = c-b := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hu.eventually_ge_atTop 0,hg.smooth,hf.smooth,hg.uniform hc',hf.uniform (neg_lt_zero.mpr hd),
    (Rate.const hu (k.factorial:ℝ)) _ (neg_lt_zero.mpr hd)] with i hi hg hf ht hv hw
  simp only [neg_neg] at hv hw
  have hv' (j : ℕ) (hp : 1 ≤ j) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j (f i) (x i)‖ ≤ Real.exp (d*U i)^j :=
    (hv j (hj.trans hk)).trans (by simpa only [pow_one] using pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (mul_nonneg hd.le hi)) hp)
  calc
    _ ≤ (k.factorial:ℝ)*Real.exp (-c*U i)*Real.exp (d*U i)^k :=
      Transfer.Gevrey.jet_comp hf hg hk hv' (fun j hj => ht j (hj.trans hk))
    _ ≤ Real.exp (d*U i)*Real.exp (-c*U i)*Real.exp (d*U i)^k := by
      gcongr; exact (le_abs_self _).trans hw
    _ = _ := by
      rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
      congr 1; linear_combination U i * he
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseOrders
section -- module Hilbert16.Flags.ResponseGrowth
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
namespace Orders
variable {p : ι → X → Y}
theorem value (h : Orders l U a n x f) : Rate l U a (fun i => f i (x i)) := by
  refine (h.bound 0 (Nat.zero_le n)).of_le (.of_forall fun i => ?_)
  rw [norm_iteratedFDeriv_zero]
theorem const {v : ι → Y} (h : Rate l U a v) : Orders l U a n x (fun i _ => v i) := by
  refine ⟨.of_forall fun _ => contDiffAt_const,fun k _ => ?_⟩
  rcases eq_or_ne k 0 with rfl|hk
  · exact h.of_le (.of_forall fun _ => by rw [norm_iteratedFDeriv_zero])
  exact Rate.zero (.of_forall fun _ => by rw [iteratedFDeriv_const_of_ne hk,Pi.zero_apply])
include hu
theorem add (h : Orders l U a n x f) (h' : Orders l U a n x p) : Orders l U a n x (f+p) := by
  refine ⟨(h.smooth.and h'.smooth).mono fun _ t => t.1.add t.2,fun k hk => ?_⟩
  refine ((h.bound k hk).add (h'.bound k hk) hu).congr ?_
  filter_upwards [h.smooth,h'.smooth] with i hi hi'
  rw [Pi.add_apply,iteratedFDeriv_add_apply (hi.of_le (by exact_mod_cast hk)) (hi'.of_le (by exact_mod_cast hk))]
theorem sum {I : Type} (s : Finset I) {t : I → ι → X → Y} (h : ∀ j ∈ s,Orders l U a n x (t j)) :
    Orders l U a n x (∑ j ∈ s,t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact const (v := fun _ => (0:Y)) (.zero (.of_forall fun _ => rfl))
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add hu (ih fun _ hk => h _ (Finset.mem_insert_of_mem hk))
theorem analytic [CompleteSpace Y] {b : X} {F : X → Y} (h : AnalyticAt ℝ F b) (ht : Tendsto x l (𝓝 b)) :
    Orders l U 0 n x (fun _ => F) := by
  refine ⟨(ht.eventually h.eventually_analyticAt).mono fun _ h => h.contDiffAt,fun k _ => ?_⟩
  have hg : ContinuousAt (iteratedFDeriv ℝ k F) b := h.contDiffAt.continuousAt_iteratedFDeriv le_rfl
  exact Rate.bounded hu ((hg.tendsto.comp ht).norm.eventually_le_const (lt_add_one _))
theorem linear (h : Orders l U a n x f) (L : Y →L[ℝ] E) : Orders l U a n x (fun i => L ∘ f i) := by
  refine ⟨h.smooth.mono fun i t => L.contDiff.contDiffAt.comp (x i) t,fun k hk => ?_⟩
  rw [← zero_add a]
  refine (Rate.const hu L).product (h.bound k hk) ?_
  filter_upwards [h.smooth] with i hi
  rw [L.iteratedFDeriv_comp_left hi (by exact_mod_cast hk)]
  exact L.norm_compContinuousMultilinearMap_le _
end Orders
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseGrowth
section -- module Hilbert16.Flags.ResponsePartial
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
open Reexpansion (read derivative Near Agrees)
theorem Orders.deriv (h : Orders l U a (n+1) x f) : Orders l U a n x (derivative f) := by
  refine ⟨h.smooth.mono fun _ hi => hi.fderiv_right (by simp),fun k hk => ?_⟩
  refine (h.bound (k+1) (Nat.succ_le_succ hk)).of_le (.of_forall fun _ => ?_)
  exact (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) ..).le
theorem Orders.first (h : ∀ᶠ i in l,ContDiffAt ℝ n (f i) (x i)) (hf : Rate l U a (read f x))
    (hg : ∀ k,n=k+1 → Orders l U a k x (derivative f)) : Orders l U a n x f := by
  refine ⟨h,fun k hk => ?_⟩
  cases k with
  | zero => exact hf.of_le (.of_forall fun i => by rw [norm_iteratedFDeriv_zero])
  | succ k =>
    have ht := (hg (n-1) (by omega)).bound k (by omega)
    exact ht.of_le (.of_forall fun _ => (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) ..).ge)
theorem near_smooth (h : ∀ᶠ i in l,ContDiffAt ℝ (↑(n+1):WithTop ℕ∞) (f i) (x i)) : Near l x f :=
  h.mono fun _ h => (h.eventually (by simp)).mono fun _ ht => ht.differentiableAt (by simp)
theorem difference_deriv {h : ι → X → Y} (hf : Near l x f) (hh : Near l x h) :
    Agrees l x (derivative (f-h)) (derivative f - derivative h) := by
  filter_upwards [hf,hh] with i hf hh
  filter_upwards [hf,hh] with w hf hh
  exact fderiv_sub hf hh
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponsePartial
section -- module Hilbert16.Flags.ResponseTwin
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}
public structure Twin (D : Budget l) (n : ℕ) (x : ι → X) (f q : ι → X → Y) : Prop where
  live : Orders l D.U 0 n x f
  frozen : Orders l D.U 0 n x q
  gap : Orders l D.U D.a n x (f-q)
theorem Twin.value (h : Twin D n x f q) : Compared l D.U D.a (read f x) (read q x) :=
  ⟨h.live.value,h.frozen.value,h.gap.value⟩
theorem Twin.deriv (h : Twin D (n+1) x f q) : Twin D n x (derivative f) (derivative q) :=
  ⟨h.live.deriv,h.frozen.deriv,h.gap.deriv.congr (difference_deriv (near_smooth h.live.smooth)
    (near_smooth h.frozen.smooth))⟩
theorem Twin.jets (h : Twin D n x f q) : Indexed.Jets D x x n f q := by
  induction n generalizing Y with
  | zero => exact h.value
  | succ n ih => exact ⟨h.value,near_smooth h.live.smooth,near_smooth h.frozen.smooth,ih h.deriv⟩
theorem Twin.of_jets (hf : ∀ᶠ i in l,ContDiffAt ℝ n (f i) (x i))
    (hq : ∀ᶠ i in l,ContDiffAt ℝ n (q i) (x i)) (h : Indexed.Jets D x x n f q) :
    Twin D n x f q := by
  induction n generalizing Y with
  | zero =>
    exact ⟨Orders.first hf h.value.left (by omega),Orders.first hq h.value.right (by omega),
      Orders.first ((hf.and hq).mono fun _ he => he.1.sub he.2) h.value.diff (by omega)⟩
  | succ n ih =>
    have hr : Twin D n x (derivative f) (derivative q) :=
      ih (hf.mono fun _ ht => ht.fderiv_right (by simp)) (hq.mono fun _ ht => ht.fderiv_right (by simp)) h.2.2.2
    have hd := hr.gap.congr ((difference_deriv h.2.1 h.2.2.1).mono fun _ h => h.symm)
    exact ⟨Orders.first hf h.1.left (fun _ he => Nat.succ_inj.mp he ▸ hr.live),
      Orders.first hq h.1.right (fun _ he => Nat.succ_inj.mp he ▸ hr.frozen),
      Orders.first ((hf.and hq).mono fun _ he => he.1.sub he.2) h.1.diff (fun _ he => Nat.succ_inj.mp he ▸ hd)⟩
theorem Twin.of_gap (ha : 0 ≤ D.a) (hf : Orders l D.U 0 n x f) (he : Orders l D.U D.a n x (f-q)) :
    Twin D n x f q := by
  have hg : Orders l D.U 0 n x (f-q) := ⟨he.smooth,fun k hk => (he.bound k hk).weaken ha⟩
  refine ⟨hf,(hf.add D.large (hg.linear D.large (-ContinuousLinearMap.id ℝ Y))).congr ?_,he⟩
  exact .of_forall fun i => .of_forall fun w => by simp
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseTwin
section -- module Hilbert16.Flags.TwinOperations
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}
open Reexpansion (compose)
variable {r : ι → Y → E}
theorem Twin.comp (hg : Twin D n (read f x) g r) (hf : Twin D n x f q)
    (he : read q x = read f x) : Twin D n x (compose g f) (compose r q) := by
  apply Twin.of_jets
  · filter_upwards [hg.live.smooth,hf.live.smooth] with i hi hk
    exact hi.comp (x i) hk
  · have h := hg.frozen.smooth
    rw [← he] at h
    filter_upwards [h,hf.frozen.smooth] with i hi hk
    exact hi.comp (x i) hk
  exact (show Indexed.Jets D (read f x) (read q x) n g r by rw [he]; exact hg.jets).comp hf.jets
theorem Twin.implicit [CompleteSpace Y] {K L : ι → X × Y → Y}
    (hs : Indexed.Solved D x K f) (ht : Indexed.Solved D x L q)
    (he : read q x = read f x) (h₀ : Rate l D.U 0 (read f x))
    (hf : ∀ᶠ i in l,ContDiffAt ℝ ↑(n+1) (f i) (x i))
    (hq : ∀ᶠ i in l,ContDiffAt ℝ ↑(n+1) (q i) (x i))
    (hK : Twin D (n+1) (read (Reexpansion.graph f) x) K L) :
    Twin D (n+1) x f q := by
  have hy : read (Reexpansion.graph q) x = read (Reexpansion.graph f) x :=
    funext fun i => congrArg (Prod.mk (x i)) (congrFun he i)
  apply Twin.of_jets hf hq (Indexed.Jets.implicit hs ht ?_ ?_)
  · rw [he]
    exact ⟨h₀,h₀,Rate.zero (.of_forall fun _ => sub_self _)⟩
  rw [hy]
  exact hK.deriv.jets
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.TwinOperations
section -- module Hilbert16.Flags.MaskSize
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}
variable (M : Masks l)
open Reexpansion (compose)
public def size (n : ℕ) (f : ι → X → Y) (x : ι → X) (i : ι) :=
  ∑ k ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ k (f i) (x i)‖
theorem maskSize_nonneg (n : ℕ) (f : ι → X → Y) (x : ι → X) (i : ι) : 0 ≤ size n f x i :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem Orders.total (h : Orders l U a n x f) (hv : Tendsto U l atTop) :
    Rate l U a (size n f x) := by
  have ht (s : Finset ℕ) (hs : s ⊆ Finset.range (n+1)) :
      Rate l U a (fun i => ∑ k ∈ s,‖iteratedFDeriv ℝ k (f i) (x i)‖) := by
    induction s using Finset.induction_on with
    | empty => exact Rate.zero (.of_forall fun _ => Finset.sum_empty)
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      apply Rate.add _ (ih (fun j hj => hs (Finset.mem_insert_of_mem hj))) hv
      apply (h.bound k (Nat.le_of_lt_succ (Finset.mem_range.mp (hs (Finset.mem_insert_self ..))))).of_le
      exact .of_forall fun _ => by simp
  exact ht _ fun _ hi => hi
theorem Orders.of_total (hs : ∀ᶠ i in l,ContDiffAt ℝ n (f i) (x i)) (h : Rate l U a (size n f x)) :
    Orders l U a n x f := by
  refine ⟨hs,fun k hk => h.of_le (.of_forall fun i => ?_)⟩
  rw [Real.norm_of_nonneg (maskSize_nonneg n f x i)]
  exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j (f i) (x i)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem Masks.exp_iff : ExpJets l M.V n f x ↔ Orders M.test M.U 0 n (x ∘ Prod.fst) (f ∘ Prod.fst) := by
  constructor
  · exact fun h => ⟨M.fst.eventually h.regular,fun k hk => M.moderate.mpr (h.size k hk)⟩
  exact fun h => ⟨M.projects (P := fun i => ContDiffAt ℝ n (f i) (x i)) h.smooth,
    fun k hk => M.moderate.mp (h.bound k hk)⟩
public def Masks.Pair (n : ℕ) (x : ι → X) (f q : ι → X → Y) :=
  ∃ a > 0,Twin (M.budget a) n (x ∘ Prod.fst) (f ∘ Prod.fst) (q ∘ Prod.fst)
theorem Masks.pair_iff : M.Pair n x f q ↔ ExpJets l M.V n f x ∧
    (∀ᶠ i in l,ContDiffAt ℝ n (q i) (x i)) ∧ ∃ r > 0,∀ᶠ i in l,M.Damped i r (size n (f-q) x i) := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨M.exp_iff.mpr h.live,(M.exp_iff.mpr h.frozen).regular,a/2,half_pos ha,
      M.damped (h.gap.total M.rises) (half_pos ha) (half_lt_self ha)⟩
  rintro ⟨hf,hq,r,hr,he⟩
  have ha := M.rate hr.le (.of_forall (maskSize_nonneg n (f-q) x)) he
  refine ⟨r,hr,Twin.of_gap hr.le (M.exp_iff.mp hf) (Orders.of_total ?_ ha)⟩
  exact M.fst.eventually ((hf.regular.and hq).mono fun _ hh => hh.1.sub hh.2)
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.MaskSize
section -- module Hilbert16.Flags.TwinLocations
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}
open Reexpansion (compose)
variable {y x' y' : ι → X} {r : ι → Y → E}
theorem indexed_shift (h : Indexed.Jets D x y n f q) (hx : x =ᶠ[l] x') (hy : y =ᶠ[l] y') :
    Indexed.Jets D x' y' n f q := by
  induction n generalizing Y with
  | zero => exact h.value.congr (hx.mono fun i he => congrArg (f i) he) (hy.mono fun i he => congrArg (q i) he)
  | succ n ih =>
    refine ⟨h.value.congr (hx.mono fun i he => congrArg (f i) he) (hy.mono fun i he => congrArg (q i) he),
      (h.2.1.and hx).mono fun i hi => ?_,(h.2.2.1.and hy).mono fun i hi => ?_,ih h.2.2.2⟩
    · rw [← hi.2]; exact hi.1
    · rw [← hi.2]; exact hi.1
theorem Twin.follower (hg : Twin D n (read f x) g r) (hf : Twin D n x f q)
    (he : read q x =ᶠ[l] read f x) : Twin D n x (compose g f) (compose r q) := by
  refine Twin.of_jets ?_ ?_ ((indexed_shift hg.jets .rfl he.symm).comp hf.jets)
  · filter_upwards [hg.live.smooth,hf.live.smooth] with i hi hk
    exact hi.comp (x i) hk
  filter_upwards [hg.frozen.smooth,hf.frozen.smooth,he] with i hi hk ht
  rw [← ht] at hi
  exact hi.comp (x i) hk
theorem Twin.allocation {b : ℝ} (h : Twin D n x f q) (hb : b ≤ D.a) :
    Twin {D with a := b} n x f q :=
  ⟨h.live,h.frozen,h.gap.smooth,fun k hk => (h.gap.bound k hk).weaken hb⟩
theorem Twin.linear (h : Twin D n x f q) (L : Y →L[ℝ] E) : Twin D n x (fun i => L ∘ f i) (fun i => L ∘ q i) :=
  Twin.of_jets (h.live.linear D.large L).smooth (h.frozen.linear D.large L).smooth (h.jets.linear L)
theorem Twin.add {b c : ι → X → Y} (h : Twin D n x f q) (ht : Twin D n x b c) : Twin D n x (f+b) (q+c) :=
  Twin.of_jets (h.live.add D.large ht.live).smooth (h.frozen.add D.large ht.frozen).smooth (h.jets.add ht.jets)
theorem Twin.congr {b c : ι → X → Y} (h : Twin D n x f q)
    (hb : Agrees l x f b) (hc : Agrees l x q c) : Twin D n x b c :=
  ⟨h.live.congr hb,h.frozen.congr hc,h.gap.congr ((hb.and hc).mono fun _ he => he.1.sub he.2)⟩
theorem Twin.refl (h : Orders l D.U 0 n x f) : Twin D n x f f := by
  refine ⟨h,h,?_⟩
  rw [sub_self]
  exact Orders.const (.zero (.of_forall fun _ => rfl))
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.TwinLocations
section -- module Hilbert16.Flags.MaskComposition
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}
variable (M : Masks l)
open Reexpansion (compose)
namespace Masks.Pair
variable {M} {r : ι → Y → E}
theorem exp (h : M.Pair n x f q) : ExpJets l M.V n f x := (M.pair_iff.mp h).1
theorem frozen (h : M.Pair n x f q) : ExpJets l M.V n q x := by
  obtain ⟨_,_,h⟩ := h
  exact M.exp_iff.mpr h.frozen
theorem refl (h : ExpJets l M.V n f x) : M.Pair n x f f :=
  ⟨1,zero_lt_one,Twin.refl (M.exp_iff.mp h)⟩
theorem linear (h : M.Pair n x f q) (L : Y →L[ℝ] E) :
    M.Pair n x (fun i => L ∘ f i) (fun i => L ∘ q i) := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,h.linear L⟩
theorem deriv (h : M.Pair (n+1) x f q) : M.Pair n x (derivative f) (derivative q) := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,h.deriv⟩
theorem add {b c : ι → X → Y} (h : M.Pair n x f q) (ht : M.Pair n x b c) :
    M.Pair n x (f+b) (q+c) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨d,hd,ht⟩ := ht
  exact ⟨min a d,lt_min ha hd,(h.allocation (min_le_left a d)).add (ht.allocation (min_le_right a d))⟩
theorem cong {b c : ι → X → Y} (h : M.Pair n x f q) (hb : Agrees l x f b) (hc : Agrees l x q c) :
    M.Pair n x b c := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,h.congr (M.fst.eventually hb) (M.fst.eventually hc)⟩
theorem prod {b c : ι → X → E} (h : M.Pair n x f q) (ht : M.Pair n x b c) :
    M.Pair n x (fun i y => (f i y,b i y)) (fun i y => (q i y,c i y)) := by
  have hh := (h.linear (ContinuousLinearMap.inl ℝ Y E)).add (ht.linear (ContinuousLinearMap.inr ℝ Y E))
  exact hh.cong (.of_forall fun _ => .of_forall fun _ => by simp) (.of_forall fun _ => .of_forall fun _ => by simp)
theorem comp (hg : M.Pair n (read f x) g r) (hf : M.Pair n x f q) (he : read q x =ᶠ[l] read f x) :
    M.Pair n x (compose g f) (compose r q) := by
  obtain ⟨a,ha,hg⟩ := hg
  obtain ⟨d,hd,hf⟩ := hf
  exact ⟨min a d,lt_min ha hd,(hg.allocation (min_le_left a d)).follower (x := x ∘ Prod.fst) (f := f ∘ Prod.fst)
    (hf.allocation (min_le_right a d)) (M.fst.eventually he)⟩
end Masks.Pair
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.MaskComposition
section -- module Hilbert16.Flags.MaskPin
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}
variable (M : Masks l)
open Reexpansion (compose)
public def pin (p : X) (f q : X → Y) (s : X) := q s + (f p - q p)
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ Y] in
@[simp] theorem pin_here (p : X) (f q : X → Y) : pin p f q p = f p := by simp [pin]
theorem Twin.pin (h : Twin D n x f q) (ha : 0 ≤ D.a) :
    Twin D n x f (fun i => pin (x i) (f i) (q i)) := by
  have he : Orders l D.U D.a n x (fun i _ => -(f i (x i) - q i (x i))) := .const h.value.diff.neg
  refine Twin.of_gap ha h.live ((h.gap.add D.large he).congr (.of_forall fun i => .of_forall fun y => ?_))
  change f i y - q i y + -(f i (x i) - q i (x i)) = f i y - (q i y + (f i (x i) - q i (x i)))
  abel
theorem Masks.Pair.pin {M : Masks l} (h : M.Pair n x f q) :
    M.Pair n x f (fun i => pin (x i) (f i) (q i)) := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,h.pin ha.le⟩
public def partialValue (w : X) (f : X → Y) (s : X) := fderiv ℝ f s w
theorem Masks.Pair.hpartial {M : Masks l} (h : M.Pair (n+1) x f q) (w : X) :
    M.Pair n x (partialValue w ∘ f) (partialValue w ∘ q) :=
  h.deriv.linear (ContinuousLinearMap.apply ℝ Y w)
variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
theorem partial_hol {p : X} {H : X → Y} (h : AnalyticAt ℂ H p) (w : X) :
    AnalyticAt ℂ (partialValue w H) p := by
  have hh := ((ContinuousLinearMap.apply ℂ Y w).analyticAt _).comp h.fderiv
  refine hh.congr ?_
  filter_upwards [h.eventually_analyticAt] with y hy
  unfold partialValue
  rw [(hy.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.MaskPin
section -- module Hilbert16.Flags.IndexedStability
noncomputable section
open Function Filter Topology
namespace Hilbert16.Implicit
variable {ι R : Type} {l : Filter ι} {D : Indexed.Budget l}
    [NormedRing R] [CompleteSpace R] {u v : ι → R}
theorem Compared.stability (h : Compared l D.U D.a u v) (ha : 0 < D.a)
    (hu : ∀ᶠ i in l,IsUnit (u i)) (hr : Rate l D.U 0 (Ring.inverse ∘ u)) :
    (∀ᶠ i in l,IsUnit (v i)) ∧ Compared l D.U D.a (Ring.inverse ∘ u) (Ring.inverse ∘ v) := by
  let t := fun i => Ring.inverse (u i) * (u i - v i)
  have ht : Rate l D.U (0+D.a) t := hr.product h.diff (.of_forall fun i => norm_mul_le _ _)
  have he := Real.tendsto_exp_atBot.comp (D.large.const_mul_atTop_of_neg (neg_neg_of_pos (half_pos ha)))
  have hz : Tendsto t l (𝓝 0) := squeeze_zero_norm' (ht (D.a/2) (by linarith)) he
  have hi := (hu.and (hz.norm.eventually_le_const (by simp : ‖(0:R)‖ < 1/2))).mono
    fun i hk => Reexpansion.stable_inverse hk.1 hk.2
  have hv := hi.mono fun _ h => h.1
  refine ⟨hv,h.inverse hu hv hr ?_⟩
  rw [← zero_add (0:ℝ)]
  exact (Rate.const D.large (2:ℝ)).product hr (hi.mono fun i hk => by
    change ‖Ring.inverse (v i)‖ ≤ ‖(2:ℝ)‖ * ‖Ring.inverse (u i)‖
    simpa using hk.2)
end Hilbert16.Implicit
end
end -- module Hilbert16.Flags.IndexedStability
section -- module Hilbert16.Flags.ResponseGerm
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}
open scoped ContDiff
variable [CompleteSpace Y] {K : X × Y → Y} {s : X → Y} {p : X}
theorem regular_near (hk : ContDiffAt ℝ 1 K (p,s p)) (hs : ContDiffAt ℝ 1 s p)
    (hz : ∀ᶠ z in 𝓝 p,K (z,s z) = 0) (he : IsUnit (ds K (p,s p))) :
    ∀ᶠ z in 𝓝 p,RegularAt K s z := by
  have hh : ContinuousAt (Implicit.graph s) p := continuousAt_id.prodMk hs.continuousAt
  have hd : ContinuousAt (ds K) (p,s p) := (hk.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  filter_upwards [hs.eventually (by simp),hh.eventually (hk.eventually (by simp)),
    hh.eventually (hd.eventually (Units.isOpen.eventually_mem he)),eventually_eventually_nhds.mpr hz] with z hs hk hd hz
  exact ⟨hz,hs.differentiableAt one_ne_zero,hk.differentiableAt one_ne_zero,hd⟩
variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y]
    [CompleteSpace X] {b : Y}
theorem holomorphic_root (hK : AnalyticAt ℂ K (p,b)) (h₀ : K (p,b) = 0) (h : IsUnit (ds K (p,b))) :
    ∃ g : X → Y,g p = b ∧ AnalyticAt ℂ g p ∧ (∀ᶠ z in 𝓝 p,RegularAt K g z) := by
  let T := (fderiv ℂ K (p,b)).comp (ContinuousLinearMap.inr ℂ X Y)
  have hr : T.restrictScalars ℝ = ds K (p,b) := by
    rw [ds,(hK.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  have hi : T.IsInvertible := by
    obtain ⟨v,hv⟩ := h
    let e := ContinuousLinearEquiv.ofUnit v
    have heq : (T.restrictScalars ℝ : Y → Y) = e := by rw [hr, ← hv]; rfl
    have hbij : Function.Bijective T := by
      change Function.Bijective (T.restrictScalars ℝ : Y → Y); rw [heq]; exact e.bijective
    let le := LinearEquiv.ofBijective T.toLinearMap hbij
    refine ⟨{ le with
      continuous_toFun := T.continuous
      continuous_invFun := by
        have hsymm : (le.symm : Y → Y) = e.symm := funext fun y => by
          apply hbij.1
          change T (le.symm y) = (T.restrictScalars ℝ) (e.symm y)
          rw [heq, e.apply_symm_apply y]
          exact le.apply_symm_apply y
        change Continuous (le.symm : Y → Y); rw [hsymm]; exact e.continuous_invFun }, rfl⟩
  have hc : ContDiffAt ℂ ω K (p,b) := hK.contDiffAt
  have hn : ω ≠ 0 := by simp
  let g := hc.implicitFunction hn hi
  have h₁ : g p = b := hc.implicitFunction_apply_self hn hi
  have h₂ : AnalyticAt ℂ g p := (hc.contDiffAt_implicitFunction hn hi).analyticAt
  have h₃ : ∀ᶠ z in 𝓝 p,K (z,g z) = 0 := by
    simpa only [h₀] using hc.eventually_apply_implicitFunction hn hi
  exact ⟨g,h₁,h₂,regular_near (h₁.symm ▸ (hK.restrictScalars (𝕜 := ℝ)).contDiffAt)
    (h₂.restrictScalars (𝕜 := ℝ)).contDiffAt h₃ (h₁.symm ▸ h)⟩
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseGerm
section -- module Hilbert16.Flags.ResponseProxy
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}
open Reexpansion (compose)
variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ E]
public def Proxy (D : Budget l) (n : ℕ) (x : ι → X) (f : ι → X → Y) : Prop :=
  ∃ q, read q x = read f x ∧ (∀ᶠ i in l,AnalyticAt ℂ (q i) (x i)) ∧ Twin D n x f q
namespace Proxy
theorem live (h : Proxy D n x f) : Orders l D.U 0 n x f := by
  obtain ⟨_,_,_,h⟩ := h
  exact h.live
theorem of_twin (h : Twin D n x f q) (ha : ∀ᶠ i in l,AnalyticAt ℂ (q i) (x i))
    (he : read q x =ᶠ[l] read f x) : Proxy D n x f := by
  classical
  let t := fun i => if q i (x i) = f i (x i) then q i else f i
  have eqn : q =ᶠ[l] t := he.mono fun i hi => (if_pos hi).symm
  have agree : Agrees l x q t := eqn.mono fun _ h => by rw [h]
  refine ⟨t,funext fun i => ?_,(ha.and eqn).mono fun _ h => h.2 ▸ h.1,
    h.live,h.frozen.congr agree,h.gap.congr (agree.mono fun _ h => EventuallyEq.rfl.sub h)⟩
  change t i (x i) = f i (x i)
  unfold t
  split <;> simp_all only
theorem hol (h : Orders l D.U 0 n x f) (ha : ∀ᶠ i in l,AnalyticAt ℂ (f i) (x i)) :
    Proxy D n x f := by
  refine ⟨f,rfl,ha,h,h,?_⟩
  rw [sub_self]
  exact Orders.const (.zero (.of_forall fun _ => rfl))
theorem comp (hg : Proxy D n (read f x) g) (hf : Proxy D n x f) :
    Proxy D n x (compose g f) := by
  obtain ⟨r,hr,hra,hg⟩ := hg
  obtain ⟨q,hq,hqa,hf⟩ := hf
  refine ⟨compose r q,?_,?_,hg.comp hf hq⟩
  · change read r (read q x) = read g (read f x)
    rw [hq,hr]
  filter_upwards [hra,hqa] with i hi hk
  exact hi.comp_of_eq hk (congrFun hq i)
theorem congr (h : Proxy D n x f) (he : Agrees l x f q) : Proxy D n x q := by
  obtain ⟨r,hr,ha,hv⟩ := h
  refine of_twin ⟨hv.live.congr he,hv.frozen,hv.gap.congr (he.mono fun _ hh => hh.sub .rfl)⟩ ha ?_
  rw [hr]
  exact he.mono fun _ h => h.eq_of_nhds
end Proxy
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseProxy
section -- module Hilbert16.Flags.ResponseRoot
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}
open Reexpansion (compose)
variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ E]
variable [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace X] [CompleteSpace Y]
    {K : ι → X × Y → Y}
theorem Proxy.implicit (ha : 0 < D.a) (hs : Indexed.Solved D x K f)
    (h₀ : Rate l D.U 0 (read f x)) (hf : ∀ᶠ i in l,ContDiffAt ℝ ↑(n+1) (f i) (x i))
    (hK : Proxy D (n+1) (read (Reexpansion.graph f) x) K) : Proxy D (n+1) x f := by
  classical
  let p := read (Reexpansion.graph f) x
  obtain ⟨L,he,han,hL⟩ := hK
  have hc : Compared l D.U D.a (fun i => ds (K i) (p i)) (fun i => ds (L i) (p i)) :=
    (hL.deriv.jets.clmComp (Indexed.Jets.const (ContinuousLinearMap.inr ℝ X Y))).value
  obtain ⟨hu,hi⟩ := hc.stability ha hs.unit hs.loss
  let good := fun i => AnalyticAt ℂ (L i) (p i) ∧ L i (p i) = 0 ∧ IsUnit (ds (L i) (p i))
  have hg : ∀ᶠ i in l, good i := by
    filter_upwards [han,hs.regular,hu] with i hh hr hd
    exact ⟨hh,(congrFun he i).trans (hr.self_of_nhds.eqn.self_of_nhds),hd⟩
  have solvable (i : ι) : ∃ t : X → Y, t (x i) = f i (x i) ∧
      (good i → AnalyticAt ℂ t (x i) ∧ ∀ᶠ z in 𝓝 (x i),RegularAt (L i) t z) := by
    by_cases h : good i
    · obtain ⟨w,hw,hwa,he⟩ := holomorphic_root (p := x i) (b := f i (x i)) h.1 h.2.1 h.2.2
      exact ⟨w,hw,fun _ => ⟨hwa,he⟩⟩
    exact ⟨f i,rfl,fun h' => (h h').elim⟩
  choose t heq ht using solvable
  have ho := hg.mono fun i h => (ht i h).1
  have st : Indexed.Solved D x L t := ⟨hg.mono fun i h => (ht i h).2,by simp only [heq]; exact hi.right⟩
  exact ⟨t,funext heq,ho,Twin.implicit hs st (funext heq) h₀ hf
    (ho.mono fun _ h => h.restrictScalars.contDiffAt) hL⟩
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseRoot
section -- module Hilbert16.Flags.ChosenGerm
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}
open Reexpansion (compose)
variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ E]
variable [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace X] [CompleteSpace Y]
    (K : X × Y → Y) (s : X) (t : Y)
open scoped Classical
public def chosen : X → Y :=
  if h : AnalyticAt ℂ K (s,t) ∧ K (s,t) = 0 ∧ IsUnit (ds K (s,t))
  then (holomorphic_root h.1 h.2.1 h.2.2).choose else fun _ => t
@[simp] theorem chosen_here : chosen K s t s = t := by
  unfold chosen
  split
  · rename_i h
    exact (holomorphic_root h.1 h.2.1 h.2.2).choose_spec.1
  rfl
theorem chosen_hol : AnalyticAt ℂ (chosen K s t) s := by
  unfold chosen
  split
  · rename_i h
    exact (holomorphic_root h.1 h.2.1 h.2.2).choose_spec.2.1
  exact analyticAt_const
theorem chosen_regular (ha : AnalyticAt ℂ K (s,t)) (he : K (s,t) = 0) (hu : IsUnit (ds K (s,t))) :
    ∀ᶠ p in 𝓝 s,RegularAt K (chosen K s t) p := by
  unfold chosen
  split
  · exact (holomorphic_root ha he hu).choose_spec.2.2
  rename_i h
  exact (h ⟨ha,he,hu⟩).elim
variable {K L : ι → X × Y → Y}
public def roots (L : ι → X × Y → Y) (x : ι → X) (f : ι → X → Y) (i : ι) :=
  chosen (L i) (x i) (f i (x i))
theorem Twin.chosen (ha : 0 < D.a) (hs : Indexed.Solved D x K f)
    (h₀ : Rate l D.U 0 (read f x)) (hf : ∀ᶠ i in l,ContDiffAt ℝ ↑(n+1) (f i) (x i))
    (he : ∀ᶠ i in l,AnalyticAt ℂ (L i) (x i,f i (x i)) ∧ L i (x i,f i (x i)) = 0)
    (hL : Twin D (n+1) (read (Reexpansion.graph f) x) K L) :
    Twin D (n+1) x f (roots L x f) := by
  let p := read (Reexpansion.graph f) x
  have hc : Compared l D.U D.a (fun i => ds (K i) (p i)) (fun i => ds (L i) (p i)) :=
    (hL.deriv.jets.clmComp (Indexed.Jets.const (ContinuousLinearMap.inr ℝ X Y))).value
  obtain ⟨hu,hi⟩ := hc.stability ha hs.unit hs.loss
  have ht : Indexed.Solved D x L (roots L x f) := by
    refine ⟨(he.and hu).mono (fun i h => chosen_regular _ _ _ h.1.1 h.1.2 h.2),?_⟩
    simp only [roots,chosen_here]
    exact hi.right
  exact Twin.implicit hs ht (funext fun _ => chosen_here _ _ _) h₀ hf
    (.of_forall fun i => (chosen_hol _ _ _).restrictScalars.contDiffAt) hL
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ChosenGerm
section -- module Hilbert16.Flags.MaskRoot
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}
open Reexpansion (compose)
variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ E]
variable {M : Masks l} [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace X] [CompleteSpace Y]
    {K L : ι → X × Y → Y}
omit [NormedSpace ℂ X] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] in
theorem smooth_root {p : X} {s : X → Y} {F : X × Y → Y}
    (hF : ContDiffAt ℝ ↑(n+1) F (p,s p)) (hu : IsUnit (ds F (p,s p)))
    (hs : ContinuousAt s p) (he : ∀ᶠ z in 𝓝 p,F (z,s z) = 0) :
    ContDiffAt ℝ ↑(n+1) s p ∧ ∀ᶠ z in 𝓝 p,RegularAt F s z := by
  obtain ⟨w,hw⟩ := hu
  have hi : (ds F (p,s p)).IsInvertible := ⟨ContinuousLinearEquiv.ofUnit w,hw⟩
  have hn : (↑(n+1) : WithTop ℕ∞) ≠ 0 := by simp
  have hc := hF.contDiffAt_implicitFunction hn hi
  have hd : ContDiffAt ℝ ↑(n+1) s p := by
    apply hc.congr_of_eventuallyEq
    filter_upwards [(continuousAt_id.prodMk hs).eventually (hF.eventually_apply_eq_iff_implicitFunction hn hi),he] with t hh ht
    exact (hh.mp (ht.trans he.self_of_nhds.symm)).symm
  have hn' : (1:WithTop ℕ∞) ≤ ↑(n+1) := by exact_mod_cast Nat.succ_pos n
  exact ⟨hd,regular_near (hF.of_le hn') (hd.of_le hn') he ⟨w,hw⟩⟩
theorem Masks.Pair.implicit
    (hK : M.Pair (n+1) (read (Reexpansion.graph f) x) K L)
    (hh : ∀ᶠ i in l,AnalyticAt ℂ (L i) (x i,f i (x i)) ∧ L i (x i,f i (x i)) = 0)
    (hz : ∀ᶠ i in l,ContinuousAt (f i) (x i) ∧ ∀ᶠ z in 𝓝 (x i),K i (z,f i z) = 0)
    (hu : ∀ᶠ i in l,IsUnit (ds (K i) (x i,f i (x i))))
    (he : ExpBound l M.V (fun i => Ring.inverse (ds (K i) (x i,f i (x i)))))
    (hv : ExpBound l M.V (read f x)) : M.Pair (n+1) x f (roots L x f) := by
  have ht : ∀ᶠ i in l,ContDiffAt ℝ ↑(n+1) (f i) (x i) ∧ ∀ᶠ z in 𝓝 (x i),RegularAt (K i) (f i) z := by
    filter_upwards [hu,hz,hK.exp.regular] with i hu hz hk
    exact smooth_root (s := f i) hk hu hz.1 hz.2
  obtain ⟨a,ha,hK⟩ := hK
  have hs : Indexed.Solved (M.budget a) (x ∘ Prod.fst) (K ∘ Prod.fst) (f ∘ Prod.fst) :=
    ⟨M.fst.eventually (ht.mono fun _ h => h.2),M.moderate.mpr he⟩
  refine ⟨a,ha,Twin.chosen (L := L ∘ Prod.fst) ha hs (M.moderate.mpr hv)
    (M.fst.eventually (ht.mono fun _ h => h.1)) (M.fst.eventually hh) hK⟩
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.MaskRoot
section -- module Hilbert16.Flags.MaskFormula
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}
open Reexpansion (compose)
variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ E]
namespace Masks
variable {M : Masks l}
public structure Formula (M : Masks l) (x : ι → X) (f q : ι → X → Y) : Prop where
  pair : ∀ n,M.Pair n x f q
  hol : ∀ᶠ i in l,AnalyticAt ℂ (q i) (x i)
  agree : read q x =ᶠ[l] read f x
omit [NormedSpace ℂ X] [NormedSpace ℂ Y] in
theorem Pair.lower {m : ℕ} (h : M.Pair n x f q) (hm : m ≤ n) : M.Pair m x f q := by
  obtain ⟨a,ha,h⟩ := h
  have lower {v : ℝ} {r : ι × ℝ → X → Y} (ht : Orders M.test M.U v n (x ∘ Prod.fst) r) :
      Orders M.test M.U v m (x ∘ Prod.fst) r :=
    ⟨ht.smooth.mono fun _ hv => hv.of_le (by exact_mod_cast hm),fun k hk => ht.bound k (hk.trans hm)⟩
  exact ⟨a,ha,lower h.live,lower h.frozen,lower h.gap⟩
namespace Formula
theorem pure (hg : ∀ n,ExpJets l M.V n f x) (ha : ∀ᶠ i in l,AnalyticAt ℂ (f i) (x i)) :
    M.Formula x f f := ⟨fun n => .refl (hg n),ha,.rfl⟩
theorem comp {r : ι → Y → E} (hg : M.Formula (read f x) g r) (hf : M.Formula x f q) :
    M.Formula x (compose g f) (compose r q) := by
  refine ⟨fun n => (hg.pair n).comp (hf.pair n) hf.agree,?_,?_⟩
  · filter_upwards [hg.hol,hf.hol,hf.agree] with i hg hf he
    exact hg.comp_of_eq hf he
  filter_upwards [hf.agree,hg.agree] with i hf hg
  exact (congrArg (r i) hf).trans hg
theorem prod {b c : ι → X → E} (h : M.Formula x f q) (ht : M.Formula x b c) :
    M.Formula x (fun i y => (f i y,b i y)) (fun i y => (q i y,c i y)) :=
  ⟨fun n => (h.pair n).prod (ht.pair n),(h.hol.and ht.hol).mono fun _ h => h.1.prod h.2,
    (h.agree.and ht.agree).mono fun _ h => Prod.ext h.1 h.2⟩
theorem congr {b c : ι → X → Y} (h : M.Formula x f q) (hb : Agrees l x f b) (hc : Agrees l x q c) :
    M.Formula x b c := by
  refine ⟨fun n => (h.pair n).cong hb hc,(h.hol.and hc).mono fun _ h => h.1.congr h.2,?_⟩
  filter_upwards [h.agree,hb,hc] with i ha hb hc
  exact (hc.eq_of_nhds.symm.trans ha).trans hb.eq_of_nhds
variable [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
theorem dir (h : M.Formula x f q) (w : X) :
    M.Formula x (partialValue w ∘ f) (fun i => pin (x i) (partialValue w (f i)) (partialValue w (q i))) :=
  ⟨fun n => ((h.pair (n+1)).hpartial w).pin,h.hol.mono fun _ ha => (partial_hol ha w).add analyticAt_const,
    .of_forall fun _ => pin_here ..⟩
theorem implicit [CompleteSpace X] {K L : ι → X × Y → Y}
    (hK : M.Formula (read (Reexpansion.graph f) x) K L)
    (hz : ∀ᶠ i in l,ContinuousAt (f i) (x i) ∧ ∀ᶠ z in 𝓝 (x i),K i (z,f i z) = 0)
    (hu : ∀ᶠ i in l,IsUnit (ds (K i) (x i,f i (x i))))
    (he : ExpBound l M.V (fun i => Ring.inverse (ds (K i) (x i,f i (x i)))))
    (hv : ExpBound l M.V (read f x)) : M.Formula x f (roots L x f) := by
  have hh : ∀ᶠ i in l,AnalyticAt ℂ (L i) (x i,f i (x i)) ∧ L i (x i,f i (x i)) = 0 := by
    filter_upwards [hK.hol,hK.agree,hz] with i ha he hz
    exact ⟨ha,he.trans hz.2.self_of_nhds⟩
  exact ⟨fun n => ((hK.pair (n+1)).implicit hh hz hu he hv).lower (Nat.le_succ n),
    .of_forall fun _ => chosen_hol ..,.of_forall fun _ => chosen_here ..⟩
end Formula
end Masks
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.MaskFormula
section -- module Hilbert16.Flags.MaskPosition
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}
open Reexpansion (compose)
variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ E]
variable {x' : ι → X} {M : Masks l}
omit [NormedSpace ℂ X] [NormedSpace ℂ Y] in
theorem Orders.shift (h : Orders l U a n x f) (he : x =ᶠ[l] x') : Orders l U a n x' f := by
  refine ⟨?_,fun k hk => (h.bound k hk).congr (he.mono fun i hi => congrArg (iteratedFDeriv ℝ k (f i)) hi)⟩
  filter_upwards [he,h.smooth] with i he hi
  rw [← he]; exact hi
omit [NormedSpace ℂ X] [NormedSpace ℂ Y] in
theorem Masks.Pair.shift (h : M.Pair n x f q) (he : x =ᶠ[l] x') : M.Pair n x' f q := by
  obtain ⟨a,ha,h⟩ := h
  have ht : (x ∘ Prod.fst) =ᶠ[M.test] (x' ∘ Prod.fst) := M.fst.eventually he
  exact ⟨a,ha,h.live.shift ht,h.frozen.shift ht,h.gap.shift ht⟩
theorem Masks.Formula.shift (h : M.Formula x f q) (he : x =ᶠ[l] x') : M.Formula x' f q := by
  refine ⟨fun n => (h.pair n).shift he,?_,?_⟩
  · filter_upwards [he,h.hol] with i he hi
    rw [← he]; exact hi
  filter_upwards [he,h.agree] with i he hi
  change q i (x' i) = f i (x' i)
  rw [← he]; exact hi
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.MaskPosition
section -- module Hilbert16.Flags.MaskWeights
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι : Type} {l : Filter ι}
open Layout Transfer
open scoped Classical
variable {α Y : Type} {m : Filter α} {f : Frame α} {n N : ℕ}
    (L : Layout f m n) (i : Fin (n+1)) (z : ι → Point n Y) (t : ι → ℂ)
public def allowed (j : Fin (n+1)) (s : Option (Fin (n+1))) : Prop :=
  L.dep j ∧ i < j ∧ L.child j ≤ i ∧ ∀ k ∈ s,k ≤ i
public def weights (p : Point n Y) : Finset ℝ :=
  ((Finset.univ : Finset (Fin (n+1) × Option (Fin (n+1)))).filter
    (fun a => allowed L i a.1 a.2)).image (fun a => compensated a.1 a.2 p)
theorem weight_iff (d : ℝ) (p : Point n Y) : d ∈ weights L i p ↔
    ∃ j s,allowed L i j s ∧ compensated j s p = d := by
  rw [weights,Finset.mem_image]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Prod.exists]
public abbrev cost (a : ι) := 1+((z a).1 i).re+costHeight i (t a)
public structure Site (l : Filter ι) : Prop where
  large : Tendsto (cost i z t) l atTop
  cover : ∀ C,∀ᶠ a in l,L.Compensation i (z a) 1 (jetPrice i (z a) (t a) C)
variable {L i z t} (H : Site L i z t l)
include H
public def Site.masks : Masks l where
  V := cost i z t
  large := H.large
  weights := weights L i ∘ z
  cheap C := by
    filter_upwards [H.cover C] with a ha d hd
    obtain ⟨j,s,⟨hj,ho,hl,hs⟩,rfl⟩ := (weight_iff L i d (z a)).mp hd
    simpa only [one_mul,jetPrice_mul ha.nonneg] using (ha.dominates j s hj ho hl hs).2
theorem Site.damped (a : ι) (b v : ℝ) :
    H.masks.Damped a b v ↔ L.JetDamped i (z a) b v := by
  constructor
  · rintro (rfl|⟨d,hd,h⟩)
    · exact .zero
    obtain ⟨j,s,⟨hj,ho,hl,hs⟩,rfl⟩ := (weight_iff L i d (z a)).mp hd
    exact .cutoff j s hj ho hl hs h
  intro h
  cases h with
  | zero => exact .inl rfl
  | cutoff j s hj ho hl hs hb =>
    exact .inr ⟨_,(weight_iff L i _ (z a)).mpr ⟨j,s,⟨hj,ho,hl,hs⟩,rfl⟩,hb⟩
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.MaskWeights
section -- module Hilbert16.Flags.MaskRows
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι : Type} {l : Filter ι}
open Layout Transfer
open scoped Classical
variable {α Y : Type} {m : Filter α} {f : Frame α} {n N : ℕ}
    (L : Layout f m n) (i : Fin (n+1)) (z : ι → Point n Y) (t : ι → ℂ)
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
    {bg : Fin (n+1) → Y → ℂ} {F : Point n Y → ℂ} {S : RowFormula n Y}
public def samples (bg : Fin (n+1) → Y → ℂ) (F : Point n Y → ℂ) (S : RowFormula n Y) (l : Filter ι) :=
  ∀ N,∃ r > 0,∃ C,∀ᶠ a in l,L.FrozenAt bg i F S N r (jetPrice i (z a) (t a) C) (z a)
public def reads (bg : Fin (n+1) → Y → ℂ) (F : Point n Y → ℂ) (S : RowFormula n Y) (l : Filter ι) :=
  ∀ᶠ a in l,∀ᶠ w in 𝓝 (lowerPoint i (z a)),∀ v,L.Balanced bg v → lowerPoint i v = w → F v = S.live w
variable {L i z t} (H : Site L i z t l)
include H
theorem Site.formula (h : samples L i z t bg F S l) : H.masks.Formula ((lowerPoint i ∘ z)) ((fun _ => S.live)) ((S.frozen ∘ z)) := by
  obtain ⟨r,hr,C,h₀⟩ := h 0
  refine ⟨fun n => ?_,h₀.mono (fun _ h => h.hol),h₀.mono (fun _ h => h.agrees.symm)⟩
  obtain ⟨r,hr,C,hf⟩ := h n
  have hv : Rate H.masks.test H.masks.U 0 ((size n ((fun _ => S.live)) ((lowerPoint i ∘ z))) ∘ Prod.fst) := by
    apply H.masks.moderate.mpr
    refine ⟨C,?_⟩
    filter_upwards [hf,H.cover C] with a ha hc
    rw [Real.norm_of_nonneg (maskSize_nonneg ..)]
    have hd := ha.growth
    rw [jetPrice_mul hc.nonneg] at hd
    exact hd
  refine H.masks.pair_iff.mpr ⟨H.masks.exp_iff.mpr (Orders.of_total ?_ hv),
    hf.mono (fun _ h => h.hol.restrictScalars.contDiffAt),r,hr,hf.mono (fun _ h => (H.damped ..).mpr h.error)⟩
  exact H.masks.fst.eventually (hf.mono fun _ h => h.smooth)
omit [IsScalarTower ℝ ℂ Y] in
theorem Site.restore (hv : H.masks.Formula ((lowerPoint i ∘ z)) ((fun _ => S.live)) ((S.frozen ∘ z))) (he : reads L i z bg F S l) :
    samples L i z t bg F S l := by
  intro N
  obtain ⟨h,_,r,hr,hg⟩ := H.masks.pair_iff.mp (hv.pair N)
  have ht := (H.masks.exp_iff.mp h).total H.masks.rises
  obtain ⟨C,hC⟩ := (H.masks.moderate (v := size N ((fun _ => S.live)) ((lowerPoint i ∘ z)))).mp ht
  refine ⟨r,hr,C,?_⟩
  filter_upwards [he,h.regular,hv.hol,hv.agree,hC,H.cover C,hg] with a he ha ht hv hc hb hg
  refine ⟨he,ha,ht,hv.symm,?_,(H.damped ..).mp hg⟩
  rw [jetPrice_mul hb.nonneg]
  exact (le_abs_self _).trans hc
theorem Site.equivalent : samples L i z t bg F S l ↔ H.masks.Formula ((lowerPoint i ∘ z)) ((fun _ => S.live)) ((S.frozen ∘ z)) ∧ reads L i z bg F S l := by
  constructor
  · intro h
    obtain ⟨_,_,_,h₀⟩ := h 0
    exact ⟨H.formula h,h₀.mono fun _ h => h.reads⟩
  exact fun h => H.restore h.1 h.2
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.MaskRows
section -- module Hilbert16.Flags.DiscGradient
noncomputable section
open Function Filter Set Topology Complex Metric MeasureTheory
namespace Hilbert16.Flags.DiscEstimate
open CauchyGreen Maximum
variable {Ω D : Set ℂ} {n : ℕ} {F : ℂ → ℂ} {δ : ℝ}
private lemma correction_jet {b w K : ℝ} {χ : ℂ → ℝ} (hw : 0 ≤ w) (hK : 0 ≤ K)
    (ho : IsOpen Ω) (hd : IsOpen D) (hD : D ⊆ Ω) (hΩ : ∀ z ∈ Ω, b < z.re ∧ |z.im| < w / 2)
    (hf : ContDiffOn ℝ (n + 1) F Ω) (hχ : ContDiff ℝ n χ)
    (hs : tsupport χ ⊆ Ω) (hone : ∀ z ∈ D, χ z = 1)
    (hb : ∀ z ∈ Ω, ∃ A B : ℝ, A * B ≤ K * Real.exp (-z.re) ∧
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i χ z‖ ≤ A) ∧ (∀ i ≤ n, ‖iteratedFDeriv ℝ i (dbar F) z‖ ≤ B))
    (hδ : (2 + w / Real.pi) * (2 ^ n * K) * Real.exp (-b) ≤ δ) :
    DifferentiableOn ℂ (proxy χ F) D ∧ ContDiff ℝ n (Hilbert16.CauchyGreen.correction (density χ F)) ∧
      ∀ j ≤ n,∀ z,‖iteratedFDeriv ℝ j (Hilbert16.CauchyGreen.correction (density χ F)) z‖ ≤ δ := by
  have h₁ : ContDiffOn ℝ 1 F Ω := hf.of_le (le_add_of_nonneg_left (by positivity))
  have hdF : ContDiffOn ℝ n (dbar F) Ω := fun z hz =>
    (dbar_contDiffAt (hf.contDiffAt (ho.mem_nhds hz))).contDiffWithinAt
  have ha := density_contDiff ho hf hχ hs
  have hM : 0 ≤ 2 ^ n * K := by positivity
  have hbound (j : ℕ) (hj : j ≤ n) (z : ℂ) :
      ‖iteratedFDeriv ℝ j (density χ F) z‖ ≤ (2 ^ n * K) * Hilbert16.Maximum.envelope b w z := by
    by_cases hz : z ∈ Ω
    · obtain ⟨A, B, hAB, hA, hB⟩ := hb z hz
      rw [envelope_eq (hΩ z hz).1 (hΩ z hz).2]
      calc
        _ ≤ 2 ^ j * A * B := jet_smul_real ho hz hχ.contDiffOn hdF hj
          (fun i hi => hA i (hi.trans hj)) (fun i hi => hB i (hi.trans hj))
        _ ≤ 2 ^ j * (K * Real.exp (-z.re)) := by rw [mul_assoc]; gcongr
        _ ≤ _ := by rw [mul_assoc]; gcongr; norm_num
    have hh : iteratedFDeriv ℝ j (density χ F) z = 0 := by
      by_contra hn
      exact hz (hs (tsupport_smul_subset_left χ (dbar F) (support_iteratedFDeriv_subset j hn)))
    rw [hh, norm_zero]
    exact mul_nonneg hM (envelope_nonneg _ _ _)
  have h₀ : ∀ z, ‖density χ F z‖ ≤ (2 ^ n * K) * Hilbert16.Maximum.envelope b w z := by
    simpa only [norm_iteratedFDeriv_zero] using hbound 0 (Nat.zero_le _)
  have hi := ((integrable_envelope b w).const_mul _).mono' ha.continuous.aestronglyMeasurable
    (.of_forall h₀)
  have hsup (z : ℂ) : ‖density χ F z‖ ≤ (2 ^ n * K) * Real.exp (-b) :=
    (h₀ _).trans (mul_le_mul_of_nonneg_left (envelope_le _ _ _).1 hM)
  have hhol : DifferentiableOn ℂ (proxy χ F) D := by
    unfold proxy
    simp_rw [Hilbert16.CauchyGreen.correction_eq]
    apply corrected_differentiableOn hd (h₁.mono hD) hi hsup
    intro z hz
    rw [density, hone z hz, one_smul]
  obtain ⟨hc, hh⟩ := correction_derivatives (M := fun _ => 2 ^ n * K) n hw (fun _ _ => hM) ha hbound
  exact ⟨hhol,hc,fun i hi z => ((hh i hi).1 z).trans hδ⟩
theorem gradient_disc : ∃ C > (0:ℝ),∀ {F : ℂ → ℂ} {M E : ℝ},
    (∀ w,‖w‖ < 2 → ContDiffAt ℝ 2 F w ∧ ‖F w‖ ≤ M ∧ jetNorm (dbar F) w ≤ E) →
    ‖fderiv ℝ F 0‖ ≤ M + C*E := by
  let b : ContDiffBump (0:ℂ) := ⟨5/4,3/2,by norm_num,by norm_num⟩
  let Ω := ball (0:ℂ) 2
  let D := ball (0:ℂ) (5/4)
  have hd : D ⊆ Ω := ball_subset_ball (by norm_num)
  have hs : tsupport b ⊆ Ω := by
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (by norm_num [b])
  have hχ : ContDiff ℝ 1 (b : ℂ → ℝ) := b.contDiff
  obtain ⟨m,hm⟩ := (isCompact_closedBall (0:ℂ) 2).exists_bound_of_continuousOn
    (hχ.continuous_fderiv one_ne_zero).continuousOn
  let A := max 1 m
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C := (2+4/Real.pi)*2*A*Real.exp 2*Real.exp 2
  have hc : 0 < C := by unfold C; positivity
  refine ⟨2*C,by positivity,?_⟩
  intro F M E h
  have he : 0 ≤ E := (jetNorm_nonneg _ _).trans (h 0 (by simp)).2.2
  have hh : ∀ z ∈ Ω,‖z‖ < 2 := fun _ hz => mem_ball_zero_iff.mp hz
  have hb : ∀ z ∈ Ω, -2 < z.re ∧ |z.im| < 4/2 := fun z hz =>
    ⟨(abs_lt.mp ((abs_re_le_norm _).trans_lt (hh z hz))).1,
      ((abs_im_le_norm _).trans_lt (hh z hz)).trans_eq (by norm_num)⟩
  have hF : ContDiffOn ℝ 2 F Ω := fun z hz => (h z (hh z hz)).1.contDiffWithinAt
  let K := A*E*Real.exp 2
  have hK : 0 ≤ K := by unfold K; positivity
  have hCE : (2+4/Real.pi)*(2^1*K)*Real.exp (-(-2)) ≤ C*E := by
    rw [neg_neg]; unfold K C; exact le_of_eq (by ring)
  obtain ⟨hg,ha,ha'⟩ := correction_jet (n:=1) (w:=4) (b:= -2) (by norm_num) hK
    isOpen_ball isOpen_ball hd hb hF hχ hs (fun z hz => b.one_of_mem_closedBall (ball_subset_closedBall hz))
    (fun z hz => by
      refine ⟨A,E,?_,?_,fun j hj => (iterated_le_jetNorm _ _ _ hj).trans (h z (hh z hz)).2.2⟩
      · rw [show K*Real.exp (-z.re) = A*E*Real.exp (2-z.re) by rw [sub_eq_add_neg,Real.exp_add];unfold K;ring]
        refine le_mul_of_one_le_right (mul_nonneg hA.le he) (Real.one_le_exp_iff.mpr ?_)
        exact sub_nonneg.mpr ((re_le_norm z).trans (hh z hz).le)
      · intro j hj
        interval_cases j
        · rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg b.nonneg]
          exact b.le_one.trans (le_max_left _ _)
        rw [norm_iteratedFDeriv_one]
        exact (hm z (ball_subset_closedBall hz)).trans (le_max_right _ _)) hCE
  let g := proxy b F
  let e := Hilbert16.CauchyGreen.correction (density b F)
  have h₁ (z : ℂ) (hz : z ∈ closedBall 0 1) : DifferentiableAt ℂ g z ∧ ‖g z‖ ≤ M+C*E := by
    have hw : z ∈ D := closedBall_subset_ball (by norm_num) hz
    have h₀ : ‖e z‖ ≤ C*E := by simpa only [norm_iteratedFDeriv_zero] using ha' 0 (by norm_num) z
    exact ⟨hg.differentiableAt (isOpen_ball.mem_nhds hw),
      (norm_sub_le _ _).trans (add_le_add (h z (hh _ (hd hw))).2.1 h₀)⟩
  have h₂ := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1)
    ⟨fun x hx => (h₁ x (ball_subset_closedBall hx)).1.differentiableWithinAt,
     fun x hx => (h₁ x (closure_ball_subset_closedBall hx)).1.continuousAt.continuousWithinAt⟩
    (fun x hx => (h₁ x (sphere_subset_closedBall hx)).2)
  have h₃ := (h₁ 0 (mem_closedBall_self zero_le_one)).1
  have h₄ : ‖fderiv ℝ g 0‖ ≤ M+C*E := by
    rw [h₃.fderiv_restrictScalars ℝ,ContinuousLinearMap.norm_restrictScalars,← norm_deriv_eq_norm_fderiv]
    simpa using h₂
  have h₅ : ‖fderiv ℝ e 0‖ ≤ C*E := by simpa only [norm_iteratedFDeriv_one] using ha' 1 le_rfl 0
  rw [show F = g+e by ext z; simp [g,e,proxy],fderiv_add (h₃.restrictScalars ℝ) (ha.differentiable one_ne_zero 0)]
  exact (norm_add_le _ _).trans ((add_le_add h₄ h₅).trans_eq (by ring))
end Hilbert16.Flags.DiscEstimate
end
end -- module Hilbert16.Flags.DiscGradient
section -- module Hilbert16.Flags.ScaledGradient
noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.DiscEstimate
open CauchyGreen
variable {F : ℂ → ℂ} {z w : ℂ} {r : ℝ}
public def translate (z : ℂ) (r : ℝ) (w : ℂ) := z + r • w
lemma translate_deriv (h : DifferentiableAt ℝ F (translate z r w)) :
    fderiv ℝ (F ∘ translate z r) w = r • fderiv ℝ F (translate z r w) := by
  have h₁ : HasFDerivAt (translate z r) (r • ContinuousLinearMap.id ℝ ℂ) w :=
    ((hasFDerivAt_id w).const_smul r).const_add z
  rw [(h.hasFDerivAt.comp w h₁).fderiv]
  ext u; exact map_smul (fderiv ℝ F (translate z r w)) r u
lemma translate_dbar (h : DifferentiableAt ℝ F (translate z r w)) :
    dbar (F ∘ translate z r) w = r • dbar F (translate z r w) := by
  simp only [dbar,translate_deriv h,smul_apply,real_smul]
  ring
lemma translate_jet (h : ContDiffAt ℝ 2 F (translate z r w)) (hr : r ∈ Icc 0 1) :
    jetNorm (dbar (F ∘ translate z r)) w ≤ r * jetNorm (dbar F) (translate z r w) := by
  have hc : ContDiffAt ℝ 2 (translate z r) w := by unfold translate;fun_prop
  have hd := (dbar_contDiffAt (n:=1) h).differentiableAt one_ne_zero
  have he : dbar (F ∘ translate z r) =ᶠ[𝓝 w] r • (dbar F ∘ translate z r) :=
    (hc.continuousAt.eventually (h.eventually (by norm_num))).mono
      fun _ hh => translate_dbar (hh.differentiableAt (by norm_num))
  rw [jetNorm_congr he,jetNorm,fderiv_const_smul (hd.comp w (hc.differentiableAt (by norm_num))),
    translate_deriv hd,Pi.smul_apply,comp_apply,norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg hr.1,
    jetNorm,mul_add]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hr.2) hr.1) _
public def gradient (c : ℂ) := c • ContinuousLinearMap.id ℝ ℂ
theorem gradient_small_disc : ∃ C > (0:ℝ),∀ {F : ℂ → ℂ} {r M E : ℝ} {c z : ℂ},
    r ∈ Ioc 0 1 → ‖z‖ ≤ r →
    (∀ w,‖w‖ ≤ 3*r → ContDiffAt ℝ 2 F w ∧ ‖F w-F 0-w*c‖ ≤ r*M ∧ jetNorm (dbar F) w ≤ E) →
    ‖fderiv ℝ F z - gradient c‖ ≤ M + C*E := by
  obtain ⟨C,hC,hg⟩ := gradient_disc
  refine ⟨C,hC,?_⟩
  intro F r M E c z hr hz h
  let g := fun w : ℂ => F w-F 0-w*c
  let S := translate z r
  have hh (w : ℂ) (hw : ‖w‖ ≤ 3*r) :
      ContDiffAt ℝ 2 g w ∧ ‖g w‖ ≤ r*M ∧ jetNorm (dbar g) w ≤ E := by
    obtain ⟨h₁,h₂,h₃⟩ := h w hw
    have ha : AnalyticAt ℂ (fun w : ℂ => -F 0-w*c) w := by fun_prop
    have he : g = fun w => F w + (-F 0-w*c) := by ext t;unfold g;ring
    have hc : ContDiffAt ℝ 2 g w := by unfold g;fun_prop
    refine ⟨hc,h₂,?_⟩
    rw [he]
    refine (dbar_jet_add h₁ (ha.restrictScalars.contDiffAt)).trans ?_
    rwa [dbar_jet_zero ha,add_zero]
  have ha : ‖fderiv ℝ (g ∘ S) 0‖ ≤ r*M+C*(r*E) := by
    refine hg fun w hw => ?_
    have h₁ : ‖S w‖ ≤ 3*r := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_of_nonneg hr.1.le]
      nlinarith only [hz,mul_le_mul_of_nonneg_left hw.le hr.1.le]
    obtain ⟨h₁,h₂,h₃⟩ := hh _ h₁
    have hs : ContDiffAt ℝ 2 S w := by unfold S translate;fun_prop
    exact ⟨h₁.comp w hs,h₂,(translate_jet h₁ ⟨hr.1.le,hr.2⟩).trans (mul_le_mul_of_nonneg_left h₃ hr.1.le)⟩
  have hu : ‖z‖ ≤ 3*r := hz.trans (by linarith [hr.1])
  have hv : translate z r 0 = z := by simp [translate]
  have hd : DifferentiableAt ℝ g (translate z r 0) := hv.symm ▸ (hh z hu).1.differentiableAt (by norm_num)
  have hp : HasFDerivAt (fun w : ℂ => w*c) (gradient c) z := by
    have he : (fun w : ℂ => w*c) = gradient c := by ext t;exact mul_comm _ _
    rw [he];exact (gradient c).hasFDerivAt
  have he : fderiv ℝ g z = fderiv ℝ F z - gradient c :=
    ((((h z hu).1.differentiableAt (by norm_num)).hasFDerivAt.sub_const (F 0)).sub hp).fderiv
  rw [show S = translate z r from rfl,translate_deriv hd,hv,he,norm_smul,Real.norm_of_nonneg hr.1.le] at ha
  exact le_of_mul_le_mul_left (ha.trans_eq (by ring)) hr.1
end Hilbert16.Flags.DiscEstimate
end
end -- module Hilbert16.Flags.ScaledGradient
section -- module Hilbert16.Flags.SmoothTrials
noncomputable section
open Function Filter Set Topology Complex Metric Asymptotics
open scoped NNReal
namespace Hilbert16.Flags.discs
open DiscEstimate CauchyGreen
variable {β : Type} {m : Filter β} {r : β → ℝ} {F : β → ℂ → ℂ} {c : ℂ}
public structure Secant (m : Filter β) (r : β → ℝ) (F : β → ℂ → ℂ) (c : ℂ) : Prop where
  width : ∀ᶠ x in m,r x ∈ Ioc 0 1
  regular : ∀ᶠ p in discs m (fun x => 3*r x),ContDiffAt ℝ 2 (F p.1) p.2
  defect : Tendsto (fun p => jetNorm (dbar (F p.1)) p.2) (discs m (fun x => 3*r x)) (𝓝 0)
  small : (fun p => F p.1 p.2 - F p.1 0 - p.2*c) =o[discs m (fun x => 3*r x)] (r ∘ Prod.fst)
variable (h : Secant m r F c)
include h
theorem Secant.gradient :
    Tendsto (fun p => fderiv ℝ (F p.1) p.2) (discs m r) (𝓝 (DiscEstimate.gradient c)) := by
  obtain ⟨C,hC,h₁⟩ := gradient_small_disc
  refine Metric.tendsto_nhds.mpr fun ε he => every.mpr ?_
  have hv := h.defect.eventually_le_const (div_pos (by positivity : 0 < ε/3) hC)
  filter_upwards [h.width,every.mp (h.regular.and (hv.and (h.small.bound (by positivity : 0 < ε/3))))] with x hr hx
  intro z hz
  rw [dist_eq_norm]
  refine (h₁ (M:=ε/3) (E:=ε/3/C) hr hz ?_).trans_lt ?_
  · intro w hw
    obtain ⟨h₁,h₂,h₃⟩ := hx w hw
    exact ⟨h₁,by simpa [Real.norm_of_nonneg hr.1.le,mul_comm] using h₃,h₂⟩
  rw [mul_div_cancel₀ _ hC.ne'];linarith
theorem Secant.trial (hc : c ≠ 0) :
    ∀ᶠ x in m,Implicit.Trial (F x) (DiscEstimate.gradient c⁻¹) (1/2) (closedBall 0 (r x)) := by
  let A := DiscEstimate.gradient c⁻¹
  have he : Continuous (fun f : ℂ →L[ℝ] ℂ => ‖ContinuousLinearMap.id ℝ ℂ - A.comp f‖) := by fun_prop
  have hi : Injective A := fun _ _ h => mul_left_cancel₀ (inv_ne_zero hc) h
  have h₁ : A.comp (DiscEstimate.gradient c) = ContinuousLinearMap.id ℝ ℂ := by
    ext z; change c⁻¹*(c*z) = z;rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  have ht := he.continuousAt.tendsto.comp h.gradient
  simp only [h₁,sub_self,norm_zero] at ht
  filter_upwards [h.width,every.mp h.regular,every.mp (ht.eventually_le_const (by norm_num : (0:ℝ)<1/2))]
    with x hr ha hd
  exact ⟨by norm_num,hi,convex_closedBall _ _,fun z hz => (ha z
    ((mem_closedBall_zero_iff.mp hz).trans (by linarith [hr.1]))).differentiableAt (by norm_num),
      fun z hz => hd _ (mem_closedBall_zero_iff.mp hz)⟩
theorem Secant.solve (hc : c ≠ 0) (hs : (fun x => F x 0) =o[m] r) :
    (fun x => nearestZero (F x)) =o[m] r ∧
      ∀ᶠ x in m,‖nearestZero (F x)‖ < r x ∧ F x (nearestZero (F x)) = 0 ∧
        ∀ z,‖z‖ ≤ r x → F x z = 0 → z = nearestZero (F x) := by
  let A := DiscEstimate.gradient c⁻¹
  have hv {ε : ℝ} (he : 0 < ε) : ∀ᶠ x in m,2*‖A (F x 0)‖ ≤ ε*‖r x‖ := by
    filter_upwards [(hs.const_mul_left (2*c⁻¹)).bound he] with x hx
    rw [mul_assoc,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at hx
    exact hx
  have hd : ∀ᶠ x in m,‖nearestZero (F x)‖ ≤ 2*‖A (F x 0)‖ ∧
      ‖nearestZero (F x)‖ < r x ∧ F x (nearestZero (F x)) = 0 ∧
        ∀ z,‖z‖ ≤ r x → F x z = 0 → z = nearestZero (F x) := by
    filter_upwards [h.trial hc,h.width,hv (by norm_num : (0:ℝ)<1/2)] with x ht hr hv
    rw [Real.norm_of_nonneg hr.1.le] at hv
    have hp : 2*‖A (F x 0)‖ < r x := by linarith [hr.1]
    have he : ‖A (F x 0)‖ ≤ (1-((1/2:ℝ≥0):ℝ))*(2*‖A (F x 0)‖) := by
      change _ ≤ (1-1/2)*_;linarith
    obtain ⟨t,h,h₀,hu⟩ := ht.solve (by positivity) (closedBall_subset_closedBall hp.le) he
    have h₁ : ‖t‖ ≤ 2*‖A (F x 0)‖ := mem_closedBall_zero_iff.mp h
    have h₂ : ∀ z,‖z‖ ≤ r x → F x z = 0 → z = t := fun z hz => hu z (mem_closedBall_zero_iff.mpr hz)
    rw [nearestZero_eq (h₁.trans hp.le) h₀ h₂]
    exact ⟨h₁,h₁.trans_lt hp,h₀,h₂⟩
  exact ⟨isLittleO_iff.mpr fun ε he => (hd.and (hv he)).mono fun _ h => h.1.1.trans h.2,hd.mono fun _ h => h.2⟩
end Hilbert16.Flags.discs
end
end -- module Hilbert16.Flags.SmoothTrials
section -- module Hilbert16.Flags.NearestSmooth
noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Flags.nearestZero
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K : E × ℂ → ℂ} {a : E} {b : ℂ} {r : ℝ} {N : ℕ}
public def choice (K : E × ℂ → ℂ) (z : E) := nearestZero (fun t => K (z,t))
theorem smooth (hN : 0 < N) (hb : ‖b‖ < r) (he : K (a,b) = 0)
    (hu : ∀ t,‖t‖ ≤ r → K (a,t) = 0 → t = b) (hK : ContDiffAt ℝ N K (a,b))
    (hc : ∀ t,‖t‖ ≤ r → ContinuousAt K (a,t))
    (hi : (fderiv ℝ (fun t => K (a,t)) b).IsInvertible) :
    ContDiffAt ℝ N (choice K) a ∧ ∀ᶠ z in 𝓝 a,K (z,choice K z) = 0 := by
  have hn : (N:WithTop ℕ∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hh : fderiv ℝ (fun y => K (a,y)) b = (fderiv ℝ K (a,b)).comp (ContinuousLinearMap.inr ℝ E ℂ) :=
    ((hK.differentiableAt hn).hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)).fderiv
  rw [hh] at hi
  let g := hK.implicitFunction hn hi
  have hg : ContDiffAt ℝ N g a := hK.contDiffAt_implicitFunction hn hi
  have hz : g a = b := hK.implicitFunction_apply_self hn hi
  have hf : ∀ᶠ z in 𝓝 a,K (z,g z) = 0 := (hK.eventually_apply_implicitFunction hn hi).mono fun _ h => h.trans he
  have hq : ∀ᶠ z in 𝓝 a,∀ t ∈ closedBall (0:ℂ) r,K (z,t) = 0 → t = g z := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro t ht
    rw [mem_closedBall_zero_iff] at ht
    by_cases h : t = b
    · subst t
      filter_upwards [hK.eventually_apply_eq_iff_implicitFunction hn hi] with v hv hk
      exact (hv.mp (hk.trans he.symm)).symm
    have ht' : K (a,t) ≠ 0 := fun hx => h (hu _ ht hx)
    filter_upwards [(hc t ht).tendsto.eventually_ne ht'] with v hv hk
    exact (hv hk).elim
  have ht : choice K =ᶠ[𝓝 a] g := by
    filter_upwards [hf,hq,hg.continuousAt.norm.tendsto.eventually_le_const (hz.symm ▸ hb)] with z hz hq hg
    exact nearestZero_eq hg hz (fun t ht => hq _ (mem_closedBall_zero_iff.mpr ht))
  exact ⟨hg.congr_of_eventuallyEq ht,(ht.and hf).mono fun z h => by rw [h.1];exact h.2⟩
end Hilbert16.Flags.nearestZero
end
end -- module Hilbert16.Flags.NearestSmooth
section -- module Hilbert16.Flags.TrialNearest
noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n N : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  (bg : Fin (n+1) → Y → ℂ) (w : Y) (F : Point n Y → ℂ)
public def shiftedInput (a : Point n Y × ℂ) := L.trialPoint bg w a.1 a.2
public def displacedField := F ∘ L.shiftedInput bg w
public def nearest (x : Point n Y) := nearestZero (L.trialField bg w F x)
variable {L bg w F} {u : Point n Y} {i : Fin (n+1)} {S : RowFormula n Y} {r C : ℝ} {c : ℂ}
omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
lemma shiftedInput_analytic {p : Point n Y × ℂ}
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (L.shiftedInput bg w p).2) : AnalyticAt ℂ (L.shiftedInput bg w) p := by
  have ha : AnalyticAt ℂ (fun x : Point n Y × ℂ => x.1+x.2 • (0,w)) p :=
    analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)
  exact (L.rebuild_analytic bg (w:=p.1+p.2 • (0,w)) hg).comp_of_eq ha rfl
lemma FrozenAt.perturbed {p : Point n Y × ℂ} (h : L.FrozenAt bg i F S N r C (L.shiftedInput bg w p))
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (L.shiftedInput bg w p).2) :
    ContDiffAt ℝ N (L.displacedField bg w F) p := by
  have he := (lowerPoint_analytic i _).comp (shiftedInput_analytic hg)
  exact h.regular he.restrictScalars.contDiffAt (.of_forall fun _ => L.rebuild_balanced bg _)
omit [IsScalarTower ℝ ℂ Y] in
lemma nearest_smooth (hN : 0 < N)
    (hs : ‖(L.nearest bg w F) u‖ < r) (hz : (L.displacedField bg w F) (u,(L.nearest bg w F) u) = 0)
    (ht : Implicit.Trial (L.trialField bg w F u) (DiscEstimate.gradient c⁻¹) (1/2) (closedBall 0 r))
    (hg : ∀ t,‖t‖ ≤ r → ContDiffAt ℝ N (L.displacedField bg w F) (u,t)) :
    ContDiffAt ℝ N (L.nearest bg w F) u ∧ (∀ᶠ x in 𝓝 u, (L.displacedField bg w F) (x,(L.nearest bg w F) x) = 0) ∧
      ∃ e : ℂ ≃L[ℝ] ℂ,(e : ℂ →L[ℝ] ℂ) = fderiv ℝ (L.trialField bg w F u) ((L.nearest bg w F) u) ∧
        ‖(e.symm : ℂ →L[ℝ] ℂ)‖ ≤ 2*‖DiscEstimate.gradient c⁻¹‖ := by
  have h := mem_closedBall_zero_iff.mpr hs.le
  obtain ⟨e,he,hh⟩ := ht.inverse h
  have hu (t : ℂ) (ht' : ‖t‖ ≤ r) (h₀ : (L.displacedField bg w F) (u,t) = 0) : t = (L.nearest bg w F) u :=
    ht.injOn (mem_closedBall_zero_iff.mpr ht') h (h₀.trans hz.symm)
  have h₁ := nearestZero.smooth hN hs hz hu (hg _ hs.le) (fun _ h => (hg _ h).continuousAt) ⟨e,he⟩
  refine ⟨h₁.1,h₁.2,e,he,hh.trans_eq ?_⟩
  change _/(1-1/2) = _
  ring
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.TrialNearest
section -- module Hilbert16.Flags.TrialProjection
noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n N : ℕ} (L : Layout f l n)
  {i : Fin (n+1)} {u v : Point n Y} {bg : Fin (n+1) → Y → ℂ}
lemma lowerPoint_eq (h : ∀ j ≤ i,u.1 j = v.1 j) (h' : u.2 = v.2) :
    lowerPoint i u = lowerPoint i v := by
  refine Prod.ext (funext fun j => ?_) h'
  by_cases hj : j ≤ i <;> simp [lowerPoint,hj,h]
lemma lower_rebuild (h : ∀ j ≤ i,¬L.dep j → u.1 j = v.1 j) (h' : u.2 = v.2) :
    lowerPoint i (L.rebuild bg u) = lowerPoint i (L.rebuild bg v) := by
  refine lowerPoint_eq ?_ h'
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro hj
    change L.regenerated bg j u = L.regenerated bg j v
    by_cases hd : L.dep j
    · rw [L.regenerated_dep _ hd,L.regenerated_dep _ hd,h']
      refine congrArg (fun s => Complex.exp (s+bg j v.2)) (Finset.sum_congr rfl (fun k _ => ?_))
      by_cases h : L.coeff j k = 0
      · simp [h]
      have hk := (L.coeff_le_child h).trans_lt (L.child_lt hd)
      exact congrArg _ (ih k hk (hk.le.trans hj))
    rw [L.regenerated_free _ hd,L.regenerated_free _ hd,h _ hj hd]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
  {w : Y} {F : Point n Y → ℂ} {S : RowFormula n Y} {r C R : ℝ} {t : ℂ}
omit [NormedSpace ℝ Y] in
lemma mask_trial (h : lowerPoint i u = lowerPoint i v) (t : ℂ) :
    lowerPoint i ((L.trialPoint bg w) u t) = lowerPoint i ((L.trialPoint bg w) v t) := by
  have h' : u.2 = v.2 := by have he := congrArg Prod.snd h;exact he
  apply L.lower_rebuild _ (congrArg (fun s => s+t • w) h')
  intro j hj _
  have he := congrArg (fun z => z.1 j) h
  simpa [lowerPoint,hj] using he
variable {L}
lemma FrozenAt.mask (hf : L.FrozenAt bg i F S N r C ((L.trialPoint bg w) u t))
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) ((L.trialPoint bg w) u t).2) :
    ∀ᶠ a in 𝓝 (u,t),∀ v,lowerPoint i a.1 = lowerPoint i v → (L.trialField bg w F) a.1 a.2 = (L.trialField bg w F) v a.2 := by
  have ha := (lowerPoint_analytic i _).comp (shiftedInput_analytic (p:=(u,t)) hg)
  filter_upwards [ha.continuousAt.eventually hf.reads] with a h v he
  exact (h _ (L.rebuild_balanced bg _) rfl).trans ((h _ (L.rebuild_balanced bg _) (L.mask_trial he _).symm).symm)
lemma nearest_mask (hs : ‖(L.nearest bg w F) u‖ < R) (hz : (L.trialField bg w F) u ((L.nearest bg w F) u) = 0)
    (hu : ∀ t,‖t‖ ≤ R → (L.trialField bg w F) u t = 0 → t = (L.nearest bg w F) u)
    (hf : ∀ t,‖t‖ ≤ R → ∃ r C,L.FrozenAt bg i F S N r C ((L.trialPoint bg w) u t))
    (hg : ∀ t,‖t‖ ≤ R → ∀ j,L.dep j → AnalyticAt ℂ (bg j) ((L.trialPoint bg w) u t).2) :
    ∀ v,lowerPoint i u = lowerPoint i v → (L.nearest bg w F) v = (L.nearest bg w F) u := by
  intro v he
  have h (t : ℂ) (ht : ‖t‖ ≤ R) : (L.trialField bg w F) u t = (L.trialField bg w F) v t := by
    obtain ⟨r,C,h⟩ := hf t ht
    exact (h.mask (hg t ht)).self_of_nhds v he
  exact nearestZero_eq hs.le ((h _ hs.le).symm.trans hz) (fun t ht hz => hu t ht ((h _ ht).trans hz))
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.TrialProjection
section -- module Hilbert16.Flags.MaskRebuild
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι : Type} {l : Filter ι}
open Layout Transfer
open scoped Classical
variable {α Y : Type} {m : Filter α} {f : Frame α} {n N : ℕ}
    (L : Layout f m n) (i : Fin (n+1)) (z : ι → Point n Y) (t : ι → ℂ)
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
    {bg : Fin (n+1) → Y → ℂ} {F : Point n Y → ℂ} {S : RowFormula n Y}
variable {L i z t}
public def reset (L : Layout f m n) (i : Fin (n+1)) (bg : Fin (n+1) → Y → ℂ) :=
  lowerPoint i ∘ L.rebuild bg
omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] in
theorem reset_here {p : Point n Y} (h : L.Balanced bg p) :
    reset L i bg (lowerPoint i p) = lowerPoint i p := by
  change lowerPoint i (L.rebuild bg (lowerPoint i p)) = _
  rw [L.lower_rebuild (bg := bg) (i:=i) (u:=lowerPoint i p) (v := p) (fun _ hj _ => if_pos hj) rfl,h.fixed]
theorem Masks.projection {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Masks l) {x : ι → X}
    (A : X →L[ℝ] E) (h : ExpBound l M.V (A ∘ x)) :
    ExpJets l M.V N (fun _ => A) x := by
  apply M.exp_iff.mpr
  refine Orders.first (.of_forall fun _ => A.contDiff.contDiffAt) (M.moderate.mpr h) fun k _ => ?_
  exact (Orders.const (Rate.const M.rises A)).congr (.of_forall fun _ => .of_forall fun _ => A.fderiv.symm)
public structure Active (H : Site L i z t l) (bg : Fin (n+1) → Y → ℂ) (y : Y) : Prop where
  exacts : ∀ᶠ a in l,L.Balanced bg (z a)
  scales : ∀ j ≤ i, ExpBound l H.masks.V (fun a => (z a).1 j)
  base : Tendsto (fun a => (z a).2) l (𝓝 y)
  analytic : ∀ j,L.dep j → AnalyticAt ℂ (bg j) y
variable [CompleteSpace Y] {H : Site L i z t l} {y : Y}
omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
theorem Active.late (h : Active H bg y) : ∀ᶠ a in l,∀ j,L.dep j → AnalyticAt ℂ (bg j) (z a).2 := by
  apply eventually_all.mpr
  intro j
  by_cases hj : L.dep j
  · exact (h.base.eventually (h.analytic j hj).eventually_analyticAt).mono fun _ h _ => h
  exact .of_forall fun _ hh => (hj hh).elim
omit [CompleteSpace Y] in
theorem Active.reset (h : Active H bg y) : ((H.masks)).Formula ((lowerPoint i ∘ z)) (fun _ => (Hilbert16.Flags.Response.reset L i bg)) (fun _ => (Hilbert16.Flags.Response.reset L i bg)) := by
  refine .pure (fun k => ?_) (h.late.mono fun a ha =>
    (lowerPoint_analytic _ _).comp (L.rebuild_analytic bg (w:=lowerPoint i (z a)) ha))
  let u := lowerPoint i ∘ z
  have hh (j) (hj : j ≤ i) : ExpBound l ((H.masks)).V (fun a => (L.rebuild bg (u a)).1 j) := by
    apply (h.scales j hj).of_le
    filter_upwards [h.exacts] with a ha
    have he := congrArg (fun w => w.1 j) (reset_here (i:=i) ha)
    change (if j ≤ i then (L.rebuild bg (u a)).1 j else 0) = (if j ≤ i then (z a).1 j else 0) at he
    rw [if_pos hj,if_pos hj] at he
    rw [he]
  refine L.balanced_jets (x:=u) (q:=fun _ => L.rebuild bg) ((H.masks)).large
    (.of_forall fun _ => .of_forall fun _ => L.rebuild_balanced _ _) h.base
    (fun j hj => (h.analytic j hj).restrictScalars.contDiffAt) ?_ hh ?_
  · exact ((H.masks)).projection (x:=u) (ContinuousLinearMap.snd ℝ _ Y)
      (ExpBound.bounded ((H.masks)).large (h.base.norm.eventually_le_const (lt_add_one _)))
  intro j hj ht
  let P := (ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ _ Y)
  have hs : ExpBound l ((H.masks)).V (P ∘ u) :=
    (hh _ hj).of_le (.of_forall fun a => (congrArg norm (L.regenerated_free bg ht (u a))).ge)
  exact (((H.masks)).projection P hs).congr (.of_forall fun _ => .of_forall fun _ => (L.regenerated_free bg ht _).symm)
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.MaskRebuild
section -- module Hilbert16.Flags.Sense
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
variable {ι : Type} {l : Filter ι}
open Layout Transfer
variable {α Y : Type} {m : Filter α} {f : Frame α} {n q : ℕ}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
    (L : Layout f m n) (bg : Fin (n+1) → Y → ℂ) (v : Point n Y)
    (F : Point n Y → ℂ) (p : Point n Y)
public def sense := deriv (fun t : ℝ => F (L.rebuild bg (p + t • v))) 0
public def line (t : ℝ) := L.rebuild bg (p+t • v)
omit [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] in
theorem line_zero (h : L.Balanced bg p) : line L bg v p 0 = p := by simp [line,h.fixed]
omit [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] in
theorem sense_zero : sense L bg v 0 = 0 := by ext; simp [sense]
theorem line_derivative (h : L.Balanced bg p) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) p.2) :
    HasDerivAt (line L bg v p) (L.lifted bg v p) 0 := by
  have ha : HasDerivAt (fun s : ℝ => p+s • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have hh := (L.rebuild_analytic bg (w:=p) hg).differentiableAt.hasFDerivAt.restrictScalars ℝ
  have he : ((fderiv ℂ (L.rebuild bg) p).restrictScalars ℝ) v = L.lifted bg v p := by
    change (fderiv ℂ (L.rebuild bg) p) v = _
    rw [L.rebuild_flow bg v hg,h.fixed]
  rw [← he]
  exact hh.comp_hasDerivAt_of_eq 0 ha (by simp)
theorem sense_hol (h : L.Balanced bg p) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) p.2)
    (ha : DifferentiableAt ℂ F p) : sense L bg v F p = L.forced bg v F p := by
  exact ((ha.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0
    (line_derivative L bg v p h hg) (line_zero L bg v p h).symm).deriv
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.Sense
section -- module Hilbert16.Flags.MaskSense
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι : Type} {l : Filter ι}
open Layout Transfer
open scoped Classical
variable {α Y : Type} {m : Filter α} {f : Frame α} {n N : ℕ}
    (L : Layout f m n) (i : Fin (n+1)) (z : ι → Point n Y) (t : ι → ℂ)
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
    {bg : Fin (n+1) → Y → ℂ} {F : Point n Y → ℂ} {S : RowFormula n Y}
variable {L i z t} (v : Point n Y) {H : Site L i z t l} {y : Y}
public def differentiated (L : Layout f m n) (i : Fin (n+1)) (bg : Fin (n+1) → Y → ℂ)
    (v : Point n Y) (S : RowFormula n Y) : RowFormula n Y where
  live := partialValue v (S.live ∘ reset L i bg)
  frozen p := pin (lowerPoint i p) (partialValue v (S.live ∘ reset L i bg))
    (partialValue v (S.frozen p ∘ reset L i bg))
omit [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] in
theorem sense_reads {p a : Point n Y}
    (hb : L.Balanced bg a) (ha : lowerPoint i a = p)
    (hh : ∀ᶠ w in 𝓝 p,∀ b,L.Balanced bg b → lowerPoint i b = w → F b = S.live w)
    (hr : ContinuousAt (Hilbert16.Flags.Response.reset L i bg) p) (hs : DifferentiableAt ℝ (S.live ∘ (Hilbert16.Flags.Response.reset L i bg)) p) :
    sense L bg v F a = (differentiated L i bg v S).live p := by
  let u := fun t : ℝ => p+t • v
  have hu : u 0 = p := by simp [u]
  have hd : HasDerivAt u v 0 := by
    simpa [u] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have ht : Tendsto ((Hilbert16.Flags.Response.reset L i bg) ∘ u) (𝓝 0) (𝓝 p) := by
    have he : (Hilbert16.Flags.Response.reset L i bg) p = p := by rw [← ha]; exact reset_here hb
    simpa only [he] using hr.tendsto.comp (hu ▸ hd.continuousAt.tendsto)
  have he : (F ∘ line L bg v a) =ᶠ[𝓝 0] (S.live ∘ (Hilbert16.Flags.Response.reset L i bg)) ∘ u := by
    filter_upwards [ht.eventually hh] with t h
    apply h _ (L.rebuild_balanced _ _)
    apply L.lower_rebuild
    · intro j hj _
      simp only [u,← ha,lowerPoint,Prod.fst_add,Pi.add_apply,if_pos hj]
    simp only [u,← ha,lowerPoint,Prod.snd_add]
  exact he.deriv_eq.trans (hs.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hu.symm).deriv
theorem Active.sense (h : Active H bg y) (hv : samples L i z t bg F S l) :
    samples L i z t bg (sense L bg v F) (differentiated L i bg v S) l := by
  obtain ⟨hs,he⟩ := H.equivalent.mp hv
  have hb : ((lowerPoint i ∘ z)) =ᶠ[l] Reexpansion.read (fun _ => (Hilbert16.Flags.Response.reset L i bg)) ((lowerPoint i ∘ z)) := h.exacts.mono fun _ h => (reset_here h).symm
  have hc := (hs.shift hb).comp (f := fun _ => (Hilbert16.Flags.Response.reset L i bg)) (x := (lowerPoint i ∘ z)) h.reset
  apply H.restore (hc.dir v)
  filter_upwards [he,(h.reset.pair 1).exp.regular,(hc.pair 1).exp.regular] with a ha hr hd
  filter_upwards [eventually_eventually_nhds.mpr ha,hr.eventually (by simp),hd.eventually (by simp)] with w hw hr hd p hp he
  exact sense_reads v hp he hw hr.continuousAt (hd.differentiableAt (by simp))
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.MaskSense
section -- module Hilbert16.Flags.ActiveSite
noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer CauchyGreen Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C M p : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {Q : β → Gaussian.Request ι d} {i : Fin (n+1)}
  {S : RowFormula n (ι → ℂ)} {F : Point n (ι → ℂ) → ℂ}
  [l.NeBot] (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hM : L.Fixed M) (hA : M ≤ A)
include hg hs hM hA
theorem active_site (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hp : 2 ≤ p) (i : Fin (n+1)) {δ : ℝ} (he : δ ∈ Ioc (0:ℝ) 1) :
    ∃ H : Site L i P.point P.place (P.part A p i δ),Active H bg (lift y) := by
  obtain ⟨hu,hv⟩ := h.part_sizes ht hg hs hM hA hp he i
  have H : Site L i P.point P.place (P.part A p i δ) :=
    ⟨tendsto_atTop_mono (fun x => le_trans (le_add_of_nonneg_left zero_le_one)
      (le_add_of_nonneg_right (costHeight_nonneg i (P.place x)))) hu,
      h.priced_cost ht hg hs hM hA hp he one_pos i⟩
  refine ⟨H,?_,fun j hj => ⟨1+1/A,?_⟩,(ht.target_limit.congr' h.target).mono_left inf_le_left,hg⟩
  · filter_upwards [h.reach.filter_mono (show P.part A p i δ ≤ m from inf_le_left)] with x hx
    rw [hx.point];exact L.joint_balanced _ _ _
  have hpos : 0 < A := by linarith [hM.large]
  filter_upwards [hv j hj] with x hx
  exact hx.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (costHeight_nonneg _ _)) (by positivity)))
theorem RowFreezes.sense (h : L.RowFreezes bg y A i F S) (v : Point n (ι → ℂ)) :
    L.RowFreezes bg y A i (Response.sense L bg v F) (differentiated L i bg v S) := by
  intro β m d B C p P Q hP ht hp
  filter_upwards [h P hP ht hp,TestPath.small_parameters one_pos] with δ hh he
  obtain ⟨H,hH⟩ := active_site hg hs hM hA hP ht hp i he
  exact hH.sense v hh
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ActiveSite
section -- module Hilbert16.Flags.ArcTravel
noncomputable section
open Function Set Filter Topology Complex Metric
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {φ : β → ℂ → ι → ℂ}
lemma iterated_disk {g : ℂ → ι → ℂ} {a : ℂ} {r M : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ closedBall a r,AnalyticAt ℂ g z ∧ ‖g z‖ ≤ M)
    {z : ℂ} (hz : z ∈ closedBall a (r/2)) (j : ℕ) :
    ‖iteratedDeriv j g z - iteratedDeriv j g a‖ ≤
      ((j+1).factorial:ℝ)*M/(r/2)^(j+1)*dist z a := by
  have hh (b : ℂ) (hb : b ∈ closedBall a (r/2)) (t : ℂ) (ht : t ∈ closedBall b (r/2)) :
      AnalyticAt ℂ g t ∧ ‖g t‖ ≤ M :=
    h t ((dist_triangle t b a).trans ((add_le_add ht hb).trans_eq (add_halves _)))
  have ha (b : ℂ) (hb : b ∈ closedBall a (r/2)) (k : ℕ) : AnalyticAt ℂ (iteratedDeriv k g) b := by
    induction k with
    | zero => rw [iteratedDeriv_zero];exact (hh b hb b (mem_closedBall_self (half_pos hr).le)).1
    | succ k ih => rw [iteratedDeriv_succ];exact ih.deriv
  have hb (b : ℂ) (hb : b ∈ closedBall a (r/2)) :
      ‖deriv (iteratedDeriv j g) b‖ ≤ ((j+1).factorial:ℝ)*M/(r/2)^(j+1) := by
    have hv : DiffContOnCl ℂ g (ball b (r/2)) :=
      ⟨fun _ hx => (hh b hb _ (ball_subset_closedBall hx)).1.differentiableAt.differentiableWithinAt,
        fun _ hx => (hh b hb _ (closure_ball_subset_closedBall hx)).1.continuousAt.continuousWithinAt⟩
    rw [← iteratedDeriv_succ]
    exact norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le _ (half_pos hr) hv
      (fun _ hx => (hh b hb _ (sphere_subset_closedBall hx)).2)
  rw [dist_eq_norm]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
    (fun b h => (ha b h j).differentiableAt) hb (mem_closedBall_self (half_pos hr).le) hz
lemma Around.transport (h : P.Around φ) {z : β → ℂ} (hz : Tendsto (fun x => dist (z x) (P.u x:ℂ)) m (𝓝 0))
    (j : ℕ) {b : ι → ℂ} (hj : Tendsto (fun x => iteratedDeriv j (φ x) (P.u x:ℂ)) m (𝓝 b)) :
    Tendsto (fun x => iteratedDeriv j (φ x) (z x)) m (𝓝 b) := by
  obtain ⟨r,hr,K,_,hh⟩ := h
  let A := ((j+1).factorial:ℝ)*K/(r/2)^(j+1)
  have hA := hz.const_mul A
  rw [mul_zero] at hA
  have ht : Tendsto (fun x => iteratedDeriv j (φ x) (z x) - iteratedDeriv j (φ x) (P.u x:ℂ)) m (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hA
    filter_upwards [hh,hz.eventually_le_const (half_pos hr.1)] with x hx hu
    exact iterated_disk hr.1 hx hu j
  simpa only [zero_add,sub_add_cancel] using ht.add hj
lemma propagate_real {g : ℂ → ι → ℂ} {a r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ closedBall (a:ℂ) r,AnalyticAt ℂ g z)
    (hg : ∀ᶠ u : ℝ in 𝓝 a,lift (retract (g u)) = g u) :
    ∀ u ∈ ball a r,lift (retract (g u)) = g u := by
  have ha : AnalyticOnNhd ℝ (g ∘ ofReal) (ball a r) := by
    intro x hx
    have hz : (x:ℂ) ∈ closedBall (a:ℂ) r := by
      rw [mem_closedBall,dist_eq_norm,← ofReal_sub,norm_real,← dist_eq_norm];exact (mem_ball.mp hx).le
    exact ((h _ hz).restrictScalars (𝕜:=ℝ)).comp (ofRealCLM.analyticAt x)
  have hb : AnalyticOnNhd ℝ (lift ∘ retract ∘ g ∘ ofReal) (ball a r) := by
    intro x hx
    refine AnalyticAt.pi fun i => ?_
    let A := ofRealCLM.comp (reCLM.comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι => ℂ) i))
    exact (A.analyticAt _).comp (ha _ hx)
  exact hb.eqOn_of_preconnected_of_eventuallyEq ha (convex_ball _ _).isPreconnected (mem_ball_self hr) hg
variable {s : β → ℝ} (ha : P.Data φ) (hb : P.Around φ) (hs : Tendsto (s-P.u) m (𝓝 0))
omit [Fintype ι] in
include hs in
lemma travel_dist : Tendsto (fun x => dist (s x:ℂ) (P.u x:ℂ)) m (𝓝 0) := by
  simpa only [dist_eq_norm,← ofReal_sub,norm_real,norm_zero,Pi.sub_apply] using hs.norm
include ha hb hs
public def Data.travel : L.ArcCenters m (B+1) y where
  a := P.a
  far := P.far
  u := s
  lower := by
    filter_upwards [P.lower,hs.eventually_const_le (by norm_num : (-1:ℝ)<0)] with x hx ht
    rw [Pi.sub_apply] at ht;linarith
  val x := retract (φ x (s x))
  near := by
    have ht : Tendsto (fun x => φ x (P.u x)) m (𝓝 (lift y)) := by
      have h : Continuous (Complexify.lift (I:=ι)) := by unfold Complexify.lift;fun_prop
      exact (h.continuousAt.tendsto.comp P.near).congr' (ha.center.mono fun _ h => h.symm)
    have hu := hb.transport (travel_dist hs) 0 (by simpa only [iteratedDeriv_zero] using ht)
    have hr : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
    simp only [iteratedDeriv_zero] at hu
    exact hr.continuousAt.tendsto.comp hu
lemma Around.travel : (ha.travel hb hs).Around φ := by
  obtain ⟨r,hr,K,hK,hh⟩ := hb
  refine ⟨r/2,⟨half_pos hr.1,(half_le_self hr.1.le).trans hr.2⟩,K,hK,?_⟩
  filter_upwards [hh,(travel_dist hs).eventually_le_const (half_pos hr.1)] with x hx ht z hz
  exact hx z ((dist_triangle z (s x:ℂ) _).trans ((add_le_add hz ht).trans_eq (add_halves _)))
lemma Data.travels : (ha.travel hb hs).Data φ := by
  have hh : ∀ᶠ x in m,AnalyticAt ℂ (φ x) (s x:ℂ) ∧ ∀ᶠ u : ℝ in 𝓝 (s x),lift (retract (φ x u)) = φ x u := by
    obtain ⟨r,hr,_,_,hh⟩ := hb
    filter_upwards [hh,ha.real,(travel_dist hs).eventually_lt_const hr.1] with x hx ht hu
    have hz : s x ∈ ball (P.u x) r := by simpa only [mem_ball,dist_eq_norm,← ofReal_sub,norm_real] using hu
    exact ⟨(hx _ hu.le).1,Eventually.mono (isOpen_ball.mem_nhds hz)
      (propagate_real hr.1 (fun z h => (hx z h).1) ht)⟩
  exact ⟨hh.mono (fun _ h => h.1),hh.mono (fun _ h => h.2),hh.mono (fun _ h => h.2.self_of_nhds.symm),
    fun j hj => hb.transport (travel_dist hs) j (ha.negligible j hj)⟩
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.ArcTravel
section -- module Hilbert16.Flags.DiscJets
noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.DiscEstimate
open CauchyGreen
variable {F : ℂ → ℂ} {z w : ℂ} {r M : ℝ}
lemma gradient_bound : ∃ D ≥ (1:ℝ),∀ {F : ℂ → ℂ} {z : ℂ} {r M : ℝ},r ∈ Ioc 0 1 →
    (∀ w,dist w z ≤ 2*r → ContDiffAt ℝ 2 F w ∧ ‖F w‖ ≤ M ∧ jetNorm (dbar F) w ≤ 2*M) →
    ‖fderiv ℝ F z‖ ≤ D/r*M := by
  obtain ⟨C,hC,hg⟩ := gradient_disc
  refine ⟨1+2*C,by linarith,?_⟩
  intro F z r M hr h
  have h₀ := h z (by simp [hr.1.le])
  have hm := (norm_nonneg _).trans h₀.2.1
  let S := translate z r
  have ht : ‖fderiv ℝ (F ∘ S) 0‖ ≤ M + C*(2*M) := by
    refine hg fun w hw => ?_
    obtain ⟨h₁,h₂,h₃⟩ := h (S w) (by
      rw [dist_eq_norm,show S w-z = r • w by simp [S,translate],norm_smul,Real.norm_of_nonneg hr.1.le,mul_comm]
      exact mul_le_mul_of_nonneg_right hw.le hr.1.le)
    have hs : ContDiffAt ℝ 2 S w := by unfold S translate;fun_prop
    exact ⟨h₁.comp w hs,h₂,((translate_jet h₁ ⟨hr.1.le,hr.2⟩).trans
      (mul_le_mul_of_nonneg_left h₃ hr.1.le)).trans (mul_le_of_le_one_left (by positivity) hr.2)⟩
  have he : translate z r 0 = z := by simp [translate]
  have hd : DifferentiableAt ℝ F (translate z r 0) := he.symm ▸ h₀.1.differentiableAt (by norm_num)
  rw [show S = translate z r from rfl,translate_deriv hd,he,norm_smul,Real.norm_of_nonneg hr.1.le] at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ hr.1,mul_comm]
  exact ht.trans_eq (by ring)
public structure DiscData (N : ℕ) (F : ℂ → ℂ) (z : ℂ) (M : ℝ) : Prop where
  smooth : ContDiffAt ℝ (N+1:ℕ) F z
  value : ‖F z‖ ≤ M
  defect : ∀ k ≤ N,‖iteratedFDeriv ℝ k (dbar F) z‖ ≤ M
variable {N : ℕ}
lemma DiscData.lower (h : DiscData (N+1) F z M) :
    ContDiffAt ℝ 2 F z ∧ ‖F z‖ ≤ M ∧ jetNorm (dbar F) z ≤ 2*M := by
  refine ⟨h.smooth.of_le (by exact_mod_cast (show 2 ≤ N+1+1 by omega)),h.value,?_⟩
  rw [jetNorm,← norm_iteratedFDeriv_one,← norm_iteratedFDeriv_zero (𝕜:=ℝ),two_mul]
  exact add_le_add (h.defect 0 (by omega)) (h.defect 1 (by omega))
lemma DiscData.direction {K : ℝ} (h : DiscData (N+1) F z M) (hg : ‖fderiv ℝ F z‖ ≤ K) (hm : M ≤ K) (v : ℂ) :
    DiscData N (CauchyGreen.direction v F) z (K*‖v‖) := by
  have hs : ContDiffAt ℝ ((N+1:ℕ)+1) F z := by simpa only [Nat.cast_add,Nat.cast_one] using h.smooth
  refine ⟨direction_contDiffAt hs v,((fderiv ℝ F z).le_opNorm v).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _)),fun j hj => ?_⟩
  have ha := h.lower.1
  have he : dbar (CauchyGreen.direction v F) =ᶠ[𝓝 z] CauchyGreen.direction v (dbar F) :=
    (ha.eventually (by norm_num)).mono fun _ h => dbar_direction h v
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  have hu := norm_iteratedFDeriv_clm_apply_const (c:=v) (n:=j)
    ((dbar_contDiffAt hs).fderiv_right (m:=N) (by simp)) (by exact_mod_cast hj)
  rw [norm_iteratedFDeriv_fderiv,mul_comm] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right ((h.defect (j+1) (by omega)).trans hm) (norm_nonneg _))
theorem disc_derivatives : ∃ D ≥ (1:ℝ),∀ (k : ℕ) {F : ℂ → ℂ} {z : ℂ} {r M : ℝ},r ∈ Ioc 0 1 →
    (∀ w,dist w z ≤ 2*k*r → DiscData k F w M) →
    ‖iteratedFDeriv ℝ k F z‖ ≤ (D/r)^k*M := by
  obtain ⟨D,hD,hg⟩ := gradient_bound
  refine ⟨D,hD,fun k => ?_⟩
  induction k with
  | zero =>
    intro F z r M hr h
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul]
    exact (h z (by simp)).value
  | succ k ih =>
    intro F z r M hr h
    have hr' := hr.1
    have h₀ := h z (by rw [dist_self];positivity)
    have hm := (norm_nonneg _).trans h₀.value
    have hd : 1 ≤ D/r := (one_le_div hr').mpr (hr.2.trans hD)
    have hv (v : ℂ) : ‖iteratedFDeriv ℝ k (direction v F) z‖ ≤ (D/r)^(k+1)*M*‖v‖ := by
      rw [pow_succ,mul_assoc ((D/r)^k),mul_assoc ((D/r)^k)]
      refine ih hr fun w hw => ?_
      have he (u : ℂ) (hu : dist u w ≤ 2*r) : DiscData (k+1) F u M := by
        refine h u ((dist_triangle _ w _).trans ?_)
        push_cast
        linarith only [hw,hu]
      exact (he w (by simp [hr'.le])).direction (hg hr fun u hu => (he u hu).lower)
        (le_mul_of_one_le_left hm hd) v
    rw [← norm_iteratedFDeriv_fderiv]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [← direction_apply (h₀.smooth.of_le (by push_cast;exact le_add_of_nonneg_right zero_le_one)) u v]
    exact (((iteratedFDeriv ℝ k (direction v F) z).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hv v) (by positivity))).trans_eq (by ring)
end Hilbert16.Flags.DiscEstimate
end
end -- module Hilbert16.Flags.DiscJets
section -- module Hilbert16.Flags.SeedSize
noncomputable section
open Function Set Filter Topology Metric Complex Asymptotics
open scoped ComplexConjugate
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
include hg hs hp hi ha hv in
lemma Data.seed_limit (d : ℕ) :
    Tendsto (fun x => seed ((P.equation bg w F φ) x) d (P.atHeight v x)) m (𝓝 0) := by
  obtain ⟨g,h⟩ := ha.branch hg hs hp hi
  let R := Corrects.proxy hg hs hp ha h
  have h₀ := continuous_ofReal.continuousAt.tendsto.comp (P.real_solve hg hs hp).1
  have h₁ (k : ℕ) (hk : 0 < k) : Tendsto (R.piece v k) m (𝓝 0) := by
    have hh := ((hv.pow k).div_const k.factorial).smul (((R.limits hg hs hp k hk).1).const_mul (Complex.I^k))
    rw [mul_zero,smul_zero] at hh
    exact hh
  have h₂ := tendsto_finsetSum Finset.univ (fun (j : Fin (d+2)) _ => h₁ (j.val+1) (by omega))
  have h₃ := h₀.add h₂
  simp only [ofReal_zero,Finset.sum_const_zero,add_zero] at h₃
  exact h₃.congr' ((Corrects.seed_eq hg hs hp ha h v d).mono fun _ h => h.symm)
omit [l.NeBot] in
lemma Around.expjets (ha : P.Around φ) (hv : Tendsto v m (𝓝 0)) {e : Filter β} (he : e ≤ m)
    {V : β → ℝ} (hV : Tendsto V e atTop) (N : ℕ) : ExpJets e V N φ (P.atHeight v) := by
  obtain ⟨r,hr,K,_,ha⟩ := ha
  refine ExpJets.disc (M:=K) hV (half_pos hr.1) ?_
  filter_upwards [ha.filter_mono he,(hv.abs.eventually_le_const (by rw [abs_zero];exact half_pos hr.1 : |(0:ℝ)| < r/2)).filter_mono he]
    with x hx hv z hz
  refine hx _ (mem_closedBall.mpr ((dist_triangle z (P.atHeight v x) _).trans ?_))
  have hh : dist (P.atHeight v x) (P.u x:ℂ) = |v x| := by simp [atHeight,Flags.point,dist_eq_norm]
  rw [hh]
  exact (add_le_add (mem_closedBall.mp hz) hv).trans_eq (add_halves _)
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.SeedSize
section -- module Hilbert16.Flags.VerticalTaylor
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Vertical
open TrialSegment CauchyGreen
variable (f : ℝ → ℂ) (c : ℂ) (j k : ℕ) (z : ℂ)
public def term := divided j z.im • (c * iteratedDeriv k f z.re)
public def column (a : ℂ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℂ ℂ a
lemma smooth (h : AnalyticAt ℝ f z.re) : AnalyticAt ℝ (term f c j k) z := by
  have hk : AnalyticAt ℝ (iteratedDeriv k f) z.re := by
    induction k with
    | zero => rw [iteratedDeriv_zero];exact h
    | succ k ih => rw [iteratedDeriv_succ];exact ih.deriv
  exact (((imCLM.analyticAt z).pow j).div_const).smul
    (analyticAt_const.mul (hk.comp_of_eq (reCLM.analyticAt z) rfl))
lemma derivative (h : AnalyticAt ℝ f z.re) :
    fderiv ℝ (term f c j k) z = column reCLM (term f c j (k+1) z) +
      if j = 0 then 0 else column imCLM (term f c (j-1) k z) := by
  have hk : AnalyticAt ℝ (iteratedDeriv k f) z.re := by
    induction k with
    | zero => rw [iteratedDeriv_zero];exact h
    | succ k ih => rw [iteratedDeriv_succ];exact ih.deriv
  have ht : HasFDerivAt (fun w : ℂ => c*iteratedDeriv k f w.re) (column reCLM (c*iteratedDeriv (k+1) f z.re)) z := by
    rw [iteratedDeriv_succ]
    exact ((hk.differentiableAt.hasDerivAt.const_mul c).hasFDerivAt.comp z reCLM.hasFDerivAt)
  cases j with
  | zero =>
    have he : term f c 0 k = fun w : ℂ => c*iteratedDeriv k f w.re := by ext;simp [term,divided]
    rw [he,ht.fderiv]
    simp [term,divided]
  | succ j =>
    have hu := ((divided_deriv j z.im).hasFDerivAt.comp z imCLM.hasFDerivAt).smul ht
    change HasFDerivAt (term f c (j+1) k) _ z at hu
    rw [hu.fderiv,if_neg (by omega),Nat.add_sub_cancel]
    ext w
    change divided (j+1) z.im • (w.re • (c*iteratedDeriv (k+1) f z.re)) +
      (w.im*divided j z.im) • (c*iteratedDeriv k f z.re) =
      w.re • (divided (j+1) z.im • (c*iteratedDeriv (k+1) f z.re)) +
      w.im • (divided j z.im • (c*iteratedDeriv k f z.re))
    rw [smul_comm _ w.re,mul_smul]
public def field (f : ℝ → ℂ) (N : ℕ) := ∑ j ∈ Finset.range (N+1),term f (Complex.I^j) j j
lemma analytic (h : AnalyticAt ℝ f z.re) : AnalyticAt ℝ (field f k) z :=
  Finset.analyticAt_sum _ fun _ _ => smooth _ _ _ _ _ h
theorem defect (h : AnalyticAt ℝ f z.re) :
    dbar (field f k) z = term f (Complex.I^k/2) k (k+1) z := by
  induction k with
  | zero =>
    simp only [field,zero_add,Finset.sum_range_one,dbar,derivative _ _ _ _ _ h,ite_true,add_zero]
    change ((1:ℂ).re • _ + Complex.I * (Complex.I.re • _))/2 = _
    simp only [one_re,I_re,one_smul,zero_smul,mul_zero,add_zero,term,real_smul]
    ring
  | succ k ih =>
    have hh : field f (k+1) = field f k + term f (Complex.I^(k+1)) (k+1) (k+1) := Finset.sum_range_succ _ _
    rw [hh,dbar,fderiv_add (analytic _ _ _ h).differentiableAt (smooth _ _ _ _ _ h).differentiableAt,
      derivative _ _ _ _ _ h,if_neg (by omega),Nat.add_sub_cancel]
    simp only [add_apply]
    change (_ + ((1:ℂ).re • _ + (1:ℂ).im • _) + Complex.I * (_ + (Complex.I.re • _ + Complex.I.im • _)))/2 = _
    simp only [one_re,one_im,I_re,I_im,one_smul,zero_smul,add_zero,zero_add,term,real_smul,pow_succ] at ih ⊢
    unfold dbar at ih
    linear_combination ih + (divided k z.im:ℂ)*Complex.I^k*iteratedDeriv (k+1) f z.re/2*I_mul_I
end Hilbert16.Flags.Vertical
namespace Hilbert16.Flags.BandRoot
lemma seed_field (H : ℂ × ℂ → ℂ) (d : ℕ) : seed H d = Vertical.field (along H) (d+2) := by
  funext z
  rw [Vertical.field,Finset.sum_apply,Finset.sum_range_succ',add_comm]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Vertical.term,iteratedDeriv_zero,pow_zero,one_mul,TrialSegment.divided,Nat.factorial_zero,Nat.cast_one,div_one,one_smul]
  rfl
end Hilbert16.Flags.BandRoot
end
end -- module Hilbert16.Flags.VerticalTaylor
end
namespace H16_SM
open scoped Classical Topology
public def m11 : Prop := type_of% @Hilbert16.Flags.BandRoot.seed_field
end H16_SM
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := H16CutA → H16_SM.m11
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → H16_SM.m5 → H16_SM.m6 → H16_SM.m7 → H16_SM.m8 → H16_SM.m9 → H16_SM.m10 → H16_SM.m11 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hc a1 a2 a5 a6 a7 a8 a9 a10 => h2 hc a1 a2 a5 a6 a7 a8 a9 a10 (h1 hc)
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
