import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); v2[11] wrapped on R_A. -/
section
variable [_ca : H16CutA]
section
open scoped Classical Topology
open Hilbert16 Set Function Topology MeasureTheory
namespace Hilbert16.Continuation
private theorem zero_on_interval : ∀ {B : Type} [inst : NormedAddCommGroup B] [inst_1 : NormedSpace Real B] {I : Set Real} {g : Real → B},IsPreconnected I → Membership.mem Filter.atTop I → AnalyticOnNhd Real g I → Filter.Eventually (fun (t : Real) => Eq (g t) (0 : B)) Filter.atTop → EqOn g (fun (x : Real) => (0 : B)) I := @H16CutA.t8 _ca
end Hilbert16.Continuation
namespace Hilbert16.Expansion.Approaches
private theorem bounded : ∀ {X : Type} {l : Filter X} {f c : X → Complex},Expansion.Approaches l f c → Expansion.Bounded l c → Expansion.Bounded l f := @H16CutA.t151 _ca
end Hilbert16.Expansion.Approaches
namespace Hilbert16.Expansion.Bounded
private theorem subexp : ∀ {X : Type} {l : Filter X} {V : X → Real} {f : X → Complex},Expansion.Bounded l f → Filter.Eventually (fun (x : X) => LE.le (0 : Real) (V x)) l → Expansion.Subexponential l V f := @H16CutA.t152 _ca
end Hilbert16.Expansion.Bounded
namespace Hilbert16.Expansion.Decays
private theorem correct_exponent : ∀ {X : Type} {l : Filter X} {V : X → Real} {g S Z W : X → Complex},Filter.Tendsto V l Filter.atTop → (Expansion.Decays l V fun (x : X) => HSub.hSub (HMul.hMul (Complex.exp (Z x)) (g x)) (S x)) → Expansion.Decays l V (HSub.hSub W Z) → Expansion.Subexponential l V S → Expansion.Decays l V fun (x : X) => HSub.hSub (HMul.hMul (Complex.exp (W x)) (g x)) (S x) := @H16CutA.t154 _ca
private theorem exp_sub_one : ∀ {X : Type} {l : Filter X} {V : X → Real} {f : X → Complex},Expansion.Decays l V f → Filter.Tendsto V l Filter.atTop → Expansion.Decays l V fun (x : X) => HSub.hSub (Complex.exp (f x)) (1 : Complex) := @H16CutA.t155 _ca
private theorem tendsto : ∀ {X : Type} {l : Filter X} {V : X → Real} {f : X → Complex},Expansion.Decays l V f → Filter.Tendsto V l Filter.atTop → Filter.Tendsto f l (nhds (0 : Complex)) := @H16CutA.t156 _ca
end Hilbert16.Expansion.Decays
namespace Hilbert16.Flags.Layout
private theorem exists_fixed : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n),Exists fun (M : Real) => Fixed L M := @H16CutA.t336 _ca
private theorem path_conj : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {s : Complex} (a : α),(∀ (i : Fin (HAdd.hAdd n (1 : Nat))),dep L i → Eq (b i (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (b i s))) → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Eq (path L a b i (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (path L a b i s)) := @H16CutA.t354 _ca
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout.Approach
private theorem comp : ∀ {α : Type} {β : Type} {γ : Type} {l : Filter α} {m : Filter β} {s : Filter γ} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : β → α} {u : β → Real} {π : γ → β},Flags.Layout.Approach L m a u → Filter.Tendsto π s m → Flags.Layout.Approach L s (comp a π) (comp u π) := @H16CutA.t206 _ca
end Hilbert16.Flags.Layout.Approach
namespace Hilbert16.Flags.Layout.Geometry
private theorem at_height : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real},Flags.Layout.Geometry L a b i B C A K ε → ∀ {u : Real},LE.le (Neg.neg B) u → Flags.SideSegment (Flags.Layout.phase L a b i u) (Flags.Layout.sideRe L a b i A K u) C (Flags.Layout.rate L a b i u) ε := @H16CutA.t226 _ca
end Hilbert16.Flags.Layout.Geometry
namespace Hilbert16.Flags.Exponent
private theorem inj {n : ℕ} {x y : Exponent (n + 1)} (h : head x = head y) (k : tail x = tail y) : x = y := by rw [← cons_head_tail x, ← cons_head_tail y, h, k]
end Hilbert16.Flags.Exponent
end
section -- module Hilbert16.Flags.VerticalJets
noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Vertical
open TrialSegment CauchyGreen
variable {β : Type} {m : Filter β} {f : β → ℝ → ℂ} {z : β → ℂ}
public structure Recedes (f : β → ℝ → ℂ) (z : β → ℂ) (m : Filter β) : Prop where
  real : ∀ᶠ x in m,AnalyticAt ℝ (f x) (z x).re
  coeff : ∀ k,Tendsto (fun x => iteratedDeriv k (f x) (z x).re) m (𝓝 0)
  height : Tendsto (fun x => (z x).im) m (𝓝 0)
variable (h : Recedes f z m)
include h
lemma Recedes.piece (N j k r : ℕ) (c : ℂ) (hr : r = 0 ∨ N+r ≤ j) :
    (fun x => ‖iteratedFDeriv ℝ N (term (f x) c j k) (z x)‖) =o[m] (fun x => |(z x).im|^r) := by
  induction N generalizing j k with
  | zero =>
    have hh := (((h.coeff k).const_mul c).norm).div_const (j.factorial:ℝ)
    simp only [mul_zero,norm_zero,zero_div] at hh
    refine isLittleO_iff.mpr fun ε he => ?_
    filter_upwards [hh.eventually_le_const he,h.height.abs.eventually_le_const (by simp : |(0:ℝ)| < 1)] with x hx hu
    rw [norm_norm,norm_iteratedFDeriv_zero,term,norm_smul,divided,norm_div,norm_pow,
      Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ j.factorial),Real.norm_of_nonneg (by positivity)]
    have hw := pow_le_pow_of_le_one (abs_nonneg _) hu (show r ≤ j by omega)
    rw [div_mul_eq_mul_div,mul_div_assoc,mul_comm]
    exact mul_le_mul hx hw (by positivity) he.le
  | succ N ih =>
    let a := column reCLM
    let b := column imCLM
    have hp := ih j (k+1) (by omega)
    have hq := ih (j-1) k (by omega)
    have ht := (hp.const_mul_left ‖a‖).add (hq.const_mul_left ‖b‖)
    refine isLittleO_iff.mpr fun ε he => ?_
    filter_upwards [h.real,ht.bound he] with x hx hu
    let g := term (f x) c j (k+1)
    let t := term (f x) c (j-1) k
    have hg : ContDiffAt ℝ N g (z x) := (smooth _ _ _ _ _ hx).contDiffAt
    have ht : ContDiffAt ℝ N t (z x) := (smooth _ _ _ _ _ hx).contDiffAt
    have ha := a.norm_iteratedFDeriv_comp_left hg le_rfl
    have hb := b.norm_iteratedFDeriv_comp_left ht le_rfl
    have hv : fderiv ℝ (term (f x) c j k) =ᶠ[𝓝 (z x)]
        (if j = 0 then a ∘ g else a ∘ g + b ∘ t) := by
      filter_upwards [continuous_re.continuousAt.eventually hx.eventually_analyticAt] with w hw
      rw [derivative _ _ _ _ _ hw]
      split
      · rw [add_zero];rfl
      rfl
    change ‖‖a‖ * ‖iteratedFDeriv ℝ N g (z x)‖ + ‖b‖*‖iteratedFDeriv ℝ N t (z x)‖‖ ≤ _ at hu
    rw [Real.norm_of_nonneg (by positivity)] at hu
    rw [norm_norm,← norm_iteratedFDeriv_fderiv,(hv.iteratedFDeriv ℝ N).eq_of_nhds]
    apply le_trans _ hu
    split
    · exact ha.trans (le_add_of_nonneg_right (by positivity))
    rw [iteratedFDeriv_add_apply (a.contDiff.contDiffAt.comp _ hg) (b.contDiff.contDiffAt.comp _ ht)]
    exact (norm_add_le _ _).trans (add_le_add ha hb)
lemma Recedes.jets (N k : ℕ) : Tendsto (fun x => ‖iteratedFDeriv ℝ N (field (f x) k) (z x)‖) m (𝓝 0) := by
  have hv (j : ℕ) : Tendsto (fun x => ‖iteratedFDeriv ℝ N (term (f x) (Complex.I^j) j j) (z x)‖) m (𝓝 0) :=
    (h.piece N j j 0 (Complex.I^j) (Or.inl rfl)).tendsto_zero_of_tendsto (by simp only [pow_zero];exact tendsto_const_nhds : Tendsto (fun x => |(z x).im|^0) m (𝓝 1))
  induction k with
  | zero => simpa [field] using hv 0
  | succ k ih =>
    have ht := ih.add (hv (k+1))
    rw [add_zero] at ht
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [h.real] with x hx
    rw [show field (f x) (k+1) = field (f x) k + term (f x) (Complex.I^(k+1)) (k+1) (k+1) from Finset.sum_range_succ _ _,
      iteratedFDeriv_add_apply (analytic _ _ _ hx).contDiffAt (smooth _ _ _ _ _ hx).contDiffAt]
    exact norm_add_le _ _
lemma Recedes.defects (N k r : ℕ) (hr : N+r ≤ k) :
    (fun x => ‖iteratedFDeriv ℝ N (dbar (field (f x) k)) (z x)‖) =o[m] (fun x => |(z x).im|^r) := by
  refine (h.piece N k (k+1) r (Complex.I^k/2) (Or.inr hr)).congr' ?_ .rfl
  filter_upwards [h.real] with x hx
  have ht : dbar (field (f x) k) =ᶠ[𝓝 (z x)] term (f x) (Complex.I^k/2) k (k+1) :=
    (continuous_re.continuousAt.eventually hx.eventually_analyticAt).mono fun w hw => defect _ _ _ hw
  rw [(ht.iteratedFDeriv ℝ N).eq_of_nhds]
end Hilbert16.Flags.Vertical
end
end -- module Hilbert16.Flags.VerticalJets
section -- module Hilbert16.Flags.SeedJets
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
include hg hs hp hi ha hv
lemma Data.vertical : Vertical.Recedes (fun x => along ((P.equation bg w F φ) x)) (P.atHeight v) m := by
  obtain ⟨g,h⟩ := ha.branch hg hs hp hi
  refine ⟨(Corrects.agrees hg hs hp ha h).mono fun x hx => ?_,fun k => ?_,
    hv.congr' (.of_forall fun x => (point_im _ _).symm)⟩
  · rw [atHeight,point_re];exact hx.regular
  rcases k.eq_zero_or_pos with rfl|hk
  · have h₀ := continuous_ofReal.continuousAt.tendsto.comp (P.real_solve hg hs hp).1
    refine h₀.congr' ?_
    filter_upwards [ha.center] with x hx
    simp only [atHeight,point_re,iteratedDeriv_zero,comp_apply]
    rw [along,move_eq hx]
  let R := Corrects.proxy hg hs hp ha h
  refine ((R.limits hg hs hp k hk).1).congr' ?_
  filter_upwards [Corrects.coefficient hg hs hp ha h k hk] with x hx
  rw [atHeight,point_re,hx]
theorem Data.seed_jets (d k : ℕ) : Tendsto (fun x => ‖iteratedFDeriv ℝ k (seed ((P.equation bg w F φ) x) d) ((P.atHeight v) x)‖) m (𝓝 0) := by
  simp only [seed_field]
  exact (ha.vertical hg hs hp hi hv).jets k (d+2)
theorem Data.seed_defects (d k r : ℕ) (hr : k+r ≤ d+2) :
    (fun x => ‖iteratedFDeriv ℝ k (CauchyGreen.dbar (seed ((P.equation bg w F φ) x) d)) ((P.atHeight v) x)‖) =o[m] (fun x => |v x|^r) := by
  have ht := (ha.vertical hg hs hp hi hv).defects k (d+2) r hr
  simpa only [seed_field,atHeight,point_im] using ht
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.SeedJets
section -- module Hilbert16.Flags.ArcDiscs
noncomputable section
open Function Set Filter Topology Complex Metric
namespace Hilbert16.Flags
variable {β : Type} {m q : Filter β} {z : β → ℂ} {r : β → ℝ}
public def surround (m : Filter β) (z : β → ℂ) (r : β → ℝ) : Filter (β × ℂ) :=
  comap Prod.fst m ⊓ 𝓟 {p | dist p.2 (z p.1) ≤ r p.1}
namespace surround
lemma every {P : β × ℂ → Prop} :
    (∀ᶠ p in surround m z r,P p) ↔ ∀ᶠ x in m,∀ w,dist w (z x) ≤ r x → P (x,w) := by
  rw [surround,eventually_inf_principal,eventually_comap]
  constructor
  · exact fun h => h.mono (fun x hx t ht => hx (x,t) rfl ht)
  intro h
  filter_upwards [h] with x hx
  rintro ⟨x',t⟩ rfl ht
  exact hx t ht
lemma base : Tendsto Prod.fst (surround m z r) m := map_le_iff_le_comap.mpr inf_le_left
lemma mono_base (h : q ≤ m) : surround q z r ≤ surround m z r := inf_le_inf_right _ (comap_mono h)
lemma here : ∀ᶠ p in surround m z r,dist p.2 (z p.1) ≤ r p.1 := every.mpr (.of_forall fun _ _ h => h)
lemma drift (h : Tendsto r m (𝓝 0)) : Tendsto (fun p : β × ℂ => p.2-z p.1) (surround m z r) (𝓝 0) :=
  squeeze_zero_norm' (here.mono fun _ h => by rwa [dist_eq_norm] at h) (h.comp base)
lemma tilt (h : Tendsto r m (𝓝 0)) : Tendsto (fun p : β × ℂ => p.2.re-(z p.1).re) (surround m z r) (𝓝 0) :=
  continuous_re.continuousAt.tendsto.comp (drift h)
lemma height (h : Tendsto r m (𝓝 0)) (hz : Tendsto (im ∘ z) m (𝓝 0)) :
    Tendsto (fun p : β × ℂ => p.2.im) (surround m z r) (𝓝 0) := by
  have ht := (continuous_im.continuousAt.tendsto.comp (drift (z:=z) h)).add (hz.comp base)
  simpa only [comp_apply,sub_im,zero_im,sub_add_cancel,zero_add] using ht
lemma double (h : ∀ᶠ x in m,r x ≤ |(z x).im|) : ∀ᶠ p in surround m z r,|p.2.im| ≤ 2*|(z p.1).im| := by
  filter_upwards [here,base.eventually h] with x hx ht
  rw [dist_eq_norm] at hx
  have hu := (abs_im_le_norm (x.2-z x.1)).trans (hx.trans ht)
  rw [sub_im] at hu
  linarith only [hu,abs_sub_abs_le_abs_sub x.2.im (z x.1).im]
end surround
namespace Layout.ArcCenters
open Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {φ : β → ℂ → ι → ℂ} (ha : P.Data φ) (hb : P.Around φ) (v : β → ℝ)
  (hr : Tendsto r m (𝓝 0))
omit [Fintype ι] in
include hr in
lemma tilt_disc : Tendsto (re ∘ Prod.snd - P.u ∘ Prod.fst) (surround m (P.atHeight v) r) (𝓝 0) := by
  refine (surround.tilt (z:=P.atHeight v) hr).congr' (.of_forall fun x => ?_)
  simp only [atHeight,point_re,Pi.sub_apply,comp_apply]
include ha hb hr
public def Data.disc : L.ArcCenters (surround m (P.atHeight v) r) (B+1) y :=
  (ha.reindex surround.base).travel (hb.reindex surround.base) (tilt_disc v hr)
lemma Data.in_disc : (ha.disc hb v hr).Data (φ ∘ Prod.fst) ∧ (ha.disc hb v hr).Around (φ ∘ Prod.fst) :=
  ⟨Data.travels _ _ _,Around.travel _ _ _⟩
lemma Data.disc_place : (ha.disc hb v hr).atHeight (im ∘ Prod.snd) = Prod.snd := funext fun _ => point_re_im _
end Layout.ArcCenters
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.ArcDiscs
section -- module Hilbert16.Flags.TaylorTrack
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {ι : Type} {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a b : ℝ}
  {d : ι → ℂ} {f g : ι → ℝ → ℂ}
public def StripRate (l : Filter ι) (U : ι → ℝ) (a : ℝ) (f : ι → ℝ → ℂ) :=
  Rate (zone l) (U ∘ Prod.fst) a (uncurry f)
theorem StripRate.endpoint (h : StripRate l U a f) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Rate l U a (fun i => f i t) := fun q hq => (tendsto_section ht).eventually (h q hq)
theorem StripRate.mul_left (h : StripRate l U a f) (hd : Rate l U b d) :
    StripRate l U (b+a) (fun i t => d i * f i t) := by
  have hv : Rate (zone l) (U ∘ Prod.fst) b (d ∘ Prod.fst) := fun q hq => tendsto_fst.eventually (hd q hq)
  exact hv.product h (.of_forall fun _ => norm_mul_le _ _)
theorem StripRate.primitive (h : StripRate l U a g)
    (hs : ∀ᶠ q in zone l, HasDerivAt (f q.1) (g q.1 q.2) q.2) (hz : ∀ᶠ i in l, f i 0 = 0) :
    StripRate l U a f := by
  intro r hr
  apply eventually_prod_principal_iff.mpr
  filter_upwards [eventually_prod_principal_iff.mp hs,hz,eventually_prod_principal_iff.mp (h r hr)] with i hi hz hb
  intro t ht
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' (f := f i) (f' := g i) (C := Real.exp (-r*U i))
    (fun s hs => (hi s hs).hasDerivWithinAt) (fun s hs => hb s (Ico_subset_Icc_self hs)) t ht
  rw [hz,sub_zero,sub_zero] at hh
  exact hh.trans (mul_le_of_le_one_right (Real.exp_nonneg _) ht.2)
public structure TaylorTrack (l : Filter ι) (U : ι → ℝ) (d : ι → ℂ) (F : ℕ → ι → ℝ → ℂ) : Prop where
  smooth : ∀ k, ∀ᶠ q in zone l, DifferentiableAt ℝ (F k q.1) q.2
  bound : ∀ k, StripRate l U 0 (F k)
  defect : ∀ k r, StripRate l U r (fun i t => deriv (F k i) t - d i * F (k+1) i t)
namespace TaylorTrack
variable (F : ℕ → ι → ℝ → ℂ) (d : ι → ℂ)
public def table (k j : ℕ) (p : ℝ × ι) := d p.2 ^ j * F (k+j) p.2 p.1
public def rem (n k : ℕ) (i : ι) (t : ℝ) := F k i t - poly (table F d k) n (t,i)
theorem poly_next (n k : ℕ) (i : ι) (t : ℝ) :
    poly (next (table F d k)) n (t,i) = d i * poly (table F d (k+1)) n (t,i) := by
  unfold poly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [next,table,show k+(j+1)=k+1+j by omega,pow_succ',mul_assoc ,mul_smul_comm]
end TaylorTrack
end Hilbert16.Flags.TrialSegment
end
end -- module Hilbert16.Flags.TaylorTrack
section -- module Hilbert16.Flags.TaylorTrackBound
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {ι : Type} {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a b : ℝ}
  {d : ι → ℂ} {f g : ι → ℝ → ℂ}
namespace TaylorTrack
variable {F : ℕ → ι → ℝ → ℂ} (h : TaylorTrack l U d F) (hd : Rate l U b d)
include hu h hd
theorem remainder (n k : ℕ) : StripRate l U (n*b) (rem F d n k) := by
  induction n generalizing k with
  | zero =>
    have he : rem F d 0 k = F k := funext fun i => funext fun t => by simp [rem,poly]
    rw [he,Nat.cast_zero,zero_mul]; exact h.bound k
  | succ n ih =>
    have hr := (ih (k+1)).mul_left hd
    rw [show b + n*b = (↑(n+1):ℝ)*b by push_cast; ring] at hr
    let g := fun i t => (deriv (F k i) t - d i * F (k+1) i t) + d i * rem F d n (k+1) i t
    have hg : StripRate l U ((↑(n+1):ℝ)*b) g := (h.defect k _).add hr (hu.comp tendsto_fst)
    refine hg.primitive ?_ (.of_forall fun i => by simp [rem,poly_zero,table])
    filter_upwards [h.smooth k] with q hq
    let i := q.1
    let t := q.2
    have hp := poly_deriv (table F d k) n (t,i)
    rw [poly_next] at hp
    have he : deriv (F k i) t - d i * poly (table F d (k+1)) n (t,i) = g i t := by
      unfold g rem; ring
    rw [← he]
    exact hq.hasDerivAt.sub hp
public def coeff (F : ℕ → ι → ℝ → ℂ) (k : ℕ) (i : ι) := F k i 0 / k.factorial
omit hd in
theorem slow (k : ℕ) : Rate l U 0 (coeff F k) := by
  have hh := (h.bound k).endpoint (t := 0) ⟨le_rfl,zero_le_one⟩
  have ht := hh.product (Rate.const hu (k.factorial:ℂ)⁻¹) (v := fun i => F k i 0 * (k.factorial:ℂ)⁻¹)
    (.of_forall fun _ => norm_mul_le _ _)
  rw [zero_add] at ht
  exact ht.congr (.of_forall fun _ => (div_eq_mul_inv ..).symm)
theorem endpoint (n : ℕ) :
    Rate l U (n*b) ((fun i => F 0 i 1) - ∑ k ∈ Finset.range n, coeff F k * d^k) := by
  have hr := (h.remainder hu hd n 0).endpoint (t := 1) ⟨zero_le_one,le_rfl⟩
  refine hr.congr (.of_forall fun i => ?_)
  simp only [rem,poly,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]
  refine congrArg (fun s => F 0 i 1 - s) (Finset.sum_congr rfl fun j _ => ?_)
  simp only [coeff,divided,table,zero_add,one_pow,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_one]
  ring
end TaylorTrack
end Hilbert16.Flags.TrialSegment
end
end -- module Hilbert16.Flags.TaylorTrackBound
section -- module Hilbert16.Flags.TaylorSlope
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {ι : Type} {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a b : ℝ}
  {d : ι → ℂ} {f g : ι → ℝ → ℂ}
namespace TaylorTrack
variable {F : ℕ → ι → ℝ → ℂ} (h : TaylorTrack l U d F) {J : ℂ} (hJ : J ≠ 0)
  (ht : Tendsto (uncurry (F 1)) (zone l) (𝓝 J))
include h hJ ht hu
theorem displacement (he : Rate l U a (fun i => F 0 i 1 - F 0 i 0)) : Rate l U a d := by
  have hpos : 0 < ‖J‖ := norm_pos_iff.mpr hJ
  have hs : ∀ᶠ q in zone l, ‖F 1 q.1 q.2 - J‖ ≤ ‖J‖/2 := by
    have h' := (ht.sub_const J).norm
    rw [sub_self,norm_zero] at h'
    exact h'.eventually (eventually_le_nhds (half_pos hpos))
  intro r hr
  obtain ⟨s,hr',hs'⟩ := exists_between hr
  have he' := (Real.tendsto_exp_atTop.comp (hu.const_mul_atTop (sub_pos.mpr hr'))).eventually_ge_atTop (4/‖J‖)
  filter_upwards [eventually_prod_principal_iff.mp (h.smooth 0),eventually_prod_principal_iff.mp hs,
    eventually_prod_principal_iff.mp (h.defect 0 a s hs'),he s hs',he'] with i hi hs hd he hh
  let p := d i * J
  let g := fun t => F 0 i t - t • p
  have hg (t) (h : t ∈ Icc (0:ℝ) 1) : HasDerivAt g (deriv (F 0 i) t - p) t := by
    have q : HasDerivAt g (deriv (F 0 i) t - (1:ℝ) • p) t :=
       (hi t h).hasDerivAt.sub ((hasDerivAt_id' t).smul_const p)
    rwa [one_smul] at q
  have hb (t) (h : t ∈ Icc (0:ℝ) 1) : ‖deriv (F 0 i) t - p‖ ≤ Real.exp (-s*U i) + ‖d i‖ * (‖J‖/2) := by
    rw [show deriv (F 0 i) t - p = (deriv (F 0 i) t - d i * F 1 i t) + d i * (F 1 i t - J) by unfold p; ring]
    refine (norm_add_le _ _).trans (add_le_add (hd t h) ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hs t h) (norm_nonneg _)
  have hk := norm_image_sub_le_of_norm_deriv_le_segment' (fun t h => (hg t h).hasDerivWithinAt)
    (fun t h => hb t (Ico_subset_Icc_self h)) 1 (right_mem_Icc.mpr zero_le_one)
  simp only [g,one_smul,zero_smul,sub_zero,mul_one] at hk
  rw [sub_right_comm] at hk
  have hm : ‖d i‖ * ‖J‖ ≤ 4 * Real.exp (-s*U i) := by
    have hl := norm_sub_norm_le p (F 0 i 1 - F 0 i 0)
    rw [norm_sub_rev p,show ‖p‖ = ‖d i‖ * ‖J‖ from norm_mul _ _] at hl
    linarith
  calc
    ‖d i‖ ≤ 4 * Real.exp (-s*U i) / ‖J‖ := (le_div_iff₀ hpos).mpr hm
    _ = (4/‖J‖) * Real.exp (-s*U i) := by ring
    _ ≤ Real.exp ((s-r)*U i) * Real.exp (-s*U i) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = Real.exp (-r*U i) := by rw [← Real.exp_add]; congr 1; ring
end TaylorTrack
end Hilbert16.Flags.TrialSegment
end
end -- module Hilbert16.Flags.TaylorSlope
section -- module Hilbert16.Flags.DirectionalTracks
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {ι : Type} {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a b : ℝ}
  {d : ι → ℂ} {f g : ι → ℝ → ℂ}
open Complex CauchyGreen
variable {c : ι → ℂ} {H : ℕ → ι → ℂ → ℂ}
public def chord (c d : ι → ℂ) (i : ι) (t : ℝ) : ℂ := c i + t • d i
public def rows (c d : ι → ℂ) (H : ℕ → ι → ℂ → ℂ) (k : ℕ) (i : ι) (t : ℝ) :=
  H k i (chord c d i t)
theorem direction_eq (F : ℂ → ℂ) (z w : ℂ) :
    fderiv ℝ F z w = w * fderiv ℝ F z 1 + (star w - w) * dbar F z := by
  have he : w = w.re • (1:ℂ) + w.im • I := by simp [real_smul,re_add_im]
  nth_rw 1 [he]
  rw [map_add,map_smul,map_smul]
  unfold dbar
  apply Complex.ext <;> simp [real_smul,mul_re,mul_im] <;> ring
theorem rows_deriv (k : ℕ) (i : ι) (t : ℝ)
    (h : DifferentiableAt ℝ (H k i) (chord c d i t)) :
    HasDerivAt (rows c d H k i) (fderiv ℝ (H k i) (chord c d i t) (d i)) t := by
  have ht := ((hasDerivAt_id' t).smul_const (d i)).const_add (c i)
  rw [one_smul] at ht
  exact h.hasFDerivAt.comp_hasDerivAt _ ht
public structure Directional (l : Filter ι) (U : ι → ℝ) (c d : ι → ℂ)
    (H : ℕ → ι → ℂ → ℂ) : Prop where
  diff : ∀ k, ∀ᶠ q in zone l, DifferentiableAt ℝ (H k q.1) (chord c d q.1 q.2)
  bound : ∀ k, StripRate l U 0 (rows c d H k)
  jac : ∀ k r, StripRate l U r (fun i t =>
    fderiv ℝ (H k i) (chord c d i t) 1 - rows c d H (k+1) i t)
  bar : ∀ k r, StripRate l U r (fun i t => dbar (H k i) (chord c d i t))
include hu in
theorem Directional.track (h : Directional l U c d H) (hd : Rate l U 0 d) :
    TaylorTrack l U d (rows c d H) := by
  have hs : Rate l U 0 (fun i => star (d i)) := hd.of_le (.of_forall fun _ => by simp)
  have hr : Rate l U 0 (fun i => star (d i) - d i) := by
    simpa only [sub_eq_add_neg] using hs.add hd.neg hu
  refine ⟨fun k => (h.diff k).mono fun q hq => (rows_deriv k q.1 q.2 hq).differentiableAt,
    h.bound, fun k r => ?_⟩
  have he := ((h.jac k r).mul_left hd).add ((h.bar k r).mul_left hr) (hu.comp tendsto_fst)
  rw [zero_add] at he
  refine he.congr ?_
  filter_upwards [h.diff k] with q hq
  dsimp only [uncurry]
  rw [(rows_deriv k q.1 q.2 hq).deriv,direction_eq (H k q.1) _ (d q.1)]
  ring
end Hilbert16.Flags.TrialSegment
end
end -- module Hilbert16.Flags.DirectionalTracks
section -- module Hilbert16.Flags.ScalarWaves
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
public abbrev ScalarArray (R : Type) := Exponent 1 → ℕ → R
variable (C : ScalarArray R) (H : R)
public def packet (w : List Unit) : Series 1 R := by
  classical
  refine Series.ofCoeff (fun p => if p ∈ S.M then C p w.length else 0) (S.tree.mono ?_)
  intro p hp
  by_contra! hn
  exact hp (if_neg hn)
theorem packet_on (w) : S.On (S.packet C w) := by
  classical
  intro p hp
  by_contra! hn
  exact hp (if_neg hn)
theorem packet_coeff (w) {p} (hp : p ∈ S.M) : (S.packet C w).coeff p = C p w.length := by
  classical exact if_pos hp
public def restArray (C : ScalarArray R) (H : R) : ScalarArray R :=
  fun p k => if p = 0 ∧ k < 2 then 0 else H * C p k
public def scalarTerms (_ : Unit) := S.packet (restArray C H)
theorem terms_regular : S.Regular (S.scalarTerms C H) :=
  ⟨fun _ w => S.packet_on _ w,fun _ => by simp [scalarTerms,packet_coeff _ _ _ S.M.zero_mem,restArray],
    fun _ _ => by simp [scalarTerms,packet_coeff _ _ _ S.M.zero_mem,restArray]⟩
public def jump := S.implicitRoot (1 : Matrix Unit Unit R) (S.scalarTerms C H)
public def output (E : ScalarArray R) := S.evaluate (S.packet E) (S.jump C H)
theorem jump_pos (i) : S.Increment (S.jump C H i) := S.implicitRoot_increment _ _ _
theorem output_on (E) : S.On (S.output C H E) := S.evaluate_on _ _
theorem output_zero (E) : (S.output C H E).coeff 0 = E 0 0 := by
  rw [output,S.coeff_evaluate_zero (S.packet_on _) (S.jump_pos _ _),S.packet_coeff _ _ S.M.zero_mem]
  rfl
theorem sum_short_scalar (C : ℕ → T) (N : ℕ) (d : T) :
    (∑ w ∈ short Unit N, C w.length * (w.map (fun _ => d)).prod) = ∑ k ∈ Finset.range N, C k * d^k := by
  have he (w : List Unit) : w = List.replicate w.length () := by
    induction w with
    | nil => rfl
    | cons a w ih => simpa [List.replicate_succ] using congrArg (List.cons ()) ih
  refine Finset.sum_bij (fun w _ => w.length) (fun _ h => Finset.mem_range.mpr (mem_short.mp h)) ?_ ?_ ?_
  · intro u _ v _ h; rw [he u,he v,h]
  · intro k hk; exact ⟨List.replicate k (),by simpa using hk,List.length_replicate ..⟩
  intro u _; rw [he u]; simp
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarWaves
section -- module Hilbert16.Flags.ScalarModel
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
variable (φ : R →+* T) (χ : Multiplicative (Exponent 1) →* T) (C : ScalarArray R)
  (H : R) (κ : ℝ) (N : ℕ) (d : T)
public def waveSum := ∑ p ∈ S.below κ, (∑ k ∈ Finset.range N, φ (C p k) * d^k) * χ (.ofAdd p)
theorem waveSum_words : S.waveSum φ χ C κ N d =
    ∑ w ∈ short Unit N, S.value φ χ κ (S.packet C w) * (w.map fun _ => d).prod := by
  unfold waveSum
  simp_rw [value_eq,Finset.sum_mul]
  rw [Finset.sum_comm (s := short Unit N)]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [S.packet_coeff C _ (S.mem_below.mp hp).1,mul_right_comm _ (χ _) _,← Finset.sum_mul]
  rw [sum_short_scalar (fun k => φ (C p k))]
theorem rest_sum (hκ : 0 < κ) (hN : 1 < N) :
    S.waveSum φ χ (restArray C H) κ N d =
      φ H * (S.waveSum φ χ C κ N d - φ (C 0 0) - φ (C 0 1) * d) := by
  classical
  have h₀ : (0:Exponent 1) ∈ S.below κ := S.mem_below.mpr ⟨S.M.zero_mem,hκ⟩
  have ht (p) (k) : φ (restArray C H p k) * d^k = φ H *
      (φ (C p k) * d^k - (if p = 0 then if k = 0 then φ (C 0 0) else 0 else 0)
       - (if p = 0 then if k = 1 then φ (C 0 1)*d else 0 else 0)) := by
    by_cases hp : p = 0
    · subst p
      rcases k with _|_|k <;> simp [restArray,mul_assoc]
    simp [restArray,hp,mul_assoc]
  unfold waveSum
  simp_rw [ht,← Finset.mul_sum,mul_assoc,← Finset.mul_sum]
  simp [Finset.sum_sub_distrib,sub_mul,ite_mul,h₀,hN,show 0<N by omega]
theorem scalar_model (hκ : 0 < κ) (hN : 1 < N) (i : Unit) :
    S.model φ χ κ 1 (S.scalarTerms C H) (short Unit N) (fun _ => d) i =
      d + φ H * (S.waveSum φ χ C κ N d - φ (C 0 0) - φ (C 0 1)*d) := by
  rw [model,Grade.polyValue,map_one,Matrix.one_mulVec,← S.rest_sum φ χ C H κ N d hκ hN,S.waveSum_words]
  rfl
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarModel
section -- module Hilbert16.Flags.ScalarBounds
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
public def TaylorIn (A : Subring R) (C : ScalarArray R) (κ : ℝ) (N : ℕ) :=
  ∀ p ∈ S.below κ, ∀ k < N, C p k ∈ A
variable {S} {C : ScalarArray R} {A : Subring R} {H : R} {κ : ℝ} {N : ℕ}
theorem TaylorIn.packet (h : S.TaylorIn A C κ N) :
    ∀ w ∈ short Unit N, ∀ p ∈ S.below κ, (S.packet C w).coeff p ∈ A := by
  intro w hw p hp
  rw [S.packet_coeff C w (S.mem_below.mp hp).1]
  exact h p hp _ (mem_short.mp hw)
theorem TaylorIn.rest (h : S.TaylorIn A C κ N) (hi : H ∈ A) : S.TaylorIn A (restArray C H) κ N := by
  intro p hp k hk
  unfold restArray; split
  · exact A.zero_mem
  exact A.mul_mem hi (h p hp k hk)
theorem scalar_inverse_mem (A : Subring R) (i j : Unit) : (1 : Matrix Unit Unit R)⁻¹ i j ∈ A := by
  rw [inv_one,Subsingleton.elim j i,Matrix.one_apply_eq]; exact A.one_mem
theorem TaylorIn.jump (hc : S.TaylorIn A C κ N) (hi : H ∈ A) (hw : S.budget Unit κ ⊆ short Unit N) :
    ∀ i, ∀ p ∈ S.below κ, (S.jump C H i).coeff p ∈ A :=
  S.implicitRoot_mem A _ _ (S.terms_regular _ _) hw (scalar_inverse_mem A) (fun _ => (hc.rest hi).packet)
theorem TaylorIn.output {E : ScalarArray R} (hc : S.TaylorIn A C κ N) (hi : H ∈ A) (he : S.TaylorIn A E κ N)
    (hw : S.budget Unit κ ⊆ short Unit N) : ∀ p ∈ S.below κ, (S.output C H E).coeff p ∈ A := by
  intro p hp
  rw [Spectrum.output,← S.coeff_polynomial (S.packet_on E) (S.jump_pos C H) hw (S.mem_below.mp hp).2]
  exact S.polynomial_mem _ _ A he.packet (hc.jump hi hw) p
variable (S)
variable (G : Grade T) {φ : R →+* T} {χ : Multiplicative (Exponent 1) →* T}
    {C E : ScalarArray R} {H : R} {κ : ℝ} {N : ℕ} {d : T} {a b : ℝ}
    (hz : ∀ p, G.holds p.head (χ (.ofAdd p)))
    (hc : S.TaylorIn (G.slow φ) C κ N) (hi : H ∈ G.slow φ)
    (hw : S.budget Unit κ ⊆ short Unit N)
include hz hc hi in
theorem scalar_bounds : S.Bounds G φ χ κ (1 : Matrix Unit Unit R) (S.scalarTerms C H) (short Unit N) := by
  refine ⟨hz,?_,scalar_inverse_mem _,fun _ => (hc.rest hi).packet⟩
  intro i j; rw [Subsingleton.elim j i,Matrix.one_apply_eq]; exact (G.slow φ).one_mem
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarBounds
section -- module Hilbert16.Flags.ScalarCompare
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
variable (G : Grade T) {φ : R →+* T} {χ : Multiplicative (Exponent 1) →* T}
    {C E : ScalarArray R} {H : R} {κ : ℝ} {N : ℕ} {d : T} {a b : ℝ}
    (hz : ∀ p, G.holds p.head (χ (.ofAdd p)))
    (hc : S.TaylorIn (G.slow φ) C κ N) (hi : H ∈ G.slow φ)
    (hw : S.budget Unit κ ⊆ short Unit N)
variable (hκ : 0 < κ) (hN : 1 < N) (hb : 0 < b) (ha : a ≤ κ)
    (hd : G.holds b d) (hu : G.holds a (φ (C 0 0)))
    (hv : G.holds a (1 - φ H * φ (C 0 1)))
    (hf : G.holds a (S.waveSum φ χ C κ N d))
include hz hc hi hw hκ hN hb ha hd hu hv hf
theorem scalar_compare (i : Unit) : G.holds a (d - S.value φ χ κ (S.jump C H i)) := by
  have hh := S.scalar_bounds G hz hc hi
  apply S.compare_frozen (S.terms_regular C H) hw (by simp) hh hb ha (fun _ => hd) _ i
  intro i
  rw [S.scalar_model φ χ C H κ N d hκ hN,
    show d + φ H * (S.waveSum φ χ C κ N d - φ (C 0 0) - φ (C 0 1) * d) =
      φ H * (S.waveSum φ χ C κ N d - φ (C 0 0)) + (1 - φ H * φ (C 0 1)) * d by ring]
  exact G.add (G.left hi (G.sub hf hu)) (G.right hv (G.weaken hd hb.le))
theorem output_compare (he : S.TaylorIn (G.slow φ) E κ N) :
    G.holds a (S.waveSum φ χ E κ N d - S.value φ χ κ (S.output C H E)) := by
  have hj := S.jump_pos C H
  have hh := S.scalar_bounds G hz hc hi
  let x := fun i => S.value φ χ κ (S.jump C H i)
  have h₀ (p) (hp : p ∈ S.below κ) : 0 ≤ p.head :=
    le_of_not_gt fun hlt => (S.nonneg (S.mem_below.mp hp).1).not_gt (head_lt_head.mp hlt)
  have hx (i) : G.holds 0 (x i) := S.value_bound hh (hc.jump hi hw i) (fun p hp _ => h₀ p hp)
  have hd' (i) : G.holds a ((fun _ : Unit => d) i - x i) :=
    S.scalar_compare G hz hc hi hw hκ hN hb ha hd hu hv hf i
  let v := fun w => S.value φ χ κ (S.packet E w)
  have hs : G.holds a (S.waveSum φ χ E κ N d - ∑ w ∈ short Unit N,v w * (w.map x).prod) := by
    rw [waveSum_words,← Finset.sum_sub_distrib]
    apply G.sum
    intro w hw'
    rw [← mul_sub]
    exact G.left (S.value_bound hh (he.packet w hw') (fun p hp _ => h₀ p hp))
      (G.difference (fun _ => G.weaken hd hb.le) hx hd' w)
  have ht := S.subst_bound (S.packet E) (S.jump C H) φ χ G (S.packet_on E) hj hw hz he.packet (hc.jump hi hw)
  have hg := G.add hs (G.weaken ht ha)
  rwa [sub_add_sub_cancel] at hg
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarCompare
section -- module Hilbert16.Flags.ScalarTrial
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
variable (G : Grade T) (φ : R →+* T) (χ : Multiplicative (Exponent 1) →* T)
  (d : T) (b : ℝ) (K : T) (C : ScalarArray R)
public structure ScalarTrial (row : Exponent 1 → T) : Prop where
  tail : ∀ κ > 0, G.holds κ (K - ∑ p ∈ S.below κ, row p * χ (.ofAdd p))
  coeff : ∀ p ∈ S.M, ∀ k, C p k ∈ G.slow φ
  taylor : ∀ p ∈ S.M, ∀ n : ℕ, 0 < n → G.holds (n*b) (row p - ∑ k ∈ Finset.range n, φ (C p k) * d^k)
namespace ScalarTrial
variable {S G φ χ d b K C} {row : Exponent 1 → T} (h : S.ScalarTrial G φ χ d b K C row)
    (hz : ∀ p, G.holds p.head (χ (.ofAdd p))) {κ : ℝ} {N : ℕ}
include h
theorem finite : S.TaylorIn (G.slow φ) C κ N :=
  fun p hp k _ => h.coeff p (S.mem_below.mp hp).1 k
include hz in
theorem residual (hκ : 0 < κ) (hN : 0 < N) (hn : κ ≤ N*b) :
    G.holds κ (K - S.waveSum φ χ C κ N d) := by
  have hs : G.holds κ ((∑ p ∈ S.below κ, row p * χ (.ofAdd p)) - S.waveSum φ χ C κ N d) := by
    rw [waveSum,← Finset.sum_sub_distrib]
    apply G.sum
    intro p hp
    rw [← sub_mul]
    have hp' := (S.mem_below.mp hp).1
    have ht : 0 ≤ p.head := le_of_not_gt fun he => (S.nonneg hp').not_gt (head_lt_head.mp he)
    exact G.right (G.weaken (h.taylor p hp' N hN) hn) (G.weaken (hz p) ht)
  simpa only [sub_add_sub_cancel] using G.add (h.tail κ hκ) hs
end ScalarTrial
public structure ScalarPivot (inv : R) (row : Exponent 1 → T)  : Prop extends S.ScalarTrial G φ χ d b K C row where
  waves : ∀ p, G.holds p.head (χ (.ofAdd p))
  pos : 0 < b
  near : G.holds b d
  slow : inv ∈ G.slow φ
  flat : ∀ a, G.holds a K
  solved : ∀ a, G.holds a (φ (C 0 0))
  regular : ∀ a, G.holds a (1 - φ inv * φ (C 0 1))
namespace ScalarPivot
variable {S G φ χ d b K C} {H : R} {row : Exponent 1 → T} (h : S.ScalarPivot G φ χ d b K C H row)
    {F : T} {E : ScalarArray R} {other : Exponent 1 → T}
    (he : S.ScalarTrial G φ χ d b F E other) {κ : ℝ} (hκ : 0 < κ)
include h hκ
theorem small {N : ℕ} (hN : 1 < N) (hn : κ ≤ N*b) : G.holds κ (S.waveSum φ χ C κ N d) := by
  simpa only [sub_sub_cancel] using G.sub (h.flat κ) (h.toScalarTrial.residual h.waves hκ (by omega) hn)
theorem variation : G.holds κ (d - S.value φ χ κ (S.jump C H ())) := by
  obtain ⟨N,hN,hn,hW⟩ := choose_order (S.budget Unit κ) κ b h.pos
  exact S.scalar_compare G h.waves h.toScalarTrial.finite h.slow hW hκ hN h.pos le_rfl h.near
    (h.solved κ) (h.regular κ) (h.small hκ hN hn) ()
include he in
theorem evaluation : G.holds κ (F - S.value φ χ κ (S.output C H E)) := by
  obtain ⟨N,hN,hn,hW⟩ := choose_order (S.budget Unit κ) κ b h.pos
  have ht := S.output_compare G h.waves h.toScalarTrial.finite h.slow hW hκ hN h.pos le_rfl h.near
    (h.solved κ) (h.regular κ) (h.small hκ hN hn) he.finite
  simpa only [sub_add_sub_cancel] using G.add (he.residual h.waves hκ (by omega) hn) ht
end ScalarPivot
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarTrial
section -- module Hilbert16.Flags.ScalarRates
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
open Transfer
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
public def valueGrade : Grade (ι → ℂ) where
  holds a t := Implicit.Rate l (Complex.re ∘ Z) a t
  weaken := Implicit.Rate.weaken
  zero _ := .zero (.of_forall fun _ => rfl)
  one := .const hz 1
  add h k := h.add k hz
  neg h := h.neg
  mul h k := h.product k (.of_forall fun _ => norm_mul_le _ _)
theorem frozen_value (p : Exponent 1) : (valueGrade hz).holds p.head (JetRate.character Z (.ofAdd p)) := by
  intro a ha
  filter_upwards [hz.eventually_ge_atTop 0] with i hi
  change ‖Complex.exp (-(p.head:ℂ) * Z i)‖ ≤ _
  rw [Complex.norm_exp,Real.exp_le_exp]
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_right (neg_le_neg ha.le) hi
public def realSupport : Support := ⟨head '' (S.M : Set (Exponent 1)),S.tree.1⟩
theorem mem_realSupport {p : ℝ} : p ∈ S.realSupport.set ↔ rate p ∈ S.M := by
  constructor
  · rintro ⟨t,ht,rfl⟩; rwa [rate_head]
  exact fun h => ⟨rate p,h,rfl⟩
theorem realSupport_nonneg : S.realSupport.set ⊆ Ici 0 :=
  fun _ h => le_of_not_gt fun ht => (S.nonneg (S.mem_realSupport.mp h)).not_gt (head_lt_head.mp ht)
public def ofRealSupport (D : Support) (hd : D.set ⊆ Ici 0) : Spectrum 1 :=
  generate (rate '' D.set) ⟨D.finite.mono (by rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩; exact hp),fun _ => trivial⟩
    (by rintro _ ⟨p,hp,rfl⟩; exact le_of_not_gt fun h => (show 0 ≤ p from hd hp).not_gt (head_lt_head.mpr h))
theorem include_support (D : Support) (hd : D.set ⊆ Ici 0) : D.set ⊆ (ofRealSupport D hd).realSupport.set :=
  fun p hp => (mem_realSupport _).mpr (AddSubmonoid.subset_closure ⟨p,hp,rfl⟩)
public def before (κ : ℝ) := (S.below κ).image head
@[simp] theorem mem_before {p κ} : p ∈ S.before κ ↔ p ∈ S.realSupport.set ∧ p < κ := by
  rw [before,Finset.mem_image]
  exact ⟨fun ⟨t,ht,he⟩ => he ▸ ⟨⟨_,(S.mem_below.mp ht).1,rfl⟩,(S.mem_below.mp ht).2⟩,
    fun ⟨hp,ht⟩ => ⟨rate p,S.mem_below.mpr ⟨S.mem_realSupport.mp hp,ht⟩,rfl⟩⟩
theorem sum_before (F : ℝ → T) (κ : ℝ) : ∑ t ∈ S.before κ,F t = ∑ p ∈ S.below κ,F p.head :=
  Finset.sum_image (fun _ _ _ _ hp => by simpa using congrArg rate hp)
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarRates
section -- module Hilbert16.Flags.ScalarTail
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
open Transfer
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
theorem before_cut {r : ℝ} : ∃ κ > r, S.before κ = S.realSupport.cut r := by
  obtain ⟨κ,hκ,he⟩ := S.realSupport.right_gap r
  refine ⟨κ,hκ,Finset.ext fun p => ?_⟩
  simp only [S.mem_before,Support.mem_cut]
  exact ⟨fun h => Support.mem_cut.mp (he ▸ Support.mem_cut.mpr ⟨h.1,h.2.le⟩),fun h => ⟨h.1,h.2.trans_lt hκ⟩⟩
public def AllValues (G : Grade T) (A : T) (row : ℝ → T) :=
  ∀ κ > 0,G.holds κ (A - ∑ p ∈ S.before κ,row p)
variable {S} {A : ι → ℂ} {row : ℝ → ι → ℂ}
    (hr : ∀ p ∈ S.realSupport.set, (valueGrade hz).holds p (row p))
include hz hr
theorem transitions_all {U : Support} (hu : U.set ⊆ S.realSupport.set) (he : ∀ p ∉ U.set, row p = 0)
    (h : Support.Transitions l (Complex.re ∘ Z) A U row) : S.AllValues (valueGrade hz) A row := by
  intro κ _
  let G := valueGrade hz
  have hm : G.holds κ (A - ∑ p ∈ S.realSupport.cut κ,row p) := by
    have ht : ∑ p ∈ U.cut κ,row p = ∑ p ∈ S.realSupport.cut κ,row p := by
      refine Finset.sum_subset ?_ ?_
      · intro p hp
        exact Support.mem_cut.mpr ⟨hu (Support.mem_cut.mp hp).1,(Support.mem_cut.mp hp).2⟩
      intro p hp hn
      exact he p fun hf => hn (Support.mem_cut.mpr ⟨hf,(Support.mem_cut.mp hp).2⟩)
    rw [← ht]
    exact Implicit.Rate.of_estimate (h κ) hz
  by_cases hκ : κ ∈ S.realSupport.set
  · have hh : S.realSupport.cut κ = insert κ (S.before κ) := by
      ext p; simp only [Support.mem_cut,Finset.mem_insert,mem_before,le_iff_lt_or_eq]; grind
    rw [hh,Finset.sum_insert (by simp)] at hm
    have ht := G.add hm (hr κ hκ)
    rwa [show A - (row κ + ∑ p ∈ S.before κ,row p) + row κ = A - ∑ p ∈ S.before κ,row p by abel] at ht
  have hh : S.realSupport.cut κ = S.before κ := by
    ext p; simp only [Support.mem_cut,mem_before,le_iff_lt_or_eq]; grind
  rwa [hh] at hm
theorem AllValues.transitions (h : S.AllValues (valueGrade hz) A row) :
    Support.Transitions l (Complex.re ∘ Z) A S.realSupport row := by
  intro r
  let G := valueGrade hz
  have toEstimate {f : ι → ℂ} {a : ℝ} (hf : G.holds a f) (ht : r < a) :
      Expansion.Estimate l (Complex.re ∘ Z) f r := ⟨0,by simpa only [zero_sub,neg_mul] using hf r ht⟩
  rcases le_or_gt 0 r with ht|ht
  · obtain ⟨κ,hκ,he⟩ := S.before_cut (r := r)
    rw [← he]
    exact toEstimate (h κ (ht.trans_lt hκ)) hκ
  have he : S.realSupport.cut r = ∅ := by
    ext p; simp only [Support.mem_cut,Finset.notMem_empty,iff_false,not_and]
    exact fun hp => (ht.trans_le (S.realSupport_nonneg hp)).not_ge
  rw [he,Finset.sum_empty,sub_zero]
  have hu : G.holds 0 (∑ p ∈ S.before 1,row p) :=
    G.sum fun p hp => G.weaken (hr p (S.mem_before.mp hp).1) (S.realSupport_nonneg (S.mem_before.mp hp).1)
  exact toEstimate (by simpa using G.add (G.weaken (h 1 zero_lt_one) zero_le_one) hu) ht
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarTail
section -- module Hilbert16.Flags.ScalarRead
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
open Transfer
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
public def weighted (Z : ι → ℂ) (v : ℝ → ι → ℂ) (p : ℝ) := v p * JetRate.character Z (.ofAdd (rate p))
variable (φ : R →+* (ι → ℂ)) {d : ι → ℂ} {b : ℝ} {C E : ScalarArray R}
    {K F : ι → ℂ} {H : R} {v w : ℝ → ι → ℂ}
include hz in
theorem read_trial {D : Support} (hd : D.set ⊆ S.realSupport.set) (he : ∀ p ∉ D.set, v p = 0)
    (hv : Support.Transitions l (Complex.re ∘ Z) F D (weighted Z v))
    (hc : ∀ p ∈ S.M, ∀ k, Implicit.Rate l (Complex.re ∘ Z) 0 (φ (C p k)))
    (ht : ∀ p ∈ S.M, ∀ n : ℕ, 0 < n →
      Implicit.Rate l (Complex.re ∘ Z) (n*b) (v p.head - ∑ k ∈ Finset.range n, φ (C p k) * d^k)) :
    S.ScalarTrial (valueGrade hz) φ (JetRate.character Z) d b F C (v ∘ head) := by
  refine ⟨?_,hc,ht⟩
  have hu := hv.orders (hz.eventually_ge_atTop 0)
  have hh : ∀ p ∉ D.set, weighted Z v p = 0 := fun p hp => by rw [weighted,he p hp,zero_mul]
  have hr (p : ℝ) (_ : p ∈ S.realSupport.set) : (valueGrade hz).holds p (weighted Z v p) := by
    by_cases hp : p ∈ D.set
    · intro a ha
      obtain ⟨q,hq,hq'⟩ := exists_between ha
      exact (hu p hp q hq').absorb hz hq
    rw [hh p hp]; exact (valueGrade hz).zero p
  intro κ hκ
  have h := transitions_all hz hr hd hh hv κ hκ
  rw [S.sum_before] at h
  simpa only [weighted,rate_head,comp_apply] using h
public def readCoeff (φ : R →+* T) (x : Series 1 R) (t : ℝ) := φ (x.coeff (rate t))
include hz in
theorem read_value (A : Series 1 R)
    (hc : ∀ p ∈ S.M, A.coeff p ∈ (valueGrade hz).slow φ)
    (hv : ∀ κ > 0, (valueGrade hz).holds κ (F - S.value φ (JetRate.character Z) κ A)) :
    Support.Transitions l (Complex.re ∘ Z) F S.realSupport (weighted Z (readCoeff φ A)) := by
  apply AllValues.transitions hz
  · intro p hp
    exact (valueGrade hz).left (hc _ (S.mem_realSupport.mp hp)) (frozen_value hz (rate p))
  intro κ hκ
  rw [S.sum_before]
  simpa only [value_eq,weighted,readCoeff,rate_head] using hv κ hκ
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarRead
section -- module Hilbert16.Flags.ScalarOutput
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
variable {S} {A : Subring R} {C E : ScalarArray R} {H : R}
  (hc : ∀ p ∈ S.M, ∀ k, C p k ∈ A) (hi : H ∈ A)
  (he : ∀ p ∈ S.M, ∀ k, E p k ∈ A)
include hc hi in
theorem jump_mem (p) (hp : p ∈ S.M) : (S.jump C H ()).coeff p ∈ A := by
  obtain ⟨N,_,_,hW⟩ := choose_order (S.budget Unit (p.head+1)) 0 1 zero_lt_one
  have h : S.TaylorIn A C (p.head+1) N := fun p hp k _ => hc p (S.mem_below.mp hp).1 k
  exact h.jump hi hW () p (S.mem_below.mpr ⟨hp,lt_add_one _⟩)
include hc hi he in
theorem output_mem (p) (hp : p ∈ S.M) : (S.output C H E).coeff p ∈ A := by
  obtain ⟨N,_,_,hW⟩ := choose_order (S.budget Unit (p.head+1)) 0 1 zero_lt_one
  have h : S.TaylorIn A C (p.head+1) N := fun p hp k _ => hc p (S.mem_below.mp hp).1 k
  exact h.output hi (fun p hp k _ => he p (S.mem_below.mp hp).1 k) hW p (S.mem_below.mpr ⟨hp,lt_add_one _⟩)
open Transfer
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
variable {hz} {φ : R →+* (ι → ℂ)} {d : ι → ℂ} {b : ℝ}
    {K F : ι → ℂ} {v w : Exponent 1 → ι → ℂ}
    (h : S.ScalarPivot (valueGrade hz) φ (JetRate.character Z) d b K C H v)
    (f : S.ScalarTrial (valueGrade hz) φ (JetRate.character Z) d b F E w)
include h
theorem ScalarPivot.transition :
    Support.Transitions l (Complex.re ∘ Z) d S.realSupport (weighted Z (readCoeff φ (S.jump C H ()))) :=
  S.read_value hz φ _ (jump_mem h.coeff h.slow) (fun _ hκ => h.variation hκ)
include f in
theorem ScalarPivot.read_output :
    Support.Transitions l (Complex.re ∘ Z) F S.realSupport (weighted Z (readCoeff φ (S.output C H E))) :=
  S.read_value hz φ _ (output_mem h.coeff h.slow f.coeff) (fun _ hκ => h.evaluation f hκ)
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarOutput
section -- module Hilbert16.Flags.ScalarTracks
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
open Transfer
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
variable (φ : R →+* (ι → ℂ)) {d : ι → ℂ} {b : ℝ} {C E : ScalarArray R}
    {K F : ι → ℂ} {H : R} {v w : ℝ → ι → ℂ}
public structure ScalarTrack (p : ℝ) (d : ι → ℂ) (v : ℝ → ι → ℂ) (C : ScalarArray R) where
  values : ℕ → ι → ℝ → ℂ
  valid : TaylorTrack l (Complex.re ∘ Z) d values
  child : ∀ k a, (valueGrade hz).holds a (TaylorTrack.coeff values k - φ (C (rate p) k))
  parent : ∀ a, (valueGrade hz).holds a (v p - fun i => values 0 i 1)
variable {hz φ} {p : ℝ}
namespace ScalarTrack
variable (j : ScalarTrack hz φ p d v C)
include j
theorem slow (k : ℕ) : (valueGrade hz).holds 0 (φ (C (rate p) k)) := by
  have hh := (valueGrade hz).sub (j.valid.slow hz k) (j.child k 0)
  rwa [sub_sub_cancel] at hh
theorem taylor (hb : 0 ≤ b) (hd : Implicit.Rate l (Complex.re ∘ Z) b d) (n : ℕ) :
    (valueGrade hz).holds (n*b) (v p - ∑ k ∈ Finset.range n, φ (C (rate p) k) * d^k) := by
  let G := valueGrade hz
  have hp (k : ℕ) : G.holds 0 (d^k) := by
    induction k with
    | zero => simpa only [pow_zero] using G.one
    | succ k ih => rw [pow_succ]; exact G.left ih (hd.weaken hb)
  have hc : G.holds (n*b) (∑ k ∈ Finset.range n, (TaylorTrack.coeff j.values k - φ (C (rate p) k)) * d^k) :=
    G.sum fun k _ => G.right (j.child k _) (hp k)
  have hh := G.add (G.add (j.parent (n*b)) (j.valid.endpoint hz hd n)) hc
  simpa only [sub_mul,Finset.sum_sub_distrib,sub_add_sub_cancel] using hh
end ScalarTrack
theorem track_trial {D : Support} (hD : D.set ⊆ S.realSupport.set) (he : ∀ p ∉ D.set, v p = 0)
    (hv : Support.Transitions l (Complex.re ∘ Z) F D (weighted Z v))
    (hb : 0 ≤ b) (hd : Implicit.Rate l (Complex.re ∘ Z) b d)
    (hj : ∀ p ∈ S.realSupport.set, Nonempty (ScalarTrack hz φ p d v C)) :
    S.ScalarTrial (valueGrade hz) φ (JetRate.character Z) d b F C (v ∘ head) := by
  apply S.read_trial hz φ hD he hv
  · intro p hp k
    obtain ⟨j⟩ := hj p.head ⟨p,hp,rfl⟩
    have ht := j.slow k
    rw [rate_head] at ht; exact ht
  intro p hp n _
  obtain ⟨j⟩ := hj p.head ⟨p,hp,rfl⟩
  have ht := j.taylor hb hd n
  rw [rate_head] at ht; exact ht
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarTracks
section -- module Hilbert16.Flags.ScalarStart
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
open Transfer
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
variable (φ : R →+* (ι → ℂ)) {d : ι → ℂ} {b : ℝ} {C E : ScalarArray R}
    {K F : ι → ℂ} {H : R} {v w : ℝ → ι → ℂ}
variable {D : Support} (hD : D.set ⊆ Ici 0)
    (he : ∀ p ∉ D.set, v p = 0) (hv : Support.Transitions l (Complex.re ∘ Z) K D (weighted Z v))
include hz hD he hv
theorem scalar_begin {a : ℝ} (hgap : D.cut a = D.cut 0) :
    (valueGrade hz).holds a (K - v 0) := by
  have ht : ∑ t ∈ D.cut 0, weighted Z v t = v 0 := by
    rw [Finset.sum_eq_single 0]
    · simp [weighted]
    · intro p hp hn
      obtain ⟨h,h'⟩ := Support.mem_cut.mp hp
      exact (hn (h'.antisymm (hD h))).elim
    intro h
    rw [weighted,he 0 (fun hh => h (Support.mem_cut.mpr ⟨hh,le_rfl⟩)),zero_mul]
  have hh := hv a
  rw [hgap,ht] at hh
  exact Implicit.Rate.of_estimate hh hz
theorem scalar_displacement (j : ScalarTrack hz φ 0 d v C) {J : ℂ} (hJ : J ≠ 0)
    (hder : Tendsto (uncurry (j.values 1)) (zone l) (𝓝 J))
    {a : ℝ} (hgap : D.cut a = D.cut 0) (hk : (valueGrade hz).holds a K)
    (h₀ : (valueGrade hz).holds a (φ (C 0 0))) : Implicit.Rate l (Complex.re ∘ Z) a d := by
  let G := valueGrade hz
  have h := G.sub hk (scalar_begin hz hD he hv hgap)
  rw [sub_sub_cancel] at h
  have ht := G.sub h (j.parent a)
  rw [sub_sub_cancel] at ht
  have hc := j.child 0 a
  rw [rate_zero] at hc
  have hi := G.add hc h₀
  rw [sub_add_cancel] at hi
  have hu : TaylorTrack.coeff j.values 0 = fun i => j.values 0 i 0 := by ext; simp [TaylorTrack.coeff]
  rw [hu] at hi
  exact j.valid.displacement hz hJ hder (G.sub ht hi)
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarStart
section -- module Hilbert16.Flags.ScalarBand
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
open Transfer
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
variable (φ : R →+* (ι → ℂ)) (d : ι → ℂ) (F : ι → ℂ) (D : Support) (v : ℝ → ι → ℂ) (C : ScalarArray R)
public structure BandRows : Prop where
  contains : D.set ⊆ S.realSupport.set
  zero : ∀ p ∉ D.set,v p = 0
  transition : Support.Transitions l (Complex.re ∘ Z) F D (weighted Z v)
  track : ∀ p ∈ S.realSupport.set, Nonempty (ScalarTrack hz φ p d v C)
public structure BandSolve (H : R) : Prop extends S.BandRows hz φ d F D v C where
  solutions : ∀ a, (valueGrade hz).holds a F ∧ (valueGrade hz).holds a (φ (C 0 0))
  regular : ∀ a, (valueGrade hz).holds a (1 - φ H * φ (C 0 1))
  slow : (valueGrade hz).holds 0 (φ H)
  slope : ∃ (j : ScalarTrack hz φ 0 d v C) (J : ℂ), J ≠ 0 ∧ Tendsto (uncurry (j.values 1)) (zone l) (𝓝 J)
variable {S hz φ d F D v C} {H : R}
  (h : S.BandSolve hz φ d F D v C H) {K : ι → ℂ} {E : Support} {w : ℝ → ι → ℂ} {A : ScalarArray R}
  (f : S.BandRows hz φ d K E w A)
include h
theorem BandSolve.pivot {a : ℝ} (ha : 0 < a) (hgap : D.cut a = D.cut 0) :
    S.ScalarPivot (valueGrade hz) φ (JetRate.character Z) d a F C H (v ∘ head) := by
  obtain ⟨j,J,hJ,ht⟩ := h.slope
  have hd := scalar_displacement hz φ (h.contains.trans S.realSupport_nonneg) h.zero h.transition
    j hJ ht hgap (h.solutions a).1 (h.solutions a).2
  exact ⟨S.track_trial h.contains h.zero h.transition ha.le hd h.track,frozen_value hz,ha,hd,h.slow,
    fun a => (h.solutions a).1,fun a => (h.solutions a).2,h.regular⟩
theorem BandSolve.jump :
    Support.Transitions l (Complex.re ∘ Z) d S.realSupport (weighted Z (readCoeff φ (S.jump C H ()))) := by
  obtain ⟨a,ha,hg⟩ := D.right_gap 0
  exact (h.pivot ha hg).transition
include f in
theorem BandSolve.output :
    Support.Transitions l (Complex.re ∘ Z) K S.realSupport (weighted Z (readCoeff φ (S.output C H A))) := by
  obtain ⟨a,ha,hg⟩ := D.right_gap 0
  have hu := h.pivot ha hg
  exact hu.read_output (S.track_trial f.contains f.zero f.transition ha.le hu.near f.track)
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarBand
section -- module Hilbert16.Flags.ScalarTree
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
open Transfer
variable {n q : ℕ} {Y : Type} (F : Point n Y → ℂ)
  (C : ScalarArray (Point n Y → ℂ)) (H : Point n Y → ℂ) (E : ScalarArray (Point n Y → ℂ))
variable (d₀ : Tree n Y q) (P : Tree n Y q → Prop)
public structure OutputTree where
  tree : Tree n Y (q+1)
  field : tree.root = F
  support : tree.support = S.realSupport
  centre : tree.next 0 = d₀
  off : ∀ t ∉ S.realSupport.set, tree.next t = 0
  child : ∀ t, P (tree.next t)
  coeff : ∀ t, (tree.next t).root = (S.output C H E).coeff (rate t)
theorem attach (A : Subring (Point n Y → ℂ)) (hc : ∀ p ∈ S.M, ∀ k, C p k ∈ A)
    (hi : H ∈ A) (he : ∀ p ∈ S.M, ∀ k, E p k ∈ A) (h₀ : P d₀) (h₁ : d₀.root = E 0 0) (hz : P 0)
    (hA : ∀ r ∈ A, ∃ T : Tree n Y q,P T ∧ T.root = r) : Nonempty (S.OutputTree F C H E d₀ P) := by
  have hz' : (0:ℝ) ∈ S.realSupport.set := S.mem_realSupport.mpr (by simp)
  have hh (t : ℝ) : ∃ D : Tree n Y q, (t = 0 → D = d₀) ∧ (t ∉ S.realSupport.set → D = 0) ∧
      P D ∧ D.root = (S.output C H E).coeff (rate t) := by
    by_cases h : t = 0
    · subst t
      rw [rate_zero,output_zero]
      exact ⟨d₀,fun _ => rfl,fun hv => (hv hz').elim,h₀,h₁⟩
    by_cases ht : t ∈ S.realSupport.set
    · obtain ⟨D,hD,hv⟩ := hA _ (output_mem hc hi he _ (S.mem_realSupport.mp ht))
      exact ⟨D,fun he => (h he).elim,fun he => (he ht).elim,hD,hv⟩
    have hu : (S.output C H E).coeff (rate t) = 0 := by
      by_contra hv
      exact ht (S.mem_realSupport.mpr (S.output_on _ _ _ hv))
    exact ⟨0,fun he => (h he).elim,fun _ => rfl,hz,Tree.zero_root.trans hu.symm⟩
  choose T hu hv hs hd using hh
  exact ⟨.step F S.realSupport T,rfl,rfl,hu 0 rfl,hv,hs,hd⟩
namespace OutputTree
variable {S F C H E d₀ P} (D : S.OutputTree F C H E d₀ P)
theorem clean (h : d₀.Clean) : D.tree.Clean := by
  change _ ∧ (D.tree.next 0).Clean
  rw [D.centre,D.support]; exact ⟨fun _ ht => S.realSupport_nonneg ht,h⟩
theorem legal [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
    (h : ∀ r, P r → r.Legal J) : D.tree.Legal J := by
  have hh : (∀ t ∉ D.tree.support.set, D.tree.next t = 0) ∧ ∀ t,(D.tree.next t).Legal J :=
    ⟨D.support.symm ▸ D.off,fun t => h _ (D.child t)⟩
  generalize D.tree = x at hh ⊢
  cases x; exact hh
end OutputTree
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarTree
section -- module Hilbert16.Flags.ScalarPath
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
open Transfer
variable {n q : ℕ} {Y : Type} (F : Point n Y → ℂ)
  (C : ScalarArray (Point n Y → ℂ)) (H : Point n Y → ℂ) (E : ScalarArray (Point n Y → ℂ))
variable {S F C H E} {d₀ : Tree n Y q} {P : Tree n Y q → Prop}
    (D : S.OutputTree F C H E d₀ P)
variable {ι A : Type}
public def pullAt (x : ι → A) : (A → ℂ) →+* (ι → ℂ) where
  toFun f := f ∘ x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
theorem weighted_eq (Z : ι → ℂ) (u : ℝ → ι → ℂ) (t : ℝ) :
    weighted Z u t = Expansion.weight Z (-t) * u t := by
  rw [weighted,mul_comm]
  refine congrArg (· * u t) (funext fun z => ?_)
  change Complex.exp (-(t:ℂ) * Z z) = Complex.exp (↑(-t) * Z z)
  rw [Complex.ofReal_neg]
variable (x : ι → Point n Y) (i : Fin (n+1)) {l : Filter ι}
    (hz : Tendsto (Complex.re ∘ (Layout.coord i ∘ x)) l atTop)
    {d K : ι → ℂ} {V W : Support} {v w : ℝ → ι → ℂ}
theorem OutputTree.read (t : ℝ) : Layout.sidePiece i D.tree t ∘ x =
    weighted (Layout.coord i ∘ x) (readCoeff (pullAt x) (S.output C H E)) t := by
  rw [weighted_eq,Layout.sidePiece,D.coeff]; rfl
include hz in
theorem OutputTree.transition
    (hp : S.BandSolve hz (pullAt x) d K V v C H)
    (hf : S.BandRows hz (pullAt x) d (F ∘ x) W w E) (t : ℝ) :
    Expansion.Estimate l (Layout.height i ∘ x) (Layout.sideTail i D.tree t ∘ x) t := by
  have he := hp.output hf t
  have hh : Layout.sideTail i D.tree t ∘ x =
      F ∘ x - ∑ p ∈ S.realSupport.cut t,weighted (Layout.coord i ∘ x) (readCoeff (pullAt x) (S.output C H E)) p := by
    unfold Layout.sideTail
    rw [D.support,D.field]
    funext u
    simp only [comp_apply,Pi.sub_apply,Finset.sum_apply]
    exact congrArg (F (x u) - ·) (Finset.sum_congr rfl fun p _ => congrFun (D.read x i p) u)
  rw [hh]; exact he
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarPath
section -- module Hilbert16.Flags.ScalarFibres
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
open Transfer Implicit
variable {ι W : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
    (x : ι → W) (c p : W → ℂ)
public abbrev Family (W : Type) := ℝ → ℕ → W → ℂ → ℂ
public def familyArray (c : W → ℂ) (Q : Family W) : ScalarArray (W → ℂ) :=
  fun t k w => Q t.head k w (c w) / k.factorial
public def rowValues (Q : Family W) (t : ℝ) (i : ι) := Q t 0 (x i) (p (x i))
public def fibres (Q : Family W) (t : ℝ) (k : ℕ) (i : ι) := Q t k (x i)
public def delta (i : ι) := p (x i) - c (x i)
public def segment (Q : Family W) (t : ℝ) := rows (c ∘ x) (delta x c p) (fibres x Q t)
public def reciprocal (c : W → ℂ) (Q : Family W) (w : W) := (Q 0 1 w (c w))⁻¹
variable {x c p} {Q : Family W} {t : ℝ}
public abbrev Tracked (x : ι → W) (c p : W → ℂ) (Q : Family W) (t : ℝ) :=
  TaylorTrack l (Complex.re ∘ Z) (delta x c p) (segment x c p Q t)
public def Tracked.data (h : Tracked (l := l) (Z := Z) x c p Q t) :
    ScalarTrack hz (pullAt x) t (delta x c p) (rowValues x p Q) (familyArray c Q) where
  values := segment x c p Q t
  valid := h
  child k _ := Rate.zero (.of_forall fun i => by
    change _ / _ - Q (rate t).head k (x i) (c (x i)) / _ = 0
    simp [segment,rows,chord,fibres])
  parent _ := Rate.zero (.of_forall fun i => by simp [segment,rowValues,rows,chord,delta,fibres])
public structure Source (x : ι → W) (c p : W → ℂ) (D : Support) (Q : Family W) (F : ι → ℂ) : Prop where
  contains : D.set ⊆ S.realSupport.set
  off : ∀ t ∉ D.set,rowValues x p Q t = 0
  estimate : Support.Transitions l (Complex.re ∘ Z) F D (weighted Z (rowValues x p Q))
  tracks : ∀ t ∈ S.realSupport.set, Tracked (l := l) (Z := Z) x c p Q t
variable {S} {F : ι → ℂ} {D : Support}
theorem Source.bands (h : S.Source (l := l) (Z := Z) x c p D Q F) :
    S.BandRows hz (pullAt x) (delta x c p) F D (rowValues x p Q) (familyArray c Q) :=
  ⟨h.contains,h.off,h.estimate,fun _ ht => ⟨(h.tracks _ ht).data hz⟩⟩
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarFibres
section -- module Hilbert16.Flags.ScalarSection
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
open Transfer Implicit
variable {ι W : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
    (x : ι → W) (c p : W → ℂ)
variable {S x c p} {Q : Family W} {F : ι → ℂ} {D : Support}
variable (h : S.Source (l := l) (Z := Z) x c p D Q F)
include h hz
theorem Source.solve (hf : ∀ a, Rate l (Complex.re ∘ Z) a F)
    (hc : ∀ a, Rate l (Complex.re ∘ Z) a (rowValues x c Q 0))
    {J : ℂ} (hJ : J ≠ 0) (hs : Tendsto (uncurry (segment x c p Q 0 1)) (zone l) (𝓝 J)) :
    S.BandSolve hz (pullAt x) (delta x c p) F D (rowValues x p Q) (familyArray c Q) (reciprocal c Q) := by
  let g := fun i => Q 0 1 (x i) (c (x i))
  have ht : Tendsto g l (𝓝 J) := (hs.comp (tendsto_section (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩))).congr'
    (.of_forall fun i => by simp [g,segment,rows,fibres,chord])
  have h₀ : (0:ℝ) ∈ S.realSupport.set := S.mem_realSupport.mpr (by simp)
  refine ⟨h.bands hz, fun a => ⟨hf a, ?_⟩, fun a => ?_, ?_, (h.tracks 0 h₀).data hz,J,hJ,hs⟩
  · exact (hc a).congr (.of_forall fun i => by simp [familyArray,pullAt,rowValues])
  · refine Rate.zero ?_
    filter_upwards [ht.eventually_ne hJ] with i hi
    change 1 - (g i)⁻¹ * (Q _ 1 (x i) (c (x i)) / (Nat.factorial 1:ℂ)) = 0
    simp [g] at hi
    simp [g,hi]
  exact Rate.bounded hz ((ht.inv₀ hJ).norm.eventually_le_const (lt_add_one ‖J⁻¹‖))
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarSection
section -- module Hilbert16.Flags.ScalarChild
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
open Transfer Implicit
variable {ι W : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
    (x : ι → W) (c p : W → ℂ)
variable {n q : ℕ} {Y : Type} (D : Tree n Y (q+1))
    (j : Fin (n+1)) (s : W → ℂ → Point n Y)
public def landing (i : ι) := s (x i) (p (x i))
variable {x c p D s S} {Q : Family W}
public def Extends (Q : Family W) (s : W → ℂ → Point n Y) (D : Tree n Y (q+1)) : Prop :=
  ∀ t w z, Q t 0 w z = (D.next t).root (s w z)
theorem Extends.piece (h : Extends Q s D) (he : Layout.coord j ∘ landing x p s =ᶠ[l] Z) (t : ℝ) :
    Layout.sidePiece j D t ∘ landing x p s =ᶠ[l] weighted Z (rowValues x p Q) t := by
  rw [weighted_eq]
  filter_upwards [he] with i hi
  simp only [Layout.sidePiece,comp_apply,Pi.mul_apply,Expansion.weight,rowValues,h t,landing] at *
  rw [hi]
variable {j}
theorem Extends.source (h : Extends Q s D) (he : Layout.coord j ∘ landing x p s =ᶠ[l] Z)
    (hd : D.support.set ⊆ S.realSupport.set) (ho : ∀ t ∉ D.support.set,D.next t = 0)
    (ht : ∀ a, Expansion.Estimate l (Complex.re ∘ Z) (Layout.sideTail j D a ∘ landing x p s) a)
    (hj : ∀ t ∈ S.realSupport.set, Tracked (l := l) (Z := Z) x c p Q t) :
    S.Source (l := l) (Z := Z) x c p D.support Q (D.root ∘ landing x p s) := by
  refine ⟨hd,fun t hv => funext fun i => ?_,fun a => ?_,hj⟩
  · simp only [rowValues,h t,ho t hv,Tree.zero_root,Pi.zero_apply]
  obtain ⟨C,hC⟩ := ht a
  refine ⟨C,?_⟩
  filter_upwards [hC,(eventually_all_finset (D.support.cut a)).mpr (fun t _ => h.piece j he t)] with i hi hv
  simp only [Layout.sideTail,comp_apply,Pi.sub_apply,Finset.sum_apply] at *
  rwa [Finset.sum_congr rfl hv] at hi
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarChild
section -- module Hilbert16.Flags.FrozenResponse
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
public structure Probe (V : Type) where
  I : Type
  l : Filter I
  z : I → ℂ
  large : Tendsto (Complex.re ∘ z) l atTop
  sample : I → ℂ → V
  anchor : I → ℂ
namespace Probe
variable (P : Probe V)
public def point (i : P.I) := P.sample i (P.anchor i)
public def read (f : V → ℂ) := f ∘ P.point
public def grade := valueGrade P.large
public def error (f g : V → ℂ) (v : ℂ) (i : P.I) :=
  fderiv ℝ (f ∘ P.sample i) (P.anchor i) v - v * P.read g i
public structure Has (f g : V → ℂ) : Prop where
  diff : ∀ᶠ i in P.l, DifferentiableAt ℝ (f ∘ P.sample i) (P.anchor i)
  slow : P.grade.holds 0 (P.read f)
  flat : ∀ v a,P.grade.holds a (P.error f g v)
theorem Has.const (c : ℂ) : P.Has (fun _ => c) 0 :=
  ⟨.of_forall fun _ => differentiableAt_const _,Rate.const P.large c,
    fun v a => Rate.zero (.of_forall fun i => by simp [error,read,Function.comp_def])⟩
variable {P} {f f' g g' : V → ℂ}
theorem Has.congr (h : P.Has f f') (hf : ∀ᶠ i in P.l, f ∘ P.sample i =ᶠ[𝓝 (P.anchor i)] g ∘ P.sample i)
    (hg : P.read f' =ᶠ[P.l] P.read g') : P.Has g g' := by
  refine ⟨(h.diff.and hf).mono fun _ h => h.1.congr_of_eventuallyEq h.2.symm,
    Rate.congr h.slow (hf.mono fun _ h => h.self_of_nhds),fun v a => Rate.congr (h.flat v a) ?_⟩
  filter_upwards [hf,hg] with i hi hg
  rw [error,error,hi.fderiv_eq,hg]
theorem Has.hol (h : ∀ᶠ i in P.l, HasDerivAt (f ∘ P.sample i) (P.read g i) (P.anchor i))
    (hb : P.grade.holds 0 (P.read f)) : P.Has f g := by
  refine ⟨h.mono fun _ hi => hi.differentiableAt.restrictScalars ℝ,hb,fun v a => Rate.zero ?_⟩
  filter_upwards [h] with i hi
  rw [error,(hi.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact sub_self _
end Probe
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.FrozenResponse
section -- module Hilbert16.Flags.ResponseAlgebra
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
namespace Probe
variable {P : Probe V} {f f' g g' : V → ℂ}
theorem Has.add (h : P.Has f f') (k : P.Has g g') : P.Has (f+g) (f'+g') := by
  refine ⟨(h.diff.and k.diff).mono fun _ hi => hi.1.add hi.2,P.grade.add h.slow k.slow,fun v a => ?_⟩
  refine Rate.congr (P.grade.add (h.flat v a) (k.flat v a)) ?_
  filter_upwards [h.diff,k.diff] with i hf hg
  have hh := (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  change fderiv ℝ ((f+g) ∘ P.sample i) _ = _ at hh
  simp only [Pi.add_apply,error,hh,add_apply,read,comp_apply]
  ring
theorem Has.mul (h : P.Has f f') (k : P.Has g g') : P.Has (f*g) (f*g'+g*f') := by
  refine ⟨(h.diff.and k.diff).mono fun _ hi => hi.1.mul hi.2,P.grade.left h.slow k.slow,fun v a => ?_⟩
  refine Rate.congr (P.grade.add (P.grade.left h.slow (k.flat v a)) (P.grade.left k.slow (h.flat v a))) ?_
  filter_upwards [h.diff,k.diff] with i hf hg
  have hh := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ ((f*g) ∘ P.sample i) _ = _ at hh
  simp only [Pi.add_apply,Pi.mul_apply,error,hh,add_apply,smul_apply,smul_eq_mul,read,comp_apply,point]
  ring
theorem Has.neg (h : P.Has f f') : P.Has (-f) (-f') := by
  have hh := (Has.const P (-1)).mul h
  change P.Has (-1*f) (-1*f'+f*0) at hh
  simpa using hh
theorem Has.sum {I : Type} {f g : I → V → ℂ} (s : Finset I) (h : ∀ i ∈ s,P.Has (f i) (g i)) :
    P.Has (∑ i ∈ s,f i) (∑ i ∈ s,g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact Has.const P 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Probe
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseAlgebra
section -- module Hilbert16.Flags.ResponseChain
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
namespace Probe
variable {P : Probe V} {f f' g g' : V → ℂ}
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] (F : (I → ℂ) → ℂ)
public def column (j : I) (w : I → ℂ) := fderiv ℂ F w (Pi.single j 1)
public def response (q g : V → I → ℂ) : V → ℂ :=
  ∑ j, (column F j ∘ q) * fun w => g w j
theorem expand (u v : I → ℂ) : fderiv ℂ F u v = ∑ j, column F j u * v j := by
  have he : v = ∑ j, v j • Pi.single j (1:ℂ) := by
    funext t
    simp [Pi.single_apply]
  nth_rw 1 [he]
  simp only [map_sum,map_smul,smul_eq_mul,column,mul_comm]
theorem Has.chain {q g : V → I → ℂ}
    (hq : ∀ j, P.Has (fun w => q w j) (fun w => g w j))
    (hf : ∀ᶠ i in P.l, DifferentiableAt ℂ F (q (P.point i)))
    (hs : P.grade.holds 0 (P.read (F ∘ q)))
    (ht : ∀ j, P.grade.holds 0 (P.read (column F j ∘ q))) :
    P.Has (F ∘ q) (response F q g) := by
  have hu : ∀ᶠ i in P.l, HasFDerivAt ((F ∘ q) ∘ P.sample i)
      (((fderiv ℂ F (q (P.point i))).restrictScalars ℝ).comp
          (ContinuousLinearMap.pi (fun j => fderiv ℝ ((fun w => q w j) ∘ P.sample i) (P.anchor i)))) (P.anchor i) := by
    filter_upwards [hf,eventually_all.mpr (fun j => (hq j).diff)] with i hi hh
    exact (hi.hasFDerivAt.restrictScalars ℝ).comp (P.anchor i) (hasFDerivAt_pi.mpr (fun j => (hh j).hasFDerivAt))
  refine ⟨hu.mono fun _ hi => hi.differentiableAt,hs,fun v a => ?_⟩
  have h : P.grade.holds a (∑ j, P.read (column F j ∘ q) * P.error (fun w => q w j) (fun w => g w j) v) :=
    P.grade.sum fun j _ => P.grade.left (ht j) ((hq j).flat v a)
  refine Rate.congr h ?_
  filter_upwards [hu] with i hi
  simp only [error,read,comp_apply,hi.fderiv,response,Finset.sum_apply,Pi.mul_apply]
  change _ = fderiv ℂ F (q (P.point i)) (fun j => fderiv ℝ _ _ v) - _
  rw [expand,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
end Probe
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseChain
section -- module Hilbert16.Flags.ResponseAxes
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
variable {W V ι : Type}
open CauchyGreen Complex
variable {F G : ℂ → ℂ} {z v : ℂ} {n : ℕ}
public def axis (v : ℂ) (n : ℕ) (f : ℂ → ℂ) := (direction v)^[n] f
@[simp] theorem axis_zero : axis v 0 F = F := rfl
theorem axis_next : axis v (n+1) F = direction v (axis v n F) := iterate_succ_apply' _ _ _
theorem axis_smooth (k : ℕ) (hf : ContDiffAt ℝ (↑(k+n):WithTop ℕ∞) F z) :
    ContDiffAt ℝ k (axis v n F) z := by
  induction n generalizing k with
  | zero => exact hf
  | succ n ih =>
    rw [axis_next]
    rw [show k+(n+1)=(k+1)+n by omega] at hf
    exact direction_contDiffAt (by simpa only [Nat.cast_add,Nat.cast_one] using ih (k+1) hf) v
theorem axis_value (hf : ContDiffAt ℝ n F z) :
    axis v n F z = iteratedFDeriv ℝ n F z (fun _ => v) := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at hf
    rw [show axis v (n+1) F = axis v n (direction v F) from iterate_succ_apply ..,
      ih (direction_contDiffAt hf v),direction_apply hf,iteratedFDeriv_succ_apply_right]
    rfl
theorem axis_bound (hf : ContDiffAt ℝ n F z) (hv : ‖v‖ = 1) :
    ‖axis v n F z‖ ≤ ‖iteratedFDeriv ℝ n F z‖ := by
  rw [axis_value hf]
  simpa [hv] using (iteratedFDeriv ℝ n F z).le_opNorm (fun _ => v)
theorem axis_hol (hf : AnalyticAt ℂ F z) : AnalyticAt ℂ (axis v n F) z := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [axis_next]
    refine (analyticAt_const.mul ih.deriv : AnalyticAt ℂ (fun w => v * deriv (axis v n F) w) z).congr ?_
    filter_upwards [ih.eventually_analyticAt] with w hw
    unfold direction
    rw [(hw.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
theorem axis_sub (hf : ContDiffAt ℝ n F z) (hg : ContDiffAt ℝ n G z) :
    axis v n (F-G) =ᶠ[𝓝 z] axis v n F - axis v n G := by
  filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with w h₁ h₂
  have he : ContDiffAt ℝ n (F-G) w := h₁.sub h₂
  rw [Pi.sub_apply,axis_value he,axis_value h₁,axis_value h₂,iteratedFDeriv_sub_apply h₁ h₂]
  rfl
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseAxes
section -- module Hilbert16.Flags.ResponseError
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
variable {W V ι : Type}
open CauchyGreen Complex
variable {F G : ℂ → ℂ} {z v : ℂ} {n : ℕ}
theorem axis_entry (hf : ContDiffAt ℝ (n+1) F z) (w : ℂ) :
    direction w (axis v n F) z = iteratedFDeriv ℝ (n+1) F z (Fin.cons w fun _ => v) := by
  induction n generalizing F with
  | zero => simp [direction]
  | succ n ih =>
    rw [show axis v (n+1) F = axis v n (direction v F) from iterate_succ_apply ..,
      ih (by simpa only [Nat.cast_succ] using direction_contDiffAt hf v),direction_apply hf,
      iteratedFDeriv_succ_apply_right (f := F)]
    rw [Fin.cons_last]
    have hh : Fin.init (Fin.cons w (fun _ => v) : Fin (n+1+1) → ℂ) = Fin.cons w (fun _ => v) := by
      funext i; cases i using Fin.cases <;> simp [Fin.init]
    rw [hh]
theorem direction_axis_le (hf : ContDiffAt ℝ (n+1) F z) (hv : ‖v‖ = 1) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖direction w (axis v n F) z‖ ≤ ‖iteratedFDeriv ℝ (n+1) F z‖ := by
  rw [axis_entry hf]
  simpa [Fin.prod_univ_succ,hv,hw] using
    (iteratedFDeriv ℝ (n+1) F z).le_opNorm (Fin.cons w fun _ => v)
theorem axis_bar_le (hf : ContDiffAt ℝ (n+1) F z) (hv : ‖v‖ = 1) :
    ‖dbar (axis v n F) z‖ ≤ ‖iteratedFDeriv ℝ (n+1) F z‖ := by
  have hx := direction_axis_le hf hv (w := 1) norm_one
  have hy := direction_axis_le hf hv norm_I
  change ‖(direction 1 (axis v n F) z + I * direction I (axis v n F) z) / 2‖ ≤ _
  rw [norm_div]
  have he := norm_add_le (direction 1 (axis v n F) z) (I * direction I (axis v n F) z)
  rw [norm_mul,norm_I,one_mul] at he
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith
theorem axis_diff (hf : ContDiffAt ℝ (n+1) F z) : DifferentiableAt ℝ (axis v n F) z := by
  refine (axis_smooth 1 (v := v) ?_).differentiableAt (by norm_num)
  simpa [Nat.cast_add,add_comm] using hf
theorem axis_defect (hf : ContDiffAt ℝ (n+1) F z) (hg : AnalyticAt ℂ G z) (hv : ‖v‖ = 1) :
    ‖dbar (axis v n F) z‖ ≤ ‖iteratedFDeriv ℝ (n+1) (F-G) z‖ := by
  have ht : ContDiffAt ℝ (n+1) G z := hg.restrictScalars.contDiffAt
  have he := axis_sub (v := v) (n := n) (hf.of_le (le_add_of_nonneg_right zero_le_one))
    (ht.of_le (le_add_of_nonneg_right zero_le_one))
  have eq : dbar (axis v n (F-G)) z = dbar (axis v n F) z - dbar (axis v n G) z := by
    unfold dbar
    rw [he.fderiv_eq, fderiv_sub (axis_diff hf) (axis_diff ht)]
    simp only [sub_apply]; ring
  rw [dbar_eq_zero (axis_hol hg).differentiableAt,sub_zero] at eq
  rw [← eq]
  exact axis_bar_le (hf.sub ht) hv
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseError
section -- module Hilbert16.Flags.ResponseTrack
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
variable (P : Probe V) (G : P.I → ℂ → ℂ)
open CauchyGreen Complex
public structure Probe.Jets : Prop where
  smooth : ∀ k : ℕ, ∀ᶠ i in P.l, ContDiffAt ℝ k (G i) (P.anchor i)
  growth : ∀ k, Rate P.l (Complex.re ∘ P.z) 0 (fun i => iteratedFDeriv ℝ k (G i) (P.anchor i))
  bar : ∀ k a, Rate P.l (Complex.re ∘ P.z) a (fun i => dbar (axis 1 k (G i)) (P.anchor i))
variable {P G}
theorem Probe.Jets.of_hol
    (hs : ∀ k : ℕ, ∀ᶠ i in P.l, ContDiffAt ℝ k (G i) (P.anchor i))
    (hg : ∀ k, Rate P.l (Complex.re ∘ P.z) 0 (fun i => iteratedFDeriv ℝ k (G i) (P.anchor i)))
    (he : ∀ k, ∃ E : P.I → ℂ → ℂ, (∀ᶠ i in P.l,AnalyticAt ℂ (E i) (P.anchor i)) ∧
      ∀ a, Rate P.l (Complex.re ∘ P.z) a (fun i => iteratedFDeriv ℝ (k+1) (G i - E i) (P.anchor i))) :
    P.Jets G := by
  refine ⟨hs,hg,fun k a => ?_⟩
  obtain ⟨E,hE,hd⟩ := he k
  refine (hd a).of_le ?_
  filter_upwards [hs (k+1),hE] with i hi ht
  rw [Nat.cast_succ] at hi
  exact axis_defect hi ht norm_one
variable {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
  (x : ι → W) (c p : W → ℂ) (s : W → ℂ → V)
public def test : Probe V where
  I := ι × ℝ
  l := zone l
  z := Z ∘ Prod.fst
  large := hz.comp tendsto_fst
  sample q := s (x q.1)
  anchor q := chord (c ∘ x) (delta x c p) q.1 q.2
public def fields (Q : ℝ → V → ℂ) : Hilbert16.Flags.Spectrum.Family W :=
  fun t k w => axis 1 k (Q t ∘ s w)
variable {hz x c p s} {Q : ℝ → V → ℂ} {t : ℝ}
theorem Probe.Jets.along (h : (test hz x c p s).Jets (fun q => Q t ∘ (test hz x c p s).sample q))
    (hd : Rate l (Complex.re ∘ Z) 0 (delta x c p)) :
    Tracked (l := l) (Z := Z) x c p (fields s Q) t := by
  refine Directional.track hz ⟨fun k => ?_,fun k => ?_,fun k a => ?_,h.bar⟩ hd
  · filter_upwards [h.smooth (k+1)] with q hq
    rw [Nat.cast_succ] at hq
    exact axis_diff hq
  · refine (h.growth k).of_le ?_
    filter_upwards [h.smooth k] with q hq
    exact axis_bound hq norm_one
  refine Rate.zero (.of_forall fun q => ?_)
  simp only [uncurry,rows,fibres,fields,axis_next,direction,sub_self]
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseTrack
section -- module Hilbert16.Flags.ResponseQuotient
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
namespace QuotientEstimate
variable {ι : Type} {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a b : ℝ}
  (f : ι → ℝ → ℂ)
public def step (U : ι → ℝ) (a : ℝ) (i : ι) := Real.exp (-a * U i)
public def stretch (U : ι → ℝ) (a : ℝ) (i : ι) (t : ℝ) := f i (t * step U a i)
public def df := fun i => deriv (f i)
theorem stretch_deriv {i : ι} {t : ℝ} (h : DifferentiableAt ℝ (f i) (t*step U a i)) :
    HasDerivAt (stretch f U a i) ((step U a i:ℂ) * stretch (df f) U a i t) t := by
  have ht := (hasDerivAt_id' t).mul_const (step U a i)
  rw [one_mul] at ht
  have hh := h.hasDerivAt.scomp_of_eq t ht rfl
  rw [Complex.real_smul] at hh; exact hh
include hu in
theorem precise (a : ℝ) : Rate l U a (fun i => (step U a i:ℂ)) := by
  intro b hb
  filter_upwards [hu.eventually_ge_atTop 0] with i hi
  rw [step,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hb.le) hi
variable {f}
include hu
theorem oscillation (hd : ∀ᶠ q in zone l,DifferentiableAt ℝ (f q.1) (q.2*step U a q.1))
    (hb : StripRate l U b (stretch (df f) U a)) :
    StripRate l U (a+b) (fun i t => stretch f U a i t - f i 0) := by
  refine (hb.mul_left (precise hu a)).primitive ?_ (.of_forall fun _ => by simp [stretch])
  filter_upwards [hd] with q hq
  exact (stretch_deriv f hq).sub_const _
theorem remainder (hf : ∀ᶠ q in zone l,ContDiffAt ℝ 2 (f q.1) (q.2*step U a q.1))
    (hb : StripRate l U b (stretch (df (df f)) U a)) :
    StripRate l U (a+(a+b)) (fun i t => stretch f U a i t - f i 0 - t • ((step U a i:ℂ)*df f i 0)) := by
  have hg : ∀ᶠ q in zone l,DifferentiableAt ℝ (df f q.1) (q.2*step U a q.1) :=
    hf.mono fun _ hi => (hi.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine ((oscillation hu hg hb).mul_left (precise hu a)).primitive ?_ (.of_forall fun _ => by simp [stretch])
  filter_upwards [hf] with q hq
  rw [mul_sub]
  have ht := (hasDerivAt_id' q.2).smul_const ((step U a q.1:ℂ)*df f q.1 0)
  rw [one_smul] at ht
  exact ((stretch_deriv f (hq.differentiableAt (by norm_num))).sub_const _).sub ht
end QuotientEstimate
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseQuotient
section -- module Hilbert16.Flags.ResponseDerivative
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
namespace QuotientEstimate
variable {ι : Type} {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a b : ℝ}
  (f : ι → ℝ → ℂ)
variable {f}
include hu
theorem interpolate {c : ℝ}
    (hf : ∀ᶠ q in zone l,ContDiffAt ℝ 2 (f q.1) (q.2*step U a q.1))
    (hv : StripRate l U (a+c) (stretch f U a))
    (hb : StripRate l U b (stretch (df (df f)) U a)) (hc : c ≤ a+b) :
    Rate l U c (fun i => df f i 0) := by
  have hr := ((remainder hu hf hb).endpoint (t := 1) ⟨zero_le_one,le_rfl⟩).weaken (add_le_add_right hc a)
  have ht := (hv.endpoint (t := 1) ⟨zero_le_one,le_rfl⟩).add
    (hv.endpoint (t := 0) ⟨le_rfl,zero_le_one⟩).neg hu
  have hg : Rate l U (a+c) (fun i => (step U a i:ℂ)*df f i 0) := by
    refine (ht.add hr.neg hu).congr (.of_forall fun i => ?_)
    simp only [stretch,one_smul,one_mul,zero_mul]
    ring
  have he := (precise hu (-a)).product hg (v := fun i => (step U (-a) i:ℂ)*((step U a i:ℂ)*df f i 0))
    (.of_forall fun _ => norm_mul_le _ _)
  rw [neg_add_cancel_left] at he
  refine he.congr (.of_forall fun i => ?_)
  dsimp only
  rw [← mul_assoc,← Complex.ofReal_mul,step,step,← Real.exp_add,neg_neg,neg_mul,add_neg_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]
end QuotientEstimate
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseDerivative
section -- module Hilbert16.Flags.ResponseTransition
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
open Transfer
namespace QuotientEstimate
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
  (S : Support) (F : ι → ℝ → ℂ) (G : ℝ → ι → ℝ → ℂ)
public def tail (t : ℝ) := F - ∑ u ∈ S.cut t, G u
public def first (f : ι → ℝ → ℂ) (i : ι) := df f i 0
theorem tail_first (t : ℝ) (i : ι) (h : DifferentiableAt ℝ (F i) 0)
    (hg : ∀ u ∈ S.cut t, DifferentiableAt ℝ (G u i) 0) :
    first (tail S F G t) i = (first F - ∑ u ∈ S.cut t,first (G u)) i := by
  have he := (h.hasDerivAt.sub (HasDerivAt.sum (u := S.cut t) (fun u hu => (hg u hu).hasDerivAt))).deriv
  simpa only [first,df,tail,Pi.sub_apply,Finset.sum_apply] using he
variable {S F G}
include hz
theorem shorten {H : ι → ℂ} {P : ℝ → ι → ℂ} {a b : ℝ} (hab : a ≤ b)
    (h : Rate l ((Complex.re ∘ Z)) a (H - ∑ t ∈ S.cut b,P t)) (hp : ∀ t ∈ S.set,Rate l ((Complex.re ∘ Z)) t (P t)) :
    Rate l ((Complex.re ∘ Z)) a (H - ∑ t ∈ S.cut a,P t) := by
  have hs : S.cut a ⊆ S.cut b := fun _ ht =>
    Support.mem_cut.mpr ⟨(Support.mem_cut.mp ht).1,(Support.mem_cut.mp ht).2.trans hab⟩
  have hh : (valueGrade hz).holds a (∑ t ∈ S.cut b \ S.cut a,P t) := by
    refine (valueGrade hz).sum fun t ht => ?_
    obtain ⟨hm,he⟩ := Finset.mem_sdiff.mp ht
    have hg := (Support.mem_cut.mp hm).1
    exact (hp t hg).weaken (le_of_not_ge fun h => he (Support.mem_cut.mpr ⟨hg,h⟩))
  have ha := (valueGrade hz).add h hh
  rw [← Finset.sum_sdiff hs] at ha
  simp only [sub_add_eq_sub_sub_swap,sub_add_cancel] at ha
  exact ha
theorem transitions (hf : ∀ᶠ i in l,DifferentiableAt ℝ (F i) 0)
    (hg : ∀ t ∈ S.set,∀ᶠ i in l,DifferentiableAt ℝ (G t i) 0)
    (hp : ∀ t ∈ S.set,Rate l ((Complex.re ∘ Z)) t (first (G t)))
    (he : ∀ c,∃ t ≥ c,∃ a b,c ≤ a+b ∧
      (∀ᶠ q in zone l,ContDiffAt ℝ 2 (tail S F G t q.1) (q.2 * step ((Complex.re ∘ Z)) a q.1)) ∧
      StripRate l ((Complex.re ∘ Z)) (a+c) (stretch (tail S F G t) ((Complex.re ∘ Z)) a) ∧
      StripRate l ((Complex.re ∘ Z)) b (stretch (df (df (tail S F G t))) ((Complex.re ∘ Z)) a)) :
    Support.Transitions l ((Complex.re ∘ Z)) (first F) S (fun t => first (G t)) := by
  intro r
  obtain ⟨c,hc,hgap⟩ := S.right_gap r
  obtain ⟨t,ht,a,b,hb,h₂,h₀,h₃⟩ := he c
  have hs := interpolate hz h₂ h₀ h₃ hb
  have hv : (fun i => df (tail S F G t) i 0) =ᶠ[l] first F - ∑ u ∈ S.cut t,first (G u) := by
    filter_upwards [hf,(eventually_all_finset (S.cut t)).mpr (fun u hu => hg u (Support.mem_cut.mp hu).1)]
      with i hi hj
    exact tail_first S F G t i hi hj
  have hk := shorten hz ht (hs.congr hv) hp
  rw [hgap] at hk
  exact ⟨0,by simpa only [zero_sub,neg_mul] using hk r hc⟩
end QuotientEstimate
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseTransition
section -- module Hilbert16.Flags.SecantGrade
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Spectrum Expansion Implicit
variable {X : Type} {l : Filter X} {Z : X → ℂ}
    (hz : Tendsto (Complex.re ∘ Z) l atTop)
namespace Grade
variable {T : Type} [CommRing T] (L : Grade T) (a b c : ℝ) (s : T)
public structure Secant (f h w : T) : Prop where
  base : L.holds b f
  slope : L.holds b h
  error : L.holds (2*a+b) (w-f-s*h)
variable {L a b c s} {f h w f' h' w' : T}
theorem Secant.weaker (k : L.Secant a b s f h w) (hc : c ≤ b) : L.Secant a c s f h w :=
  ⟨L.weaken k.base hc,L.weaken k.slope hc,L.weaken k.error (by linarith)⟩
theorem Secant.move (k : L.Secant a b s f h w) (hu : 0 ≤ a) (hs : L.holds a s) :
    L.holds (a+b) (w-f) := by
  have ht := L.add (L.weaken k.error (show a+b ≤ 2*a+b by linarith)) (L.mul hs k.slope)
  rwa [sub_add_cancel] at ht
theorem Secant.minus (k : L.Secant a b s f h w) (m : L.Secant a b s f' h' w') :
    L.Secant a b s (f-f') (h-h') (w-w') := by
  refine ⟨L.sub k.base m.base,L.sub k.slope m.slope,?_⟩
  rw [show w-w'-(f-f')-s*(h-h') = (w-f-s*h)-(w'-f'-s*h') by ring]
  exact L.sub k.error m.error
theorem Secant.product (k : L.Secant a b s f h w) (m : L.Secant a c s f' h' w')
    (hu : 0 ≤ a) (hs : L.holds a s) :
    L.Secant a (b+c) s (f*f') (f*h'+h*f') (w*w') := by
  refine ⟨L.mul k.base m.base,L.add (L.mul k.base m.slope) (L.mul k.slope m.base),?_⟩
  rw [show w*w'-f*f'-s*(f*h'+h*f') = (w-f)*(w'-f')+(w-f-s*h)*f'+f*(w'-f'-s*h') by ring]
  exact L.add (L.add (L.weaken (L.mul (k.move hu hs) (m.move hu hs)) (by linarith))
    (L.weaken (L.mul k.error m.base) (by linarith))) (L.weaken (L.mul k.base m.error) (by linarith))
theorem Secant.sum {I : Type} (t : Finset I) {f h w : I → T}
    (hk : ∀ i ∈ t,L.Secant a b s (f i) (h i) (w i)) :
    L.Secant a b s (∑ i ∈ t,f i) (∑ i ∈ t,h i) (∑ i ∈ t,w i) := by
  refine ⟨L.sum (fun i hi => (hk i hi).base),L.sum (fun i hi => (hk i hi).slope),?_⟩
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact L.sum fun i hi => (hk i hi).error
theorem Secant.precision (k : L.Secant a b s f h w) {t : T} (ht : L.holds (-a) t) (he : t*s=1)
    (hf : L.holds (a+c) f) (hw : L.holds (a+c) w) (hc : c ≤ a+b) : L.holds c h := by
  have hu := L.sub (L.sub hw hf) (L.weaken k.error (show a+c ≤ 2*a+b by linarith))
  rw [sub_sub_cancel] at hu
  have hv := L.mul ht hu
  rwa [neg_add_cancel_left,← mul_assoc,he,one_mul] at hv
end Grade
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.SecantGrade
section -- module Hilbert16.Flags.FlatSlope
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Spectrum Expansion Implicit
variable {X : Type} {l : Filter X} {Z : X → ℂ}
    (hz : Tendsto (Complex.re ∘ Z) l atTop)
namespace Grade
variable {T : Type} [CommRing T] (L : Grade T)
public def flat : AddSubgroup T where
  carrier := {f | ∀ a,L.holds a f}
  zero_mem' := L.zero
  add_mem' := fun h k a => L.add (h a) (k a)
  neg_mem' := fun h a => L.neg (h a)
public def Priced (f : T) := ∃ a,L.holds a f
variable {L} {f g : T}
theorem Priced.mul_flat (h : L.Priced f) (k : g ∈ L.flat) : f*g ∈ L.flat := by
  obtain ⟨a,ha⟩ := h
  intro r;simpa only [add_sub_cancel] using L.mul ha (k (r-a))
theorem Priced.flat_mul (h : L.Priced f) (k : g ∈ L.flat) : g*f ∈ L.flat := by
  rw [mul_comm]; exact h.mul_flat k
variable {I J : Type} [Fintype I] [Fintype J]
    (a : I → T) (b : T) (v : I → J → T) (w : J → T) (d : J → T) (k : T) (y : J → T)
public def dot (v d : J → T) := ∑ j,v j*d j
public def restrictSlope (v w d : J → T) (k : T) (j : J) := v j-dot v d*k*w j
theorem collect_dot :
    (∑ j,(y j-(∑ i,a i*v i j)-b*w j)*d j) = dot y d-(∑ i,a i*dot (v i) d)-b*dot w d := by
  simp only [dot,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
theorem restrict_flat (hk : L.Priced k) (hw : ∀ j,L.Priced (w j)) (hd : ∀ j,L.Priced (d j))
    (hu : b*(1-dot w d*k) ∈ L.flat) (hv : dot y d ∈ L.flat)
    (h : ∀ j,y j-(∑ i,a i*v i j)-b*w j ∈ L.flat) :
    b+(∑ i,a i*dot (v i) d)*k ∈ L.flat ∧
    ∀ j,y j-∑ i,a i*restrictSlope (v i) w d k j ∈ L.flat := by
  have hs : (∑ j,(y j-(∑ i,a i*v i j)-b*w j)*d j) ∈ L.flat :=
    L.flat.sum_mem fun j _ => (hd j).flat_mul (h j)
  rw [collect_dot] at hs
  have hb := L.flat.add_mem hu (hk.flat_mul (L.flat.sub_mem hv hs))
  have hc : b+(∑ i,a i*dot (v i) d)*k ∈ L.flat := by
    convert hb using 1;ring
  refine ⟨hc,fun j => ?_⟩
  have h₁ := L.flat.add_mem (h j) ((hw j).flat_mul hc)
  simp only [restrictSlope,mul_sub,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul]
  convert h₁ using 1;ring
end Grade
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.FlatSlope
section -- module Hilbert16.Flags.PhaseSelection
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Expansion.Collars
variable {X : Type} {K : Collars X} {S W : X → ℂ} {T : ℝ → X → ℂ} {a b M : ℝ} {I : Finset ℝ}
public def Selects (K : Collars X) (S : X → ℂ) (T : ℝ → X → ℂ) (I : Finset ℝ) (a : ℝ) :=
  ∀ b ∈ I,b ≤ a → (∀ d ∈ I,d < b → K.small (T d)) → K.isolates S T b
theorem Selects.of_transition (h : K.transition S T I M) (ht : a < M) : K.Selects S T I a :=
  fun _ hb hba => isolate h hb (hba.trans_lt ht)
public def twist (K : Collars X) (W : X → ℂ) (T : ℝ → X → ℂ) (b : ℝ) :=
  weight (K.Z-W) b * T b
theorem twist_weight (b) : weight K.Z (-b) * K.twist W T b = weight W (-b) * T b := by
  unfold twist
  rw [← mul_assoc]
  congr 1
  ext x
  simp only [weight,Pi.mul_apply,Pi.sub_apply,← Complex.exp_add,Complex.ofReal_neg]
  congr 1; ring
public structure Phase (K : Collars X) (W : X → ℂ) : Prop where
  large : ∀ᶠ ε in 𝓝[>] 0,Tendsto K.V (K.points ε) atTop
  near : ∀ᶠ ε in 𝓝[>] 0,Decays (K.points ε) K.V (K.Z-W)
variable (h : K.Phase W)
include h
theorem Phase.factor (b : ℝ) : ∀ᶠ ε in 𝓝[>] 0, Estimate (K.points ε) K.V (weight (K.Z-W) b) 0 ∧
    Decays (K.points ε) K.V (weight (K.Z-W) b - 1) := by
  filter_upwards [h.large,h.near] with ε hv he
  have hm : Decays (K.points ε) K.V ((fun _ => (b:ℂ)) * (K.Z-W)) := by
    rw [mul_comm]
    exact he.mul_subexponential (Bounded.subexp ⟨‖(b:ℂ)‖,.of_forall fun _ => le_rfl⟩ (hv.eventually_ge_atTop 0))
  have ht : Decays (K.points ε) K.V (weight (K.Z-W) b - 1) := hm.exp_sub_one hv
  have ht' : Approaches (K.points ε) (weight (K.Z-W) b) 1 := ht.tendsto hv
  obtain ⟨C,hC⟩ := ht'.bounded ⟨1,.of_forall fun x => by simp⟩
  refine ⟨⟨C,hC.mono fun x hc => hc.trans ?_⟩,ht⟩
  rw [zero_mul,sub_zero]
  linarith [Real.add_one_le_exp C]
end Hilbert16.Expansion.Collars
end
end -- module Hilbert16.Flags.PhaseSelection
section -- module Hilbert16.Flags.PhaseBounded
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Expansion.Collars
variable {X : Type} {K : Collars X} {S W : X → ℂ} {T : ℝ → X → ℂ} {a b M : ℝ} {I : Finset ℝ}
public def IsolatedAt (K : Collars X) (W S : X → ℂ) (T : ℝ → X → ℂ) (a : ℝ) :=
  ∀ᶠ ε in 𝓝[>] 0,Decays (K.points ε) K.V (weight W a * S - T a)
public def Picks (K : Collars X) (W S : X → ℂ) (T : ℝ → X → ℂ) (I : Finset ℝ) (a : ℝ) :=
  ∀ b ∈ I,b ≤ a → (∀ d ∈ I,d < b → K.small (T d)) → K.IsolatedAt W S T b
theorem Picks.ordered (h : K.Picks W S T I a) (ha : a ∈ I)
    (step : ∀ b ∈ I,b < a → K.IsolatedAt W S T b → K.small (T b)) : K.IsolatedAt W S T a := by
  let J := (I : Set ℝ) ∩ Iic a
  have ht : J.WellFoundedOn (· < ·) := (I.finite_toSet.subset inter_subset_left).wellFoundedOn
  refine ht.induction (P := K.IsolatedAt W S T) ⟨ha,le_refl a⟩ ?_
  intro b hb ih
  apply h b hb.1 hb.2
  intro d hd hdb
  have hda := hdb.trans_le hb.2
  exact step d hd hda (ih d ⟨hd,hda.le⟩ hdb)
public def Comparable (K : Collars X) (W : X → ℂ) :=
  ∀ b : ℝ,∀ᶠ ε in 𝓝[>] 0,Estimate (K.points ε) K.V (weight (K.Z-W) b) 0
theorem Phase.comparable (h : K.Phase W) : K.Comparable W :=
  fun b => (h.factor b).mono fun _ h => h.1
theorem comparable_of_bounded (h : ∀ᶠ ε in 𝓝[>] 0,Bounded (K.points ε) (K.Z-W)) : K.Comparable W := by
  intro b
  filter_upwards [h] with ε he
  obtain ⟨C,hC⟩ := he
  refine ⟨|b| * C,?_⟩
  filter_upwards [hC] with x hx
  rw [norm_weight,Real.exp_le_exp,zero_mul,sub_zero]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hx) (abs_nonneg _)
variable (h : K.Comparable W)
include h
theorem Comparable.adjust {G : X → ℂ}
    (he : ∀ᶠ ε in 𝓝[>] 0,Estimate (K.points ε) (fun x => (W x).re) G M) :
    ∀ᶠ ε in 𝓝[>] 0,Estimate (K.points ε) (fun x => (K.Z x).re) G M := by
  filter_upwards [he,h M] with ε hh ht
  obtain ⟨A,hA⟩ := hh
  obtain ⟨B,hB⟩ := ht
  refine ⟨A+B,?_⟩
  filter_upwards [hA,hB] with x hx hb
  rw [norm_weight,Real.exp_le_exp,Pi.sub_apply,Complex.sub_re] at hb
  exact hx.trans (Real.exp_le_exp.mpr (by linarith))
theorem Comparable.small (he : K.small (T b)) : K.small (K.twist W T b) := by
  obtain ⟨c,hc,hq⟩ := he
  refine ⟨c,hc,?_⟩
  filter_upwards [h b,hq] with ε hh ht
  simpa only [twist,zero_add] using hh.mul ht
public def errorAt (W S : X → ℂ) (T : ℝ → X → ℂ) (I : Finset ℝ) := S - ∑ b ∈ I,weight W (-b) * T b
theorem Comparable.transition
    (he : ∀ᶠ ε in 𝓝[>] 0,Estimate (K.points ε) (fun x => (W x).re) (errorAt W S T I) M)
    (ht : ∀ b ∈ I,∀ᶠ ε in 𝓝[>] 0,Subexponential (K.points ε) K.V (T b)) :
    K.transition S (K.twist W T) I M := by
  refine ⟨?_,fun b hb => ?_⟩
  · simpa only [remainder,twist_weight,errorAt] using h.adjust he
  filter_upwards [ht _ hb,h b] with ε hh hv d hd
  simpa only [twist,zero_add] using hv.mul (hh d hd)
end Hilbert16.Expansion.Collars
end
end -- module Hilbert16.Flags.PhaseBounded
section -- module Hilbert16.Flags.Crossing
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.Tree
open Expansion
variable {X Y : Type} {n q : ℕ}
  (x y : X → Point n Y) (W : X → ℂ)
  {D E : Tree n Y (q+1)} {J : Set Y} {l : Filter X}
public def crossingTerm (D : Tree n Y (q+1)) (t : ℝ) := weight W (-t) * ((D.next t).root ∘ y)
public def crossingError (D : Tree n Y (q+1)) (d : ℝ) :=
  Collars.errorAt W (D.root ∘ x) (fun t => (D.next t).root ∘ y) (D.support.cut d)
public def Crossing (l : Filter X) (D : Tree n Y (q+1)) :=
  Support.Transitions l (fun z => (W z).re) (D.root ∘ x) D.support (crossingTerm y W D)
lemma crossing_iff {D : Tree n Y (q+1)} : Crossing x y W l D ↔
    ∀ d,Estimate l (fun z => (W z).re) (crossingError x y W D d) d := Iff.rfl
lemma sum_at {I : Type} (s : Finset I) {D : I → Tree n Y q} :
    (Tree.sum s D).root ∘ x = ∑ j ∈ s,(D j).root ∘ x := by
  ext; simp [sum_root]
lemma crossed_product (d : ℝ) :
    (∑ t ∈ (D.product E).support.cut d, crossingTerm y W (D.product E) t) =
      ∑ a ∈ D.support.below E.support d, crossingTerm y W D a.1 * crossingTerm y W E a.2 := by
  rw [Support.below,Finset.sum_biUnion (D.support.disjoint E.support d)]
  refine Finset.sum_congr rfl fun t _ => ?_
  change weight W (-t) *
    ((Tree.sum (D.support.pairs E.support t) fun u => (D.next u.1).product (E.next u.2)).root ∘ y) = _
  rw [sum_at,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have he := ((D.support.mem_pairs E.support).mp ha).2.2
  rw [Tree.product_root,← he,neg_add,← weight_mul]
  exact mul_mul_mul_comm _ _ _ _
variable {x y W}
theorem Crossing.product (h : Crossing x y W l D) (k : Crossing x y W l E)
    (hv : ∀ᶠ z in l,0 ≤ (W z).re) : Crossing x y W l (D.product E) := by
  intro d
  rw [crossed_product,Tree.product_root]
  exact Support.Transitions.product h k (Support.Transitions.orders h hv) (Support.Transitions.orders k hv) hv d
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
theorem Crossing.sum {I : Type} (s : Finset I) {D : I → Tree n Y (q+1)}
    (hl : ∀ t ∈ s,(D t).Legal J) (h : ∀ t ∈ s,Crossing x y W l (D t)) :
    Crossing x y W l (Tree.sum s D) := by
  intro d
  have he : crossingError x y W (Tree.sum s D) d = ∑ t ∈ s, crossingError x y W (D t) d := by
    change _ ∘ x - ∑ t ∈ _,crossingTerm y W _ t = ∑ t ∈ s,((D t).root ∘ x-∑ u ∈ _,crossingTerm y W _ u)
    rw [sum_at,Finset.sum_sub_distrib]
    congr 1
    have hx (u : ℝ) : crossingTerm y W (Tree.sum s D) u = ∑ t ∈ s,crossingTerm y W (D t) u := by
      change weight W (-u) * ((Tree.sum s fun t => (D t).next u).root ∘ y) = _
      rw [sum_at,Finset.mul_sum]
      rfl
    simp_rw [hx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    symm
    refine Finset.sum_subset (Support.cut_subset s (fun t => (D t).support) ht d) fun u hu hn => ?_
    have hb : u ∉ (D t).support.set := fun hv => hn (Support.mem_cut.mpr ⟨hv,(Support.mem_cut.mp hu).2⟩)
    rw [crossingTerm,(hl t ht).unroll.1 _ hb,Tree.zero_root]
    ext; simp
  change Estimate _ _ (crossingError x y W _ d) d
  rw [he]
  exact Estimate.sum fun t ht => h t ht d
end Hilbert16.Transfer.Tree
end
end -- module Hilbert16.Flags.Crossing
section -- module Hilbert16.Flags.ScalarCrossing
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
open Transfer
variable {n q : ℕ} {Y : Type} (F : Point n Y → ℂ)
  (C : ScalarArray (Point n Y → ℂ)) (H : Point n Y → ℂ) (E : ScalarArray (Point n Y → ℂ))
variable {S F C H E} {d₀ : Tree n Y q} {P : Tree n Y q → Prop}
    (D : S.OutputTree F C H E d₀ P)
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ}
    (x y : ι → Point n Y) (hz : Tendsto (Complex.re ∘ Z) l atTop)
    {d K : ι → ℂ} {V W : Support} {v w : ℝ → ι → ℂ}
theorem OutputTree.crossing
    (hp : S.BandSolve hz (pullAt y) d K V v C H)
    (hf : S.BandRows hz (pullAt y) d (F ∘ x) W w E) :
    Tree.Crossing x y Z l D.tree := by
  have he : Tree.crossingTerm y Z D.tree = weighted Z (readCoeff (pullAt y) (S.output C H E)) := by
    funext t
    rw [Tree.crossingTerm,weighted_eq,D.coeff]
    rfl
  unfold Tree.Crossing
  rw [D.field,D.support,he]
  exact hp.output hf
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarCrossing
section -- module Hilbert16.Flags.TranslateCut
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer
open Expansion
namespace Support
variable (S : Support) (v : ℝ)
public def translate : Support where
  set := {t | t-v ∈ S.set}
  finite d := by
    refine ((S.finite (d-v)).image (fun t => t+v)).subset ?_
    rintro t ⟨ht,hd⟩
    exact ⟨t-v,⟨ht,sub_le_sub_right hd v⟩,sub_add_cancel ..⟩
theorem translate_cut (d : ℝ) :
    (S.translate v).cut d = (S.cut (d-v)).image (fun t => t+v) := by
  ext t
  rw [mem_cut,Finset.mem_image]
  refine ⟨fun h => ⟨t-v,mem_cut.mpr ⟨h.1,sub_le_sub_right h.2 v⟩,sub_add_cancel ..⟩,?_⟩
  rintro ⟨s,hs,rfl⟩
  obtain ⟨hs,hu⟩ := mem_cut.mp hs
  exact ⟨by simpa [translate] using hs,le_sub_iff_add_le.mp hu⟩
theorem exists_translate : ∃ v,(S.translate v).set ⊆ Ici 0 ∧ (S.set ⊆ Ici 0 → v = 0) := by
  by_cases h : S.set ⊆ Ici 0
  · exact ⟨0,fun t ht => h (by simpa [translate] using ht),fun _ => rfl⟩
  obtain ⟨a,ha⟩ := S.finite.bddBelow
  exact ⟨-a,fun t ht => by change 0 ≤ t; linarith [ha ht],fun hh => (h hh).elim⟩
variable {S} {X : Type} {l : Filter X} {Z F : X → ℂ} {p : ℝ → X → ℂ}
theorem Transitions.translate (h : Transitions l (Complex.re ∘ Z) F S (fun t => weight Z (-t) * p t)) :
    Transitions l (Complex.re ∘ Z) (weight Z (-v) * F) (S.translate v) (fun t => weight Z (-t) * p (t-v)) := by
  intro d
  have hw : Estimate l (Complex.re ∘ Z) (weight Z (-v)) v := weight_bound (.of_forall fun _ => le_rfl)
  have ht := hw.mul (h (d-v))
  rw [add_sub_cancel,mul_sub,Finset.mul_sum] at ht
  have he : (∑ t ∈ (S.translate v).cut d,weight Z (-t) * p (t-v)) =
      ∑ t ∈ S.cut (d-v),weight Z (-v) * (weight Z (-t)*p t) := by
    rw [translate_cut,Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [add_sub_cancel_right,← mul_assoc,weight_mul,neg_add_rev]
  rwa [he]
end Support
end Hilbert16.Transfer
end
end -- module Hilbert16.Flags.TranslateCut
section -- module Hilbert16.Flags.SignedJump
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
open Transfer
variable {n q : ℕ} {Y : Type} (F : Point n Y → ℂ)
  (C : ScalarArray (Point n Y → ℂ)) (H : Point n Y → ℂ) (E : ScalarArray (Point n Y → ℂ))
variable {S F C H E} {d₀ : Tree n Y q} {P : Tree n Y q → Prop}
    (D : S.OutputTree F C H E d₀ P)
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ}
    (x y : ι → Point n Y) (hz : Tendsto (Complex.re ∘ Z) l atTop)
    {d K : ι → ℂ} {V W : Support} {v w : ℝ → ι → ℂ}
open Expansion
variable {a : ℝ}
public def OutputTree.restore (a : ℝ) : Tree n Y (q+1) := .step F (S.realSupport.translate (-a)) (fun t => D.tree.next (t+a))
theorem OutputTree.legal_restore [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
    (h : ∀ r,P r → r.Legal J) : (D.restore a).Legal J := by
  refine ⟨fun t ht => D.off _ ?_,fun _ => h _ (D.child _)⟩
  simpa only [Support.translate,Set.mem_ofPred_eq,sub_neg_eq_add] using ht
theorem OutputTree.restore_zero : D.restore 0 = D.tree := by
  have he : S.realSupport.translate (-0) = D.tree.support := by
    rw [D.support]; apply Support.ext; intro t; simp [Support.translate]
  unfold restore
  simp only [he,add_zero]
  nth_rewrite 1 [← D.field]
  cases D.tree
  rfl
theorem OutputTree.signed_crossing
    (hp : S.BandSolve hz (pullAt y) d K V v C H)
    (hf : S.BandRows hz (pullAt y) d (weight Z (-a) * (F ∘ x)) W w E) :
    Tree.Crossing x y Z l (D.restore a) := by
  let f := readCoeff (pullAt y) (S.output C H E)
  have ht := hp.output hf
  have he : weighted Z f = (fun t => weight Z (-t) * f t) := funext (weighted_eq Z f)
  change Support.Transitions _ _ _ _ (weighted Z f) at ht
  rw [he] at ht
  have hv := ht.translate (-a)
  have ho : weight Z (- -a) * (weight Z (-a) * (F ∘ x)) = F ∘ x := by
    rw [← mul_assoc,weight_mul,neg_add_cancel]
    ext; simp [weight]
  have h₁ : Tree.crossingTerm y Z (D.restore a) = (fun t => weight Z (-t) * f (t- -a)) := by
    funext t
    rw [sub_neg_eq_add]
    change weight Z (-t) * ((D.tree.next (t+a)).root ∘ y) = _
    rw [D.coeff];rfl
  unfold Tree.Crossing
  rw [h₁]
  rw [ho] at hv
  exact hv
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.SignedJump
section -- module Hilbert16.Flags.ScalarSamples
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
open Transfer
variable {n q : ℕ} {Y : Type} (F : Point n Y → ℂ)
  (C : ScalarArray (Point n Y → ℂ)) (H : Point n Y → ℂ) (E : ScalarArray (Point n Y → ℂ))
variable {S F C H E} {d₀ : Tree n Y q} {P : Tree n Y q → Prop}
    (D : S.OutputTree F C H E d₀ P)
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ}
    (x y : ι → Point n Y) (hz : Tendsto (Complex.re ∘ Z) l atTop)
    {d K : ι → ℂ} {V W : Support} {v w : ℝ → ι → ℂ}
open Expansion Implicit
variable {x y hz}
theorem ScalarTrack.limit_one (j : ScalarTrack hz (pullAt y) 0 d v C) {J : ℂ}
    (hs : Tendsto (uncurry (j.values 1)) (zone l) (𝓝 J)) :
    Tendsto ((C 0 1) ∘ y) l (𝓝 J) := by
  have ht : Tendsto (TaylorTrack.coeff j.values 1) l (𝓝 J) :=
    (hs.comp (tendsto_section (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩))).congr'
      (.of_forall fun i => by simp [TaylorTrack.coeff])
  have hu : Rate l (Complex.re ∘ Z) 1 (TaylorTrack.coeff j.values 1 - (C 0 1) ∘ y) := by
    have hf := j.child 1 1
    rw [rate_zero] at hf
    exact hf
  simpa only [Pi.sub_apply,sub_sub_cancel,sub_zero] using ht.sub ((hu.decays one_pos).tendsto hz)
theorem BandRows.solve (h : S.BandRows hz (pullAt y) d K V v C)
    (hf : ∀ a, Rate l (Complex.re ∘ Z) a K)
    (hc : ∀ a, Rate l (Complex.re ∘ Z) a ((C 0 0) ∘ y))
    (j : ScalarTrack hz (pullAt y) 0 d v C) {J : ℂ} (hJ : J ≠ 0)
    (hs : Tendsto (uncurry (j.values 1)) (zone l) (𝓝 J)) :
    S.BandSolve hz (pullAt y) d K V v C (C 0 1)⁻¹ := by
  have ht := j.limit_one hs
  refine ⟨h, fun a => ⟨hf a,hc a⟩, fun _ => Rate.zero ?_,?_,j,J,hJ,hs⟩
  · filter_upwards [ht.eventually_ne hJ] with i hi
    exact sub_eq_zero.mpr (inv_mul_cancel₀ hi).symm
  exact Rate.bounded hz ((ht.inv₀ hJ).norm.eventually_le_const (lt_add_one ‖J⁻¹‖))
public def arrayShift (a : ℝ) (B : ScalarArray R) : ScalarArray R := fun p => B (rate (p.head-a))
public def ScalarTrack.shift (a p : ℝ) (j : ScalarTrack hz (pullAt y) (p-a) d w E) :
    ScalarTrack hz (pullAt y) p d (fun t => w (t-a)) (arrayShift a E) :=
  ⟨j.values,j.valid,j.child,j.parent⟩
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ScalarSamples
section -- module Hilbert16.Flags.Exchange
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
open Transfer
variable {n q : ℕ} {Y : Type} (F : Point n Y → ℂ)
  (C : ScalarArray (Point n Y → ℂ)) (H : Point n Y → ℂ) (E : ScalarArray (Point n Y → ℂ))
variable {S F C H E} {d₀ : Tree n Y q} {P : Tree n Y q → Prop}
    (D : S.OutputTree F C H E d₀ P)
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ}
    (x y : ι → Point n Y) (hz : Tendsto (Complex.re ∘ Z) l atTop)
    {d K : ι → ℂ} {V W : Support} {v w : ℝ → ι → ℂ}
open Expansion Implicit
variable {x y hz}
public def lowerTerms (U : Tree n Y (q+1)) (z : ι → Point n Y) (t : ℝ) := (U.next t).root ∘ z
public structure Exchange (x z y : ι → Point n Y) (hz : Tendsto (Complex.re ∘ Z) l atTop)
    (d : ι → ℂ) (U : Tree n Y (q+1)) (E : ScalarArray (Point n Y → ℂ)) : Prop where
  across : Tree.Crossing x z Z l U
  track : ∀ t,Nonempty (ScalarTrack hz (pullAt y) t d (lowerTerms U z) E)
public structure PivotExchange (x z y : ι → Point n Y) (hz : Tendsto (Complex.re ∘ Z) l atTop)
    (d : ι → ℂ) (U : Tree n Y (q+1)) (C : ScalarArray (Point n Y → ℂ)) : Prop
    extends Exchange x z y hz d U C where
  large : ∀ a,Rate l (Complex.re ∘ Z) a (U.root ∘ x)
  small : ∀ a,Rate l (Complex.re ∘ Z) a ((C 0 0) ∘ y)
  slope : ∃ (j : ScalarTrack hz (pullAt y) 0 d (lowerTerms U z) C) (J : ℂ),
    J ≠ 0 ∧ Tendsto (uncurry (j.values 1)) (zone l) (𝓝 J)
variable {z : ι → Point n Y} {U : Tree n Y (q+1)} {a : ℝ}
theorem lowerTerms_off (ho : ∀ t ∉ U.support.set,U.next t = 0) {t : ℝ} (ht : t ∉ U.support.set) :
    lowerTerms U z t = 0 := by
  unfold lowerTerms
  rw [ho t ht,Tree.zero_root]
  rfl
theorem PivotExchange.solve (h : PivotExchange x z y hz d U C)
    (ho : ∀ t ∉ U.support.set,U.next t = 0) (hi : U.support.set ⊆ S.realSupport.set) :
    S.BandSolve hz (pullAt y) d (U.root ∘ x) U.support (lowerTerms U z) C (C 0 1)⁻¹ := by
  obtain ⟨j,J,hJ,hm⟩ := h.slope
  have ht : weighted Z (lowerTerms U z) = Tree.crossingTerm z Z U := funext (weighted_eq _ _)
  apply BandRows.solve _ h.large h.small j hJ hm
  exact ⟨hi,fun _ hv => lowerTerms_off ho hv,ht.symm ▸ h.across,fun t _ => h.track t⟩
theorem Exchange.shift (h : Exchange x z y hz d U E)
    (ho : ∀ t ∉ U.support.set,U.next t = 0) (hi : (U.support.translate a).set ⊆ S.realSupport.set) :
    S.BandRows hz (pullAt y) d (weight Z (-a) * (U.root ∘ x)) (U.support.translate a)
      (fun t => lowerTerms U z (t-a)) (arrayShift a E) := by
  refine ⟨hi,fun _ ht => lowerTerms_off ho ht,?_,fun t _ => ?_⟩
  · have ht : weighted Z (fun t => lowerTerms U z (t-a)) =
        (fun t => weight Z (-t)*lowerTerms U z (t-a)) := funext (weighted_eq _ _)
    rw [ht]
    exact Support.Transitions.translate a h.across
  obtain ⟨j⟩ := h.track (t-a)
  exact ⟨j.shift a t⟩
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.Exchange
section -- module Hilbert16.Flags.CrossAssembly
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type} [CommRing R] [CommRing T] (S : Spectrum 1)
open Transfer
variable {n q : ℕ} {Y : Type} (F : Point n Y → ℂ)
  (C : ScalarArray (Point n Y → ℂ)) (H : Point n Y → ℂ) (E : ScalarArray (Point n Y → ℂ))
variable {S F C H E} {d₀ : Tree n Y q} {P : Tree n Y q → Prop}
    (D : S.OutputTree F C H E d₀ P)
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ}
    (x y : ι → Point n Y) (hz : Tendsto (Complex.re ∘ Z) l atTop)
    {d K : ι → ℂ} {V W : Support} {v w : ℝ → ι → ℂ}
open Expansion
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
    (U V₀ : Tree n Y (q+1))
public def Exchanges (C E : ScalarArray (Point n Y → ℂ)) (N : Tree n Y (q+1)) : Prop :=
  ∀ {ι : Type} {l : Filter ι} {Z d : ι → ℂ} {x z y : ι → Point n Y}
    {hz : Tendsto (Complex.re ∘ Z) l atTop},
    PivotExchange x z y hz d U C → Exchange x z y hz d V₀ E → Tree.Crossing x y Z l N
theorem assemble (A : Subring (Point n Y → ℂ)) (hc : ∀ p k,C p k ∈ A)
    (hi : (C 0 1)⁻¹ ∈ A) (he : ∀ p k,E p k ∈ A)
    (hu : U.Clean) (hp : U.Legal J) (hv : V₀.Legal J)
    (hd : P d₀) (hr : d₀.root = E 0 0) (hj : ∀ T,P T → T.Legal J) (h₀ : P 0)
    (hA : ∀ r ∈ A,∃ T,P T ∧ T.root = r) :
    ∃ N : Tree n Y (q+1), N.root = V₀.root ∧ N.Legal J ∧ (∀ t,P (N.next t)) ∧
      (0 ∈ lowerBounds V₀.support.set → N.next 0 = d₀ ∧ 0 ∈ lowerBounds N.support.set) ∧ Exchanges U V₀ C E N := by
  obtain ⟨a,ha,hv₀⟩ := V₀.support.exists_translate
  let T := U.support.union (V₀.support.translate a)
  have ht : T.set ⊆ Ici 0 := Set.union_subset (fun _ ht => hu.1 ht) ha
  let S := ofRealSupport T ht
  have hi₁ : U.support.set ⊆ S.realSupport.set := Set.subset_union_left.trans (include_support T ht)
  have hi₂ : (V₀.support.translate a).set ⊆ S.realSupport.set := Set.subset_union_right.trans (include_support T ht)
  let B := arrayShift a E
  have hw : ∃ w,P w ∧ w.root = B 0 0 ∧ (a = 0 → w = d₀) := by
    by_cases h : a = 0
    · exact ⟨d₀,hd,by simpa [B,arrayShift,h] using hr,fun _ => rfl⟩
    obtain ⟨w,hw,he⟩ := hA (B 0 0) (he _ _)
    exact ⟨w,hw,he,fun hb => (h hb).elim⟩
  obtain ⟨w,hw,hwr,hwd⟩ := hw
  obtain ⟨D⟩ := S.attach V₀.root C (C 0 1)⁻¹ B w P A (fun t _ => hc t) hi
    (fun t _ => he _) hw hwr h₀ hA
  refine ⟨D.restore a,rfl,D.legal_restore hj,fun _ => D.child _,?_,?_⟩
  · intro hv
    have h := hv₀ (fun _ ht => hv ht)
    rw [h,D.restore_zero]
    exact ⟨D.centre.trans (hwd h), by rw [D.support]; exact fun _ ht => S.realSupport_nonneg ht⟩
  intro I l Z d x z y hz p f
  exact D.signed_crossing x y hz (p.solve hp.unroll.1 hi₁) (f.shift hv.unroll.1 hi₂)
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.CrossAssembly
section -- module Hilbert16.Flags.CrossIncrement
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Expansion Flags Generated TrialSegment
variable {n q : ℕ} {X Y I : Type} {l : Filter X} {x y : X → Point n Y}
  {W f g : X → ℂ} {D E : Tree n Y (q+1)} {V : Tree n Y q} {J : Set Y}
public def Released (y : X → Point n Y) (W : X → ℂ) (l : Filter X) (D : Tree n Y (q+1)) (f : X → ℂ) :=
  Support.Transitions l (Complex.re ∘ W) f D.support (crossingTerm y W D)
theorem Released.product (h : Released y W l D f) (k : Released y W l E g)
    (hv : ∀ᶠ z in l,0 ≤ (W z).re) : Released y W l (D.product E) (f*g) := by
  intro d
  rw [crossed_product]
  exact Support.Transitions.product h k (Support.Transitions.orders h hv) (Support.Transitions.orders k hv) hv d
public def readCut (y : X → Point n Y) (W : X → ℂ) (D : Tree n Y (q+1)) (d : ℝ) :=
  ∑ t ∈ D.support.cut d,crossingTerm y W D t
theorem readCut_lift (d : ℝ) : readCut y W V.lift d = if 0 ≤ d then V.root ∘ y else 0 := by
  change (∑ t ∈ Support.origin.cut d,crossingTerm y W V.lift t) = _
  by_cases hd : 0 ≤ d
  · have he : Support.origin.cut d = {0} := by ext t; simp [Support.origin]; rintro rfl; exact hd
    rw [he,if_pos hd,Finset.sum_singleton]
    ext; simp [crossingTerm,lift,next,Expansion.weight]
  have he : Support.origin.cut d = ∅ := by ext t; simp [Support.origin]; rintro rfl; exact lt_of_not_ge hd
  simp [he,hd]
theorem Released.lift (hb : Subexponential l (Complex.re ∘ W) (V.root ∘ y)) : Released y W l V.lift (V.root ∘ y) := by
  intro d
  change Estimate _ _ (_ - readCut y W V.lift d) _
  rw [readCut_lift]
  split
  · rw [sub_self]; exact ⟨0,.of_forall fun _ => by simp [Real.exp_nonneg]⟩
  rename_i hd
  rw [sub_zero]
  exact Estimate.of_subexponential hb (lt_of_not_ge hd)
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
theorem readCut_increment (hl : D.Legal J) (d : ℝ) :
    readCut y W D.increment d = readCut y W D d - readCut y W (D.next 0).lift d := by
  rw [readCut_lift]
  have he : readCut y W D.increment d = ∑ t ∈ (D.support.cut d).erase 0,crossingTerm y W D t := by
    change (∑ t ∈ D.support.erase.cut d,_) = _
    rw [Support.cut_erase]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [crossingTerm,increment,next,if_neg (Finset.mem_erase.mp ht).1]
  rw [he,readCut]
  by_cases hd : 0 ∈ D.support.cut d
  · rw [if_pos (Support.mem_cut.mp hd).2,eq_sub_iff_add_eq]
    have hh := Finset.sum_erase_add _ (crossingTerm y W D) hd
    have hz : crossingTerm y W D 0 = (D.next 0).root ∘ y := by
      ext; simp [crossingTerm,Expansion.weight]
    rwa [hz] at hh
  rw [Finset.erase_eq_of_notMem hd]
  by_cases ha : 0 ≤ d
  · have hz := hl.unroll.1 0 (fun hx => hd (Support.mem_cut.mpr ⟨hx,ha⟩))
    rw [if_pos ha,hz,zero_root,show (0 : Point n Y → ℂ) ∘ y = 0 from rfl,sub_zero]
  simp [ha]
theorem Released.increment (h : Released y W l D f) (hl : D.Legal J)
    (hb : Subexponential l (Complex.re ∘ W) ((D.next 0).root ∘ y)) :
    Released y W l D.increment (f - (D.next 0).root ∘ y) := by
  intro d
  change Estimate _ _ (_ - readCut y W D.increment d) _
  rw [readCut_increment hl]
  have hh := (h d).sub ((Released.lift hb) d)
  rw [sub_sub_sub_comm] at hh
  exact hh
end Hilbert16.Transfer.Tree
end
end -- module Hilbert16.Flags.CrossIncrement
section -- module Hilbert16.Flags.CrossCollect
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Expansion Flags Generated TrialSegment
variable {n q : ℕ} {X Y I : Type} {l : Filter X} {x y : X → Point n Y}
  {W f g : X → ℂ} {D E : Tree n Y (q+1)} {V : Tree n Y q} {J : Set Y}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {T : I → Tree n Y (q+1)}
    {R : Point n Y → ℂ} {a : I → X → ℂ}
theorem readCut_collect (Q : Local T) (hl : ∀ t,(T t).Legal J) {d : ℝ} {s : Finset I}
    (hs : Q.index d ⊆ s) :
    readCut y W (Q.collect R) d = ∑ t ∈ s,readCut y W (T t) d := by
  have he (u : ℝ) (hu : u ∈ Q.parents.cut d) :
      crossingTerm y W (Q.collect R) u = ∑ t ∈ s,crossingTerm y W (T t) u := by
    change weight W (-u) * ((Q.children u).root ∘ y) = _
    rw [Q.children_root u s ((Q.mono_index (Support.mem_cut.mp hu).2).trans hs)
      (fun j => (hl j).unroll.1 u)]
    ext; simp only [Pi.mul_apply,comp_apply,Finset.sum_apply,Finset.mul_sum,crossingTerm]
  change (∑ u ∈ Q.parents.cut d,crossingTerm y W (Q.collect R) u) = _
  rw [Finset.sum_congr rfl he,Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  symm
  refine Finset.sum_subset (Q.cut_subset t d) fun u hu hn => ?_
  have hm : u ∉ (T t).support.set := fun ht => hn (Support.mem_cut.mpr ⟨ht,(Support.mem_cut.mp hu).2⟩)
  rw [crossingTerm,(hl t).unroll.1 u hm,zero_root]
  ext; simp
theorem Released.collect (Q : Local T) (hl : ∀ t,(T t).Legal J)
    (hh : ∀ t,Released y W l (T t) (a t))
    (hp : ∀ d,∃ s,Q.index d ⊆ s ∧ Estimate l (Complex.re ∘ W) (f - ∑ t ∈ s,a t) d) :
    Released y W l (Q.collect R) f := by
  intro d
  obtain ⟨s,hs,h⟩ := hp d
  change Estimate _ _ (f - readCut y W _ d) _
  rw [readCut_collect Q hl hs]
  have ht : Estimate l (Complex.re ∘ W) (∑ t ∈ s,(a t - readCut y W (T t) d)) d :=
    Estimate.sum fun t _ => hh t d
  have he := h.add ht
  rwa [Finset.sum_sub_distrib,sub_add_sub_cancel] at he
public def mixedAt (a : I → X → ℂ) (v : X → ℂ) (w : List I) (u : X) := v u * (w.map (fun i => a i u)).prod
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem Released.mixed (h : ∀ i,Released y W l (T i).increment (a i))
    (hv : Subexponential l (Complex.re ∘ W) (V.root ∘ y)) (hu : ∀ᶠ z in l,0 ≤ (W z).re) (w : List I) :
    Released y W l (mixed T V w) (mixedAt a (V.root ∘ y) w) := by
  induction w with
  | nil =>
    have he : mixedAt a (V.root ∘ y) [] = V.root ∘ y := by ext; simp [mixedAt]
    rw [he]
    exact Released.lift hv
  | cons i w ih =>
    have he : mixedAt a (V.root ∘ y) (i::w) = a i * mixedAt a (V.root ∘ y) w := by
      ext; simp [mixedAt,mul_left_comm]
    rw [he]
    exact (h i).product ih hu
end Hilbert16.Transfer.Tree
end
end -- module Hilbert16.Flags.CrossCollect
section -- module Hilbert16.Flags.CrossOperation
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Expansion Flags Generated TrialSegment
variable {n q : ℕ} {X Y I : Type} {l : Filter X} {x y : X → Point n Y}
  {W f g : X → ℂ} {D E : Tree n Y (q+1)} {V : Tree n Y q} {J : Set Y}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I] [DecidableEq I]
    {T : I → Tree n Y (q+1)} {K S : Set (I → ℂ)} {F : (I → ℂ) → ℂ}
theorem Crossing.operation (hl : ∀ i,(T i).Legal J) (hd : ∀ i,(T i).Clean)
    (hh : ∀ i,Crossing x y W l (T i)) (hz : Tendsto (Complex.re ∘ W) l atTop)
    (ht : MapsTo (tipFeed T) J S) (hF : AnalyticOnNhd ℂ F S) (hK : IsCompact K) (hk : K ⊆ S)
    (hv : ∀ᶠ u in l,feed (centers T) (y u) ∈ K) :
    Crossing x y W l (Tree.operation T hd F) := by
  have hd₀ : ∀ i,(centers T i).Clean := fun i => (hd i).2
  let H := fun w => Tree.operation (centers T) hd₀ (divided F w)
  have hH (w) : (H w).Legal J := legal_operation _ _ _ (fun i => (hl i).unroll.2 0) ht (analytic_divided hF w)
  let Q := local_terms T H hd
  let b := feed (centers T) ∘ y
  let z := feed T ∘ x - b
  let e := fun i u => z u i
  let a := fun w => mixedAt e ((H w).root ∘ y) w
  have hu := hz.eventually_ge_atTop 0
  have h₁ (v : (I → ℂ) → ℂ) (ha : AnalyticOnNhd ℂ v K) : Subexponential l (Complex.re ∘ W) (v ∘ b) := by
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
    exact .bounded (hv.mono fun _ h => hC _ h) hu
  have h₂ (i) : Released y W l (T i).increment (e i) := by
    let p : (I → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact Released.increment (hh i) (hl i) (h₁ p (fun t _ => p.analyticAt t))
  have hr (w) : Released y W l (terms T H w) (a w) := by
    refine Released.mixed h₂ ?_ hu w
    rw [show H w = Tree.operation _ _ _ from rfl,operation_root]
    exact h₁ _ ((analytic_divided hF w).mono hk)
  change Released y W l (Q.collect (F ∘ feed T)) ((F ∘ feed T) ∘ x)
  refine Released.collect Q (fun w => legal_mixed T hl (hH w) w) hr fun d => ?_
  obtain ⟨u,hp,hg⟩ := exists_gap T hd
  obtain ⟨N,hN⟩ := exists_nat_gt (d/(u/2/2))
  have hn : d < N*(u/2/2) := (div_lt_iff₀ (by positivity)).mp hN
  refine ⟨short I N,?_,?_⟩
  · intro w hw
    obtain ⟨t,ht,hd⟩ := (Q.mem_index d w).mp hw
    exact terms_short T H hg hp (hn.trans_le (by gcongr; linarith)) ht hd
  have hs (i) : Estimate l (Complex.re ∘ W) (e i) (u/2) := by
    have he : (T i).increment.support.cut (u/2) = ∅ := by
      ext t
      simp only [Support.mem_cut,Finset.notMem_empty,iff_false]
      exact fun h => (half_lt_self hp).not_ge ((hg i h.1).trans h.2)
    simpa only [he,Finset.sum_empty,sub_zero] using h₂ i (u/2)
  have hk' := taylor_estimate (b:=b) (z:=z) hz hK (hF.mono hk) hv (half_pos hp) hs hn
  have he (u) : taylor F (b u) (z u) N = (∑ w ∈ short I N,a w) u := by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [a,mixedAt,comp_apply,H,operation_root]
    rfl
  have hf (u) : b u + z u = feed T (x u) := add_sub_cancel _ _
  simp only [he,hf] at hk'
  exact hk'
end Hilbert16.Transfer.Tree
end
end -- module Hilbert16.Flags.CrossOperation
section -- module Hilbert16.Flags.CrossTrim
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.Tree
open Expansion
variable {X Y : Type} {n q : ℕ}
  (x y : X → Point n Y) (W : X → ℂ)
  {D E : Tree n Y (q+1)} {J : Set Y} {l : Filter X}
lemma crossingError_trim (d : ℝ) :
    crossingError x y W D.trim d = crossingError x y W D d + ∑ t ∈ (D.support.cut d).filter (fun t => t < 0), crossingTerm y W D t := by
  change D.trim.root ∘ x - ∑ t ∈ D.trim.support.cut d,crossingTerm y W D.trim t =
    D.root ∘ x - ∑ t ∈ D.support.cut d,crossingTerm y W D t + _
  rw [Tree.trim_root,show D.trim.support = D.support.upper from rfl,Support.upper_cut]
  have he : (∑ t ∈ (D.support.cut d).filter (fun t => 0 ≤ t), crossingTerm y W D.trim t) =
      ∑ t ∈ (D.support.cut d).filter (fun t => 0 ≤ t), crossingTerm y W D t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    unfold crossingTerm
    rcases (Finset.mem_filter.mp ht).2.eq_or_lt with rfl | hp
    · rw [Tree.trim_center,Tree.trim_root]
    rw [Tree.trim_next_pos _ hp]
  rw [he,← Finset.sum_filter_add_sum_filter_not (D.support.cut d) (fun t => 0 ≤ t)]
  simp only [not_le,sub_add_eq_sub_sub,sub_add_cancel]
variable {x y W}
theorem Crossing.trim (h : Crossing x y W l D)
    (hz : ∀ t ∈ D.support.set,t < 0 → ∀ d,Estimate l (fun z => (W z).re) (crossingTerm y W D t) d) :
    Crossing x y W l D.trim := by
  intro d
  change Estimate _ _ (crossingError x y W D.trim d) d
  rw [crossingError_trim]
  exact (h d).add (Estimate.sum fun _ ht =>
    hz _ (Support.mem_cut.mp (Finset.mem_filter.mp ht).1).1 (Finset.mem_filter.mp ht).2 _)
end Hilbert16.Transfer.Tree
end
end -- module Hilbert16.Flags.CrossTrim
section -- module Hilbert16.Flags.PhaseIsolation
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Expansion.Collars
variable {X : Type} {K : Collars X} {S W : X → ℂ} {T : ℝ → X → ℂ} {a b M : ℝ} {I : Finset ℝ}
theorem Comparable.picks (h : K.Comparable W)
    (he : ∀ᶠ ε in 𝓝[>] 0,Estimate (K.points ε) (fun x => (W x).re) (errorAt W S T I) M)
    (ht : ∀ b ∈ I,∀ᶠ ε in 𝓝[>] 0,Subexponential (K.points ε) K.V (T b)) (ha : a < M) :
    K.Picks W S T I a := by
  intro b hb hb' hs
  have hh := isolate (h.transition he ht) hb (hb'.trans_lt ha) (fun d hd hd' => h.small (hs d hd hd'))
  have hx : weight W b * S - T b = weight (K.Z-W) (-b) * (weight K.Z b * S - K.twist W T b) := by
    unfold twist
    rw [mul_sub,← mul_assoc,← mul_assoc,weight_mul,neg_add_cancel]
    have he : weight (K.Z-W) 0 = 1 := by ext; simp [weight]
    rw [he,one_mul]
    congr 2
    ext x
    simp only [weight,Pi.mul_apply,Pi.sub_apply,Complex.ofReal_neg,← Complex.exp_add]
    congr 1; ring
  filter_upwards [hh,h (-b)] with ε hd hg
  rw [hx]
  obtain ⟨c,hc,hd⟩ := hd
  exact ⟨_,by simpa using hc,hg.mul hd⟩
theorem Phase.normalizes (h : K.Phase W) (hi : K.IsolatedAt W S T b)
    (ht : ∀ᶠ ε in 𝓝[>] 0,Subexponential (K.points ε) K.V (T b)) : K.isolates S T b := by
  filter_upwards [hi,h.near,h.large,ht] with ε hi hn hv ht
  have he : Decays (K.points ε) K.V ((fun x => (b:ℂ)*K.Z x) - (fun x => (b:ℂ)*W x)) := by
    have hx : (fun x => (b:ℂ)*K.Z x) - (fun x => (b:ℂ)*W x) = (K.Z-W)*(fun _ => (b:ℂ)) := by
      ext; simp only [Pi.sub_apply,Pi.mul_apply]; ring
    rw [hx]
    exact hn.mul_subexponential (Bounded.subexp ⟨‖(b:ℂ)‖,.of_forall fun _ => le_rfl⟩ (hv.eventually_ge_atTop 0))
  exact Decays.correct_exponent hv hi he ht
theorem Phase.selects (h : K.Phase W)
    (he : ∀ᶠ ε in 𝓝[>] 0,Estimate (K.points ε) (fun x => (W x).re) (errorAt W S T I) M)
    (ht : ∀ b ∈ I,∀ᶠ ε in 𝓝[>] 0,Subexponential (K.points ε) K.V (T b)) (ha : a < M) :
    K.Selects S T I a := by
  intro b hb hb' hs
  exact h.normalizes (h.comparable.picks he ht ha b hb hb' hs) (ht b hb)
end Hilbert16.Expansion.Collars
end
end -- module Hilbert16.Flags.PhaseIsolation
section -- module Hilbert16.Flags.RayWeights
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.TestPath
open Expansion Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  {D : L.TestPath a b A B U p drift} {i : Fin (n+1)} {ε : ℝ}
  {Y : Type} [Zero Y] {R : Bands Y} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
open CauchyGreen
variable {O : Set ℂ} {F G : ℂ → ℂ}
theorem Listed.mul_growth (hh : D.Listed i O F) (h : D.Growth i O G) (hs : far O ≤ far (D.zone i)) :
    D.Listed i O (G*F) := by
  have h₀ := ((far_mem _).mono (D.zone_sector i)).filter_mono hs
  obtain ⟨C,hc,K,hk,hg⟩ := h
  apply hh.mul_log (add_nonneg hc hk)
  filter_upwards [h₀,hg] with z hz hg
  have hv : 0 ≤ L.realPath a b i z.re := le_trans (by norm_num) (D.rates i _ hz.1).large
  exact hg.trans (Real.exp_le_exp.mpr (by linarith [mul_nonneg hk (D.nonneg hz),mul_nonneg (add_nonneg hc hk) hv]))
theorem Regular.product (h : D.Regular i O F) (ht : D.Regular i O G) (hs : far O ≤ far (D.zone i)) :
    D.Regular i O (F*G) := by
  refine ⟨(h.smooth.and ht.smooth).mono (fun _ h => h.1.mul h.2),?_,
    ((ht.defects.mul_growth h.growth hs).add (h.defects.mul_growth ht.growth hs)).congr ?_⟩
  · obtain ⟨C,hc,K,hk,h⟩ := h.growth
    obtain ⟨C',hc',K',hk',ht⟩ := ht.growth
    refine ⟨C+C',add_nonneg hc hc',K+K',add_nonneg hk hk',?_⟩
    filter_upwards [h,ht] with z h ht
    rw [Pi.mul_apply,norm_mul,add_mul,add_add_add_comm,Real.exp_add]
    exact mul_le_mul h ht (norm_nonneg _) (Real.exp_pos _).le
  filter_upwards [h.smooth,ht.smooth] with z hf hg
  exact (dbar_mul (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)).symm
variable (D)
public structure Weights (W : Fin (n+1) → ℂ → ℂ) : Prop where
  ray : ∀ i,∀ᶠ u : ℝ in atTop,W i u = D.Z i u
  regular : ∀ i t ε,ε ∈ Ioc (0:ℝ) 1 → D.Regular i (D.core i ε) (weight (W i) t)
variable {D} {W : Fin (n+1) → ℂ → ℂ} (H : D.Node R)
public def Node.withWeight (W : Fin (n+1) → ℂ → ℂ) (t : ℝ) := weight (W H.index) t * H.G
omit [Zero Y] in
theorem Node.real_weight (hW : D.Weights W) (t : ℝ) : ((D.chart R).level H).Normalizes t (H.withWeight W t) := by
  filter_upwards [hW.ray H.index,H.weighted_ray t] with u hu hw
  simpa only [Node.withWeight,Node.weighted,Pi.mul_apply,weight,hu] using hw
omit [Zero Y] in
theorem Node.regular_weight (hW : D.Weights W) (t : ℝ) (he : ε ∈ Ioc (0:ℝ) 1) :
    D.Regular H.index (D.core H.index ε) (H.withWeight W t) :=
  (hW.regular _ t _ he).product (H.regular.restrict (D.core_zone H.index he)) (D.core_zone _ he)
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Flags.RayWeights
section -- module Hilbert16.Flags.RayStep
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.TestPath
open Expansion Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  {D : L.TestPath a b A B U p drift} {i : Fin (n+1)} {ε : ℝ}
  {Y : Type} [Zero Y] {R : Bands Y} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
namespace Node
variable {W : Fin (n+1) → ℂ → ℂ} (H : D.Node R)
omit [Zero Y] in
lemma weight_pass (h : (D.collarData H.index).collars.IsolatedAt (W H.index) (R.band H.word) (R.child H.word) t) :
    ∀ᶠ ε in 𝓝[>] 0, Decays (far (L.goodCollar a b H.index ε)) (fun z => L.junctionWeight a b H.index z.re)
      (H.withWeight W t - R.child H.word t) := by
  filter_upwards [h,H.agrees] with ε h he
  obtain ⟨c,hc,X,hX⟩ := h
  refine ⟨c,hc,X,?_⟩
  filter_upwards [hX,he] with z hX he
  rw [Pi.sub_apply,withWeight,Pi.mul_apply,he]
  exact hX
theorem next_weight (hW : D.Weights W) (h : D.Incoming R H.index H.word t)
    (hs : (D.collarData H.index).collars.IsolatedAt (W H.index) (R.band H.word) (R.child H.word) t) :
    (D.chart R).Terminal H t ∨ ∃ H', (D.chart R).Next H t H' := by
  have hh := (small_parameters (by norm_num : (0:ℝ)<1/4)).and (H.weight_pass hs)
  by_cases hi : H.index = 0
  · obtain ⟨ε,⟨he,hs⟩,hb⟩ := (hh.and (h.bounded hi)).exists
    obtain ⟨J,hJ⟩ := D.finish (full he) (H.regular_weight hW t (full he)) hb hs
    exact .inl ⟨congrArg Fin.val hi,h.zero hi,_,J,H.real_weight hW _,hJ⟩
  obtain ⟨hv,hF⟩ := h.next hi
  obtain ⟨ε,⟨he,hs⟩,hε⟩ := (hh.and hF.extend).exists
  have hj := prev_lt hi
  have hl : (H.word ++ [t]).length + (prev H.index).val = n := by
    have h := H.length
    change H.index.val-1 < H.index.val at hj
    simp only [List.length_append,List.length_singleton,prev]
    omega
  let H' : D.Node R := ⟨prev H.index,H.word ++ [t],hl,hv,_,hε he
    (H.regular_weight hW t (full he)) hs,D.patch_match hj.le (full he)⟩
  refine .inr ⟨H',hj,?_,?_,D.patch_match le_rfl (full he),?_⟩
  · intro e
    change R.array ((H.word ++ [t]) ++ e) = _
    rw [List.append_assoc]
    rfl
  · exact (D.patch_ray (i := H.index) (G := H.withWeight W t) (F := R.child H.word t) he).and
      (H.real_weight hW t) |>.mono fun _ h => h.1.trans h.2
  · exact H'.regular.targets hi rfl
end Node
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Flags.RayStep
section -- module Hilbert16.Flags.RayFlat
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.TestPath
open Expansion Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  {D : L.TestPath a b A B U p drift} {i : Fin (n+1)} {ε : ℝ}
  {Y : Type} [Zero Y] {R : Bands Y} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
variable (D) (W : Fin (n+1) → ℂ → ℂ) (R)
public def Selections (W : Fin (n+1) → ℂ → ℂ) (R : Bands Y) : Prop :=
  ∀ i w,w.length+i.val=n → R.admissible w → (∀ e,R.array (w++e) = 0) →
    ∀ N > (0:ℝ),∃ a I,N ≤ a ∧ a ∈ I ∧
      (D.collarData i).collars.Picks (W i) (R.band w) (R.child w) I a ∧
      ∀ s ∈ I,s ≤ a → D.Incoming R i w s
variable {D W R} (h : D.Selections W R) (hW : D.Weights W)
include h hW
theorem Selections.flat (H : D.Node R) (hz : (D.chart R).ZeroAt H) :
    ((D.chart R).level H).Flat := by
  let C := D.chart R
  induction k : C.depth H using Nat.strong_induction_on generalizing H with
  | h d ih =>
    intro N hN
    obtain ⟨a,I,ha,hi,hP,hs⟩ := h H.index H.word H.length H.valid hz N hN
    have step (s) (hs' : s ∈ I) (hsa : s ≤ a)
        (he : (D.collarData H.index).collars.IsolatedAt (W H.index) (R.band H.word) (R.child H.word) s) :
        (C.level H).K.small ((C.level H).child s) ∧ Expansion.Estimate atTop (C.level H).scale (fun u : ℝ => (C.level H).G u) s := by
      rcases H.next_weight hW (hs _ hs' hsa) he with ⟨_,hc,F,J,hf,hr⟩|⟨K,hk,h₁,h₂,h₃,h₄⟩
      · exact ⟨Collars.small_congr (C.level H).K.small_zero (hc (hz _)),hf.decay ⟨_,J.bounded_tail hr⟩⟩
      have hj : C.ZeroAt K := fun e => (h₁ e).trans (hz _)
      have hw := ih (C.depth K) (k ▸ hk) K hj rfl
      exact ⟨Collars.small_congr (h₄.small hw) h₃,h₂.decay hw.bounded⟩
    have hb := hP.ordered hi fun s hs' hsa he => (step s hs' hsa.le he).1
    exact (step a hi le_rfl hb).2.weaken (C.level H).nonneg ha
theorem Selections.zero (hv : R.admissible []) (hz : ∀ w,R.array w = 0)
    (hh : ∀ᶠ z in far (D.zone (Fin.last n)),AnalyticAt ℂ (R.band []) z)
    (hg : D.Growth (Fin.last n) (D.zone (Fin.last n)) (R.band []))
    (hr : AnalyticOnNhd ℝ (fun x : ℝ => R.band [] x) (Ici 0)) :
    ∀ u : ℝ,0 ≤ u → R.band [] u = 0 := by
  obtain ⟨S,X,hS,hhol,hq,hp,hu,hX,hfront,hin⟩ := D.root_setting_drift hh hg
  let H := D.root R hv (Regular.of_hol hh hg)
  have hf : Maximum.FlatRay S.G (D.scale (Fin.last n)) := by
    rw [hS]
    exact h.flat hW H hz
  have he := S.root_zero hhol hq hp hf
    (hu.mono fun _ hu => hu.2.trans (add_le_add_right ((D.band _).δ_small.trans (by norm_num)) _)) hX hfront hin
  have ht : ∀ᶠ u : ℝ in atTop, R.band [] u = 0 := hu.mono fun _ hu => (congrFun hS _).symm.trans (he hu.1)
  exact fun _ hu => Continuation.zero_on_interval isPreconnected_Ici (eventually_ge_atTop 0) hr ht hu
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Flags.RayFlat
section -- module Hilbert16.Flags.MovingWeights
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {Y : Type} [Zero Y] {R : β → TestPath.Bands Y} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ)
public def onRay (x : β) (i : Fin (n+1)) := sectionAt x (W i)
public structure Weights : Prop where
  regular : ∀ i t ε, ε ∈ Ioc (0:ℝ) 1 → T.Regular i 0 (T.core i ε) (weight (W i) t)
  fixed : ∀ᶠ x in m,(T.D x).Weights (onRay W x)
public def Selections (R : β → TestPath.Bands Y) := ∀ᶠ x in m,(T.D x).Selections (onRay W x) (R x)
public structure Cut (R : β → TestPath.Bands Y) (i : Fin (n+1)) (w : List ℝ) (t : ℝ) (I : Finset ℝ) : Prop where
  mem : t ∈ I
  pick : ∀ k,(T.collars i k).Picks (W i) (raw R w) (child R w) I t
  next : i ≠ 0 → ∀ s ∈ I,(∀ᶠ x in m,(R x).admissible (w ++ [s])) ∧ T.Patchable i (child R w s)
  earlier : i ≠ 0 → ∀ s ∈ I,s < t → ZeroAt (m:=m) R (w ++ [s])
  zero : i = 0 → ∀ s ∈ I,s < t → ∀ᶠ ε in 𝓝[>] 0,
    (fun _ => (0:ℂ)) =ᶠ[T.points 0 (T.collar i ε)] child R w s
variable {T W}
theorem Passable.ray_flat (hb : T.Passable R i k w G) (h : T.Selections W R) (hw : T.Weights W)
    (hz : ZeroAt (m:=m) R w) : T.Flat i G := by
  filter_upwards [hb.valid,hb.regular.fixed,h,hw.fixed,hz] with x hv hr he hw hz
  let H : (T.D x).Node (R x) := ⟨i,w,hb.length,hv,sectionAt x G,hr,
    hb.agrees.mono fun _ hh => (far_mem _).mono fun z hz => hh x z hz⟩
  exact he.flat hw H hz
omit [Zero Y] in
theorem Passable.weight_pass (hb : T.Passable R i k w G)
    (hi : (T.collars i k).IsolatedAt (W i) (raw R w) (child R w) t) :
    ∀ᶠ ε in 𝓝[>] 0,Decays (T.points k (T.collar i ε)) (T.V i) (weight (W i) t * G-child R w t) := by
  filter_upwards [hi,hb.agrees.moving k] with ε he hG
  obtain ⟨c,hc,X,hX⟩ := he
  refine ⟨c,hc,X,?_⟩
  filter_upwards [hX,hG] with x hX hG
  rw [Pi.sub_apply,Pi.mul_apply,hG]
  exact hX
omit [Zero Y] in
theorem picked_later (hd : k ≤ d) (h : (T.collars i k).IsolatedAt (W i) G (child R w) t) :
    (T.collars i d).IsolatedAt (W i) G (child R w) t :=
  h.mono fun _ ⟨c,hc,C,he⟩ => ⟨c,hc,C,he.filter_mono (T.later hd)⟩
omit [Zero Y] in
theorem Passable.withWeight [m.NeBot] (hb : T.Passable R i k w G)
    (hw : T.Weights W) (he : ε ∈ Ioc (0:ℝ) 1) (t) :
    T.Regular i k (T.core i ε) (weight (W i) t * G) :=
  ((hw.regular _ _ _ he).restrict (T.later (Nat.zero_le _))).mul (hb.regular.restrict (T.core_zone _ _ he))
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.MovingWeights
section -- module Hilbert16.Flags.MovingChoose
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {Y : Type} [Zero Y] {R : β → TestPath.Bands Y} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ)
variable {T W} [m.NeBot]
lemma Passable.advance_weight (hb : T.Passable R i k w G) (hW : T.Weights W) (hi : i ≠ 0) (ha : T.Cut W R i w t I)
    {s : ℝ} (hs : s ∈ I) (he : (T.collars i k).IsolatedAt (W i) (raw R w) (child R w) s) :
    ∃ ε ∈ Ioc (0:ℝ) (1/4),
      T.Passable R (prev i) (k+1) (w ++ [s]) (T.patch i ε (weight (W i) s * G) (child R w s)) := by
  obtain ⟨hv,hF⟩ := ha.next hi s hs
  obtain ⟨ε,⟨hε,he⟩,h'⟩ := (((TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)).and (hb.weight_pass he)).and hF.extend).exists
  have hh := prev_lt hi
  refine ⟨ε,hε,?_,hv,h' hε (hb.withWeight hW (TestPath.full hε) s)
    he,T.patch_same hh.le (TestPath.full hε)⟩
  have hl := hb.length
  simp only [List.length_append,List.length_singleton,prev]
  change i.val - 1 < i.val at hh
  omega
lemma Passable.earlier_weight (hb : T.Passable R i k w G) (ha : T.Cut W R i w t I) (h : T.Selections W R) (hW : T.Weights W)
    {s : ℝ} (hs : s ∈ I) (hst : s < t) (he : (T.collars i k).IsolatedAt (W i) (raw R w) (child R w) s) :
    (T.collars i (k+3)).small (child R w s) := by
  by_cases hi : i = 0
  · exact T.small_later (Nat.zero_le _) (Collars.small_congr (T.collars i 0).small_zero (ha.zero hi s hs hst))
  obtain ⟨ε,hε,hG⟩ := hb.advance_weight hW hi ha hs he
  have hf := hG.ray_flat h hW (ha.earlier hi s hs hst)
  have hh := hG.regular.small hi hf
  exact Collars.small_congr hh (T.patch_match le_rfl (TestPath.full hε) _)
/-- At most three stages are consumed per earlier child. The
bound does not depend on its chosen junction. -/
theorem Passable.isolate_weight (hb : T.Passable R i k w G) (ha : T.Cut W R i w t I) (h : T.Selections W R) (hW : T.Weights W) :
    (T.collars i (k+3*I.card)).IsolatedAt (W i) (raw R w) (child R w) t := by
  classical
  let J := fun a : ℝ => I.filter (fun b => b < a)
  let d := fun a => k+3*(J a).card
  have hmono {a b : ℝ} (hb : b ∈ I) (h : b < a) : d b + 3 ≤ d a := by
    have hs : J b ⊆ J a := by
      intro s hs
      obtain ⟨hs,ht⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hs,ht.trans h⟩
    have h₁ : b ∈ J a := Finset.mem_filter.mpr ⟨hb,h⟩
    have h₂ : b ∉ J b := by simp [J]
    have hc := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hs,fun e => h₂ (e.symm ▸ h₁)⟩)
    unfold d
    omega
  have h₀ : d t ≤ k+3*I.card := by
    unfold d
    gcongr
    exact Finset.filter_subset _ _
  refine picked_later h₀ ?_
  let S := (I : Set ℝ) ∩ Iic t
  have hw : S.WellFoundedOn (· < ·) := (I.finite_toSet.subset inter_subset_left).wellFoundedOn
  refine hw.induction (P := fun a => (T.collars i (d a)).IsolatedAt (W i) (raw R w) (child R w) a) ⟨ha.mem,le_refl t⟩ ?_
  intro a ha' ih
  refine ha.pick (d a) a ha'.1 ha'.2 fun b hb' hba => ?_
  have ht := hba.trans_le ha'.2
  exact T.small_later (hmono hb' hba)
    ((hb.later (show k ≤ d b by unfold d; omega)).earlier_weight ha h hW hb' ht (ih b ⟨hb',ht.le⟩ hba))
lemma Passable.follow_weight (hb : T.Passable R i k w G) (hi : i ≠ 0) (ha : T.Cut W R i w t I)
    (h : T.Selections W R) (hW : T.Weights W) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), T.Passable R (prev i) (k+3*I.card+1) (w ++ [t])
      (T.patch i ε (weight (W i) t * G) (child R w t)) := by
  have hh := hb.later (show k ≤ k+3*I.card by omega)
  obtain ⟨hv,hF⟩ := ha.next hi t ha.mem
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/4),hh.weight_pass (hb.isolate_weight ha h hW),hF.extend] with ε hε he hf
  have hu := prev_lt hi
  refine ⟨?_,hv,hf hε (hh.withWeight hW (TestPath.full hε) t) he,T.patch_same hu.le (TestPath.full hε)⟩
  have hl := hb.length
  simp only [List.length_append,List.length_singleton,prev]
  change i.val - 1 < i.val at hu
  omega
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.MovingChoose
section -- module Hilbert16.Flags.MovingRoute
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {Y : Type} [Zero Y] {R : β → TestPath.Bands Y} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ)
variable (R : β → TestPath.Bands Y) (μ : Fin (n+1) → ℝ) (c c' : ℂ)
public inductive Route : Fin (n+1) → List ℝ → ℕ → Prop
  | terminal (w : List ℝ) (I : Finset ℝ) (hb : T.Cut W R 0 w (μ 0) I)
      (left : T.Lateral (child R w (μ 0)) 1 c) (right : T.Lateral (child R w (μ 0)) (-1) c') :
      Route 0 w (3*I.card+1)
  | step (i : Fin (n+1)) (w : List ℝ) (I : Finset ℝ) (hi : i ≠ 0) (hb : T.Cut W R i w (μ i) I) (d)
      (tail : Route (prev i) (w ++ [μ i]) d) : Route i w (3*I.card+1+d)
public def products (i : Fin (n+1)) (x : β × ℂ) :=
  ∏ j ∈ Finset.Iic i, weight (W j) (μ j) x
lemma products_zero : products W μ 0 = weight (W 0) (μ 0) := by
  have h : Finset.Iic (0 : Fin (n+1)) = {0} := by ext; simp
  ext x
  simp [products,h]
lemma products_next (hi : i ≠ 0) :
    products W μ i = products W μ (prev i) * weight (W i) (μ i) := by
  have h : Finset.Iic i = insert i (Finset.Iic (prev i)) := by
    ext z
    simp only [Finset.mem_Iic,Finset.mem_insert]
    exact ⟨fun h => h.eq_or_lt.imp_right le_prev,fun h => h.elim Eq.le (fun hz => hz.trans (prev_lt hi).le)⟩
  have hn : i ∉ Finset.Iic (prev i) := by simp [(prev_lt hi).not_ge]
  ext x
  simp only [products,h,Finset.prod_insert hn,Pi.mul_apply]
  rw [mul_comm]
variable {T W R μ c c'} [m.NeBot]
theorem Route.normalized (hl : T.Route W R μ c c' i w d) (h : T.Selections W R) (hW : T.Weights W) (hg : T.Passable R i k w G) :
    c = c' ∧ Tendsto (products W μ i * G) (T.points (k+d) (T.core i 1)) (𝓝 c) := by
  induction hl generalizing k G with
  | terminal w I hb hc hc' =>
    let s := k+3*I.card
    have hh := hg.later (show k ≤ s by unfold s; omega)
    have hi := hh.weight_pass (hg.isolate_weight hb h hW)
    obtain ⟨ε,he,hi,h₁,h₂⟩ := ((TestPath.small_parameters one_pos).and (hi.and (hc.and hc'))).exists
    have hm := (hh.withWeight hW he (μ 0)).estimate.limit he (T.transfer_edge c he hi 1 h₁)
      (T.transfer_edge c' he hi (-1) h₂)
    rw [products_zero,← Nat.add_assoc]
    exact ⟨hm.1,hm.2.mono_left (T.cores 0 (s+1) he)⟩
  | step i w I hi hb d ht ih =>
    let s := k+3*I.card
    have hh := hg.later (show k ≤ s by unfold s; omega)
    obtain ⟨ε,he,hg'⟩ := hh.advance_weight hW hi hb hb.mem (hg.isolate_weight hb h hW)
    obtain ⟨h₁,h₂⟩ := ih hg'
    have hs : k+(3*I.card+1+d)=s+1+d := by unfold s; omega
    rw [hs,products_next W μ hi,mul_assoc]
    refine ⟨h₁,(h₂.mono_left (T.inner hi _)).congr' ?_⟩
    filter_upwards [T.here _ _] with x hx
    have hB : T.blend i ε x = 1 := ((T.D x.1).blend_unit he ((T.back _ _).trans_le hx.2) hx.1).eq_of_nhds
    simp only [Pi.mul_apply,T.patch_inner hB]
theorem Route.limit (hl : T.Route W R μ c c' (Fin.last n) [] d) (h : T.Selections W R) (hW : T.Weights W)
    (hv : ∀ᶠ x in m, (R x).admissible []) (hg : T.Regular (Fin.last n) 0 (T.zone (Fin.last n)) (raw R []))
    (u : β → ℝ) (hu : ∀ᶠ x in m, T.stage d x ≤ u x) :
    c = c' ∧ Tendsto (fun x => products W μ (Fin.last n) (x,u x) * (R x).band [] (u x)) m (𝓝 c) := by
  have hb : T.Passable R (Fin.last n) 0 [] (raw R []) :=
    ⟨by simp,hv,hg,Eventually.of_forall fun _ _ _ _ => rfl⟩
  obtain ⟨h₁,h₂⟩ := hl.normalized h hW hb
  rw [zero_add] at h₂
  have ht := T.ray_half d (Fin.last n) 1 ⟨one_pos,le_rfl⟩ u hu
  exact ⟨h₁,h₂.comp (ht.mono_right inf_le_left)⟩
theorem Route.fixed_margin (hl : T.Route W R μ c c' i w d) (h : T.Selections W R) (hW : T.Weights W) (hg : T.Passable R i k w G)
    (hd : δ ∈ Ioc (0:ℝ) 1) :
    Tendsto (products W μ i * G) (T.points (k+d) (T.core i δ)) (𝓝 c) := by
  cases hl with
  | terminal w I hb hc hc' =>
    let s := k+3*I.card
    have hh := hg.later (show k ≤ s by unfold s; omega)
    have hi := hh.weight_pass (hg.isolate_weight hb h hW)
    obtain ⟨ε,hε,hi,h₁,h₂⟩ := ((TestPath.small_parameters hd.1).and (hi.and (hc.and hc'))).exists
    have he : ε ∈ Ioc (0:ℝ) 1 := ⟨hε.1,hε.2.trans hd.2⟩
    have hm := (hh.withWeight hW he (μ 0)).estimate.limit he (T.transfer_edge c he hi 1 h₁)
      (T.transfer_edge c' he hi (-1) h₂)
    rw [products_zero,← Nat.add_assoc]
    exact hm.2.mono_left (cores_le he hd hε.2)
  | step i w I hi hb d ht =>
    obtain ⟨ε,hε,hP⟩ := ((TestPath.small_parameters (half_pos hd.1)).and (hg.follow_weight hi hb h hW)).exists
    have he : ε ∈ Ioc (0:ℝ) 1 := ⟨hε.1,by linarith [hε.2,hd.2]⟩
    have hm := (ht.normalized h hW hP).2
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega,products_next W μ hi,mul_assoc]
    refine (hm.mono_left ((T.core_sector _ _ hd).trans (sector_in_core hi))).congr' ?_
    filter_upwards [T.here _ _] with x hx
    obtain ⟨hz,hb⟩ := ((T.D x.1).core_iff hd).mp hx.1
    have hB : T.blend i ε x = 1 :=
      ((T.D x.1).blend_one he hz ((T.back _ _).trans_le hx.2) (by linarith [hε.2,hd.1])).eq_of_nhds
    simp only [Pi.mul_apply,T.patch_inner hB]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.MovingRoute
section -- module Hilbert16.Flags.RouteFlank
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {Y : Type} [Zero Y] {R : β → TestPath.Bands Y} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ)
variable {T W} {s : ℝ}
theorem Cut.lower (h : T.Cut W R i w t I) (hs : s ∈ I) (hle : s ≤ t) : T.Cut W R i w s I :=
  ⟨hs,fun k b hb hu => h.pick k b hb (hu.trans hle),h.next,
    fun hi b hb hu => h.earlier hi b hb (hu.trans_le hle),
    fun hi b hb hu => h.zero hi b hb (hu.trans_le hle)⟩
variable [m.NeBot]
  (hg : T.Passable R i k w G) (hb : T.Cut W R i w t I) (h : T.Selections W R) (hW : T.Weights W)
include hg hb h hW
theorem Passable.flank_damped (hi : i ≠ 0) (hs : s ∈ I) (ht : s < t) :
    Decays (T.flank i (k+3*I.card+3)) (T.V i) (child R w s) := by
  obtain ⟨ε,he,hp⟩ := ((TestPath.small_parameters one_pos).and
    (hg.follow_weight hi (hb.lower hs ht.le) h hW)).exists
  have hf := hp.ray_flat h hW (hb.earlier hi _ hs ht)
  obtain ⟨a,ha,C,hc⟩ := hp.regular.decays hi hf
  let j := k+3*I.card+3
  have hv := (T.flank_le i j).trans (T.sectors j i)
  refine ⟨a,ha,C,?_⟩
  filter_upwards [hc.filter_mono hv,T.flank_patch i j he (F := child R w s) (G := weight (W i) s * G)] with x hx he
  rwa [he] at hx
omit hb
variable {μ : Fin (n+1) → ℝ} {c c' : ℂ}
theorem Route.flank_child (hl : T.Route W R μ c c' i w d) (hi : i ≠ 0) :
    Tendsto (products W μ (prev i) * child R w (μ i)) (T.flank i (k+d)) (𝓝 c) := by
  cases hl with
  | terminal => exact (hi rfl).elim
  | step i w I hi hb d ht =>
    obtain ⟨ε,he,hP⟩ := ((TestPath.small_parameters one_pos).and (hg.follow_weight hi hb h hW)).exists
    have hm := (ht.normalized h hW hP).2
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega]
    refine (hm.mono_left ((T.flank_le i _).trans ((T.sectors _ i).trans (sector_in_core hi)))).congr' ?_
    exact EventuallyEq.mul .rfl (T.flank_patch _ _ he)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.RouteFlank
section -- module Hilbert16.Flags.TreeTravel
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}
public def Similar := ∀ i,(T.collars i 0).Comparable (W i)
public def Travel : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | q+1,D,h => T.NearRow (top h) (D.root ∘ X (q+1)) ∧
    (∀ t, Travel (D.next t) ((Nat.le_succ _).trans h)) ∧
    ∀ d,Expansion.Estimate (T.narrow (top h) 0) (fun x => (W (top h) x).re)
      (Collars.errorAt (W (top h)) (D.root ∘ X (q+1)) (fun t => (D.next t).root ∘ X q) (D.support.cut d)) d
public def journey (J : Set Y) (D : Tree n Y q) (x : β) : TestPath.Bands (J → ℂ) where
  band w z := D.rows w (X (q-w.length) (x,z))
  array w y := D.marked w y
public structure Reads (R : β → TestPath.Bands (J → ℂ)) (w : List ℝ) (D : Tree n Y q) : Prop where
  valid : ∀ x u, (R x).admissible (w++u)
  rows : ∀ u, raw R (w++u) = D.rows u ∘ X (q-u.length)
  array : ∀ x u y, (R x).array (w++u) y = D.marked u y
theorem reads_journey (J : Set Y) (D : Tree n Y q) : Reads X (journey X J D) [] D :=
  ⟨fun _ _ => trivial,fun _ => rfl,fun _ _ _ => rfl⟩
variable {T W X}
theorem Reads.root (h : Reads X R w D) : raw R w = D.root ∘ X q := by
  simpa only [List.append_nil,List.length_nil,Nat.sub_zero,Tree.rows] using h.rows []
theorem Reads.next (h : Reads X R w (.step V S H)) (t : ℝ) : Reads X R (w++[t]) (H t) := by
  refine ⟨fun x u => ?_, fun u => ?_,fun x u y => ?_⟩
  · rw [List.append_assoc]; exact h.valid x (t::u)
  · rw [List.append_assoc]
    have he := h.rows (t::u)
    rw [List.length_cons,Nat.succ_sub_succ_eq_sub] at he
    exact he
  rw [List.append_assoc]; exact h.array x (t::u) y
theorem Reads.child (h : Reads X R w (.step V S H)) (t) :
    Moving.child R w t = (H t).root ∘ X q := (h.next t).root
theorem Reads.zero (h : Reads X R w D) (hz : D.Null J) : ZeroAt (m:=m) R w :=
  .of_forall fun x u => funext fun y => (h.array x u y).trans (Tree.marked_eq_zero.mpr (hz _ _ y.2))
theorem Similar.later (h : T.Similar W) (i k) : (T.collars i k).Comparable (W i) :=
  fun b => (h i b).mono fun _ ⟨C,hC⟩ => ⟨C,hC.filter_mono (T.later (Nat.zero_le k))⟩
theorem Travel.incoming [m.NeBot] (hd : T.Travel W X D ((Nat.le_succ q).trans hq))
    (hi : top hq ≠ 0) : T.Patchable (top hq) (D.root ∘ X q) := by
  cases q with
  | zero => exact (hi rfl).elim
  | succ q => exact NearRow.patchable hd.1 hi
theorem Travel.delay {b : q ≤ n+1} (h : T.Travel W X D b) (d : ℕ) :
    (T.delay d).Travel W X D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨h.1.delay d,fun t => ih (h.2.1 t),fun r => ?_⟩
    rw [T.narrow_delay]
    obtain ⟨C,hC⟩ := h.2.2 r
    exact ⟨C,hC.filter_mono (T.narrow_later _ (Nat.zero_le _))⟩
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.TreeTravel
section -- module Hilbert16.Flags.TravelEnd
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
public structure Endpoints (K : Set Y) : Prop where
  compact : IsCompact K
  mem : ∀ᶠ x in T.points 0 (T.zone 0),(X 0 x).2 ∈ K
variable {T W X}
lemma Reads.locate {b : ℕ} {h : q ≤ n+1} (hm : Reads X R w D) (hl : D.Legal J) (hf : T.Travel W X D h)
    (u : List ℝ) (hu : u.length+b=q) :
    ∃ (d : Tree n Y b) (hh : b ≤ n+1), Reads X R (w++u) d ∧ d.Legal J ∧ T.Travel W X d hh := by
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
lemma Reads.bounded {D : Tree n Y 0} (hm : Reads X R w D) (hl : D.Legal J) (hk : K ⊆ J)
    (ho : T.Endpoints X K) : ∀ᶠ ε in 𝓝[>] 0, ∃ C, ∀ᶠ x in T.points 0 (T.collar 0 ε),
      ‖raw R w x‖ ≤ Real.exp C := by
  cases D with
  | pair F =>
    have h (σ) : ContinuousOn (fun y => ‖F σ y‖) K := fun y hy => (hl σ y (hk hy)).continuousAt.norm.continuousWithinAt
    choose c hc using fun σ => (ho.compact.image_of_continuousOn (h σ)).bddAbove
    let C := max (c false) (c true)
    have hC (σ) (y : Y) (hy : y ∈ K) : ‖F σ y‖ ≤ C :=
      (hc σ (mem_image_of_mem _ hy)).trans (by cases σ <;> simp [C])
    rw [hm.root]
    filter_upwards [tiny] with ε he
    refine ⟨C,?_⟩
    filter_upwards [ho.mem.filter_mono (T.collar_zone 0 0 he)] with x hx
    exact (hC _ _ hx).trans (by linarith [Real.add_one_le_exp C])
omit [NormedSpace ℂ Y] in
lemma Reads.terminal_zero {D : Tree n Y 0} (hm : Reads X R w D) (hk : K ⊆ J) (ho : T.Endpoints X K)
    (hz : ∀ y ∈ J, ∀ σ,D.sideArray σ [] y = 0) : ∀ᶠ ε in 𝓝[>] 0,
      (fun _ => (0:ℂ)) =ᶠ[T.points 0 (T.collar 0 ε)] raw R w := by
  cases D
  rw [hm.root]
  filter_upwards [tiny] with ε he
  filter_upwards [ho.mem.filter_mono (T.collar_zone 0 0 he)] with x hx
  exact (hz _ (hk hx) _).symm
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.TravelEnd
section -- module Hilbert16.Flags.TravelCut
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}
variable {T W X}
variable (hm : Reads X R w (.step V S H))
theorem Reads.error (hm : Reads X R w (.step V S H)) (ho : ∀ t ∉ S.set,H t = 0) (t : ℝ) :
    Collars.errorAt (W i) (raw R w) (Moving.child R w) (Tree.budget S t) =
      Collars.errorAt (W i) (V ∘ X (q+1)) (fun s => (H s).root ∘ X q) (S.cut (t+1)) := by
  unfold Collars.errorAt
  simp only [hm.root,Tree.root,hm.child]
  congr 1
  symm
  refine Finset.sum_subset (Finset.subset_insert _ _) fun u hu hn => ?_
  have hu : u = t := (Finset.mem_insert.mp hu).resolve_right hn
  subst u
  have he : t ∉ S.set := fun hh => hn (Support.mem_cut.mpr ⟨hh,(lt_add_one _).le⟩)
  rw [ho t he]
  change weight (W i) (-t) * ((0 : Tree n Y q).root ∘ X q) = 0
  ext; simp
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [m.NeBot]
  (hl : Tree.Legal J (.step V S H)) (hf : T.Travel W X (.step V S H) hq)
  (hk : K ⊆ J) (ho : T.Endpoints X K)
include hm hl hf hk ho
theorem Reads.growth (s : ℝ) (k : ℕ) :
    ∀ᶠ ε in 𝓝[>] 0,Subexponential (T.points k (T.collar (top hq) ε)) (T.V (top hq)) (Moving.child R w s) := by
  by_cases hi : top hq = 0
  · have ht : q = 0 := congrArg Fin.val hi
    subst q
    filter_upwards [(hm.next s).bounded (hl.2 s) hk ho] with ε hh c hc
    obtain ⟨C,hC⟩ := hh
    refine ⟨C,?_⟩
    filter_upwards [hC.filter_mono (T.later (Nat.zero_le k)),T.collar_size 0 k ε] with x hx hv
    change ‖_‖ ≤ Real.exp (C - -c * T.V 0 x)
    exact hx.trans (Real.exp_le_exp.mpr (by linarith [mul_nonneg hc.le hv.1]))
  rw [hm.child s]
  exact (Travel.incoming (hf.2.1 s) hi).growth k
theorem Reads.cut (hs : T.Similar W) (hz : ∀ s < t, (H s).Null J) :
    T.Cut W R (top hq) w t (Tree.budget S t) := by
  refine ⟨Finset.mem_insert_self _ _,?_,?_,?_,?_⟩
  · intro k
    refine (hs.later _ k).picks ?_ (fun b _ => hm.growth hl hf hk ho b k) (lt_add_one t)
    rw [hm.error hl.1 t]
    obtain ⟨C,hC⟩ := hf.2.2 (t+1)
    filter_upwards [hC] with ε he
    exact ⟨C,T.later (Nat.zero_le k) he⟩
  · intro hi s _
    rw [hm.child]
    exact ⟨Eventually.of_forall fun x => hm.valid x [s],Travel.incoming (hf.2.1 s) hi⟩
  · exact fun _ s _ ht => (hm.next s).zero (hz _ ht)
  intro hi s _ ht
  have hu : q = 0 := congrArg Fin.val hi
  subst q
  exact (hm.next s).terminal_zero hk ho (hz _ ht [])
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.TravelCut
section -- module Hilbert16.Flags.JourneyRay
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.TestPath
open Expansion Gluing Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  {D : L.TestPath a b A B U p drift} {i : Fin (n+1)} {ε : ℝ}
  {Y : Type} {J K : Set Y} {R : Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
variable (D) (k : ℕ) (W : Fin (n+1) → ℂ → ℂ) (X : ℕ → ℂ → Point n Y)
variable {q : ℕ} {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}
theorem picks_delayed (hc : (((D.moving.delay k)).collars i 0).Picks (fun x => W i x.2)
    (Moving.raw (fun _ => R) w) (Moving.child (fun _ => R) w) I t) :
    (D.collarData i).collars.Picks (W i) (R.band w) (R.child w) I t := by
  intro s hs hst h
  have he := hc s hs hst fun u hu hus => by
    obtain ⟨c,hc,he⟩ := h u hu hus
    refine ⟨c,hc,?_⟩
    filter_upwards [he] with ε he
    obtain ⟨C,hC⟩ := he
    exact ⟨C,(D.moving_lift hC).filter_mono (D.moving.delay_le _ _ _)⟩
  filter_upwards [he] with ε he
  obtain ⟨c,hc,C,hC⟩ := he
  obtain ⟨u,hu⟩ := (((D.moving.delay k)).fixed hC).exists
  exact ⟨c,hc,C,hu⟩
public def journey (J : Set Y) (F : Tree n Y q) : Bands (J → ℂ) where
  band w z := F.rows w (X (q-w.length) z)
  array w y := F.marked w y
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
theorem arrive (hm : Moving.Reads (β:=ℝ) ((fun j => X j ∘ Prod.snd)) (fun _ => R) w (.step V S H))
    (hl : Tree.Legal J (.step V S H)) (hf : ((D.moving.delay k)).Travel ((fun i => W i ∘ Prod.snd)) ((fun j => X j ∘ Prod.snd)) (.step V S H) hq)
    (hk : K ⊆ J) (ho : ((D.moving.delay k)).Endpoints ((fun j => X j ∘ Prod.snd)) K) (s : ℝ) : D.Incoming R (top hq) w s := by
  refine ⟨fun hi => ?_,fun hi => ?_,fun hi hz => ?_⟩
  · have ht := Moving.Travel.incoming (hf.2.1 s) hi
    rw [Tree.next,← hm.child] at ht
    exact ⟨hm.valid 0 [s],D.patchable_delayed k ht⟩
  · have hu : q = 0 := congrArg Fin.val hi
    subst q
    filter_upwards [(hm.next s).bounded (hl.2 s) hk ho] with ε he
    obtain ⟨C,hC⟩ := he
    obtain ⟨u,hu⟩ := (((D.moving.delay k)).fixed hC).exists
    exact ⟨C,hu⟩
  have hu : q = 0 := congrArg Fin.val hi
  subst q
  have ht : ∀ y ∈ J, ∀ σ,(H s).sideArray σ [] y = 0 := by
    intro y hy
    have he := hm.array 0 [s] ⟨y,hy⟩
    rw [hz] at he
    exact Tree.marked_eq_zero.mp he.symm
  filter_upwards [(hm.next s).terminal_zero hk ho ht] with ε he
  obtain ⟨u,hu⟩ := (((D.moving.delay k)).fixed he).exists
  exact hu
theorem selections_delayed {F : Tree n Y (n+1)} (hl : F.Legal J)
    (hf : ((D.moving.delay k)).Travel ((fun i => W i ∘ Prod.snd)) ((fun j => X j ∘ Prod.snd)) F le_rfl) (hk : K ⊆ J) (ho : ((D.moving.delay k)).Endpoints ((fun j => X j ∘ Prod.snd)) K) (hs : ((D.moving.delay k)).Similar ((fun i => W i ∘ Prod.snd))) :
    D.Selections W (journey X J F) := by
  have hm : Moving.Reads (β:=ℝ) ((fun j => X j ∘ Prod.snd)) (fun _ => journey X J F) [] F := Moving.reads_journey _ _ _
  intro i w hw _ hz t _
  obtain ⟨Q,hq,hm,hl,hf⟩ := hm.locate hl hf w (b:=i.val+1) (by omega)
  have hh : Q.Null J := by
    intro u y hy
    have he := hm.array 0 u ⟨y,hy⟩
    rw [List.nil_append,hz u] at he
    exact Tree.marked_eq_zero.mp he.symm
  cases Q with
  | step V S H =>
    have hcut := hm.cut hl hf hk ho hs (fun s (_ : s < t) => Tree.null_step.mp hh s)
    refine ⟨t,Tree.budget S t,le_rfl,hcut.mem,D.picks_delayed k W (hcut.pick 0),?_⟩
    exact fun s _ _ => D.arrive k W X hm hl hf hk ho s
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Flags.JourneyRay
section -- module Hilbert16.Flags.TravelRoute
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}
variable {T W X} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [m.NeBot]
omit [NormedSpace ℂ Y] in
theorem sides_of_travel {y : Y} {g : Bool → Y → ℂ}
    (he : ∀ᶠ x in T.points 0 (T.zone 0),(X 0 x).1 0 = T.Z 0 x)
    (ht : Tendsto (fun x => (X 0 x).2) (T.points 0 (T.zone 0)) (𝓝 y))
    (hg : ∀ σ,ContinuousAt (g σ) y) (σ : Bool) :
    T.Lateral ((Tree.pair g).root ∘ X 0) (if σ then 1 else -1) (g σ y) := by
  have hh := T.lateral_pair σ ht (hg σ)
  filter_upwards [hh,tiny] with ε hh hε
  refine hh.congr' ?_
  filter_upwards [he.filter_mono (inf_le_left.trans (T.collar_zone 0 0 hε))] with x hx
  change g (decide (0 ≤ (T.Z 0 x).im)) (X 0 x).2 = g (decide (0 ≤ ((X 0 x).1 0).im)) (X 0 x).2
  rw [hx]
theorem Reads.route {D : Tree n Y (q+1)} {v : Exponent (q+1)} {g : Bool → Y → ℂ} {d : ℕ}
    {μ : Fin (n+1) → ℝ} {y : Y}
    (hm : Reads X R w D) (hl : D.Legal J) (hf : T.Travel W X D hq)
    (hk : K ⊆ J) (ho : T.Endpoints X K) (hc : T.Similar W)
    (hg : ∀ σ : Bool,T.Lateral ((Tree.pair g).root ∘ X 0) (if σ then 1 else -1) (g σ y)) (hv : Tree.Lead J D v g d)
    (hμ : ∀ u, μ (down hq u) = ofLex v u) :
    T.Route W R μ (g true y) (g false y) (top hq) w d := by
  induction q generalizing w d with
  | zero =>
    cases hv with
    | @step q V H S s v F e hz hv =>
      obtain ⟨he,rfl⟩ := lead_pair hv
      have hs : μ 0 = s := hμ 0
      have hb := hm.cut hl hf hk ho hc hz
      have hu (σ : Bool) : T.Lateral (Moving.child R w s) (if σ then 1 else -1) (g σ y) := by
        rw [hm.child,he]
        exact hg σ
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
      have hb := hm.cut hl hf hk ho hc hz
      subst s
      exact .step _ _ _ hi hb _ ha
theorem Travel.route {D : Tree n Y (n+1)} {v : Exponent (n+1)} {g : Bool → Y → ℂ} {d : ℕ} {y : Y}
    (hf : T.Travel W X D le_rfl) (hl : D.Legal J) (hk : K ⊆ J) (ho : T.Endpoints X K)
    (hc : T.Similar W) (hg : ∀ σ : Bool,T.Lateral ((Tree.pair g).root ∘ X 0) (if σ then 1 else -1) (g σ y))
    (hv : Tree.Lead J D v g d) :
    T.Route W (journey X J D) (coefficients v) (g true y) (g false y) (Fin.last n) [] d := by
  refine (reads_journey X J D).route hl hf hk ho hc hg hv ?_
  intro u
  change ofLex v (u.rev.rev) = _
  rw [Fin.rev_rev]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.TravelRoute
section -- module Hilbert16.Flags.TerminalProbe
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {F G : β × ℂ → ℂ} {ε δ : ℝ}
  {Y : Type} [Zero Y] {R : β → TestPath.Bands Y} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ)
variable (F G)
public structure TerminalProbe : Prop where
  offset : T.Regular 0 0 (T.zone 0) F
  factor : T.Regular 0 0 (T.zone 0) G
  slow : Subexponential (T.points 0 (T.zone 0)) (T.re 0) G
variable {T W F G} [m.NeBot] {c c' : ℂ} {a b : β × ℂ → ℂ}
theorem TerminalProbe.subexp (h : T.TerminalProbe F G) (k : ℕ) :
    ∀ᶠ ε in 𝓝[>] 0,Subexponential (T.points k (T.collar 0 ε)) (T.V 0) G := by
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)] with ε he t ht
  obtain ⟨C,hC⟩ := h.slow t ht
  refine ⟨C,?_⟩
  filter_upwards [hC.filter_mono ((T.collar_zone 0 k (TestPath.full he)).trans (T.later (Nat.zero_le k))),
    T.collar_size 0 k ε] with x hx hv
  have hu : T.re 0 x ≤ T.V 0 x := hv.2.2.trans (mul_le_of_le_one_left hv.1 (by linarith [he.2]))
  exact hx.trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hu ht.le]))
theorem TerminalProbe.boundary (h : T.TerminalProbe F G)
    (ha : ∀ ε ∈ Ioc (0:ℝ) 1,T.Regular 0 k (T.core 0 ε) a)
    (he : ∀ᶠ ε in 𝓝[>] 0, Decays (T.points k (T.collar 0 ε)) (T.V 0) (a-b))
    (hl : T.Lateral ((b+F)*G) 1 c) (hr : T.Lateral ((b+F)*G) (-1) c') :
    c=c' ∧ Tendsto ((a+F)*G) (T.points (k+1) (T.core 0 1)) (𝓝 c) := by
  obtain ⟨ε,hε,hd,hv,hl,hr⟩ := (tiny.and (he.and ((h.subexp k).and (hl.and hr)))).exists
  have hh := hd.mul_subexponential hv
  rw [show (a-b)*G=(a+F)*G-(b+F)*G by ring] at hh
  have ho := (T.core_zone 0 k hε).trans (T.later (Nat.zero_le k))
  have hn := ((T.re_large 0 0).eventually_ge_atTop 0).filter_mono ho
  have hm := ((ha ε hε).add (h.offset.restrict ho) hn).mul (h.factor.restrict ho)
  obtain ⟨hs,hu⟩ := hm.estimate.limit hε (T.transfer_edge c hε hh 1 hl) (T.transfer_edge c' hε hh (-1) hr)
  exact ⟨hs,hu.mono_left (T.cores 0 _ hε)⟩
omit [m.NeBot] in
theorem TerminalProbe.scale
    (hh : ∀ᶠ x in T.points 0 (T.zone 0), AnalyticAt ℂ (sectionAt x.1 (T.Z 0)) x.2)
    (h : T.Regular 0 0 (T.zone 0) F) : T.TerminalProbe F (T.Z 0) := by
  have ht : Subexponential (T.points 0 (T.zone 0)) (T.re 0) (T.Z 0) := by
    intro a ha
    refine ⟨0,?_⟩
    filter_upwards [T.log_small 0 0 ha] with x hx
    change ‖Complex.exp (T.logScale 0 x)‖ ≤ _
    rw [Complex.norm_exp,Real.exp_le_exp]
    linarith
  exact ⟨h,.of_hol hh (.subexponential ht),ht⟩
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.TerminalProbe
section -- module Hilbert16.Flags.PrimaryProbe
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}
lemma primary_phase (x : β × ℂ) : T.Z 0 x = Complex.exp (L.slow 0 (T.a x.1) * Complex.exp x.2) := by
  change Complex.exp (L.path _ _ _ _) = _
  rw [L.path_rule,rule,if_neg L.zero_free,if_pos rfl]
lemma primary_hol (x : β × ℂ) : AnalyticAt ℂ (sectionAt x.1 (T.Z 0)) x.2 := by
  have he : sectionAt x.1 (T.Z 0) = (fun z => Complex.exp (L.slow 0 (T.a x.1) * Complex.exp z)) :=
    funext fun z => T.primary_phase (x.1,z)
  rw [he]
  exact (analyticAt_const.mul analyticAt_id.cexp).cexp
lemma primary_ne (x : β × ℂ) : T.Z 0 x ≠ 0 := Complex.exp_ne_zero _
lemma primary_inv : Tendsto (fun x => (T.Z 0 x)⁻¹) (T.points 0 (T.zone 0)) (𝓝 0) := by
  have hv : Tendsto (fun x => ‖T.Z 0 x‖) (T.points 0 (T.zone 0)) atTop :=
    tendsto_atTop_mono (fun _ => (le_abs_self _).trans (Complex.abs_re_le_norm _)) (T.re_large 0 0)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Function.comp_def,norm_inv] using tendsto_inv_atTop_zero.comp hv
theorem primary_pow (F : β × ℂ → ℂ) (hF : T.Regular 0 0 (T.zone 0) F) (k : ℕ) :
    T.TerminalProbe F (T.Z 0 ^ k) := by
  have hh : Subexponential (T.points 0 (T.zone 0)) (T.re 0) (T.Z 0 ^ k) := by
    intro c hc
    have he : 0 < c/((k:ℝ)+1) := by positivity
    refine ⟨0,?_⟩
    filter_upwards [T.log_small 0 0 he,(T.re_large 0 0).eventually_ge_atTop 0] with x hx hv
    change ‖Complex.exp (T.logScale 0 x)^k‖ ≤ _
    rw [norm_pow,Complex.norm_exp,← Real.exp_nat_mul,Real.exp_le_exp]
    have hd : (k:ℝ)*(c/((k:ℝ)+1)) ≤ c := by rw [← mul_div_assoc,div_le_iff₀ (by positivity)];linarith
    linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) k),mul_le_mul_of_nonneg_right hd hv]
  exact ⟨hF,.of_hol (.of_forall fun x => (T.primary_hol x).pow k) (.subexponential hh),hh⟩
variable {T}
lemma regular_germ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : Y → ℂ} {y : Y}
    {u : β × ℂ → Y} (hu : Tendsto u (T.points 0 (T.zone 0)) (𝓝 y))
    (he : ∀ᶠ x in T.points 0 (T.zone 0),AnalyticAt ℂ (fun z => u (x.1,z)) x.2)
    (hf : AnalyticAt ℂ f y) : T.Regular 0 0 (T.zone 0) (f ∘ u) := by
  refine .of_hol ?_ (.bounded ((hf.continuousAt.tendsto.comp hu).norm.eventually_le_const (lt_add_one _)))
  filter_upwards [he,hu.eventually hf.eventually_analyticAt] with x hx hf
  exact hf.comp_of_eq hx rfl
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.PrimaryProbe
section -- module Hilbert16.Flags.TravelProbe
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}
variable {T W X} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [m.NeBot]
    {f₀ g₀ : β × ℂ → ℂ} {μ : Fin (n+1) → ℝ} {c : Bool → ℂ}
theorem Reads.test {D : Tree n Y (q+1)} {v : Exponent (q+1)} {g : Bool → Y → ℂ}
    (hm : Reads X R w D) (hl : D.Legal J) (hf : T.Travel W X D hq)
    (hk : K ⊆ J) (ho : T.Endpoints X K) (hc : T.Similar W) (hw : T.Weights W) (hr : T.Selections W R)
    (hp : T.TerminalProbe f₀ g₀)
    (hg : ∀ σ : Bool,T.Lateral (((Tree.pair g).root ∘ X 0+f₀)*g₀) (if σ then 1 else -1) (c σ))
    (hv : Tree.Lead J D v g d) (hμ : ∀ u, μ (down hq u) = ofLex v u)
    (hy : T.Passable R (top hq) k w G) :
    c true = c false ∧
      Tendsto ((products W μ (top hq) * G + f₀) * g₀) (T.points (k+d) (T.core (top hq) 1)) (𝓝 (c true)) := by
  induction q generalizing w d k G with
  | zero =>
    cases hv with
    | @step q V H S s v F e hz hv =>
      obtain ⟨he,rfl⟩ := lead_pair hv
      have hs : μ 0 = s := hμ 0
      have hb := hm.cut hl hf hk ho hc hz
      have hu (σ : Bool) : T.Lateral ((Moving.child R w s+f₀)*g₀) (if σ then 1 else -1) (c σ) := by
        rw [hm.child,he]
        exact hg σ
      let a := k+3*(Tree.budget S s).card
      have hh := hy.later (show k ≤ a by unfold a; omega)
      have hi := hh.weight_pass (hy.isolate_weight hb hr hw)
      have ht := hp.boundary (fun ε hε => hh.withWeight hw hε s) hi (hu true) (hu false)
      change c true = c false ∧ Tendsto ((products W μ 0 * G + f₀) * g₀) _ _
      rw [products_zero,hs,show k+(3*(Tree.budget S s).card+1+0) = a+1 by unfold a;omega]
      exact ht
  | succ q ih =>
    cases hv with
    | @step j V H S s v F e hz hv =>
      have hi : top hq ≠ 0 := by intro h; have h := congrArg Fin.val h; change q+1=0 at h; omega
      have hs : μ (top hq) = s := by simpa [down_zero,Exponent.cons] using hμ 0
      have hu : ∀ u : Fin (q+1), μ (down ((Nat.le_succ _).trans hq) u) = ofLex v u := by
        intro u
        simpa [down_succ,Exponent.cons] using hμ u.succ
      have hb := hm.cut hl hf hk ho hc hz
      obtain ⟨ε,hε,hg'⟩ := ((TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)).and
        (hy.follow_weight hi hb hr hw)).exists
      obtain ⟨h₁,h₂⟩ := ih (hm.next s) (hl.2 s) (hf.2.1 s) hv hu hg'
      rw [show k+(3*(Tree.budget S s).card+1+e)=k+3*(Tree.budget S s).card+1+e by omega,
        products_next W μ hi,hs,mul_assoc]
      refine ⟨h₁,(h₂.mono_left (T.inner hi _)).congr' ?_⟩
      filter_upwards [T.here _ _] with x hx
      have he : T.blend (top hq) ε x = 1 :=
        ((T.D x.1).blend_unit hε ((T.back _ _).trans_le hx.2) hx.1).eq_of_nhds
      simp only [Pi.mul_apply,Pi.add_apply,T.patch_inner he]
      rfl
theorem Travel.test {D : Tree n Y (n+1)} {v : Exponent (n+1)} {g : Bool → Y → ℂ}
    (hf : T.Travel W X D le_rfl) (hl : D.Legal J)
    (hk : K ⊆ J) (ho : T.Endpoints X K) (hc : T.Similar W) (hw : T.Weights W)
    (hr : T.Selections W (journey X J D)) (hp : T.TerminalProbe f₀ g₀)
    (hg : ∀ σ : Bool,T.Lateral (((Tree.pair g).root ∘ X 0+f₀)*g₀) (if σ then 1 else -1) (c σ))
    (hv : Tree.Lead J D v g d) :
    c true = c false ∧
      Tendsto ((products W (coefficients v) (Fin.last n) * (D.root ∘ X (n+1)) + f₀) * g₀)
        (T.points d (T.core (Fin.last n) 1)) (𝓝 (c true)) := by
  have hh := reads_journey X J D
  have hb : T.Passable (journey X J D) (Fin.last n) 0 [] (D.root ∘ X (n+1)) :=
    ⟨by simp,.of_forall fun _ => trivial,hf.1.whole,.of_forall fun _ _ _ _ => congrFun hh.root.symm _⟩
  have hμ (u) : coefficients v (down le_rfl u) = ofLex v u := by
    change ofLex v (u.rev.rev) = _
    rw [Fin.rev_rev]
  have ht := hh.test hl hf hk ho hc hw hr hp hg hv hμ hb
  rw [Nat.zero_add] at ht
  exact ht
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.TravelProbe
section -- module Hilbert16.Flags.TravelRing
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}
variable {T W X} [m.NeBot]
theorem Similar.narrow_large (hs : T.Similar W) (i k) : Tendsto (fun x => (W i x).re) (T.narrow i k) atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  change ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in T.points k (T.collar i ε),b ≤ (W i x).re
  filter_upwards [hs.later i k 1,tiny] with ε ht he
  obtain ⟨C,hC⟩ := ht
  have hz := (T.re_large i k).mono_left (T.collar_zone i k he)
  filter_upwards [hC,hz.eventually_ge_atTop (b+C)] with x hx hz
  rw [norm_weight,Real.exp_le_exp,Pi.sub_apply,Complex.sub_re,one_mul,zero_mul,sub_zero] at hx
  change (T.Z i x).re - (W i x).re ≤ C at hx
  change b+C ≤ (T.Z i x).re at hz
  linarith
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {E : Tree n Y q} {h : q ≤ n+1}
theorem Travel.sum {I : Type} (s : Finset I) {D : I → Tree n Y q}
    (hl : ∀ i ∈ s, (D i).Legal J) (hf : ∀ i ∈ s, T.Travel W X (D i) h) :
    T.Travel W X (Tree.sum s D) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,fun t => ih (fun i hi => (hl i hi).unroll.2 t) (fun i hi => (hf i hi).2.1 t),?_⟩
    · rw [Tree.sum_at]
      exact NearRow.sum fun i hi => (hf i hi).1
    exact Tree.Crossing.sum _ hl (fun i hi => (hf i hi).2.2)
theorem Travel.product (hs : T.Similar W) (hd : T.Travel W X D h) (he : T.Travel W X E h) (hv : D.Legal J) (hw : E.Legal J) :
    T.Travel W X (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨hd.1.mul he.1,fun t => ?_,Tree.Crossing.product hd.2.2 he.2.2 ((hs.narrow_large (top h) 0).eventually_ge_atTop 0)⟩
    exact sum _ (fun u _ => (hv.unroll.2 _).product (hw.unroll.2 _))
      (fun u _ => ih (hd.2.1 _) (he.2.1 _) (hv.unroll.2 _) (hw.unroll.2 _))
theorem Travel.plus (hd : T.Travel W X D h) (he : T.Travel W X E h) (hv : D.Legal J) (hw : E.Legal J) :
    T.Travel W X (D.plus E) h := by
  unfold Tree.plus
  apply sum (J := J) <;> intro t _ <;> cases t <;> assumption
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.TravelRing
section -- module Hilbert16.Flags.Traversal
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
public structure Traversal (J : Set Y) (D : Tree n Y (n+1)) : Prop where
  legal : D.Legal J
  travel : T.Travel W X D le_rfl
  ends : ∃ K ⊆ J, T.Endpoints X K
  similar : T.Similar W
  weights : T.Weights W
  selections : T.Selections W (journey X J D)
  side : ∀ᶠ x in T.points 0 (T.zone 0),(X 0 x).1 0 = T.Z 0 x
public def surveyed (D : Tree n Y (n+1)) (u : Exponent (n+1)) :=
  products W (coefficients u) (Fin.last n) * (D.root ∘ X (n+1))
variable {T W X} [m.NeBot]
    (h : T.Traversal W X J D) (hv : Tree.Lead J D u g d)
include h hv
theorem Traversal.compare (hp : T.TerminalProbe F G)
    (hg : ∀ σ,Tendsto (fun x => (g σ (X 0 x).2 + F x)*G x) (T.points 0 (T.zone 0)) (𝓝 (c σ))) :
    c true = c false ∧ Tendsto ((surveyed W X D u+F)*G) (T.points d (T.core (Fin.last n) 1)) (𝓝 (c true)) := by
  obtain ⟨K,hK,ho⟩ := h.ends
  refine h.travel.test h.legal hK ho h.similar h.weights h.selections hp ?_ hv
  intro σ
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/2),tiny] with ε he hε
  have hu : T.half 0 (T.collar 0 ε) 0 (if σ then 1 else -1) ≤ T.points 0 (T.zone 0) :=
    inf_le_left.trans (T.collar_zone 0 0 hε)
  refine ((hg σ).mono_left hu).congr' ?_
  filter_upwards [h.side.filter_mono hu,T.terminal_sign (ord:=fun x => (X 0 x).2) σ he] with x hx hs
  change decide (0 ≤ (T.Z 0 x).im) = σ at hs
  change _ = (g (decide (0 ≤ ((X 0 x).1 0).im)) (X 0 x).2+F x)*G x
  rw [hx,hs]
theorem Traversal.precision (hh : T.Regular 0 0 (T.zone 0) (-F))
    (he : ∀ σ,∀ᶠ x in T.points 0 (T.zone 0),g σ (X 0 x).2 = F x) (k : ℕ) :
    Tendsto ((surveyed W X D u - F)*T.Z 0 ^ k) (T.points d (T.core (Fin.last n) 1)) (𝓝 0) := by
  rw [sub_eq_add_neg]
  refine (h.compare hv (T.primary_pow _ hh k) (c:=fun _ => 0) (fun σ => tendsto_const_nhds.congr' ?_)).2
  filter_upwards [he σ] with x hx
  simp [hx]
theorem Traversal.accurate (hh : T.Regular 0 0 (T.zone 0) (-F))
    (he : ∀ σ,∀ᶠ x in T.points 0 (T.zone 0),g σ (X 0 x).2 = F x)
    {z : β → ℝ} (hz : ∀ᶠ x in m,T.stage d x ≤ z x) :
    ∀ᶠ x in m, ‖surveyed W X D u (x,z x) - F (x,z x)‖ ≤ ‖T.Z 0 (x,z x)‖⁻¹ := by
  have ht := T.ray_half d (Fin.last n) 1 ⟨one_pos,le_rfl⟩ z hz
  have hc := (h.precision hv hh he 1).comp (ht.mono_right inf_le_left)
  filter_upwards [hc.norm.eventually_le_const (show ‖(0:ℂ)‖ < 1 by simp)] with x hx
  rw [← one_div,le_div_iff₀ (norm_pos_iff.mpr (T.primary_ne _))]
  simpa only [comp_apply,pow_one,Pi.mul_apply,Pi.sub_apply,norm_mul] using hx
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Traversal
section -- module Hilbert16.Flags.SidePhase
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}
public def SidePhase := ∀ i,Expansion.Bounded (T.flank i 0) (T.Z i-W i)
lemma narrow_flank [m.NeBot] (i k) : T.narrow i k ≤ T.flank i k := by
  rintro s ⟨δ,hd,hs⟩
  change ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in T.points k (T.collar i ε),x ∈ s
  filter_upwards [TestPath.small_parameters (half_pos hd),tiny] with ε he hh
  filter_upwards [T.here _ _,hs.filter_mono (T.collar_zone i k hh)] with x hx hs
  exact hs (hx.1.2.2.2.trans_lt (by linarith [he.2]))
variable {T W}
lemma SidePhase.delay (h : T.SidePhase W) (k : ℕ) : (T.delay k).SidePhase W := by
  intro i
  rw [T.delay_flank,add_zero]
  obtain ⟨C,hC⟩ := h i
  exact ⟨C,hC.filter_mono (T.flank_later _ (Nat.zero_le k))⟩
variable [m.NeBot]
lemma SidePhase.similar (h : T.SidePhase W) : T.Similar W := by
  intro i
  apply Collars.comparable_of_bounded
  obtain ⟨C,hC⟩ := h i
  filter_upwards [hC.filter_mono (T.narrow_flank i 0)] with ε he
  exact ⟨C,he⟩
omit [m.NeBot] in
lemma SidePhase.large (h : T.SidePhase W) (i k) : Tendsto (fun x => (W i x).re) (T.flank i k) atTop := by
  obtain ⟨C,hC⟩ := h i
  refine tendsto_atTop.mpr fun t => ?_
  filter_upwards [hC.filter_mono (T.flank_later i (Nat.zero_le k)),
    ((T.re_large i k).mono_left (T.flank_le i k)).eventually_ge_atTop (t+C)] with x hx ht
  have hu := (Complex.abs_re_le_norm _).trans hx
  change |T.re i x-(W i x).re| ≤ C at hu
  linarith [(abs_le.mp hu).2]
omit [m.NeBot] in
lemma SidePhase.transfer (h : T.SidePhase W) (he : Expansion.Estimate (T.flank i k) (T.re i) F t) :
    Expansion.Estimate (T.flank i k) (fun x => (W i x).re) F t := by
  obtain ⟨C,hC⟩ := h i
  obtain ⟨K,hK⟩ := he
  refine ⟨K+|t| * C,?_⟩
  filter_upwards [hC.filter_mono (T.flank_later i (Nat.zero_le k)),hK] with x hx ht
  have hu := (Complex.abs_re_le_norm _).trans hx
  change |T.re i x-(W i x).re| ≤ C at hu
  have hh := mul_le_mul_of_nonneg_left hu (abs_nonneg t)
  rw [← abs_mul] at hh
  exact ht.trans (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hh).1]))
theorem SidePhase.damped (h : T.SidePhase W) (hg : Decays (T.flank i k) (T.V i) F) (s r : ℝ) :
    Expansion.Estimate (T.flank i k) (fun x => (W i x).re) (weight (W i) (-s)*F) r := by
  have hf := h.transfer (T.flank_decay hg (r-s))
  have hu : Expansion.Estimate (T.flank i k) (fun x => (W i x).re) (weight (W i) (-s)) s :=
    weight_bound (.of_forall fun _ => le_rfl)
  simpa only [add_sub_cancel] using hu.mul hf
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.SidePhase
section -- module Hilbert16.Flags.TravelNegative
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}
public def Excluded (k : ℕ) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | q+1,D,h => (∀ t ∈ D.support.set,t < 0 → ∀ r,
      Expansion.Estimate (T.flank (top h) k) (fun x => (W (top h) x).re) (Tree.crossingTerm (X q) (W (top h)) D t) r) ∧
    Excluded k (D.next 0) ((Nat.le_succ _).trans h)
variable {T W X} {b : q ≤ n+1}
lemma Excluded.later (hd : T.Excluded W X k D b) (hk : k ≤ d) : T.Excluded W X d D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun t ht hu r => ?_,ih hd.2⟩
    obtain ⟨C,hC⟩ := hd.1 t ht hu r
    exact ⟨C,hC.filter_mono (T.flank_later _ hk)⟩
lemma Excluded.delay (hd : T.Excluded W X k D b) : (T.delay k).Excluded W X 0 D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun t ht hu r => ?_,ih hd.2⟩
    rw [T.delay_flank,add_zero]
    exact hd.1 _ ht hu _
variable [m.NeBot] [NormedAddCommGroup Y]
  (hm : Reads X R w (.step V S H)) (ho : T.Endpoints X K) (hk : K ⊆ J)
  (hg : T.Passable R (top hq) k w G) (h : T.Selections W R) (hw : T.Weights W) (hc : T.SidePhase W)
include hm ho hk hg h hw hc
theorem Reads.excluded_term (hb : T.Cut W R (top hq) w 0 I)
    (hs : t ∈ I) (ht : t < 0) (hz : (H t).Null J) (r : ℝ) :
    Expansion.Estimate (T.flank (top hq) (k+3*I.card+3)) (fun x => (W (top hq) x).re)
      (Tree.crossingTerm (X q) (W (top hq)) (.step V S H) t) r := by
  by_cases hi : top hq = 0
  · have heq : q = 0 := congrArg Fin.val hi
    subst q
    refine ⟨0,?_⟩
    have ht' := hz []
    have hq' := (T.flank_le 0 (k+3*I.card+3)).trans (T.later (Nat.zero_le _))
    filter_upwards [ho.mem.filter_mono hq'] with x hx
    have hu : (H t).root (X 0 x) = 0 := by
      cases he : H t with
      | pair F => rw [he] at ht';exact ht' _ (hk hx) (Tree.sign _)
    simp [Tree.crossingTerm,Tree.next,hu,Real.exp_nonneg]
  have hd := hg.flank_damped hb h hw hi hs ht
  rw [hm.child] at hd
  exact hc.damped hd t r
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.TravelNegative
section -- module Hilbert16.Flags.TravelExclude
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}
variable {T W X} [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
theorem Reads.exclude {D : Tree n Y (q+1)}
    (hm : Reads X R w D) (hl : D.Legal J) (hf : T.Travel W X D hq) (hc : D.Cleared J 0)
    (hk : K ⊆ J) (ho : T.Endpoints X K) (hg : T.Passable R (top hq) k w G) (he : T.Selections W R) (hw : T.Weights W) (hW : T.SidePhase W) :
    T.Excluded W X (k+D.trimCost) D hq := by
  induction q using Nat.strong_induction_on generalizing k G w with
  | h q ih =>
    cases D with
    | step V S H =>
      let i := top hq
      let I := Tree.budget S 0
      let a := k+3*I.card+3
      let b := k+(Tree.step V S H).trimCost
      have hb : b = a+(H 0).trimCost := by
        change k+(3*I.card+3+(H 0).trimCost) = (k+3*I.card+3)+(H 0).trimCost
        omega
      have ha : a ≤ b := by omega
      have ht := hm.cut hl hf hk ho hW.similar (t := 0) (fun _ ht => hc.below ht)
      refine ⟨fun t hs hu r => ?_,?_⟩
      · have hj : t ∈ I := Finset.mem_insert_of_mem (Support.mem_cut.mpr ⟨hs,hu.le.trans (by norm_num)⟩)
        obtain ⟨C,hC⟩ := hm.excluded_term ho hk hg he hw hW ht hj hu (hc.below hu) r
        exact ⟨C,hC.filter_mono (T.flank_later _ ha)⟩
      cases q with
      | zero => trivial
      | succ q =>
        have hi : top hq ≠ 0 := by intro e; have h := congrArg Fin.val e; simp [top] at h
        obtain ⟨ε,hε⟩ := (hg.follow_weight hi ht he hw).exists
        have hu := ih q (Nat.lt_succ_self q) (hm.next 0) (hl.2 0) (hf.2.1 0) hc.next hε
        exact hu.later (show k+3*I.card+1+(H 0).trimCost ≤ b by unfold a at hb; omega)
theorem Traversal.exclude {D : Tree n Y (n+1)} (h : T.Traversal W X J D) (hp : T.SidePhase W)
    (hc : D.Cleared J 0) : T.Excluded W X D.trimCost D le_rfl := by
  obtain ⟨K,hK,ho⟩ := h.ends
  have hh := reads_journey X J D
  have hb : T.Passable (journey X J D) (Fin.last n) 0 [] (D.root ∘ X (n+1)) :=
    ⟨by simp,.of_forall fun _ => trivial,h.travel.1.whole,.of_forall fun _ _ _ _ => congrFun hh.root.symm _⟩
  have hr := hh.exclude h.legal h.travel hc hK ho hb h.selections h.weights hp
  rwa [Nat.zero_add] at hr
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.TravelExclude
section -- module Hilbert16.Flags.FirstRoute
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}
lemma products_null (i : Fin (n+1)) : products W 0 i = 1 := by
  funext x; simp [products,weight]
variable {T X W} [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
theorem Reads.first_route {D : Tree n Y (q+1)} {v : Exponent (q+1)} {g : Y → ℂ} {d : ℕ}
    {μ : Fin (n+1) → ℝ} {c : ℂ}
    (hm : Reads X R w D) (hl : D.Legal J) (hf : T.Travel W X D hq)
    (hk : K ⊆ J) (ho : T.Endpoints X K)
    (hc : T.Similar W) (hg : Tendsto (fun x => g (X 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c)) (hv : Tree.First J D v g d)
    (hμ : ∀ u, μ (down hq u) = ofLex v u) :
    T.Route W R μ c c (top hq) w d := by
  induction q generalizing w d with
  | zero =>
    cases hv with
    | @step q V H S s v F e hz hv =>
      obtain ⟨he,rfl⟩ := hv.terminal
      have hs : μ 0 = s := hμ 0
      have hb := hm.cut hl hf hk ho hc hz
      have hu : ∀ σ, T.Lateral (Moving.child R w s) σ c := by
        intro σ
        rw [hm.child]
        filter_upwards [tiny] with ε hε
        refine (hg.mono_left (inf_le_left.trans (T.collar_zone 0 0 hε))).congr' ?_
        exact (ho.mem.filter_mono (inf_le_left.trans (T.collar_zone 0 0 hε))).mono fun x hx => (he (X 0 x) (hk hx)).symm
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
      have hb := hm.cut hl hf hk ho hc hz
      subst s
      exact .step _ _ _ hi hb _ ha
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.FirstRoute
section -- module Hilbert16.Flags.TravelTrim
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}
variable {T W X} {b : q ≤ n+1}
lemma Travel.zero (h : q ≤ n+1) : T.Travel W X (0 : Tree n Y q) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    rw [Tree.zero_step]
    refine ⟨NearRow.zero,fun _ => ih _,fun d => ⟨0,?_⟩⟩
    change ∀ᶠ x in T.narrow _ 0,‖(Collars.errorAt _ _ _ ((0:Support).cut d)) x‖ ≤ _
    rw [Support.zero_cut]
    exact .of_forall fun _ => by simp [Collars.errorAt,Tree.root,Real.exp_nonneg]
variable [m.NeBot]
theorem Travel.trim (h : T.Travel W X D b) (he : T.Excluded W X 0 D b) :
    T.Travel W X D.trim b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨h.1,fun t => ?_,Tree.Crossing.trim h.2.2 (fun t ht hu r => ?_)⟩
    · rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [Tree.trim_next_neg _ ht];exact Travel.zero _
      · rw [Tree.trim_center];exact ih (h.2.1 _) he.2
      rw [Tree.trim_next_pos _ ht];exact h.2.1 _
    obtain ⟨C,hC⟩ := he.1 t ht hu r
    exact ⟨C,hC.filter_mono (T.narrow_flank _ _)⟩
omit [m.NeBot] in
theorem Excluded.trim_error {D : Tree n Y (q+1)} (he : T.Excluded W X k D hq) (r : ℝ)
    (h : Expansion.Estimate (T.flank (top hq) k) (fun x => (W (top hq) x).re)
      (Tree.crossingError (X (q+1)) (X q) (W (top hq)) D r) r) :
    Expansion.Estimate (T.flank (top hq) k) (fun x => (W (top hq) x).re)
      (Tree.crossingError (X (q+1)) (X q) (W (top hq)) D.trim r) r := by
  rw [Tree.crossingError_trim]
  exact h.add (Expansion.Estimate.sum fun t ht =>
    he.1 t (Support.mem_cut.mp (Finset.mem_filter.mp ht).1).1 (Finset.mem_filter.mp ht).2 r)
theorem Traversal.trim_travel [NormedAddCommGroup Y] [NormedSpace ℂ Y] {D : Tree n Y (n+1)}
    (h : T.Traversal W X J D) (hp : T.SidePhase W) (hc : D.Cleared J 0) :
    (T.delay D.trimCost).Travel W X D.trim le_rfl :=
  (h.travel.delay _).trim (h.exclude hp hc).delay
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.TravelTrim
section -- module Hilbert16.Flags.CenterSide
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}
public def Adjacent (k : ℕ) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | q+1,D,h => Tendsto (D.root ∘ X (q+1) - (D.next 0).root ∘ X q)
      (T.flank (top h) k) (𝓝 0) ∧ Adjacent k (D.next 0) ((Nat.le_succ _).trans h)
public def CenterLimits (k : ℕ) (c : ℂ) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | q+1,D,h => (∀ᶠ δ in 𝓝[>] 0,Tendsto (D.root ∘ X (q+1)) (T.points k (T.active (top h) δ)) (𝓝 c)) ∧
    CenterLimits k c (D.next 0) ((Nat.le_succ _).trans h)
variable {T W X} {h : q ≤ n+1} {c : ℂ} {g : Y → ℂ}
lemma Adjacent.later (hh : T.Adjacent X k D h) (hk : k ≤ d) : T.Adjacent X d D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hh.1.mono_left (T.flank_later _ hk),ih hh.2⟩
lemma CenterLimits.later (hh : T.CenterLimits X k c D h) (hk : k ≤ d) : T.CenterLimits X d c D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hh.1.mono (fun _ ht => ht.mono_left (T.later hk)),ih hh.2⟩
variable [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
theorem Reads.center_side (hm : Reads X R w (.step V S H))
    (hl : Tree.Legal J (.step V S H)) (hf : T.Travel W X (.step V S H) hq)
    (hk : K ⊆ J) (ho : T.Endpoints X K) (hg : T.Passable R (top hq) k w G)
    (h : T.Selections W R) (hw : T.Weights W) (hp : T.Similar W)
    (hv : Tree.First J (.step V S H) 0 g d)
    (ht : Tendsto (fun x => g (X 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c)) :
    Tendsto ((H 0).root ∘ X q) (T.flank (top hq) (k+d)) (𝓝 c) := by
  by_cases hi : top hq = 0
  · have heq : q = 0 := congrArg Fin.val hi
    subst q
    have he := hv.at_order
    rw [Exponent.toList_succ,Tree.array_next] at he
    change (H 0).array [] = g at he
    obtain ⟨d',hh⟩ := hv.cleared.next.first
    change Tree.First J (H 0) 0 ((H 0).array []) d' at hh
    rw [he] at hh
    have hx := (T.flank_le 0 (k+d)).trans (T.later (Nat.zero_le _))
    refine (ht.mono_left hx).congr' ?_
    exact (ho.mem.filter_mono hx).mono fun x hx => (hh.terminal.1 (X 0 x) (hk hx)).symm
  have he := hm.first_route (μ:=0) hl hf hk ho hp ht hv (fun _ => rfl)
  have hu := he.flank_child hg h hw hi
  simpa only [products_null,Pi.zero_apply,one_mul,hm.child] using hu
theorem Reads.center_zone {D : Tree n Y (q+1)} (hm : Reads X R w D) (hl : D.Legal J) (hf : T.Travel W X D hq)
    (hk : K ⊆ J) (ho : T.Endpoints X K) (hg : T.Passable R (top hq) k w G)
    (he : T.Selections W R) (hw : T.Weights W) (hp : T.Similar W)
    (hv : Tree.First J D 0 g d) (ht : Tendsto (fun x => g (X 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c))
    (hs : T.Adjacent X k D hq) (hu : G =ᶠ[T.flank (top hq) k] D.root ∘ X (q+1)) :
    Tendsto G (T.points (k+d) (T.zone (top hq))) (𝓝 c) := by
  have hh := hm.first_route (μ:=0) hl hf hk ho hp ht hv (fun _ => rfl)
  have hside : Tendsto G (T.flank (top hq) (k+d)) (𝓝 c) := by
    cases D with
    | step V S H =>
      have ha := T.flank_later (top hq) (Nat.le_add_right k d)
      have h₁ := hm.center_side hl hf hk ho hg he hw hp hv ht
      have h₂ := (hs.1.mono_left ha).add h₁
      rw [zero_add] at h₂
      refine h₂.congr' ?_
      filter_upwards [hu.filter_mono ha] with x hx
      exact (sub_add_cancel _ _).trans hx.symm
  refine tendsto_def.mpr fun s hs => T.flank_join (hside.eventually hs) fun δ hd => ?_
  have hu := hh.fixed_margin he hw hg hd
  rw [products_null,one_mul] at hu
  exact hu.eventually hs
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.CenterSide
section -- module Hilbert16.Flags.CenterLimits
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}
variable {T W X} {c : ℂ} [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
theorem Reads.all_centers {D : Tree n Y (q+1)}
    (hm : Reads X R w D) (hl : D.Legal J) (hf : T.Travel W X D hq) (hc : D.Cleared J 0)
    (hz : Tendsto (fun x => D.centerValue (X 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c))
    (hs : T.Adjacent X 0 D hq)
    (hk : K ⊆ J) (ho : T.Endpoints X K) (hg : T.Passable R (top hq) k w G) (he : T.Selections W R) (hw : T.Weights W) (hW : T.Similar W)
    (hu : T.ActiveSame (top hq) k G (D.root ∘ X (q+1))) :
    T.CenterLimits X (k+D.trimCost) c D hq := by
  induction q using Nat.strong_induction_on generalizing k G w with
  | h q ih =>
    obtain ⟨b,hb,hv⟩ := hc.first_cost
    have hr := hm.center_zone hl hf hk ho hg he hw hW hv hz (hs.later (Nat.zero_le k)) hu.flank
    have ha : k+b ≤ k+D.trimCost := Nat.add_le_add_left hb k
    refine ⟨?_,?_⟩
    · filter_upwards [hu] with δ hu
      exact (hr.mono_left ((T.active_zone _ δ _).trans (T.later ha))).congr' (hu.filter_mono (T.later (by omega)))
    cases q with
    | zero => trivial
    | succ q =>
      have hi : top hq ≠ 0 := by intro e; have h := congrArg Fin.val e; simp [top] at h
      cases D with
      | step V S H =>
        have ht := hm.cut hl hf hk ho hW (t := 0) (fun _ ht => hc.below ht)
        obtain ⟨ε,hε,hp⟩ := (tiny.and (hg.follow_weight hi ht he hw)).exists
        have hu := T.patch_active (G := Expansion.weight (W (top hq)) 0 * G)
          (F := Moving.child R w 0) hi hε (k+3*(Tree.budget S 0).card+1)
        conv at hu => rhs; rw [hm.child]
        have hh := ih q (Nat.lt_succ_self q) (hm.next 0) (hl.2 0) (hf.2.1 0) hc.next hz hs.2 hp hu
        refine hh.later ?_
        change k+3*(Tree.budget S 0).card+1+(H 0).trimCost ≤ k+(3*(Tree.budget S 0).card+3+(H 0).trimCost)
        omega
theorem Traversal.centers {D : Tree n Y (n+1)} (h : T.Traversal W X J D)
    (hc : D.Cleared J 0) (hs : T.Adjacent X 0 D le_rfl)
    (hz : Tendsto (fun x => D.centerValue (X 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c)) :
    T.CenterLimits X D.trimCost c D le_rfl := by
  obtain ⟨K,hK,ho⟩ := h.ends
  have hh := reads_journey X J D
  have hb : T.Passable (journey X J D) (Fin.last n) 0 [] (D.root ∘ X (n+1)) :=
    ⟨by simp,.of_forall fun _ => trivial,h.travel.1.whole,.of_forall fun _ _ _ _ => congrFun hh.root.symm _⟩
  have hr := hh.all_centers h.legal h.travel hc hz hs hK ho hb h.selections h.weights h.similar (.of_forall fun _ => .rfl)
  rwa [Nat.zero_add] at hr
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.CenterLimits
section -- module Hilbert16.Flags.TraversalDelay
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
theorem Similar.delay (h : T.Similar W) (d : ℕ) : (T.delay d).Similar W := by
  intro i t
  filter_upwards [h i t] with ε hh
  obtain ⟨C,hC⟩ := hh
  exact ⟨C,hC.filter_mono (T.delay_le d _ _)⟩
theorem Weights.delay (h : T.Weights W) (d : ℕ) : (T.delay d).Weights W := by
  refine ⟨fun i t ε he => ?_,h.fixed⟩
  obtain ⟨ha,⟨C,hC,K,hK,hg⟩,e,he,r,hr,hf⟩ := h.regular i t ε he
  exact ⟨ha.filter_mono (T.delay_le d _ _),⟨C,hC,K,hK,hg.filter_mono (T.delay_le d _ _)⟩,
    e,he,r,hr,hf.filter_mono (T.delay_le d _ _)⟩
omit [NormedSpace ℂ Y] in
theorem Endpoints.delay (h : T.Endpoints X K) (d : ℕ) : (T.delay d).Endpoints X K :=
  ⟨h.compact,h.mem.filter_mono (T.delay_le d _ _)⟩
theorem Traversal.delay (h : T.Traversal W X J D) (d : ℕ) : (T.delay d).Traversal W X J D := by
  obtain ⟨K,hK,he⟩ := h.ends
  exact ⟨h.legal,h.travel.delay d,⟨K,hK,he.delay d⟩,h.similar.delay d,h.weights.delay d,h.selections,
    h.side.filter_mono (T.delay_le d _ _)⟩
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.TraversalDelay
section -- module Hilbert16.Flags.TraversalCenter
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}
public def EdgeError (k : ℕ) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | q+1,D,h => Tendsto (Tree.crossingError (X (q+1)) (X q) (W (top h)) D 0) (T.flank (top h) k) (𝓝 0) ∧
    EdgeError k (D.next 0) ((Nat.le_succ _).trans h)
variable {T W X} {b : q ≤ n+1}
theorem EdgeError.later (h : T.EdgeError W X k D b) (hk : k ≤ d) : T.EdgeError W X d D b := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨h.1.mono_left (T.flank_later _ hk),ih h.2⟩
theorem Adjacent.delay (h : T.Adjacent X k D b) : (T.delay k).Adjacent X 0 D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_, ih h.2⟩
    rw [T.delay_flank,add_zero]
    exact h.1
theorem CenterLimits.shift {c : ℂ} (h : (T.delay k).CenterLimits X d c D b) : T.CenterLimits X (k+d) c D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,ih h.2⟩
    filter_upwards [h.1] with δ he
    rwa [T.delay_points] at he
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma cut_at_origin {D : Tree n Y (q+1)} (h : D.Legal J) (h₀ : D.support.set ⊆ Ici 0) (i : Fin (n+1)) :
    Tree.crossingError (X (q+1)) (X q) (W i) D 0 = D.root ∘ X (q+1) - (D.next 0).root ∘ X q := by
  change _ - ∑ t ∈ D.support.cut 0,Tree.crossingTerm (X q) (W i) D t = _
  have hu : D.support.cut 0 ⊆ {0} := by
    intro t ht
    obtain ⟨ht,he⟩ := Support.mem_cut.mp ht
    exact Finset.mem_singleton.mpr (he.antisymm (h₀ ht))
  rw [Finset.sum_subset hu (fun t ht hn => ?_),Finset.sum_singleton]
  · ext x; simp [Tree.crossingTerm,weight]
  have ht : t = 0 := Finset.mem_singleton.mp ht
  have hh : t ∉ D.support.set := fun he => hn (Support.mem_cut.mpr ⟨he,ht.le⟩)
  rw [Tree.crossingTerm,h.unroll.1 _ hh,Tree.zero_root]
  ext; simp
theorem Excluded.adjacent (h : T.Excluded W X k D b) (hp : T.SidePhase W)
    (he : T.EdgeError W X k D b) (hl : D.Legal J) : T.Adjacent X k D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_, ih h.2 he.2 (hl.unroll.2 0)⟩
    let i := top b
    let I := (D.support.cut 0).filter (fun t => t < 0)
    have hh : ∀ t ∈ I,Tendsto (Tree.crossingTerm (X q) (W i) D t) (T.flank i k) (𝓝 0) := by
      intro t ht
      obtain ⟨ht,hu⟩ := Finset.mem_filter.mp ht
      have hv : Decays _ _ _ := ⟨1,one_pos,h.1 t (Support.mem_cut.mp ht).1 hu 1⟩
      exact hv.tendsto (hp.large i k)
    have h₁ := tendsto_finsetSum I hh
    rw [Finset.sum_const_zero] at h₁
    have h₂ : Tendsto (Tree.crossingError (X (q+1)) (X q) (W i) D.trim 0) (T.flank i k) (𝓝 0) := by
      rw [Tree.crossingError_trim]
      have hv := he.1.add h₁
      rw [zero_add] at hv
      refine hv.congr' (.of_forall fun x => ?_)
      simp only [Pi.add_apply,Finset.sum_apply,i,I]
    rw [cut_at_origin hl.trim (fun _ hx => hx.2),Tree.trim_root,Tree.trim_center,Tree.trim_root] at h₂
    exact h₂
theorem Traversal.active_centers [m.NeBot] {D : Tree n Y (n+1)} (h : T.Traversal W X J D)
    (hc : D.Cleared J 0) (hp : T.SidePhase W) (he : T.EdgeError W X 0 D le_rfl)
    {c : ℂ} (hz : Tendsto (fun x => D.centerValue (X 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c)) :
    T.CenterLimits X (2*D.trimCost) c D le_rfl := by
  have hs := (h.exclude hp hc).adjacent hp (he.later (Nat.zero_le _)) h.legal
  have hu := (h.delay D.trimCost).centers hc hs.delay (hz.mono_left (T.delay_le _ _ _))
  rw [two_mul]
  exact hu.shift
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.TraversalCenter
section -- module Hilbert16.Flags.Settle
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Expansion Flags Generated TrialSegment
variable {n q : ℕ} {X Y I : Type} {l : Filter X} {x y : X → Point n Y}
  {W f g : X → ℂ} {D E : Tree n Y (q+1)} {V : Tree n Y q} {J : Set Y}
public def settle : {q : ℕ} → Tree n Y q → Tree n Y q
  | 0,P => .tip P.value
  | _+1,P => .step P.root P.support.upper
      (fun t => if t < 0 then 0 else if t = 0 then settle (P.next 0) else P.next t)
@[simp] theorem settle_root (D : Tree n Y (q+1)) : D.settle.root = D.root := rfl
@[simp] theorem settle_center (D : Tree n Y (q+1)) : D.settle.next 0 = (D.next 0).settle := by simp [settle,next]
lemma settle_off (D : Tree n Y (q+1)) {t : ℝ} (ht : t ≠ 0) : D.settle.next t = D.trim.next t := by
  simp [settle,trim,next,ht]
@[simp] theorem settle_zero : (0 : Tree n Y q).settle = 0 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [settle,zero_step]
    congr 1
    · apply Support.ext; intro t; simp [support,Support.upper]
    funext t; simp [next,ih]
@[simp] theorem settle_centerValue (P : Tree n Y q) : P.settle.centerValue = P.centerValue := by
  induction q with
  | zero => rfl
  | succ q ih => rw [centerValue,settle_center,ih];rfl
theorem settle_clean (P : Tree n Y q) : P.settle.Clean := by
  induction q with
  | zero => rfl
  | succ q ih =>
    refine ⟨fun _ h => h.2,?_⟩
    rw [settle_center];exact ih _
theorem Cleared.evaluates (hc : V.Cleared J 0) {a : Point n Y} (ha : q = 0 → a.2 ∈ J) :
    V.settle.root a = V.root a := by
  cases q with
  | zero =>
    rcases V with ⟨g⟩
    change g true a.2 = g (sign a) a.2
    cases sign a
    · exact (hc.agrees (ha rfl)).symm
    rfl
  | succ q => rfl
theorem crossingError_settle (hc : D.Cleared J 0) (ha : q = 0 → ∀ᶠ u in l,(y u).2 ∈ J) (d : ℝ) :
    crossingError x y W D.settle d =ᶠ[l] crossingError x y W D.trim d := by
  have ht : ∀ᶠ u in l,q = 0 → (y u).2 ∈ J := by
    by_cases h : q = 0
    · exact (ha h).mono fun _ h _ => h
    exact .of_forall fun _ h' => (h h').elim
  filter_upwards [ht] with u hu
  have he (t) : (D.settle.next t).root (y u) = (D.trim.next t).root (y u) := by
    rcases eq_or_ne t 0 with rfl|ht
    · rw [settle_center,trim_center,trim_root]
      exact hc.next.evaluates hu
    rw [settle_off D ht]
  simp only [crossingError,Collars.errorAt,comp_apply,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,
    settle_root,trim_root,he]
  rfl
theorem Legal.settle [NormedAddCommGroup Y] [NormedSpace ℂ Y] (h : V.Legal J) : V.settle.Legal J := by
  induction q with
  | zero => cases V;exact fun _ => h true
  | succ q ih =>
    have ht := h.trim.unroll
    refine ⟨fun t hz => ?_,fun t => ?_⟩
    · change V.settle.next t = 0
      rcases eq_or_ne t 0 with rfl|hu
      · rw [settle_center,h.unroll.1 0 (fun he => hz ⟨he,by simp⟩),settle_zero]
      rw [settle_off V hu];exact ht.1 t hz
    change (V.settle.next t).Legal J
    rcases eq_or_ne t 0 with rfl|hu
    · rw [settle_center];exact ih (h.unroll.2 0)
    rw [settle_off V hu];exact ht.2 t
end Hilbert16.Transfer.Tree
end
end -- module Hilbert16.Flags.Settle
section -- module Hilbert16.Flags.Panels
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
public structure Junction (n : ℕ) (Y : Type) where
  ι : Type
  l : Filter ι
  phase : ι → ℂ
  large : Tendsto (Complex.re ∘ phase) l atTop
  before : ι → Point n Y
  after : ι → Point n Y
public def Junction.crosses (p : Junction n Y) (D : Tree n Y (q+1)) :=
  Tree.Crossing p.before p.after p.phase p.l D
public structure Panels (n : ℕ) (Y : Type) where
  casesAt : ℕ → Set (Junction n Y)
  fields : ℕ → Subring (Point n Y → ℂ)
  scalar : ∀ q (z : ℂ),(fun _ => z) ∈ fields q
namespace Panels
variable (P : Panels n Y)
public def Checked : {q : ℕ} → Tree n Y q → Prop
  | 0,D => D.root ∈ P.fields 0
  | q+1,D => D.root ∈ P.fields (q+1) ∧ (∀ p ∈ P.casesAt q,p.crosses D) ∧ ∀ t, Checked (D.next t)
public structure Fits (J : Set Y) (D : Tree n Y q) : Prop where
  legal : D.Legal J
  checked : P.Checked D
variable {P}
theorem Fits.root (h : P.Fits J D) : D.root ∈ P.fields q := by
  cases q with
  | zero => exact h.checked
  | succ q => exact h.checked.1
theorem Fits.next {D : Tree n Y (q+1)} (h : P.Fits J D) (t : ℝ) : P.Fits J (D.next t) :=
  ⟨h.legal.unroll.2 t,h.checked.2.2 t⟩
theorem Fits.restrict {K : Set Y} (h : P.Fits J D) (hk : K ⊆ J) : P.Fits K D :=
  ⟨h.legal.restrict hk,h.checked⟩
theorem Fits.sum {I : Type} (s : Finset I) {D : I → Tree n Y q} (h : ∀ i ∈ s,P.Fits J (D i)) :
    P.Fits J (Tree.sum s D) := by
  induction q
  all_goals
    have hr := (P.fields _).sum_mem (t:=s) (fun i hi => (h i hi).root)
    rw [← Tree.sum_root] at hr
    refine ⟨Tree.legal_sum s (fun i hi => (h i hi).legal),?_⟩
  case zero => exact hr
  case succ q ih =>
    exact ⟨hr,fun p hp => Tree.Crossing.sum s (fun i hi => (h i hi).legal) (fun i hi => (h i hi).checked.2.1 p hp),
      fun t => (ih (fun i hi => (h i hi).next t)).checked⟩
theorem Fits.plus (h : P.Fits J D) (k : P.Fits J E) : P.Fits J (D.plus E) :=
  Fits.sum _ (by intro i _;cases i <;> assumption)
theorem Fits.product (h : P.Fits J D) (k : P.Fits J E) : P.Fits J (D.product E) := by
  induction q
  all_goals
    have hr := (P.fields _).mul_mem h.root k.root
    rw [← Tree.product_root] at hr
    refine ⟨h.legal.product k.legal,?_⟩
  case zero => exact hr
  case succ q ih =>
    exact ⟨hr,fun p hp => Tree.Crossing.product (h.checked.2.1 p hp) (k.checked.2.1 p hp)
      (p.large.eventually_ge_atTop 0),fun t => (Fits.sum (D.support.pairs E.support t)
      (fun u _ => ih (h.next u.1) (k.next u.2))).checked⟩
end Panels
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Panels
section -- module Hilbert16.Flags.PanelRing
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
namespace Panels
variable {P : Panels n Y}
theorem Fits.zero : P.Fits J (0 : Tree n Y q) := by
  refine ⟨Tree.legal_zero J,?_⟩
  induction q with
  | zero =>
    change Tree.root (0:Tree n Y 0) ∈ _
    rw [Tree.zero_root];exact (P.fields 0).zero_mem
  | succ q ih =>
    rw [Tree.zero_step]
    refine ⟨(P.fields _).zero_mem,fun p _ d => ?_,fun _ => ih⟩
    change Expansion.Estimate _ _ (_ - ∑ t ∈ (0:Support).cut d,_) _
    rw [Support.zero_cut,Finset.sum_empty,sub_zero]
    exact ⟨0,.of_forall fun _ => by simp [Tree.root,Real.exp_nonneg]⟩
public def constant (n : ℕ) (Y : Type) (z : ℂ) : (q : ℕ) → Tree n Y q
  | 0 => .tip fun _ => z
  | k+1 => (constant n Y z k).lift
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
@[simp] theorem constant_root (z : ℂ) : (constant n Y z q).root = fun _ => z := by
  induction q with
  | zero => rfl
  | succ _ ih => exact ih
theorem Fits.constant (z : ℂ) : P.Fits J (Panels.constant n Y z q) := by
  induction q with
  | zero => exact ⟨fun _ _ _ => analyticAt_const,P.scalar _ _⟩
  | succ q ih =>
    refine ⟨ih.legal.lift,by rw [constant_root]; exact P.scalar _ _,fun p _ => ?_,fun t => ?_⟩
    · let D := Panels.constant n Y z q
      change Tree.Released p.after p.phase p.l D.lift (D.root ∘ p.before)
      have he : D.root ∘ p.before = D.root ∘ p.after := by rw [constant_root];rfl
      rw [he]
      refine Tree.Released.lift ?_
      rw [constant_root]
      exact .bounded (.of_forall fun _ => show ‖z‖ ≤ ‖z‖ from le_rfl) (p.large.eventually_ge_atTop 0)
    change P.Checked (if t = 0 then _ else 0)
    split
    · exact ih.checked
    exact (Fits.zero (J:=J)).checked
public def ring (P : Panels n Y) (J : Set Y) (q : ℕ) : Subring ((Point n Y) → ℂ) where
  carrier := {f | ∃ D : Tree n Y q,P.Fits J D ∧ D.root = f}
  zero_mem' := ⟨0,Fits.zero,Tree.zero_root⟩
  one_mem' := ⟨constant n Y 1 q,Fits.constant 1,constant_root 1⟩
  add_mem' := by
    rintro f g ⟨D,h,rfl⟩ ⟨E,k,rfl⟩
    exact ⟨_,h.plus k,Tree.plus_root ..⟩
  mul_mem' := by
    rintro f g ⟨D,h,rfl⟩ ⟨E,k,rfl⟩
    exact ⟨_,h.product k,Tree.product_root ..⟩
  neg_mem' := by
    rintro f ⟨D,h,rfl⟩
    refine ⟨_,(Fits.constant (-1)).product h,?_⟩
    rw [Tree.product_root,constant_root]
    ext; simp
theorem Fits.mem (h : P.Fits J D) : D.root ∈ P.ring J q := ⟨D,h,rfl⟩
end Panels
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.PanelRing
section -- module Hilbert16.Flags.PanelOperation
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
namespace Panels
variable {P : Panels n Y} {I : Type} {T : I → Tree n Y (q+1)}
theorem Fits.mixed_child (h : ∀ i,P.Fits J (T i)) (hd : P.Fits J D) (w : List I) (t : ℝ) :
    P.Fits J ((Tree.mixed T D w).next t) := by
  induction w generalizing t with
  | nil =>
    change P.Fits J (if t = 0 then D else 0)
    split
    · exact hd
    exact Fits.zero
  | cons i w ih =>
    have hv (s) : P.Fits J ((T i).increment.next s) := by
      change P.Fits J (if s = 0 then 0 else (T i).next s)
      split
      · exact Fits.zero
      exact (h i).next _
    exact Fits.sum ((T i).increment.support.pairs (Tree.mixed T D w).support t) fun u _ =>
      (hv u.1).product (ih u.2)
variable [Fintype I] [DecidableEq I] {S : Set (I → ℂ)}
    {F : (I → ℂ) → ℂ} {D : I → Tree n Y q}
public def Operands (P : Panels n Y) (S : Set (I → ℂ)) : {q : ℕ} → (I → Tree n Y q) → Prop
  | 0,D => ∀ f,AnalyticOnNhd ℂ f S → f ∘ Tree.feed D ∈ P.fields 0
  | q+1,D => (∀ f,AnalyticOnNhd ℂ f S → f ∘ Tree.feed D ∈ P.fields (q+1)) ∧
      (∀ p ∈ P.casesAt q,∃ K ⊆ S,IsCompact K ∧ ∀ᶠ u in p.l,Tree.feed (Tree.centers D) (p.after u) ∈ K) ∧
      Operands P S (Tree.centers D)
theorem Fits.operation (h : ∀ i,P.Fits J (D i)) (hd : ∀ i,(D i).Clean)
    (ht : MapsTo (Tree.tipFeed D) J S) (hp : P.Operands S D) (hf : AnalyticOnNhd ℂ F S) :
    P.Fits J (Tree.operation D hd F) := by
  induction q generalizing F with
  | zero =>
    refine ⟨Tree.legal_operation D hd F (fun i => (h i).legal) ht hf,?_⟩
    change (Tree.operation D hd F).root ∈ P.fields 0
    rw [Tree.operation_root];exact hp F hf
  | succ q ih =>
    have hl (i) := (h i).legal
    refine ⟨Tree.legal_operation D hd _ hl ht hf,?_,fun p hP => ?_,fun t => ?_⟩
    · rw [Tree.operation_root];exact hp.1 F hf
    · obtain ⟨K,hk,hc,he⟩ := hp.2.1 p hP
      exact Tree.Crossing.operation hl hd (fun i => (h i).checked.2.1 p hP) p.large ht hf hc hk he
    have hc : ∀ i,(Tree.centers D i).Clean := fun i => (hd i).2
    let H := fun w => Tree.operation (Tree.centers D) hc (Generated.divided F w)
    have hh (w) : P.Fits J (H w) :=
      ih (fun i => (h i).next 0) hc ht hp.2.2 (Generated.analytic_divided hf w)
    exact (Fits.sum ((Tree.local_terms D H hd).index t) fun w _ => Fits.mixed_child h (hh w) w t).checked
end Panels
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.PanelOperation
section -- module Hilbert16.Flags.TravelSettle
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}
variable {T W X} [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {b : q ≤ n+1}
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem Travel.settle (h : T.Travel W X D.trim b) (hc : D.Cleared J 0)
    (ha : ∀ᶠ x in T.points 0 (T.zone 0),(X 0 x).2 ∈ J) :
    T.Travel W X D.settle b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨h.1,fun t => ?_,fun d => ?_⟩
    · rcases eq_or_ne t 0 with rfl | ht
      · rw [Tree.settle_center]
        have hh := h.2.1 0
        rw [Tree.trim_center] at hh
        exact ih hh hc.next
      rw [Tree.settle_off D ht];exact h.2.1 t
    have he : q = 0 → ∀ᶠ x in T.narrow (top b) 0,(X q x).2 ∈ J := by
      intro he;subst q
      exact ha.filter_mono (T.narrow_zone _ _)
    change Expansion.Estimate _ _ (Tree.crossingError (X (q+1)) (X q) (W (top b)) D.settle d) _
    exact ((Tree.crossing_iff _ _ _).mp h.2.2 d).mono
      ((Tree.crossingError_settle hc he d).mono fun _ hh => (congrArg norm hh).le)
theorem Traversal.settle_travel {D : Tree n Y (n+1)}
    (h : T.Traversal W X J D) (hp : T.SidePhase W) (hc : D.Cleared J 0) :
    (T.delay D.trimCost).Travel W X D.settle le_rfl := by
  obtain ⟨K,hK,he⟩ := h.ends
  exact (h.trim_travel hp hc).settle hc ((he.delay D.trimCost).mem.mono fun _ hu => hK hu)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.TravelSettle
section -- module Hilbert16.Flags.CentralBranch
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Expansion Flags Generated TrialSegment
variable {n q : ℕ} {X Y I : Type} {l : Filter X} {x y : X → Point n Y}
  {W f g : X → ℂ} {D E : Tree n Y (q+1)} {V : Tree n Y q} {J : Set Y}
public def centralBranch (k : ℕ) : {q : ℕ} → Tree n Y q → Tree n Y k
  | 0,D => if h : 0=k then h ▸ D else 0
  | q+1,D => if h : q+1=k then h ▸ D else centralBranch k (D.next 0)
@[simp] theorem centralBranch_self (V : Tree n Y q) : V.centralBranch q = V := by
  cases q <;> simp [centralBranch]
variable {k : ℕ}
theorem centralBranch_step (D : Tree n Y (q+1)) (h : k ≤ q) :
    D.centralBranch k = (D.next 0).centralBranch k := by
  rw [centralBranch,dif_neg (by omega)]
theorem centralBranch_next (V : Tree n Y q) (h : k+1 ≤ q) :
    (V.centralBranch (k+1)).next 0 = V.centralBranch k := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [centralBranch_step V (show k ≤ q by omega)]
    by_cases he : k = q
    · subst k;rw [centralBranch_self,centralBranch_self]
    rw [centralBranch_step V (show k+1 ≤ q by omega)]
    exact ih _ (by omega)
theorem centralBranch_root (V : Tree n Y q) (h : k ≤ q) :
    (V.centralBranch k).root = V.rows (List.replicate (q-k) 0) := by
  induction q with
  | zero =>
    have : k=0 := by omega
    subst k;rw [centralBranch_self];cases V;rfl
  | succ q ih =>
    by_cases he : k=q+1
    · subst k;rw [centralBranch_self,Nat.sub_self];cases V;rfl
    rw [centralBranch_step V (by omega),show q+1-k = (q-k)+1 by omega,List.replicate_succ,rows_cons]
    exact ih _ (by omega)
theorem centralBranch_row (V : Tree n Y (n+1)) (i : Fin (n+1)) :
    (V.centralBranch (i.val+1)).root = V.centerRow i := by
  rw [centralBranch_root V i.isLt,centerRow,Nat.add_sub_add_right]
theorem centralBranch_value (V : Tree n Y q) (h : k ≤ q) :
    (V.centralBranch k).centerValue = V.centerValue := by
  induction q with
  | zero =>
    have : k=0 := by omega
    subst k;rw [centralBranch_self]
  | succ q ih =>
    by_cases he : k=q+1
    · subst k;rw [centralBranch_self]
    rw [centralBranch_step V (by omega),ih _ (by omega)];rfl
theorem Clean.branch (h : V.Clean) (hk : k ≤ q) : (V.centralBranch k).Clean := by
  induction q with
  | zero =>
    have : k=0 := by omega
    subst k;rwa [centralBranch_self]
  | succ q ih =>
    by_cases he : k=q+1
    · subst k;rwa [centralBranch_self]
    rw [centralBranch_step V (by omega)]
    exact ih h.2 (by omega)
theorem branch_fits [NormedAddCommGroup Y] [NormedSpace ℂ Y] {P : Panels n Y}
    (h : P.Fits J V) (hk : k ≤ q) : P.Fits J (V.centralBranch k) := by
  induction q with
  | zero =>
    have : k=0 := by omega
    subst k;rwa [centralBranch_self]
  | succ q ih =>
    by_cases he : k=q+1
    · subst k;rwa [centralBranch_self]
    rw [centralBranch_step V (by omega)]
    exact ih (h.next 0) (by omega)
end Hilbert16.Transfer.Tree
end
end -- module Hilbert16.Flags.CentralBranch
section -- module Hilbert16.Flags.CentralField
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
namespace Panels
variable {v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ}
public def Central (v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ) :
    {q : ℕ} → Tree n Y q → Tree n Y q → Prop
  | 0,_,_ => True
  | q+1,D,E => (E.next 0).root = v q (D.next 0).root ∧ Central v (D.next 0) (E.next 0)
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem Central.branch (h : Central v D E) (he : E.root = v q D.root) {k : ℕ} (hk : k ≤ q) :
    (E.centralBranch k).root = v k (D.centralBranch k).root := by
  induction q with
  | zero =>
    have : k=0 := by omega
    subst k; rwa [Tree.centralBranch_self,Tree.centralBranch_self]
  | succ q ih =>
    by_cases ha : k=q+1
    · subst k; rwa [Tree.centralBranch_self,Tree.centralBranch_self]
    have ht : k ≤ q := by omega
    rw [Tree.centralBranch_step _ ht,Tree.centralBranch_step _ ht]
    exact ih h.2 h.1 ht
end Panels
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.CentralField
section -- module Hilbert16.Flags.FiniteEuler
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Support
open Expansion
variable {X : Type} {l : Filter X} {V : X → ℝ} {F G : X → ℂ}
    {S T : Support} {P Q : ℝ → X → ℂ}
public def through (S : Support) (d : ℝ) : Support := ⟨S.cut d,S.finite.mono (fun _ h => (mem_cut.mp h).1)⟩
theorem Orders.hpartial (h : Orders l V S P) (d : ℝ) :
    Transitions l V (∑ t ∈ S.cut d,P t) (S.through d) P := by
  intro r
  have hs : (S.through d).cut r ⊆ S.cut d := fun _ h => (mem_cut.mp h).1
  rw [← Finset.sum_sdiff hs,add_sub_cancel_right]
  refine Estimate.sum fun t ht => ?_
  obtain ⟨ht,hr⟩ := Finset.mem_sdiff.mp ht
  exact h t (mem_cut.mp ht).1 r (lt_of_not_ge fun he => hr (mem_cut.mpr ⟨ht,he⟩))
theorem Orders.product_partial (h : Orders l V S P) (k : Transitions l V G T Q)
    (hv : ∀ᶠ x in l,0 ≤ V x) (ht : 0 ∈ lowerBounds T.set) (d : ℝ) :
    Estimate l V ((∑ t ∈ S.cut d,P t)*G - ∑ p ∈ S.below T d,P p.1 * Q p.2) d := by
  have he : (S.through d).below T d = S.below T d := by
    ext u
    rw [mem_below,mem_below]
    constructor
    · exact fun h => ⟨(mem_cut.mp h.1).1,h.2⟩
    rintro ⟨h₁,h₂,h₃⟩
    exact ⟨mem_cut.mpr ⟨h₁,(le_add_of_nonneg_right (ht h₂)).trans h₃⟩,h₂,h₃⟩
  let f := h.hpartial d
  rw [← he]
  exact f.product k (f.orders hv) (k.orders hv) hv d
end Hilbert16.Transfer.Support
end
end -- module Hilbert16.Flags.FiniteEuler
section -- module Hilbert16.Flags.PhaseSlope
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Expansion Flags Generated TrialSegment
variable {n q : ℕ} {X Y I : Type} {l : Filter X} {x y : X → Point n Y}
  {W f g : X → ℂ} {D E : Tree n Y (q+1)} {V : Tree n Y q} {J : Set Y}
variable (D E : Tree n Y (q+1)) (H : ℝ → (Point n Y → ℂ))
public def eulerTerm (D : Tree n Y (q+1)) (t : ℝ) : (Point n Y → ℂ) := fun z => -(t:ℂ) * (D.next t).root z
public def eulerCoeff (v : ℝ) := ∑ a ∈ D.support.pairs E.support v,eulerTerm D a.1 * (E.next a.2).root
public def incomingTerm (y : X → Point n Y) (W : X → ℂ) (H : ℝ → (Point n Y → ℂ)) (t : ℝ) := weight W (-t) * (H t ∘ y)
theorem incoming_euler (v : ℝ) :
    incomingTerm y W (D.eulerCoeff E) v = ∑ a ∈ D.support.pairs E.support v,
      incomingTerm y W D.eulerTerm a.1 * crossingTerm y W E a.2 := by
  have he : D.eulerCoeff E v ∘ y = ∑ a ∈ D.support.pairs E.support v,
      (D.eulerTerm a.1 ∘ y) * ((E.next a.2).root ∘ y) := by
    ext; simp [eulerCoeff]
  unfold incomingTerm crossingTerm
  rw [he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← ((D.support.mem_pairs E.support).mp ht).2.2,neg_add,← weight_mul]
  exact mul_mul_mul_comm _ _ _ _
theorem eulerCentre (hd : 0 ∈ lowerBounds D.support.set) (he : 0 ∈ lowerBounds E.support.set) :
    D.eulerCoeff E 0 = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  obtain ⟨h₁,h₂,h₃⟩ := (D.support.mem_pairs E.support).mp ht
  have h : t.1 = 0 := by linarith [hd h₁,he h₂]
  ext; simp [eulerTerm,h]
variable {D E}
theorem Crossing.euler (h : Crossing x y W l D) (k : Crossing x y W l E)
    (he : 0 ∈ lowerBounds E.support.set) (hv : ∀ᶠ u in l,0 ≤ (W u).re) (d : ℝ) :
    Expansion.Estimate l (Complex.re ∘ W)
      ((∑ t ∈ D.support.cut d,incomingTerm y W D.eulerTerm t) * (E.root ∘ x) -
        ∑ v ∈ (D.support.plus E.support).cut d,incomingTerm y W (D.eulerCoeff E) v) d := by
  have ho : Support.Orders l (Complex.re ∘ W) D.support (incomingTerm y W D.eulerTerm) := by
    intro t ht c hc
    have hm := Support.Transitions.orders h hv t ht c hc
    have h₁ : incomingTerm y W D.eulerTerm t = (fun _ : X => -(t:ℂ)) * crossingTerm y W D t := by
      ext; simp only [incomingTerm,eulerTerm,crossingTerm,Pi.mul_apply,comp_apply,mul_left_comm]
    rw [h₁]
    exact hm.mul_bounded (.of_forall fun _ => show ‖-(t:ℂ)‖ ≤ ‖-(t:ℂ)‖ from le_rfl)
  have ht := ho.product_partial k hv he d
  rw [Support.below,Finset.sum_biUnion (D.support.disjoint E.support d)] at ht
  simp only [incoming_euler]
  exact ht
end Hilbert16.Transfer.Tree
end
end -- module Hilbert16.Flags.PhaseSlope
section -- module Hilbert16.Flags.PanelTangent
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Expansion Flags Generated TrialSegment
variable {n q : ℕ} {X Y I : Type} {l : Filter X} {x y : X → Point n Y}
  {W f g : X → ℂ} {D E : Tree n Y (q+1)} {V : Tree n Y q} {J : Set Y}
variable (D E : Tree n Y (q+1)) (H : ℝ → Point n Y → ℂ)
public def tangentSupport := Support.origin.union (D.support.union (D.support.plus E.support))
public def tangentCoeff (t : ℝ) := H t + D.eulerCoeff E t
public def tangentAt (x y : X → Point n Y) (W : X → ℂ) (t : ℝ) :=
  incomingTerm y W H t + incomingTerm y W D.eulerTerm t * (E.root ∘ x)
theorem tangentSupport_nonneg (hd : 0 ∈ lowerBounds D.support.set) (he : 0 ∈ lowerBounds E.support.set) :
    0 ∈ lowerBounds (D.tangentSupport E).set := by
  rintro t (rfl|h|⟨u,hu,v,hv,rfl⟩)
  · exact le_rfl
  · exact hd h
  exact add_nonneg (hd hu) (he hv)
theorem euler_off (t : ℝ) (ht : t ∉ (D.support.plus E.support).set) : D.eulerCoeff E t = 0 := by
  rw [eulerCoeff,Support.pairs_empty _ _ ht,Finset.sum_empty]
theorem sum_incoming {S T : Support} (hs : S.set ⊆ T.set) (ho : ∀ t ∉ S.set,H t = 0) (d : ℝ) :
    (∑ t ∈ T.cut d,incomingTerm y W H t) = ∑ t ∈ S.cut d,incomingTerm y W H t := by
  symm
  refine Finset.sum_subset (fun _ h => Support.mem_cut.mpr ⟨hs (Support.mem_cut.mp h).1,(Support.mem_cut.mp h).2⟩)
    fun t ht hu => ?_
  rw [incomingTerm,ho _ (fun h => hu (Support.mem_cut.mpr ⟨h,(Support.mem_cut.mp ht).2⟩))]
  ext; simp
theorem incoming_tangent (ho : ∀ t ∉ D.support.set,H t = 0) (d : ℝ) :
    (∑ t ∈ (D.tangentSupport E).cut d,incomingTerm y W (D.tangentCoeff E H) t) =
      (∑ t ∈ D.support.cut d,incomingTerm y W H t) +
      (∑ t ∈ (D.support.plus E.support).cut d,incomingTerm y W (D.eulerCoeff E) t) := by
  have hh (t : ℝ) : incomingTerm y W (D.tangentCoeff E H) t =
      incomingTerm y W H t + incomingTerm y W (D.eulerCoeff E) t := by
    ext; simp only [incomingTerm,tangentCoeff,Pi.mul_apply,Pi.add_apply,comp_apply,mul_add]
  simp_rw [hh]
  rw [Finset.sum_add_distrib]
  exact congrArg₂ (·+·) (sum_incoming H (T:=D.tangentSupport E) (fun _ h => .inr (.inl h)) ho d)
    (sum_incoming _ (T:=D.tangentSupport E) (fun _ h => .inr (.inr h)) (euler_off _ _) d)
variable {D E H}
theorem Crossing.derivative (h : Crossing x y W l D) (k : Crossing x y W l E)
    (he : 0 ∈ lowerBounds E.support.set) (hv : ∀ᶠ u in l,0 ≤ (W u).re)
    (ho : ∀ t ∉ D.support.set,H t = 0)
    (ht : Support.Transitions l (Complex.re ∘ W) f D.support (tangentAt D E H x y W)) :
    Support.Transitions l (Complex.re ∘ W) f (D.tangentSupport E) (incomingTerm y W (D.tangentCoeff E H)) := by
  intro d
  rw [incoming_tangent D E H ho]
  have hu := (ht d).add (h.euler k he hv d)
  simp only [tangentAt,Finset.sum_add_distrib,← Finset.sum_mul,sub_add_eq_sub_sub,sub_add_sub_cancel] at hu
  rw [sub_add_eq_sub_sub]; exact hu
end Hilbert16.Transfer.Tree
end
end -- module Hilbert16.Flags.PanelTangent
section -- module Hilbert16.Flags.PanelDeriv
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
namespace Panels
variable {P : Panels n Y} {D E : Tree n Y (q+1)} {f : Point n Y → ℂ} {H : ℝ → Point n Y → ℂ}
  {d : Tree n Y q}
theorem Fits.euler (h : P.Fits J D) (k : P.Fits J E) (t : ℝ) :
    D.eulerCoeff E t ∈ P.ring J q := by
  apply (P.ring J q).sum_mem
  intro a _
  refine (P.ring J q).mul_mem ?_ (k.next _).mem
  exact (P.ring J q).mul_mem ⟨_,Fits.constant _,constant_root (-(a.1:ℂ))⟩ (h.next _).mem
theorem Fits.derivative (h : P.Fits J D) (k : P.Fits J E) (he : 0 ∈ lowerBounds E.support.set)
    (hf : f ∈ P.fields (q+1)) (hH : ∀ t,H t ∈ P.ring J q)
    (ho : ∀ t ∉ D.support.set,H t = 0) (hd : P.Fits J d) (hv : d.root = H 0)
    (ht : ∀ p ∈ P.casesAt q,Support.Transitions p.l (Complex.re ∘ p.phase) (f ∘ p.before)
      D.support (D.tangentAt E H p.before p.after p.phase)) :
    ∃ N : Tree n Y (q+1),P.Fits J N ∧ N.root = f ∧
      (0 ∈ lowerBounds D.support.set → 0 ∈ lowerBounds N.support.set ∧ N.next 0 = d) := by
  let S := D.tangentSupport E
  let G := D.tangentCoeff E H
  have hg (t) : G t ∈ P.ring J q := (P.ring J q).add_mem (hH t) (h.euler k t)
  have hh (t) : ∃ v,P.Fits J v ∧ v.root = G t ∧ (t ∉ S.set → v = 0) ∧
      (t = 0 → 0 ∈ lowerBounds D.support.set → v = d) := by
    by_cases hn : t ∈ S.set
    · by_cases ha : t = 0 ∧ 0 ∈ lowerBounds D.support.set
      · rcases ha with ⟨rfl,ha⟩
        refine ⟨d,hd,?_,fun ht => (ht hn).elim,fun _ _ => rfl⟩
        rw [show G 0 = H 0 + D.eulerCoeff E 0 from rfl,D.eulerCentre E ha he,add_zero]
        exact hv
      obtain ⟨v,hv,hv'⟩ := hg t
      exact ⟨v,hv,hv',fun ht => (ht hn).elim,fun ht hd => (ha ⟨ht,hd⟩).elim⟩
    refine ⟨0,Fits.zero,?_,fun _ => rfl,fun ht _ => (hn (.inl ht)).elim⟩
    rw [Tree.zero_root,show G t = H t + D.eulerCoeff E t from rfl,
      ho _ (fun hs => hn (.inr (.inl hs))),D.euler_off E _ (fun hs => hn (.inr (.inr hs))),zero_add]
  choose R hR hr h₀ h₁ using hh
  let N := Tree.step f S R
  refine ⟨N,⟨⟨h₀,fun t => (hR t).legal⟩,hf,?_,fun t => (hR t).checked⟩,rfl,
    fun hv => ⟨D.tangentSupport_nonneg E hv he,h₁ 0 rfl hv⟩⟩
  intro p hp
  have ha := Tree.Crossing.derivative (h.checked.2.1 p hp) (k.checked.2.1 p hp) he
    (p.large.eventually_ge_atTop 0) ho (ht p hp)
  have hu : Tree.crossingTerm p.after p.phase N = Tree.incomingTerm p.after p.phase G := by
    funext t
    change weight _ _ * ((R t).root ∘ p.after) = _
    rw [hr];rfl
  unfold Junction.crosses Tree.Crossing
  rw [hu];exact ha
end Panels
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.PanelDeriv
section -- module Hilbert16.Flags.SecantWeight
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Spectrum Expansion Implicit
variable {X : Type} {l : Filter X} {Z : X → ℂ}
    (hz : Tendsto (Complex.re ∘ Z) l atTop)
variable {a t : ℝ} {s h w v u : X → ℂ}
theorem secant_exp (hs : ((valueGrade hz)).holds a s) (ha : 0 < a) (hh : ((valueGrade hz)).Secant a 0 s 0 h w) :
    ((valueGrade hz)).Secant a 0 s 1 h (Complex.exp ∘ w) := by
  have ht : Rate l (Complex.re ∘ Z) a w := by
    have hv := hh.move ha.le hs
    rw [add_zero,sub_zero] at hv
    exact hv
  have hv := ((ht.decays ha).tendsto hz).norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1)
  have he : ((valueGrade hz)).holds (2*a+0) (Complex.exp ∘ w - 1 - w) := by
    rw [add_zero,two_mul]
    exact ht.product ht (hv.mono fun i hi => (Complex.norm_exp_sub_one_sub_id_le hi).trans_eq (pow_two _))
  refine ⟨((valueGrade hz)).one,hh.slope,?_⟩
  have hu := ((valueGrade hz)).add he hh.error
  rw [sub_zero,sub_add_sub_cancel] at hu
  exact hu
theorem secant_fixed {b : ℝ} (hu : ((valueGrade hz)).holds b u) : ((valueGrade hz)).Secant a b s u 0 u := by
  refine ⟨hu,((valueGrade hz)).zero b,?_⟩
  simp only [sub_self,mul_zero];exact ((valueGrade hz)).zero _
theorem secant_weight (hs : ((valueGrade hz)).holds a s) (ha : 0 < a) (hh : ((valueGrade hz)).Secant a 0 s 0 h (v - Z)) (t : ℝ) :
    ((valueGrade hz)).Secant a t s (weight Z (-t)) (weight Z (-t) * ((fun _ => -(t:ℂ))*h)) (weight v (-t)) := by
  let k := fun _ : X => -(t:ℂ)
  have h₁ : ((valueGrade hz)).Secant a 0 s 0 (k*h) (k*(v-Z)) := by
    simpa only [mul_zero,zero_mul,add_zero] using (secant_fixed hz (Rate.const hz (-(t:ℂ)))).product hh ha.le hs
  have h₂ : ((valueGrade hz)).holds t (weight Z (-t)) :=
    Rate.of_estimate (weight_bound (.of_forall fun _ => le_rfl)) hz
  have h₃ := (secant_fixed hz h₂).product (secant_exp hz hs ha h₁) ha.le hs
  have he : weight Z (-t) * (Complex.exp ∘ (k*(v-Z))) = weight v (-t) := by
    ext i
    simp only [weight,k,Pi.mul_apply,Pi.sub_apply,comp_apply,Complex.ofReal_neg,← Complex.exp_add]
    ring_nf
  rwa [add_zero,mul_one,zero_mul,add_zero,he] at h₃
theorem secant_scale (hs : ((valueGrade hz)).holds a s) (ha : 0 < a) (hh : ((valueGrade hz)).Secant a 0 s 0 h (v-Z))
    (hv : Expansion.Estimate l (Complex.re ∘ v) u t) : ((valueGrade hz)).holds t u := by
  have ht : Rate l (Complex.re ∘ Z) a (v-Z) := by
    have he := hh.move ha.le hs
    rw [add_zero,sub_zero] at he
    exact he
  have he := ((ht.decays ha).tendsto hz).norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1)
  obtain ⟨C,hC⟩ := hv
  apply Rate.of_estimate _ hz
  refine ⟨C+|t|,?_⟩
  filter_upwards [hC,he] with i hx hi
  apply hx.trans
  rw [Real.exp_le_exp]
  have h₁ : |(v i).re - (Z i).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hi
  have h₂ := neg_le_of_abs_le (show |t*((v i).re-(Z i).re)| ≤ |t| from by
    rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) h₁)
  simp only [comp_apply]
  linarith
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.SecantWeight
section -- module Hilbert16.Flags.Perturb
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Spectrum Expansion Implicit
variable {X : Type} {l : Filter X} {Z : X → ℂ}
    (hz : Tendsto (Complex.re ∘ Z) l atTop)
variable {n q : ℕ} {Y : Type} {S : Support} {J : Set Y} {D E : Tree n Y (q+1)}
    {x y : X → Point n Y} {H : ℝ → Point n Y → ℂ} {K : Point n Y → ℂ}
public structure Perturb (x y : X → Point n Y) (D E : Tree n Y (q+1)) (K : Point n Y → ℂ)
    (H : ℝ → Point n Y → ℂ) (b a : ℝ) where
  phase : X → ℂ
  before : X → Point n Y
  after : X → Point n Y
  s : X → ℂ
  t : X → ℂ
  cancel : t*s = 1
  close : ((valueGrade hz)).holds a s
  back : ((valueGrade hz)).holds (-a) t
  loss : b ≤ 0
  pivot : ((valueGrade hz)).Secant (a+b) 0 s 0 (E.root ∘ x) (phase-Z)
  parent : ((valueGrade hz)).Secant a b s (D.root ∘ x) (K ∘ x) (D.root ∘ before)
  child : ∀ v ∈ D.support.set,((valueGrade hz)).Secant a 0 s ((D.next v).root ∘ y) (H v ∘ y) ((D.next v).root ∘ after)
  crossed : Tree.Crossing before after phase l D
variable {hz} {a b : ℝ} (p : Perturb hz x y D E K H b a)
theorem Perturb.term (ha : 0 < a+b) {v : ℝ} (hv : v ∈ D.support.set) :
    ((valueGrade hz)).Secant (a+b) v p.s (Tree.crossingTerm y Z D v) (D.tangentAt E H x y Z v)
      (Tree.crossingTerm p.after p.phase D v) := by
  have hs := ((valueGrade hz)).weaken p.close (show a+b ≤ a by linarith [p.loss])
  let k := p.child v hv
  have hc : ((valueGrade hz)).Secant (a+b) 0 p.s ((D.next v).root ∘ y) (H v ∘ y) ((D.next v).root ∘ p.after) :=
    ⟨k.base,k.slope,((valueGrade hz)).weaken k.error (by linarith [p.loss])⟩
  have he := (secant_weight hz hs ha p.pivot v).product hc ha.le hs
  have h : D.tangentAt E H x y Z v = weight Z (-v)*(H v ∘ y) +
      weight Z (-v)*((fun _ => -(v:ℂ))*(E.root ∘ x))*((D.next v).root ∘ y) := by
    ext; simp only [Tree.tangentAt,Tree.incomingTerm,Tree.eulerTerm,Pi.add_apply,Pi.mul_apply,comp_apply];ring
  rw [add_zero,← h] at he
  exact he
include p in
theorem Perturb.cut (ha : 0 < a+b) {e c : ℝ} (he : e ∈ lowerBounds D.support.set) (hb : e ≤ b)
    (hc : c ≤ a+(e+2*b)) (hD : Tree.Crossing x y Z l D) :
    ((valueGrade hz)).holds c (K ∘ x - ∑ v ∈ D.support.cut c,D.tangentAt E H x y Z v) := by
  let T := D.support.cut (a+c)
  have hu := Grade.Secant.sum T (fun t ht =>
    (p.term ha (Support.mem_cut.mp ht).1).weaker (he (Support.mem_cut.mp ht).1))
  have h₀ : e+2*b ≤ e := by linarith [p.loss]
  have hw : ((valueGrade hz)).Secant a (e+2*b) p.s (∑ t ∈ T,Tree.crossingTerm y Z D t)
      (∑ t ∈ T,D.tangentAt E H x y Z t) (∑ t ∈ T,Tree.crossingTerm p.after p.phase D t) :=
    ⟨((valueGrade hz)).weaken hu.base h₀,((valueGrade hz)).weaken hu.slope h₀,((valueGrade hz)).weaken hu.error (by linarith)⟩
  have hv := (p.parent.weaker (h₀.trans hb)).minus hw
  have hs := ((valueGrade hz)).weaken p.close (show a+b ≤ a by linarith [p.loss])
  have ht := hv.precision p.back p.cancel (Rate.of_estimate (hD (a+c)) hz)
    (secant_scale hz hs ha p.pivot (p.crossed (a+c))) hc
  exact Response.QuotientEstimate.shorten hz (le_add_of_nonneg_left (show 0 ≤ a by linarith [p.loss])) ht (fun _ hv => (p.term ha hv).slope)
theorem perturbed_transition (hD : Tree.Crossing x y Z l D)
    (hp : ∀ᶠ a in atTop,Nonempty (Perturb hz x y D E K H b a)) :
    Support.Transitions l (Complex.re ∘ Z) (K ∘ x) D.support (D.tangentAt E H x y Z) := by
  intro r
  obtain ⟨c,hc,hgap⟩ := D.support.right_gap r
  obtain ⟨e,he⟩ := D.support.finite.bddBelow
  obtain ⟨a,⟨p⟩,ha,he'⟩ := (hp.and ((eventually_gt_atTop (-b)).and (eventually_ge_atTop (c-(min b e+2*b))))).exists
  have ht := p.cut (by linarith) (fun _ h => (min_le_right b e).trans (he h)) (min_le_left b e)
    (sub_le_iff_le_add.mp he') hD
  rw [hgap] at ht
  exact ⟨0,by simpa only [zero_sub,neg_mul] using ht r hc⟩
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Perturb
section -- module Hilbert16.Flags.PanelMotion
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
namespace Panels
variable (P : Panels n Y) (J : Set Y) (v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ)
    (u : (Y → ℂ) → Y → ℂ)
public def Differentiates (q : ℕ) := ∀ D : Tree n Y q,P.Fits J D → ∃ E : Tree n Y q,
  P.Fits J E ∧ E.root = v q D.root ∧ (D.Clean → E.Clean ∧ E.centerValue = u D.centerValue ∧ Central v D E)
public structure Variations (q : ℕ) where
  speed : Tree n Y (q+1)
  regular : 0 ∈ lowerBounds speed.support.set
  fits : P.Fits J speed
  zero : v q 0 = 0
  stable : ∀ f ∈ P.ring J (q+1),v (q+1) f ∈ P.fields (q+1)
  varies : ∀ p ∈ P.casesAt q,∀ D : Tree n Y (q+1),P.Fits J D → ∃ b,∀ᶠ a in atTop,
    Nonempty (Perturb p.large p.before p.after D speed (v (q+1) D.root)
      (fun t => v q (D.next t).root) b a)
variable {P J v u}
theorem Differentiates.ring (h : P.Differentiates J v u q) {f : Point n Y → ℂ}
    (hf : f ∈ P.ring J q) : v q f ∈ P.ring J q := by
  obtain ⟨D,hD,rfl⟩ := hf
  obtain ⟨E,hE,he,_⟩ := h D hD
  exact ⟨E,hE,he⟩
theorem Differentiates.step (h : P.Differentiates J v u q) (R : P.Variations J v q) :
    P.Differentiates J v u (q+1) := by
  intro D hD
  obtain ⟨d,hd,hr,hc⟩ := h _ (hD.next 0)
  have he (t) (ht : t ∉ D.support.set) : v q (D.next t).root = 0 := by
    rw [hD.legal.unroll.1 t ht,Tree.zero_root,R.zero]
  have hx (p) (hp : p ∈ P.casesAt q) := perturbed_transition (hD.checked.2.1 p hp)
    (R.varies p hp D hD).choose_spec
  obtain ⟨N,hN,hf,hn⟩ := hD.derivative R.fits R.regular (R.stable _ hD.mem)
    (fun t => h.ring (hD.next t).mem) he hd hr hx
  refine ⟨N,hN,hf,fun hv => ?_⟩
  obtain ⟨hw,ht⟩ := hn hv.1
  obtain ⟨ha,hb,hj⟩ := hc hv.2
  refine ⟨⟨hw,ht.symm ▸ ha⟩,?_,ht.symm ▸ hr,ht.symm ▸ hj⟩
  change (N.next 0).centerValue = u (D.next 0).centerValue
  rwa [ht]
theorem differentiate (h : P.Differentiates J v u 0)
    (R : ∀ s < q,Nonempty (P.Variations J v s)) : P.Differentiates J v u q := by
  induction q with
  | zero => exact h
  | succ q ih =>
    obtain ⟨r⟩ := R q (Nat.lt_succ_self q)
    exact (ih (fun s h => R s (Nat.lt_succ_of_lt h))).step r
end Panels
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.PanelMotion
section -- module Hilbert16.Flags.PanelStep
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
namespace Panels
variable (P Q : Panels n Y) (J K : Set Y) (q : ℕ)
public def PositiveRow : {q : ℕ} → Tree n Y q → Prop
  | 0,_ => True
  | _+1,D => 0 ∈ lowerBounds D.support.set
public def Transports : Prop := ∀ D : Tree n Y q,P.Fits J D → ∃ E : Tree n Y q,
  Q.Fits K E ∧ E.root = D.root ∧ (PositiveRow D → PositiveRow E) ∧
    (D.Clean → E.Clean ∧ E.centerValue = D.centerValue ∧ Central (fun _ => id) D E)
public structure Interface where
  pivot : Tree n Y (q+1)
  regular : pivot.Clean
  fits : P.Fits J pivot
  array : Tree n Y (q+1) → ScalarArray ((Point n Y) → ℂ)
  start : ∀ D,P.Fits J D → array D 0 0 = (D.next 0).root
  jets : ∀ D,P.Fits J D → ∀ t k,array D t k ∈ P.ring J q
  inverse : (array pivot 0 1)⁻¹ ∈ P.ring J q
  across : ∀ p ∈ Q.casesAt q,∃ (z : p.ι → (Point n Y)) (d : p.ι → ℂ),
      PivotExchange p.before z p.after p.large d pivot (array pivot) ∧
      ∀ D,P.Fits J D → Exchange p.before z p.after p.large d D (array D)
variable {P Q J K q}
theorem Transports.rings (h : P.Transports Q J K q) : P.ring J q ≤ Q.ring K q := by
  rintro f ⟨D,hD,rfl⟩
  obtain ⟨E,hE,he,_⟩ := h D hD
  exact ⟨E,hE,he⟩
theorem Transports.step (h : P.Transports Q J K q)
    (hk : K ⊆ J) (hu : P.fields (q+1) ≤ Q.fields (q+1)) (R : P.Interface Q J q) :
    P.Transports Q J K (q+1) := by
  intro D hD
  obtain ⟨d,hd,hr,_,hc⟩ := h _ (hD.next 0)
  obtain ⟨N,hN,hL,hT,hE,hx⟩ := assemble (P:=Q.Fits K) R.pivot D (P.ring J q)
    (R.jets _ R.fits) R.inverse (R.jets D hD) R.regular (R.fits.legal.restrict hk) (hD.legal.restrict hk)
    hd (hr.trans (R.start D hD).symm) (fun _ h => h.legal) Fits.zero (fun _ hm => h.rings hm)
  refine ⟨N,⟨hL,by rw [hN]; exact hu hD.root,?_,fun t => (hT t).checked⟩,hN,fun hh => (hE hh).2,?_⟩
  · intro p hp
    obtain ⟨z,e,hp,hv⟩ := R.across p hp
    exact hx hp (hv D hD)
  intro hv
  obtain ⟨hw,he⟩ := hE hv.1
  obtain ⟨hd,hf,hj⟩ := hc hv.2
  refine ⟨⟨he,hw.symm ▸ hd⟩,?_,hw.symm ▸ hr,hw.symm ▸ hj⟩
  change (N.next 0).centerValue = (D.next 0).centerValue
  rwa [hw]
theorem carry (hk : K ⊆ J) (hu : ∀ s ≤ q,P.fields s ≤ Q.fields s)
    (R : ∀ s < q,Nonempty (P.Interface Q J s)) : P.Transports Q J K q := by
  induction q with
  | zero =>
    exact fun D h => ⟨D,⟨h.legal.restrict hk,hu 0 le_rfl h.root⟩,rfl,id,fun hc => ⟨hc,rfl,trivial⟩⟩
  | succ q ih =>
    obtain ⟨r⟩ := R q (Nat.lt_succ_self q)
    exact (ih (fun s h => hu s (Nat.le_succ_of_le h)) (fun s h => R s (Nat.lt_succ_of_lt h))).step
      hk (hu _ le_rfl) r
end Panels
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.PanelStep
section -- module Hilbert16.Flags.PanelTrial
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
open TrialSegment Implicit
namespace Panels
variable {P Q : Panels n Y} {v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ}
    {u : (Y → ℂ) → Y → ℂ} {U : Tree n Y (q+1)}
public def jets (v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ) (U : Tree n Y (q+1)) :
    ScalarArray (Point n Y → ℂ) :=
  fun t k x => ((v q)^[k] (U.next t.head).root) x / (k.factorial:ℂ)
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
@[simp] theorem jets_zero : jets v U 0 0 = (U.next 0).root := by
  ext; simp [jets]
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
@[simp] theorem jets_one : jets v U 0 1 = v q (U.next 0).root := by
  ext; simp [jets]
theorem Differentiates.iterated (h : P.Differentiates J v u q) {f : Point n Y → ℂ} (hf : f ∈ P.ring J q) (k : ℕ) :
    (v q)^[k] f ∈ P.ring J q := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [iterate_succ_apply']; exact h.ring ih
theorem Differentiates.jets (h : P.Differentiates J v u q) (hU : P.Fits J U) (t : Exponent 1) (k : ℕ) :
    Panels.jets v U t k ∈ P.ring J q := by
  let z : ℂ := (k.factorial:ℂ)⁻¹
  have hk := h.iterated (hU.next t.head).mem k
  have hs : (fun _ : Point n Y => z) ∈ P.ring J q := ⟨_,Fits.constant _,constant_root z⟩
  have he : Panels.jets v U t k = (v q)^[k] (U.next t.head).root * (fun _ => z) := by
    ext; exact div_eq_mul_inv ..
  rw [he];exact (P.ring J q).mul_mem hk hs
public structure Trial (P : Panels n Y) (J : Set Y) (q : ℕ)
    (v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ) (p : Junction n Y) where
  path : p.ι → ℝ → Point n Y
  distance : p.ι → ℂ
  old : {p with after := fun i => path i 1} ∈ P.casesAt q
  initial : (fun i => path i 0) =ᶠ[p.l] p.after
  smooth : ∀ f ∈ P.ring J q,∀ᶠ t in zone p.l,DifferentiableAt ℝ (f ∘ path t.1) t.2
  slow : ∀ f ∈ P.ring J q,StripRate p.l (Complex.re ∘ p.phase) 0 (fun i => f ∘ path i)
  defect : ∀ f ∈ P.ring J q,∀ a,StripRate p.l (Complex.re ∘ p.phase) a
    (fun i t => deriv (f ∘ path i) t - distance i * v q f (path i t))
variable {p : Junction n Y} (h : P.Differentiates J v u q) (a : P.Trial J q v p)
public def Trial.track (hU : P.Fits J U) (t : ℝ) :
    ScalarTrack p.large (pullAt p.after) t a.distance (lowerTerms U (fun i => a.path i 1)) (jets v U) where
  values := fun k i => (v q)^[k] (U.next t).root ∘ a.path i
  valid := by
    have hm := h.iterated (hU.next t).mem
    refine ⟨fun k => a.smooth _ (hm k),fun k => a.slow _ (hm k),fun k b => ?_⟩
    simp only [iterate_succ_apply']
    exact a.defect _ (hm k) b
  child := by
    intro k b; apply Rate.zero
    filter_upwards [a.initial] with i hi
    change ((v q)^[k] (U.next t).root) (a.path i 0) / (k.factorial:ℂ) -
      ((v q)^[k] (U.next t).root) (p.after i) / (k.factorial:ℂ) = 0
    rw [hi,sub_self]
  parent := fun _ => Rate.zero (.of_forall fun _ => sub_self _)
end Panels
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.PanelTrial
section -- module Hilbert16.Flags.TrialInterface
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
open TrialSegment Implicit
namespace Panels
variable {P Q : Panels n Y} {v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ}
    {u : (Y → ℂ) → Y → ℂ} {U : Tree n Y (q+1)}
public def Trial.simple {p : Junction n Y} (a : P.Trial J q v p) (U : Tree n Y (q+1)) :=
  (∀ b,Rate p.l (Complex.re ∘ p.phase) b (U.root ∘ p.before)) ∧
  (∀ b,Rate p.l (Complex.re ∘ p.phase) b ((U.next 0).root ∘ p.after)) ∧
  ∃ c : ℂ,c ≠ 0 ∧ Tendsto (uncurry (fun i => v q (U.next 0).root ∘ a.path i)) (zone p.l) (𝓝 c)
variable {p : Junction n Y} (h : P.Differentiates J v u q) (a : P.Trial J q v p) (hU : P.Fits J U)
include h hU
theorem Trial.exchange : Exchange p.before (fun i => a.path i 1) p.after p.large a.distance U (jets v U) :=
  ⟨hU.checked.2.1 _ a.old,fun t => ⟨a.track h hU t⟩⟩
theorem Trial.pivot (he : a.simple U) :
    PivotExchange p.before (fun i => a.path i 1) p.after p.large a.distance U (jets v U) := by
  obtain ⟨hp,hz,c,hc,ht⟩ := he
  exact ⟨a.exchange h hU,hp,by rwa [jets_zero],a.track h hU 0,c,hc,ht⟩
theorem interface_of_trials (hc : U.Clean) (hi : (v q (U.next 0).root)⁻¹ ∈ P.ring J q)
    (ht : ∀ p ∈ Q.casesAt q,∃ a : P.Trial J q v p,a.simple U) :
    Nonempty (P.Interface Q J q) := by
  refine ⟨U,hc,hU,jets v,fun _ _ => jets_zero,fun _ hD => h.jets hD,by rwa [jets_one],?_⟩
  intro p hp
  obtain ⟨a,ha⟩ := ht p hp
  exact ⟨fun i => a.path i 1,a.distance,a.pivot h hU ha,fun _ hd => a.exchange h hd⟩
end Panels
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.TrialInterface
section -- module Hilbert16.Flags.PanelTravel
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
public structure Visits (P : Panels n Y) (J : Set Y) : Prop where
  near : ∀ i F,F ∈ P.ring J (i.val+1) → T.NearRow i (F ∘ X (i.val+1))
  narrow : ∀ (i : Fin (n+1)) (D : Tree n Y (i.val+1)),P.Fits J D →
    Tree.Crossing (X (i.val+1)) (X i.val) (W i) (T.narrow i 0) D
  ends : ∃ K ⊆ J,T.Endpoints X K
  phase : T.Similar W
variable {T W X} {P : Panels n Y}
theorem Visits.travel (h : T.Visits W X P J) (hf : P.Fits J D) (b : q ≤ n+1) :
    T.Travel W X D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    exact ⟨h.near (top b) D.root hf.mem,fun t => ih (hf.next t) _,h.narrow (top b) D hf⟩
public def TravelsIndividually (T : L.Moving m A B U p drift)
    (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y) (P : Panels n Y) (J : Set Y) :=
  ∀ᶠ a in m,∃ d,((T.D a).moving.delay d).Visits (fun i t => W i (a,t.2))
    (fun q t => X q (a,t.2)) P J
theorem Visits.traversal (h : T.Visits W X P J) (hi : T.TravelsIndividually W X P J)
    (hw : T.Weights W) (hs : ∀ᶠ x in T.points 0 (T.zone 0),(X 0 x).1 0 = T.Z 0 x)
    {D : Tree n Y (n+1)} (hf : P.Fits J D) : T.Traversal W X J D := by
  refine ⟨hf.legal,h.travel hf le_rfl,h.ends,h.phase,hw,?_,hs⟩
  filter_upwards [hi] with a ha
  obtain ⟨d,ha⟩ := ha
  obtain ⟨K,hK,he⟩ := ha.ends
  exact (T.D a).selections_delayed d _ (fun q z => X q (a,z)) hf.legal (ha.travel hf le_rfl) hK he ha.phase
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.PanelTravel
section -- module Hilbert16.Flags.Differentiate.Charge
noncomputable section
open Set Filter Function Topology Complex
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (v : Point n Y) {J : Set Y}
public def velocityExponent (h : q ≤ n+1) (j : Fin (n+1)) : Exponent q :=
  toLex fun u => -L.coeff j (down h u)
public def scaleAtom (h : q ≤ n+1) (j : Fin (n+1)) := Tree.atom h (L.velocityExponent h j) (Complex.exp ∘ bg j)
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma velocity_charge (h : q ≤ n+1) (j : Fin (n+1)) (hj : j.val ≤ q) (hd : L.dep j) (w : Point n Y) :
    -charge (fun k (z : Point n Y) => z.1 (down h k)) (L.velocityExponent h j) w =
      ∑ k,(L.coeff j k : ℂ)*w.1 k := by
  cases q with
  | zero => have ht := L.child_lt hd; omega
  | succ q =>
    have he : -charge (fun k (z : Point n Y) => z.1 (down h k)) (L.velocityExponent h j) w =
        ∑ k ∈ Finset.Iic (top h),(L.coeff j k : ℂ)*w.1 k := by
      rw [charge,← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun u _ => down h u) (fun u _ => Finset.mem_Iic.mpr (down_le h u)) ?_ ?_ ?_
      · intro u _ v _ he
        have ht := congrArg Fin.val he
        simp only [down_val] at ht
        exact Fin.ext (by omega)
      · intro k hk
        obtain ⟨u,hu⟩ := down_exists h (Finset.mem_Iic.mp hk)
        exact ⟨u,Finset.mem_univ _,hu⟩
      intro u _
      change -((-L.coeff j (down h u)) • w.1 (down h u)) = _
      simp [Complex.real_smul]
    rw [he]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    have hz : L.coeff j k = 0 := by
      by_contra hn
      have ht := (L.coeff_le_child hn).trans_lt (L.child_lt hd)
      apply hk
      apply Finset.mem_Iic.mpr
      change k.val ≤ q
      omega
    simp [hz]
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma scaleAtom_read (h : q ≤ n+1) {j : Fin (n+1)} (hj : j.val ≤ q) (hd : L.dep j) {w : Point n Y}
    (hw : L.Balanced bg w) : (L.scaleAtom bg h j).root w = w.1 j := by
  rw [scaleAtom,Tree.atom_root,Tree.atomFn]
  change Complex.exp (-charge _ (L.velocityExponent h j) w) * Complex.exp (bg j w.2) = _
  rw [L.velocity_charge h j hj hd,← Complex.exp_add]
  exact (hw j hd).symm
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Differentiate.Charge
section -- module Hilbert16.Flags.Differentiate.Velocity
noncomputable section
open Set Filter Function Topology Complex
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (v : Point n Y) {J : Set Y}
public def scalarAtom (h : q ≤ n+1) (a : ℂ) := Tree.atom h 0 (fun _ : Y => a)
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
@[simp] lemma scalarAtom_read (h : q ≤ n+1) (a : ℂ) (w : Point n Y) :
    (scalarAtom h a).root w = a := by simp [scalarAtom,Tree.atom_root,Tree.atomFn]
public def velocityTree (h : q ≤ n+1) (j : Fin (n+1)) : Tree n Y q :=
  if L.dep j then (L.scaleAtom bg h j).product
    ((Tree.sum Finset.univ (fun k : Fin (n+1) => (scalarAtom h (L.coeff j k)).product
      (if k < j then velocityTree h k else 0))).plus (Tree.atom h 0 (fun y => fderiv ℂ (bg j) y v.2)))
  else scalarAtom h (v.1 j)
termination_by j.val
omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
theorem velocityTree_read (h : q ≤ n+1) (j : Fin (n+1)) (hj : j.val ≤ q) {w : Point n Y}
    (hw : L.Balanced bg w) : (L.velocityTree bg v h j).root w = L.flow bg v j w := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [velocityTree,flow]
    by_cases hd : L.dep j
    · simp only [if_pos hd,Tree.product_root,Tree.plus_root,Tree.sum_root,Pi.mul_apply,Pi.add_apply,
        Finset.sum_apply,L.scaleAtom_read bg h hj hd hw,scalarAtom_read,Tree.atom_root,Tree.atomFn]
      simp only [ofAdd_zero,map_one,Pi.one_apply,one_mul]
      refine congrArg (fun z => w.1 j * (z+fderiv ℂ (bg j) w.2 v.2)) (Finset.sum_congr rfl fun k _ => ?_)
      by_cases hk : k < j
      · rw [if_pos hk,if_pos hk,ih k hk (by omega)]
      simp [hk]
    simp only [if_neg hd,scalarAtom_read]
/-- The finite algebra needed to represent velocities. -/
public inductive BuiltAtoms (h : q ≤ n+1) (J : Set Y) : Tree n Y q → Prop
  | zero : BuiltAtoms h J 0
  | atom (a : Exponent q) {g : Y → ℂ} : AnalyticOnNhd ℂ g J → BuiltAtoms h J (Tree.atom h a g)
  | product {D E} : BuiltAtoms h J D → BuiltAtoms h J E → BuiltAtoms h J (D.product E)
  | plus {D E} : BuiltAtoms h J D → BuiltAtoms h J E → BuiltAtoms h J (D.plus E)
  | sum {V : Fin (n+1) → Tree n Y q} : (∀ i,BuiltAtoms h J (V i)) → BuiltAtoms h J (Tree.sum Finset.univ V)
omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma BuiltAtoms.scalar (h : q ≤ n+1) (a : ℂ) : BuiltAtoms h J (scalarAtom h a) :=
  .atom 0 (fun _ _ => analyticAt_const)
omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
theorem velocityTree_built (h : q ≤ n+1) (hg : ∀ j,L.dep j → AnalyticOnNhd ℂ (bg j) J) (j : Fin (n+1)) :
    BuiltAtoms h J (L.velocityTree bg v h j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [velocityTree]
    split
    · rename_i hd
      refine .product (.atom _ (fun x hx => (hg j hd x hx).cexp)) (.plus (.sum (fun k => ?_)) (.atom 0 (fun x hx => ?_)))
      · refine .product (.scalar ..) ?_
        split
        · exact ih k ‹_›
        exact .zero
      exact ((ContinuousLinearMap.apply ℂ ℂ v.2).analyticAt _).comp (hg j hd x hx).fderiv
    exact .scalar ..
omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
theorem BuiltAtoms.legal {h : q ≤ n+1} {D : Tree n Y q} (hd : BuiltAtoms h J D) : D.Legal J := by
  induction hd with
  | zero => exact Tree.legal_zero J
  | atom t ha => exact Tree.legal_atom _ t ha
  | product _ _ h k => exact h.product k
  | plus _ _ h k => exact Tree.legal_sum _ (by intro i _; cases i <;> assumption)
  | sum _ h => exact Tree.legal_sum _ (fun i _ => h i)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Differentiate.Velocity
section -- module Hilbert16.Flags.Differentiate.Tree
noncomputable section
open Set Filter Function Topology Complex
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (v : Point n Y) {J : Set Y}
public def velocityFactor (h : q+1 ≤ n+1) (t : ℝ) : Tree n Y q :=
  (scalarAtom ((Nat.le_succ _).trans h) (-t)).product (L.velocityTree bg v ((Nat.le_succ _).trans h) (top h))
public def speedBranch (h : q+1 ≤ n+1) (D D' : Tree n Y q) (t : ℝ) :=
  if t = 0 then D' else D'.plus ((L.velocityFactor bg v h t).product D)
public def differentiatedTree : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Tree n Y q
  | 0,.pair F,_ => .pair (fun σ y => fderiv ℂ (F σ) y v.2)
  | _+1,.step F S H,h => .step (Response.sense L bg v F) S fun t =>
    if t ∈ S.set then L.speedBranch bg v h (H t) (differentiatedTree (H t) ((Nat.le_succ _).trans h)) t else 0
variable {D E : Tree n Y (q+1)} {h : q+1 ≤ n+1}
omit [IsScalarTower ℝ ℂ Y] in
@[simp] theorem differentiatedTree_root (h : q+1 ≤ n+1) (D : Tree n Y (q+1)) :
    (L.differentiatedTree bg v D h).root = Response.sense L bg v D.root := by cases D; rfl
omit [IsScalarTower ℝ ℂ Y] in
@[simp] theorem differentiatedTree_support (h : q+1 ≤ n+1) (D : Tree n Y (q+1)) :
    (L.differentiatedTree bg v D h).support = D.support := by cases D; rfl
omit [IsScalarTower ℝ ℂ Y] in
theorem differentiatedTree_next (h : q+1 ≤ n+1) (D : Tree n Y (q+1)) (t : ℝ) :
    (L.differentiatedTree bg v D h).next t =
      if t ∈ D.support.set then L.speedBranch bg v h (D.next t) (L.differentiatedTree bg v (D.next t) ((Nat.le_succ _).trans h)) t
      else 0 := by cases D; rfl
omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma velocityFactor_built (h : q+1 ≤ n+1) (hg : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J) (t : ℝ) :
    BuiltAtoms ((Nat.le_succ _).trans h) J (L.velocityFactor bg v h t) :=
  .product (.scalar ..) (L.velocityTree_built bg v _ hg _)
omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma speedBranch_read (h : q+1 ≤ n+1) (D D' : Tree n Y q) (t : ℝ) {w : Point n Y} (hw : L.Balanced bg w) :
    (L.speedBranch bg v h D D' t).root w = D'.root w + (-(t:ℂ) * L.flow bg v (top h) w) * D.root w := by
  unfold speedBranch
  split
  · rename_i ht; simp [ht]
  rw [Tree.plus_root,Tree.product_root,velocityFactor,Tree.product_root,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,
    scalarAtom_read,L.velocityTree_read bg v ((Nat.le_succ q).trans h) (top h) le_rfl hw]
omit [IsScalarTower ℝ ℂ Y] in
theorem differentiatedTree_legal {D : Tree n Y q} (h : q ≤ n+1)
    (hg : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J) (hD : D.Legal J) : (L.differentiatedTree bg v D h).Legal J := by
  induction D with
  | pair F => exact fun σ x hx => ((ContinuousLinearMap.apply ℂ ℂ v.2).analyticAt _).comp (hD σ x hx).fderiv
  | step F S H ih =>
    refine ⟨fun t ht => if_neg ht,fun t => ?_⟩
    change Tree.Legal J (if t ∈ S.set then _ else 0)
    split
    · have hA := ih t ((Nat.le_succ _).trans h) (hD.2 t)
      have hB := (L.velocityFactor_built bg v h hg t).legal.product (hD.2 t)
      unfold speedBranch
      split
      · exact hA
      exact Tree.legal_sum _ (by intro i _;cases i <;> assumption)
    exact Tree.legal_zero _
omit [IsScalarTower ℝ ℂ Y] in
theorem differentiatedTree_clean {D : Tree n Y q} (h : q ≤ n+1) (hD : D.Clean) :
    (L.differentiatedTree bg v D h).Clean := by
  induction D with
  | pair F =>
    change F false = F true at hD
    change (fun x => fderiv ℂ (F false) x v.2) = (fun x => fderiv ℂ (F true) x v.2)
    rw [hD]
  | step F S H ih =>
    refine ⟨hD.1,?_⟩
    rw [differentiatedTree_next]
    split
    · rw [speedBranch,if_pos rfl]
      exact ih 0 _ hD.2
    exact Tree.clean_zero
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Differentiate.Tree
section -- module Hilbert16.Flags.Differentiate.Frozen
noncomputable section
open Function Set Filter Topology Complex
open scoped Classical ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {M A : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {J : Set (ι→ℂ)}
  {i : Fin (n+1)} {F : Point n (ι→ℂ) → ℂ} {D E : Tree n (ι→ℂ) q} {h : q ≤ n+1}
lemma Fixed.widen (hh : L.Fixed M) (hA : M ≤ A) : L.Fixed A :=
  ⟨hh.large.trans hA,fun _ hj => (hh.lower _ hj).trans (mul_le_mul_of_nonneg_right hA (L.coeff_pos hj).le),
    fun _ hj => (hh.upper _ hj).trans hA,fun _ hj k =>
      (hh.signed _ hj k).trans (mul_le_mul_of_nonneg_right hA (L.coeff_pos hj).le)⟩
variable (L M y bg)
public structure FreezeContext : Prop where
  fixed : L.Fixed M
  analytic : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y)
  symm : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w)
public def FrozenOn (i : Fin (n+1)) (F : Point n (ι→ℂ) → ℂ) :=
  ∃ S,∀ A ≥ M,L.RowFreezes bg y A i F S
public def FrozenTree : {q : ℕ} → Tree n (ι→ℂ) q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => L.FrozenOn M y bg (top h) D.root ∧ ∀ t,FrozenTree (D.next t) ((Nat.le_succ _).trans h)
variable {L M y bg}
lemma FrozenOn.late (hf : L.FrozenOn M y bg i F) : ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A i F S := by
  obtain ⟨S,hS⟩ := hf
  exact ⟨S,(eventually_ge_atTop M).mono hS⟩
lemma FreezeContext.widen (hc : L.FreezeContext M y bg) (ha : M ≤ A) : L.FreezeContext A y bg :=
  ⟨hc.fixed.widen ha,hc.analytic,hc.symm⟩
lemma FrozenOn.widen (hf : L.FrozenOn M y bg i F) (ha : M ≤ A) : L.FrozenOn A y bg i F :=
  hf.imp fun _ hs B hb => hs B (ha.trans hb)
lemma FrozenTree.widen (hf : L.FrozenTree M y bg D h) (ha : M ≤ A) : L.FrozenTree A y bg D h := by
  induction q with
  | zero => trivial
  | succ _ ih => exact ⟨hf.1.widen ha,fun t => ih (hf.2 t)⟩
theorem FreezingSinceTree.frozenTree [l.NeBot] {k : ℕ} (hf : L.FreezingSinceTree k A bg J D h)
    (hJ : J ∈ 𝓝 (lift y)) (hc : L.FreezeContext M y bg) (ha : A ≤ M) : L.FrozenTree M y bg D h := by
  induction q with
  | zero => trivial
  | succ _ ih =>
    obtain ⟨S,_,hs⟩ := hf.1
    exact ⟨⟨S,fun B hb => FreezingTestSince.rowFreezes (hs B (ha.trans hb)) hJ hc.analytic hc.symm hc.fixed hb⟩,fun t => ih (hf.2 t)⟩
theorem FrozenTree.row (hd : L.FrozenTree M y bg D h) (v : List ℝ) (hv : v.length+i.val+1 = q) :
    L.FrozenOn M y bg i (D.rows v) := by
  induction q generalizing v with
  | zero => omega
  | succ q ih =>
    cases D with | step F S H =>
      cases v with
      | nil =>
        have hi : i = top h := Fin.ext (by simpa [top] using hv)
        rw [hi];exact hd.1
      | cons t v =>
        apply ih (hd.2 t) v
        rw [List.length_cons] at hv
        omega
theorem FrozenTree.frozenRows {D : Tree n (ι→ℂ) (n+1)} (hd : L.FrozenTree M y bg D le_rfl) :
    L.FrozenRows bg y D := fun i v h => (hd.row (i:=i) v (by omega)).late
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Differentiate.Frozen
section -- module Hilbert16.Flags.ResponseCoordinates
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
namespace Orders
include hu
theorem tuple {I : Type} [Fintype I] {f : I → ι → X → Y}
    (h : ∀ j, Orders l U a n x (f j)) : Orders l U a n x (fun i z j => f j i z) := by
  classical
  let L := fun i => ContinuousLinearMap.single ℝ (fun _ : I => Y) i
  have hh := sum hu Finset.univ (fun j _ => (h j).linear hu (L j))
  refine hh.congr (.of_forall fun i => .of_forall fun w => ?_)
  ext j
  simp [L,Pi.single_apply]
theorem pair {g : ι → X → E} (h : Orders l U a n x f) (hg : Orders l U a n x g) :
    Orders l U a n x (fun i z => (f i z,g i z)) := by
  refine ((h.linear hu (ContinuousLinearMap.inl ℝ Y E)).add hu
    (hg.linear hu (ContinuousLinearMap.inr ℝ Y E))).congr (.of_forall fun i => .of_forall fun w => ?_)
  simp
variable {v : ι → ℂ} {F : ι → X → ℂ}
omit hu in
theorem scale (h : Orders l U a n x F) (hv : Rate l U 0 v) :
    Orders l U a n x (fun i => v i • F i) := by
  refine ⟨h.smooth.mono fun i hi => hi.const_smul (v i),fun k hk => ?_⟩
  rw [← zero_add a]
  refine hv.product (h.bound k hk) ?_
  filter_upwards [h.smooth] with i hi
  rw [iteratedFDeriv_const_smul_apply (hi.of_le (by exact_mod_cast hk)),norm_smul]
theorem exp (h : Orders l U 0 n x F) (hv : Rate l U 0 (fun i => Complex.exp (F i (x i)))) :
    Orders l U 0 n x (fun i => Complex.exp ∘ F i) := by
  let b := fun i => F i (x i)
  let G := F + (fun i _ => - b i)
  have ht : Orders l U 0 n x G := h.add hu (const h.value.neg)
  have he : Tendsto (fun i => G i (x i)) l (𝓝 0) := tendsto_const_nhds.congr' (.of_forall fun _ => by simp [G,b])
  have ha : AnalyticAt ℝ Complex.exp 0 := (analyticAt_id.cexp : AnalyticAt ℂ (Complex.exp ∘ id) (0:ℂ)).restrictScalars
  have hh := (analytic hu ha he).comp (f := G) hu ht
  refine (hh.scale hv).congr (.of_forall fun i => .of_forall fun w => ?_)
  simp only [Pi.smul_apply,smul_eq_mul,comp_apply,← Complex.exp_add,G,b,Pi.add_apply]
  congr 1; abel
end Orders
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseCoordinates
section -- module Hilbert16.Flags.Segment.Rate
noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Implicit.Rate
variable {α X Y : Type} {l : Filter α} {U : α → ℝ} {a : ℝ}
  [NormedAddCommGroup X] [NormedAddCommGroup Y] {f g : α → X}
theorem vanishesAt (h : Rate l U a f) (hu : Tendsto U l atTop) (ha : 0 < a) : Tendsto f l (𝓝 0) :=
  squeeze_zero_norm' (h _ (half_lt_self ha))
    (Real.tendsto_exp_atBot.comp (hu.const_mul_atTop_of_neg (neg_neg_of_pos (half_pos ha))))
theorem mul_slow {g : α → Y} {E : Type} [NormedAddCommGroup E] {t : α → E}
    (h : Rate l U a f) (hg : Rate l U 0 g) (he : ∀ᶠ x in l,‖t x‖ ≤ ‖f x‖*‖g x‖) : Rate l U a t := by
  simpa only [add_zero] using h.product hg he
theorem affine_scale {f : α → ℂ} (h : Rate l U a f) (hu : Tendsto U l atTop) (c : ℂ) :
    Rate l U a (fun x => c*f x) :=
  h.mul_slow (const hu c) (.of_forall fun _ => by rw [norm_mul,mul_comm])
theorem summed {I : Type} (hu : Tendsto U l atTop) (s : Finset I) {w : I → α → X}
    (h : ∀ i ∈ s,Rate l U a (w i)) : Rate l U a (fun x => ∑ j ∈ s,w j x) := by
  classical
  induction s using Finset.induction with
  | empty => exact .zero (.of_forall fun _ => Finset.sum_empty)
  | @insert j s hj ih =>
    have ht := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert hj] using (h j (Finset.mem_insert_self ..)).add ht hu
theorem slow_pow {f : α → ℝ} (h : Rate l U 0 f) (hu : Tendsto U l atTop) (j : ℕ) :
    Rate l U 0 (fun x => f x ^ j) := by
  induction j with
  | zero => simpa using const hu (1:ℝ)
  | succ j ih => exact ih.mul_slow h (.of_forall fun _ => by rw [pow_succ,norm_mul])
theorem analytic_move [NormedSpace ℂ X] [NormedSpace ℂ Y] [CompleteSpace Y] {F : X → Y} {b : X}
    (h : Rate l U a (fun x => f x - g x)) (hu : Tendsto U l atTop) (ha : 0 < a)
    (hg : Tendsto g l (𝓝 b)) (hf : AnalyticAt ℂ F b) : Rate l U a (fun x => F (f x)-F (g x)) := by
  obtain ⟨K,V,hV,hK⟩ := (hf.contDiffAt (n:=1)).exists_lipschitzOnWith
  have ht : Tendsto f l (𝓝 b) := by simpa only [sub_add_cancel,zero_add] using (h.vanishesAt hu ha).add hg
  refine h.mul_slow (const hu (K:ℝ)) ?_
  filter_upwards [ht.eventually hV,hg.eventually hV] with x hx hy
  rw [Real.norm_of_nonneg K.coe_nonneg,mul_comm,← dist_eq_norm,← dist_eq_norm]
  exact hK.dist_le_mul _ hx _ hy
theorem exp_move {f g : α → ℂ} (h : Rate l U a (fun x => f x-g x)) (hu : Tendsto U l atTop) (ha : 0 < a)
    (hg : Rate l U 0 (fun x => Complex.exp (g x))) :
    Rate l U a (fun x => Complex.exp (f x) - Complex.exp (g x)) := by
  have hh : Rate l U a (fun x => (f x-g x)-0) := by simpa
  have hd := hh.analytic_move hu ha tendsto_const_nhds analyticAt_cexp
  refine hd.mul_slow hg (.of_forall fun x => ?_)
  rw [← norm_mul,sub_mul,← Complex.exp_add,sub_add_cancel,Complex.exp_zero,one_mul]
end Hilbert16.Implicit.Rate
end
end -- module Hilbert16.Flags.Segment.Rate
section -- module Hilbert16.Flags.Segment.Orders
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Response.Orders
open Implicit
variable {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {l : Filter ι}
  {U : ι → ℝ} (hu : Tendsto U l atTop) {a b : ℝ} {n : ℕ}
  {x z : ι → X} {F G : ι → X → ℂ}
theorem move (h : Orders l U a n x F) (he : x =ᶠ[l] z) : Orders l U a n z F :=
  ⟨(h.smooth.and he).mono fun _ h => h.2 ▸ h.1,
    fun k hk => (h.bound k hk).congr (he.mono fun i h => congrArg (iteratedFDeriv ℝ k (F i)) h)⟩
theorem weaken (h : Orders l U a n x F) (hb : b ≤ a) : Orders l U b n x F :=
  ⟨h.smooth,fun k hk => (h.bound k hk).weaken hb⟩
include hu
theorem sub (h : Orders l U a n x F) (hg : Orders l U a n x G) : Orders l U a n x (F-G) := by
  refine (h.add hu (hg.scale (Rate.const hu (-1:ℂ)))).congr (.of_forall fun i => .of_forall fun w => ?_)
  simp [sub_eq_add_neg]
theorem mul (h : Orders l U a n x F) (hg : Orders l U b n x G) : Orders l U (a+b) n x (F*G) := by
  refine ⟨(h.smooth.and hg.smooth).mono fun i hi => hi.1.mul hi.2,fun k hk c hc => ?_⟩
  let e := (a+b-c)/3
  have he : 0 < e := div_pos (sub_pos.mpr hc) (by norm_num)
  filter_upwards [h.smooth,hg.smooth,h.uniform (sub_lt_self a he),hg.uniform (sub_lt_self b he),
    Rate.const hu ((2:ℝ)^k) _ (neg_lt_zero.mpr he)] with i hi hj hv hw hs
  calc
    _ ≤ (2:ℝ)^k * Real.exp (-(a-e)*U i)*Real.exp (-(b-e)*U i) :=
      Transfer.Gevrey.jet_mul hi hj hk (fun j hj => hv _ (hj.trans hk)) (fun j hj => hw _ (hj.trans hk))
    _ ≤ Real.exp (-(-e)*U i) * Real.exp (-(a-e)*U i) * Real.exp (-(b-e)*U i) := by
      gcongr; exact (le_abs_self _).trans hs
    _ = _ := by rw [← Real.exp_add,← Real.exp_add];congr 1;unfold e;ring
theorem exponential (h : Orders l U 0 n x F) (he : Rate l U a (fun i => Complex.exp (F i (x i)))) :
    Orders l U a n x (fun i => Complex.exp ∘ F i) := by
  let G := F - (fun i _ => F i (x i))
  have hh : Orders l U 0 n x G := h.sub hu (const h.value)
  have hb : Rate l U 0 (fun i => Complex.exp (G i (x i))) := by
    simpa [G] using Rate.const hu (1:ℂ)
  have hc := (const (x:=x) he).mul hu (hh.exp hu hb)
  rw [add_zero] at hc
  refine hc.congr (.of_forall fun i => .of_forall fun w => ?_)
  simp [G,← Complex.exp_add]
end Hilbert16.Flags.Response.Orders
end
end -- module Hilbert16.Flags.Segment.Orders
section -- module Hilbert16.Flags.MaskRing
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit Indexed
variable {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter ι} {x : ι → X} {f g p q : ι → X → ℂ} {D : Budget l} {M : Masks l} {n : ℕ}
theorem Twin.mul (h : Twin D n x f p) (h' : Twin D n x g q) : Twin D n x (f*g) (p*q) := by
  have a := h.gap.mul D.large h'.live
  have b := h.frozen.mul D.large h'.gap
  rw [add_zero] at a
  rw [zero_add] at b
  refine ⟨by simpa only [zero_add] using h.live.mul D.large h'.live,
    by simpa only [zero_add] using h.frozen.mul D.large h'.frozen,?_⟩
  rw [show f*g-p*q=(f-p)*g+p*(g-q) by ring]
  exact a.add D.large b
theorem Masks.Pair.mul (h : M.Pair n x f p) (h' : M.Pair n x g q) : M.Pair n x (f*g) (p*q) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨d,hd,h'⟩ := h'
  exact ⟨min a d,lt_min ha hd,(h.allocation (min_le_left a d)).mul (h'.allocation (min_le_right a d))⟩
variable [NormedSpace ℂ X]
theorem Masks.Formula.add (h : M.Formula x f p) (h' : M.Formula x g q) : M.Formula x (f+g) (p+q) :=
  ⟨fun n => (h.pair n).add (h'.pair n),(h.hol.and h'.hol).mono fun _ h => h.1.add h.2,h.agree.add h'.agree⟩
theorem Masks.Formula.mul (h : M.Formula x f p) (h' : M.Formula x g q) : M.Formula x (f*g) (p*q) :=
  ⟨fun n => (h.pair n).mul (h'.pair n),(h.hol.and h'.hol).mono fun _ h => h.1.mul h.2,h.agree.mul h'.agree⟩
theorem Masks.Formula.constant (c : ℂ) : M.Formula x (fun _ _ => c) (fun _ _ => c) :=
  .pure (fun _ => ExpJets.const _ (ExpBound.const M.large c)) (.of_forall fun _ => analyticAt_const)
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.MaskRing
section -- module Hilbert16.Flags.FrozenRing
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
  {G : Point n (ι → ℂ) → ℂ}
  [l.NeBot] (hc : L.FreezeContext M y bg)
include hc
theorem FrozenOn.const (c : ℂ) : L.FrozenOn M y bg i (fun _ => c) := by
  refine ⟨⟨fun _ => c,fun _ _ => c⟩,fun A hA β m d B C p P Q hP ht hp => ?_⟩
  filter_upwards [TestPath.small_parameters one_pos] with δ he
  obtain ⟨H,_⟩ := active_site hc.analytic hc.symm hc.fixed hA hP ht hp i he
  exact H.restore (.constant c) (.of_forall fun _ => .of_forall fun _ _ _ _ => rfl)
theorem FrozenOn.zero : L.FrozenOn M y bg i 0 := FrozenOn.const hc 0
theorem FrozenOn.add (h : L.FrozenOn M y bg i F) (h' : L.FrozenOn M y bg i G) :
    L.FrozenOn M y bg i (F+G) := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨U,hU⟩ := h'
  let K : RowFormula n (ι → ℂ) := ⟨S.live+U.live,S.frozen+U.frozen⟩
  refine ⟨K,fun A hA β m d B C p P Q hP ht hp => ?_⟩
  filter_upwards [TestPath.small_parameters one_pos,hS A hA P hP ht hp,hU A hA P hP ht hp] with δ he hf hg
  obtain ⟨H,_⟩ := active_site hc.analytic hc.symm hc.fixed hA hP ht hp i he
  obtain ⟨p,hp⟩ := H.equivalent.mp hf
  obtain ⟨q,hq⟩ := H.equivalent.mp hg
  refine H.restore (S:=K) (p.add q) ?_
  filter_upwards [hp,hq] with x hp hq
  filter_upwards [hp,hq] with z hp hq a ha hy
  exact congrArg₂ (· + ·) (hp a ha hy) (hq a ha hy)
theorem FrozenOn.mul (h : L.FrozenOn M y bg i F) (h' : L.FrozenOn M y bg i G) :
    L.FrozenOn M y bg i (F*G) := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨U,hU⟩ := h'
  let K : RowFormula n (ι → ℂ) := ⟨S.live*U.live,S.frozen*U.frozen⟩
  refine ⟨K,fun A hA β m d B C p P Q hP ht hp => ?_⟩
  filter_upwards [TestPath.small_parameters one_pos,hS A hA P hP ht hp,hU A hA P hP ht hp] with δ he hf hg
  obtain ⟨H,_⟩ := active_site hc.analytic hc.symm hc.fixed hA hP ht hp i he
  obtain ⟨p,hp⟩ := H.equivalent.mp hf
  obtain ⟨q,hq⟩ := H.equivalent.mp hg
  refine H.restore (S:=K) (p.mul q) ?_
  filter_upwards [hp,hq] with x hp hq
  filter_upwards [hp,hq] with z hp hq a ha hy
  exact congrArg₂ (· * ·) (hp a ha hy) (hq a ha hy)
theorem FrozenOn.sum {I : Type} (s : Finset I) {V : I → Point n (ι → ℂ) → ℂ}
    (h : ∀ j ∈ s,L.FrozenOn M y bg i (V j)) : L.FrozenOn M y bg i (∑ j ∈ s,V j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using FrozenOn.zero (i:=i) hc
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add hc (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FrozenRing
section -- module Hilbert16.Flags.Differentiate.Calculus
noncomputable section
open Function Set Filter Topology Complex
open scoped Classical ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {M A : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {J : Set (ι→ℂ)}
  {i : Fin (n+1)} {F : Point n (ι→ℂ) → ℂ} {D E : Tree n (ι→ℂ) q} {h : q ≤ n+1}
variable [l.NeBot] (hc : L.FreezeContext M y bg)
include hc
lemma FrozenOn.sense (hf : L.FrozenOn M y bg i F) (v : Point n (ι→ℂ)) :
    L.FrozenOn M y bg i (Response.sense L bg v F) := by
  obtain ⟨S,hS⟩ := hf
  exact ⟨_,fun A hA => RowFreezes.sense hc.analytic hc.symm hc.fixed hA (hS A hA) v⟩
namespace FrozenTree
theorem zero (h : q ≤ n+1) : L.FrozenTree M y bg 0 h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨FrozenOn.zero hc,fun _ => ih _⟩
theorem sum {I : Type} (s : Finset I) {D : I → Tree n (ι→ℂ) q}
    (hd : ∀ t ∈ s,L.FrozenTree M y bg (D t) h) : L.FrozenTree M y bg (Tree.sum s D) h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨FrozenOn.sum hc _ (fun t ht => (hd t ht).1),fun t => ih (fun u hu => (hd u hu).2 t)⟩
theorem product (hd : L.FrozenTree M y bg D h) (he : L.FrozenTree M y bg E h) :
    L.FrozenTree M y bg (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hd.1.mul hc he.1,fun _ => sum hc _ (fun u _ => ih (hd.2 _) (he.2 _))⟩
theorem plus (hd : L.FrozenTree M y bg D h) (he : L.FrozenTree M y bg E h) :
    L.FrozenTree M y bg (D.plus E) h := by
  unfold Tree.plus
  apply sum hc
  intro t _;cases t <;> assumption
end FrozenTree
theorem BuiltAtoms.frozen (hJ : J ∈ 𝓝 (lift y)) (hd : BuiltAtoms h J D) : L.FrozenTree M y bg D h := by
  induction hd with
  | zero => exact FrozenTree.zero hc h
  | atom e hg =>
    have hf := FreezingOnTree.atom (L:=L) (bg:=bg) (show 0 < M by linarith [hc.fixed.large]) h e hg
    exact (hf.since 0).frozenTree hJ hc le_rfl
  | product _ _ hf hg => exact hf.product hc hg
  | plus _ _ hf hg => exact hf.plus hc hg
  | sum _ hf => exact FrozenTree.sum hc _ (fun i _ => hf i)
theorem FrozenTree.differentiate (hd : L.FrozenTree M y bg D h) (hJ : J ∈ 𝓝 (lift y))
    (hg : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J) (v : Point n (ι→ℂ)) :
    L.FrozenTree M y bg (L.differentiatedTree bg v D h) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,fun t => ?_⟩
    · rw [differentiatedTree_root];exact hd.1.sense hc v
    rw [differentiatedTree_next]
    split
    · have h₁ := ih (hd.2 t)
      have h₂ := (L.velocityFactor_built bg v h hg t).frozen hc hJ
      unfold speedBranch
      split
      · exact h₁
      exact h₁.plus hc (h₂.product hc (hd.2 t))
    exact FrozenTree.zero hc _
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Differentiate.Calculus
section -- module Hilbert16.Flags.ResponseAffine
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
namespace Orders
include hu
theorem compact [CompleteSpace Y] {K : Set X} (hK : IsCompact K) {g : X → Y}
    (h : AnalyticOnNhd ℝ g K) (ht : ∀ᶠ i in l,x i ∈ K) :
    Orders l U 0 n x (fun _ => g) := by
  refine ⟨ht.mono fun _ hi => (h _ hi).contDiffAt,fun k _ => ?_⟩
  have hg : ContinuousOn (iteratedFDeriv ℝ k g) K :=
    fun _ hw => ((h _ hw).contDiffAt.continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hg
  exact Rate.bounded hu (ht.mono fun _ hi => hB _ hi)
theorem affine {g : ι → Y} (L : X →L[ℝ] Y) (h : Rate l U 0 (fun i => g i + L (x i))) :
    Orders l U 0 n x (fun i w => g i + L w) := by
  refine ⟨.of_forall fun _ => contDiffAt_const.add L.contDiff.contDiffAt,fun k _ => ?_⟩
  cases k with
  | zero => exact h.of_le (.of_forall fun _ => by rw [norm_iteratedFDeriv_zero])
  | succ k =>
    have ht : Orders l U 0 k x (fun _ _ => L) := const (Rate.const hu L)
    refine (ht.bound k le_rfl).of_le (.of_forall fun i => ?_)
    have he : fderiv ℝ (fun w => g i + L w) = fun _ => L :=
      funext fun w => (L.hasFDerivAt.const_add (g i)).fderiv
    rw [← norm_iteratedFDeriv_fderiv,he]
end Orders
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseAffine
section -- module Hilbert16.Flags.ResponseFreeze
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
open Layout Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
    (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1)) (P : Probe (Point n Y))
    (F : Point n Y → ℂ) (H : RowFormula n Y)
public abbrev cutSample (j : P.I) := lowerPoint i ∘ P.sample j
public structure Lag : Prop where
  growth : ∀ C, Rate P.l (Complex.re ∘ P.z) 0 (fun j => Real.exp (C*(1+((P.point j).1 i).re)))
  defect : ∀ r > 0, ∀ a, ∀ᶠ j in P.l, ∀ v, L.JetDamped i (P.point j) r v → v ≤ Real.exp (-a*(P.z j).re)
public structure Sampling : Prop where
  balanced : ∀ᶠ j in P.l, ∀ᶠ w in 𝓝 (P.anchor j), L.Balanced bg (P.sample j w)
  hol : ∀ᶠ j in P.l, AnalyticAt ℂ (cutSample i P j) (P.anchor j)
  levels : ∀ N, Orders P.l (Complex.re ∘ P.z) 0 N P.anchor (cutSample i P)
public structure Measured : Prop where
  regular : ∀ N, ∀ᶠ j in P.l, ∃ r C, L.FrozenAt bg i F H N r C (P.point j)
  growth : ∀ N, Rate P.l (Complex.re ∘ P.z) 0 (fun j => jetSize N H.live (lowerPoint i (P.point j)))
  defect : ∀ N a, Rate P.l (Complex.re ∘ P.z) a
    (fun j => jetSize N (H.live-H.frozen (P.point j)) (lowerPoint i (P.point j)))
variable {L bg i P F H}
theorem Measured.reads (h : Measured L bg i P F H) (hs : Sampling L bg i P) :
    ∀ᶠ j in P.l, H.live ∘ cutSample i P j =ᶠ[𝓝 (P.anchor j)] F ∘ P.sample j := by
  filter_upwards [h.regular 0,hs.hol,hs.balanced] with j h hj hb
  obtain ⟨_,_,h⟩ := h
  filter_upwards [hj.continuousAt.eventually h.reads,hb] with w hw hb
  exact (hw _ hb rfl).symm
omit [NormedSpace ℂ Y] in
lemma size_le {N k : ℕ} (hk : k ≤ N) (F : Point n Y → ℂ) (v : Point n Y) :
    ‖iteratedFDeriv ℝ k F v‖ ≤ jetSize N F v :=
  Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j F v‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem Measured.live (h : Measured L bg i P F H) (N : ℕ) :
    Orders P.l (Complex.re ∘ P.z) 0 N (lowerPoint i ∘ P.point) (fun _ => H.live) := by
  refine ⟨(h.regular N).mono fun _ ⟨_,_,h⟩ => h.smooth,fun k hk =>
    (h.growth N).of_le (.of_forall fun _ => (size_le hk ..).trans (le_abs_self _))⟩
variable [IsScalarTower ℝ ℂ Y]
theorem Measured.error (h : Measured L bg i P F H) (a : ℝ) (N : ℕ) :
    Orders P.l (Complex.re ∘ P.z) a N (lowerPoint i ∘ P.point)
      (fun j => H.live - H.frozen (P.point j)) := by
  refine ⟨(h.regular N).mono fun _ ⟨_,_,h⟩ => h.smooth.sub h.hol.restrictScalars.contDiffAt,fun k hk =>
    (h.defect N a).of_le (.of_forall fun _ => (size_le hk ..).trans (le_abs_self _))⟩
theorem Measured.jets (h : Measured L bg i P F H) (hs : Sampling L bg i P) :
    P.Jets (fun j => F ∘ P.sample j) := by
  have he := h.reads hs
  have hu (N : ℕ) := ((h.live N).comp (x := P.anchor) (f := cutSample i P) P.large (hs.levels N)).congr he
  refine Probe.Jets.of_hol (fun N => (hu N).smooth) (fun N => (hu N).bound N le_rfl) fun N => ?_
  have hf := (h.regular 0).mono fun _ ⟨_,_,ht⟩ => ht.hol
  refine ⟨fun j => H.frozen (P.point j) ∘ cutSample i P j,
    (hf.and hs.hol).mono fun _ hh => hh.1.comp_of_eq hh.2 rfl,fun a => ?_⟩
  have ht := (h.error a (N+1)).comp (x := P.anchor) (f := cutSample i P) P.large (hs.levels (N+1))
  exact (ht.congr (he.mono fun _ he => he.sub .rfl)).bound (N+1) le_rfl
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseFreeze
section -- module Hilbert16.Flags.ResponseLower
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
open Layout Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
    (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1)) (P : Probe (Point n Y))
    (F : Point n Y → ℂ) (H : RowFormula n Y)
public def slot (j : Fin (n+1)) (w : P.I) (t : ℂ) := (P.sample w t).1 j
public def ordinary (w : P.I) (t : ℂ) := (P.sample w t).2
public structure Slots : Prop where
  analytic : ∀ j, L.dep j → ∀ N, Orders P.l (Complex.re ∘ P.z) 0 N (Prod.snd ∘ P.point) (fun _ => bg j)
  balanced : ∀ᶠ w in P.l, ∀ᶠ t in 𝓝 (P.anchor w), L.Balanced bg (P.sample w t)
  value : ∀ j ≤ i, Rate P.l (Complex.re ∘ P.z) 0 (fun w => (P.point w).1 j)
  free : ∀ j ≤ i, ¬ L.dep j → ∀ N, Orders P.l (Complex.re ∘ P.z) 0 N P.anchor (slot P j)
  ord : ∀ N, Orders P.l (Complex.re ∘ P.z) 0 N P.anchor (ordinary P)
variable {L bg i P} (h : Slots L bg i P) (N : ℕ)
include h
omit [NormedSpace ℂ Y] in
theorem Slots.scale (j : Fin (n+1)) (hj : j ≤ i) :
    Orders P.l (Complex.re ∘ P.z) 0 N P.anchor (slot P j) := by
  classical
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hd : L.dep j
    swap; exact h.free j hj hd N
    let q (k) := fun w => (L.coeff j k:ℂ) • slot P k w
    let t := (∑ k,q k) + (fun w => bg j ∘ ordinary P w)
    have he : ∀ᶠ w in P.l, Complex.exp ∘ t w =ᶠ[𝓝 (P.anchor w)] slot P j w := by
      filter_upwards [h.balanced] with w hw
      filter_upwards [hw] with a ha
      simpa only [comp_apply,t,Finset.sum_apply,Pi.add_apply,q,Pi.smul_apply,smul_eq_mul,slot,ordinary] using (ha j hd).symm
    have ht (k) : Orders P.l (Complex.re ∘ P.z) 0 N P.anchor (q k) := by
      by_cases hk : L.coeff j k = 0
      · rw [show q k = fun _ _ => 0 by ext; simp [q,hk]]
        exact .const (.const P.large 0)
      have hl := (L.coeff_le_child hk).trans_lt (L.child_lt hd)
      exact (ih k hl (hl.le.trans hj)).scale (Rate.const P.large _)
    have hm : Orders P.l (Complex.re ∘ P.z) 0 N (Prod.snd ∘ P.point) (fun _ => bg j) :=
      h.analytic _ hd N
    have hg : Orders P.l (Complex.re ∘ P.z) 0 N P.anchor t :=
      (Orders.sum P.large Finset.univ (fun k _ => ht k)).add P.large
        (hm.comp (f := ordinary P) (x := P.anchor) P.large (h.ord N))
    have hv : Rate P.l (Complex.re ∘ P.z) 0 (fun w => Complex.exp (t w (P.anchor w))) :=
      (h.value j hj).congr (he.mono fun _ he => he.eq_of_nhds.symm)
    exact (hg.exp P.large hv).congr he
omit [NormedSpace ℂ Y] in
theorem Slots.lower : Orders P.l (Complex.re ∘ P.z) 0 N P.anchor (cutSample i P) := by
  have hh (j : Fin (n+1)) : Orders P.l (Complex.re ∘ P.z) 0 N P.anchor
      (fun w t => if j ≤ i then slot P j w t else 0) := by
    split
    · exact h.scale N j (by assumption)
    exact .const (.const P.large 0)
  exact (Orders.tuple P.large hh).pair P.large (h.ord N)
theorem Slots.sampling (hh : ∀ᶠ j in P.l, AnalyticAt ℂ (cutSample i P j) (P.anchor j)) :
    Sampling L bg i P := ⟨h.balanced,hh,h.lower⟩
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseLower
section -- module Hilbert16.Flags.ResponseTrial
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
open Layout Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
    (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1)) (P : Probe (Point n Y))
    (F : Point n Y → ℂ) (H : RowFormula n Y)
omit [NormedSpace ℝ Y] in
lemma analytic_lower (w : Point n Y) : AnalyticAt ℂ (lowerPoint i) w := by
  refine (AnalyticAt.pi (fun j => ?_)).prod analyticAt_snd
  by_cases hj : j ≤ i
  · simp only [if_pos hj]
    exact ((ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_fst
  simp only [if_neg hj]; exact analyticAt_const
variable [IsScalarTower ℝ ℂ Y] {K : Set Y}
theorem Sampling.trial (q : P.I → Point n Y) (v : Y) (he : P.sample = fun w => L.trialPoint bg v (q w))
    (hc : IsCompact K) (ha : ∀ j,L.dep j → AnalyticOnNhd ℂ (bg j) K)
    (ho : ∀ᶠ w in P.l,(P.point w).2 ∈ K)
    (hb : ∀ j ≤ i, Rate P.l (Complex.re ∘ P.z) 0 (fun w => (P.point w).1 j)) :
    Sampling L bg i P := by
  have hp (w : P.I) (t : ℂ) : P.sample w t = L.rebuild bg (q w + t • (0,v)) := by rw [he]; rfl
  have hv (w : P.I) (t : ℂ) : ordinary P w t = (q w).2+t • v := by rw [ordinary,hp]; rfl
  have hf (j : Fin (n+1)) (hj : ¬ L.dep j) (w : P.I) (t : ℂ) : slot P j w t = (q w).1 j := by
    simp [slot,hp,rebuild,L.regenerated_free bg hj]
  have hs : Slots L bg i P := by
    refine ⟨fun j hj N => Orders.compact P.large hc (fun t ht => (ha j hj t ht).restrictScalars) ho,
      .of_forall fun j => .of_forall fun t => by rw [hp]; exact L.rebuild_balanced bg _,hb,?_,?_⟩
    · intro j hj hn N
      refine (Orders.const (x := P.anchor) (hb j hj)).congr (.of_forall fun w => .of_forall fun t => ?_)
      exact (hf j hn w (P.anchor w)).trans (hf j hn w t).symm
    intro N
    let A := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ
    have ht : Rate P.l (Complex.re ∘ P.z) 0 (fun w => (q w).2 + A (P.anchor w)) := by
      obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn id K)
      refine Rate.bounded P.large (B := B) (ho.mono fun w hw => ?_)
      change ‖(q w).2 + P.anchor w • v‖ ≤ B
      rw [← hv]; exact hB _ hw
    exact (Orders.affine P.large A ht).congr (.of_forall fun w => .of_forall fun t => (hv w t).symm)
  refine hs.sampling ?_
  filter_upwards [ho] with w hw
  have hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (q w + P.anchor w • ((0,v):Point n Y)).2 := by
    change ordinary P w (P.anchor w) ∈ K at hw
    rw [hv] at hw
    exact fun j hj => ha j hj _ hw
  have hh : AnalyticAt ℂ (P.sample w) (P.anchor w) := by
    rw [funext (hp w)]
    exact (L.rebuild_analytic bg hg).comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
  exact (analytic_lower i _).comp hh
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseTrial
section -- module Hilbert16.Flags.ResponseOverlap
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
open Layout Transfer Asymptotics
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (b : Fin (n+1)) (x : β → Point n Y)
public structure Overlap (m : Filter β) : Prop where
  large : ∀ j ≤ b, Tendsto (height j ∘ x) m atTop
  lower : ∀ j < b, (height j ∘ x) =o[m] (height b ∘ x)
  slow : ∀ j ≤ b, Rate m (height b ∘ x) 0 (coord j ∘ x)
  cost : ∀ j s, L.dep j → b ≤ j → L.child j < b → (∀ k ∈ s,k < b) →
    ∀ C, ∀ᶠ t in m, C*height b (x t) ≤ compensated j s (x t)
variable {L b x}
theorem Overlap.pull (h : Overlap L b x m) {γ : Type} {k : Filter γ} {e : γ → β} (he : Tendsto e k m) :
    Overlap L b (x ∘ e) k :=
  ⟨fun j hj => (h.large j hj).comp he,fun j hj => (h.lower j hj).comp_tendsto he,
   fun j hj _ ht => he.eventually (h.slow j hj _ ht),fun j s hd hj hl hs c => he.eventually (h.cost j s hd hj hl hs c)⟩
theorem Overlap.growth (h : Overlap L b x m) {i : Fin (n+1)} (hi : i < b) (C : ℝ) :
    Rate m (height b ∘ x) 0 (fun t => Real.exp (C*(1+height i (x t)))) := by
  have he := ((h.lower i hi).const_mul_left (2*|C|))
  intro d hd
  filter_upwards [he.bound (neg_pos.mpr hd),(h.large b le_rfl).eventually_ge_atTop 0,
    (h.large i hi.le).eventually_ge_atTop 1] with t ht hb hv
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_exp]
  rw [Real.norm_of_nonneg hb] at ht
  have hl := (le_abs_self (2*|C| * height i (x t))).trans ht
  dsimp only [comp_apply] at *
  nlinarith only [hl,mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith : 0 ≤ 1+height i (x t)),
    mul_le_mul_of_nonneg_left hv (abs_nonneg C)]
theorem Overlap.damped (h : Overlap L b x m) {i : Fin (n+1)} (hi : i.val+1=b.val) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ∀ᶠ t in m,∀ v,L.JetDamped i (x t) r v → v ≤ Real.exp (-a * height b (x t)) := by
  have hh : ∀ᶠ t in m, ∀ j s,L.dep j → b ≤ j → L.child j < b → (∀ k ∈ s,k < b) →
      a/r*height b (x t) ≤ compensated j s (x t) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun s => ?_
    by_cases hj : L.dep j ∧ b ≤ j ∧ L.child j < b ∧ (∀ k ∈ s,k < b)
    · exact (h.cost j s hj.1 hj.2.1 hj.2.2.1 hj.2.2.2 _).mono fun _ h _ _ _ _ => h
    exact .of_forall fun _ h₁ h₂ h₃ h₄ => (hj ⟨h₁,h₂,h₃,h₄⟩).elim
  filter_upwards [hh] with t ht v hv
  cases hv with
  | zero => exact Real.exp_nonneg _
  | cutoff j s hd hj hl hs hv =>
    have hg := ht j s hd (by omega) (by omega) (fun k hk => lt_of_le_of_lt (hs k hk) (by omega))
    rw [div_mul_eq_mul_div,div_le_iff₀ hr] at hg
    exact hv.trans (Real.exp_le_exp.mpr (by linarith))
theorem Overlap.lag {P : Probe (Point n Y)} (h : Overlap L b P.point P.l)
    {i : Fin (n+1)} (hi : i.val+1=b.val) (he : P.z = coord b ∘ P.point) : Lag L i P := by
  constructor
  · intro C; rw [he]; exact h.growth (by omega) C
  intro r hr a; rw [he]; exact h.damped hi hr a
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseOverlap
section -- module Hilbert16.Flags.ResponseNearby
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
open Layout Transfer Asymptotics
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (b : Fin (n+1)) (x : β → Point n Y)
variable {L b x} (h : Overlap L b x m) (y : β → Point n Y)
public def Nearby := ∀ j < b, ∃ C, ∀ᶠ t in m, ‖coord j (y t) - coord j (x t)‖ ≤ C
variable {y} (he : Nearby (b := b) (x := x) (m := m) y) {i : Fin (n+1)} (hi : i < b)
include h he hi
theorem Overlap.near_size : ∀ᶠ t in m, 0 < height i (x t) ∧ height i (x t) / 2 ≤ height i (y t) ∧
    height i (y t) ≤ 2*height i (x t) ∧ ‖coord i (y t)‖ ≤ 2*‖coord i (x t)‖ := by
  obtain ⟨C,hc⟩ := he i hi
  filter_upwards [hc,(h.large i hi.le).eventually_ge_atTop (max 1 (2*C))] with t ht hs
  change max 1 (2*C) ≤ height i (x t) at hs
  rw [max_le_iff] at hs
  have hj := abs_le.mp ((Complex.abs_re_le_norm _).trans ht)
  change -C ≤ height i (y t) - height i (x t) ∧ height i (y t) - height i (x t) ≤ C at hj
  have hx : height i (x t) ≤ ‖coord i (x t)‖ := Complex.re_le_norm _
  have hy := (norm_sub_norm_le (coord i (y t)) (coord i (x t))).trans ht
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩
theorem Overlap.near_slow : Rate m (height b ∘ x) 0 (coord i ∘ y) := by
  obtain ⟨C,hc⟩ := he i hi
  have hv := (Rate.bounded (h.large b le_rfl) hc).add (h.slow i hi.le) (h.large b le_rfl)
  exact hv.congr (.of_forall fun _ => sub_add_cancel ..)
theorem Overlap.near_growth (C : ℝ) :
    Rate m (height b ∘ x) 0 (fun t => Real.exp (C*(1+height i (y t)))) := by
  refine (h.growth hi (2*|C|)).of_le ?_
  filter_upwards [h.near_size he hi] with t ht
  simp only [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_exp]
  calc
    _ ≤ |C| * (1+height i (y t)) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [ht.1,ht.2.1])
    _ ≤ |C| * (2*(1+height i (x t))) := mul_le_mul_of_nonneg_left (by linarith [ht.2.2.1]) (abs_nonneg _)
    _ = _ := by ring
theorem Overlap.near_angle : ∀ᶠ t in m, 0 ≤ height i (x t)/‖coord i (x t)‖ ∧
    height i (x t)/‖coord i (x t)‖ ≤ 4 * (height i (y t)/‖coord i (y t)‖) := by
  filter_upwards [h.near_size he hi] with t ht
  have hx : 0 < ‖coord i (x t)‖ := ht.1.trans_le (Complex.re_le_norm _)
  have hy : 0 < ‖coord i (y t)‖ := ((half_pos ht.1).trans_le ht.2.1).trans_le (Complex.re_le_norm _)
  refine ⟨div_nonneg ht.1.le hx.le,?_⟩
  rw [← mul_div_assoc,div_le_div_iff₀ hx hy]
  nlinarith only [mul_le_mul_of_nonneg_left ht.2.2.2 ht.1.le,mul_le_mul_of_nonneg_right ht.2.1 hx.le]
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseNearby
section -- module Hilbert16.Flags.ResponseCoupled
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
open Layout Transfer Asymptotics
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (b : Fin (n+1)) (x : β → Point n Y)
public def Coupled (m : Filter β) (y : β → Point n Y) :=
  ∀ j, L.dep j → b ≤ j → L.child j < b → ∃ D > 0, ∀ᶠ t in m,‖coord j (x t)‖ ≤ D * ‖coord j (y t)‖
variable {L b x} (h : Overlap L b x m) {y : β → Point n Y}
    (he : Nearby (b := b) (x := x) (m := m) y) (hc : Coupled L b x m y)
include h he hc
theorem Overlap.near_cost (j : Fin (n+1)) (s : Option (Fin (n+1))) (hd : L.dep j) (hj : b ≤ j)
    (hl : L.child j < b) (hs : ∀ k ∈ s,k < b) (C : ℝ) :
    ∀ᶠ t in m,C*height b (x t) ≤ compensated j s (y t) := by
  obtain ⟨D,hD,ht⟩ := hc j hd hj hl
  have hv : ∀ᶠ t in m,compensated j s (x t) ≤ (4*D)*compensated j s (y t) := by
    cases s with
    | none =>
      filter_upwards [ht] with t ht
      change ‖coord j (x t)‖ * 1 ≤ 4*D * (‖coord j (y t)‖ * 1)
      rw [mul_one,mul_one]; exact ht.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    | some k =>
      filter_upwards [ht,h.near_angle he (hs k rfl)] with t ht hq
      have hz := mul_le_mul ht hq.2 hq.1 (mul_nonneg hD.le (norm_nonneg _))
      refine hz.trans_eq ?_
      unfold compensated coord height
      simp only [Option.elim_some]
      ring
  filter_upwards [hv,h.cost j s hd hj hl hs (4*D*C)] with t hv ht
  exact le_of_mul_le_mul_left (by rw [← mul_assoc];exact ht.trans hv) (show 0 < 4*D by positivity)
omit h he hc in
theorem Overlap.near_lag {P : Probe (Point n Y)} (z : P.I → Point n Y) (h : Overlap L b z P.l)
    (he : Nearby (b := b) (x := z) (m := P.l) P.point) (hc : Coupled L b z P.l P.point)
    {i : Fin (n+1)} (hi : i.val+1=b.val) (hz : P.z = coord b ∘ z) : Lag L i P := by
  constructor
  · intro C; rw [hz]; exact h.near_growth he (by omega) C
  intro r hr a
  have hh : ∀ᶠ t in P.l, ∀ j s,L.dep j → b ≤ j → L.child j < b → (∀ k ∈ s,k < b) →
      a/r*height b (z t) ≤ compensated j s (P.point t) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun s => ?_
    by_cases hj : L.dep j ∧ b ≤ j ∧ L.child j < b ∧ (∀ k ∈ s,k < b)
    · exact (h.near_cost he hc j s hj.1 hj.2.1 hj.2.2.1 hj.2.2.2 _).mono fun _ h _ _ _ _ => h
    exact .of_forall fun _ h₁ h₂ h₃ h₄ => (hj ⟨h₁,h₂,h₃,h₄⟩).elim
  rw [hz]
  filter_upwards [hh] with t ht v hv
  cases hv with
  | zero => exact Real.exp_nonneg _
  | cutoff j s hd hj hl hs hv =>
    have hg := ht j s hd (by omega) (by omega) (fun k hk => lt_of_le_of_lt (hs k hk) (by omega))
    rw [div_mul_eq_mul_div,div_le_iff₀ hr] at hg
    exact hv.trans (Real.exp_le_exp.mpr (by change -r*_ ≤ -a*height b (z t); linarith))
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseCoupled
section -- module Hilbert16.Flags.ResponseBalance
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
open Layout Transfer Asymptotics
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (b : Fin (n+1)) (x : β → Point n Y)
variable {L b x} {y : β → Point n Y} {bg : Fin (n+1) → Y → ℂ}
theorem Nearby.coupled (h : Nearby (b := b) (x := x) (m := m) y)
    (hx : ∀ᶠ t in m,L.Balanced bg (x t)) (hy : ∀ᶠ t in m,L.Balanced bg (y t))
    (hb : ∀ j,L.dep j → ∃ B, ∀ᶠ t in m, ‖bg j (x t).2 - bg j (y t).2‖ ≤ B) :
    Coupled L b x m y := by
  intro j hj _ hl
  obtain ⟨B,hb⟩ := hb j hj
  let w := fun k t => (L.coeff j k:ℂ) * ((x t).1 k - (y t).1 k)
  have ht (k) : ∃ C, ∀ᶠ t in m, ‖w k t‖ ≤ C := by
    by_cases hk : L.coeff j k = 0
    · exact ⟨0,.of_forall fun _ => by simp [w,hk]⟩
    obtain ⟨C,hc⟩ := h k ((L.coeff_le_child hk).trans_lt hl)
    refine ⟨‖(L.coeff j k:ℂ)‖ * C,?_⟩
    filter_upwards [hc] with t ht
    dsimp only [w]; rw [norm_mul,norm_sub_rev]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  choose C ht using ht
  let g (z : Point n Y) := (∑ k,(L.coeff j k:ℂ)*z.1 k) + bg j z.2
  let D := (∑ k,C k) + B
  refine ⟨Real.exp D,Real.exp_pos _,?_⟩
  filter_upwards [hx,hy,hb,eventually_all.mpr ht] with t hx hy hb ht
  have he : g (x t) - g (y t) = (∑ k,w k t) + (bg j (x t).2 - bg j (y t).2) := by
    simp only [g,w,mul_sub,Finset.sum_sub_distrib]; abel
  have hh : ‖g (x t) - g (y t)‖ ≤ D := by
    rw [he]
    exact (norm_add_le ..).trans (add_le_add ((norm_sum_le ..).trans (Finset.sum_le_sum fun k _ => ht k)) hb)
  change ‖(x t).1 j‖ ≤ _ * ‖(y t).1 j‖
  rw [hx j hj,hy j hj,Complex.norm_exp,Complex.norm_exp,← Real.exp_add,Real.exp_le_exp]
  exact sub_le_iff_le_add.mp ((Complex.re_le_norm _).trans hh)
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
theorem Nearby.of_compact (h : Nearby (b := b) (x := x) (m := m) y)
    (hx : ∀ᶠ t in m,L.Balanced bg (x t)) (hy : ∀ᶠ t in m,L.Balanced bg (y t))
    (hc : IsCompact J) (ha : ∀ j,L.dep j → AnalyticOnNhd ℂ (bg j) J)
    (ho : ∀ᶠ t in m, (x t).2 ∈ J ∧ (y t).2 ∈ J) : Coupled L b x m y := by
  refine h.coupled hx hy fun j hj => ?_
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (ha j hj).continuousOn
  exact ⟨B+B,ho.mono fun _ hv => (norm_sub_le ..).trans (add_le_add (hB _ hv.1) (hB _ hv.2))⟩
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseBalance
section -- module Hilbert16.Transfer.Annular.Small
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
public def PoleSmall (i : Fin (n+1)) (v : β × ℂ → ℝ) :=
  ∃ N : ℕ, ∀ d > (0:ℝ), ∀ᶠ x in T.points 0 (T.annulus i), |x.2.im|^N * |v x| ≤ Real.exp (d*T.re i x)
namespace PoleSmall
variable {T} {v w : β × ℂ → ℝ}
lemma mono (h : T.PoleSmall i v) (hg : ∀ᶠ x in T.points 0 (T.annulus i), |w x| ≤ |v x|) :
    T.PoleSmall i w := by
  obtain ⟨N,h⟩ := h
  refine ⟨N,fun d hd => ?_⟩
  filter_upwards [h d hd,hg] with x hx hg
  exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans hx
lemma const (C : ℝ) : T.PoleSmall i (fun _ => C) := by
  refine ⟨0,fun d hd => ?_⟩
  have hv := Real.tendsto_exp_atTop.comp ((T.re_large i 0).const_mul_atTop hd)
  filter_upwards [(hv.eventually_ge_atTop |C|).filter_mono (T.annulus_zone i 0)] with x hx
  rw [pow_zero,one_mul]
  exact hx
lemma mul (h : T.PoleSmall i v) (hg : T.PoleSmall i w) : T.PoleSmall i (v*w) := by
  obtain ⟨N,h⟩ := h
  obtain ⟨M,hg⟩ := hg
  refine ⟨N+M,fun d hd => ?_⟩
  filter_upwards [h _ (half_pos hd),hg _ (half_pos hd)] with x hx hg
  rw [Pi.mul_apply,abs_mul,pow_add,mul_mul_mul_comm]
  refine (mul_le_mul hx hg (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← add_mul,add_halves]
lemma pow (h : T.PoleSmall i v) (N : ℕ) : T.PoleSmall i (v^N) := by
  induction N with
  | zero => exact const 1
  | succ k ih => rw [pow_succ]; exact ih.mul h
lemma modulus (hj : j ≤ i) : T.PoleSmall i (T.modulus j) := by
  have hh : T.PoleSmall i (T.modulus i) := by
    refine ⟨0,fun d hd => ?_⟩
    filter_upwards [(T.log_small i 0 hd).filter_mono (T.annulus_zone i 0)] with x hx
    rw [pow_zero,one_mul,abs_of_pos (show 0 < T.modulus i x from Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hx
  rcases hj.eq_or_lt with rfl|hj
  · exact hh
  refine hh.mono ?_
  filter_upwards [(T.modulus_order hj zero_lt_one 0).filter_mono ((T.annulus_zone i 0).trans (T.sectors 0 i))] with x hx
  simpa only [Moving.modulus,abs_of_pos (Real.exp_pos _),one_mul] using hx
lemma inverse_height : T.PoleSmall i (fun x => |x.2.im|⁻¹) := by
  refine ⟨1,fun d hd => ?_⟩
  filter_upwards [((T.re_large i 0).eventually_ge_atTop 0).filter_mono (T.annulus_zone i 0)] with x hx
  rw [pow_one,abs_inv,abs_abs]
  by_cases h : x.2.im = 0
  · rw [h,abs_zero,zero_mul]; exact (Real.exp_pos _).le
  rw [mul_inv_cancel₀ (abs_ne_zero.mpr h),Real.one_le_exp_iff]
  exact mul_nonneg hd.le hx
lemma growth (h : T.PoleSmall i v) (hg : ∀ᶠ x in T.points 0 (T.annulus i), ‖G x‖ ≤ v x) :
    T.PoleGrowth i 0 (T.annulus i) G := by
  obtain ⟨N,h⟩ := h
  refine ⟨N,1,zero_le_one,0,le_rfl,?_⟩
  filter_upwards [hg,h _ one_pos] with x hg hx
  rw [add_zero]
  exact (mul_le_mul_of_nonneg_left (hg.trans (le_abs_self _)) (by positivity)).trans hx
lemma collar [m.NeBot] (h : T.PoleSmall i v) (he : ε ∈ Ioc (0:ℝ) 1) (hd : 0 < δ) :
    ∀ᶠ x in T.points 0 (T.collar i ε), |v x| ≤ Real.exp (δ*T.re i x) := by
  obtain ⟨N,h⟩ := h
  filter_upwards [(h _ (half_pos hd)).filter_mono (T.collar_annulus i 0 he),
    T.height_collar i 0 N he (half_pos hd)] with x hx hh
  refine (spend_height (abs_nonneg _) hh hx).trans_eq ?_
  rw [← add_mul,add_halves]
end PoleSmall
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Annular.Small
section -- module Hilbert16.Transfer.Comparable.Catalogue
noncomputable section
namespace Hilbert16.Transfer
open Flags Flags.Layout Generated Set Filter Topology
variable {n : ℕ} {Y I : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [Fintype I] {J : Set Y} {V : Set (Point n Y)} {i : Fin (n+1)}
public structure Catalogue (i : Fin (n+1)) (I : Type) where
  step : I → Exponent (i.val+1)
  pos : ∀ u, 0 < step u
namespace Catalogue
variable (C : Catalogue i I)
public def gen {P : Type} (s : P → Exponent (i.val+1)) : Generators (i.val+1) P I :=
  ⟨s,C.step,C.pos⟩
public def word (i : Fin (n+1)) (v : Exponent (i.val+1)) (x : Point n Y) :=
  character (fun j (w : Point n Y) => w.1 (down i.isLt j)) (.ofAdd v) x
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
@[simp] lemma word_zero (x : Point n Y) : word i 0 x = 1 := by simp [word]
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma word_add (v w : Exponent (i.val+1)) (x : Point n Y) :
    word i (v+w) x = word i v x * word i w x := by
  simp [word]
public def args (x : Point n Y) : Space Y I ℂ := (x.2,fun u => word i (C.step u) x)
public def Plain (J : Set Y) (V : Set (Point n Y)) (F : Point n Y → ℂ) (a : Y → ℂ) :=
  ∃ H : Space Y I ℂ → ℂ, (∀ y ∈ J, AnalyticAt ℂ H (y,0)) ∧
    (∀ y, H (y,0)=a y) ∧ ∀ x ∈ V, F x = H (C.args x)
public def Reads (J : Set Y) (V : Set (Point n Y)) (F : Point n Y → ℂ) :=
  ∃ (P : Type) (_ : Fintype P) (s : P → Exponent (i.val+1)) (H : P → Space Y I ℂ → ℂ),
    (∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) ∧
    ∀ x ∈ V, F x = ∑ u, word i (s u) x * H u (C.args x)
variable {C} {F G : Point n Y → ℂ} {a b : Y → ℂ}
namespace Reads
lemma congr (h : C.Reads J V F) (he : ∀ x ∈ V, F x = G x) : C.Reads J V G := by
  obtain ⟨P,_,s,H,ha,hf⟩ := h
  exact ⟨P,_,s,H,ha,fun x hx => (he _ hx).symm.trans (hf _ hx)⟩
lemma single (v : Exponent (i.val+1)) {H : Space Y I ℂ → ℂ} (ha : ∀ y ∈ J, AnalyticAt ℂ H (y,0))
    (he : ∀ x ∈ V, F x = word i v x * H (C.args x)) : C.Reads J V F :=
  ⟨Unit,inferInstance,fun _ => v,fun _ => H,fun _ hy _ => ha _ hy,by simpa using he⟩
lemma plain (h : C.Plain J V F a) : C.Reads J V F := by
  obtain ⟨H,ha,_,he⟩ := h
  exact single 0 ha (by simpa using he)
lemma const (t : ℂ) : C.Reads J V (fun _ => t) :=
  single (H := fun _ => t) 0 (fun _ _ => analyticAt_const) (by simp)
lemma add (h : C.Reads J V F) (h' : C.Reads J V G) : C.Reads J V (fun x => F x + G x) := by
  obtain ⟨P,_,s,H,ha,hf⟩ := h
  obtain ⟨Q,_,t,K,hb,hg⟩ := h'
  refine ⟨P ⊕ Q,inferInstance,Sum.elim s t,Sum.elim H K,?_,?_⟩
  · rintro y hy (u|u)
    · exact ha y hy u
    exact hb y hy u
  intro x hx
  dsimp only
  rw [Fintype.sum_sum_type,hf _ hx,hg _ hx]
  rfl
lemma mul (h : C.Reads J V F) (h' : C.Reads J V G) : C.Reads J V (fun x => F x * G x) := by
  obtain ⟨P,_,s,H,ha,hf⟩ := h
  obtain ⟨Q,_,t,K,hb,hg⟩ := h'
  refine ⟨P × Q,inferInstance,fun u => s u.1+t u.2,fun u z => H u.1 z * K u.2 z,
    fun y hy u => (ha _ hy _).mul (hb _ hy _),?_⟩
  intro x hx
  dsimp only
  rw [Fintype.sum_prod_type,hf _ hx,hg _ hx,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp only
  rw [word_add]
  ring
lemma pow (h : C.Reads J V F) (q : ℕ) : C.Reads J V (fun x => F x ^ q) := by
  induction q with
  | zero => simpa using const (C := C) (J := J) (V := V) 1
  | succ q ih => simpa only [pow_succ] using ih.mul h
lemma sum {κ : Type} {s : Finset κ} {D : κ → Point n Y → ℂ}
    (h : ∀ k ∈ s, C.Reads J V (D k)) : C.Reads J V (fun x => ∑ k ∈ s, D k x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (C := C) (J := J) (V := V) 0
  | @insert u s hu ih =>
    simp only [Finset.sum_insert hu]
    exact (h u (by simp)).add (ih fun k hk => h _ (by simp [hk]))
end Reads
end Catalogue
end Hilbert16.Transfer
end
end -- module Hilbert16.Transfer.Comparable.Catalogue
section -- module Hilbert16.Transfer.Comparable.Plain
noncomputable section
namespace Hilbert16.Transfer
open Flags Flags.Layout Generated Set Filter Topology
variable {n : ℕ} {Y I : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [Fintype I] {J : Set Y} {V : Set (Point n Y)} {i : Fin (n+1)}
namespace Catalogue.Plain
variable {C : Catalogue i I} {F G : Point n Y → ℂ} {a b : Y → ℂ}
lemma congr (h : C.Plain J V F a) (he : ∀ x ∈ V, F x = G x) (hc : ∀ y, a y = b y) :
    C.Plain J V G b := by
  obtain ⟨H,hH,ha,hf⟩ := h
  exact ⟨H,hH,fun y => (ha y).trans (hc y),fun x hx => (he _ hx).symm.trans (hf _ hx)⟩
lemma ord (h : AnalyticOnNhd ℂ a J) : C.Plain J V (fun x => a x.2) a :=
  ⟨fun x => a x.1,fun _ hy => (h _ hy).comp_of_eq analyticAt_fst rfl,fun _ => rfl,fun _ _ => rfl⟩
lemma const (t : ℂ) : C.Plain J V (fun _ => t) (fun _ => t) :=
  ord (a := fun _ => t) (fun _ _ => analyticAt_const)
lemma coord (u : I) : C.Plain J V (word i (C.step u)) (fun _ => 0) :=
  ⟨fun x => x.2 u,fun _ _ =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) u).analyticAt _).comp analyticAt_snd,
    fun _ => rfl,fun _ _ => rfl⟩
lemma add (h : C.Plain J V F a) (h' : C.Plain J V G b) :
    C.Plain J V (fun x => F x + G x) (fun y => a y + b y) := by
  obtain ⟨H,hH,ha,hf⟩ := h
  obtain ⟨K,hK,hb,hg⟩ := h'
  exact ⟨fun z => H z + K z,fun _ hy => (hH _ hy).add (hK _ hy),
    fun y => congrArg₂ (· + ·) (ha y) (hb y),fun x hx => congrArg₂ (· + ·) (hf _ hx) (hg _ hx)⟩
lemma mul (h : C.Plain J V F a) (h' : C.Plain J V G b) :
    C.Plain J V (fun x => F x * G x) (fun y => a y * b y) := by
  obtain ⟨H,hH,ha,hf⟩ := h
  obtain ⟨K,hK,hb,hg⟩ := h'
  exact ⟨fun z => H z * K z,fun _ hy => (hH _ hy).mul (hK _ hy),
    fun y => congrArg₂ (· * ·) (ha y) (hb y),fun x hx => congrArg₂ (· * ·) (hf _ hx) (hg _ hx)⟩
lemma inv (h : C.Plain J V F a) (hz : ∀ y ∈ J, a y ≠ 0) :
    C.Plain J V (fun x => (F x)⁻¹) (fun y => (a y)⁻¹) := by
  obtain ⟨H,hH,ha,hf⟩ := h
  exact ⟨fun z => (H z)⁻¹,fun _ hy => (hH _ hy).inv ((ha _).trans_ne (hz _ hy)),
    fun y => congrArg _ (ha y),fun x hx => congrArg _ (hf _ hx)⟩
lemma comp {u : ℂ × Y → ℂ} (h : C.Plain J V F a) (hu : ∀ y ∈ J, AnalyticAt ℂ u (a y,y)) :
    C.Plain J V (fun x => u (F x,x.2)) (fun y => u (a y,y)) := by
  obtain ⟨H,hH,ha,hf⟩ := h
  refine ⟨fun z => u (H z,z.1),fun _ hy =>
    (hu _ hy).comp_of_eq ((hH _ hy).prod analyticAt_fst) (Prod.ext (ha _) rfl),?_,?_⟩
  · exact fun y => congrArg (fun v => u (v,y)) (ha y)
  exact fun x hx => congrArg (fun v => u (v,x.2)) (hf _ hx)
lemma sum {κ : Type} {s : Finset κ} {D : κ → Point n Y → ℂ}
    (h : ∀ k ∈ s, C.Plain J V (D k) (fun _ => 0)) :
    C.Plain J V (fun x => ∑ k ∈ s, D k x) (fun _ => 0) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (C := C) (J := J) (V := V) 0
  | @insert u s hu ih =>
    simp only [Finset.sum_insert hu]
    simpa only [add_zero] using (h u (by simp)).add (ih fun k hk => h _ (by simp [hk]))
end Catalogue.Plain
end Hilbert16.Transfer
end
end -- module Hilbert16.Transfer.Comparable.Plain
section -- module Hilbert16.Transfer.Comparable.View
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
public structure View (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (r : Fin (n+1)) : Prop where
  dep : L.dep r
  analytic : ∀ j, AnalyticOnNhd ℂ (bg j) J
namespace View
variable {r s j : Fin (n+1)} (P : L.View bg J r) {V : Set (Point n Y)}
public def Level (_P : L.View bg J r) := {s : Fin (n+1) // L.dep s ∧ s ≤ r}
public abbrev Slots := P.Level × Fin (n+1)
public instance : Fintype P.Level := inferInstanceAs (Fintype {s : Fin (n+1) // L.dep s ∧ s ≤ r})
public def freq (_P : L.View bg J r) (s : Fin (n+1)) := exponent (prev r) (L.coeff s)
public def move (p : P.Slots) :=
  if p.2 < p.1.val ∧ L.dep p.2 then P.freq p.1.val - P.freq p.2 else P.freq p.1.val
lemma pos [l.NeBot] (p : P.Slots) : 0 < P.move p := by
  obtain ⟨⟨s,hs,hv⟩,j⟩ := p
  have hv' := le_prev ((L.child_lt hs).trans_le hv)
  unfold move
  split
  next h =>
    obtain ⟨_,k,hk,hd⟩ := L.head_difference hs h.2 h.1
    exact exponent_pos (hk.trans hv') hd
  exact exponent_pos hv' (L.head_child hs)
public def book [l.NeBot] : Catalogue (prev r) P.Slots := ⟨P.move,P.pos⟩
public def Good (x : Point n Y) := ∀ s, L.dep s → s ≤ r →
  x.1 s = Catalogue.word (prev r) (-P.freq s) x * Complex.exp (bg s x.2)
variable {β : Type} {m : Filter β} {T : L.Moving m A B U p} {ord : β × ℂ → Y}
lemma good [m.NeBot] (h : T.Inputs bg J K ord) :
    ∀ᶠ x in T.points 0 (T.zone r), P.Good (T.point ord x) := by
  filter_upwards [h.background.filter_mono (T.zone_le (Fin.zero_le r) 0)] with x hx s hs hv
  change T.Z s x = Complex.exp (-charge (T.stack (prev r).isLt) (exponent (prev r) (-L.coeff s)) x) *
    Complex.exp (bg s (ord x))
  rw [T.charge_eq,T.child_eq hs (le_prev ((L.child_lt hs).trans_le hv)),hx _ hs,← Complex.exp_add]
  simp [Moving.layer]
variable [l.NeBot] (h : ∀ x ∈ V, P.Good x)
include h
lemma scale (hs : L.dep s) (hv : s ≤ r) : P.book.Reads J V (fun x => x.1 s) :=
  Catalogue.Reads.single (-P.freq s) (H := fun x => Complex.exp (bg s x.1))
    (fun _ hy => ((P.analytic s _ hy).comp analyticAt_fst).cexp) (fun x hx => h x hx s hs hv)
lemma inverse (hs : L.dep s) (hv : s ≤ r) :
    P.book.Plain J V (fun x => (x.1 s)⁻¹) (fun _ => 0) := by
  let u : P.Slots := (⟨s,hs,hv⟩,s)
  have he : P.book.step u = P.freq s := by simp [book,move,u]
  have ht : AnalyticOnNhd ℂ (fun y => Complex.exp (-bg s y)) J := fun _ hy => (P.analytic s _ hy).neg.cexp
  refine ((Catalogue.Plain.coord (V := V) (C := P.book) u).mul (.ord ht)).congr ?_ (by simp)
  intro x hx
  rw [he,h _ hx s hs hv]
  simp [Catalogue.word,Complex.exp_neg,mul_comm]
set_option maxHeartbeats 800000 in
lemma ratio (hs : L.dep s) (hv : s ≤ r) (hj : L.dep j) (hl : j < s) :
    P.book.Plain J V (fun x => x.1 j / x.1 s) (fun _ => 0) := by
  let u : P.Slots := (⟨s,hs,hv⟩,j)
  have he : P.book.step u = P.freq s - P.freq j := by simp [book,move,u,hj,hl]
  have ht : AnalyticOnNhd ℂ (fun y => Complex.exp (bg j y - bg s y)) J :=
    fun _ hy => ((P.analytic j _ hy).sub (P.analytic s _ hy)).cexp
  refine ((Catalogue.Plain.coord (V := V) (C := P.book) u).mul (.ord ht)).congr ?_ (by simp)
  intro x hx
  rw [he,h _ hx s hs hv,h _ hx j hj (hl.le.trans hv),Complex.exp_sub]
  simp [Catalogue.word,div_eq_mul_inv]
  ring
end View
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Comparable.View
section -- module Hilbert16.Transfer.Comparable.Clock
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace View
variable {r s j : Fin (n+1)} (P : L.View bg J r) {V : Set (Point n Y)}
include P in
lemma nonzero : r ≠ 0 := ((Fin.zero_le _).trans_lt (L.child_lt P.dep)).ne'
lemma value_ne {x : Point n Y} (hx : P.Good x) (hs : L.dep s) (hv : s ≤ r) : x.1 s ≠ 0 := by
  rw [hx s hs hv]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma word_eq (c : Fin (n+1) → ℝ) (i : Fin (n+1)) (x : Point n Y) :
    Catalogue.word i (exponent i c) x = Complex.exp (-(∑ j ∈ Finset.Iic i, (c j:ℂ)*x.1 j)) := by
  unfold Catalogue.word
  apply congrArg (fun a => Complex.exp (-a))
  refine Finset.sum_bij (fun u _ => down i.isLt u) (fun u _ => Finset.mem_Iic.mpr (down_le _ u)) ?_ ?_ ?_
  · intro u _ v _ he
    have ht := congrArg Fin.val he
    simp only [down_val] at ht
    exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨u,hu⟩ := down_exists i.isLt (Finset.mem_Iic.mp hj)
    exact ⟨u,Finset.mem_univ _,hu⟩
  intro u _
  exact Complex.real_smul
public structure Clock (P : L.View bg J r) where
  c : Fin (n+1) → ℝ
  a : Y → ℂ
  analytic : AnalyticOnNhd ℂ a J
  dep : ∀ j < r, c j ≠ 0 → L.dep j
namespace Clock
variable {P} (D : P.Clock) {ρ : ℝ}
public def low (s : Fin (n+1)) (x : Point n Y) := (∑ j ∈ Finset.Iio s, (D.c j:ℂ)*x.1 j) + D.a x.2
public def high (s : Fin (n+1)) (ρ : ℝ) (x : Point n Y) := (ρ:ℂ)*x.1 s + D.low s x
lemma split : D.low r = (fun x => D.a x.2) ∨
    ∃ s < r, D.c s ≠ 0 ∧ D.low r = D.high s (D.c s) := by
  let H := (Finset.Iio r).filter (fun j => D.c j ≠ 0)
  rcases H.eq_empty_or_nonempty with h|h
  · left
    funext x
    have hv : ∀ j ∈ Finset.Iio r, D.c j = 0 := by simpa [H,Finset.filter_eq_empty_iff] using h
    simp only [low,add_eq_right]
    exact Finset.sum_eq_zero fun j hj => by simp [hv j hj]
  let s := H.max' h
  obtain ⟨hs,hv⟩ := Finset.mem_filter.mp (H.max'_mem h)
  refine Or.inr ⟨s,Finset.mem_Iio.mp hs,hv,funext fun x => ?_⟩
  unfold high low
  rw [← add_assoc,← Finset.sum_insert (s := Finset.Iio s) (f := fun j => (D.c j:ℂ)*x.1 j) (by simp)]
  congr 1
  symm
  refine Finset.sum_subset (Finset.insert_subset hs (Finset.Iio_subset_Iio (Finset.mem_Iio.mp hs).le)) fun u hu he => ?_
  have hz : D.c u = 0 := by
    by_contra hh
    have hi := H.le_max' u (Finset.mem_filter.mpr ⟨hu,hh⟩)
    exact he (by simpa only [Finset.mem_insert,Finset.mem_Iio,← le_iff_eq_or_lt] using hi)
  simp [hz]
variable [l.NeBot]
lemma exponential (k : ℝ) : P.book.Reads J V (fun x => Complex.exp (-(k:ℂ)*D.low r x)) := by
  refine Catalogue.Reads.single (exponent (prev r) (k • D.c)) (H := fun x => Complex.exp (-(k:ℂ)*D.a x.1))
    (fun _ hy => (analyticAt_const.mul ((D.analytic _ hy).comp analyticAt_fst)).cexp) ?_
  intro x _
  rw [word_eq,← Moving.iio_prev P.nonzero,← Complex.exp_add]
  simp [Catalogue.args,low,mul_add,Finset.mul_sum,mul_assoc]
variable (h : ∀ x ∈ V, P.Good x) (hs : L.dep s) (hv : s ≤ r)
include h hs hv
lemma scaled : P.book.Plain J V (fun x => D.low s x/x.1 s) (fun _ => 0) := by
  have ht (j) (hj : j ∈ Finset.Iio s) :
      P.book.Plain J V (fun x => (D.c j:ℂ)*x.1 j/x.1 s) (fun _ => 0) := by
    by_cases he : D.c j = 0
    · simpa [he] using Catalogue.Plain.const (C := P.book) (J := J) (V := V) 0
    have hu := Finset.mem_Iio.mp hj
    have hg := P.ratio h hs hv (D.dep _ (hu.trans_le hv) he) hu
    simpa only [mul_div_assoc,mul_zero] using (Catalogue.Plain.const (D.c j:ℂ)).mul hg
  have ho := (Catalogue.Plain.ord D.analytic).mul (P.inverse h hs hv)
  simpa only [low,add_div,Finset.sum_div,← div_eq_mul_inv,mul_zero,add_zero] using (Catalogue.Plain.sum ht).add ho
lemma normalized : P.book.Plain J V (fun x => D.high s ρ x/x.1 s) (fun _ => ρ) := by
  refine ((Catalogue.Plain.const (ρ:ℂ)).add (D.scaled h hs hv)).congr ?_ (by simp)
  intro x hx
  simp [high,add_div,P.value_ne (h _ hx) hs hv]
lemma read : P.book.Reads J V (D.high s ρ) := by
  have ht := (Catalogue.Reads.plain (D.normalized (ρ := ρ) h hs hv)).mul (P.scale h hs hv)
  exact ht.congr fun x hx => div_mul_cancel₀ _ (P.value_ne (h _ hx) hs hv)
lemma reciprocal (hρ : ρ ≠ 0) : P.book.Plain J V (fun x => (D.high s ρ x)⁻¹) (fun _ => 0) := by
  have ht := (D.normalized (ρ := ρ) h hs hv).inv (by simp [hρ])
  refine (ht.mul (P.inverse h hs hv)).congr ?_ (by simp)
  intro x hx
  rw [inv_div,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (P.value_ne (h _ hx) hs hv),one_mul]
omit hs hv in
lemma slope (E : P.Clock) (hρ : ρ ≠ 0) :
    P.book.Plain J V (fun x => E.low r x / D.high r ρ x) (fun _ => 0) := by
  have ht := (D.normalized (ρ := ρ) h P.dep le_rfl).inv (by simp [hρ])
  refine ((E.scaled h P.dep le_rfl).mul ht).congr ?_ (by simp)
  intro x hx
  rw [← div_eq_mul_inv,div_div_div_cancel_right₀ (P.value_ne (h _ hx) P.dep le_rfl)]
end Clock
end View
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Comparable.Clock
section -- module Hilbert16.Transfer.Comparable.Motion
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
variable {P} (D E : P.Clock) {ρ δ : ℝ}
  {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
  (h : T.Inputs bg J K ord)
include h
lemma bounded : ∃ C : ℝ, ∀ᶠ x in T.points 0 (T.zone s), ‖D.a (ord x)‖ ≤ C := by
  obtain ⟨C,hC⟩ := (h.band.compact.image_of_continuousOn (D.analytic.continuousOn.mono h.subset).norm).bddAbove
  exact ⟨C,(h.band.higher (Fin.zero_le _)).mem.mono fun _ hx => hC (mem_image_of_mem _ hx)⟩
lemma low_hol : ∀ᶠ x in T.points 0 (T.zone s), AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord (D.low s))) x.2 := by
  have ha := h.band.higher (Fin.zero_le s)
  have hl := (T.layer_hol D.c (Finset.Iio s) (fun _ h _ => (Finset.mem_Iio.mp h).le) 0).filter_mono
    (T.sectors 0 s)
  filter_upwards [ha.mem,ha.hol,hl] with x hx ho hl
  exact hl.add ((D.analytic _ (h.subset hx)).comp_of_eq ho rfl)
lemma high_hol : ∀ᶠ x in T.points 0 (T.zone s), AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord (D.high s ρ))) x.2 := by
  filter_upwards [D.low_hol h,(T.Z_hol (i := s) le_rfl 0).filter_mono (T.sectors 0 s)] with x hx hz
  exact (analyticAt_const.mul hz).add hx
lemma low_tends : Tendsto (fun x => T.eval ord (D.low s) x / T.Z s x) (T.points 0 (T.zone s)) (𝓝 0) := by
  obtain ⟨C,hC⟩ := D.bounded (s := s) h
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hf := T.sectors 0 s
  filter_upwards [hC,(T.layer_order D.c s 0 (half_pos he)).filter_mono hf,
    (((T.modulus_sector s 0).const_mul_atTop (half_pos he)).eventually_gt_atTop C).filter_mono hf] with x hx hy hz
  rw [dist_zero_right,norm_div,← T.modulus_eq,div_lt_iff₀ (show 0 < T.modulus s x from Real.exp_pos _)]
  have ht := norm_add_le (T.layer D.c (Finset.Iio s) x) (D.a (ord x))
  change ‖T.eval ord (D.low s) x‖ ≤ _ at ht
  linarith
lemma high_tends : Tendsto (fun x => T.eval ord (D.high s ρ) x / T.Z s x) (T.points 0 (T.zone s)) (𝓝 (ρ:ℂ)) := by
  have ht := (D.low_tends (s := s) h).const_add (ρ:ℂ)
  rw [add_zero] at ht
  refine ht.congr' (.of_forall fun x => ?_)
  change _ = ((ρ:ℂ)*T.Z s x + T.eval ord (D.low s) x) / T.Z s x
  rw [add_div,mul_div_cancel_right₀ _ (show T.Z s x ≠ 0 from Complex.exp_ne_zero _)]
lemma slope_tends (hρ : ρ ≠ 0) :
    Tendsto (fun x => T.eval ord (E.low r) x / T.eval ord (D.high r ρ) x) (T.points 0 (T.zone r)) (𝓝 0) := by
  have ht := (E.low_tends (s := r) h).div (D.high_tends (ρ := ρ) h) (by simp [hρ])
  rw [zero_div] at ht
  refine ht.congr' (.of_forall fun x => ?_)
  exact div_div_div_cancel_right₀ (show T.Z r x ≠ 0 from Complex.exp_ne_zero _) _ _
lemma eventually_ne : ∀ᶠ x in T.points 0 (T.zone r), D.low r = (fun x => D.a x.2) ∨ T.eval ord (D.low r) x ≠ 0 := by
  rcases D.split with h₀|⟨s,hs,hv,he⟩
  · exact .of_forall fun _ => Or.inl h₀
  have ht := (D.high_tends (ρ := D.c s) (s := s) h).eventually_ne (b₂ := (0:ℂ)) (by simp [hv])
  filter_upwards [ht.filter_mono (T.zone_le hs.le 0)] with x hx
  refine Or.inr fun hh => hx ?_
  rw [← he,hh,zero_div]
omit h in
public def mass := ∑ j ∈ Finset.Iio r, |D.c j|
lemma low_real (hA : 0 < A) (hd : D.mass/A < δ) :
    ∀ᶠ x in T.points 0 (T.zone r), |(T.eval ord (D.low r) x).re| < δ*T.re r x := by
  obtain ⟨C,hC⟩ := D.bounded (s := r) h
  filter_upwards [hC,T.layer_buffer D.c hA r 0,
    ((T.re_large r 0).const_mul_atTop (sub_pos.mpr hd)).eventually_gt_atTop C] with x hx hy hz
  change |(T.layer D.c (Finset.Iio r) x).re| ≤ D.mass/A*T.re r x at hy
  exact (abs_add_le (T.layer D.c (Finset.Iio r) x).re (D.a (ord x)).re).trans_lt
    (by linarith [Complex.abs_re_le_norm (D.a (ord x))])
lemma high_lower (hA : 0 < A) (hd : D.mass/A < ρ/2) :
    ∀ᶠ x in T.points 0 (T.zone r), ρ/2*T.re r x ≤ (T.eval ord (D.high r ρ) x).re := by
  obtain ⟨C,hC⟩ := D.bounded (s := r) h
  exact T.action_lower D.c hA (by unfold mass at hd; linarith) hC
lemma high_domain (hA : 0 < A) (hd : D.mass/A < ρ) :
    One.Domain (T.points 0 (T.zone r)) (T.eval ord (D.high r ρ)) := by
  obtain ⟨C,hC⟩ := D.bounded (s := r) h
  exact T.action_domain D.c hA hd hC
end Clock
end View
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Comparable.Motion
section -- module Hilbert16.Transfer.Slopes.Turn
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
public def cosine (i : Fin (n+1)) (x : β × ℂ) := Real.cos (T.logScale i x).im
public def speed (i : Fin (n+1)) (x : β × ℂ) := L.rate (T.a x.1) (T.b x.1) i x.2.re
lemma radial (i x) : T.re i x = T.modulus i x * T.cosine i x := Complex.exp_re _
lemma speed_gap (hj : j < i) (k O) : Tendsto (T.speed i-T.speed j) (T.points k O) atTop := by
  refine tendsto_atTop_mono' _ ?_ ((T.gap_large hj k O).atTop_div_const two_pos)
  filter_upwards [T.here k O] with x hx
  have hv := (T.back _ _).le.trans hx.2
  have ht := ((T.D x.1).gapRate hj).lower _ hv
  rw [(T.D x.1).rate_eq hj hv] at ht
  exact ht
lemma cosine_order (hj : j < i) (k) :
    ∀ᶠ x in T.points k (T.sector i), 0 ≤ T.cosine i x ∧ T.cosine i x ≤ T.cosine j x := by
  filter_upwards [T.here _ _] with x hx
  have hp := ((T.D x.1).strip i _ hx.1).phases _ hj
  have he := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (hx.1.2.2.trans (half_le_self Real.pi_pos.le)) hp.le
  rw [Real.cos_abs,Real.cos_abs] at he
  exact ⟨Real.cos_nonneg_of_mem_Icc (abs_le.mp hx.1.2.2),he⟩
lemma collar_turn (hj : j < i) (k) (he : ε ∈ Ioc (0:ℝ) 1) (H : ℝ) :
    ∀ᶠ x in T.points k (T.collar i ε), H*T.cosine i x ≤ T.cosine j x := by
  filter_upwards [T.here _ _,(T.speed_gap hj k _).eventually_ge_atTop (32*|H|)] with x hx hg
  have hu := (T.back _ _).le.trans hx.2
  let D := T.D x.1
  have hp := (D.strip i x.2 ⟨hu,hx.1.1,hx.1.2.1⟩).phases j hj
  have h₁ : T.speed i x*T.cosine i x + (T.speed i x - T.speed j x) ≤ 16*T.speed i x*T.cosine j x := hp.lower
  have h₂ : T.speed i x*T.cosine i x ≤ 3/2*ε := hx.1.2.2.2
  have h₃ : 2/3*ε ≤ T.speed i x*T.cosine i x := hx.1.2.2.1
  have hv : 0 < T.speed i x := D.rate_pos i hu
  have hi : 0 ≤ T.speed i x*T.cosine i x := by linarith [he.1]
  have hh : T.speed i x*T.cosine i x ≤ 2 := by linarith [he.2]
  apply le_of_mul_le_mul_left _ hv
  change 32*|H| ≤ T.speed i x-T.speed j x at hg
  linarith only [h₁,hg,hi,mul_le_mul (le_abs_self H) hh hi (abs_nonneg H)]
lemma direction (i k) : ∀ᶠ x in T.points k (T.sector i), 0 ≤ signed x.2.im (T.logScale i x).im := by
  filter_upwards [T.here _ _] with x hx
  let D := T.D x.1
  let u := x.2.re
  let v := x.2.im
  have hu : -B ≤ u := hx.1.1
  have hv : |v| ≤ 2/L.rate (T.a x.1) (T.b x.1) i u :=
    (le_div_iff₀ (D.rate_pos _ hu)).mpr hx.1.2.1
  have hh := ((D.geo i).at_height hu).turn.angle_nonneg ⟨abs_nonneg _,hv⟩
  have he : Flags.point u v=x.2 := point_re_im _
  unfold signed
  split
  next h =>
    rw [abs_of_nonneg (show 0 ≤ v from h),phase,he] at hh
    exact hh
  next h =>
    rw [abs_of_nonpos (show v ≤ 0 from le_of_not_ge h),phase,point_neg,
      L.path_conj _ ((D.geo i).symmetric _ (by linarith) _ hv),Complex.conj_im,he] at hh
    exact hh
lemma tilt_pos (hj : j < i) (k) :
    ∀ᶠ x in T.points k (T.sector i), 0 ≤ (T.Z j x / T.Z i x).re := by
  filter_upwards [T.direction i k,(T.direction j k).filter_mono (T.nested_log hj.le k),T.here _ _] with x hi hj' hx
  have h₁ : |(T.logScale i x).im| ≤ Real.pi/2 := hx.1.2.2
  have h₂ : |(T.logScale j x).im| ≤ Real.pi/2 := ((T.D x.1).sector_mono hj.le hx.1).2.2
  rw [abs_le] at h₁ h₂
  change 0 ≤ (Complex.exp _ / Complex.exp _).re
  rw [← Complex.exp_sub,Complex.exp_re,Complex.sub_im]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
  change (T.logScale j x).im-(T.logScale i x).im ∈ Icc _ _
  unfold signed at hi hj'
  split_ifs at hi hj' <;> constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Slopes.Turn
section -- module Hilbert16.Transfer.Side.Border
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
variable {u : Filter (β × ℂ)}
public structure Border (i : Fin (n+1)) (u : Filter (β × ℂ)) : Prop where
  annulus : u ≤ T.points 0 (T.annulus i)
  collar : ∀ᶠ x in u, ∃ ε ∈ Icc (0:ℝ) 1, x.2 ∈ T.collar i ε x.1
  narrow : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ x in u, T.re i x ≤ δ*T.modulus i x
lemma collar_border [m.NeBot] (i) (he : ε ∈ Ioc (0:ℝ) 1) : T.Border i (T.points 0 (T.collar i ε)) :=
  ⟨T.collar_annulus i 0 he,(T.here _ _).mono fun _ hx => ⟨ε,⟨he.1.le,he.2⟩,hx.1⟩,T.collar_narrow i 0 he⟩
lemma flank_border [m.NeBot] (i k) : T.Border i (T.flank i k) := by
  refine ⟨(T.flank_annulus i k).trans (T.later (Nat.zero_le k)),?_,T.flank_narrow i k⟩
  refine ⟨1,one_pos,?_⟩
  filter_upwards [T.here _ _] with x hx hv
  let D := T.D x.1
  have he := D.zone_sector i hx.1
  have hh : 0 ≤ D.margin i x.2 := mul_nonneg (D.rate_pos i he.1).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp he.2.2))
  refine ⟨D.margin i x.2,⟨hh,hv.le⟩,he.2.1,he.2.2,?_,?_⟩ <;> unfold TestPath.margin at * <;> linarith
variable {T} (hb : T.Border i u)
include hb
lemma Border.zone : u ≤ T.points 0 (T.zone i) := hb.annulus.trans (T.annulus_zone _ _)
lemma Border.broad : ∀ᶠ x in u, 1/4 ≤ (T.D x.1).breadth i x.2 := by
  filter_upwards [hb.collar,(T.here _ _).filter_mono hb.zone] with x hx hu
  obtain ⟨_,he,hx⟩ := hx
  exact (T.D x.1).collar_breadth ((T.back _ _).le.trans hu.2) he.2 hx
lemma Border.height (N : ℕ) (hd : 0 < δ) : ∀ᶠ x in u, 1 ≤ |x.2.im|^N * Real.exp (δ*T.re i x) := by
  filter_upwards [(T.height_bound _ _ N hd).filter_mono hb.zone,hb.broad] with x hx hv
  exact hx (by linarith)
lemma Border.small {v : β × ℂ → ℝ} (h : T.PoleSmall i v) (hd : 0 < δ) :
    ∀ᶠ x in u, |v x| ≤ Real.exp (δ*T.re i x) := by
  obtain ⟨N,h⟩ := h
  filter_upwards [(h _ (half_pos hd)).filter_mono hb.annulus,hb.height N (half_pos hd)] with x hx hh
  refine (spend_height (abs_nonneg _) hh hx).trans_eq ?_
  rw [← add_mul,add_halves]
lemma Border.turn (hj : j < i) (H : ℝ) : ∀ᶠ x in u, H*T.cosine i x ≤ T.cosine j x := by
  filter_upwards [hb.collar,(T.here _ _).filter_mono hb.zone,
    ((T.speed_gap hj 0 _).eventually_ge_atTop (32*|H|)).filter_mono hb.zone] with x hc hx hg
  obtain ⟨ε,he,hc⟩ := hc
  have hu := (T.back _ _).le.trans hx.2
  let D := T.D x.1
  have hp := (D.strip i x.2 ⟨hu,hc.1,hc.2.1⟩).phases j hj
  have h₁ : T.speed i x*T.cosine i x + (T.speed i x - T.speed j x) ≤ 16*T.speed i x*T.cosine j x := hp.lower
  have h₂ : T.speed i x*T.cosine i x ≤ 3/2*ε := hc.2.2.2
  have h₃ : 2/3*ε ≤ T.speed i x*T.cosine i x := hc.2.2.1
  have hv : 0 < T.speed i x := D.rate_pos i hu
  have hi : 0 ≤ T.speed i x*T.cosine i x := by linarith [he.1]
  have hh : T.speed i x*T.cosine i x ≤ 2 := by linarith [he.2]
  apply le_of_mul_le_mul_left _ hv
  change 32*|H| ≤ T.speed i x-T.speed j x at hg
  linarith only [h₁,hg,hi,mul_le_mul (le_abs_self H) hh hi (abs_nonneg H)]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Side.Border
section -- module Hilbert16.Flags.ResponseBorder
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
open Layout Transfer Asymptotics
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (b : Fin (n+1)) (x : β → Point n Y)
variable {L b} {A B U p : ℝ} [m.NeBot] {T : L.Moving m A B U p}
  {e : Filter (β × ℂ)} (ord : β × ℂ → Y)
  (h : T.Border b e)
include h
theorem borderCost (j : Fin (n+1)) (s : Option (Fin (n+1))) (hd : L.dep j) (hj : b ≤ j)
    (hl : L.child j < b) (hs : ∀ k ∈ s,k < b) (C : ℝ) :
    ∀ᶠ t in e,C*T.re b t ≤ compensated j s (T.point ord t) := by
  rcases hj.eq_or_lt with rfl|hj
  · cases s with
    | none =>
      let K := max C 1
      have hK : 0 < K := one_pos.trans_le (le_max_right _ _)
      filter_upwards [h.narrow (one_div_pos.mpr hK),((T.re_large b 0).eventually_ge_atTop 0).filter_mono h.zone]
        with t ht hv
      change C*T.re b t ≤ ‖T.Z b t‖ * 1
      rw [← T.modulus_eq,mul_one]
      rw [one_div_mul_eq_div,le_div_iff₀ hK,mul_comm] at ht
      exact (mul_le_mul_of_nonneg_right (le_max_left C 1) hv).trans ht
    | some k =>
      filter_upwards [h.turn (hs k rfl) C] with t ht
      change C*T.re b t ≤ ‖T.Z b t‖ * (T.re k t / ‖T.Z k t‖)
      rw [← T.modulus_eq,← T.modulus_eq,T.radial,T.radial,
        mul_div_cancel_left₀ _ (show T.modulus k t ≠ 0 from (Real.exp_pos _).ne'),mul_left_comm]
      exact mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)
  filter_upwards [(T.compensation ord b 0 one_pos (max C 0)).filter_mono h.zone] with t ht
  have he := (ht.dominates j s hd hj hl.le (fun k hk => (hs k hk).le)).2
  change max C 0 * (1+T.re b t) ≤ 1 * _ at he
  rw [one_mul] at he
  exact (mul_le_mul (le_max_left C 0) (le_add_of_nonneg_left zero_le_one) ht.nonneg (le_max_right C 0)).trans he
omit h in
lemma scale_slow {e : Filter (β × ℂ)} (he : e ≤ T.points 0 (T.zone b)) (j : Fin (n+1)) (hj : j ≤ b)
    (ht : ∀ᶠ t in e,T.re j t ≤ T.re b t) : Rate e (T.re b) 0 (T.Z j) := by
  intro a ha
  filter_upwards [(T.log_small j 0 (neg_pos.mpr ha)).filter_mono (he.trans (T.zone_le hj 0)),ht] with t ht hs
  rw [← T.modulus_eq,Moving.modulus,Real.exp_le_exp]
  exact ht.trans (mul_le_mul_of_nonneg_left hs (neg_nonneg.mpr ha.le))
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseBorder
section -- module Hilbert16.Flags.ResponseJunction
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
open Layout Transfer Asymptotics
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (b : Fin (n+1)) (x : β → Point n Y)
variable {L} {A B U p : ℝ} (T : L.Moving m A B U p)
    (ord : β × ℂ → Y)
lemma narrowBorder [m.NeBot] : T.Border b (T.narrow b 0) :=
  ⟨fun _ h => Moving.tiny.mono (fun _ hd => (T.collar_border b hd).annulus h),
    Moving.tiny.mono (fun _ hd => (T.collar_border b hd).collar),
    fun ha => Moving.tiny.mono (fun _ hd => (T.collar_border b hd).narrow ha)⟩
lemma narrowHeight [m.NeBot] {j : Fin (n+1)} (hj : j < b) : T.re j =o[T.narrow b 0] T.re b := by
  refine IsLittleO.of_bound fun c hc => ?_
  have hg := ((T.re_large j 0).mono_left ((T.narrow_zone b 0).trans (T.zone_le hj.le 0)))
  have he : ∀ᶠ t in T.narrow b 0,T.re j t ≤ c*T.re b t := by
    refine Moving.tiny.mono fun ε hε => ?_
    exact (T.core_order hj ⟨half_pos hε.1,by linarith [hε.2]⟩ hc 0).filter_mono (T.collar_core b 0 hε)
  filter_upwards [he,hg.eventually_ge_atTop 0,(T.narrow_large b 0).eventually_ge_atTop 0] with t ht hj hb
  rwa [Real.norm_of_nonneg hj,Real.norm_of_nonneg hb]
lemma eventually_le {f g : β → ℝ} (h : f =o[m] g) (hg : Tendsto g m atTop) : ∀ᶠ t in m,f t ≤ g t := by
  filter_upwards [h.bound one_pos,hg.eventually_ge_atTop 0] with t ht hg
  rw [one_mul,Real.norm_of_nonneg hg,Real.norm_eq_abs] at ht
  exact (le_abs_self _).trans ht
theorem narrowOverlap [m.NeBot] : Overlap L b (T.point ord) (T.narrow b 0) := by
  refine ⟨fun j hj => (T.re_large j 0).mono_left ((T.narrow_zone b 0).trans (T.zone_le hj 0)),
    fun _ hj => narrowHeight b T hj,fun j hj => ?_,borderCost ord (narrowBorder b T)⟩
  refine scale_slow (T.narrow_zone b 0) j hj ?_
  rcases hj.eq_or_lt with rfl|hj
  · exact .of_forall fun _ => le_rfl
  exact eventually_le (narrowHeight b T hj) (T.narrow_large _ _)
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] (L)
    (bg : Fin (n+1) → Y → ℂ) (J : Set Y)
theorem sideOverlap : Overlap L b id (L.sideFilter bg J b) := by
  refine ⟨fun _ hj => L.side_large bg J b hj,fun _ hj => L.side_separated bg J b hj le_rfl,
    fun j hj d hd => ?_,fun j s hj hu hl hs C => ?_⟩
  · have ht : ∀ᶠ z in L.sideFilter bg J b, height j z ≤ height b z := by
      rcases hj.eq_or_lt with rfl|hj
      · exact .of_forall fun _ => le_rfl
      exact eventually_le (L.side_separated bg J b hj le_rfl) (L.side_large bg J b le_rfl)
    obtain ⟨k,hk⟩ := ht
    refine ⟨k,?_⟩
    filter_upwards [hk] with A ha β m _ B U p T ord K hi
    exact scale_slow (T.flank_border b k).zone j hj (ha T hi) _ hd
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  exact borderCost ord (T.flank_border b 0) j s hj hu hl hs C
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseJunction
section -- module Hilbert16.Flags.ResponsePrice
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
open Layout Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
    (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1)) (P : Probe (Point n Y))
    (F : Point n Y → ℂ) (H : RowFormula n Y)
public abbrev HeightBound (t : P.I → ℂ) := Rate P.l (Complex.re ∘ P.z) 0 (fun j => |(t j).im|⁻¹)
omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] in
theorem price_bound {t : P.I → ℂ} (h : HeightBound P t) (C : ℝ) :
    Rate P.l (Complex.re ∘ P.z) 0 (fun j => Real.exp (C*costHeight i (t j))) := by
  by_cases hi : i = Fin.last n
  · simpa [costHeight,hi] using Rate.const P.large (1:ℝ)
  let A := max C 1
  have ha : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
  have ht := (Rate.const P.large (1:ℝ)).add h P.large
  intro b hb
  filter_upwards [ht (b/A) (div_neg_of_neg_of_pos hb ha)] with j hj
  let q := 1+|(t j).im|⁻¹
  have hq : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_exp,costHeight,if_neg hi]
  change ‖q‖ ≤ _ at hj
  rw [Real.norm_of_nonneg (zero_le_one.trans hq),← Real.log_le_iff_le_exp (one_pos.trans_le hq)] at hj
  refine (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.log_nonneg hq)).trans ?_
  calc
    _ ≤ A * (-(b/A) * (P.z j).re) := mul_le_mul_of_nonneg_left hj ha.le
    _ = _ := by dsimp only [comp_apply];field_simp
variable {L bg i P F H} {t : P.I → ℂ}
omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] in
theorem Lag.price (h : Lag L i P) (hh : HeightBound P t) (C : ℝ)
    (hi : ∀ᶠ j in P.l,0 ≤ height i (P.point j)) :
    Rate P.l (Complex.re ∘ P.z) 0 (fun j => Real.exp (jetPrice i (P.point j) (t j) C * (1+height i (P.point j)))) := by
  have hv := (h.growth C).product (price_bound i P hh C)
    (v := fun j => Real.exp (C*(1+height i (P.point j))) * Real.exp (C*costHeight i (t j)))
    (.of_forall fun _ => norm_mul_le _ _)
  rw [zero_add] at hv
  refine hv.congr ?_
  filter_upwards [hi] with j hj
  rw [← Real.exp_add]
  change Real.exp _ = Real.exp (C * (1+costHeight i (t j)/(1+height i (P.point j))) * (1+height i (P.point j)))
  have he : 1+height i (P.point j) ≠ 0 := by linarith
  congr 1; field_simp
omit [NormedSpace ℂ Y] in
lemma size_nonneg (k : ℕ) (f : Point n Y → ℂ) (z : Point n Y) : 0 ≤ jetSize k f z := by
  unfold jetSize; positivity
theorem Lag.measured (h : Lag L i P) (hh : HeightBound P t) (hi : ∀ᶠ j in P.l,0 ≤ height i (P.point j))
    (hf : ∀ N, ∃ r > 0, ∃ C, ∀ᶠ j in P.l, L.FrozenAt bg i F H N r (jetPrice i (P.point j) (t j) C) (P.point j)) :
    Measured L bg i P F H := by
  refine ⟨fun N => ?_,fun N => ?_,fun N a b _ => ?_⟩
  · obtain ⟨r,_,C,hC⟩ := hf N
    exact hC.mono fun _ h => ⟨_,_,h⟩
  · obtain ⟨r,_,C,hC⟩ := hf N
    refine (h.price hh C hi).of_le ?_
    filter_upwards [hC] with j hj
    rw [Real.norm_of_nonneg (size_nonneg ..),Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact hj.growth
  obtain ⟨r,hr,C,hC⟩ := hf N
  filter_upwards [hC,h.defect r hr b] with j hj hk
  rw [Real.norm_of_nonneg (size_nonneg ..)]
  exact hk _ hj.error
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponsePrice
section -- module Hilbert16.Flags.ResponseAngular
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
open Layout Transfer Asymptotics
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (b : Fin (n+1)) (x : β → Point n Y)
variable {L b} {A B U p : ℝ} [m.NeBot] {T : L.Moving m A B U p}
  {e : Filter (β × ℂ)} (ord : β × ℂ → Y)
  (h : T.Border b e)
omit [m.NeBot] in
include h in
theorem borderHeight : Rate e (T.re b) 0 (fun z => |z.2.im|⁻¹) := by
  intro a ha
  filter_upwards [h.height 1 (neg_pos.mpr ha)] with z hz
  rw [pow_one] at hz
  have hi : 0 < |z.2.im| := pos_of_mul_pos_left (zero_lt_one.trans_le hz) (Real.exp_nonneg _)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hi.le),← one_div,div_le_iff₀ hi,mul_comm]
  exact hz
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
    {bg : Fin (n+1) → Y → ℂ} {i : Fin (n+1)} {J : Set Y} {P : Probe (Point n Y)}
    {F : Point n Y → ℂ} {H : RowFormula n Y} {z : P.I → Point n Y} {place : P.I → ℂ}
theorem Overlap.trial (ho : Overlap L b z P.l) (hi : i.val+1 = b.val) (hz : P.z = coord b ∘ z)
    (he : Nearby (b := b) (x := z) (m := P.l) P.point)
    (hq : ∀ᶠ w in P.l,L.Balanced bg (z w))
    (q : P.I → Point n Y) (v : Y) (hu : P.sample = fun w => L.trialPoint bg v (q w))
    (hc : IsCompact J) (ha : ∀ j,L.dep j → AnalyticOnNhd ℂ (bg j) J)
    (hv : ∀ᶠ w in P.l,(z w).2 ∈ J ∧ (P.point w).2 ∈ J)
    (hh : HeightBound P place)
    (hr : ∀ N, ∃ r > 0, ∃ C, ∀ᶠ j in P.l,
      L.FrozenAt bg i F H N r (jetPrice i (P.point j) (place j) C) (P.point j)) :
    P.Jets (fun j => F ∘ P.sample j) := by
  have hs := Sampling.trial L bg i P q v hu hc ha (hv.mono fun _ h => h.2) (fun j hj => by
    rw [hz]; exact ho.near_slow he (by omega))
  have ht := he.of_compact hq (hs.balanced.mono fun _ h => h.self_of_nhds) hc ha hv
  have hl := ho.near_lag z he ht hi hz
  have hp : ∀ᶠ t in P.l,0 ≤ height i (P.point t) :=
    (ho.near_size he (show i < b by omega)).mono fun _ h => (half_pos h.1).le.trans h.2.1
  exact (hl.measured hh hp hr).jets hs
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseAngular
section -- module Hilbert16.Flags.Segment.Border
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
  {φ : γ → β} (hφ : Tendsto φ k m) (v : ι → ℂ) (s : γ → ℂ)
variable (P) (i : Fin (n+1))
public def margin (x : β) := L.rate (P.anchor x) (P.background x) i (P.place x).re * L.cosine (P.anchor x) (P.background x) i (P.place x)
public def cuff (ε : ℝ) := m ⊓ 𝓟 {x | P.place x ∈ L.goodCollar (P.anchor x) (P.background x) i ε}
public def joint := (𝓝[>] (0:ℝ)).bind (P.cuff i)
public def rim (p : ℝ) := m ⊓ (⨅ A : ℝ,𝓟 {x | P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i}) ⊓
  comap (P.margin i) (𝓝 0)
variable {i}
public def border (p : ℝ) (i : Fin (n+1)) (side : Bool) := if side then P.rim i p else P.joint i
lemma joint_le (i) : P.joint i ≤ m := fun _ h => eventually_bind.mpr (.of_forall fun ε => (show P.cuff i ε ≤ m from inf_le_left) h)
lemma rim_le (i p) : P.rim i p ≤ m := inf_le_left.trans inf_le_left
lemma border_le (p i side) : P.border p i side ≤ m := by
  cases side
  · exact P.joint_le i
  exact P.rim_le i p
lemma rim_zone (i p A) : ∀ᶠ x in P.rim i p,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i :=
  le_principal_iff.mp ((inf_le_left.trans inf_le_right).trans (iInf_le _ A))
lemma rim_margin (i p) : Tendsto (P.margin i) (P.rim i p) (𝓝 0) := tendsto_comap.mono_left inf_le_right
end Hilbert16.Flags.Layout.TargetFamily
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  (L : Layout f l n) {B C p : ℝ} (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
public def sampleBorder (i : Fin (n+1)) (side : Bool) : Filter (Point n (ι → ℂ)) where
  sets := {s | ∀ {β : Type} {m : Filter β} [m.NeBot] {d : ℕ} {B C p : ℝ}
    (P : L.TargetFamily m B (Y:=ι → ℂ)) {Q : β → Gaussian.Request ι d},
      P.TargetJets bg Q → Gaussian.Request.Receding Q y C m → 2 ≤ p → ∀ᶠ x in P.border p i side,P.point x ∈ s}
  univ_sets := @fun _ _ _ _ _ _ _ _ _ _ _ _ => univ_mem
  sets_of_superset := @fun _ _ h he _ _ _ _ _ _ _ P _ hP ht hp => (h P hP ht hp).mono fun _ x => he x
  inter_sets := @fun _ _ h he _ _ _ _ _ _ _ P _ hP ht hp => (h P hP ht hp).and (he P hP ht hp)
variable {L y bg} {P : L.TargetFamily m B (Y:=ι → ℂ)} {Q : β → Gaussian.Request ι d}
theorem TargetFamily.TargetJets.arrives_border (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hp : 2 ≤ p) (i : Fin (n+1)) (side : Bool) :
    Tendsto P.point (P.border p i side) (L.sampleBorder y bg i side) := by
  rcases m.eq_or_neBot with hm|hm
  · rw [show P.border p i side = ⊥ from bot_unique ((P.border_le ..).trans_eq hm)]
    simp
  exact fun _ he => he P h ht hp
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Segment.Border
section -- module Hilbert16.Flags.Segment.Tested
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
  {J K : Set (ι → ℂ)} {U : ℝ} {a : ℕ}
namespace Tested
variable (T : P.Tested bg J K a A U p) (i : Fin (n+1))
include T
lemma margin : ∀ᶠ x in m, (T.family.D x).margin i (P.place x) = P.margin i x := by
  filter_upwards [T.same,T.stage] with x hx ht
  have hu := (T.family.back _ _).le.trans ht
  unfold TestPath.margin TargetFamily.margin cosine
  rw [hx.2.1.rates (T.family.D x) hu,hx.2.1.path,hx.1]
lemma cuff (ε : ℝ) : Tendsto P.select (P.cuff i ε) (T.family.points a (T.family.collar i ε)) := by
  intro s hs
  refine eventually_inf_principal.mpr ?_
  filter_upwards [T.same,T.stage,T.family.every.mp hs] with x hx ht h hs
  refine h _ ?_ ht
  have hu := (T.family.back _ _).le.trans ht
  apply (hx.2.1.collar (T.family.D x) hu i ε).mpr
  rwa [hx.1]
lemma joint : Tendsto P.select (P.joint i) (T.family.narrow i a) := by
  intro s hs
  change ∀ᶠ ε in 𝓝[>] (0:ℝ),s ∈ T.family.points a (T.family.collar i ε) at hs
  change ∀ᶠ x in P.joint i,P.select x ∈ s
  exact eventually_bind.mpr (hs.mono fun ε hε => T.cuff i ε hε)
lemma rim : Tendsto P.select (P.rim i p) (T.family.flank i a) := by
  rintro s ⟨ε,he,h⟩
  change ∀ᶠ x in P.rim i p,P.select x ∈ s
  have hh := P.rim_le i p
  filter_upwards [T.same.filter_mono hh,T.stage.filter_mono hh,(T.family.every.mp h).filter_mono hh,
    P.rim_zone i p A,(T.margin i).filter_mono hh,(P.rim_margin i p).eventually_lt_const he] with x hx ht h hz hm he
  refine h _ ?_ ht (hm.trans_lt he)
  have hu := (T.family.back _ _).le.trans ht
  apply (hx.2.1.zone (T.family.D x) hu i).mpr
  rw [hx.1]
  exact ⟨⟨hu,hz.1.2⟩,hz.2⟩
variable [m.NeBot]
lemma joins (side : Bool) : T.family.AtJoin i (map P.select (P.border p i side)) ∧
    T.family.Border i (map P.select (P.border p i side)) := by
  have he : ∃ q,map P.select (P.border p i side) ≤ q ∧ T.family.AtJoin i q ∧ T.family.Border i q := by
    cases side
    · exact ⟨_,(T.joint i).mono_right (T.family.narrow_later i (Nat.zero_le _)),T.family.narrow_join i,narrowBorder i T.family⟩
    exact ⟨_,T.rim i,T.family.flank_atJoin i a,T.family.flank_border i a⟩
  obtain ⟨q,hq,hj,hb⟩ := he
  exact ⟨⟨fun _ hd => hq.trans (hj.upper _ hd),fun _ hd => hq.trans (hj.lower _ hd)⟩,
    hq.trans hb.annulus,hb.collar.filter_mono hq,fun hd => (hb.narrow hd).filter_mono hq⟩
lemma border_part (side : Bool) {δ : ℝ} (hd : δ ∈ Ioc (0:ℝ) 1) (hj : j = i ∨ j = prev i) :
    P.border p i side ≤ P.part A p j δ := by
  have hb := P.border_le p i side
  have hu : Tendsto P.select (P.border p i side) (T.family.points 0 (T.family.active j δ)) := by
    rcases hj with rfl|rfl
    · exact (T.joins _ side).1.upper _ hd
    exact (T.joins _ side).1.lower _ hd
  refine le_inf hb (le_principal_iff.mpr ?_)
  filter_upwards [T.same.filter_mono hb,T.stage.filter_mono hb,P.lower.filter_mono hb,
    hu.eventually (T.family.here _ _)] with x hx ht hB hs
  have hv := (T.family.back _ _).le.trans ht
  have hh := (Matches.active T.family x hx.2.1 hv j hd).mp hs.1
  rw [hx.1] at hh
  refine ⟨⟨⟨hB,hh.1.1.2⟩,hh.1.2⟩,fun j hj h => ?_⟩
  exact hh.2 j hj ⟨⟨hv,h.1.2⟩,h.2⟩
end Tested
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Segment.Tested
section -- module Hilbert16.Flags.Segment.Overlap
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
  {J K : Set (ι → ℂ)} {U : ℝ} {a : ℕ}
variable [l.NeBot] [m.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : 2 ≤ p) (i : Fin (n+1)) (side : Bool)
include h ht hg hs hp
lemma TargetJets.sides (hj : J ∈ 𝓝 (lift y)) : Tendsto P.point (P.rim i p) (L.sideFilter bg J i) := by
  rintro s ⟨a,ha⟩
  obtain ⟨M,hM⟩ := L.exists_fixed
  obtain ⟨A,hA,hA'⟩ := (ha.and (eventually_ge_atTop M)).exists
  obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM hA' hj a hp
  change ∀ᶠ x in P.rim i p,P.point x ∈ s
  filter_upwards [(T.rim i).eventually (hA T.family T.inputs),T.same_point.filter_mono (P.rim_le i p)]
    with x hx he using he ▸ hx
theorem TargetJets.overlap : Overlap L i P.point (P.border p i side) := by
  cases side
  · obtain ⟨M,hM⟩ := L.exists_fixed
    obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM le_rfl univ_mem 0 hp
    have hh := (narrowOverlap i T.family T.line).pull (T.joint i)
    have he := T.same_point.filter_mono (P.joint_le i)
    refine ⟨fun j hj => (hh.large j hj).congr' (he.fun_comp _),fun j hj => ?_,fun j hj t ht => ?_,
      fun j s hd hu hl hs c => ?_⟩
    · exact (hh.lower j hj).congr' (he.fun_comp _) (he.fun_comp _)
    · filter_upwards [hh.slow j hj t ht,he] with x hx he
      change ‖coord j ((T.family.point T.line ∘ P.select) x)‖ ≤ Real.exp (-t * height i ((T.family.point T.line ∘ P.select) x)) at hx
      rw [he] at hx;exact hx
    filter_upwards [hh.cost j s hd hu hl hs c,he] with x hx he
    rwa [he] at hx
  exact (sideOverlap L i bg univ).pull (h.sides ht hg hs hp i univ_mem)
theorem TargetJets.border_height : Rate (P.border p i side) (height i ∘ P.point) 0 (fun x => |(P.place x).im|⁻¹) ∧
    ∀ᶠ x in P.border p i side,(P.place x).im ≠ 0 := by
  obtain ⟨M,hM⟩ := L.exists_fixed
  obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM le_rfl univ_mem 0 hp
  have he := T.same_point.filter_mono (P.border_le p i side)
  have hb := (T.joins i side).2
  constructor
  · intro t ht
    filter_upwards [eventually_map.mp (borderHeight hb _ ht),he] with x hx he
    have ht := congrArg (height i) he
    change T.family.re i (P.select x) = height i (P.point x) at ht
    rw [ht] at hx; exact hx
  filter_upwards [eventually_map.mp (hb.height 1 one_pos)] with x hx he
  change 1 ≤ |(P.place x).im|^1 * _ at hx
  norm_num [he] at hx
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Segment.Overlap
section -- module Hilbert16.Flags.Segment.Aggregate
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n r : ℕ} {L : Layout f l n}
  {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i : Fin (n+1)} {side : Bool}
  {S : Support} {F : Point n (ι→ℂ) → ℂ} {G : ℝ → Point n (ι→ℂ) → ℂ}
  {D : Tree n (ι→ℂ) (r+1)} {J : Set (ι→ℂ)}
public def AllEdges (L : Layout f l n) (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
    (i : Fin (n+1)) (side : Bool) (S : Support) (F : Point n (ι→ℂ) → ℂ) (G : ℝ → Point n (ι→ℂ) → ℂ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {d : ℕ} {B C p : ℝ}
    (P : L.TargetFamily m B (Y:=ι → ℂ)) {Q : β → Gaussian.Request ι d},
    P.TargetJets bg Q → Gaussian.Request.Receding Q y C m → 2 ≤ p →
    Support.Transitions (P.border p i side) (height i ∘ P.point) (F ∘ P.point) S (fun s => G s ∘ P.point)
theorem sample_center : Tendsto Prod.snd (L.sampleBorder y bg i side) (𝓝 (lift y)) := by
  intro s hs β m _ d B C p P Q h ht hp
  exact ((ht.target_limit.congr' h.target).mono_left (P.border_le ..)).eventually hs
variable [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
include hg hs
theorem sample_overlap : Overlap L i id (L.sampleBorder y bg i side) := by
  constructor
  · intro j hj s hu β m _ d B C p P Q h ht hp
    exact ((h.overlap ht hg hs hp i side).large j hj).eventually hu
  · intro j hj
    apply Asymptotics.IsLittleO.of_bound
    intro c hc β m _ d B C p P Q h ht hp
    exact ((h.overlap ht hg hs hp i side).lower j hj).bound hc
  · intro j hj c hc β m _ d B C p P Q h ht hp
    exact (h.overlap ht hg hs hp i side).slow j hj c hc
  intro j s hd hu hl hk c β m _ d B C p P Q h ht hp
  exact (h.overlap ht hg hs hp i side).cost j s hd hu hl hk c
theorem sample_sides (hJ : J ∈ 𝓝 (lift y)) : L.sampleBorder y bg i true ≤ L.sideFilter bg J i := by
  intro s hJ' β m _ d B C p P Q h ht hp
  exact (h.sides ht hg hs hp i hJ).eventually hJ'
theorem AllEdges.aggregate (hE : L.AllEdges y bg i side S F G) :
    Support.Transitions (L.sampleBorder y bg i side) (height i) F S G := by
  intro t
  obtain ⟨u,hu,he⟩ := S.right_gap t
  refine ⟨0,?_⟩
  intro β m _ d B C p P Q h ht hp
  have hh := hE P h ht hp u
  rw [he] at hh
  have hz := (h.overlap ht hg hs hp i side).large i le_rfl
  filter_upwards [hh.absorb hz hu] with w hw
  simpa only [mem_ofPred_eq,comp_apply,Pi.sub_apply,Finset.sum_apply,zero_sub,neg_mul] using hw
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Segment.Aggregate
section -- module Hilbert16.Flags.Segment.Adapters
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n r : ℕ} {L : Layout f l n}
  {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i : Fin (n+1)} {side : Bool}
  {S : Support} {F : Point n (ι→ℂ) → ℂ} {G : ℝ → Point n (ι→ℂ) → ℂ}
  {D : Tree n (ι→ℂ) (r+1)} {J : Set (ι→ℂ)}
variable {hq : r+1 ≤ n+1}
variable [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (Complexify.lift y))
  (hs : ∀ᶠ z in 𝓝 (Complexify.lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
include hg hs
theorem NearTree.border (hD : L.NearTree bg J D hq) (hJ : J ∈ 𝓝 (Complexify.lift y)) :
    Support.Transitions (L.sampleBorder y bg (top hq) false) (height (top hq)) D.root D.support (sidePiece (top hq) D) := by
  apply AllEdges.aggregate hg hs
  intro β m _ d B C p P Q h ht hp u
  obtain ⟨k,hk⟩ := hD.fits
  obtain ⟨M,hM⟩ := L.exists_fixed
  obtain ⟨A,hA,hA'⟩ := (hk.and (eventually_ge_atTop M)).exists
  obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM hA' hJ k hp
  have hh := (hA T.family T.inputs).2.2 u
  rw [T.family.narrow_delay,Nat.add_zero,← Moving.sideTail_eq] at hh
  obtain ⟨R,hR⟩ := hh
  refine ⟨R,?_⟩
  filter_upwards [(T.joint (top hq)).eventually hR,T.same_point.filter_mono (P.joint_le _)] with x hx he
  change ‖sideTail _ _ _ ((T.family.point T.line ∘ P.select) x)‖ ≤ Real.exp (R-u*height (top hq) ((T.family.point T.line ∘ P.select) x)) at hx
  rw [he] at hx
  simpa only [sideTail,Pi.sub_apply,comp_apply,Finset.sum_apply] using hx
theorem SideFit.border (hD : L.SideFit bg J D i) (hJ : J ∈ 𝓝 (Complexify.lift y)) :
    Support.Transitions (L.sampleBorder y bg i true) (height i) D.root D.support (sidePiece i D) := by
  intro r
  obtain ⟨R,hR⟩ := hD.transition r
  exact ⟨R,hR.filter_mono (sample_sides hg hs hJ)⟩
theorem NearTree.borders (hD : L.NearTree bg J D hq) (hS : L.SideFit bg J D (top hq))
    (hJ : J ∈ 𝓝 (Complexify.lift y)) (side : Bool) :
    Support.Transitions (L.sampleBorder y bg (top hq) side) (height (top hq)) D.root D.support (sidePiece (top hq) D) := by
  cases side
  · exact hD.border hg hs hJ
  exact hS.border hg hs hJ
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Segment.Adapters
section -- module Hilbert16.Flags.Differentiate.Border
noncomputable section
open Function Set Filter Topology Complex
open scoped Classical ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {M A : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {J : Set (ι→ℂ)}
  {i : Fin (n+1)} {F : Point n (ι→ℂ) → ℂ} {D E : Tree n (ι→ℂ) q} {h : q ≤ n+1}
public def BorderTree (L : Layout f l n) (y : ι→ℝ) (bg : Fin (n+1) → (ι→ℂ) → ℂ) :
    {q : ℕ} → Tree n (ι→ℂ) q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => (∀ side,Support.Transitions (L.sampleBorder y bg (top h) side) (height (top h))
      D.root D.support (sidePiece (top h) D)) ∧ ∀ t,BorderTree L y bg (D.next t) ((Nat.le_succ _).trans h)
lemma NearTree.child {D : Tree n (ι→ℂ) (q+1)} {h : q+1 ≤ n+1} (hd : L.NearTree bg J D h) (t : ℝ) :
    L.NearTree bg J (D.next t) ((Nat.le_succ _).trans h) := by
  obtain ⟨k,hk⟩ := hd.fits
  refine ⟨hd.legal.unroll.2 t,k,?_⟩
  filter_upwards [hk] with A hA β m _ B U p T ord K hi
  exact (hA T hi).2.1 t
theorem NearTree.borderTree [l.NeBot] (hd : L.NearTree bg J D h) (hs : L.SideTree bg J D h)
    (hJ : J ∈ 𝓝 (lift y)) (hc : L.FreezeContext M y bg) : L.BorderTree y bg D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun side => ?_,fun t => ih (hd.child t) (hs.2 t)⟩
    cases side
    · exact hd.border hc.analytic hc.symm hJ
    obtain ⟨K,hK,hK',hKJ⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hJ)
    exact (hs.1 K (hKJ.trans interior_subset) hK).border hc.analytic hc.symm (mem_interior_iff_mem_nhds.mp hK')
open Expansion
lemma sideTail_sum {I : Type} (s : Finset I) {D : I → Tree n (ι→ℂ) (q+1)}
    (hl : ∀ t ∈ s,(D t).Legal J) (i : Fin (n+1)) (d : ℝ) : sideTail i (Tree.sum s D) d = ∑ t ∈ s, sideTail i (D t) d := by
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
namespace BorderTree
theorem sum {I : Type} (s : Finset I) {D : I → Tree n (ι→ℂ) q}
    (hl : ∀ t ∈ s,(D t).Legal J) (hd : ∀ t ∈ s,L.BorderTree y bg (D t) h) :
    L.BorderTree y bg (Tree.sum s D) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun side d => ?_,fun t => ih (fun u hu => (hl u hu).unroll.2 t) (fun u hu => (hd u hu).2 t)⟩
    change Expansion.Estimate _ _ (sideTail _ _ d) d
    rw [sideTail_sum s hl]
    exact Expansion.Estimate.sum fun t ht => (hd t ht).1 side d
theorem plus (hd : L.BorderTree y bg D h) (he : L.BorderTree y bg E h) (hv : D.Legal J) (hw : E.Legal J) :
    L.BorderTree y bg (D.plus E) h := by
  unfold Tree.plus
  apply sum (J:=J) <;> intro t _ <;> cases t <;> assumption
theorem zero (h : q ≤ n+1) : L.BorderTree y bg 0 h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun _ d => ?_,fun _ => ih _⟩
    change Expansion.Estimate _ _ (0 - ∑ t ∈ (0:Support).cut d,_) _
    rw [Support.zero_cut,Finset.sum_empty,sub_zero]
    exact ⟨0, by intro β m _ d B C p P Q _ _ _; exact Filter.Eventually.of_forall fun _ => by simpa using (Real.exp_pos _).le⟩
theorem product [l.NeBot] (hd : L.BorderTree y bg D h) (he : L.BorderTree y bg E h) (hv : D.Legal J)
    (hw : E.Legal J) (hc : L.FreezeContext M y bg) : L.BorderTree y bg (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun side d => ?_,fun t => ?_⟩
    · have hh : ∀ᶠ w in L.sampleBorder y bg (top h) side, (0 : ℝ) ≤ height (top h) w := ((sample_overlap (i:=top h) (side:=side) hc.analytic hc.symm).large (top h) le_rfl).eventually_ge_atTop 0
      rw [side_product_partial,Tree.product_root]
      exact (hd.1 side).product (he.1 side) ((hd.1 side).orders hh) ((he.1 side).orders hh) hh d
    exact sum _ (fun u _ => (hv.unroll.2 _).product (hw.unroll.2 _))
      (fun u _ => ih (hd.2 _) (he.2 _) (hv.unroll.2 _) (hw.unroll.2 _))
end BorderTree
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Differentiate.Border
section -- module Hilbert16.Flags.Segment.Angle
noncomputable section
open Set Filter Function Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
open Implicit
variable {β : Type} {m : Filter β} {U : β → ℝ} {f g : β → ℂ} {a p : ℝ}
lemma relative_turn {x y : ℂ} (hx : |x.im| ≤ Real.pi/2) (hr : 1 ≤ (Complex.exp x).re)
    (he : ‖y-x‖*‖Complex.exp x‖ ≤ 1/10) :
    |y.im| ≤ Real.pi/2 ∧ |Real.cos y.im-Real.cos x.im| ≤ Real.cos x.im/10 := by
  rw [Complex.exp_re] at hr
  rw [Complex.norm_exp] at he
  have hp : ‖y-x‖ ≤ Real.cos x.im/10 := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos x.re)
    linarith
  have ha : |y.im-x.im| ≤ ‖y-x‖ := Complex.abs_im_le_norm (y-x)
  have hb := (cos_right_angle (abs_nonneg _) hx).2
  rw [Real.cos_abs] at hb
  exact ⟨by linarith [abs_sub_abs_le_abs_sub y.im x.im,norm_nonneg (y-x)],
    (Real.abs_cos_sub_cos_le y.im x.im).trans (ha.trans hp)⟩
lemma turn_estimate (hu : Tendsto U m atTop) (ha : 0 < a)
    (h : Rate m U a (fun x => g x-f x)) (he : Rate m U 0 (Complex.exp ∘ f)) :
    Tendsto (fun x => ‖g x-f x‖*‖Complex.exp (f x)‖) m (𝓝 0) :=
  (h.mul_slow he (.of_forall fun _ => by rw [Real.norm_of_nonneg (by positivity)];rfl)).vanishesAt hu ha
lemma correction_limit (hu : Tendsto U m atTop) (ha : 0 < a) (hp : 0 ≤ p)
    (hl : Tendsto (fun x => (Complex.exp (f x)).re) m atTop)
    (h : Rate m U a (fun x => g x-f x)) (he : Rate m U 0 (Complex.exp ∘ f)) :
    Tendsto (fun x => correction p (g x)-correction p (f x)) m (𝓝 0) := by
  have hr : ∀ᶠ x in m,2 ≤ (f x).re := by
    filter_upwards [hl.eventually_ge_atTop (Real.exp 2)] with x hx
    have hz := hx.trans (Complex.re_le_norm _)
    rwa [Complex.norm_exp,Real.exp_le_exp] at hz
  have ht := (h.vanishesAt hu ha).norm
  rw [norm_zero] at ht
  have hb := correction_change hp hr (isBigO_refl (Complex.exp ∘ f) m).norm_right (isBigO_refl (g-f) m).norm_right ht
  exact hb.trans_tendsto ((turn_estimate hu ha h he).congr' (.of_forall fun x => mul_comm _ _))
lemma split_cuff {δ u v : ℝ} (hd : 0 < δ) (hl : 2/3*δ ≤ u) (hu : u ≤ 3/2*δ)
    (he : |v-u| ≤ |u|/10) :
    (2/3*(4/5*δ) ≤ v ∧ v ≤ 3/2*(4/5*δ)) ∨ (2/3*(5/4*δ) ≤ v ∧ v ≤ 3/2*(5/4*δ)) := by
  rw [abs_of_pos (by linarith : 0 < u),abs_le] at he
  rcases le_total v δ with h|h
  · left; constructor <;> linarith
  right; constructor <;> linarith
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Segment.Angle
section -- module Hilbert16.Flags.Segment.Shift
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
  {φ : γ → β} (hφ : Tendsto φ k m) (v : ι → ℂ) (s : γ → ℂ)
variable (P bg)
public def slide : L.TargetFamily k B (Y:=ι → ℂ) where
  anchor := P.anchor ∘ φ
  far := P.far.comp hφ
  place := P.place ∘ φ
  lower := hφ.eventually P.lower
  ord x := P.ord (φ x) + s x • v
  background x j z := if z = P.place (φ x) ∧ z.im ≠ 0 then bg j (P.ord (φ x) + s x • v) else P.background (φ x) j z
public def requestSlide (Q : β → Gaussian.Request ι d) (φ : γ → β) (x : γ) :=
  { Q (φ x) with target := (Q (φ x)).target + s x • v }
lemma slide_real (x : γ) (j : Fin (n+1)) (t : ℝ) : ((P.slide bg hφ v s)).background x j t = P.background (φ x) j t := by
  simp [slide]
lemma slide_rate (x : γ) (j : Fin (n+1)) (t : ℝ) :
    L.rate (((P.slide bg hφ v s)).anchor x) (((P.slide bg hφ v s)).background x) j t = L.rate (P.anchor (φ x)) (P.background (φ x)) j t := by
  refine congrArg (fun g : ℝ → ℝ => deriv g t) (funext fun u => ?_)
  exact congrArg Complex.re (L.path_eq_at (fun j _ => P.slide_real bg hφ v s x j u) j)
variable {P bg}
lemma Reaches.slide {x : γ} {u w : ι → ℂ} (h : P.Reaches bg (φ x) u w)
    (hs : (P.place (φ x)).im = 0 → s x • v = 0) : ((P.slide bg hφ v s)).Reaches bg x u w := by
  refine ⟨fun j hj => ?_,fun j hj => ?_,fun j hj => ?_⟩
  · by_cases hz : (P.place (φ x)).im = 0
    · simpa [TargetFamily.slide,hz,hs hz] using h.target j hj
    simp [TargetFamily.slide,hz]
  · rw [P.slide_real];exact h.center j hj
  rw [funext (P.slide_real bg hφ v s x j)];exact h.speed j hj
theorem TargetJets.slide (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hs : ∀ᶠ x in k,‖s x • v‖ ≤ |(P.place (φ x)).im|^(d+3)) :
    ((P.slide bg hφ v s)).TargetJets bg (requestSlide v s Q φ) ∧ Gaussian.Request.Receding (requestSlide v s Q φ) y (C+1) k ∧
      ((P.slide bg hφ v s)).point =ᶠ[k] fun x => L.trialPoint bg v (P.point (φ x)) (s x) := by
  have hreach : ∀ᶠ x in k,((P.slide bg hφ v s)).Reaches bg x (lift (Q (φ x)).center) (lift ((Q (φ x)).jets 0)) := by
    filter_upwards [hφ.eventually h.reach,hs] with x hx hs
    refine hx.slide hφ v s fun hz => ?_
    rw [hz,abs_zero,zero_pow (by omega)] at hs
    exact norm_le_zero_iff.mp hs
  refine ⟨⟨h.pos,hφ.eventually h.place,?_,hreach⟩,
    ⟨ht.value.comp hφ,ht.jets.comp hφ,ht.height.comp hφ,?_⟩,?_⟩
  · exact (hφ.eventually h.target).mono fun x hx => congrArg (· + s x • v) hx
  · filter_upwards [hφ.eventually ht.accurate,hφ.eventually h.place,hs] with x hx hp hs
    let q := Q (φ x)
    change ‖q.target+s x • v-q.taylor‖ ≤ (C+1)*|q.place.im|^(d+3)
    rw [add_sub_right_comm,add_mul,one_mul]
    rw [← hp] at hs
    exact (norm_add_le _ _).trans (add_le_add hx hs)
  filter_upwards [hreach,hφ.eventually h.reach] with x hx hp
  rw [hx.point,hp.point,L.joint_trial]
  rfl
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Segment.Shift
section -- module Hilbert16.Flags.Segment.Covers
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
variable {q : Filter (β × ℂ)} {W : L.TargetFamily (comap (Prod.fst : β × ℂ → β) m) B (Y := ι → ℂ)}
lemma scale_width {c : ℝ} (hc : 0 < c) : Tendsto (fun t : ℝ => c*t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hh : Tendsto (fun t : ℝ => c*t) (𝓝[>] 0) (𝓝 (c*0)) := ((continuous_const.mul continuous_id).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hh
  exact eventually_mem_nhdsWithin.mono fun _ h => mul_pos hc h
lemma move_joint (hf : Tendsto Prod.fst q (P.joint i))
    (he : ∀ᶠ z in q,∀ ε > 0,P.place z.1 ∈ L.goodCollar (P.anchor z.1) (P.background z.1) i ε →
      W.place z ∈ L.goodCollar (W.anchor z) (W.background z) i (4/5*ε) ∨
      W.place z ∈ L.goodCollar (W.anchor z) (W.background z) i (5/4*ε)) : q ≤ W.joint i := by
  intro s hs
  have h : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in m,∀ z : β × ℂ,z.1 = x →
      W.place z ∈ L.goodCollar (W.anchor z) (W.background z) i ε → z ∈ s := by
    filter_upwards [eventually_bind.mp hs] with ε h
    exact eventually_comap.mp (eventually_inf_principal.mp h)
  have hh : ∀ᶠ x in P.joint i,∃ ε > 0,P.place x ∈ L.goodCollar (P.anchor x) (P.background x) i ε ∧
      ∀ z : β × ℂ,z.1 = x →
        (W.place z ∈ L.goodCollar (W.anchor z) (W.background z) i (4/5*ε) ∨
          W.place z ∈ L.goodCollar (W.anchor z) (W.background z) i (5/4*ε)) → z ∈ s := by
    apply eventually_bind.mpr
    filter_upwards [eventually_mem_nhdsWithin,(scale_width (by norm_num : (0:ℝ)<4/5)).eventually h,
      (scale_width (by norm_num : (0:ℝ)<5/4)).eventually h] with ε he h₁ h₂
    refine eventually_inf_principal.mpr ?_
    filter_upwards [h₁,h₂] with x h₁ h₂ hx
    exact ⟨ε,he,hx,fun z hz hg => hg.elim (h₁ z hz) (h₂ z hz)⟩
  filter_upwards [he,hf.eventually hh] with z he hh
  obtain ⟨ε,hε,hx,h⟩ := hh
  exact h z rfl (he ε hε hx)
lemma move_rim (hf : Tendsto Prod.fst q (P.rim i p))
    (he : ∀ A,∀ᶠ z in q,W.place z ∈ L.targetZone (W.anchor z) (W.background z) A B p i)
    (hg : ∀ᶠ z in q,|W.margin i z-P.margin i z.1| ≤ |P.margin i z.1|/10) : q ≤ W.rim i p := by
  refine le_inf (le_inf (map_le_iff_le_comap.mp (hf.mono_right (P.rim_le i p)))
    (le_iInf fun A => le_principal_iff.mpr (he A))) (map_le_iff_le_comap.mp ?_)
  have ht := (P.rim_margin i p).comp hf
  have hu : Tendsto (fun z => W.margin i z-P.margin i z.1) q (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hg)
      (by simpa only [comp_apply,abs_zero,zero_div] using ht.abs.div_const 10)
  change Tendsto (W.margin i) q (𝓝 0)
  simpa only [comp_apply,sub_add_cancel,zero_add] using hu.add ht
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Segment.Covers
section -- module Hilbert16.Flags.Segment.Displacement
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
  {φ : γ → β} (hφ : Tendsto φ k m) (v : ι → ℂ) (s : γ → ℂ)
variable (h : P.TargetJets bg Q)
include h in
lemma TargetJets.log_dep (hj : L.dep j) : ∀ᶠ x in m,P.path j x = (∑ t,(L.coeff j t:ℂ)*(P.point x).1 t)+bg j (P.ord x) := by
  filter_upwards [h.reach] with x hx
  rw [TargetFamily.path,L.path_rule,rule,if_pos hj,hx.target j hj];rfl
variable {V : γ → ℝ} {a : ℝ} {e : Filter γ}
include h in
theorem TargetJets.displaced (h' : ((P.slide bg hφ v s)).TargetJets bg (requestSlide v s Q φ)) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
    (hy : Tendsto P.ord m (𝓝 (lift y))) (he : e ≤ k) (hu : Tendsto V e atTop)
    (ha : 0 < a) (hs : Rate e V a s)
    (hx : ∀ j ≤ i,Rate e V 0 (fun x => (P.point (φ x)).1 j)) :
    ∀ j ≤ i,Rate e V a (fun x => ((P.slide bg hφ v s)).path j x - P.path j (φ x)) ∧
      Rate e V a (fun x => (((P.slide bg hφ v s)).point x).1 j - (P.point (φ x)).1 j) := by
  have hp := hφ.mono_left he
  have h₀ : Rate e V a (fun x => ((P.slide bg hφ v s)).ord x - P.ord (φ x)) := by
    refine hs.mul_slow (Rate.const hu v) (.of_forall fun x => ?_)
    change ‖P.ord (φ x)+s x • v-P.ord (φ x)‖ ≤ _
    rw [add_sub_cancel_left,norm_smul]
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro hj
    suffices hh : Rate e V a (fun x => ((P.slide bg hφ v s)).path j x - P.path j (φ x)) by
      exact ⟨hh,hh.exp_move hu ha (hx j hj)⟩
    by_cases hd : L.dep j
    · have ht := h₀.analytic_move hu ha (hy.comp hp) (hg j hd)
      let f := fun t x => (L.coeff j t:ℂ)*((((P.slide bg hφ v s)).point x).1 t-(P.point (φ x)).1 t)
      have hh : ∀ t,Rate e V a (f t) := by
        intro t
        by_cases hc : L.coeff j t = 0
        · exact .zero (.of_forall fun x => by simp [f,hc])
        have hv := (L.coeff_le_child hc).trans_lt (L.child_lt hd)
        exact (ih _ hv (hv.le.trans hj)).2.affine_scale hu _
      refine ((Rate.summed hu Finset.univ (fun j _ => hh j)).add ht hu).congr ?_
      filter_upwards [(h'.log_dep hd).filter_mono he,hp.eventually (h.log_dep hd)] with x h1 h2
      rw [h1,h2]
      simp only [f,mul_sub,Finset.sum_sub_distrib];abel
    exact .zero (.of_forall fun x => sub_eq_zero.mpr (L.free_path_independent _ _ _ _ hd))
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Segment.Displacement
section -- module Hilbert16.Flags.Segment.Lens
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
variable (P bg Q) (v : ι → ℂ)
public def expanded (m : Filter β) := comap (Prod.fst : β × ℂ → β) m
public instance [m.NeBot] : (expanded m).NeBot := by
  apply Filter.comap_neBot
  intro t ht
  obtain ⟨x,hx⟩ := Filter.nonempty_of_mem ht
  exact ⟨(x,0),hx⟩
public def clip (d : ℕ) (w : β × ℂ) :=
  if ‖w.2 • v‖ ≤ |(P.place w.1).im|^(d+3) then w.2 else 0
public def lens (d : ℕ) : L.TargetFamily (expanded m) B (Y:=ι → ℂ) :=
  P.slide bg tendsto_comap v (P.clip v d)
public def lensRequest := requestSlide v (P.clip v d) Q Prod.fst
lemma clip_le (d : ℕ) (w : β × ℂ) : ‖P.clip v d w • v‖ ≤ |(P.place w.1).im|^(d+3) := by
  unfold clip
  split_ifs with h
  · exact h
  rw [zero_smul,norm_zero];positivity
variable {P bg Q}
lemma TargetJets.lens (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m) :
    (P.lens bg v d).TargetJets bg (P.lensRequest Q v) ∧
      Gaussian.Request.Receding (P.lensRequest Q v) y (C+1) (expanded m) ∧
      (P.lens bg v d).point =ᶠ[expanded m] fun w => L.trialPoint bg v (P.point w.1) (P.clip v d w) :=
  h.slide tendsto_comap v (P.clip v d) ht (.of_forall (P.clip_le v d))
variable (P) {q : Filter (β × ℂ)} {U : β × ℂ → ℝ} {a : ℝ}
lemma unclipped (d : ℕ) (hu : Tendsto U q atTop) (ha : 0 < a) (ht : Rate q U a Prod.snd)
    (hp : Rate q U 0 (fun w => |(P.place w.1).im|⁻¹)) (hn : ∀ᶠ w in q,(P.place w.1).im ≠ 0) :
    P.clip v d =ᶠ[q] Prod.snd := by
  have hh : Rate q U a (fun w => w.2 • v) :=
    ht.mul_slow (Rate.const hu v) (.of_forall fun w => (norm_smul _ _).le)
  have he : Rate q U a (fun w => ‖w.2 • v‖ * (|(P.place w.1).im|⁻¹)^(d+3)) :=
    hh.mul_slow (hp.slow_pow hu _) (.of_forall fun _ => by rw [norm_mul,norm_norm])
  filter_upwards [(he.vanishesAt hu ha).eventually_le_const one_pos,hn] with w hw hn
  unfold clip
  apply if_pos
  rwa [inv_pow,← div_eq_mul_inv,div_le_one (pow_pos (abs_pos.mpr hn) _)] at hw
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Segment.Lens
section -- module Hilbert16.Flags.Segment.Tween
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
variable {q : Filter (β × ℂ)} {v : ι → ℂ} {side : Bool} {a : ℝ}
public structure ShortMove (P : L.TargetFamily m B (Y:=ι → ℂ)) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
    (v : ι → ℂ) (d : ℕ) (p : ℝ) (i : Fin (n+1)) (side : Bool) (q : Filter (β × ℂ)) : Prop where
  base : Tendsto Prod.fst q (P.border p i side)
  large : ∀ j ≤ i,Tendsto (height j ∘ P.point ∘ Prod.fst) q atTop
  point : (P.lens bg v d).point =ᶠ[q] fun w => L.trialPoint bg v (P.point w.1) w.2
  gap : ∀ j ≤ i,Tendsto (fun w => ((P.lens bg v d).point w).1 j - (P.point w.1).1 j) q (𝓝 0)
  turn : ∀ᶠ w in q,‖(P.lens bg v d).path i w - P.path i w.1‖*‖(P.point w.1).1 i‖ ≤ 1/10
  buffer : Tendsto (fun w => correction p ((P.lens bg v d).path i w)-correction p (P.path i w.1)) q (𝓝 0)
theorem TargetJets.shortMove [l.NeBot] [m.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
    (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
    (hp : 2 ≤ p) (he : Tendsto Prod.fst q (P.border p i side)) (ha : 0 < a) (hv : Rate q ((height i ∘ P.point ∘ Prod.fst)) a Prod.snd) :
    P.ShortMove bg v d p i side q := by
  have hm := (h.overlap ht hg hs hp i side).pull he
  have hu := hm.large i le_rfl
  have hq : q ≤ expanded m := map_le_iff_le_comap.mp (he.mono_right (P.border_le ..))
  obtain ⟨h₁,h₂⟩ := h.border_height ht hg hs hp i side
  have hc := P.unclipped v d hu ha hv (fun _ ht => he.eventually (h₁ _ ht)) (he.eventually h₂)
  obtain ⟨h',_,hw⟩ := h.lens v ht
  have hD := h.displaced tendsto_comap v (P.clip v d) h' hg (ht.target_limit.congr' h.target)
    hq hu ha (hv.congr hc.symm) hm.slow
  have hs := (hD _ le_rfl).1
  have hZ := hm.slow _ le_rfl
  refine ⟨he,hm.large,?_,fun j hj => (hD j hj).2.vanishesAt hu ha,?_,
    correction_limit hu ha (by linarith) hu hs hZ⟩
  · filter_upwards [hw.filter_mono hq,hc] with z hz hc
    rw [hz,hc]
  exact (turn_estimate hu ha hs hZ).eventually_le_const (by norm_num)
lemma lens_rate (w : β × ℂ) : ((P.lens bg v d)).speed i w = P.speed i w.1 :=
  P.slide_rate bg tendsto_comap v (P.clip v d) w i _
lemma ShortMove.angle (h : P.ShortMove bg v d p i side q) :
    ∀ᶠ z in q,|(P.path i z.1).im| ≤ Real.pi/2 →
      |(((P.lens bg v d)).path i z).im| ≤ Real.pi/2 ∧ |((P.lens bg v d)).margin i z - P.margin i z.1| ≤ |P.margin i z.1|/10 := by
  filter_upwards [h.turn,(h.large _ le_rfl).eventually_ge_atTop 1] with z ht hz ha
  obtain ⟨hh,hc⟩ := relative_turn ha hz ht
  refine ⟨hh,?_⟩
  change |((P.lens bg v d)).speed i z * Real.cos (((P.lens bg v d)).path i z).im-P.speed i z.1 * Real.cos (P.path i z.1).im| ≤
    |P.speed i z.1 * Real.cos (P.path i z.1).im|/10
  rw [lens_rate,← mul_sub,abs_mul,abs_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hc.trans (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num))) (abs_nonneg _)
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Segment.Tween
section -- module Hilbert16.Flags.Segment.Capture
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
variable {q : Filter (β × ℂ)} {v : ι → ℂ} {side : Bool} {a : ℝ}
public def wall (P : L.TargetFamily m B (Y:=ι → ℂ)) (i : Fin (n+1)) (p A : ℝ) (x : β) :=
  L.sideFn (P.anchor x) (P.background x) i A p (P.place x)
omit [Fintype ι] in
lemma wall_eq (x : β) : P.wall i p A x =
    (P.point x).1 i - (A:ℂ) * ∑ j ∈ Finset.Iio i,(P.point x).1 j - correction p (P.path i x) := rfl
lemma ShortMove.wall_limit (h : P.ShortMove bg v d p i side q) (A : ℝ) :
    Tendsto (fun x => ((P.lens bg v d)).wall i p A x - P.wall i p A x.1) q (𝓝 0) := by
  have ht := tendsto_finsetSum (Finset.Iio i) fun j hj => h.gap j (Finset.mem_Iio.mp hj).le
  have hh := ((h.gap i le_rfl).sub (ht.const_mul (A:ℂ))).sub h.buffer
  simp only [Finset.sum_const_zero,mul_zero,sub_zero] at hh
  refine hh.congr' (.of_forall fun x => ?_)
  dsimp only
  rw [wall_eq,wall_eq,Finset.sum_sub_distrib];ring
lemma ShortMove.positive (h : P.ShortMove bg v d p i true q) (A : ℝ) :
    ∀ᶠ x in q,0 ≤ (((P.lens bg v d)).wall i p A x).re := by
  by_cases hi : i = 0
  · subst i
    filter_upwards [h.base.eventually (P.rim_zone 0 p A)] with x hx
    have he : ((P.lens bg v d)).path 0 x = P.path 0 x.1 := L.free_path_independent _ _ _ _ (fun h => (Fin.zero_le _).not_gt (L.child_lt h))
    have h' : 0 ≤ (P.wall 0 p A x.1).re := hx.2
    have ht : (((P.lens bg v d)).point x).1 0 = (P.point x.1).1 0 := congrArg Complex.exp he
    have hem : Finset.Iio (0:Fin (n+1)) = ∅ := by ext k; simp
    rw [wall_eq,ht,he,hem,Finset.sum_empty]
    rwa [wall_eq,hem,Finset.sum_empty] at h'
  have he := (h.wall_limit A).norm
  rw [norm_zero] at he
  have hb := (eventually_all_finset (Finset.Iio i)).mpr fun j hj => (h.large _ (Finset.mem_Iio.mp hj).le).eventually_ge_atTop 1
  filter_upwards [h.base.eventually (P.rim_zone i p (A+1)),hb,he.eventually_le_const one_pos] with x hx hb he
  have h₀ : (0:Fin (n+1)) ∈ Finset.Iio i := Finset.mem_Iio.mpr (Fin.pos_iff_ne_zero.mpr hi)
  have hs : 1 ≤ (∑ j ∈ Finset.Iio i,(P.point x.1).1 j).re := by
    rw [Complex.re_sum]
    exact (hb _ h₀).trans (Finset.single_le_sum (fun j hj => zero_le_one.trans (hb j hj)) h₀)
  have hh : P.wall i p A x.1 = P.wall i p (A+1) x.1 + ∑ j ∈ Finset.Iio i,(P.point x.1).1 j := by
    rw [wall_eq,wall_eq,Complex.ofReal_add,Complex.ofReal_one];ring
  have hv := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans he)
  rw [Complex.sub_re,hh,Complex.add_re] at hv
  have ht : 0 ≤ (P.wall i p (A+1) x.1).re := hx.2
  linarith
theorem ShortMove.captured (h : P.ShortMove bg v d p i side q) : q ≤ ((P.lens bg v d)).border p i side := by
  cases side
  · apply move_joint h.base
    filter_upwards [h.angle] with x ht ε he hx
    obtain ⟨hu,hm⟩ := ht hx.2.1
    have hb : |(((P.lens bg v d)).place x).im| * ((P.lens bg v d)).speed i x ≤ 2 := by rw [lens_rate]; exact hx.1
    rcases split_cuff he hx.2.2.1 hx.2.2.2 hm with he|he
    · exact .inl ⟨hb,hu,he⟩
    exact .inr ⟨hb,hu,he⟩
  refine move_rim h.base (fun A => ?_) ?_
  · filter_upwards [h.angle,h.positive A,h.base.eventually (P.rim_zone i p A)] with x ht hp hx
    have hb : |(((P.lens bg v d)).place x).im| * ((P.lens bg v d)).speed i x ≤ 2 := by rw [lens_rate]; exact hx.1.2.1
    exact ⟨⟨hx.1.1,hb,(ht hx.1.2.2).1⟩,hp⟩
  filter_upwards [h.angle,h.base.eventually (P.rim_zone i p 0)] with x ht hx using (ht hx.1.2.2).2
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Segment.Capture
section -- module Hilbert16.Flags.Segment.Reach
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
open QuotientEstimate
variable {v : ι → ℂ} {side : Bool} {a b : ℝ}
public def span (u : β → ℝ) (a : ℝ) (x : β × ℝ) := x.2 * QuotientEstimate.step u a x.1
public def travel (u : β → ℝ) (a : ℝ) (x : β × ℝ) : β × ℂ := (x.1,span u a x)
lemma travel_rate {u : β → ℝ} (hu : Tendsto u m atTop) (a : ℝ) :
    Rate (map (travel u a) (zone m)) (u ∘ Prod.fst) a Prod.snd := by
  intro b hb
  change ∀ᶠ x in zone m,‖(span u a x:ℂ)‖ ≤ Real.exp (-b*u x.1)
  apply eventually_prod_principal_iff.mpr
  filter_upwards [precise hu a b hb] with x hx t ht
  exact (show ‖(span u a (x,t):ℂ)‖ ≤ ‖(QuotientEstimate.step u a x:ℂ)‖ by
    simp only [span,Complex.norm_real,norm_mul,Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hx
public structure Reach (P : L.TargetFamily m B (Y:=ι → ℂ)) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
    (v : ι → ℂ) (d : ℕ) (p : ℝ) (i : Fin (n+1)) (side : Bool) (a : ℝ) : Prop where
  high : Tendsto (height i ∘ P.point) (P.border p i side) atTop
  go : Tendsto (travel (height i ∘ P.point) a) (zone (P.border p i side)) ((P.lens bg v d).border p i side)
  step : Tendsto (span (height i ∘ P.point) a) (zone (P.border p i side)) (𝓝 0)
  full : ∀ᶠ x in zone (P.border p i side),P.clip v d (travel (height i ∘ P.point) a x) = span (height i ∘ P.point) a x
  high' : Tendsto (fun x => height i ((P.lens bg v d).point (travel (height i ∘ P.point) a x)) -
    height i (P.point x.1)) (zone (P.border p i side)) (𝓝 0)
theorem TargetJets.reaches [l.NeBot] [m.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
    (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
    (hp : 2 ≤ p) (ha : 0 < a) : P.Reach bg v d p i side a := by
  have he : Tendsto Prod.fst (map (travel ((height i ∘ P.point)) a) (zone (P.border p i side))) (P.border p i side) := by
    rw [tendsto_map'_iff];exact tendsto_fst
  have hu := (h.overlap ht hg hs hp i side).large i le_rfl
  have hv := travel_rate hu a
  have hm := h.shortMove (v:=v) ht hg hs hp he ha hv
  refine ⟨hu,hm.captured,?_,?_,?_⟩
  · have hh := ((Complex.continuous_re.tendsto 0).comp (hv.vanishesAt (hu.comp he) ha)).comp tendsto_map
    exact hh
  · obtain ⟨h₁,h₂⟩ := h.border_height ht hg hs hp i side
    exact P.unclipped v d (hu.comp he) ha hv (fun _ ht => he.eventually (h₁ _ ht)) (he.eventually h₂)
  exact ((Complex.continuous_re.tendsto 0).comp (hm.gap _ le_rfl)).comp tendsto_map
variable (r : P.Reach bg v d p i side a) {X : Type} [NormedAddCommGroup X] {F : β × ℂ → X}
include r in
theorem Reach.rate (hf : Rate (border (P.lens bg v d) p i side) ((height i ∘ point (P.lens bg v d))) b F) :
    Rate (zone (P.border p i side)) (((height i ∘ P.point)) ∘ Prod.fst) b (F ∘ travel ((height i ∘ P.point)) a) := by
  intro c hc
  obtain ⟨e,he,he'⟩ := exists_between hc
  have hu : Tendsto (((height i ∘ P.point)) ∘ Prod.fst) (zone (P.border p i side)) atTop := r.high.comp tendsto_fst
  have hh := r.high'.const_mul (-e)
  rw [mul_zero] at hh
  filter_upwards [r.go.eventually (hf e he'),hh.eventually_le_const one_pos,
    (hu.const_mul_atTop (sub_pos.mpr he)).eventually_ge_atTop 1] with x hx hg hu
  refine hx.trans (Real.exp_le_exp.mpr ?_)
  dsimp only [comp_apply] at *
  linarith only [hg,hu]
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Segment.Reach
section -- module Hilbert16.Flags.Segment.Restriction
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
open QuotientEstimate
variable {v : ι → ℂ} {side : Bool} {a b : ℝ}
variable (P bg v)
public def complexTrace (F : Point n (ι→ℂ) → ℂ) (x : β × ℂ) (t : ℂ) := F (L.trialPoint bg v (P.point x.1) t)
public def realTrace (F : Point n (ι→ℂ) → ℂ) (x : β) (t : ℝ) := F (L.trialPoint bg v (P.point x) t)
variable {P bg v} {F : Point n (ι→ℂ) → ℂ} {s : ℕ}
variable (r : P.Reach bg v d p i side a)
include r in
theorem Reach.orders (he : Response.Orders (border (P.lens bg v d) p i side) ((height i ∘ point (P.lens bg v d))) b s (P.clip v d) (P.complexTrace bg v F)) :
    Response.Orders (zone (P.border p i side)) (((height i ∘ P.point)) ∘ Prod.fst) b s (span ((height i ∘ P.point)) a) (fun x => P.realTrace bg v F x.1) := by
  have h₁ : Response.Orders (zone (P.border p i side)) (((height i ∘ P.point)) ∘ Prod.fst) b s (P.clip v d ∘ travel ((height i ∘ P.point)) a)
    (P.complexTrace bg v F ∘ travel ((height i ∘ P.point)) a) :=
    ⟨r.go.eventually he.smooth,fun k hk => r.rate (he.bound k hk)⟩
  have hu : Tendsto (((height i ∘ P.point)) ∘ Prod.fst) (zone (P.border p i side)) atTop := r.high.comp tendsto_fst
  exact (h₁.move r.full).comp (x:=span ((height i ∘ P.point)) a) (f:=fun _ => Complex.ofReal) hu
    (Response.Orders.analytic hu (Complex.ofRealCLM.analyticAt _) r.step)
include r in
theorem Reach.stretch (he : Rate (border (P.lens bg v d) p i side) ((height i ∘ point (P.lens bg v d))) b (F ∘ ((P.lens bg v d)).point))
    (hw : ((P.lens bg v d)).point =ᶠ[expanded m] fun w => L.trialPoint bg v (P.point w.1) (P.clip v d w)) :
    StripRate (P.border p i side) ((height i ∘ P.point)) b (stretch (P.realTrace bg v F) ((height i ∘ P.point)) a) := by
  refine (r.rate he).congr ?_
  filter_upwards [r.go.eventually (hw.filter_mono (((P.lens bg v d)).border_le ..)),r.full] with x hx he
  change F (((P.lens bg v d)).point (travel ((height i ∘ P.point)) a x)) = _
  rw [hx,he]; rfl
end Hilbert16.Flags.Layout.TargetFamily
namespace Hilbert16.Flags.Response.Orders
open Implicit QuotientEstimate TrialSegment
variable {β : Type} {m : Filter β} {U : β → ℝ} {a b : ℝ} {f : β → ℝ → ℂ}
theorem stretch_two (h : Orders (zone m) (U ∘ Prod.fst) b 2
    (Layout.TargetFamily.span U a) (fun x => f x.1)) :
    StripRate m U b (stretch (df (df f)) U a) := by
  refine (h.bound 2 le_rfl).of_le (.of_forall fun x => ?_)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ,iteratedDeriv_one]
  exact le_rfl
theorem stretch_one (h : Orders (zone m) (U ∘ Prod.fst) b 2
    (Layout.TargetFamily.span U a) (fun x => f x.1)) :
    (∀ᶠ i in m,DifferentiableAt ℝ (f i) 0) ∧ Rate m U b (QuotientEstimate.first f) := by
  have ht : Tendsto (fun x => (x,(0:ℝ))) m (zone m) := tendsto_section ⟨le_rfl,zero_le_one⟩
  constructor
  · filter_upwards [ht.eventually h.smooth] with x hx
    simp only [Layout.TargetFamily.span,zero_mul] at hx
    exact hx.differentiableAt (by norm_num)
  intro c hc
  filter_upwards [ht.eventually (h.bound 1 (by decide) c hc)] with x hx
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_one,Layout.TargetFamily.span,zero_mul,
    comp_apply,QuotientEstimate.first,df] using hx
end Hilbert16.Flags.Response.Orders
end
end -- module Hilbert16.Flags.Segment.Restriction
section -- module Hilbert16.Flags.Segment.Interpolate
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
open QuotientEstimate
variable {v : ι → ℂ} {side : Bool} {a b : ℝ}
variable {S : Support} {F : Point n (ι→ℂ) → ℂ} {G : ℝ → Point n (ι→ℂ) → ℂ}
theorem first_trace (F : Point n (ι→ℂ) → ℂ) : QuotientEstimate.first ((P.realTrace bg v) F) = (sense L bg (0,v)) F ∘ P.point := by
  funext x
  have hh : (P.realTrace bg v) F x = fun t : ℝ => F (L.rebuild bg (P.point x + t • (0,v))) := by
    funext t
    have hw : (t:ℂ) • ((0,v):Point n (ι→ℂ)) = t • ((0,v):Point n (ι→ℂ)) := by
      rw [show (t:ℂ) = t • (1:ℂ) by simp [Complex.real_smul],smul_assoc,one_smul]
    rw [realTrace,trialPoint,hw]
  simp only [QuotientEstimate.first,df,comp_apply,sense,hh]
theorem trace_tail (r : ℝ) : tail S ((P.realTrace bg v) F) (fun s => (P.realTrace bg v) (G s)) r = (P.realTrace bg v) (F - ∑ s ∈ S.cut r,G s) := by
  funext x t
  simp only [tail,realTrace,Pi.sub_apply,Finset.sum_apply]
variable (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : 2 ≤ p) [l.NeBot] [m.NeBot]
include h ht hg hs hp
theorem TargetJets.differentiate
    (hf : Response.Orders (border (P.lens bg v d) p i side) ((height i ∘ point (P.lens bg v d))) b 2 (P.clip v d) (P.complexTrace bg v F))
    (hv : ∀ t ∈ S.set,Response.Orders (border (P.lens bg v d) p i side) ((height i ∘ point (P.lens bg v d))) t 2 (P.clip v d) (P.complexTrace bg v (G t)))
    (he : Support.Transitions (L.sampleBorder y bg i side) (height i) F S G) :
    Support.Transitions (P.border p i side) ((height i ∘ P.point)) ((sense L bg (0,v)) F ∘ P.point) S (fun s => (sense L bg (0,v)) (G s) ∘ P.point) ∧
    (∀ s ∈ S.set,Rate (P.border p i side) ((height i ∘ P.point)) s ((sense L bg (0,v)) (G s) ∘ P.point)) := by
  obtain ⟨hw,ht',hw'⟩ := h.lens v ht
  have hu := (h.overlap ht hg hs hp i side).large i le_rfl
  have hw₁ := (hw.overlap ht' hg hs hp i side).large i le_rfl
  have hv' := hw.arrives_border ht' hp i side
  have h₁ (a : ℝ) (ha : 0 < a) : P.Reach bg v d p i side a := h.reaches ht hg hs hp ha
  have h₂ := ((h₁ 1 one_pos).orders hf).stretch_one
  have h₃ := fun t ht => ((h₁ 1 one_pos).orders (hv t ht)).stretch_one
  have h₄ : ∀ t ∈ S.set,Rate (P.border p i side) ((height i ∘ P.point)) t (QuotientEstimate.first ((P.realTrace bg v) (G t))) := fun t ht => (h₃ t ht).2
  simp only [← first_trace]
  refine ⟨QuotientEstimate.transitions (Z:=coord i ∘ P.point) hu
    h₂.1 (fun t ht => (h₃ t ht).1) h₄ ?_,h₄⟩
  intro c
  obtain ⟨b',hb'⟩ := S.finite.bddBelow
  let e := min b b'
  let a := max 1 (c-e)
  let t := a+c
  have ha : 0 < a := lt_of_lt_of_le one_pos (le_max_left ..)
  have hr := h₁ a ha
  have ht₀ : Response.Orders (border (P.lens bg v d) p i side) ((height i ∘ point (P.lens bg v d))) e 2 (P.clip v d) (P.complexTrace bg v (F - ∑ s ∈ S.cut t,G s)) := by
    have hj := Response.Orders.sum hw₁ (S.cut t) fun s h =>
      (hv s (Support.mem_cut.mp h).1).weaken ((min_le_right b b').trans (hb' (Support.mem_cut.mp h).1))
    refine ((hf.weaken (min_le_left b b')).sub hw₁ hj).congr (.of_forall fun x => .of_forall fun u => ?_)
    simp only [complexTrace,Pi.sub_apply,Finset.sum_apply]
  have ht₁ := hr.orders ht₀
  obtain ⟨K,hK⟩ := he t
  have ht₂ : Rate (border (P.lens bg v d) p i side) ((height i ∘ point (P.lens bg v d))) t ((F - ∑ s ∈ S.cut t,G s) ∘ ((P.lens bg v d)).point) :=
    Rate.of_estimate ⟨K,hv'.eventually hK⟩ hw₁
  refine ⟨t,le_add_of_nonneg_left ha.le,a,e,sub_le_iff_le_add.mp (le_max_right ..),?_⟩
  rw [trace_tail]
  exact ⟨ht₁.smooth,hr.stretch ht₂ hw',ht₁.stretch_two⟩
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Segment.Interpolate
section -- module Hilbert16.Flags.ResponseEnds
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}
open Layout Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
    (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1)) (P : Probe (Point n Y))
    (F : Point n Y → ℂ) (H : RowFormula n Y)
omit [NormedSpace ℝ Y] in
theorem trial_sign (q : Point n Y) (v : Y) (t : ℂ) :
    Tree.sign (L.trialPoint bg v q t) = Tree.sign q := by
  have hd : ¬L.dep 0 := fun h => (Fin.zero_le _).not_gt (L.child_lt h)
  simp [Tree.sign,trialPoint,rebuild,L.regenerated_free bg hd]
variable [IsScalarTower ℝ ℂ Y] {J : Set Y} {D : Tree n Y 0}
theorem ends (q : P.I → Point n Y) (v : Y) (he : P.sample = fun w => L.trialPoint bg v (q w))
    (hc : IsCompact J) (ha : D.Legal J) (ho : ∀ᶠ w in P.l,(P.point w).2 ∈ J) :
    P.Jets (fun j => D.root ∘ P.sample j) := by
  cases D with | pair F =>
    let s := fun w => Tree.sign (q w)
    let u := fun w t => (q w).2 + (t:ℂ) • v
    have hr : (fun j => (Tree.pair F).root ∘ P.sample j) = fun j => F (s j) ∘ u j := by
      funext w t
      simp only [comp_apply,Tree.root,he,trial_sign]
      rfl
    rw [hr]
    have hu : ∀ᶠ w in P.l,u w (P.anchor w) ∈ J := by
      simpa only [Probe.point,he,trialPoint,rebuild,Prod.snd_add,Prod.smul_snd] using ho
    have hh : ∀ᶠ w in P.l,AnalyticAt ℂ (F (s w) ∘ u w) (P.anchor w) :=
      hu.mono fun w hw => (ha _ _ hw).comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
    have ht (N : ℕ) : Orders P.l (Complex.re ∘ P.z) 0 N P.anchor u := by
      obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn id J)
      have hv : Rate P.l (Complex.re ∘ P.z) 0 (fun w => u w (P.anchor w)) :=
        Rate.bounded P.large (hu.mono fun w hw => hC _ hw)
      exact Orders.affine (g := fun w => (q w).2) P.large (((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ) hv
    refine ⟨fun _ => hh.mono fun _ hi => hi.restrictScalars.contDiffAt,fun k a ha' => ?_,fun k _ =>
      Rate.zero (hh.mono fun _ hi => CauchyGreen.dbar_eq_zero (axis_hol hi).differentiableAt)⟩
    have hd (j : Bool) : Orders P.l (Complex.re ∘ P.z) 0 k P.anchor (fun w => F j ∘ u w) :=
      (Orders.compact (n := k) P.large hc (fun t h => (ha j t h).restrictScalars) hu).comp (f := u) P.large (ht k)
    filter_upwards [eventually_all.mpr (fun j => (hd j).bound k le_rfl a ha')] with w hw
    exact hw (s w)
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.ResponseEnds
section -- module Hilbert16.Flags.Segment.Piece
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Response
open Layout Transfer Implicit
variable {α ι : Type} [Fintype ι] {m : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f m n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i j : Fin (n+1)}
  {P : Probe (Point n (ι→ℂ))} {F : Point n (ι→ℂ) → ℂ} {H : RowFormula n (ι→ℂ)}
  {c : P.I → ℂ} {C b : ℝ} {N : ℕ}
theorem Sampling.piece {t : ℝ} (hs : Sampling L bg i P) (hz : P.z =ᶠ[P.l] coord i ∘ P.point)
    (hr : Orders P.l ((Complex.re ∘ P.z)) 0 N P.anchor (fun x => F ∘ P.sample x)) :
    Orders P.l ((Complex.re ∘ P.z)) t N P.anchor (fun x => (Expansion.weight (coord i) (-t)*F) ∘ P.sample x) := by
  let A := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin (n+1) → ℂ) (ι→ℂ))
  have hu : Orders P.l ((Complex.re ∘ P.z)) 0 N P.anchor (fun x => coord i ∘ P.sample x) := by
    refine ((hs.levels N).linear P.large A).congr (.of_forall fun x => .of_forall fun w => ?_)
    change (lowerPoint i (P.sample x w)).1 i = _
    simp [lowerPoint,coord]
  have hv := hu.scale (Rate.const P.large ((-t:ℝ):ℂ))
  have hh : Rate P.l ((Complex.re ∘ P.z)) t (fun x => Complex.exp (((-t:ℝ):ℂ)*coord i (P.point x))) := by
    intro c hc
    filter_upwards [hz,P.large.eventually_ge_atTop 0] with x hx ht
    change P.z x = coord i (P.point x) at hx
    rw [← hx,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hc.le) ht
  have he := (hv.exponential P.large hh).mul P.large hr
  rw [add_zero] at he
  exact he
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.Segment.Piece
section -- module Hilbert16.Flags.Segment.Growth
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Response
open Layout Transfer Implicit
variable {α ι : Type} [Fintype ι] {m : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f m n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i j : Fin (n+1)}
  {P : Probe (Point n (ι→ℂ))} {F : Point n (ι→ℂ) → ℂ} {H : RowFormula n (ι→ℂ)}
  {c : P.I → ℂ} {C b : ℝ} {N : ℕ}
public def FreezesAt (L : Layout f m n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (i : Fin (n+1))
    (P : Probe (Point n (ι→ℂ))) (c : P.I → ℂ) (N : ℕ) (F : Point n (ι→ℂ) → ℂ) :=
  ∃ H r C, ∀ᶠ x in P.l,L.FrozenAt bg i F H N r (jetPrice i (P.point x) (c x) C) (P.point x)
lemma Sampling.growing (hs : Sampling L bg j P) (hr : ∀ᶠ x in P.l,∃ r,
    L.FrozenAt bg j F H N r (jetPrice j (P.point x) (c x) C) (P.point x))
    (hc : HeightBound P c) (hh : ∀ᶠ x in P.l,0 ≤ height j (P.point x))
    (hb : Rate P.l ((Complex.re ∘ P.z)) b (fun x => Real.exp (C*(1+height j (P.point x))))) :
    Orders P.l ((Complex.re ∘ P.z)) b N P.anchor (fun x => F ∘ P.sample x) := by
  have hg : Rate P.l ((Complex.re ∘ P.z)) b (fun x => jetSize N H.live (lowerPoint j (P.point x))) := by
    refine hb.mul_slow (price_bound j P hc C) ?_
    filter_upwards [hr,hh] with x ⟨r,hr⟩ hh
    rw [Real.norm_of_nonneg (size_nonneg ..),Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.exp_nonneg _),← Real.exp_add,← mul_add]
    have he := hr.growth
    rw [jetPrice_mul hh] at he
    exact he
  have hv : Orders P.l ((Complex.re ∘ P.z)) b N (lowerPoint j ∘ P.point) (fun _ => H.live) :=
    ⟨hr.mono fun _ ⟨_,hx⟩ => hx.smooth,fun k hk =>
      hg.of_le (.of_forall fun _ => (size_le hk ..).trans (le_abs_self _))⟩
  refine ((hv.comp (x:=P.anchor) (f:=cutSample j P) P.large (hs.levels N))).congr ?_
  filter_upwards [hr,hs.hol,hs.balanced] with x ⟨_,hx⟩ hh hb
  filter_upwards [hh.continuousAt.eventually hx.reads,hb] with w hw hb
  exact (hw _ hb rfl).symm
theorem Sampling.parent (hs : Sampling L bg i P) (hz : P.z =ᶠ[P.l] coord i ∘ P.point)
    (hc : HeightBound P c) (hr : FreezesAt L bg i P c N F) :
    ∃ b,Orders P.l ((Complex.re ∘ P.z)) b N P.anchor (fun x => F ∘ P.sample x) := by
  obtain ⟨H,r,C,hC⟩ := hr
  have hh : Tendsto (height i ∘ P.point) P.l atTop := P.large.congr' (hz.fun_comp Complex.re)
  refine ⟨-(2*|C|),hs.growing (hC.mono fun _ hx => ⟨r,hx⟩) hc (hh.eventually_ge_atTop 0) ?_⟩
  intro t ht
  filter_upwards [P.large.eventually_ge_atTop 1,hz] with x hx he
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_exp]
  change 1 ≤ (P.z x).re at hx
  change C*(1+height i (P.point x)) ≤ -t*(P.z x).re
  have hu : height i (P.point x) = (P.z x).re := congrArg Complex.re he.symm
  rw [hu]
  calc
    _ ≤ |C| *(2*(P.z x).re) := by gcongr <;> first | exact le_abs_self C | linarith
    _ = 2*|C| *(P.z x).re := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
theorem Sampling.child {w : P.I → Point n (ι→ℂ)} (hs : Sampling L bg j P)
    (hw : Overlap L i w P.l) (hj : j < i) (hz : P.z = coord i ∘ w) (he : w =ᶠ[P.l] P.point)
    (hc : HeightBound P c) (hr : FreezesAt L bg j P c N F) :
    Orders P.l ((Complex.re ∘ P.z)) 0 N P.anchor (fun x => F ∘ P.sample x) := by
  obtain ⟨H,r,C,hC⟩ := hr
  have hh := (hw.large j hj.le).congr' (he.fun_comp (height j))
  refine hs.growing (hC.mono fun _ hx => ⟨r,hx⟩) hc (hh.eventually_ge_atTop 0) ?_
  rw [hz]
  exact (hw.growth hj C).congr (he.fun_comp (fun t => Real.exp (C*(1+height j t))))
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.Segment.Growth
section -- module Hilbert16.Flags.Segment.Testing
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
variable (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : 2 ≤ p) {side : Bool} {v : ι → ℂ} {q : β → Point n (ι→ℂ)} {c : β → ℂ}
variable (hu : Tendsto (height i ∘ P.point) (P.border p i side) atTop)
  (he : P.point =ᶠ[P.border p i side] fun x => L.trialPoint bg v (q x) (c x))
public abbrev alongTrial (hu : Tendsto ((height i ∘ P.point)) (P.border p i side) atTop) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (q : β → Point n (ι→ℂ)) (v : ι→ℂ) (c : β → ℂ) : Probe (Point n (ι→ℂ)) where
  I := β
  l := (P.border p i side)
  z := coord i ∘ P.point
  large := hu
  sample w := L.trialPoint bg v (q w)
  anchor := c
include h ht hu he in
theorem TargetJets.along_value : Tendsto (Prod.snd ∘ (alongTrial hu bg q v c).point) (P.border p i side) (𝓝 (lift y)) :=
  ((ht.target_limit.congr' h.target).mono_left (P.border_le ..)).congr' (he.fun_comp _)
include h ht hg he in
theorem TargetJets.along_sampling (ho : Overlap L i P.point (P.border p i side)) (hj : j ≤ i) : Sampling L bg j (alongTrial hu bg q v c) := by
  have ha : ∀ᶠ t in 𝓝 (lift y),∀ j,L.dep j → AnalyticAt ℂ (bg j) t :=
    eventually_all.mpr fun j => by
      by_cases hj : L.dep j
      · exact (hg _ hj).eventually_analyticAt.mono fun _ h _ => h
      exact .of_forall fun _ h => (hj h).elim
  obtain ⟨K,hK,hK',ha'⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr ha)
  exact Sampling.trial L bg j (alongTrial hu bg q v c) q v rfl hK (fun j hj _ h => interior_subset (ha' h) j hj)
    ((h.along_value ht hu he).eventually (mem_interior_iff_mem_nhds.mp hK'))
    (fun k hk => (ho.slow k (hk.trans hj)).congr (he.fun_comp (coord k)))
include h ht hu he in
theorem TargetJets.along_ends {D : Tree n (ι→ℂ) 0} {J : Set (ι→ℂ)}
    (hJ : J ∈ 𝓝 (lift y)) (hd : D.Legal J) (N : ℕ) :
    Response.Orders (P.border p i side) ((height i ∘ P.point)) 0 N c (fun x => D.root ∘ L.trialPoint bg v (q x)) := by
  obtain ⟨K,hK,hK',ha'⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hJ)
  have hf : D.Legal K := by
    cases D with
    | pair F => exact fun s _ h => hd s _ (interior_subset (ha' h))
  have hh := ends L bg (alongTrial hu bg q v c) q v rfl hK hf ((h.along_value ht hu he).eventually (mem_interior_iff_mem_nhds.mp hK'))
  exact ⟨hh.smooth N,fun k _ => hh.growth k⟩
variable [l.NeBot] [m.NeBot]
include h ht hg hs hp he in
theorem TargetJets.along_frozen {F : Point n (ι→ℂ) → ℂ} {S : RowFormula n (ι→ℂ)}
    (hj : j = i ∨ j = prev i) (hr : ∀ᶠ A in atTop,L.RowFreezes bg y A j F S) (N : ℕ) :
    FreezesAt L bg j (alongTrial hu bg q v c) P.place N F := by
  obtain ⟨M,hM⟩ := L.exists_fixed
  obtain ⟨A,hA,hA'⟩ := (hr.and (eventually_ge_atTop M)).exists
  obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM hA' univ_mem 0 hp
  have hd : ∀ᶠ δ in 𝓝[>] (0:ℝ),δ ∈ Ioc 0 1 :=
    Filter.Eventually.and self_mem_nhdsWithin ((eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ,hδ,hr⟩ := (hd.and (hA P h ht hp)).exists
  obtain ⟨r,_,C,hC⟩ := hr N
  refine ⟨S,r,C,?_⟩
  filter_upwards [hC.filter_mono (T.border_part i side hδ hj),he] with x hx he
  rwa [he] at hx
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Segment.Testing
section -- module Hilbert16.Flags.Segment.Rows
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
variable (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : 2 ≤ p) {side : Bool} {v : ι → ℂ} {q : β → Point n (ι→ℂ)} {c : β → ℂ}
variable (he : P.point =ᶠ[P.border p i side] fun x => L.trialPoint bg v (q x) (c x))
variable {r : ℕ} {D : Tree n (ι→ℂ) (r+1)} {J : Set (ι→ℂ)} [l.NeBot] [m.NeBot]
include h ht hg hs hp he in
theorem TargetJets.along_rows (hi : i.val = r) (hJ : J ∈ 𝓝 (lift y)) (hD : D.Legal J)
    (hf : ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A i D.root S)
    (hk : ∀ t ∈ D.support.set,i ≠ 0 → ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A (prev i) (D.next t).root S) (N : ℕ) :
    (∃ b,Response.Orders (P.border p i side) ((height i ∘ P.point)) b N c (fun x => D.root ∘ L.trialPoint bg v (q x))) ∧
    (∀ t ∈ D.support.set,Response.Orders (P.border p i side) ((height i ∘ P.point)) t N c (fun x => sidePiece i D t ∘ L.trialPoint bg v (q x))) := by
  have ho := h.overlap ht hg hs hp i side
  have hu := ho.large _ le_rfl
  let T := alongTrial hu bg q v c
  have hz : T.z =ᶠ[T.l] coord i ∘ T.point := he.fun_comp (coord i)
  have hc : HeightBound T P.place := (h.border_height ht hg hs hp i side).1
  have h₁ : Sampling L bg i T := h.along_sampling ht hg hu he ho le_rfl
  constructor
  · obtain ⟨S,hS⟩ := hf
    exact h₁.parent hz hc (h.along_frozen ht hg hs hp hu he (.inl rfl) hS N)
  intro t ht'
  apply h₁.piece (F:= (D.next t).root) hz
  by_cases hj : i = 0
  · have hzero : r = 0 := by simp [hj] at hi; exact hi.symm
    cases hzero
    have hd : (D.next t).Legal J := by cases D;exact hD.2 t
    exact h.along_ends ht hu he hJ hd N
  obtain ⟨S,hS⟩ := hk t ht' hj
  have hj' : prev i < i := by
    change i.val-1 < i.val
    have hz := Fin.pos_iff_ne_zero.mpr hj
    omega
  have hu' : Sampling L bg (prev i) T := h.along_sampling ht hg hu he ho hj'.le
  exact hu'.child ho hj' rfl he hc (h.along_frozen ht hg hs hp hu he (.inr rfl) hS N)
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Segment.Rows
section -- module Hilbert16.Flags.Segment.Differentiate
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n r : ℕ} {L : Layout f l n}
  {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i : Fin (n+1)} {side : Bool}
  {S : Support} {F : Point n (ι→ℂ) → ℂ} {G : ℝ → Point n (ι→ℂ) → ℂ}
  {D : Tree n (ι→ℂ) (r+1)} {J : Set (ι→ℂ)}
variable [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
include hg hs
variable {β : Type} {m : Filter β} [m.NeBot] {d : ℕ} {B C p : ℝ}
  {P : L.TargetFamily m B (Y:=ι → ℂ)} {Q : β → Gaussian.Request ι d}
theorem TargetFamily.TargetJets.sense_edges (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hp : 2 ≤ p) (v : ι → ℂ) (hi : i.val = r) (hJ : J ∈ 𝓝 (lift y)) (hD : D.Legal J)
    (hf : ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A i D.root S)
    (hk : ∀ t ∈ D.support.set,i ≠ 0 → ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A (prev i) (D.next t).root S)
    (he : Support.Transitions (L.sampleBorder y bg i side) (height i) D.root D.support (sidePiece i D)) :
    Support.Transitions (P.border p i side) (height i ∘ P.point)
      (sense L bg (0,v) D.root ∘ P.point) D.support (fun t => sense L bg (0,v) (sidePiece i D t) ∘ P.point) ∧
    (∀ t ∈ D.support.set,Rate (P.border p i side) (height i ∘ P.point) t
      (sense L bg (0,v) (sidePiece i D t) ∘ P.point)) := by
  obtain ⟨hw,ht',hw'⟩ := h.lens v ht
  obtain ⟨⟨b,hb⟩,hs'⟩ := hw.along_rows ht' hg hs hp
    (hw'.filter_mono ((P.lens bg v d).border_le p i side)) hi hJ hD hf hk 2
  exact h.differentiate ht hg hs hp hb hs' he
theorem sense_transition (v : ι → ℂ) (hi : i.val = r) (hJ : J ∈ 𝓝 (lift y)) (hD : D.Legal J)
    (hf : ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A i D.root S)
    (hk : ∀ t ∈ D.support.set,i ≠ 0 → ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A (prev i) (D.next t).root S)
    (he : Support.Transitions (L.sampleBorder y bg i side) (height i) D.root D.support (sidePiece i D)) :
    Support.Transitions (L.sampleBorder y bg i side) (height i) (sense L bg (0,v) D.root) D.support
      (fun t => sense L bg (0,v) (sidePiece i D t)) ∧
    Support.Orders (L.sampleBorder y bg i side) (height i) D.support (fun t => sense L bg (0,v) (sidePiece i D t)) := by
  constructor
  · apply AllEdges.aggregate hg hs
    intro β m _ d B C p P Q h ht hp
    exact (h.sense_edges hg hs ht hp v hi hJ hD hf hk he).1
  intro t ht c hc
  refine ⟨0,?_⟩
  intro β m _ d B C p P Q h hu hp
  filter_upwards [(h.sense_edges hg hs hu hp v hi hJ hD hf hk he).2 t ht c hc] with w hw
  simpa only [mem_ofPred_eq,comp_apply,zero_sub,neg_mul] using hw
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Segment.Differentiate
section -- module Hilbert16.Flags.Segment.Regular
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n r : ℕ} {L : Layout f l n}
  {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i : Fin (n+1)} {side : Bool}
  {S : Support} {F : Point n (ι→ℂ) → ℂ} {G : ℝ → Point n (ι→ℂ) → ℂ}
  {D : Tree n (ι→ℂ) (r+1)} {J : Set (ι→ℂ)}
theorem sample_balanced : ∀ᶠ w in (L.sampleBorder y bg i side),L.Balanced bg w := by
  intro β m _ d B C p P Q h ht hp
  filter_upwards [h.reach.filter_mono (P.border_le ..)] with x hx
  rw [hx.point];exact L.joint_balanced _ _ _
theorem sample_analytic (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y)) :
    ∀ᶠ w in (L.sampleBorder y bg i side),∀ j,L.dep j → AnalyticAt ℂ (bg j) w.2 := by
  rw [eventually_all]
  refine fun j => ?_
  by_cases hj : L.dep j
  · exact Filter.Eventually.mono (f := L.sampleBorder y bg i side) (sample_center.eventually (hg j hj).eventually_analyticAt) fun _ hw _ => hw
  exact Filter.Eventually.of_forall (f := L.sampleBorder y bg i side) fun _ h => (hj h).elim
variable (v : ι → ℂ)
lemma trial_real (w : Point n (ι→ℂ)) : L.trialPoint bg v w ∘ Complex.ofReal = (line L bg (0,v)) w := by
  funext t
  simp only [comp_apply,trialPoint,Response.line]
  rw [show (t:ℂ) = t • (1:ℂ) by simp [Complex.real_smul],smul_assoc,one_smul]
variable [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
include hg hs
theorem sample_regular (hi : i.val = r) (hJ : J ∈ 𝓝 (lift y)) (hD : D.Legal J)
    (hf : ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A i D.root S)
    (hk : ∀ t ∈ D.support.set,i ≠ 0 → ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A (prev i) (D.next t).root S)
    {t : ℝ} (ht : t ∈ D.support.set) :
    ∀ᶠ w in (L.sampleBorder y bg i side),DifferentiableAt ℝ (D.root ∘ (line L bg (0,v)) w) 0 ∧ DifferentiableAt ℝ ((D.next t).root ∘ (line L bg (0,v)) w) 0 := by
  have h₁ : ∀ᶠ w in (L.sampleBorder y bg i side),DifferentiableAt ℝ (D.root ∘ (line L bg (0,v)) w) 0 ∧ DifferentiableAt ℝ (sidePiece i D t ∘ (line L bg (0,v)) w) 0 := by
    unfold sampleBorder
    intro β m _ d B C p P Q h hu hp
    have he : P.point =ᶠ[P.border p i side] fun x => L.trialPoint bg v (P.point x) 0 := by
      filter_upwards [(h.arrives_border hu hp i side).eventually sample_balanced] with x hx
      simp [trialPoint,hx.fixed]
    obtain ⟨⟨_,hb⟩,hh⟩ := h.along_rows hu hg hs hp he hi hJ hD hf hk 1
    filter_upwards [hb.smooth,(hh t ht).smooth] with x hx hy
    have ht {F : Point n (ι→ℂ) → ℂ} (hf : ContDiffAt ℝ 1 (F ∘ L.trialPoint bg v (P.point x)) 0) :
        DifferentiableAt ℝ (F ∘ (line L bg (0,v)) (P.point x)) 0 := by
      rw [← trial_real,← Function.comp_assoc]
      exact (hf.differentiableAt one_ne_zero).comp (f:=Complex.ofReal) (0:ℝ) Complex.ofRealCLM.differentiableAt
    exact ⟨ht hx,ht hy⟩
  have hsb : ∀ᶠ w in L.sampleBorder y bg i side, L.Balanced bg w := sample_balanced
  have hsa : ∀ᶠ w in L.sampleBorder y bg i side, ∀ j, L.dep j → AnalyticAt ℂ (bg j) w.2 := sample_analytic (L:=L) (y:=y) (bg:=bg) (i:=i) (side:=side) hg
  change ∀ᶠ w in L.sampleBorder y bg i side, _
  intro β m _ d B C p P Q hP hR hp
  filter_upwards [h₁ P hP hR hp, hsb P hP hR hp, hsa P hP hR hp] with x hw hb ha
  let w := P.point x
  have hp := (line_derivative L bg (0,v) w hb ha).differentiableAt
  have hc : DifferentiableAt ℝ (fun s => ((line L bg (0,v)) w s).1 i) 0 :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) i).differentiableAt.comp _ hp.fst
  have hW : DifferentiableAt ℝ (Expansion.weight (coord i) t ∘ (line L bg (0,v)) w) 0 :=
    (hc.const_mul (t:ℂ)).cexp
  refine ⟨hw.1,(hW.mul hw.2).congr_of_eventuallyEq (.of_forall fun s => ?_)⟩
  simp only [w,sidePiece,Pi.mul_apply,comp_apply,Expansion.weight,← mul_assoc,← Complex.exp_add,
    Complex.ofReal_neg,neg_mul,add_neg_cancel,Complex.exp_zero,one_mul]
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Segment.Regular
section -- module Hilbert16.Flags.Differentiate.Read
noncomputable section
open Set Filter Function Topology Complex
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (v : Point n Y) {J : Set Y}
open Response
variable {w : Point n Y}
omit [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] in
lemma sense_sign (hv : (v.1 0).im = 0) (w : Point n Y) (t : ℝ) :
    Tree.sign (Response.line L bg v w t) = Tree.sign w := by
  have hd : ¬ L.dep 0 := fun h => (Fin.zero_le _).not_gt (L.child_lt h)
  simp [Tree.sign,Response.line,rebuild,L.regenerated_free bg hd,hv]
theorem differentiatedTree_read (h : q ≤ n+1) (hv : (v.1 0).im = 0)
    {D : Tree n Y q} (hD : D.Legal J) (hw : w.2 ∈ J) :
    (L.differentiatedTree bg v D h).root w = sense L bg v D.root w := by
  cases D with
  | step F S H => rfl
  | pair F =>
    have he : (Tree.pair F).root ∘ Response.line L bg v w = fun t : ℝ => F (Tree.sign w) (w.2+t • v.2) := by
      funext t
      simp only [comp_apply,Tree.root,sense_sign L bg v hv];rfl
    change _ = deriv ((Tree.pair F).root ∘ Response.line L bg v w) 0
    rw [he]
    have hh := ((hD (Tree.sign w) w.2 hw).differentiableAt.hasFDerivAt.restrictScalars ℝ)
    have ht : HasDerivAt (fun t : ℝ => w.2 + t • v.2) v.2 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v.2).const_add w.2
    exact (hh.comp_hasDerivAt_of_eq 0 ht (by simp)).deriv.symm
theorem differentiatedTree_piece {D : Tree n Y (q+1)} (h : q+1 ≤ n+1) (hv : (v.1 0).im = 0)
    (hD : D.Legal J) (hw : w.2 ∈ J) (hb : L.Balanced bg w) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) w.2)
    {t : ℝ} (ht : t ∈ D.support.set) (hd : DifferentiableAt ℝ ((D.next t).root ∘ Response.line L bg v w) 0) :
    sidePiece (top h) (L.differentiatedTree bg v D h) t w = sense L bg v (sidePiece (top h) D t) w := by
  let i := top h
  let A := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin (n+1) → ℂ) Y)
  have hu : HasDerivAt (coord i ∘ Response.line L bg v w) (L.flow bg v i w) 0 :=
    A.hasFDerivAt.comp_hasDerivAt 0 (line_derivative L bg v w hb hg)
  have hx := ((hu.const_mul ((-t:ℝ):ℂ)).cexp.mul hd.hasDerivAt).deriv
  simp only [comp_apply,line_zero L bg v w hb] at hx
  have hy : sense L bg v (sidePiece i D t) w =
      (Complex.exp (((-t:ℝ):ℂ)*coord i w) * (((-t:ℝ):ℂ)*L.flow bg v i w)) * (D.next t).root w +
        Complex.exp (((-t:ℝ):ℂ)*coord i w) * sense L bg v (D.next t).root w := hx
  rw [hy,sidePiece,Pi.mul_apply,L.differentiatedTree_next,if_pos ht,speedBranch_read _ _ _ _ _ _ _ hb,
    differentiatedTree_read _ _ _ _ hv (hD.unroll.2 t) hw]
  simp only [Expansion.weight,Complex.ofReal_neg,i]
  ring
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Differentiate.Read
section -- module Hilbert16.Flags.Differentiate.Row
noncomputable section
open Function Set Filter Topology Complex
open scoped Classical ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {M A : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {J : Set (ι→ℂ)}
  {i : Fin (n+1)} {F : Point n (ι→ℂ) → ℂ} {D E : Tree n (ι→ℂ) q} {h : q ≤ n+1}
variable {D : Tree n (ι→ℂ) (q+1)} {h : q+1 ≤ n+1}
  {side : Bool}
lemma FrozenTree.previous (hd : L.FrozenTree M y bg D h) (t : ℝ) (hi : top h ≠ 0) :
    L.FrozenOn M y bg (prev (top h)) (D.next t).root := by
  cases q with
  | zero => exact (hi rfl).elim
  | succ q => exact (hd.2 t).1
theorem differentiatedTree_transition [l.NeBot] (hc : L.FreezeContext M y bg)
    (hJ : J ∈ 𝓝 (lift y)) (hd : D.Legal J) (hf : L.FrozenTree M y bg D h)
    (he : Support.Transitions (L.sampleBorder y bg (top h) side) (height (top h)) D.root D.support (sidePiece (top h) D)) (v : ι → ℂ) :
    Support.Transitions (L.sampleBorder y bg (top h) side) (height (top h)) (L.differentiatedTree bg (0,v) D h).root
      (L.differentiatedTree bg (0,v) D h).support (sidePiece (top h) (L.differentiatedTree bg (0,v) D h)) := by
  have hn : ∀ t ∈ D.support.set,(top h) ≠ 0 → ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A (prev (top h)) (D.next t).root S :=
    fun t _ hi => (hf.previous t hi).late
  have hh := (sense_transition hc.analytic hc.symm v (i:=top h) rfl hJ hd hf.1.late hn he).1
  have hm (t : ℝ) (ht : t ∈ D.support.set) : sidePiece (top h) (L.differentiatedTree bg (0,v) D h) t =ᶠ[(L.sampleBorder y bg (top h) side)]
      Response.sense L bg (0,v) (sidePiece (top h) D t) := by
    have hu : ∀ᶠ w in L.sampleBorder y bg (top h) side,
        DifferentiableAt ℝ (D.root ∘ Response.line L bg (0,v) w) 0 ∧
        DifferentiableAt ℝ ((D.next t).root ∘ Response.line L bg (0,v) w) 0 :=
      sample_regular (l:=l) (L:=L) (y:=y) (bg:=bg) (i:=top h) (side:=side) v hc.analytic hc.symm rfl hJ hd hf.1.late hn ht
    have hsb : ∀ᶠ w in L.sampleBorder y bg (top h) side, L.Balanced bg w := sample_balanced
    have hsa : ∀ᶠ w in L.sampleBorder y bg (top h) side, ∀ j, L.dep j → AnalyticAt ℂ (bg j) w.2 := sample_analytic (l:=l) (L:=L) (y:=y) (bg:=bg) (i:=top h) (side:=side) hc.analytic
    have hsj : ∀ᶠ w in L.sampleBorder y bg (top h) side, w.2 ∈ J := sample_center.eventually hJ
    intro β m _ d B C p P Q hP hR hp
    filter_upwards [hu P hP hR hp, hsb P hP hR hp, hsa P hP hR hp, hsj P hP hR hp] with x hw hb ha hj
    exact L.differentiatedTree_piece bg (0,v) h rfl hd hj hb ha ht hw.2
  rw [differentiatedTree_root,differentiatedTree_support]
  intro d
  obtain ⟨C,hC⟩ := hh d
  refine ⟨C,?_⟩
  have hm' : ∀ᶠ w in L.sampleBorder y bg (top h) side, ∀ t ∈ D.support.cut d, sidePiece (top h) (L.differentiatedTree bg (0,v) D h) t w = Response.sense L bg (0,v) (sidePiece (top h) D t) w := by
    intro β m _ d0 B C0 p P Q hP hR hp
    exact (eventually_all_finset (D.support.cut d)).mpr fun t ht => hm _ (Support.mem_cut.mp ht).1 P hP hR hp
  intro β m _ d0 B C0 p P Q hP hR hp
  filter_upwards [hC P hP hR hp, hm' P hP hR hp] with x hw he
  simp only [Pi.sub_apply,Finset.sum_apply] at hw ⊢
  rw [Finset.sum_congr rfl he];exact hw
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Differentiate.Row
section -- module Hilbert16.Flags.Differentiate.Response
noncomputable section
open Function Set Filter Topology Complex
open scoped Classical ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {M A : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {J : Set (ι→ℂ)}
  {i : Fin (n+1)} {F : Point n (ι→ℂ) → ℂ} {D E : Tree n (ι→ℂ) q} {h : q ≤ n+1}
variable [l.NeBot] (hc : L.FreezeContext M y bg) (hJ : J ∈ 𝓝 (lift y))
include hc hJ
theorem BuiltAtoms.border (hd : BuiltAtoms h J D) : L.BorderTree y bg D h := by
  induction hd with
  | zero => exact BorderTree.zero h
  | atom e hg =>
    exact (certified_atom h e hg).near.borderTree (SideTree.atom L bg J h e hg.continuousOn) hJ hc
  | product h k hf hg => exact hf.product hg h.legal k.legal hc
  | plus h k hf hg => exact hf.plus hg h.legal k.legal
  | sum h hf => exact BorderTree.sum _ (fun i _ => (h i).legal) (fun i _ => hf i)
theorem BorderTree.differentiate (hg : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J)
    (hd : L.BorderTree y bg D h) (hl : D.Legal J) (hf : L.FrozenTree M y bg D h) (v : ι → ℂ) :
    L.BorderTree y bg (L.differentiatedTree bg (0,v) D h) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun side => differentiatedTree_transition hc hJ hl hf (hd.1 side) v,fun t => ?_⟩
    rw [differentiatedTree_next]
    split
    · have h₁ := ih (hd.2 t) (hl.unroll.2 t) (hf.2 t)
      have h₂ := L.velocityFactor_built bg (0,v) h hg t
      unfold speedBranch
      split
      · exact h₁
      refine h₁.plus (J:=J) ((h₂.border hc hJ).product (hd.2 t) h₂.legal (hl.unroll.2 t) hc) ?_ ?_
      · exact L.differentiatedTree_legal bg (0,v) _ hg (hl.unroll.2 t)
      exact h₂.legal.product (hl.unroll.2 t)
    exact BorderTree.zero _
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Differentiate.Response
section -- module Hilbert16.Flags.HolomorphicWords
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {I : Type} [Fintype I] [DecidableEq I]
public def holoWord (H : (I → ℂ) → ℂ) : List I → (I → ℂ) → ℂ
  | [] => H
  | i :: w => fun v => fderiv ℂ (holoWord H w) v (Pi.single i 1)
theorem analytic_word {H : (I → ℂ) → ℂ} {v : I → ℂ} (h : AnalyticAt ℂ H v) (w : List I) :
    AnalyticAt ℂ (holoWord H w) v := by
  induction w with
  | nil => exact h
  | cons i w ih => exact AnalyticGerm.analytic_direction ih _
theorem complex_apply (F : (I → ℂ) →L[ℂ] ℂ) (v : I → ℂ) :
    F v = ∑ j, F (Pi.single j 1) * v j := by
  conv_lhs => rw [← Finset.univ_sum_single v,map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have he : Pi.single j (v j) = v j • (Pi.single j 1 : I → ℂ) := by
    rw [← Pi.single_smul,smul_eq_mul,mul_one]
  rw [he,map_smul,smul_eq_mul,mul_comm]
variable {ι : Type} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter ι} {U : ι → ℝ} {x : ι → X} {k N : ℕ} {b : ℝ}
  {H : (I → ℂ) → ℂ} {c d : X → I → ℂ}
public def holoAlong (H : (I → ℂ) → ℂ) (c d : X → I → ℂ) (w : List I) :=
  holoWord H w ∘ segment c d
theorem holoAlong_deriv (w : List I) (p : ℝ × X)
    (h : AnalyticAt ℂ H (segment c d p))
    (hg : DifferentiableAt ℝ (holoAlong H c d w) p) :
    dt (holoAlong H c d w) p =
      (∑ i, holoAlong H c d (i :: w) * constantAlong (fun z => d z i)) p := by
  have hd : HasDerivAt (fun t => segment c d (t,p.2)) (d p.2) p.1 := by
    have hh := ((hasDerivAt_id p.1).smul_const (d p.2)).const_add (c p.2)
    rw [one_smul] at hh
    exact hh
  have HH := ((analytic_word h w).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    p.1 hd
  rw [(hasDerivAt hg).unique HH,Finset.sum_apply]
  exact complex_apply _ _
omit [DecidableEq I] in
theorem segment_smooth (hc : ∀ᶠ i in l, ContDiffAt ℝ k c (x i))
    (hd : ∀ᶠ i in l, ContDiffAt ℝ k d (x i)) : Smooth l x k (segment c d) := by
  filter_upwards [tendsto_fst.eventually hc,tendsto_fst.eventually hd] with p hc hd
  exact (hc.comp (sample x p) contDiffAt_snd).add
    (contDiffAt_fst.smul (hd.comp (sample x p) contDiffAt_snd))
omit [DecidableEq I] in
theorem segment_bound (hU : Tendsto U l atTop) (hc : JetRate l U x 0 k 0 c)
    (hd : JetRate l U x 0 k 0 d) : Bounds l U x k 0 (segment c d) := by
  have hu : Tendsto (U ∘ Prod.fst) (zone l) atTop := hU.comp tendsto_fst
  have ht : Bounds l U x k 0 Prod.fst := by
    apply JetRate.clm hu (ContinuousLinearMap.fst ℝ ℝ X)
    apply Rate.bounded hu (B := 1)
    apply eventually_prod_principal_iff.mpr
    exact Eventually.of_forall fun _ t ht => by
      change ‖t‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact ht.2
  have H := JetRate.bilin ht (constantAlong_bound hU hd) hu (ContinuousLinearMap.lsmul ℝ ℝ)
  rw [add_zero] at H
  exact JetRate.add (constantAlong_bound hU hc) H hu
public structure CompactBox (H : (I → ℂ) → ℂ) (c d : X → I → ℂ) (l : Filter ι)
    (U : ι → ℝ) (x : ι → X) (k : ℕ) (b : ℝ) : Prop where
  compact : ∃ K, IsCompact K ∧ AnalyticOnNhd ℂ H K ∧
    ∀ᶠ i in zone l, segment c d (sample x i) ∈ K
  center : ∀ᶠ i in l, ContDiffAt ℝ (↑(k+1)) c (x i)
  increment : ∀ᶠ i in l, ContDiffAt ℝ (↑(k+1)) d (x i)
  slow : JetRate l U x 0 k 0 c
  small : JetRate l U x 0 k b d
  positive : 0 < b
theorem CompactBox.smooth (h : CompactBox H c d l U x k b) (w : List I) :
    Smooth l x (k+1) (holoAlong H c d w) := by
  obtain ⟨K,_,hH,hK⟩ := h.compact
  filter_upwards [segment_smooth h.center h.increment,hK] with i hi hj
  exact ((analytic_word (hH _ hj) w).restrictScalars (𝕜 := ℝ)).contDiffAt.comp _ hi
theorem CompactBox.bound (h : CompactBox H c d l U x k b) (hU : Tendsto U l atTop) (w : List I) :
    Bounds l U x k 0 (holoAlong H c d w) := by
  obtain ⟨K,hc,hH,hK⟩ := h.compact
  have hu : Tendsto (U ∘ Prod.fst) (zone l) atTop := hU.comp tendsto_fst
  have hh := segment_bound hU h.slow (h.small.weaken h.positive.le)
  apply JetRate.compose hu hh
  exact JetRate.compact hu hc hK fun v hv => (analytic_word (hH v hv) w).restrictScalars
theorem CompactBox.data (h : CompactBox H c d l U x k b) (hU : Tendsto U l atTop) (N : ℕ) :
    Data (holoAlong H c d) (fun i z => d z i) l U x k N b where
  smooth w _ := h.smooth w
  directions i := by
    filter_upwards [tendsto_fst.eventually h.increment] with p hp
    exact (ContinuousLinearMap.proj i).contDiff.contDiffAt.comp _
      (hp.comp (sample x p) contDiffAt_snd)
  derivative w _ := by
    obtain ⟨K,_,hH,hK⟩ := h.compact
    filter_upwards [segment_smooth h.center h.increment,hK,(h.smooth w).near] with i hi hj hk
    filter_upwards [hi.continuousAt.eventually (hH _ hj).eventually_analyticAt,hk] with p hp hq
    exact holoAlong_deriv w p hp hq
  last w _ := h.bound hU w
  small i := h.small.linear hU (ContinuousLinearMap.proj i)
public def analyticCoeff (H : (I → ℂ) → ℂ) (c : X → I → ℂ) (w : List I) : X → ℂ :=
  fun z => (w.length.factorial : ℂ)⁻¹ * holoWord H w (c z)
omit [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem scaled_holoAlong (w : List I) :
    scaled (holoAlong H c d) w = analyticCoeff H c w := by
  funext z
  simp [scaled,holoAlong,analyticCoeff,segment]
theorem CompactBox.coeff (h : CompactBox H c d l U x k b) (hU : Tendsto U l atTop) (w : List I) :
    JetRate l U x 0 k 0 (analyticCoeff H c w) := by
  rw [← scaled_holoAlong (d := d) w]
  exact ((h.bound hU w).restrict hU ⟨le_rfl,zero_le_one⟩).linear hU
    (ContinuousLinearMap.mul ℝ ℂ (w.length.factorial : ℂ)⁻¹)
theorem CompactBox.taylor (h : CompactBox H c d l U x k b) (hU : Tendsto U l atTop) (N : ℕ) :
    JetRate l U x 0 k (N*b) ((fun z => H (c z+d z)) -
      ∑ w ∈ short I N, analyticCoeff H c w * (w.map (fun i z => d z i)).prod) := by
  have h₁ := Data.taylor _ _ (h.data hU N) hU
  have he : cut 1 (holoAlong H c d []) = fun z => H (c z+d z) := by
    funext z
    simp [cut,holoAlong,holoWord,segment]
  simpa only [he,scaled_holoAlong] using h₁
end Hilbert16.Flags.TrialSegment
end
end -- module Hilbert16.Flags.HolomorphicWords
section -- module Hilbert16.Flags.Differentiate.Word
noncomputable section
open Function Set Filter Topology Complex
open scoped Classical ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {M A : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {J : Set (ι→ℂ)}
  {i : Fin (n+1)} {F : Point n (ι→ℂ) → ℂ} {D E : Tree n (ι→ℂ) q} {h : q ≤ n+1}
open TrialSegment Response
theorem differentiatedTree_center (v : Point n (ι→ℂ)) (hl : D.Legal J) :
    (L.differentiatedTree bg v D h).centerValue = fun z => fderiv ℂ D.centerValue z v.2 := by
  induction q with
  | zero => cases D; rfl
  | succ q ih =>
    rw [Tree.centerValue,differentiatedTree_next]
    change _ = fun z => fderiv ℂ (D.next 0).centerValue z v.2
    split
    · rw [speedBranch,if_pos rfl]
      exact ih (hl.unroll.2 0)
    rename_i hn
    rw [hl.unroll.1 _ hn,Tree.center_zero]
    ext; simp
variable (L bg)
public def ordinaryTrace (F : Point n (ι→ℂ) → ℂ) (w : Point n (ι→ℂ)) (z : ι→ℂ) := F (L.rebuild bg (w.1,z))
theorem sense_trace (v : ι→ℂ) (w : Point n (ι→ℂ)) (z : ι→ℂ)
    (hf : DifferentiableAt ℂ (L.ordinaryTrace bg F w) z) :
    L.ordinaryTrace bg (sense L bg (0,v) F) w z = fderiv ℂ (L.ordinaryTrace bg F w) z v := by
  let W := L.rebuild bg (w.1,z)
  have he (t : ℝ) : L.rebuild bg (W+t • (0,v)) = L.rebuild bg (w.1,z+t • v) := by
    refine (L.rebuild_balanced _ _).unique (L.rebuild_balanced _ _) rfl fun j hj => ?_
    simp [rebuild,W,L.regenerated_free bg hj]
  change deriv (fun t : ℝ => F (L.rebuild bg (W+t • (0,v)))) 0 = _
  simp_rw [he]
  have ht : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  exact ((hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 ht (by simp)).deriv
variable [DecidableEq ι]
public def partialTree (D : Tree n (ι→ℂ) q) (h : q ≤ n+1) : List ι → Tree n (ι→ℂ) q
  | [] => D
  | i::u => L.differentiatedTree bg (0,Pi.single i 1) (partialTree D h u) h
variable {L bg}
theorem partialTree_legal (hg : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J) (hd : D.Legal J) (u : List ι) :
    (L.partialTree bg D h u).Legal J := by
  induction u with
  | nil => exact hd
  | cons i u ih => exact L.differentiatedTree_legal bg _ h hg ih
theorem partialTree_clean (hd : D.Clean) (u : List ι) : (L.partialTree bg D h u).Clean := by
  induction u with
  | nil => exact hd
  | cons i u ih => exact L.differentiatedTree_clean bg _ h ih
theorem partialTree_center (hg : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J) (hd : D.Legal J) (u : List ι) :
    (L.partialTree bg D h u).centerValue = holoWord D.centerValue u := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [partialTree,differentiatedTree_center _ (partialTree_legal hg hd u),ih];rfl
theorem partialTree_trace {D : Tree n (ι→ℂ) (q+1)} {h : q+1 ≤ n+1} {z : ι→ℂ}
    {w : Point n (ι→ℂ)} (hf : AnalyticAt ℂ (L.ordinaryTrace bg D.root w) z) (u : List ι) :
    L.ordinaryTrace bg (L.partialTree bg D h u).root w =ᶠ[𝓝 z] holoWord (L.ordinaryTrace bg D.root w) u := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [partialTree,differentiatedTree_root]
    filter_upwards [ih.eventuallyEq_nhds,(analytic_word hf u).eventually_analyticAt] with z he hz
    rw [L.sense_trace bg _ _ _ (hz.differentiableAt.congr_of_eventuallyEq he),he.fderiv_eq]
    rfl
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Differentiate.Word
end
namespace H16_SM
open scoped Classical Topology
public def m12 : Prop := type_of% @Hilbert16.Flags.Layout.partialTree_trace
end H16_SM
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := H16CutA → H16_SM.m12
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → H16_SM.m5 → H16_SM.m6 → H16_SM.m7 → H16_SM.m8 → H16_SM.m9 → H16_SM.m10 → H16_SM.m11 → H16_SM.m12 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 => h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 (h1 hc)
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
