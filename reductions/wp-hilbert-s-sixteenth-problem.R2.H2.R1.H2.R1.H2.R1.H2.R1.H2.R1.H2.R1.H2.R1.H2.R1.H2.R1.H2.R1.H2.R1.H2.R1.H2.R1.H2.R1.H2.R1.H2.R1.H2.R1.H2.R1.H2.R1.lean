import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); v2[20] wrapped on R_A. -/
section
variable [_ca : H16CutA]
section
open scoped Classical Topology
open Hilbert16 Set Function Topology MeasureTheory
namespace Hilbert16.Defects
private theorem poly_exp : ∀ (C : Real) (N : Nat) {a : Real},LT.lt (0 : Real) a → Filter.Eventually (fun (x : Real) => LE.le (HMul.hMul C (HPow.hPow x N)) (Real.exp (HMul.hMul a x))) Filter.atTop := @H16CutA.t17 _ca
end Hilbert16.Defects
namespace Hilbert16.Flags.Exponent
private theorem inj {n : ℕ} {x y : Exponent (n + 1)} (h : head x = head y) (k : tail x = tail y) : x = y := by rw [← cons_head_tail x, ← cons_head_tail y, h, k]
end Hilbert16.Flags.Exponent
end
section -- module Hilbert16.Interior.ClockScheme
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base
variable {α ι : Type} [Fintype ι] {U : Generic α}
public structure Scheme (C : Clock U) (f : ι → ScalarAt α) where
  J : Type
  [count : Fintype J]
  input : J → Term α
  point : J → ℂ
  converges : ∀ j, Tendsto (C.value (input j)) U.line (𝓝 (point j))
  output : ι → Term α
  shape : (J → ℂ) → ι → ℂ
  analytic : AnalyticAt ℝ shape point
  margin : ∀ i, shape point i ≠ 0
  formula : ∀ᶠ z in U.base, ∀ i, f i z = C.value (output i) z * shape (fun j => C.value (input j) z) i
public instance {C : Clock U} {f : ι → ScalarAt α} (S : Scheme C f) : Fintype S.J := S.count
namespace Scheme
variable {C : Clock U} {f : ι → ScalarAt α} (S : Scheme C f)
public def vanishes := ∀ j, (S.input j).weight ≠ 0 → S.point j = 0
theorem raw (h : ∀ i, Controlled U (f i)) (old : α → ℝ) :
    ∃ C : Clock U, C.nearer old ∧ Nonempty (Scheme C f) := by
  obtain ⟨A,hA⟩ := Controlled.compatible h old zero_lt_one
  let C : Clock U := ⟨A.center,A.direction,hA.mono fun _ h => h.1.1⟩
  let v : Line α → A.chart.index → ℂ := fun z j => C.value (A.chart.input j) z
  have hx : closedBall A.chart.center A.chart.radius ∈ U.line.map v := by
    change ∀ᶠ z in U.line, v z ∈ _
    exact (hA.filter_mono U.line_le).mono fun _ h =>
      ball_subset_closedBall (ball_subset_ball (half_le_self A.chart.pos.le) h.1.2)
  obtain ⟨p,hp,hv⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds' _ hx
  refine ⟨C,hA.mono (fun _ h => h.2.1),⟨⟨A.chart.index,A.chart.input,p,
    tendsto_pi_nhds.mp (show Tendsto v U.line (𝓝 p) from hv),A.chart.lead,A.chart.shape,
    A.chart.analytic _ hp,?_,hA.mono fun _ h i => (h.2.2 i).symm⟩⟩⟩
  intro i hi
  have h := A.chart.margin _ hp i
  simp [hi] at h
include S in
theorem rebase (b : Bin C) : ∃ T : Scheme b.clock f, (∀ i, (T.output i).weight = 0) ∧ T.vanishes := by
  let K := Option S.J
  let q : K → ℂ := fun i => i.elim 0 S.point
  let t : K → Term α := fun i => i.elim b.variableAt (fun j => b.freeze (S.input j))
  let restore := fun (w : K → ℂ) i => w (some i) * Bin.factor (S.input i).weight (w none)
  let shape := fun (w : K → ℂ) i => Bin.factor (S.output i).weight (w none) * S.shape (restore w) i
  have h₀ : restore q = S.point := by ext; simp [restore,q]
  have h₁ : shape q = S.shape S.point := by ext; simp [shape,h₀,q]
  have hp (i : K) : AnalyticAt ℝ (fun w : K → ℂ => w i) q :=
    (ContinuousLinearMap.proj i : (K → ℂ) →L[ℝ] ℂ).analyticAt _
  have hq (r : ℚ) : AnalyticAt ℝ (fun w : K → ℂ => Bin.factor r (w none)) q :=
    (Bin.analytic_factor r).comp_of_eq (hp none) rfl
  have h₂ : AnalyticAt ℝ restore q := AnalyticAt.pi fun i => (hp (some i)).mul (hq _)
  have h₃ := S.analytic.comp_of_eq h₂ h₀
  have h₄ : AnalyticAt ℝ shape q := AnalyticAt.pi fun i => (hq _).mul (analyticAt_pi_iff.mp h₃ i)
  have ht (i) : Tendsto (b.clock.value (t i)) U.line (𝓝 (q i)) := by
    cases i with
    | none => exact b.variable_limit
    | some i => exact b.freeze_limit (S.converges i)
  have he : ∀ᶠ z in U.base, ∀ i, f i z =
      b.clock.value (b.freeze (S.output i)) z * shape (fun j => b.clock.value (t j) z) i := by
    have hi := eventually_all.mpr fun i => b.recover (S.input i)
    have ho := eventually_all.mpr fun i => b.recover (S.output i)
    filter_upwards [S.formula,hi,ho] with z he hi ho i
    have hr : (fun j => C.value (S.input j) z) = restore (fun j => b.clock.value (t j) z) := funext hi
    rw [he i,hr,ho i,mul_assoc]
    rfl
  let T : Scheme b.clock f :=
    ⟨K,t,q,ht,fun i => b.freeze (S.output i),shape,h₄,by rw [h₁]; exact S.margin,he⟩
  refine ⟨T,fun _ => rfl,?_⟩
  rintro (_|i) h
  · rfl
  exact (h rfl).elim
theorem prepare (h : ∀ i, Controlled U (f i)) (old : α → ℝ) :
    ∃ C : Clock U, C.nearer old ∧ ∃ T : Scheme C f, T.vanishes := by
  obtain ⟨C,hc,⟨S⟩⟩ := raw h old
  by_cases he : S.vanishes
  · exact ⟨C,hc,S,he⟩
  unfold vanishes at he
  push Not at he
  obtain ⟨j,hj,hp⟩ := he
  obtain ⟨b⟩ := C.bin hj hp (S.converges j)
  obtain ⟨T,_,ht⟩ := S.rebase b
  exact ⟨b.clock,(b.nearer.and hc).mono (fun _ h => h.1.trans h.2),T,ht⟩
end Scheme
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.ClockScheme
section -- module Hilbert16.Interior.ClockComplete
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Scheme
open Base
variable {α ι : Type} [Fintype ι] {U : Generic α} {C : Clock U}
  {f : ι → ScalarAt α} (S : Scheme C f)
public def full := S.vanishes ∧ ∀ i, (S.output i).weight ≠ 0 →
  ∀ l, Tendsto (C.value (S.output i)) U.line (𝓝 l) → l = 0
theorem complete (h : ∀ i, Controlled U (f i)) (old : α → ℝ) :
    ∃ C : Clock U, C.nearer old ∧ ∃ T : Scheme C f, T.full := by
  obtain ⟨C,hc,S,hs⟩ := prepare h old
  by_cases he : S.full
  · exact ⟨C,hc,S,he⟩
  have hn := not_and.mp he hs
  push Not at hn
  obtain ⟨j,hj,l,hp,hl⟩ := hn
  obtain ⟨b⟩ := C.bin hj hl hp
  obtain ⟨T,hT,ht⟩ := S.rebase b
  exact ⟨b.clock,(b.nearer.and hc).mono (fun _ h => h.1.trans h.2),T,ht,fun i h => (h (hT i)).elim⟩
public def args (z : Line α) (j : S.J) := C.value (S.input j) z
theorem limit : Tendsto S.args U.line (𝓝 S.point) := tendsto_pi_nhds.mpr S.converges
theorem unit_limit (i : ι) : Tendsto (fun z => S.shape (S.args z) i) U.line (𝓝 (S.shape S.point i)) :=
  (analyticAt_pi_iff.mp S.analytic i).continuousAt.tendsto.comp S.limit
theorem output_limit {i : ι} {l : ℂ} (h : Tendsto (f i) U.line (𝓝 l)) :
    Tendsto (C.value (S.output i)) U.line (𝓝 (l/S.shape S.point i)) := by
  have hu := S.unit_limit i
  refine (h.div hu (S.margin i)).congr' ?_
  filter_upwards [S.formula.filter_mono U.line_le,hu.eventually_ne (S.margin i)] with z hz hn
  exact (div_eq_iff hn).mpr (hz i)
theorem weight_zero (hs : S.full) {i : ι} {l : ℂ} (hl : l ≠ 0) (h : Tendsto (f i) U.line (𝓝 l)) :
    (S.output i).weight = 0 := by
  by_contra he
  exact div_ne_zero hl (S.margin i) (hs.2 i he _ (S.output_limit h))
end Hilbert16.Interior.Scene.Scheme
end
end -- module Hilbert16.Interior.ClockComplete
section -- module Hilbert16.Interior.BoxSimple
noncomputable section
open Set Filter Metric
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar
variable {α : Type} {U : Generic α} {m : ℕ}
public def RealVector (a : Coeff m) := ∀ i, conj (a i) = a i
theorem RealVector.eval {a : Coeff m} (h : RealVector a) (z : ℂ) : conj (poly a z) = poly a (conj z) := by
  unfold RealVector at h
  simp only [poly,map_sum,map_mul,map_pow,h]
theorem simple {a : Line α → Coeff m} {b : Coeff m} {y : ℝ}
    (ha : ∀ i, Expr U (fun z => a z i)) (hr : ∀ᶠ z in U.line, RealVector (a z))
    (hb : Tendsto a U.line (𝓝 b)) (h₀ : poly b y = 0) (h₁ : deriv (poly b) y ≠ 0) :
    ∃ c : Line α → ℝ, Expr U (fun z => (c z:ℂ)) ∧ Tendsto c U.line (𝓝 y) ∧
      ∀ᶠ z in U.base, poly (a z) (c z) = 0 := by
  let f := fun w : Coeff m × ℂ => poly w.1 w.2
  have hd : 0 < ‖jet f 1 (b,(y:ℂ))‖ := by simpa [jet,iteratedDeriv_one,f] using norm_pos_iff.mpr h₁
  obtain ⟨R,hR⟩ := local_patch (analytic_poly (b,(y:ℂ))) h₀ (half_pos hd) (half_lt_self hd)
  have hS : (b,(y:ℂ)) ∈ closedBall R.center R.radius :=
    ball_subset_closedBall (ball_subset_ball (half_le_self R.positive.le) hR)
  have hp : b ∈ closedBall R.center.1 R.radius := by
    rw [mem_closedBall,Prod.dist_eq] at hS
    exact (le_max_left ..).trans hS
  have he : R.root b = (y:ℂ) := (R.graph _ hS).mp h₀
  let v : ScalarAt α := R.root ∘ a
  have hv : Tendsto v U.line (𝓝 (y:ℂ)) := by
    rw [← he]
    exact (R.analytic b hp).continuousAt.tendsto.comp hb
  have hw : Tendsto (fun z => conj (v z)) U.line (𝓝 (y:ℂ)) := by
    simpa only [Complex.conj_ofReal,Function.comp_def] using Complex.continuous_conj.continuousAt.tendsto.comp hv
  have hh : closedBall R.center R.radius ∈ 𝓝 (b,(y:ℂ)) :=
    mem_of_superset (isOpen_ball.mem_nhds hR) fun _ h =>
      ball_subset_closedBall (ball_subset_ball (half_le_self R.positive.le) h)
  have hk : ∀ᶠ z in U.line, poly (a z) (v z) = 0 ∧ (↑(v z).re:ℂ) = v z := by
    filter_upwards [(hb.prodMk_nhds hv).eventually hh,(hb.prodMk_nhds hw).eventually hh,hr] with z h h' hr
    have ht : poly (a z) (v z) = 0 := (R.graph _ h).mpr rfl
    have hc : poly (a z) (conj (v z)) = 0 := by rw [← hr.eval,ht,map_zero]
    have he : v z = conj (v z) := (R.graph _ h').mp hc
    refine ⟨ht,Complex.ext rfl ?_⟩
    have hi := congrArg Complex.im he
    simp only [Complex.conj_im] at hi
    simp only [Complex.ofReal_im]
    linarith
  have hn : b ≠ 0 := by
    intro h
    have he : poly b = fun _ => 0 := by ext; simp [poly,h]
    simp [he] at h₁
  obtain ⟨g,hg,hg',he⟩ := Expr.select_root ha (z := v ∘ project) (hb.eventually_ne hn)
    (show ∀ᶠ z in U.line, poly (a z) (v z) = 0 from hk.mono fun _ h => h.1)
  have he : g =ᶠ[U.line] v := he
  have ht : (fun z => ((g z).re:ℂ)) =ᶠ[U.line] g := by
    filter_upwards [hk,he] with z h he
    rw [he]
    exact h.2
  refine ⟨fun z => (g z).re,hg.real,Complex.continuous_re.continuousAt.tendsto.comp (hv.congr' he.symm),?_⟩
  filter_upwards [hg',hg.real.lift_eq hg ht] with z h he
  rw [he]
  exact h
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.BoxSimple
section -- module Hilbert16.Interior.BoxCandidate
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar
variable {α : Type} {U : Generic α} {m : ℕ} {a b : Line α → Coeff m}
theorem Expr.cross (ha : ∀ i, Expr U (fun z => a z i)) (hb : ∀ i, Expr U (fun z => b z i))
    (k : Fin (m+1)) (l : Fin (m+m+1)) : Expr U (fun z => Scalar.cross (a z) (b z) k l) := by
  refine fun_sum _ fun i => fun_sum _ fun j => ?_
  split
  · exact ((ha i).mul (hb j)).mul (const U _)
  exact const U 0
theorem Expr.capPoly (ha : ∀ i, Expr U (fun z => a z i)) (hb : ∀ i, Expr U (fun z => b z i))
    (k : Fin (m+1)) (l : Fin (m+m+1)) : Expr U (fun z => Scalar.capPoly (a z) (b z) k l) :=
  (cross hb ha k l).sub (cross ha hb k l)
theorem Expr.cap (ha : ∀ i, Expr U (fun z => a z i)) (hb : ∀ i, Expr U (fun z => b z i))
    {c : ScalarAt α} (hc : Expr U c) (k : Fin (m+1)) : Expr U (fun z => Scalar.cap (a z) (b z) (c z) k) :=
  ((eval hb hc).mul (shift ha hc k)).sub ((eval ha hc).mul (shift hb hc k))
theorem RealVector.cross {a b : Coeff m} (ha : RealVector a) (hb : RealVector b) (k : Fin (m+1)) :
    RealVector (Scalar.cross a b k) := by
  intro i
  unfold RealVector at ha hb
  simp only [Scalar.cross,map_sum,apply_ite,map_mul,map_zero,map_natCast,ha,hb]
theorem RealVector.capPoly {a b : Coeff m} (ha : RealVector a) (hb : RealVector b) (k : Fin (m+1)) :
    RealVector (Scalar.capPoly a b k) := by
  intro i
  rw [Scalar.capPoly,Pi.sub_apply,map_sub,hb.cross ha k i,ha.cross hb k i]
theorem continuous_cross (k : Fin (m+1)) : Continuous (fun v : Coeff m × Coeff m => cross v.1 v.2 k) := by
  refine continuous_pi fun l => continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split <;> fun_prop
theorem continuous_capPoly (k : Fin (m+1)) : Continuous (fun v : Coeff m × Coeff m => capPoly v.1 v.2 k) :=
  ((continuous_cross k).comp (continuous_snd.prodMk continuous_fst)).sub (continuous_cross k)
theorem candidate (ha : ∀ i, Expr U (fun z => a z i)) (hb : ∀ i, Expr U (fun z => b z i))
    (hr : ∀ᶠ z in U.line, RealVector (a z) ∧ RealVector (b z))
    {n d : Coeff m} (hn : Tendsto a U.line (𝓝 n)) (hd : Tendsto b U.line (𝓝 d)) {y : ℝ}
    (h₀ : poly n y = 0) (h₁ : deriv (poly n) y = 0) (hd₀ : poly d y ≠ 0)
    (j : Fin m) (hl : shift n y j.castSucc = 0) (hu : shift n y j.succ ≠ 0) :
    ∃ c : Line α → ℝ, Expr U (fun z => (c z:ℂ)) ∧ Tendsto c U.line (𝓝 y) ∧
      ∀ᶠ z in U.base, cap (a z) (b z) (c z) j.castSucc = 0 := by
  obtain ⟨he,hs⟩ := cap_simple n d j y h₀ h₁ hd₀ hl hu
  have hlim : Tendsto (fun z => capPoly (a z) (b z) j.castSucc) U.line (𝓝 (capPoly n d j.castSucc)) := by
    have ht := ((continuous_capPoly j.castSucc).tendsto (n,d)).comp (hn.prodMk_nhds hd)
    simpa only [Function.comp_def] using ht
  have hvec : ∀ᶠ z in U.line, RealVector (capPoly (a z) (b z) j.castSucc) := hr.mono fun _ h => h.1.capPoly h.2 j.castSucc
  obtain ⟨c,hc,ht,hv⟩ := simple (U := U) (b := capPoly n d j.castSucc) (y := y) (a := fun z => capPoly (a z) (b z) j.castSucc)
    (Expr.capPoly ha hb j.castSucc) hvec
    hlim he hs
  exact ⟨c,hc,ht,hv.mono fun _ h => (capPoly_eval _ _ j.castSucc _).symm.trans h⟩
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.BoxCandidate
section -- module Hilbert16.Interior.SceneReal
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base
variable {α : Type} (U : Generic α)
public abbrev RealAt (α : Type) := Line α → ℝ
public def dx (f : RealAt α) (z : Line α) := deriv (fun x => f (z.1,x)) z.2
public def RealExpr (f : RealAt α) := Expr U (fun z => (f z:ℂ))
namespace RealExpr
variable {U} {f g : RealAt α}
theorem expr (h : RealExpr U f) : Expr U (fun z => (f z:ℂ)) := h
theorem const (U : Generic α) (a : ℝ) : RealExpr U (fun _ => a) := Expr.const U a
theorem parameter (U : Generic α) (a : α → ℝ) : RealExpr U (fun z => a z.1) := Expr.parameter (fun p => (a p:ℂ))
theorem point (U : Generic α) : RealExpr U Prod.snd := Expr.variableAt
theorem trace (h : RealExpr U f) : Trace U f := h.expr.real_trace
theorem congr (h : RealExpr U f) (he : f =ᶠ[U.base] g) : RealExpr U g :=
  h.expr.congr (he.mono fun _ h => congrArg Complex.ofReal h)
theorem add (h : RealExpr U f) (k : RealExpr U g) : RealExpr U (f+g) :=
  (h.expr.add k.expr).congr (.of_forall fun _ => (Complex.ofReal_add ..).symm)
theorem sub (h : RealExpr U f) (k : RealExpr U g) : RealExpr U (f-g) :=
  (h.expr.sub k.expr).congr (.of_forall fun _ => (Complex.ofReal_sub ..).symm)
theorem mul (h : RealExpr U f) (k : RealExpr U g) : RealExpr U (f*g) :=
  (h.expr.mul k.expr).congr (.of_forall fun _ => (Complex.ofReal_mul ..).symm)
theorem div (h : RealExpr U f) (k : RealExpr U g) : RealExpr U (f/g) :=
  (h.expr.div k.expr).congr (.of_forall fun _ => (Complex.ofReal_div ..).symm)
theorem analytic (h : RealExpr U f) : ∀ᶠ z in U.base, AnalyticAt ℝ (fun t => f (z.1,t)) z.2 :=
  h.expr.control.analytic.mono fun _ h => (Complex.reCLM.analyticAt _).comp h
theorem hasDeriv (h : RealExpr U f) :
    ∀ᶠ z in U.base, HasDerivAt (fun x => f (z.1,x)) (dx f z) z.2 :=
  h.analytic.mono fun _ h => h.differentiableAt.hasDerivAt
theorem derivative (h : RealExpr U f) : RealExpr U (dx f) :=
  h.expr.derivative.real.congr (h.expr.hasDeriv.mono fun _ h =>
    congrArg Complex.ofReal (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h).deriv.symm)
theorem lift_ne (h : RealExpr U f) (he : ∀ᶠ z in U.line, f z ≠ 0) : ∀ᶠ z in U.base, f z ≠ 0 :=
  (h.expr.control.lift_ne (he.mono fun _ h => Complex.ofReal_ne_zero.mpr h)).mono fun _ h =>
    Complex.ofReal_ne_zero.mp h
theorem absPower (h : RealExpr U f) (q : ℚ) : RealExpr U (fun z => |f z|^(q:ℝ)) := by
  simpa [RealExpr,power] using h.expr.absPower q
end RealExpr
namespace Clock
variable {U} (C : Clock U)
public def offset (z : Line α) := z.2-C.center z.1
theorem valid : ∀ᶠ z in U.base, C.offset z ≠ 0 := C.positive.mono fun _ h => side_ne h
theorem expr_offset : RealExpr U C.offset := Expr.offset U C.center
public def scale (r : Radius α) (z : Line α) := r.eval z.1 (C.τ z)
theorem scaled (r : Radius α) : RealExpr U (C.scale r) := by
  refine ((RealExpr.parameter U r.scale).mul (C.expr_offset.absPower r.weight)).congr ?_
  filter_upwards [C.abs_eq] with z h
  simp only [scale,Radius.eval,h,offset,Pi.mul_apply]
theorem rate (r : Radius α) :
    ∀ᶠ z in U.base, C.offset z*dx (C.scale r) z = (r.weight:ℝ)*C.scale r z := by
  filter_upwards [C.positive,C.valid] with z h hn
  have hr : dx (C.scale r) z = (r.weight:ℝ)*C.scale r z/C.offset z := (r.rate z.1 C.direction h).deriv
  rw [hr,mul_div_cancel₀ _ hn]
end Clock
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneReal
section -- module Hilbert16.Interior.SceneState
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Projection
variable {α : Type} (U : Generic α)
public structure Coordinate where
  slope : RealAt α
  offset : RealAt α
  hs : RealExpr U slope
  ho : RealExpr U offset
  active : ∀ᶠ z in U.base, slope z ≠ 0
namespace Coordinate
variable {U} (D : Coordinate U)
public def val (z : Line α) (y : ℝ) := D.slope z*y + D.offset z
public def speed (z : Line α) (y : ℝ) (v : Plane) :=
  v.1 * (dx D.slope z*y + dx D.offset z) + D.slope z*v.2
public def sample (w : Point α) := D.val (project w) w.2.2
theorem traces : ∃ I : Ribbon U, Known (whereAt square (fun p z => z.1 ∈ I.area p))
    (fun p z => D.val (p,z.1) z.2) ∧ ∀ p x, x ∈ I.area p → D.slope (p,x) ≠ 0 := by
  obtain ⟨I,hI⟩ := D.hs.trace.pair D.ho.trace
  obtain ⟨J,hJ⟩ := U.ribbon D.active
  let K := I.inter J
  have h := (Known.ident encoded).fst.interval K.area K.open' K.connected
  have ht := Known.ident h.yes
  have hw := ht.fst.compose hI (fun _ _ h => h.2.1)
  exact ⟨K,(hw.fst.mul ht.snd).add hw.snd,fun p x h => hJ p x h.2⟩
theorem nonzero : ∀ᶠ z in U.filter, D.sample z ≠ 0 := by
  obtain ⟨I,hI,hs⟩ := D.traces
  have h := (Known.ident encoded).fst.interval I.area I.open' I.connected
  have he := h.nest (hI.eq (Known.const h.yes 0))
  have hh := U.graph he (fun p x => -D.offset (p,x)/D.slope (p,x)) (fun p z h => by
    apply (eq_div_iff (hs p z.1 h.1)).mpr
    have ht : D.slope (p,z.1)*z.2 + D.offset (p,z.1) = 0 := h.2
    linarith)
  filter_upwards [hh,show ∀ᶠ (z : Point α) in U.filter, z.2.1 ∈ I.area z.1 from I.physical] with z h₁ h₂
  exact fun h => h₁ ⟨h₂,h⟩
public def transform {c s : RealAt α} (hc : RealExpr U c) (hs : RealExpr U s)
    (hn : ∀ᶠ z in U.base, s z ≠ 0) : Coordinate U :=
  ⟨D.slope/s,(D.offset-c)/s,D.hs.div hs,(D.ho.sub hc).div hs,
    (D.active.and hn).mono fun _ h => div_ne_zero h.1 h.2⟩
variable {c s : RealAt α} (hc : RealExpr U c) (hs : RealExpr U s)
  (hn : ∀ᶠ z in U.base, s z ≠ 0)
theorem transform_val (z : Line α) (y : ℝ) :
    (D.transform hc hs hn).val z y = (D.val z y-c z)/s z := by
  simp only [val,transform,Pi.div_apply,Pi.sub_apply]
  ring
theorem transform_speed :
    ∀ᶠ z in U.base, ∀ (y : ℝ) (v : Plane),
      s z*(D.transform hc hs hn).speed z y v =
        D.speed z y v - v.1*(dx c z+dx s z*(D.transform hc hs hn).val z y) := by
  filter_upwards [D.hs.hasDeriv,D.ho.hasDeriv,hc.hasDeriv,hs.hasDeriv,hn] with z ha hb hc' hs' hn' y v
  have h₁ : dx (D.slope/s) z = (dx D.slope z*s z-D.slope z*dx s z)/s z^2 := (ha.div hs' hn').deriv
  have h₂ : dx ((D.offset-c)/s) z = ((dx D.offset z-dx c z)*s z-(D.offset z-c z)*dx s z)/s z^2 :=
    ((hb.sub hc').div hs' hn').deriv
  simp only [speed,val,transform,h₁,h₂,Pi.div_apply,Pi.sub_apply]
  field_simp
  ring
theorem along :
    ∀ᶠ z in U.base, ∀ (γ : ℝ → Plane) (v : Plane) (t : ℝ), (γ t).1 = z.2 → HasDerivAt γ v t →
      HasDerivAt (fun s => D.val (z.1,(γ s).1) (γ s).2) (D.speed z (γ t).2 v) t := by
  filter_upwards [D.hs.hasDeriv,D.ho.hasDeriv] with z h₁ h₂ γ v t ht hd
  have ha := (h₁.comp_of_eq t hd.fst ht.symm).mul hd.snd
  have hb := h₂.comp_of_eq t hd.fst ht.symm
  have h : D.speed z (γ t).2 v = dx D.slope z*v.1*(γ t).2+D.slope (z.1,(γ t).1)*v.2+dx D.offset z*v.1 := by
    rw [ht]; unfold speed; ring
  rw [h]
  exact ha.add hb
end Coordinate
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneState
section -- module Hilbert16.Interior.SceneField
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Dulac
variable {α : Type} {U : Generic α}
public def equation (V : α → Plane → Plane) (C : Clock U) (D : Coordinate U)
    (f : Line α → ℝ → ℂ) (valid : Line α → ℝ → Prop) :=
  ∀ᶠ z in U.base, ∀ y, valid z (D.val z y) →
    let v := V z.1 (z.2,y)
    v.1 ≠ 0 ∧ (↑(C.offset z*D.speed z y v/v.1):ℂ) = f z (D.val z y)
variable {V : α → Plane → Plane} {C : Clock U} {D : Coordinate U}
  {f g : Line α → ℝ → ℂ} {P Q : Line α → ℝ → Prop}
theorem equation.restrict (h : equation V C D f P)
    (he : ∀ᶠ z in U.base, ∀ y, Q z y → P z y ∧ f z y = g z y) : equation V C D g Q := by
  filter_upwards [h,he] with z h he y hy
  obtain ⟨hp,hq⟩ := he _ hy
  rw [← hq]
  exact h y hp
theorem equation.transform (h : equation V C D f P) (T : Clock U) {c s : RealAt α}
    (hc : RealExpr U c) (hs : RealExpr U s) (hn : ∀ᶠ z in U.base, s z ≠ 0)
    (he : ∀ᶠ z in U.base, ∀ t, Q z t → P z (c z+s z*t) ∧
      g z t = (↑(T.offset z / C.offset z / s z):ℂ)*f z (c z+s z*t) -
        ↑(T.offset z*(dx c z+dx s z*t)/s z)) :
    equation V T (D.transform hc hs hn) g Q := by
  filter_upwards [h,hn,he,C.valid,D.transform_speed hc hs hn] with z h hn' he ht hd y hy
  let R := D.transform hc hs hn
  let v := V z.1 (z.2,y)
  let t := R.val z y
  have hv : c z+s z*t = D.val z y := by
    unfold t R
    rw [Coordinate.transform_val,mul_div_cancel₀ _ hn',add_sub_cancel]
  obtain ⟨hp,hg⟩ := he t hy
  rw [hv] at hp hg
  obtain ⟨hnv,hf⟩ := h y hp
  refine ⟨hnv,?_⟩
  change v.1 ≠ 0 at hnv
  have hl := hd y v
  have hr : T.offset z*R.speed z y v/v.1 = T.offset z/C.offset z/s z *
      (C.offset z*D.speed z y v/v.1) - T.offset z*(dx c z+dx s z*t)/s z := by
    field_simp
    linear_combination T.offset z*hl
  rw [hg,← hf,← Complex.ofReal_mul,← Complex.ofReal_sub]
  exact congrArg Complex.ofReal hr
public structure Field (U : Generic α) (m : ℕ) where
  clock : Clock U
  state : Coordinate U
  gain : ScalarAt α
  num : Line α → Coeff m
  den : Line α → Coeff m
  hg : Expr U gain
  hn : ∀ i, Expr U (fun z => num z i)
  hd : ∀ i, Expr U (fun z => den z i)
  real : ∀ᶠ z in U.line, conj (gain z) = gain z ∧ RealVector (num z) ∧ RealVector (den z)
  active : ∀ᶠ z in U.base, gain z ≠ 0
namespace Field
variable {m : ℕ} (A : Field U m)
public def value (z : Line α) (t : ℝ) := A.gain z * poly (A.num z) t / poly (A.den z) t
public def valid (z : Line α) (t : ℝ) := poly (A.den z) t ≠ 0
public def trueFor (V : α → Plane → Plane) := equation V A.clock A.state A.value A.valid
public structure Node where
  n : Coeff m
  d : Coeff m
  y : ℝ
  nonzero : n ≠ 0
  regular : poly d y ≠ 0
  num_limit : Tendsto A.num U.line (𝓝 n)
  den_limit : Tendsto A.den U.line (𝓝 d)
  state_limit : Tendsto A.state.sample U.filter (𝓝 y)
end Field
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneField
section -- module Hilbert16.Interior.SceneShift
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Dulac
variable {α : Type} {U : Generic α} {m : ℕ}
theorem RealVector.translate {a : Coeff m} (ha : RealVector a) (c : ℝ) : RealVector (shift a c) := by
  intro i
  unfold RealVector at ha
  simp only [shift,map_sum,map_mul,map_natCast,map_pow,ha,Complex.conj_ofReal]
theorem RealVector.cap {a b : Coeff m} (ha : RealVector a) (hb : RealVector b) (c : ℝ) :
    RealVector (Scalar.cap a b c) := by
  intro i
  rw [← capPoly_eval,(ha.capPoly hb i).eval,Complex.conj_ofReal]
namespace Field
variable (A : Field U m) (c : RealAt α)
public def head (z : Line α) := poly (A.den z) (c z)
public def shiftNum (z : Line α) := (A.head c z ^ 2)⁻¹ • cap (A.num z) (A.den z) (c z)
public def shiftDen (z : Line α) := (A.head c z)⁻¹ • shift (A.den z) (c z)
public def drift (z : Line α) :=
  poly (A.num z) (c z) / A.head c z - (A.clock.offset z:ℂ)*dx c z/A.gain z
variable {c} (hc : RealExpr U c)
public def centered : Field U m where
  clock := A.clock
  state := A.state.transform hc (RealExpr.const U 1) (.of_forall fun _ => one_ne_zero)
  gain := A.gain
  num := A.shiftNum c
  den := A.shiftDen c
  hg := A.hg
  hn i := ((Expr.eval A.hd hc.expr).pow 2).inv.mul (Expr.cap A.hn A.hd hc.expr i)
  hd i := (Expr.eval A.hd hc.expr).inv.mul (Expr.shift A.hd hc.expr i)
  real := by
    filter_upwards [A.real] with z h
    have hd : conj (A.head c z) = A.head c z := by simp [head,h.2.2.eval]
    refine ⟨h.1,fun i => ?_,fun i => ?_⟩
    · simp only [shiftNum,Pi.smul_apply,smul_eq_mul,map_mul,map_inv₀,map_pow,hd,h.2.1.cap h.2.2 _ i]
    simp only [shiftDen,Pi.smul_apply,smul_eq_mul,map_mul,map_inv₀,hd,h.2.2.translate _ i]
  active := A.active
include hc in
theorem expr_drift : Expr U (A.drift c) :=
  ((Expr.eval A.hn hc.expr).div (Expr.eval A.hd hc.expr)).sub
    ((A.clock.expr_offset.expr.mul hc.derivative.expr).div A.hg)
theorem real_drift : ∀ᶠ z in U.line, conj (A.drift c z) = A.drift c z := by
  filter_upwards [A.real] with z h
  simp only [drift,head,map_sub,map_div₀,map_mul,h.2.1.eval,h.2.2.eval,h.1,Complex.conj_ofReal]
public def withDrift (b : ScalarAt α) (z : Line α) (y : ℝ) := A.gain z*b z + A.value z y
theorem centering {V : α → Plane → Plane} (hv : A.trueFor V) (he : ∀ᶠ z in U.base, A.head c z ≠ 0) :
    equation V A.clock (A.centered hc).state ((A.centered hc).withDrift (A.drift c)) (A.centered hc).valid := by
  refine equation.transform hv _ hc (RealExpr.const U 1) (.of_forall fun _ => one_ne_zero) ?_
  filter_upwards [he,A.active,A.clock.valid] with z he ha hn t ht
  have hd : poly (A.shiftDen c z) t = (A.head c z)⁻¹ * poly (A.den z) (↑(c z+t)) := by
    rw [shiftDen,eval_smul,poly_shift,Complex.ofReal_add]
  change poly (A.shiftDen c z) t ≠ 0 at ht
  rw [hd] at ht
  have hp := right_ne_zero_of_mul ht
  simp only [one_mul,div_self hn,div_one,Complex.ofReal_one,dx,deriv_const,zero_mul,add_zero]
  refine ⟨hp,?_⟩
  change A.gain z*A.drift c z + A.gain z*poly (A.shiftNum c z) t / poly (A.shiftDen c z) t =
    A.value z (c z+t) - ↑(A.clock.offset z*dx c z)
  rw [hd,shiftNum,eval_smul,cap_eval,drift,value,← Complex.ofReal_add,Complex.ofReal_mul]
  unfold head at *
  field_simp
  ring
end Field
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneShift
section -- module Hilbert16.Interior.SceneOrder
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar
variable {α : Type} {U : Generic α} {m : ℕ}
public structure Order (a : Coeff m) (i : Fin (m+1)) : Prop where
  lower : ∀ j, j < i → a j = 0
  active : a i ≠ 0
theorem exists_order {a : Coeff m} (ha : a ≠ 0) : ∃ i, Order a i := by
  classical
  let s := Finset.univ.filter fun i => a i ≠ 0
  have hm (j) : j ∈ s ↔ a j ≠ 0 := by simp [s]
  have hn : s.Nonempty := by
    by_contra! h
    exact ha (funext fun i => not_not.mp ((hm i).not.mp (by simp [h])))
  let i := s.min' hn
  exact ⟨i,fun j h => by by_contra! he; exact h.not_ge (s.min'_le _ ((hm j).mpr he)),
    (hm i).mp (s.min'_mem hn)⟩
theorem order_derivative {n : Coeff m} {y : ℂ} (j : Fin m) (hj : 0 < j.val)
    (h : Order (shift n y) j.succ) : poly n y = 0 ∧ deriv (poly n) y = 0 := by
  let i : Fin m := ⟨0,by omega⟩
  have h₀ := h.lower 0 (show 0 < j.succ by simp)
  have h₁ := h.lower i.succ (show i.succ < j.succ by exact Nat.succ_lt_succ hj)
  have hd := (shift_rate n i y).deriv
  rw [h₁,mul_zero,show i.castSucc = 0 from rfl] at hd
  simp only [shift_zero] at h₀ hd
  exact ⟨h₀,hd⟩
theorem continuous_shift (m : ℕ) : Continuous (fun w : Coeff m × ℂ => shift w.1 w.2) := by
  unfold shift
  fun_prop
theorem shift_limit {a : Line α → Coeff m} {b : Coeff m} {c : RealAt α} {y : ℝ}
    (h : Tendsto a U.line (𝓝 b)) (hc : Tendsto c U.line (𝓝 y)) :
    Tendsto (fun z => shift (a z) (c z)) U.line (𝓝 (shift b y)) := by
  have hv := ((continuous_shift m).tendsto (b,(y:ℂ))).comp
    (h.prodMk_nhds (Complex.continuous_ofReal.continuousAt.tendsto.comp hc))
  simpa only [Function.comp_def] using hv
theorem poly_limit {a : Line α → Coeff m} {b : Coeff m} {c : RealAt α} {y : ℝ}
    (h : Tendsto a U.line (𝓝 b)) (hc : Tendsto c U.line (𝓝 y)) :
    Tendsto (fun z => poly (a z) (c z)) U.line (𝓝 (poly b y)) := by
  simpa only [shift_zero] using tendsto_pi_nhds.mp (shift_limit h hc) 0
namespace Field
variable {A : Field U m} (N : Node A) {j : Fin m} {c : RealAt α}
public structure Depressed (A : Field U m) (j : Fin m) where
  n : Coeff m
  d : Coeff m
  order : Order n j.succ
  denominator : d 0 = 1
  num_limit : Tendsto A.num U.line (𝓝 n)
  den_limit : Tendsto A.den U.line (𝓝 d)
  state_limit : Tendsto A.state.sample U.filter (𝓝 0)
  exact_at : ∀ᶠ z in U.base, A.num z 0 = 0 ∧ A.den z 0 = 1 ∧ A.num z j.castSucc = 0
theorem Node.depress (hj : 0 < j.val) (ho : Order (shift N.n N.y) j.succ) :
    ∃ (c : RealAt α) (hc : RealExpr U c),
      (∀ᶠ z in U.base, A.head c z ≠ 0) ∧ Nonempty (Depressed (A.centered hc) j) := by
  obtain ⟨h₀,h₁⟩ := order_derivative j hj ho
  obtain ⟨c,hc,ht,he⟩ := candidate A.hn A.hd (A.real.mono fun _ h => h.2) N.num_limit N.den_limit h₀ h₁
    N.regular j (ho.lower _ (by simp)) ho.active
  change RealExpr U c at hc
  let b := poly N.d N.y
  have hb : b ≠ 0 := N.regular
  let s := shift N.n N.y
  let d := shift N.d N.y
  have hA := poly_limit N.num_limit ht
  have hB := poly_limit N.den_limit ht
  have hC := shift_limit N.num_limit ht
  have hD := shift_limit N.den_limit ht
  have hn : ∀ᶠ z in U.base, A.head c z ≠ 0 :=
    (Expr.eval A.hd hc.expr).control.lift_ne (hB.eventually_ne hb)
  refine ⟨c,hc,hn,⟨⟨b⁻¹ • s,b⁻¹ • d,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · exact ⟨fun i hi => mul_eq_zero_of_right _ (ho.lower _ hi),mul_ne_zero (inv_ne_zero hb) ho.active⟩
  · change b⁻¹ * shift N.d N.y 0 = 1
    rw [shift_zero]
    exact inv_mul_cancel₀ hb
  · have h := ((hB.pow 2).inv₀ (pow_ne_zero _ hb)).smul ((hB.smul hC).sub (hA.smul hD))
    have he : (b^2)⁻¹ • (b • s-poly N.n N.y • d) = b⁻¹ • s := by
      rw [h₀,zero_smul,sub_zero,smul_smul,show (b^2)⁻¹*b = b⁻¹ by field_simp]
    rw [← he]
    exact h
  · exact (hB.inv₀ hb).smul hD
  · have ht' : Tendsto (c ∘ project) U.filter (𝓝 N.y) := ht
    have h := N.state_limit.sub ht'
    rw [sub_self] at h
    refine h.congr' (.of_forall fun z => ?_)
    simp only [centered,Coordinate.sample,Function.comp_apply]
    rw [Coordinate.transform_val,div_one]
  filter_upwards [hn,he] with z hn he
  simp only [centered,shiftNum,shiftDen,Pi.smul_apply,smul_eq_mul,cap_zero,mul_zero,shift_zero,he,true_and,and_true]
  exact inv_mul_cancel₀ hn
end Field
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneOrder
section -- module Hilbert16.Interior.SceneLeading
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Scalar
variable {m : ℕ} {a : Coeff m} {i : Fin (m+1)}
theorem shift_origin (a : Coeff m) : shift a 0 = a := by
  funext i
  unfold shift
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h|h
    · simp [Nat.choose_eq_zero_of_lt h]
    simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
  simp
theorem origin (a : Coeff m) : poly a 0 = a 0 := by rw [← shift_zero,shift_origin]
public structure Leading (a : Coeff m) (i : Fin (m+1)) : Prop where
  higher : ∀ k, i < k → a k = 0
  active : a i ≠ 0
namespace Leading
variable (h : Leading a i)
include h
theorem nonzero : a ≠ 0 := fun he => h.active (congrFun he i)
theorem shift_top (y : ℂ) : shift a y i = a i := by
  unfold shift
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hl|hl
    · simp [Nat.choose_eq_zero_of_lt hl]
    simp [h.higher k hl]
  simp
theorem bound (y : ℂ) {l : Fin (m+1)} (ho : Order (shift a y) l) : l ≤ i := by
  by_contra! hl
  exact h.active ((h.shift_top y).symm.trans (ho.lower i hl))
theorem shift_next (y : ℂ) {j : Fin (m+1)} (hj : j.val+1 = i.val) (hz : a j = 0) :
    shift a y j = a i * (i.val:ℂ) * y := by
  unfold shift
  rw [Finset.sum_eq_single i]
  · rw [← hj]
    simp
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hl|hl
    · rcases lt_or_eq_of_le (show k ≤ j by omega) with ht|rfl
      · simp [Nat.choose_eq_zero_of_lt ht]
      simp [hz]
    simp [h.higher k hl]
  simp
theorem drop {j : Fin (m+1)} (hj : j.val+1 = i.val) (hz : a j = 0)
    (ha : ∃ k, k < i ∧ a k ≠ 0) (y : ℂ) {l : Fin (m+1)} (ho : Order (shift a y) l) : l < i := by
  refine lt_of_le_of_ne (h.bound y ho) ?_
  rintro rfl
  have he := ho.lower j (by omega)
  rw [h.shift_next y hj hz] at he
  have hy : y = 0 := (mul_eq_zero.mp he).resolve_left (mul_ne_zero h.active (by exact_mod_cast (show l.val ≠ 0 by omega)))
  rw [hy,shift_origin] at ho
  obtain ⟨k,hk,hn⟩ := ha
  exact hn (ho.lower k hk)
end Leading
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneLeading
section -- module Hilbert16.Interior.SceneLimit
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
variable {X E : Type} {F : Ultrafilter X} [NormedAddCommGroup E] {f : X → E}
theorem bounded_limit [ProperSpace E] {B : ℝ} (hf : ∀ᶠ x in F, ‖f x‖ ≤ B) :
    ∃ a, Tendsto f F (𝓝 a) := by
  have hm : Metric.closedBall 0 B ∈ F.map f := by
    change ∀ᶠ x in F, dist (f x) 0 ≤ B
    simpa only [dist_zero_right] using hf
  obtain ⟨w,_,hw⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
  exact ⟨w,hw⟩
theorem limit_bound {a : E} (hf : Tendsto f F (𝓝 a)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in F, ‖f x‖ ≤ B :=
  ⟨‖a‖+1,by positivity,(hf.norm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le⟩
theorem not_small (hf : ¬ Tendsto f F (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in F, c ≤ ‖f x‖ := by
  rw [Metric.tendsto_nhds] at hf
  simp only [dist_zero_right,not_forall] at hf
  obtain ⟨c,hc,he⟩ := hf
  exact ⟨c,hc,(Ultrafilter.eventually_not.mpr he).mono fun _ h => le_of_not_gt h⟩
theorem reciprocal_limit {K : Type} [NormedField K] [ProperSpace K] {g : X → K}
    (hg : ¬ Tendsto g F (𝓝 0)) :
    (∀ᶠ x in F, g x ≠ 0) ∧ ∃ a, Tendsto (fun x => (g x)⁻¹) F (𝓝 a) := by
  obtain ⟨c,hc,hg⟩ := not_small hg
  refine ⟨hg.mono (fun _ h => norm_pos_iff.mp (hc.trans_le h)),bounded_limit (B := c⁻¹) ?_⟩
  filter_upwards [hg] with x h
  rw [norm_inv]
  gcongr
theorem finite_choice {ι : Type} [Fintype ι] {P : X → ι → Prop}
    (he : ∀ᶠ x in F, ∃ i, P x i) : ∃ i, ∀ᶠ x in F, P x i := by
  by_contra hn
  have hi (i : ι) : ∀ᶠ x in F, ¬ P x i := Ultrafilter.eventually_not.mpr (fun h => hn ⟨i,h⟩)
  obtain ⟨x,⟨i,h⟩,hh⟩ := (he.and (eventually_all.mpr hi)).exists
  exact hh i h
theorem eventually_max {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → X → ℝ) :
    ∃ i, ∀ᶠ x in F, ∀ j, g j x ≤ g i x := by
  refine finite_choice (.of_forall fun x => ?_)
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun j => g j x) Finset.univ_nonempty
  exact ⟨i,fun j => h j (Finset.mem_univ _)⟩
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneLimit
section -- module Hilbert16.Interior.SceneDrift
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene.Field
open Scalar Dulac
variable {α : Type} {U : Generic α} {m : ℕ} (A : Field U m)
  {b : ScalarAt α} (hb : Expr U b) (hr : ∀ᶠ z in U.line, conj (b z) = b z)
  (hn : ∀ᶠ z in U.base, b z ≠ 0)
public def fast : Field U m where
  clock := A.clock
  state := A.state
  gain := A.gain*b
  num z := A.den z + (b z)⁻¹ • A.num z
  den := A.den
  hg := A.hg.mul hb
  hn i := (A.hd i).add (hb.inv.mul (A.hn i))
  hd := A.hd
  real := by
    filter_upwards [A.real,hr] with z h hr
    refine ⟨by simp [h.1,hr],fun i => ?_,h.2.2⟩
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,map_mul,map_inv₀,map_add,hr,h.2.1 i,h.2.2 i]
  active := (A.active.and hn).mono fun _ h => mul_ne_zero h.1 h.2
variable {A} {V : α → Plane → Plane}
theorem drift_fast (h : equation V A.clock A.state (A.withDrift b) A.valid) :
    (A.fast hb hr hn).trueFor V := by
  refine h.restrict ?_
  filter_upwards [hn] with z hn' t ht
  refine ⟨ht,?_⟩
  change poly (A.den z) t ≠ 0 at ht
  simp only [fast,value,withDrift,eval_add,eval_smul,Pi.mul_apply]
  field_simp
include hb hr in
theorem Depressed.fast {j : Fin m} (D : A.Depressed j) (hq : ¬ Tendsto b U.line (𝓝 0))
    (h : equation V A.clock A.state (A.withDrift b) A.valid) :
    ∃ (B : Field U m) (N : Node B), B.trueFor V ∧ poly N.n N.y ≠ 0 := by
  obtain ⟨he,t,ht⟩ := reciprocal_limit hq
  let hn := hb.control.lift_ne he
  let B := A.fast hb hr hn
  let n := D.d + t • D.n
  have h₀ : D.n 0 = 0 := D.order.lower 0 (by simp)
  have hp : poly D.d (↑(0:ℝ)) ≠ 0 := by simp [origin,D.denominator]
  have hy : n 0 = 1 := by simp [n,D.denominator,h₀]
  have ha : n ≠ 0 := by intro h; simp [h] at hy
  let N : Node B := ⟨n,D.d,0,ha,hp,D.den_limit.add (ht.smul D.num_limit),D.den_limit,D.state_limit⟩
  exact ⟨B,N,drift_fast hb hr hn h,by simp [N,origin,hy]⟩
end Hilbert16.Interior.Scene.Field
end
end -- module Hilbert16.Interior.SceneDrift
section -- module Hilbert16.Interior.SceneRadius
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base
variable {α : Type} {U : Generic α} (C : Clock U)
public def Clock.radius (t : Term α) : Radius α :=
  ⟨fun p => ‖t.coefficient p (C.center p)‖,t.weight,fun _ => norm_nonneg _⟩
theorem Clock.radius_eq (t : Term α) :
    ∀ᶠ z in U.base, C.scale (C.radius t) z = ‖C.value t z‖ := by
  filter_upwards [C.positive] with z h
  have ht : 0 < C.τ z := h
  simp [scale,radius,Radius.eval,value,Term.eval,abs_of_pos (Real.rpow_pos_of_pos ht _)]
public structure Scale where
  clock : Clock U
  nearer : clock.nearer C.center
  radius : Radius α
  positive : ∀ᶠ z in U.base, 0 < clock.scale radius z
namespace Scale
variable {C} (S : Scale C)
public def s := S.clock.scale S.radius
public def γ : ℝ := S.radius.weight
public def ratio (z : Line α) := S.clock.offset z/C.offset z
theorem expr : RealExpr U S.s := S.clock.scaled S.radius
theorem expr_ratio : RealExpr U S.ratio := S.clock.expr_offset.div C.expr_offset
theorem active : ∀ᶠ z in U.base, S.s z ≠ 0 := S.positive.mono fun _ h => h.ne'
theorem rate : ∀ᶠ z in U.base, S.clock.offset z*dx S.s z = S.γ*S.s z := S.clock.rate S.radius
theorem ratio_ne : ∀ᶠ z in U.base, S.ratio z ≠ 0 :=
  (S.clock.valid.and C.valid).mono fun _ h => div_ne_zero h.1 h.2
theorem ratio_limit : ∃ l, Tendsto S.ratio U.line (𝓝 l) := by
  refine bounded_limit (B := 1) ?_
  filter_upwards [S.nearer.filter_mono U.line_le,C.valid.filter_mono U.line_le] with z h hn
  rw [ratio,Real.norm_eq_abs,abs_div,div_le_one (abs_pos.mpr hn)]
  exact h
theorem prepare (C : Clock U) {q : RealAt α} (hq : RealExpr U q)
    (ha : ∀ᶠ z in U.line, 0 < q z) :
    ∃ (S : Scale C) (v : ℝ), 0 < v ∧ Tendsto (fun z => q z/S.s z) U.line (𝓝 v) := by
  obtain ⟨T,ht,⟨D⟩⟩ := Scheme.raw (fun _ : Unit => hq.expr.control) C.center
  let r := T.radius (D.output ())
  have he : ∀ᶠ z in U.line, q z = T.scale r z * ‖D.shape (D.args z) ()‖ := by
    filter_upwards [ha,D.formula.filter_mono U.line_le,(T.radius_eq (D.output ())).filter_mono U.line_le]
      with z h hf hr
    have hq' := congrArg norm (hf ())
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,← hr] at hq'
    exact hq'
  have hn : ∀ᶠ z in U.line, T.scale r z ≠ 0 := (ha.and he).mono fun _ h =>
    left_ne_zero_of_mul (h.2 ▸ h.1.ne')
  have hp : ∀ᶠ z in U.base, 0 < T.scale r z := by
    filter_upwards [(T.scaled r).lift_ne hn,T.radius_eq (D.output ())] with z hn' hr
    exact lt_of_le_of_ne (hr.symm ▸ norm_nonneg _) hn'.symm
  refine ⟨⟨T,ht,r,hp⟩,_,norm_pos_iff.mpr (D.margin ()),(D.unit_limit ()).norm.congr' ?_⟩
  exact (he.and hn).mono fun _ h => (eq_div_iff h.2).mpr ((mul_comm ..).trans h.1.symm)
theorem small {q : RealAt α} {v : ℝ} (hq : Tendsto q U.line (𝓝 0)) (hv : 0 < v)
    (hr : Tendsto (fun z => q z/S.s z) U.line (𝓝 v)) : Tendsto S.s U.line (𝓝 0) := by
  have h := hq.div hr hv.ne'
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [hr.eventually_ne hv.ne'] with z he
  have hq' : q z ≠ 0 := fun hh => he (by rw [hh,zero_div])
  exact div_div_cancel₀ hq'
end Scale
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneRadius
section -- module Hilbert16.Interior.SceneWeights
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
variable {α ι : Type} {U : Generic α} [Fintype ι] [Nonempty ι]
  (C : Clock U) (f : ι → ScalarAt α) (w : ι → ℕ)
public structure Balance where
  scale : Scale C
  small : Tendsto scale.s U.line (𝓝 0)
  coeff : ι → ℂ
  limit : ∀ k, Tendsto (fun z => f k z / (scale.s z:ℂ)^(w k)) U.line (𝓝 (coeff k))
  active : ∃ k, coeff k ≠ 0
theorem balance (hw : ∀ k, 0 < w k) (hf : ∀ k, Expr U (f k))
    (ht : ∀ k, Tendsto (f k) U.line (𝓝 0)) :
    (∀ᶠ z in U.line, ∀ k, f k z = 0) ∨ Nonempty (Balance C f w) := by
  classical
  let q := fun k z => ‖f k z‖ ^ (w k : ℝ)⁻¹
  have hn (k z) : 0 ≤ q k z := Real.rpow_nonneg (norm_nonneg _) _
  have he (k z) : q k z ^ w k = ‖f k z‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) (hw k).ne'
  obtain ⟨i,hi⟩ := eventually_max (F := U.line) q
  by_cases hp : ∀ᶠ z in U.line, 0 < q i z
  swap
  · left
    filter_upwards [hi,Ultrafilter.eventually_not.mpr hp] with z hi h k
    have hh := le_antisymm ((hi k).trans (le_of_not_gt h)) (hn k z)
    exact norm_eq_zero.mp (by rw [← he,hh,zero_pow (hw k).ne'])
  right
  have hq : RealExpr U (q i) := by
    simpa only [RealExpr,q,Base.power,Rat.cast_inv,Rat.cast_natCast] using (hf i).absPower (w i:ℚ)⁻¹
  have hq' : Tendsto (q i) U.line (𝓝 0) := by
    have ha := (ht i).norm
    rw [norm_zero] at ha
    exact ha.rpow_const_nhds_zero (inv_pos.mpr (by exact_mod_cast hw i))
  obtain ⟨S,v,hv,hs⟩ := Scale.prepare C hq hp
  let u := fun k z => f k z/(q i z:ℂ)^w k
  have hu (k) : ∃ l, Tendsto (u k) U.line (𝓝 l) := by
    refine bounded_limit (B := 1) ?_
    filter_upwards [hi,hp] with z hi hp
    simp only [u,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      div_le_one (pow_pos hp _),← he]
    exact pow_le_pow_left₀ (hn k z) (hi k) _
  choose l hl using hu
  have hm : ‖l i‖ = 1 := by
    refine tendsto_nhds_unique (hl i).norm (tendsto_const_nhds.congr' ?_)
    filter_upwards [hp] with z hp
    simp only [u,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      ← he,div_self (pow_ne_zero _ hp.ne')]
  refine ⟨⟨S,S.small hq' hv hs,fun k => l k*(v:ℂ)^w k,?_,
    i,mul_ne_zero (norm_ne_zero_iff.mp (by rw [hm]; exact one_ne_zero)) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hv.ne'))⟩⟩
  intro k
  refine ((hl k).mul ((Complex.continuous_ofReal.continuousAt.tendsto.comp hs).pow (w k))).congr' ?_
  filter_upwards [hp] with z hp
  simp only [u,Function.comp_apply,Complex.ofReal_div,div_pow]
  exact div_mul_div_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne'))
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneWeights
section -- module Hilbert16.Interior.SceneInner
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Field
open Scalar
variable {α : Type} {U : Generic α} {m : ℕ} (A : Field U m) (b : ScalarAt α) (j : Fin m)
public abbrev Lower := {k : Fin (m+1) // k < j.succ}
public def start : Lower j := ⟨0,by simp⟩
public def before : Lower j := ⟨j.castSucc,by simp⟩
public instance : Nonempty (Lower j) := ⟨start j⟩
public def gap (k : Lower j) := j.val+1-k.val.val
theorem gap_pos (k : Lower j) : 0 < gap j k := Nat.sub_pos_of_lt k.property
public def low (k : Lower j) := if k.val = 0 then b else fun z => A.num z k.val
public def negligible := ∀ k : Lower j, Tendsto
  (fun x => A.low b j k (project x) / (A.state.sample x:ℂ)^gap j k) U.filter (𝓝 0)
public structure Inner extends Scene.Balance A.clock (A.low b j) (gap j) where
  position : ℝ
  state_limit : Tendsto (fun x => A.state.sample x/scale.s (project x)) U.filter (𝓝 position)
variable {A b j} (D : A.Depressed j)
include D in
theorem Depressed.locate (hb : Expr U b) (ht : Tendsto b U.line (𝓝 0)) :
    A.negligible b j ∨ Nonempty (A.Inner b j) := by
  have hx (k : Lower j) : Expr U (A.low b j k) := by
    unfold low
    split
    · exact hb
    exact A.hn k.val
  have hy (k : Lower j) : Tendsto (A.low b j k) U.line (𝓝 0) := by
    unfold low
    split
    · exact ht
    rw [← D.order.lower k.val k.property]
    exact tendsto_pi_nhds.mp D.num_limit k.val
  rcases balance A.clock _ _ (gap_pos j) hx hy with h|hh
  · left
    intro k
    have hv : ∀ᶠ x in U.filter, ∀ k, A.low b j k (project x) = 0 := h
    exact tendsto_const_nhds.congr' (hv.mono fun _ h => by simp only [h k,zero_div])
  obtain ⟨S⟩ := hh
  let r := fun x => S.scale.s (project x)/A.state.sample x
  by_cases hr : Tendsto r U.filter (𝓝 0)
  · left
    intro k
    have hh : Tendsto (fun x => A.low b j k (project x)/(S.scale.s (project x):ℂ)^gap j k)
        U.filter (𝓝 (S.coeff k)) := S.limit k
    have hl := hh.mul ((Complex.continuous_ofReal.continuousAt.tendsto.comp hr).pow (gap j k))
    rw [Complex.ofReal_zero,zero_pow (gap_pos j k).ne',mul_zero] at hl
    refine hl.congr' ?_
    filter_upwards [show ∀ᶠ x in U.filter, S.scale.s (project x) ≠ 0 from S.scale.active.filter_mono U.line_le]
      with x hn
    simp only [Function.comp_apply,r,Complex.ofReal_div,div_pow]
    exact div_mul_div_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hn))
  obtain ⟨_,t,ht⟩ := reciprocal_limit hr
  exact .inr ⟨⟨S,t,by simpa only [r,inv_div] using ht⟩⟩
end Hilbert16.Interior.Scene.Field
end
end -- module Hilbert16.Interior.SceneInner
section -- module Hilbert16.Interior.SceneChild
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene.Field
open Scalar Dulac
variable {α : Type} {U : Generic α} {m : ℕ} (A : Field U m)
  {b : ScalarAt α} (hb : Expr U b) (hr : ∀ᶠ z in U.line, conj (b z) = b z)
public def linear (γ : ℝ) (z : Line α) (t : ℝ) := A.value z t - (γ:ℂ)*t
namespace Inner
variable {A} {j : Fin m} (S : A.Inner b j)
public def gain (z : Line α) := (S.scale.ratio z:ℂ)*A.gain z*(S.scale.s z:ℂ)^j.val
public def den (z : Line α) := dilate (A.den z) (S.scale.s z)
public def num (z : Line α) := (b z/(S.scale.s z:ℂ)^(j.val+1)) • S.den z +
  ((S.scale.s z:ℂ)^(j.val+1))⁻¹ • dilate (A.num z) (S.scale.s z)
theorem expr_den (i) : Expr U (fun z => S.den z i) :=
  (A.hd i).mul (S.scale.expr.expr.pow i.val)
public def field : Field U m where
  clock := S.scale.clock
  state := A.state.transform (RealExpr.const U 0) S.scale.expr S.scale.active
  gain := S.gain
  num := S.num
  den := S.den
  hg := (S.scale.expr_ratio.expr.mul A.hg).mul (S.scale.expr.expr.pow j.val)
  hn i := ((hb.div (S.scale.expr.expr.pow _)).mul (S.expr_den i)).add
    ((S.scale.expr.expr.pow _).inv.mul ((A.hn i).mul (S.scale.expr.expr.pow _)))
  hd := S.expr_den
  real := by
    filter_upwards [A.real,hr] with z h hr
    have hd : RealVector (S.den z) := fun i => by simp [den,dilate,h.2.2 i]
    refine ⟨by simp [gain,h.1],fun i => ?_,hd⟩
    simp [num,dilate,hr,h.2.1 i,hd i]
  active := by
    filter_upwards [S.scale.active,S.scale.ratio_ne,A.active] with z hs hr ha
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) ha)
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs))
theorem rescale {V : α → Plane → Plane} (h : equation V A.clock A.state (A.withDrift b) A.valid) :
    let B := S.field hb hr
    equation V B.clock B.state (B.linear S.scale.γ) B.valid := by
  refine equation.transform h _ (RealExpr.const U 0) S.scale.expr S.scale.active ?_
  filter_upwards [S.scale.rate,S.scale.active] with z hd hs t ht
  have he : poly (S.den z) t = poly (A.den z) (↑(S.scale.s z*t)) := by rw [den,poly_dilate,Complex.ofReal_mul]
  change poly (S.den z) t ≠ 0 at ht
  rw [he] at ht
  have hv : S.scale.clock.offset z*(dx (fun _ => 0) z+dx S.scale.s z*t)/S.scale.s z = S.scale.γ*t := by
    rw [show dx (fun _ => 0) z = 0 by simp [dx],zero_add,← mul_assoc,hd]
    field_simp
  simp only [zero_add]
  refine ⟨ht,?_⟩
  change S.gain z*poly (S.num z) t/poly (S.den z) t - (S.scale.γ:ℂ)*t =
    (↑(S.scale.ratio z/S.scale.s z):ℂ)*A.withDrift b z (S.scale.s z*t) -
      ↑(S.scale.clock.offset z*(dx (fun _ => 0) z+dx S.scale.s z*t)/S.scale.s z)
  rw [hv,Complex.ofReal_mul,sub_left_inj,gain,num,eval_add,eval_smul,eval_smul,poly_dilate,
    ← Complex.ofReal_mul,he,Complex.ofReal_div,withDrift,value,pow_succ]
  have hn := Complex.ofReal_ne_zero.mpr hs
  field_simp
theorem small_gain (hj : 0 < j.val) {l : ℂ} (h : Tendsto A.gain U.line (𝓝 l)) :
    Tendsto S.gain U.line (𝓝 0) := by
  obtain ⟨r,hr⟩ := S.scale.ratio_limit
  have hv := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul h).mul
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp S.small).pow j.val)
  rw [Complex.ofReal_zero,zero_pow hj.ne',mul_zero] at hv
  exact hv
end Inner
end Hilbert16.Interior.Scene.Field
end
end -- module Hilbert16.Interior.SceneChild
section -- module Hilbert16.Interior.SceneBoost
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Dulac
variable {α : Type} {U : Generic α} {m : ℕ} {a : Line α → Coeff m}
theorem Expr.append (ha : ∀ i, Expr U (fun z => a z i)) (k) : Expr U (fun z => Scalar.append (a z) k) := by
  induction k using Fin.lastCases with
  | last => simpa [Scalar.append] using Expr.const U 0
  | cast i => simpa [Scalar.append] using ha i
theorem Expr.raise (ha : ∀ i, Expr U (fun z => a z i)) (k) : Expr U (fun z => Scalar.raise (a z) k) := by
  induction k using Fin.cases with
  | zero => simpa [Scalar.raise] using Expr.const U 0
  | succ i => simpa [Scalar.raise] using ha i
theorem RealVector.append {a : Coeff m} (ha : RealVector a) : RealVector (Scalar.append a) := by
  intro i
  induction i using Fin.lastCases with
  | last => simp [Scalar.append]
  | cast i => simpa [Scalar.append] using ha i
theorem RealVector.raise {a : Coeff m} (ha : RealVector a) : RealVector (Scalar.raise a) := by
  intro i
  induction i using Fin.cases with
  | zero => simp [Scalar.raise]
  | succ i => simpa [Scalar.raise] using ha i
theorem continuous_append (m : ℕ) : Continuous (@append m) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.lastCases with
  | last => simp only [append,Fin.snoc_last]; exact continuous_const
  | cast i => simp only [append,Fin.snoc_castSucc]; exact continuous_apply i
theorem continuous_raise (m : ℕ) : Continuous (@raise m) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.cases with
  | zero => simp only [raise,Fin.cons_zero]; exact continuous_const
  | succ i => simp only [raise,Fin.cons_succ]; exact continuous_apply i
public structure Gain (U : Generic α) where
  cost : ScalarAt α
  expr : Expr U cost
  real : ∀ᶠ z in U.line, conj (cost z) = cost z
  active : ∀ᶠ z in U.base, cost z ≠ 0
public def Gain.one (U : Generic α) : Gain U :=
  ⟨fun _ => 1,Expr.const U 1,.of_forall fun _ => map_one _,.of_forall fun _ => one_ne_zero⟩
namespace Field
variable (A : Field U m) (G : Gain U) (γ : ℝ)
public def cost : Gain U := ⟨A.gain,A.hg,A.real.mono fun _ h => h.1,A.active⟩
public def boost : Field U (m+1) where
  clock := A.clock
  state := A.state
  gain := G.cost
  den z := append (A.den z)
  num z := boosted (A.num z) (A.den z) (A.gain z/G.cost z) (γ/G.cost z)
  hg := G.expr
  hd := Expr.append A.hd
  hn i := ((A.hg.div G.expr).mul (Expr.append A.hn i)).sub
    (((Expr.const U γ).div G.expr).mul (Expr.raise A.hd i))
  real := by
    filter_upwards [G.real,A.real] with z hg h
    refine ⟨hg,fun i => ?_,h.2.2.append⟩
    simp [boosted,hg,h.1,h.2.1.append i,h.2.2.raise i]
  active := G.active
theorem linear_boost {V : α → Plane → Plane} (h : equation V A.clock A.state (A.linear γ) A.valid) :
    (A.boost G γ).trueFor V := by
  refine h.restrict ?_
  filter_upwards [G.active] with z hn t ht
  change poly (append (A.den z)) t ≠ 0 at ht
  rw [eval_append] at ht
  refine ⟨ht,?_⟩
  simp only [linear,value,boost,boosted_eval,eval_append]
  field_simp
variable {A}
public def Node.boost (N : Node A) {a b : ℂ}
    (ha : Tendsto (fun z => A.gain z/G.cost z) U.line (𝓝 a))
    (hb : Tendsto (fun z => (γ:ℂ)/G.cost z) U.line (𝓝 b))
    (hn : boosted N.n N.d a b ≠ 0) : Node (A.boost G γ) where
  n := boosted N.n N.d a b
  d := append N.d
  y := N.y
  nonzero := hn
  regular := by rw [eval_append]; exact N.regular
  num_limit := (ha.smul ((continuous_append m).continuousAt.tendsto.comp N.num_limit)).sub
    (hb.smul ((continuous_raise m).continuousAt.tendsto.comp N.den_limit))
  den_limit := (continuous_append m).continuousAt.tendsto.comp N.den_limit
  state_limit := N.state_limit
end Field
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneBoost
section -- module Hilbert16.Interior.SceneReduced
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar
variable {m : ℕ}
public def ones (m : ℕ) : Coeff m := fun k => if k = 0 then 1 else 0
@[simp] theorem poly_ones (y : ℂ) : poly (ones m) y = 1 := by simp [poly,ones,ite_mul]
theorem dilate_origin {d : Coeff m} (hd : d 0 = 1) : dilate d 0 = ones m := by
  funext k
  by_cases h : k = 0
  · simp [dilate,ones,h,hd]
  simp [dilate,ones,h,zero_pow (show k.val ≠ 0 by simpa using h)]
public structure Reduced (a : Coeff m) (j : Fin m) : Prop extends Leading a j.succ where
  penultimate : a j.castSucc = 0
  lower : ∃ k, k < j.succ ∧ a k ≠ 0
namespace Field.Inner
variable {α : Type} {U : Generic α} {A : Field U m} {b : ScalarAt α} {j : Fin m}
  (S : A.Inner b j) (D : A.Depressed j)
include D in
theorem den_limit : Tendsto S.den U.line (𝓝 (ones m)) := by
  rw [← dilate_origin D.denominator]
  have h : Continuous (fun w : Coeff m × ℂ => dilate w.1 w.2) := by unfold dilate; fun_prop
  exact h.continuousAt.tendsto.comp (D.den_limit.prodMk_nhds (Complex.continuous_ofReal.continuousAt.tendsto.comp S.small))
public def target (k : Fin (m+1)) := if h : k < j.succ then S.coeff ⟨k,h⟩ else if k = j.succ then D.n k else 0
theorem target_lower (k : Lower j) : S.target D k.val = S.coeff k := by simp [target,k.property]
theorem reduced (hj : 0 < j.val) : Reduced (S.target D) j := by
  refine ⟨⟨fun k h => by simp [target,h.not_gt,h.ne'],by simpa [target] using D.order.active⟩,?_,?_⟩
  · have h := S.limit (before j)
    have hl : j.castSucc ≠ 0 := fun he => hj.ne' (congrArg Fin.val he)
    rw [show j.castSucc = (before j).val from rfl,S.target_lower D]
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [D.exact_at.filter_mono U.line_le] with z he
    simp only [low,before,hl,↓reduceIte,he.2.2,zero_div]
  obtain ⟨k,hk⟩ := S.active
  exact ⟨k.val,k.property,by rw [S.target_lower D]; exact hk⟩
theorem origin_limit : Tendsto (fun z => b z/(S.scale.s z:ℂ)^(j.val+1)) U.line (𝓝 (S.coeff (start j))) := by
  simpa only [low,start,gap,↓reduceIte,Fin.val_zero,Nat.sub_zero] using S.limit (start j)
theorem term_limit {k : Fin (m+1)} (hk : k ≠ 0) :
    Tendsto (fun z => ((S.scale.s z:ℂ)^(j.val+1))⁻¹ * dilate (A.num z) (S.scale.s z) k)
      U.line (𝓝 (S.target D k)) := by
  have hn := S.scale.active.filter_mono U.line_le
  by_cases h : k < j.succ
  · rw [target,dif_pos h]
    refine (S.limit ⟨k,h⟩).congr' ?_
    filter_upwards [hn] with z hn
    have hn' := Complex.ofReal_ne_zero.mpr hn
    simp only [low,if_neg hk,gap,dilate]
    rw [pow_sub₀ _ hn' (show k.val ≤ j.val+1 from h.le)]
    field_simp
  have he := (tendsto_pi_nhds.mp D.num_limit k).mul
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp S.small).pow (k.val-(j.val+1)))
  have hl : D.n k * (↑(0:ℝ):ℂ)^(k.val-(j.val+1)) = S.target D k := by
    rcases eq_or_lt_of_le (le_of_not_gt h) with rfl|hl
    · simp [target]
    simp [target,hl.not_gt,hl.ne',zero_pow (show k.val-(j.val+1) ≠ 0 from Nat.sub_ne_zero_of_lt hl)]
  rw [hl] at he
  refine he.congr' ?_
  filter_upwards [hn] with z hn
  have hn' := Complex.ofReal_ne_zero.mpr hn
  simp only [Function.comp_apply,dilate,pow_sub₀ _ hn' (show j.val+1 ≤ k.val from le_of_not_gt h)]
  ring
theorem num_limit : Tendsto S.num U.line (𝓝 (S.target D)) := by
  refine tendsto_pi_nhds.mpr fun k => ?_
  by_cases hk : k = 0
  · subst k
    rw [show (0 : Fin (m+1)) = (start j).val from rfl,S.target_lower D]
    refine S.origin_limit.congr' ?_
    filter_upwards [D.exact_at.filter_mono U.line_le] with z h
    simp [start,num,den,dilate,h.1,h.2.1]
  have he := (S.origin_limit.mul (tendsto_pi_nhds.mp (S.den_limit D) k)).add (S.term_limit D hk)
  simp only [ones,if_neg hk,mul_zero,zero_add] at he
  exact he
include D in
theorem node (hj : 0 < j.val) (hb : Expr U b) (hr : ∀ᶠ z in U.line, conj (b z) = b z) :
    ∃ N : Node (S.field hb hr), Reduced N.n j ∧ N.d = ones m := by
  have hl := S.reduced D hj
  refine ⟨⟨S.target D,ones m,S.position,hl.toLeading.nonzero,by simp,S.num_limit D,S.den_limit D,?_⟩,hl,rfl⟩
  refine S.state_limit.congr' (.of_forall fun z => ?_)
  simp only [field,Coordinate.sample,Coordinate.transform_val,sub_zero]
end Field.Inner
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneReduced
section -- module Hilbert16.Interior.SceneDegrees
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Scalar
variable {m : ℕ} {a : Coeff m} {i : Fin (m+1)}
theorem raise_one (k : Fin (m+1+1)) : raise (ones m) k = if k.val = 1 then 1 else 0 := by
  induction k using Fin.cases with
  | zero => simp [raise]
  | succ i => simp [raise,ones]
theorem Leading.append (h : Leading a i) : Leading (Scalar.append a) i.castSucc := by
  refine ⟨fun k => ?_,by simpa [Scalar.append] using h.active⟩
  induction k using Fin.lastCases with
  | last => simp [Scalar.append]
  | cast k => intro hk; simpa [Scalar.append] using h.higher k hk
theorem Leading.correct (h : Leading a i) (hi : 1 < i.val) (g : ℂ) :
    Leading (boosted a (ones m) 1 g) i.castSucc := by
  have he (k : Fin (m+1+1)) (hk : i.castSucc ≤ k) :
      boosted a (ones m) 1 g k = Scalar.append a k := by
    have hn : k.val ≠ 1 := (hi.trans_le hk).ne'
    simp [boosted,raise_one,hn]
  exact ⟨fun k hk => (he k hk.le).trans (h.append.higher k hk),by rw [he _ le_rfl]; exact h.append.active⟩
theorem Reduced.append_drop {j : Fin m} (h : Reduced a j) (y : ℂ) {k : Fin (m+1+1)}
    (ho : Order (shift (boosted a (ones m) 1 0) y) k) : k.val < j.val+1 := by
  simp only [boosted,one_smul,zero_smul,sub_zero] at ho
  refine h.toLeading.append.drop (j := j.castSucc.castSucc) rfl (by simpa [append] using h.penultimate) ?_ y ho
  obtain ⟨l,hl,hn⟩ := h.lower
  exact ⟨l.castSucc,hl,by simpa [append] using hn⟩
theorem small_boost {g : ℂ} (hg : g ≠ 0) (a : Coeff m) :
    Leading (boosted a (ones m) 0 g) (Fin.succ 0) := by
  refine ⟨fun k hk => ?_,by simpa [boosted,raise_one] using hg⟩
  have hn : k.val ≠ 1 := (show 1 < k.val from hk).ne'
  simp [boosted,raise_one,hn]
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneDegrees
section -- module Hilbert16.Interior.SceneNext
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Field
open Scalar Dulac
variable {α : Type} {U : Generic α} {m : ℕ} {A : Field U m}
  {V : α → Plane → Plane} {γ : ℝ} {j : Fin m}
public def bounded (A : Field U m) := ∃ l, Tendsto A.gain U.line (𝓝 l)
theorem Node.next (N : Node A) (hj : 0 < j.val) (hn : Reduced N.n j) (hd : N.d = ones m)
    (he : equation V A.clock A.state (A.linear γ) A.valid) :
    ∃ (n : ℕ) (B : Field U n) (L : Node B) (i : Fin (n+1)),
      B.trueFor V ∧ Order (shift L.n L.y) i ∧
        (i.val < j.val+1 ∨ i.val = j.val+1 ∧ B.bounded ∧ ¬ Tendsto A.gain U.line (𝓝 0)) := by
  by_cases hz : γ = 0
  · obtain ⟨i,hi⟩ := exists_order (shift_nonzero N.nonzero N.y)
    have hh := hn.toLeading.drop (j := j.castSucc) rfl hn.penultimate hn.lower _ hi
    refine ⟨m,A,N,i,he.restrict ?_,hi,.inl hh⟩
    exact .of_forall fun z t ht => ⟨ht,by simp [linear,hz]⟩
  have hc := Complex.ofReal_ne_zero.mpr hz
  by_cases ha : Tendsto A.gain U.line (𝓝 0)
  · let G := Gain.one U
    have h₁ : Tendsto (fun z => A.gain z/G.cost z) U.line (𝓝 0) := by simpa [G,Gain.one] using ha
    have h₂ : Tendsto (fun z => (γ:ℂ)/G.cost z) U.line (𝓝 (γ:ℂ)) := by simp [G,Gain.one]
    have hl : Leading (boosted N.n N.d 0 γ) (Fin.succ 0) := by rw [hd]; exact small_boost hc _
    let L := N.boost G γ h₁ h₂ hl.nonzero
    obtain ⟨i,hi⟩ := exists_order (shift_nonzero L.nonzero L.y)
    have ho : i.val ≤ 1 := hl.bound _ hi
    exact ⟨m+1,A.boost G γ,L,i,A.linear_boost G γ he,hi,.inl (by omega)⟩
  obtain ⟨_,l,ht⟩ := reciprocal_limit ha
  let G := A.cost
  have h₁ : Tendsto (fun z => A.gain z/G.cost z) U.line (𝓝 1) :=
    tendsto_const_nhds.congr' ((A.active.filter_mono U.line_le).mono fun _ h => (div_self h).symm)
  have h₂ : Tendsto (fun z => (γ:ℂ)/G.cost z) U.line (𝓝 ((γ:ℂ)*l)) := by
    simpa only [G,cost,div_eq_mul_inv] using ht.const_mul (γ:ℂ)
  have hl : Leading (boosted N.n N.d 1 ((γ:ℂ)*l)) j.succ.castSucc := by
    rw [hd]
    exact hn.toLeading.correct (Nat.succ_lt_succ hj) _
  let L := N.boost G γ h₁ h₂ hl.nonzero
  obtain ⟨i,hi⟩ := exists_order (shift_nonzero L.nonzero L.y)
  refine ⟨m+1,A.boost G γ,L,i,A.linear_boost G γ he,hi,?_⟩
  rcases lt_or_eq_of_le (show i.val ≤ j.val+1 from hl.bound _ hi) with hi'|hi'
  · exact .inl hi'
  have hm : l ≠ 0 := by
    intro he'
    change Order (shift (boosted N.n N.d 1 ((γ:ℂ)*l)) N.y) i at hi
    rw [hd,he',mul_zero] at hi
    exact (hn.append_drop _ hi).ne hi'
  have hv : Tendsto A.gain U.line (𝓝 l⁻¹) := by simpa only [inv_inv] using ht.inv₀ hm
  exact .inr ⟨hi',⟨_,hv⟩,ha⟩
end Hilbert16.Interior.Scene.Field
end
end -- module Hilbert16.Interior.SceneNext
section -- module Hilbert16.Interior.SceneResolve
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Dulac
variable {α : Type} (U : Generic α) (V : α → Plane → Plane)
public structure Regular where
  m : ℕ
  A : Field U m
  node : A.Node
  motion : A.trueFor V
  simple : poly node.n node.y ≠ 0 ∨ deriv (poly node.n) node.y ≠ 0
public structure Annular where
  m : ℕ
  A : Field U m
  b : ScalarAt α
  hb : Expr U b
  real : ∀ᶠ z in U.line, conj (b z) = b z
  j : Fin m
  positive : 0 < j.val
  data : A.Depressed j
  small : A.negligible b j
  motion : equation V A.clock A.state (A.withDrift b) A.valid
public def resolved := Nonempty (Regular U V) ∨ Nonempty (Annular U V)
namespace Field
variable {U V} {m : ℕ} {A : Field U m} (N : Node A)
public def weight (A : Field U m) (i : Fin (m+1)) : ℕ := by
  classical
  exact 2*i.val + if A.bounded then 0 else 1
theorem Node.step {i : Fin (m+1)} (ho : Order (shift N.n N.y) i) (ht : A.trueFor V) :
    resolved U V ∨ ∃ (n : ℕ) (B : Field U n) (L : Node B) (k : Fin (n+1)), B.trueFor V ∧
      Order (shift L.n L.y) k ∧ B.weight k < A.weight i := by
  classical
  rcases Fin.eq_zero_or_eq_succ i with rfl|⟨j,rfl⟩
  · exact .inl (.inl ⟨⟨m,A,N,ht,.inl (by simpa only [shift_zero] using ho.active)⟩⟩)
  by_cases hj : 0 < j.val
  swap
  · have h₀ : j.castSucc = 0 := Fin.ext (Nat.eq_zero_of_not_pos hj)
    have hd := (shift_rate N.n j (↑N.y:ℂ)).deriv
    simp only [h₀,shift_zero] at hd
    have he : deriv (poly N.n) N.y ≠ 0 := by
      rw [hd]
      exact mul_ne_zero (by simp [Nat.eq_zero_of_not_pos hj]) ho.active
    exact .inl (.inl ⟨⟨m,A,N,ht,.inr he⟩⟩)
  obtain ⟨c,hc,hh,⟨D⟩⟩ := N.depress hj ho
  let B := A.centered hc
  let b := A.drift c
  have hb := A.expr_drift hc
  have hr := A.real_drift (c := c)
  have he := A.centering hc ht hh
  by_cases hp : Tendsto b U.line (𝓝 0)
  swap
  · obtain ⟨K,L,hK,hl⟩ := D.fast hb hr hp he
    exact .inl (.inl ⟨⟨m,K,L,hK,.inl hl⟩⟩)
  rcases D.locate hb hp with ht'|hh'
  · exact .inl (.inr ⟨⟨m,B,b,hb,hr,j,hj,D,ht',he⟩⟩)
  obtain ⟨S⟩ := hh'
  obtain ⟨L,hn,hd⟩ := S.node D hj hb hr
  obtain ⟨l,K,M,k,hk,hm,hl⟩ := L.next hj hn hd (S.rescale hb hr he)
  refine .inr ⟨l,K,M,k,hk,hm,?_⟩
  rcases hl with hl|⟨hl,hb',hg⟩
  · simp only [weight,Fin.val_succ]
    split_ifs <;> omega
  have ha : ¬ A.bounded := by
    rintro ⟨r,hr⟩
    exact hg (S.small_gain hj hr)
  simp [weight,hb',ha,hl]
include N in
theorem Node.resolve (ht : A.trueFor V) : resolved U V := by
  have H (d : ℕ) : ∀ (m : ℕ) (A : Field U m) (N : Node A) (i : Fin (m+1)),
      A.weight i = d → Order (shift N.n N.y) i → A.trueFor V → resolved U V := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro m A N i hi ho ht
      rcases N.step ho ht with hh|⟨k,B,L,j,hb,ho,hm⟩
      · exact hh
      exact ih _ (hm.trans_eq hi) k B L j rfl ho hb
  obtain ⟨i,hi⟩ := exists_order (shift_nonzero N.nonzero N.y)
  exact H _ _ A N i rfl hi ht
end Field
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneResolve
section -- module Hilbert16.Interior.SceneDominant
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Scalar
variable {X : Type} {F : Ultrafilter X} {m : ℕ}
theorem norm_limit {E : Type} [NormedAddCommGroup E] [ProperSpace E] {f : X → E}
    {l : ℝ} (h : Tendsto (fun x => ‖f x‖) F (𝓝 l)) :
    ∃ a, ‖a‖ = l ∧ Tendsto f F (𝓝 a) := by
  obtain ⟨a,ha⟩ := bounded_limit ((h.eventually_lt_const (lt_add_one l)).mono fun _ h => h.le)
  exact ⟨a,tendsto_nhds_unique ha.norm h,ha⟩
theorem normal_limit {a : X → Coeff m} (ha : ∀ᶠ x in F, a x ≠ 0) :
    ∃ (i : Fin (m+1)) (n : Coeff m), (∀ᶠ x in F, a x i ≠ 0) ∧ n i = 1 ∧
      Tendsto (fun x => (a x i)⁻¹ • a x) F (𝓝 n) := by
  obtain ⟨i,hi⟩ := eventually_max (F := F) (fun i x => ‖a x i‖)
  have hp : ∀ᶠ x in F, a x i ≠ 0 := by
    filter_upwards [hi,ha] with x hi hx he
    exact hx (funext fun k => norm_le_zero_iff.mp (by simpa [he] using hi k))
  have hb : ∀ᶠ x in F, ‖(a x i)⁻¹ • a x‖ ≤ 1 := by
    filter_upwards [hi,hp] with x hi hx
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
    simp only [Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul,norm_div,div_le_one (norm_pos_iff.mpr hx),hi]
  obtain ⟨n,hn⟩ := bounded_limit hb
  refine ⟨i,n,hp,?_,hn⟩
  exact tendsto_nhds_unique (tendsto_pi_nhds.mp hn i) (tendsto_const_nhds.congr'
    (hp.mono fun x h => (inv_mul_cancel₀ h).symm))
variable {α : Type} {U : Generic α} (D : Coordinate U) (a : Line α → Coeff m)
public def terms (x : Point α) := dilate (a (project x)) (D.sample x)
public def Dominant (i : Fin (m+1)) := (∀ᶠ z in U.base, a z i ≠ 0) ∧
  ∀ k, k ≠ i → Tendsto (fun x => terms D a x k/terms D a x i) U.filter (𝓝 0)
public def Comparable (C : Clock U) := ∃ (S : Scale C) (l : ℝ), l ≠ 0 ∧
  Tendsto (fun x => D.sample x/S.s (project x)) U.filter (𝓝 l)
variable {D a}
theorem compare_of_tie (C : Clock U) (ha : ∀ i, Expr U (fun z => a z i))
    {k i : Fin (m+1)} (hi : k < i) {r : ℂ} (hr : r ≠ 0)
    (ht : Tendsto (fun x => terms D a x i/terms D a x k) U.filter (𝓝 r)) :
    Comparable D C := by
  let p := i.val-k.val
  have hp : p ≠ 0 := Nat.sub_ne_zero_of_lt hi
  let q := fun z => ‖a z k/a z i‖ ^ (p:ℝ)⁻¹
  have hq : RealExpr U q := by
    simpa only [RealExpr,q,Base.power,Pi.div_apply,Rat.cast_inv,Rat.cast_natCast] using
      ((ha k).div (ha i)).absPower (p:ℚ)⁻¹
  have hm : ∀ᶠ z in U.line, a z k ≠ 0 ∧ a z i ≠ 0 := by
    change ∀ᶠ x in U.filter, a (project x) k ≠ 0 ∧ a (project x) i ≠ 0
    filter_upwards [ht.eventually_ne hr] with x h
    constructor <;> intro he <;> simp [terms,dilate,he] at h
  have hn : ∀ᶠ z in U.line, 0 < q z :=
    hm.mono fun _ h => Real.rpow_pos_of_pos (norm_pos_iff.mpr (div_ne_zero h.1 h.2)) _
  have he : ∀ᶠ x in U.filter, (‖D.sample x/q (project x)‖)^p = ‖terms D a x i/terms D a x k‖ := by
    filter_upwards [show ∀ᶠ x in U.filter, 0 < q (project x) from hn,D.nonzero] with x h h'
    have h₁ : q (project x)^p = ‖a (project x) k/a (project x) i‖ :=
      Real.rpow_inv_natCast_pow (norm_nonneg _) hp
    rw [norm_div,div_pow,Real.norm_of_nonneg h.le,h₁]
    simp only [terms,dilate,norm_div,norm_mul,norm_pow,Complex.norm_real,p,
      pow_sub₀ _ (norm_ne_zero_iff.mpr h') (show k.val ≤ i.val from hi.le)]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  have hlim := ht.norm.rpow_const (p := (p:ℝ)⁻¹) (.inl (norm_ne_zero_iff.mpr hr))
  have hh : Tendsto (fun x => ‖D.sample x/q (project x)‖) U.filter (𝓝 (‖r‖^(p:ℝ)⁻¹)) := by
    refine hlim.congr' ?_
    filter_upwards [he] with x h
    rw [← h,Real.pow_rpow_inv_natCast (norm_nonneg _) hp]
  obtain ⟨l,hl,hv⟩ := norm_limit hh
  have hl' : l ≠ 0 := norm_pos_iff.mp (hl.symm ▸ Real.rpow_pos_of_pos (norm_pos_iff.mpr hr) _)
  obtain ⟨S,u,hu,ht⟩ := Scale.prepare C hq hn
  have hw : Tendsto (fun x => q (project x)/S.s (project x)) U.filter (𝓝 u) := ht
  refine ⟨S,l*u,mul_ne_zero hl' hu.ne',(hv.mul hw).congr' ?_⟩
  exact (show ∀ᶠ x in U.filter, 0 < q (project x) from hn).mono fun x h => div_mul_div_cancel₀ h.ne'
theorem split (C : Clock U) (ha : ∀ i, Expr U (fun z => a z i)) (hn : ∀ᶠ z in U.line, a z ≠ 0) :
    (∃ i, Dominant D a i) ∨ Comparable D C := by
  have he : ∀ᶠ x in U.filter, terms D a x ≠ 0 := by
    filter_upwards [show ∀ᶠ x in U.filter, a (project x) ≠ 0 from hn,D.nonzero] with x h h'
    exact dilate_nonzero h (Complex.ofReal_ne_zero.mpr h')
  obtain ⟨i,n,hi,_,ht⟩ := normal_limit he
  have hl (k) : Tendsto (fun x => terms D a x k/terms D a x i) U.filter (𝓝 (n k)) := by
    simpa only [div_eq_inv_mul,Pi.smul_apply,smul_eq_mul] using tendsto_pi_nhds.mp ht k
  by_cases hp : ∀ k, k ≠ i → n k = 0
  · have hh : ∀ᶠ z in U.line, a z i ≠ 0 := hi.mono fun _ h => left_ne_zero_of_mul h
    exact .inl ⟨i,(ha i).control.lift_ne hh,fun k hk => by rw [← hp k hk]; exact hl k⟩
  right
  push Not at hp
  obtain ⟨k,hk,hn⟩ := hp
  rcases lt_or_gt_of_ne hk with h|h
  · exact compare_of_tie C ha h (inv_ne_zero hn) (by simpa only [inv_div] using (hl k).inv₀ hn)
  exact compare_of_tie C ha h hn (hl k)
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneDominant
section -- module Hilbert16.Interior.ScenePoles
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Scalar
variable {α : Type} {U : Generic α} {m : ℕ}
public def Apart (a : Coeff m) (t : ℝ) := ∀ w : ℂ, poly a w = 0 → |t| ≤ ‖(t:ℂ)-w‖
theorem near_pole (a : Coeff m) (ha : a ≠ 0) (y : ℝ) :
    ∃ c : ℂ, (c = 0 ∨ poly a c = 0) ∧ Apart (shift a c.re) (y-c.re) := by
  obtain ⟨b,k,hk⟩ := Poles.factorization ha
  obtain ⟨r,h₁,h₂⟩ := Poles.nearest k b y
  let c := r.pole.elim 0 b
  have he : c.re = r.center b := by unfold c Poles.Ray.center; cases r.pole <;> simp
  refine ⟨c,?_,?_⟩
  · unfold c
    cases r.pole with
    | none => exact .inl rfl
    | some i =>
      rcases lt_or_ge i k with h|h
      · exact .inr (hk.root h)
      exact .inl (hk.pad i h)
  intro w hw
  rw [poly_shift,hk.factor] at hw
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hw).resolve_left hk.nonzero)
  have ht := h₂ i
  rw [r.distance,h₁,← he,← sub_eq_zero.mp hi] at ht
  rw [Complex.ofReal_sub,sub_sub]
  exact ht
theorem pole_center {a : Line α → Coeff m} (ha : ∀ i, Expr U (fun z => a z i))
    (hn : ∀ᶠ z in U.line, a z ≠ 0) (y : Point α → ℝ) :
    ∃ c : RealAt α, RealExpr U c ∧
      ∀ᶠ x in U.filter, Apart (shift (a (project x)) (c (project x))) (y x-c (project x)) := by
  classical
  let z := fun x => if h : a (project x) ≠ 0 then (near_pole _ h (y x)).choose else 0
  have he : ∀ᶠ x in U.filter, (z x = 0 ∨ poly (a (project x)) (z x) = 0) ∧
      Apart (shift (a (project x)) (z x).re) (y x-(z x).re) := by
    filter_upwards [show ∀ᶠ x in U.filter, a (project x) ≠ 0 from hn] with x h
    simp only [z,dif_pos h]
    exact (near_pole _ h (y x)).choose_spec
  by_cases hh : ∀ᶠ x in U.filter, z x = 0
  · refine ⟨_,RealExpr.const U 0,?_⟩
    filter_upwards [he,hh] with x h h₀
    simpa only [h₀,Complex.zero_re] using h.2
  have hr := (he.and (Ultrafilter.eventually_not.mpr hh)).mono fun _ h => h.1.1.resolve_left h.2
  obtain ⟨f,hf,_,hg⟩ := Expr.select_root ha hn hr
  refine ⟨fun x => (f x).re,hf.real,?_⟩
  filter_upwards [he,hg] with x h h'
  simpa only [h'] using h.2
namespace Apart
variable {a : Coeff m} {t : ℝ}
theorem rescale (h : Apart a t) {s : ℝ} (hs : s ≠ 0) {u : ℂ} (hu : u ≠ 0) :
    Apart (u • dilate a s) (t/s) := by
  intro w hw
  rw [eval_smul,poly_dilate] at hw
  have he := h _ ((mul_eq_zero.mp hw).resolve_left hu)
  have eq : (↑(t/s):ℂ)-w = ((t:ℂ)-s*w)/s := by
    rw [Complex.ofReal_div]
    have := Complex.ofReal_ne_zero.mpr hs
    field_simp
  rw [eq,abs_div,norm_div,Complex.norm_real,Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right he (abs_nonneg _)
theorem bound (h : Apart a t) (ht : t ≠ 0) :
    ‖frameAt a t ((t:ℂ)/2)‖ ≤ 2^m * ‖poly a t‖ := by
  have ha : a ≠ 0 := by
    intro he
    have := h t (by simp [he,poly])
    simp [ht] at this
  obtain ⟨b,k,hk⟩ := Poles.factorization ha
  have hn := Complex.ofReal_ne_zero.mpr ht
  have hr : (t:ℂ)/2 ≠ 0 := div_ne_zero hn (by norm_num)
  have he : 2*‖(t:ℂ)/2‖ = |t| := by simp; ring
  obtain ⟨hv,hh⟩ := guard (c := (t:ℂ)) (Nat.le_of_lt_succ k.isLt) hk.nonzero hr hk.factor
    (fun i => he.le.trans (h _ (hk.root (show Poles.index k i < k from i.isLt))))
  have hu := hh.coefficients
  rw [denominatorAt,norm_smul,norm_inv,← div_eq_inv_mul,div_le_iff₀ (norm_pos_iff.mpr hv)] at hu
  exact hu
theorem regular {X : Type} {F : Ultrafilter X} {d : X → Coeff m} {s : X → ℝ}
    (h : ∀ᶠ x in F, Apart (d x) (s x)) (hd : Tendsto d F (𝓝 a)) (hs : Tendsto s F (𝓝 t))
    (ha : a ≠ 0) (ht : t ≠ 0) : poly a t ≠ 0 := by
  have hm : ∀ᶠ x in F, ‖frameAt (d x) (s x) ((s x:ℂ)/2)‖ ≤ 2^m * ‖poly (d x) (s x)‖ :=
    (h.and (hs.eventually_ne ht)).mono fun _ h => h.1.bound h.2
  have hf : Continuous (fun z : Coeff m × ℝ => ‖frameAt z.1 z.2 ((z.2:ℂ)/2)‖) := by
    unfold frameAt dilate shift; fun_prop
  have hg : Continuous (fun z : Coeff m × ℝ => 2^m * ‖poly z.1 z.2‖) := by unfold poly; fun_prop
  have hv := hd.prodMk_nhds hs
  have hh := le_of_tendsto_of_tendsto (hf.continuousAt.tendsto.comp hv) (hg.continuousAt.tendsto.comp hv) hm
  intro he
  rw [he,norm_zero,mul_zero,norm_le_zero_iff] at hh
  exact dilate_nonzero (shift_nonzero ha _) (div_ne_zero (Complex.ofReal_ne_zero.mpr ht) (by norm_num)) hh
end Apart
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.ScenePoles
section -- module Hilbert16.Interior.SceneNormal
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Dulac
variable {α : Type} {U : Generic α} {V : α → Plane → Plane} {m : ℕ}
public structure Stationary (U : Generic α) (V : α → Plane → Plane) where
  m : ℕ
  A : Field U m
  motion : A.trueFor V
  valid : ∀ᶠ x in U.filter, A.valid (project x) (A.state.sample x)
  vanishes : ∀ᶠ z in U.base, A.num z = 0
public def ready (U : Generic α) (V : α → Plane → Plane) := Nonempty (Stationary U V) ∨ resolved U V
namespace Field
variable (A : Field U m) {i k : Fin (m+1)}
  (hi : ∀ᶠ z in U.base, A.num z i ≠ 0) (hk : ∀ᶠ z in U.base, A.den z k ≠ 0)
public def normal : Field U m where
  clock := A.clock
  state := A.state
  gain z := A.gain z*A.num z i/A.den z k
  num z := (A.num z i)⁻¹ • A.num z
  den z := (A.den z k)⁻¹ • A.den z
  hg := (A.hg.mul (A.hn i)).div (A.hd k)
  hn j := (A.hn i).inv.mul (A.hn j)
  hd j := (A.hd k).inv.mul (A.hd j)
  real := by
    filter_upwards [A.real] with z h
    refine ⟨by simp [h.1,h.2.1 i,h.2.2 k],fun j => ?_,fun j => ?_⟩
    · simp [h.2.1 i,h.2.1 j]
    simp [h.2.2 k,h.2.2 j]
  active := by
    filter_upwards [A.active,hi,hk] with z h hi hk
    exact div_ne_zero (mul_ne_zero h hi) hk
theorem normal_true (h : A.trueFor V) : (A.normal hi hk).trueFor V := by
  refine equation.restrict h ?_
  filter_upwards [hi,hk] with z hi' hk' t ht
  simp only [valid,value,normal,eval_smul] at ht ⊢
  have h' := right_ne_zero_of_mul ht
  exact ⟨h',by field_simp⟩
public def separated := ∀ᶠ x in U.filter, Apart (A.den (project x)) (A.state.sample x)
theorem supported (h : A.separated) : ∀ᶠ x in U.filter, A.valid (project x) (A.state.sample x) := by
  filter_upwards [h,A.state.nonzero] with x h he hh
  have := h _ hh
  simp [he] at this
theorem active_den (h : A.separated) : ∀ᶠ z in U.line, A.den z ≠ 0 := by
  change ∀ᶠ x in U.filter, A.den (project x) ≠ 0
  filter_upwards [A.supported h] with x h he
  simp [valid,poly,he] at h
theorem zero_case (h : A.trueFor V) (ha : A.separated) (hn : ¬ ∀ᶠ z in U.line, A.num z ≠ 0) :
    Nonempty (Stationary U V) := by
  have he := (Ultrafilter.eventually_not.mpr hn).mono fun _ h => not_not.mp h
  have hv (k) := (A.hn k).control.lift_zero (he.mono fun _ h => congrFun h k)
  exact ⟨⟨m,A,h,A.supported ha,(eventually_all.mpr hv).mono fun _ h => funext h⟩⟩
theorem normal_node (h : A.trueFor V) (ha : A.separated) {t : ℝ} (ht : t ≠ 0)
    (hs : Tendsto A.state.sample U.filter (𝓝 t)) : ready U V := by
  by_cases hn : ∀ᶠ z in U.line, A.num z ≠ 0
  swap
  · exact .inl (A.zero_case h ha hn)
  obtain ⟨i,n,hi,hn',hn⟩ := normal_limit hn
  obtain ⟨k,d,hk,hd',hd⟩ := normal_limit (A.active_den ha)
  let B := A.normal ((A.hn i).control.lift_ne hi) ((A.hd k).control.lift_ne hk)
  have he : B.separated := by
    filter_upwards [ha,show ∀ᶠ x in U.filter, A.den (project x) k ≠ 0 from hk] with x hx hh w hw
    rw [show B.den _ = (A.den (project x) k)⁻¹ • A.den (project x) from rfl,eval_smul] at hw
    exact hx w ((mul_eq_zero.mp hw).resolve_left (inv_ne_zero hh))
  have hl : d ≠ 0 := by intro h; simp [h] at hd'
  have hp := Apart.regular he (show Tendsto (B.den ∘ project) U.filter (𝓝 d) from hd) hs hl ht
  let N : B.Node := ⟨n,d,t,by intro h; simp [h] at hn',hp,hn,hd,hs⟩
  exact .inr (N.resolve (A.normal_true _ _ h))
end Field
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneNormal
section -- module Hilbert16.Interior.SceneBins
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Dulac
variable {α : Type} {U : Generic α} {V : α → Plane → Plane} {m : ℕ}
public structure Monomial (U : Generic α) (V : α → Plane → Plane) where
  m : ℕ
  A : Field U m
  motion : A.trueFor V
  i : Fin (m+1)
  k : Fin (m+1)
  hn : Dominant A.state A.num i
  hd : Dominant A.state A.den k
namespace Field
variable (A : Field U m) (S : Scale A.clock)
public def zoom : Field U m where
  clock := S.clock
  state := A.state.transform (RealExpr.const U 0) S.expr S.active
  gain z := (↑(S.ratio z/S.s z):ℂ)*A.gain z
  num z := dilate (A.num z) (S.s z)
  den z := dilate (A.den z) (S.s z)
  hg := (S.expr_ratio.div S.expr).expr.mul A.hg
  hn i := (A.hn i).mul (S.expr.expr.pow _)
  hd i := (A.hd i).mul (S.expr.expr.pow _)
  real := by
    filter_upwards [A.real] with z h
    exact ⟨by simp [h.1],fun i => by simp [dilate,h.2.1 i],fun i => by simp [dilate,h.2.2 i]⟩
  active := by
    filter_upwards [A.active,S.ratio_ne,S.active] with z hg hr hs
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hr hs)) hg
public def bin := (A.zoom S).boost (Gain.one U) S.γ
theorem bin_state (x : Point α) : (A.bin S).state.sample x = A.state.sample x/S.s (project x) := by
  simp only [bin,boost,zoom,Coordinate.sample,Coordinate.transform_val,sub_zero]
theorem bin_true (h : A.trueFor V) : (A.bin S).trueFor V := by
  refine (A.zoom S).linear_boost (Gain.one U) S.γ
    (equation.transform h _ (RealExpr.const U 0) S.expr S.active ?_)
  filter_upwards [S.rate,S.active] with z hd hs t ht
  have hv : S.clock.offset z*(dx (fun _ => 0) z+dx S.s z*t)/S.s z = S.γ*t := by
    rw [show dx (fun _ => 0) z = 0 by simp [dx],zero_add,← mul_assoc,hd]
    field_simp
  simp only [zero_add,zoom,valid,linear,value,poly_dilate,← Complex.ofReal_mul,hv] at ht ⊢
  exact ⟨ht,by unfold Scale.ratio; ring⟩
theorem bin_separated (h : A.separated) : (A.bin S).separated := by
  filter_upwards [h,show ∀ᶠ x in U.filter, S.s (project x) ≠ 0 from S.active.filter_mono U.line_le] with x h hn
  rw [bin_state]
  have hh := h.rescale hn (one_ne_zero : (1:ℂ) ≠ 0)
  simp only [one_smul] at hh
  intro w hw
  exact hh w (by simpa only [bin,boost,zoom,eval_append] using hw)
theorem comparable (h : A.trueFor V) (ha : A.separated) (hc : Comparable A.state A.clock) : ready U V := by
  obtain ⟨S,l,hl,hs⟩ := hc
  exact (A.bin S).normal_node (A.bin_true S h) (A.bin_separated S ha) hl
    (hs.congr' (.of_forall fun x => (A.bin_state S x).symm))
theorem classify (h : A.trueFor V) (ha : A.separated) : ready U V ∨ Nonempty (Monomial U V) := by
  by_cases hn : ∀ᶠ z in U.line, A.num z ≠ 0
  swap
  · exact .inl (.inl (A.zero_case h ha hn))
  rcases split (D := A.state) A.clock A.hn hn with ⟨i,hi⟩|ht
  swap
  · exact .inl (A.comparable h ha ht)
  rcases split (D := A.state) A.clock A.hd (A.active_den ha) with ⟨k,hk⟩|ht
  · exact .inr ⟨⟨m,A,h,i,k,hi,hk⟩⟩
  exact .inl (A.comparable h ha ht)
end Field
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneBins
section -- module Hilbert16.Interior.SceneSingle
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Dulac
variable {α : Type} {U : Generic α} {V : α → Plane → Plane} {m : ℕ}
  (D : Coordinate U) (a : Line α → Coeff m) (i : Fin (m+1))
public def Single := ∃ l : ℂ, l ≠ 0 ∧ ∀ k, Tendsto (fun x => terms D a x k/(D.sample x:ℂ)^i.val)
  U.filter (𝓝 (if k = i then l else 0))
variable {D a i}
theorem Single.dominant (hs : Single D a i) (ha : Expr U (fun z => a z i)) : Dominant D a i := by
  obtain ⟨l,hl,h⟩ := hs
  have hh := h i
  simp only [↓reduceIte] at hh
  have hn : ∀ᶠ x in U.filter, a (project x) i ≠ 0 := by
    filter_upwards [hh.eventually_ne hl] with x hx he
    simp [terms,dilate,he] at hx
  refine ⟨ha.control.lift_ne hn,fun k hk => ?_⟩
  have he := (h k).div hh hl
  simp only [if_neg hk,zero_div] at he
  refine he.congr' ?_
  filter_upwards [D.nonzero] with x hn
  exact div_div_div_cancel_right₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hn)) _ _
theorem Single.of_limits {n : Coeff m} (hi : n i ≠ 0) (ha : Tendsto a U.line (𝓝 n))
    (ht : Tendsto D.sample U.filter (𝓝 0))
    (hl : ∀ k, k < i → Tendsto (fun x => a (project x) k/(D.sample x:ℂ)^(i.val-k.val)) U.filter (𝓝 0)) :
    Single D a i := by
  have hf := Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  refine ⟨_,hi,fun k => ?_⟩
  by_cases h : k < i
  · rw [if_neg h.ne]
    refine (hl k h).congr' ?_
    filter_upwards [D.nonzero] with x hn
    have := Complex.ofReal_ne_zero.mpr hn
    rw [terms,dilate,pow_sub₀ _ this (show k.val ≤ i.val from h.le)]
    field_simp
  have hy : Tendsto (fun x => a (project x) k) U.filter (𝓝 (n k)) := tendsto_pi_nhds.mp ha k
  have he := hy.mul (hf.pow (k.val-i.val))
  have hh : n k * (↑(0:ℝ):ℂ)^(k.val-i.val) = if k = i then n i else 0 := by
    rcases eq_or_lt_of_le (le_of_not_gt h) with rfl|hh
    · simp
    simp [hh.ne',zero_pow (Nat.sub_ne_zero_of_lt hh)]
  rw [hh] at he
  refine he.congr' ?_
  filter_upwards [D.nonzero] with x hn
  simp only [Function.comp_apply,terms,dilate,pow_sub₀ _ (Complex.ofReal_ne_zero.mpr hn)
    (show i.val ≤ k.val from le_of_not_gt h)]
  ring
namespace Annular
variable (A : Annular U V)
public def system : Field U A.m := { A.A with
  num := fun z => A.A.num z+A.b z • A.A.den z
  hn := fun i => (A.A.hn i).add (A.hb.mul (A.A.hd i))
  real := by
    filter_upwards [A.A.real,A.real] with z h hb
    exact ⟨h.1,fun i => by simp [hb,h.2.1 i,h.2.2 i],h.2.2⟩ }
theorem system_true : A.system.trueFor V := by
  refine A.motion.restrict (.of_forall fun z t ht => ⟨ht,?_⟩)
  change poly (A.A.den z) t ≠ 0 at ht
  simp only [system,Field.value,Field.withDrift,eval_smul,eval_add]
  field_simp
  ring
theorem denominator : Single A.A.state A.A.den 0 :=
  Single.of_limits (by simp [A.data.denominator]) A.data.den_limit A.data.state_limit (by simp)
theorem original : Single A.A.state A.A.num A.j.succ := by
  refine Single.of_limits A.data.order.active A.data.num_limit A.data.state_limit fun k hk => ?_
  by_cases h : k = 0
  · subst k
    have he : ∀ᶠ x in U.filter, A.A.num (project x) 0 = 0 :=
      (A.data.exact_at.filter_mono U.line_le).mono fun _ h => h.1
    exact tendsto_const_nhds.congr' (he.mono fun _ h => by simp [h])
  simpa only [Field.low,Field.gap,if_neg h,Fin.val_succ] using A.small ⟨k,hk⟩
theorem numerator : Single A.A.state A.system.num A.j.succ := by
  obtain ⟨l,hl,h⟩ := A.original
  obtain ⟨d,_,hd⟩ := A.denominator
  have ht := A.small (Field.start A.j)
  simp only [Field.low,Field.start,↓reduceIte,Field.gap,Fin.val_zero,Nat.sub_zero] at ht
  refine ⟨l,hl,fun k => ?_⟩
  have he := (h k).add (ht.mul (hd k))
  simp only [zero_mul,add_zero,Fin.val_zero,pow_zero,div_one] at he
  refine he.congr' (.of_forall fun x => ?_)
  simp only [terms,dilate,system,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.val_succ]
  ring
public def monomial : Monomial U V := ⟨A.m,A.system,A.system_true,A.j.succ,0,
  A.numerator.dominant (A.system.hn _),A.denominator.dominant (A.system.hd 0)⟩
end Annular
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneSingle
section -- module Hilbert16.Interior.SceneSystem
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Dulac
variable {α : Type} (U : Generic α) {m : ℕ} (p : α → Connector.Coeff m)
public def horizontal (z : Line α) := Poles.specialize (p z.1) z.2
theorem expr_horizontal (i) : Expr U (fun z => horizontal p z i) := by
  unfold horizontal Poles.specialize
  refine Expr.fun_sum _ fun j => ?_
  have h := (RealExpr.parameter U (fun a => p a (j,i))).expr.mul ((RealExpr.point U).expr.pow j.val)
  exact h.congr (.of_forall fun _ => by simp)
theorem real_horizontal (z : Line α) : RealVector (horizontal p z) := by
  intro i; simp [horizontal,Poles.specialize]
theorem active_horizontal (h : ∀ a, ¬ Poles.Vertical (p a)) : ∀ᶠ z in U.line, horizontal p z ≠ 0 := by
  by_contra hn
  have hh := (Ultrafilter.eventually_not.mpr hn).mono fun _ h => not_not.mp h
  have he (i) := (expr_horizontal U p i).control.lift_zero (hh.mono fun _ h => congrFun h i)
  obtain ⟨I,hI⟩ := U.ribbon (eventually_all.mpr he)
  obtain ⟨⟨a,x⟩,hx⟩ := I.physical.exists
  exact h a (Poles.vertical (I.open' a) ⟨x,hx⟩ (fun t ht => funext (hI a t ht)))
variable (f : α → Connector.Data m)
public def originState : Coordinate U :=
  ⟨fun _ => 1,fun _ => 0,RealExpr.const U 1,RealExpr.const U 0,.of_forall fun _ => one_ne_zero⟩
public def seed (C : Clock U) {c : RealAt α} (hc : RealExpr U c) : Field U m where
  clock := C
  state := (originState U).transform hc (RealExpr.const U 1) (.of_forall fun _ => one_ne_zero)
  gain z := C.offset z
  num z := shift (horizontal (Prod.snd ∘ f) z) (c z) -
    (dx c z:ℂ) • shift (horizontal (Prod.fst ∘ f) z) (c z)
  den z := shift (horizontal (Prod.fst ∘ f) z) (c z)
  hg := C.expr_offset.expr
  hn i := (Expr.shift (expr_horizontal U _) hc.expr i).sub
    (hc.derivative.expr.mul (Expr.shift (expr_horizontal U _) hc.expr i))
  hd i := Expr.shift (expr_horizontal U _) hc.expr i
  real := .of_forall fun z => by
    have hd := (real_horizontal (Prod.fst ∘ f) z).translate (c z)
    have hn := (real_horizontal (Prod.snd ∘ f) z).translate (c z)
    exact ⟨by simp,fun i => by simp [hd i,hn i],hd⟩
  active := C.valid.mono fun _ h => Complex.ofReal_ne_zero.mpr h
theorem seed_true (C : Clock U) {c : RealAt α} (hc : RealExpr U c) :
    (seed U f C hc).trueFor (Connector.system ∘ f) := by
  let A := seed U f C hc
  have h₁ (z y) : A.state.val z y = y-c z := by
    simp only [A,seed,Coordinate.transform_val,div_one]
    simp only [originState,Coordinate.val,one_mul,add_zero]
  have h₂ : ∀ᶠ z in U.base, ∀ y v, A.state.speed z y v = v.2-v.1*dx c z := by
    filter_upwards [(originState U).transform_speed hc (RealExpr.const U 1) (.of_forall fun _ => one_ne_zero)] with z h y v
    have hv : (originState U).speed z y v = v.2 := by simp [originState,Coordinate.speed,dx]
    simpa only [A,seed,one_mul,hv,show dx (fun _ => 1) z = 0 by simp [dx],zero_mul,add_zero] using h y v
  change A.trueFor _
  filter_upwards [h₂] with z he y hy
  let v := Connector.system (f z.1) (z.2,y)
  have hd : poly (A.den z) (A.state.val z y) = v.1 := by
    rw [h₁]; simp [A,seed,horizontal,poly_shift,Poles.specialized,Connector.system,v]
  have hn : poly (A.num z) (A.state.val z y) = ↑(v.2-dx c z*v.1) := by
    rw [h₁]
    simp only [A,seed,eval_sub,eval_smul]
    simp [horizontal,poly_shift,Poles.specialized,Connector.system,v]
  refine ⟨Complex.ofReal_ne_zero.mp (hd ▸ hy),?_⟩
  change (↑(C.offset z*A.state.speed z y v/v.1):ℂ) = A.value z (A.state.val z y)
  rw [Field.value,hn,hd,he y v,mul_comm v.1]
  simp only [A,seed,Complex.ofReal_div,Complex.ofReal_mul]
theorem classify_system (h : ∀ a, ¬ Poles.Vertical (f a).1) :
    ready U (Connector.system ∘ f) ∨ Nonempty (Monomial U (Connector.system ∘ f)) := by
  obtain ⟨d,hd⟩ := U.direction (fun _ => 0)
  let C : Clock U := ⟨fun _ => 0,d,hd⟩
  obtain ⟨c,hc,he⟩ := pole_center (expr_horizontal U (Prod.fst ∘ f))
    (active_horizontal U (Prod.fst ∘ f) h) (fun x => x.2.2)
  refine (seed U f C hc).classify (seed_true U f C hc) ?_
  simp only [Field.separated,seed,Coordinate.sample,Coordinate.transform_val,div_one]
  simpa only [originState,Coordinate.val,one_mul,add_zero] using he
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneSystem
section -- module Hilbert16.Interior.SceneClassification
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac
theorem classify {d : ℕ} (U : Generic (RegularField d)) :
    Nonempty (Stationary U RegularField.V) ∨ Nonempty (Regular U RegularField.V) ∨
      Nonempty (Monomial U RegularField.V) := by
  let f := fun p : RegularField d => data d p.val.1 p.val.2
  have he : Connector.system ∘ f = RegularField.V := funext fun p =>
    data_correct p.property.1 p.property.2.1
  have hn (p) : ¬ Poles.Vertical (f p).1 :=
    Poles.nonvertical p.property.2.2 (fun z => congrArg Prod.fst (congrFun (congrFun he p) z))
  have h := classify_system U f hn
  rw [he] at h
  rcases h with (h|h|h)|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (h.map Annular.monomial))
  exact .inr (.inr h)
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneClassification
section -- module Hilbert16.Interior.ScenePartition
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Projection Dulac
variable {d : ℕ} {t : Test (RegularField d)}
/-- A family of transfer rules on a tested locus, allowed to
read finitely many ordinary parameters through a projection.
The locus may later be cut by competing tests. -/
public structure Family (M : Set Bridge.Atom) (t : Test (RegularField d)) where
  param : FiniteSpace
  value : RegularField d → param.X
  vertical : ∀ a x, x ∈ interior (region t a) → (a.V x).1 ≠ 0
  lifts : ∀ (P : FiniteSpace) (g : P.X →L[ℝ] param.X),
    ∃ n, ∃ T : Fin n → Terminal P.X, (∀ i, Bridge.WrittenEntry M (T i).entry) ∧ ∀ a p, g p = value a →
      ∀ x y, Surface.Runs a.V (interior (region t a)) x y →
        ∃ U, interior (region t a) ⊆ U ∧ Fits T p a.V U x y
public def coveredOn (M : Set Bridge.Atom) (U : Generic (RegularField d)) :=
  ∃ t, Decision square t ∧ Supports U t ∧ Nonempty (Family M t)
public def covered (U : Generic (RegularField d)) := ∀ M, Bridge.Supply M → coveredOn M U
theorem thin.family {M : Set Bridge.Atom} (h : thin t) : Nonempty (Family M t) := by
  refine ⟨⟨pack ℝ,fun _ => 0,fun a x hx => ?_,fun P _ => ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun a _ _ x y hr => ?_⟩⟩⟩
  · simp [h a] at hx
  have hx := hr.start
  simp [h a] at hx
theorem written_partition {M : Set Bridge.Atom} (h : ∀ U : Generic (RegularField d), coveredOn M U) :
    ∃ P : FiniteSpace, ∃ A : Partition d P.X, ∀ i, Bridge.WrittenEntry M (A.chart i).entry := by
  classical
  obtain ⟨n,t,ht,hc⟩ := finite h
  let A (i : Fin n) : Family M (t i) := Classical.choice ((ht i).2.elim thin.family id)
  let P := pack (∀ i : Fin n, (A i).param.X)
  let g (i) : Ambient d P.X →L[ℝ] (A i).param.X :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  let f (p q : Poly) : P.X := if h : p.totalDegree ≤ d ∧ q.totalDegree ≤ d ∧ p ≠ 0 then
    fun i => (A i).value ⟨(p,q),h⟩ else 0
  have hf (i) (a : RegularField d) : g i (param d P.X f a.val.1 a.val.2) = (A i).value a := by
    change f a.val.1 a.val.2 i = _
    rcases a with ⟨⟨p,q⟩,ha⟩
    change f p q i = _
    change p.totalDegree ≤ d ∧ q.totalDegree ≤ d ∧ p ≠ 0 at ha
    have he : f p q = fun i => (A i).value ⟨(p,q),ha⟩ := dif_pos ha
    exact congrFun he i
  choose m T hW hT using fun i => (A i).lifts (pack (Ambient d P.X)) (g i)
  let e := Fintype.equivFin (Σ i, Fin (m i))
  let C := fun j => T (e.symm j).1 (e.symm j).2
  let S := fun z : Fin n × RegularField d => region (Selection.first t (some z.1)) z.2
  have hs (i a) : interior (S (i,a)) ⊆ interior (region (t i) a) :=
    interior_mono fun _ h => ⟨h.1,h.2.1⟩
  have hp := Selection.presented t encoded (fun i => (ht i).1) (isCompact_closedBall (0 : Plane) 1)
    (fun _ => Metric.ball_subset_closedBall)
  refine ⟨P,⟨n,S,hp.reparam (fun z : Fin n × RegularField d => (some z.1,z.2)),?_,?_,?_,_,f,C,?_⟩,fun j => hW (e.symm j).1 (e.symm j).2⟩
  · intro a i j hij
    refine disjoint_left.mpr fun z hi hj => ?_
    have he := (Selection.unique t a z).unique (interior_subset hi).2 (interior_subset hj).2
    exact hij (Option.some.inj he)
  · intro a x _ ht hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (A i).vertical _ _ (hs i a hi) ht
  · intro a x hx
    obtain ⟨i,hi,_⟩ := Selection.unique t a x
    cases i with
    | none => obtain ⟨j,hj⟩ := hc a x hx; exact (hi j hj).elim
    | some i => exact .inr ⟨i,hx,hi⟩
  intro a i x y hr
  have hr' : Surface.Runs a.V (interior (region (t i) a)) x y := by
    obtain ⟨L,γ,hL,hx,hy,h⟩ := hr
    exact ⟨L,γ,hL,hx,hy,fun t ht => ⟨(h t ht).1,hs i a (h t ht).2⟩⟩
  obtain ⟨U,hU,j,hj⟩ := hT i a _ (hf i a) x y hr'
  refine ⟨U,(hs i a).trans hU,e ⟨i,j⟩,?_⟩
  have he : C (e ⟨i,j⟩) = T i j := by unfold C; rw [e.symm_apply_apply]
  rw [he]
  exact hj
theorem partition_of_local (h : ∀ U : Generic (RegularField d), covered U) :
    ∃ P : FiniteSpace, Nonempty (Partition d P.X) := by
  obtain ⟨P,A,_⟩ := written_partition (fun U => h U _ Bridge.supply_transfers)
  exact ⟨P,⟨A⟩⟩
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.ScenePartition
section -- module Hilbert16.Interior.SceneLocal
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Projection Dulac
variable {α E : Type} (U : Generic α)
public structure Patch where
  test : Test α
  decides : Decision square test
  supports : Supports U test
namespace Patch
variable {U}
public def set (T : Patch U) := {x : Point α | x.2 ∈ region T.test x.1}
theorem physical (T : Patch U) : T.set ∈ U.filter := U.inside.and T.supports
public def whole (U : Generic α) : Patch U :=
  ⟨fun _ _ => True,Decision.parameter encoded (fun _ => True),.of_forall fun _ => trivial⟩
public def inter (S T : Patch U) : Patch U := ⟨_,S.decides.and T.decides,S.supports.and T.supports⟩
public def ribbon (I : Ribbon U) : Patch U :=
  ⟨_,(Known.ident encoded).fst.interval I.area I.open' I.connected,I.physical⟩
public def restrict (T : Patch U) {q : Test α} (h : Decision (region T.test) q) (hs : Supports U q) : Patch U :=
  ⟨_,T.decides.nest h,T.supports.and hs⟩
end Patch
namespace Generic
public def tested : Filter (Point α) where
  sets := {s | ∃ I : Patch U, I.set ⊆ s}
  univ_sets := ⟨Patch.whole U,subset_univ _⟩
  sets_of_superset := by rintro _ _ ⟨I,hi⟩ h; exact ⟨I,hi.trans h⟩
  inter_sets := by
    rintro _ _ ⟨I,hi⟩ ⟨J,hj⟩
    exact ⟨I.inter J,fun _ h => ⟨hi ⟨h.1,h.2.1⟩,hj ⟨h.1,h.2.2⟩⟩⟩
theorem tested_le : ↑U.filter ≤ U.tested := fun _ ⟨I,hi⟩ => mem_of_superset I.physical hi
theorem patch {p : Point α → Prop} (h : ∀ᶠ z in U.tested, p z) :
    ∃ I : Patch U, ∀ a x, x ∈ region I.test a → p (a,x) := by
  obtain ⟨I,hi⟩ := h
  exact ⟨I,fun _ _ hx => hi hx⟩
theorem from_base : Tendsto project U.tested U.base := by
  rintro _ ⟨I,hi⟩
  exact ⟨Patch.ribbon I,fun _ h => hi h.2⟩
end Generic
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
public def Track (f : Point α → E) := ∃ T : Patch U, Known (region T.test) (fun a x => f (a,x))
variable {U}
theorem Trace.track [FiniteDimensional ℝ E] {f : Line α → E} (h : Trace U f) : Track U (f ∘ project) := by
  obtain ⟨I,hI⟩ := h
  let T := Patch.ribbon I
  exact ⟨T,(Known.ident T.decides.yes).fst.compose hI fun _ _ h => h.2⟩
theorem Coordinate.track (D : Coordinate U) : Track U D.sample := by
  obtain ⟨I,h,_⟩ := D.traces
  exact ⟨Patch.ribbon I,h⟩
namespace Track
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point α → E} {g : Point α → F}
theorem pair [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : Track U f) (k : Track U g) : Track U (fun x => (f x,g x)) := by
  obtain ⟨S,hs⟩ := h
  obtain ⟨T,ht⟩ := k
  let J := S.inter T
  exact ⟨J,(hs.restrict J.decides.yes (fun _ _ h => ⟨h.1,h.2.1⟩)).pair
    (ht.restrict J.decides.yes (fun _ _ h => ⟨h.1,h.2.2⟩))⟩
theorem lift_lt {f g : Point α → ℝ} (h : Track U f) (k : Track U g)
    (he : ∀ᶠ x in U.filter, f x < g x) : ∀ᶠ x in U.tested, f x < g x := by
  obtain ⟨T,ht⟩ := h.pair k
  exact ⟨T.restrict (ht.fst.lt ht.snd) he,fun _ hx => hx.2.2⟩
theorem const [FiniteDimensional ℝ E] (U : Generic α) (a : E) : Track U (fun _ => a) :=
  ⟨Patch.whole U,Known.const (Patch.whole U).decides.yes _⟩
theorem lift_ne {f : Point α → ℝ} (h : Track U f) (he : ∀ᶠ x in U.filter, f x ≠ 0) :
    ∀ᶠ x in U.tested, f x ≠ 0 := by
  obtain ⟨T,ht⟩ := h
  exact ⟨T.restrict (ht.eq (Known.const T.decides.yes 0)).not he,fun _ hx => hx.2.2⟩
theorem lift {f : Point α → ℝ} {l : ℝ} (h : Track U f) (he : Tendsto f U.filter (𝓝 l)) :
    Tendsto f U.tested (𝓝 l) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · exact (const U _).lift_lt h (he.eventually (Ioi_mem_nhds ha))
  exact h.lift_lt (const U _) (he.eventually (Iio_mem_nhds hb))
theorem lift_complex {f : Point α → ℂ} {l : ℂ} (h : Track U f) (he : Tendsto f U.filter (𝓝 l)) :
    Tendsto f U.tested (𝓝 l) := by
  obtain ⟨T,ht⟩ := h
  have hd : Track U (fun x => ‖f x-l‖) := ⟨T,(ht.sub (Known.const T.decides.yes l)).norm⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  simp only [dist_eq_norm]
  exact hd.lift_lt (const U _) (by simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp he ε hε)
end Track
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneLocal
section -- module Hilbert16.Interior.SceneTrack
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Projection Dulac Scalar
variable {α : Type} {U : Generic α} {m : ℕ}
namespace Track
variable {f g : Point α → ℝ} {z w : Point α → ℂ}
theorem cmul (h : Track U z) (k : Track U w) : Track U (z*w) := by
  obtain ⟨I,hi⟩ := h.pair k
  exact ⟨I,hi.fst.cmul hi.snd⟩
theorem mul (h : Track U f) (k : Track U g) : Track U (f*g) := by
  obtain ⟨I,hi⟩ := h.pair k
  exact ⟨I,hi.fst.mul hi.snd⟩
theorem div (h : Track U f) (k : Track U g) : Track U (f/g) := by
  obtain ⟨I,hi⟩ := h.pair k
  exact ⟨I,hi.fst.div hi.snd⟩
theorem zpow (h : Track U f) (n : ℤ) : Track U (fun x => f x^n) := by
  obtain ⟨I,hi⟩ := h
  exact ⟨I,hi.zpow n⟩
theorem cast (h : Track U f) : Track U (fun x => (f x:ℂ)) := by
  obtain ⟨I,hi⟩ := h
  exact ⟨I,hi.ofReal⟩
theorem re (h : Track U z) : Track U (fun x => (z x).re) := by
  obtain ⟨I,hi⟩ := h
  exact ⟨I,hi.re⟩
theorem lift_nonzero (h : Track U z) (he : ∀ᶠ x in U.filter, z x ≠ 0) :
    ∀ᶠ x in U.tested, z x ≠ 0 := by
  obtain ⟨T,ht⟩ := h
  exact ⟨T.restrict ht.ceq.not he,fun _ hx => hx.2.2⟩
theorem sign (h : Track U f) (he : ∀ᶠ x in U.filter, f x ≠ 0) :
    ∃ b : Bool, ∀ᶠ x in U.tested, 0 < Scene.sign b*f x := by
  by_cases hp : ∀ᶠ x in U.filter, 0 < f x
  · exact ⟨true,by simpa [Scene.sign] using (const U 0).lift_lt h hp⟩
  have hn := (he.and (Ultrafilter.eventually_not.mpr hp)).mono fun _ h => lt_of_le_of_ne (le_of_not_gt h.2) h.1
  exact ⟨false,by simpa [Scene.sign] using h.lift_lt (const U 0) hn⟩
theorem poly {a : Line α → Coeff m} (ha : ∀ i, Expr U (fun z => a z i))
    (h : Track U f) : Track U (fun x => Scalar.poly (a (project x)) (f x)) := by
  let v := fun k x => a (project x) k * (f x:ℂ)^k.val
  have hv (k) : Track U (v k) := by
    have h₁ := (ha k).control.trace.track.cmul ((h.zpow (k.val:ℤ)).cast)
    change Track U (fun x => a (project x) k * ↑(f x^(k.val:ℤ))) at h₁
    simpa only [v,zpow_natCast,Complex.ofReal_pow] using h₁
  have hs (s : Finset (Fin (m+1))) : Track U (fun x => ∑ k ∈ s, v k x) := by
    induction s using Finset.induction_on with
    | empty => simpa using const U (0:ℂ)
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      obtain ⟨I,hI⟩ := (hv i).pair ih
      exact ⟨I,hI.fst.add hI.snd⟩
  exact hs Finset.univ
end Track
theorem track_horizontal {d : ℕ} (U : Generic (RegularField d)) :
    Track U (fun x => (x.1.V x.2).1) := by
  let p := fun a : RegularField d => (data d a.val.1 a.val.2).1
  have h : Track U (fun x => x.2.2) := ⟨Patch.whole U,(Known.ident (Patch.whole U).decides.yes).snd⟩
  have he := (Track.poly (expr_horizontal U p) h).re
  convert he using 1
  funext x
  unfold horizontal
  rw [Poles.specialized,Complex.ofReal_re]
  exact congrArg Prod.fst (congrFun (data_correct x.1.property.1 x.1.property.2.1).symm x.2)
theorem Coordinate.nz (D : Coordinate U) : ∀ᶠ x in U.tested, D.sample x ≠ 0 :=
  D.track.lift_ne D.nonzero
theorem Expr.lim {f : ScalarAt α} (h : Expr U f) {l : ℂ} (he : Tendsto f U.line (𝓝 l)) :
    Tendsto (f ∘ project) U.tested (𝓝 l) := h.control.trace.track.lift_complex he
theorem Scheme.lim {ι : Type} [Fintype ι] {C : Clock U} {f : ι → ScalarAt α} (S : Scheme C f) :
    Tendsto (S.args ∘ project) U.tested (𝓝 S.point) :=
  tendsto_pi_nhds.mpr fun i => (C.expr (S.input i)).lim (S.converges i)
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneTrack
section -- module Hilbert16.Interior.SceneMap
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac
variable {α : Type} {U : Generic α} {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem inner_domain {p : E} {s : Set E} (h : s ∈ 𝓝 p) :
    ∃ A : Domain E, p ∈ A.U ∧ A.U ⊆ s := by
  obtain ⟨A,ha,_,hs⟩ := Bridge.inner_domain h
  exact ⟨A,ha,hs⟩
open Bridge (Formula Margins Code)
public structure Realization (U : Generic α) (f : Point α → E) where
  param : FiniteSpace
  pick : α → param.X
  dom : Domain (param.X × Plane)
  read : param.X × Plane → E
  analytic : AnalyticOnNhd ℝ read dom.U
  margins : Margins dom
  formula : Formula dom.U read
  exactAt : ∀ᶠ x in U.tested, (pick x.1,x.2) ∈ dom.U ∧ read (pick x.1,x.2) = f x
public def Realized (U : Generic α) (f : Point α → E) := Nonempty (Realization U f)
namespace Realized
variable {f k : Point α → E} {g : Point α → F} {v : E → F}
theorem congr (h : Realized U f) (he : f =ᶠ[U.tested] k) : Realized U k := by
  obtain ⟨A⟩ := h
  exact ⟨⟨A.param,A.pick,A.dom,A.read,A.analytic,A.margins,A.formula,(A.exactAt.and he).mono fun _ h => ⟨h.1.1,h.1.2.trans h.2⟩⟩⟩
theorem parameter (U : Generic α) (c : α → E) :
    Realized U (fun z => c z.1) :=
  ⟨⟨pack E,c,Domain.whole,Prod.fst,fun _ _ => analyticAt_fst,.whole,.first,.of_forall fun _ => ⟨mem_univ _,rfl⟩⟩⟩
theorem plane (U : Generic α) : Realized U Prod.snd :=
  ⟨⟨pack ℝ,fun _ => 0,Domain.whole,Prod.snd,fun _ _ => analyticAt_snd,.whole,.second,.of_forall fun _ => ⟨mem_univ _,rfl⟩⟩⟩
theorem map (h : Realized U f) (hc : Formula univ v) (hv : ∀ x, AnalyticAt ℝ v x) : Realized U (v ∘ f) := by
  obtain ⟨A⟩ := h
  exact ⟨⟨A.param,A.pick,A.dom,v ∘ A.read,fun x hx => (hv _).comp (A.analytic _ hx),
    A.margins,A.formula.map hc,A.exactAt.mono fun _ h => ⟨h.1,congrArg v h.2⟩⟩⟩
theorem positive (h : Realized U f) {b : E → ℝ} (hbc : Formula univ b) (hc : Formula {x | 0 < b x} v)
    (hb : ∀ x, AnalyticAt ℝ b x)
    (he : ∀ᶠ x in U.tested, 0 < b (f x)) (hv : ∀ x, 0 < b x → AnalyticAt ℝ v x) :
    Realized U (v ∘ f) := by
  obtain ⟨A⟩ := h
  let D := A.dom.restrict (b ∘ A.read) (fun _ h => (hb _).comp (A.analytic _ h))
  refine ⟨⟨A.param,A.pick,D,v ∘ A.read,fun x hx => (hv _ hx.2).comp (A.analytic _ hx.1),
    A.margins.restrict (A.formula.map hbc),hc.comp (A.formula.mono inter_subset_left) (fun _ h => h.2),?_⟩⟩
  filter_upwards [A.exactAt,he] with x h he
  exact ⟨⟨h.1,show 0 < b _ by rw [h.2]; exact he⟩,congrArg v h.2⟩
theorem compact (h : Realized U f) {p : E}
    (hf : Tendsto f U.tested (𝓝 p)) (hv : AnalyticAt ℝ v p) : Realized U (v ∘ f) := by
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hv.eventually_analyticAt
  obtain ⟨c,hc,hs⟩ := Bridge.quad_radius (Metric.closedBall_mem_nhds p (half_pos hr))
  let b := fun x => c-Domain.quad (x-p)
  have hb (x) : AnalyticAt ℝ b x :=
    analyticAt_const.sub ((Domain.analytic_quad _).comp (analyticAt_id.sub analyticAt_const))
  have hp : 0 < b p := by simp [b,Domain.quad,hc]
  let V := {x | 0 < b x}
  have hV : IsOpen V := isOpen_lt continuous_const (continuous_iff_continuousAt.mpr fun x => (hb x).continuousAt)
  have hc' : closure V ⊆ Metric.closedBall p (r/2) :=
    closure_minimal (fun x hx => hs x (sub_pos.mp hx)) Metric.isClosed_closedBall
  have ha : AnalyticOnNhd ℝ v (closure V) := fun x hx =>
    hR (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hc' hx)).trans_lt (half_lt_self hr)))
  have hcode : Formula V v := Code.compact hV ((isCompact_closedBall ..).of_isClosed_subset isClosed_closure hc') ha
  exact h.positive ((Code.const c).sub ((Code.var.sub (.const p)).quad)) hcode hb
    (hf.eventually ((hb p).continuousAt (Ioi_mem_nhds hp))) (ha.mono subset_closure)
theorem pair (h : Realized U f) (k : Realized U g) : Realized U (fun z => (f z,g z)) := by
  obtain ⟨A⟩ := h
  obtain ⟨B⟩ := k
  let P := A.param.X × B.param.X
  let a := fun w : P × Plane => (w.1.1,w.2)
  let b := fun w : P × Plane => (w.1.2,w.2)
  have ha (x) : AnalyticAt ℝ a x := (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
  have hb (x) : AnalyticAt ℝ b x := (analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd
  let D := both (A.dom.pull a ha) (B.dom.pull b hb)
  have hA (U : Set (P × Plane)) : Formula U a := Code.first.fst.pair Code.second
  have hB (U : Set (P × Plane)) : Formula U b := Code.first.snd.pair Code.second
  have hm : Margins D := (A.margins.pull (ha := ha) (hA _)).both (B.margins.pull (ha := hb) (hB _))
  have hc := (A.formula.comp (hA D.U) (fun _ h => ((mem_both _ _ _).mp h).1)).pair
    (B.formula.comp (hB D.U) (fun _ h => ((mem_both _ _ _).mp h).2))
  refine ⟨⟨pack P,fun p => (A.pick p,B.pick p),D,fun x => (A.read (a x),B.read (b x)),?_,hm,hc,?_⟩⟩
  · intro x hx
    change P × Plane at x
    obtain ⟨h₁,h₂⟩ := (mem_both _ _ _).mp hx
    exact ((A.analytic _ h₁).comp (ha _)).prod ((B.analytic _ h₂).comp (hb _))
  filter_upwards [A.exactAt,B.exactAt] with z h₁ h₂
  exact ⟨(mem_both (A.dom.pull a ha) (B.dom.pull b hb) _).mpr ⟨h₁.1,h₂.1⟩,Prod.ext h₁.2 h₂.2⟩
end Realized
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneMap
section -- module Hilbert16.Interior.SceneFrame
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac
variable {α : Type} {U : Generic α} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
public def speed (f : Point α → ℝ) (x : Point α) (v : Plane) := fderiv ℝ (fun y => f (x.1,y)) x.2 v
theorem speed_neg (f : Point α → ℝ) (x : Point α) (v : Plane) : speed f x (-v) = -speed f x v :=
  map_neg _ _
public def path (x v : Plane) (s : ℝ) := x + s • v
theorem path_zero (x v : Plane) : path x v 0 = x := by simp [path]
theorem path_deriv (x v : Plane) : HasDerivAt (path x v) v 0 := by
  unfold path
  simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
theorem speed_of_path {f : Point α → ℝ} {x : Point α} {v : Plane} {a : ℝ}
    (ha : DifferentiableAt ℝ (fun y => f (x.1,y)) x.2)
    (h : HasDerivAt (fun s => f (x.1,path x.2 v s)) a 0) : speed f x v = a :=
  (ha.hasFDerivAt.comp_hasDerivAt_of_eq _ (path_deriv _ _) (path_zero ..).symm).unique h
public def oriented (b : Bool) (V : Plane → Plane) := if b then V else -V
theorem analytic_oriented {d : ℕ} (a : RegularField d) (b : Bool) (q : Plane) :
    AnalyticAt ℝ (oriented b a.V) q := by
  have h := analytic_field a.val.1 a.val.2 q (mem_univ _)
  cases b
  · exact h.neg
  exact h
public def transverse (t z : Point α → ℝ) (x : Point α) := ∃ v, speed t x v = 0 ∧ speed z x v ≠ 0
namespace Realization
variable {t z : Point α → ℝ} (A : Realization U (fun x => (t x,z x))) (g : P →L[ℝ] A.param.X)
public def projectFrame (w : P × Plane) := (g w.1,w.2)
theorem analytic_projectFrame (w : P × Plane) : AnalyticAt ℝ (A.projectFrame g) w :=
  ((g.analyticAt _).comp analyticAt_fst).prod analyticAt_snd
public def frame : Frame P where
  region := A.dom.pull (A.projectFrame g) (A.analytic_projectFrame g)
  t w := (A.read (A.projectFrame g w)).1
  z w := (A.read (A.projectFrame g w)).2
  analytic_t w h := analyticAt_fst.comp ((A.analytic _ h).comp (A.analytic_projectFrame g w))
  analytic_z w h := analyticAt_snd.comp ((A.analytic _ h).comp (A.analytic_projectFrame g w))
theorem framed [FiniteDimensional ℝ P] : Bridge.Framed (A.frame g) := by
  have hk (U : Set (P × Plane)) : Bridge.Formula U (A.projectFrame g) := (Bridge.Code.first.apply g).pair .second
  have hc := A.formula.comp (hk (A.frame g).region.U) (fun _ hx => hx)
  exact ⟨A.margins.pull (ha := A.analytic_projectFrame g) (hk _),hc.fst,hc.snd⟩
public def agrees (x : Point α) := (A.pick x.1,x.2) ∈ A.dom.U ∧ A.read (A.pick x.1,x.2) = (t x,z x)
variable {a : α} {p : P} {S : Set Plane}
theorem matched (hp : g p = A.pick a) {x : Plane} (hx : A.agrees (a,x)) :
    (p,x) ∈ (A.frame g).region.U ∧ (A.frame g).time p x = t (a,x) ∧ (A.frame g).state p x = z (a,x) := by
  change (g p,x) ∈ A.dom.U ∧ (A.read (g p,x)).1 = _ ∧ (A.read (g p,x)).2 = _
  rw [hp,hx.2]
  exact ⟨hx.1,rfl,rfl⟩
theorem derivative (hp : g p = A.pick a) (ho : IsOpen S) (h : ∀ x ∈ S, A.agrees (a,x))
    {x : Plane} (hx : x ∈ S) (v : Plane) :
    fderiv ℝ ((A.frame g).time p) x v = speed t (a,x) v ∧
    fderiv ℝ ((A.frame g).state p) x v = speed z (a,x) v := by
  have he := (ho.eventually_mem hx).mono fun y hy => (A.matched g hp (h y hy)).2
  have ht : (A.frame g).time p =ᶠ[𝓝 x] fun y => t (a,y) := he.mono fun _ h => h.1
  have hz : (A.frame g).state p =ᶠ[𝓝 x] fun y => z (a,y) := he.mono fun _ h => h.2
  rw [ht.fderiv_eq,hz.fderiv_eq]
  exact ⟨rfl,rfl⟩
theorem regular {V : Plane → Plane} (hp : g p = A.pick a) (ho : IsOpen S)
    (h : ∀ x ∈ S, A.agrees (a,x)) (ha : AnalyticOnNhd ℝ V S)
    (ht : ∀ x ∈ S, 0 < speed t (a,x) (V x)) (hz : ∀ x ∈ S, transverse t z (a,x)) :
    (A.frame g).Regular p V S := by
  refine ⟨ho,fun x hx => (A.matched g hp (h x hx)).1,ha,fun x hx => ?_,fun x hx => ?_⟩
  · rw [Frame.speed,(A.derivative g hp ho h hx _).1]
    exact ht x hx
  obtain ⟨v,h₁,h₂⟩ := hz x hx
  obtain ⟨he,hf⟩ := A.derivative g hp ho h hx v
  exact ⟨v,he.trans h₁,hf.symm ▸ h₂⟩
end Realization
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneFrame
section -- module Hilbert16.Interior.SceneRealize
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Base
open Bridge (Formula Margins Code)
variable {α : Type} {U : Generic α} {E ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
namespace Realized
theorem pi [FiniteDimensional ℝ E] {f : Point α → ι → E} (h : ∀ i, Realized U (fun z => f z i)) : Realized U f := by
  classical
  let A (i) := Classical.choice (h i)
  let P := (i : ι) → (A i).param.X
  let v := fun (i : ι) (x : P × Plane) => (x.1 i,x.2)
  have hv (i x) : AnalyticAt ℝ (v i) x := by
    let L : P →L[ℝ] (A i).param.X := ContinuousLinearMap.proj i
    exact ((L.analyticAt _).comp analyticAt_fst).prod analyticAt_snd
  let D := Domain.all (fun i => (A i).dom.pull (v i) (hv i))
  have hk (i) (U : Set (P × Plane)) : Formula U (v i) :=
    (Code.first.apply (ContinuousLinearMap.proj i : P →L[ℝ] (A i).param.X)).pair Code.second
  have hm : Margins D := Margins.all (fun i => (A i).margins.pull (ha := hv i) (hk i _))
  have hc : Formula D.U (fun x i => (A i).read (v i x)) :=
    Code.pi (fun i => (A i).formula.comp (hk i _) (fun _ hx => mem_iInter.mp hx i))
  refine ⟨⟨pack P,fun p i => (A i).pick p,D,fun x i => (A i).read (v i x),?_,hm,hc,?_⟩⟩
  · intro x hx
    change P × Plane at x
    exact AnalyticAt.pi fun i => ((A i).analytic _ (mem_iInter.mp hx i)).comp (hv i x)
  filter_upwards [eventually_all.mpr (fun i => (A i).exactAt)] with z h
  exact ⟨mem_iInter.mpr (fun i => (h i).1),funext fun i => (h i).2⟩
theorem log {f : Point α → ℝ} (h : Realized U f) (hp : ∀ᶠ x in U.tested, 0 < f x) :
    Realized U (Real.log ∘ f) :=
  h.positive (b := id) .var .logarithm (fun _ => analyticAt_id) hp (fun _ h => analyticAt_log h)
theorem pow {f : Point α → ℝ} (h : Realized U f) (hp : ∀ᶠ x in U.tested, 0 < f x) (r : ℝ) :
    Realized U (fun x => f x^r) :=
  h.positive (b := id) (v := fun z => z^r) .var (.power r) (fun _ => analyticAt_id) hp (fun _ h => Euler.analytic_power r h)
theorem cmul {f g : Point α → ℂ} (h : Realized U f) (k : Realized U g) : Realized U (f*g) :=
  (h.pair k).map (v := fun z : ℂ × ℂ => z.1*z.2) (Code.first.cmul Code.second) fun _ => analyticAt_fst.mul analyticAt_snd
end Realized
namespace Clock
variable (C : Clock U)
theorem represent : Realized U (C.τ ∘ project) := by
  let v := fun w : ℝ × Plane => sign C.direction*(w.2.1-w.1)
  have hv (x) : AnalyticAt ℝ v x :=
    analyticAt_const.mul ((analyticAt_fst.comp analyticAt_snd).sub analyticAt_fst)
  have hc : Formula univ v := (Code.const _).mul (Code.second.fst.sub .first)
  refine (((Realized.parameter U C.center).pair (Realized.plane U )).map hc hv).congr (.of_forall fun _ => ?_)
  exact (side_mul ..).symm
theorem represent_term (t : Term α) : Realized U (C.value t ∘ project) :=
  (Realized.parameter U (fun a => t.coefficient a (C.center a))).cmul
    ((C.represent.pow (U.from_base.eventually C.positive) t.weight).map (.linear Complex.ofRealCLM) (Complex.ofRealCLM.analyticAt))
end Clock
theorem Controlled.represent {f : ScalarAt α} (h : Controlled U f) : Realized U (f ∘ project) := by
  obtain ⟨C,_,⟨S⟩⟩ := Scheme.raw (fun _ : Unit => h) (fun _ => 0)
  have hr : Realized U (S.args ∘ project) := Realized.pi fun i => C.represent_term (S.input i)
  have hv := hr.compact S.lim (analyticAt_pi_iff.mp S.analytic ())
  refine ((C.represent_term (S.output ())).cmul hv).congr ?_
  exact (U.from_base.eventually S.formula).mono fun _ h => (h ()).symm
theorem RealExpr.represent {f : RealAt α} (h : RealExpr U f) : Realized U (f ∘ project) :=
  h.expr.control.represent.map (.linear Complex.reCLM) (Complex.reCLM.analyticAt)
theorem Coordinate.represent (D : Coordinate U) : Realized U D.sample := by
  let f := fun w : (ℝ × ℝ) × Plane => w.1.1*w.2.2 + w.1.2
  have hf (x) : AnalyticAt ℝ f x :=
    ((analyticAt_fst.comp analyticAt_fst).mul (analyticAt_snd.comp analyticAt_snd)).add
      (analyticAt_snd.comp analyticAt_fst)
  have hc : Formula univ f := (Code.first.fst.mul Code.second.snd).add Code.first.snd
  exact ((D.hs.represent.pair D.ho.represent).pair (Realized.plane U)).map hc hf
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneRealize
section -- module Hilbert16.Interior.SceneLog
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Base
variable {α : Type} {U : Generic α} (C : Clock U) (D : Coordinate U)
public def Clock.log (x : Point α) := Real.log (C.τ (project x))
theorem Clock.represent_log : Realized U C.log := C.represent.log (U.from_base.eventually C.positive)
theorem Clock.log_deriv : ∀ᶠ x in U.tested, DifferentiableAt ℝ (fun q => C.log (x.1,q)) x.2 ∧
    ∀ v, speed C.log x v = v.1/C.offset (project x) := by
  filter_upwards [U.from_base.eventually C.positive] with x hx
  let f := fun t : ℝ => Real.log (Base.side C.direction (C.center x.1) t)
  have h : HasDerivAt f (C.offset (project x))⁻¹ x.2.1 := by
    unfold f
    simp only [side_mul]
    have hn : sign C.direction ≠ 0 := by unfold sign; split <;> norm_num
    have hp : sign C.direction*(x.2.1-C.center x.1) ≠ 0 := by rw [← side_mul]; exact hx.ne'
    have hv := (((hasDerivAt_id x.2.1).sub_const (C.center x.1)).const_mul (sign C.direction)).log hp
    exact hv.congr_deriv (by simp only [offset,project,id_eq,mul_div_mul_left _ _ hn,one_div])
  have ha : DifferentiableAt ℝ (fun q => C.log (x.1,q)) x.2 :=
    h.differentiableAt.comp _ differentiableAt_fst
  refine ⟨ha,fun v => speed_of_path ha ?_⟩
  exact (h.comp_of_eq _ (path_deriv x.2 v).fst (congrArg Prod.fst (path_zero ..)).symm).congr_deriv
    (div_eq_inv_mul ..).symm
theorem Coordinate.differential : ∀ᶠ x in U.tested, DifferentiableAt ℝ (fun q => D.sample (x.1,q)) x.2 ∧
    ∀ v, Scene.speed D.sample x v = D.speed (project x) x.2.2 v := by
  filter_upwards [U.from_base.eventually D.hs.hasDeriv,U.from_base.eventually D.ho.hasDeriv,
    U.from_base.eventually D.along] with x hs ho hd
  change HasDerivAt (fun t => D.slope (x.1,t)) (dx D.slope (project x)) x.2.1 at hs
  change HasDerivAt (fun t => D.offset (x.1,t)) (dx D.offset (project x)) x.2.1 at ho
  have ha : DifferentiableAt ℝ (fun q => D.sample (x.1,q)) x.2 :=
    ((hs.differentiableAt.comp _ differentiableAt_fst).mul differentiableAt_snd).add
      (ho.differentiableAt.comp _ differentiableAt_fst)
  refine ⟨ha,fun v => speed_of_path ha ?_⟩
  have h := hd _ _ _ (congrArg Prod.fst (path_zero x.2 v)) (path_deriv x.2 v)
  rw [path_zero] at h
  exact h
theorem Coordinate.cross : ∀ᶠ x in U.tested, transverse C.log D.sample x := by
  filter_upwards [C.log_deriv,D.differential,U.from_base.eventually D.active] with x hl hs ha
  refine ⟨(0,1),by simp [hl.2],?_⟩
  rw [hs.2]
  simpa [Coordinate.speed] using ha
variable {C D} {f : Line α → ℝ → ℂ} {P : Line α → ℝ → Prop} {V : α → Plane → Plane}
theorem equation.log (h : equation V C D f P) (hp : ∀ᶠ x in U.tested, P (project x) (D.sample x)) :
    ∀ᶠ x in U.tested, (V x.1 x.2).1 ≠ 0 ∧
      speed D.sample x (V x.1 x.2) = (f (project x) (D.sample x)).re * speed C.log x (V x.1 x.2) := by
  filter_upwards [U.from_base.eventually h,hp,C.log_deriv,D.differential,U.from_base.eventually C.valid] with x h hp ht hs hn
  obtain ⟨hv,he⟩ := h x.2.2 hp
  change (V x.1 x.2).1 ≠ 0 at hv
  change (↑(C.offset (project x)*D.speed (project x) x.2.2 (V x.1 x.2)/(V x.1 x.2).1):ℂ)
    = f (project x) (D.sample x) at he
  refine ⟨hv,?_⟩
  rw [hs.2,ht.2,← he,Complex.ofReal_re]
  field_simp
theorem Clock.orientation {d : ℕ} {U : Generic (RegularField d)} (C : Clock U)
    (hv : ∀ᶠ x in U.tested, (x.1.V x.2).1 ≠ 0) :
    ∃ b, ∀ᶠ x in U.tested, 0 < speed C.log x (oriented b x.1.V x.2) := by
  let f := fun x : Point (RegularField d) => (x.1.V x.2).1/C.offset (project x)
  have h : Track U f := (track_horizontal U).div C.expr_offset.trace.track
  have hn : ∀ᶠ x in U.tested, f x ≠ 0 := (hv.and (U.from_base.eventually C.valid)).mono fun _ h => div_ne_zero h.1 h.2
  obtain ⟨b,hb⟩ := h.sign (hn.filter_mono U.tested_le)
  refine ⟨b,?_⟩
  filter_upwards [C.log_deriv,hb] with x ht hb
  cases b <;> simpa [sign,f,oriented,ht.2,neg_div] using hb
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneLog
section -- module Hilbert16.Interior.SceneProfiles
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base Diagonal
variable {α ι : Type} [Fintype ι] {U : Generic α} (C : Clock U)
public structure Profiles (ι : Type) [Fintype ι] where
  term : ι → Term α
  point : ι → ℂ
  limit : ∀ i, Tendsto (C.value (term i)) U.line (𝓝 (point i))
  vanish : ∀ i, (term i).weight ≠ 0 → point i = 0
namespace Profiles
variable {C} (D : Profiles C ι)
public def coeff (p : α) (i : ι) := (D.term i).coefficient p (C.center p)
public def fixed (p : α) (i : ι) := if (D.term i).weight = 0 then D.coeff p i else 0
public def moving (p : α) (i : ι) := if (D.term i).weight = 0 then 0 else D.coeff p i
public def weight (i : ι) := if (D.term i).weight = 0 then 1 else (D.term i).weight
public def flow (p : α) (s : ℝ) (i : ι) := D.moving p i * ↑(Real.exp ((D.weight i:ℝ)*s))
theorem weight_ne (i) : D.weight i ≠ 0 := by unfold weight; split <;> simp_all
theorem recover : ∀ᶠ x in U.tested, ∀ i,
    D.fixed x.1 i + D.flow x.1 (C.log x) i = C.value (D.term i) (project x) := by
  filter_upwards [U.from_base.eventually C.positive] with x h i
  change 0 < C.τ (project x) at h
  change _ = D.coeff x.1 i * ↑(C.τ (project x)^((D.term i).weight:ℝ))
  by_cases hw : (D.term i).weight = 0
  · simp [fixed,flow,moving,hw]
  simp [fixed,flow,moving,hw,Clock.log,weight,Real.rpow_def_of_pos h,mul_comm]
theorem fixed_limit : Tendsto (fun x : Point α => D.fixed x.1) U.tested (𝓝 D.point) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  by_cases h : (D.term i).weight = 0
  · refine ((C.expr _).lim (D.limit i)).congr' (.of_forall fun x => ?_)
    simp [Clock.value,Term.eval,h,project,fixed,coeff]
  simp only [fixed,if_neg h,D.vanish i h]
  exact tendsto_const_nhds
theorem flow_limit : Tendsto (fun x : Point α => D.flow x.1 (C.log x)) U.tested (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have h := ((C.expr _).lim (D.limit i)).sub (tendsto_pi_nhds.mp D.fixed_limit i)
  rw [sub_self] at h
  refine h.congr' (D.recover.mono fun x hx => ?_)
  simp only [Function.comp_apply,← hx i,add_sub_cancel_left]
public abbrev count (ι : Type) [Fintype ι] := Fintype.card (ι × Bool)
public def index (ι : Type) [Fintype ι] := Fintype.equivFin (ι × Bool)
public def split (x : ι → ℂ) (i : Fin (count ι)) :=
  let j := (index ι).symm i
  if j.2 then (x j.1).re else (x j.1).im
public def join (x : Space (ι → ℂ) (count ι)) (i : ι) :=
  x.1 i + ↑(x.2 (index ι (i,true))) + ↑(x.2 (index ι (i,false)))*Complex.I
theorem join_split (x y : ι → ℂ) : join (x,split y) = x+y := by
  funext i
  simp [join,split,add_assoc]
theorem split_zero : split (0:ι → ℂ) = 0 := by ext; simp [split]
theorem join_zero (x : ι → ℂ) : join (x,0) = x := by ext; simp [join]
theorem continuous_split : Continuous (@split ι _) := by
  refine continuous_pi fun i => ?_
  simp only [split]
  split <;> fun_prop
theorem analytic_join (x : Space (ι → ℂ) (count ι)) : AnalyticAt ℝ join x := by
  refine AnalyticAt.pi fun i => ?_
  have ha : AnalyticAt ℝ (fun w : Space (ι → ℂ) (count ι) => w.1 i) x :=
    ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).analyticAt _).comp analyticAt_fst
  have hb (j) : AnalyticAt ℝ (fun w : Space (ι → ℂ) (count ι) => (w.2 j:ℂ)) x :=
    (Complex.ofRealCLM.analyticAt _).comp
      (((ContinuousLinearMap.proj j : (Fin (count ι) → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd)
  exact (ha.add (hb _)).add ((hb _).mul analyticAt_const)
public def exponents (j : Fin (count ι)) := D.weight ((index ι).symm j).1
public def initial (p : α) := (D.fixed p,split (D.moving p))
public def current (x : Point α) := monomials D.exponents (D.initial x.1) (C.log x)
theorem real_flow (x : Point α) : D.current x = (D.fixed x.1,split (D.flow x.1 (C.log x))) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [current,monomials,initial,exponents,split,flow,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,sub_zero,zero_add,ite_mul]
theorem current_limit : Tendsto D.current U.tested (𝓝 (D.point,0)) := by
  have h := D.fixed_limit.prodMk_nhds (continuous_split.continuousAt.tendsto.comp D.flow_limit)
  rw [split_zero] at h
  exact h.congr' (.of_forall fun x => (D.real_flow x).symm)
theorem current_join : ∀ᶠ x in U.tested, ∀ i, join (D.current x) i = C.value (D.term i) (project x) := by
  filter_upwards [D.recover] with x h i
  rw [real_flow,join_split]
  exact h i
end Profiles
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneProfiles
section -- module Hilbert16.Interior.ScenePrice
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base
variable {α ι : Type} [Fintype ι] {U : Generic α} {C : Clock U} {f : ι → ScalarAt α}
namespace Scheme
variable (S : Scheme C f) (i : ι)
public def numerator (p : α) := (S.output i).coefficient p (C.center p)
public def amount (p : α) := ‖S.numerator i p‖
public def phase (p : α) := S.numerator i p / S.amount i p
theorem amount_pos (ha : ∀ᶠ z in U.base, f i z ≠ 0) :
    ∀ᶠ z in U.base, 0 < S.amount i z.1 := by
  filter_upwards [ha,S.formula] with z h he
  refine norm_pos_iff.mpr fun hn => h ?_
  rw [he i,Clock.value,Term.eval,show (S.output i).coefficient _ _ = 0 from hn,zero_mul,zero_mul]
theorem phase_limit (ha : ∀ᶠ z in U.base, f i z ≠ 0) :
    ∃ v, v ≠ 0 ∧ Tendsto (fun z : Line α => S.phase i z.1) U.line (𝓝 v) := by
  have hn : Tendsto (fun z : Line α => ‖S.phase i z.1‖) U.line (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(S.amount_pos i ha).filter_mono U.line_le] with x h
    rw [phase,norm_div,Complex.norm_real,Real.norm_of_nonneg h.le]
    exact (div_self h.ne').symm
  obtain ⟨v,hv,ht⟩ := norm_limit hn
  exact ⟨v,norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero),ht⟩
theorem gain_formula (ha : ∀ᶠ z in U.base, f i z ≠ 0) :
    ∀ᶠ x in U.tested, (C.offset (project x):ℂ) * f i (project x) =
      (↑(S.amount i x.1 * Real.exp ((((S.output i).weight:ℝ)+1)*C.log x)):ℂ) *
      (sign C.direction * S.phase i x.1 * S.shape (S.args (project x)) i) := by
  filter_upwards [U.from_base.eventually (S.amount_pos i ha),U.from_base.eventually S.formula,
    U.from_base.eventually C.positive] with x h he ht
  change 0 < C.τ (project x) at ht
  change 0 < S.amount i x.1 at h
  have h₁ : C.offset (project x) = sign C.direction*C.τ (project x) := by
    rw [Clock.τ,side_mul,← mul_assoc,sign_inv,one_mul]; rfl
  have h₂ : Real.exp ((((S.output i).weight:ℝ)+1)*C.log x) =
      C.τ (project x)^((S.output i).weight:ℝ) * C.τ (project x) := by
    rw [add_mul,one_mul,Real.exp_add,Clock.log,Real.exp_log ht,Real.rpow_def_of_pos ht,mul_comm (Real.log _)]
  rw [h₁,he i,h₂]
  change (↑(sign C.direction*C.τ (project x)):ℂ) *
      (S.numerator i x.1*↑(C.τ (project x)^((S.output i).weight:ℝ))*S.shape (S.args (project x)) i) = _
  simp only [phase,Complex.ofReal_mul]
  have := Complex.ofReal_ne_zero.mpr h.ne'
  field_simp
end Scheme
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.ScenePrice
section -- module Hilbert16.Interior.ScenePacket
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base Diagonal
variable {α ι : Type} [Fintype ι] {U : Generic α}
  {g : ScalarAt α} {f : ι → ScalarAt α} {p : ι → ℂ}
public structure Packet (U : Generic α) (g : ScalarAt α) (f : ι → ScalarAt α) (p : ι → ℂ) where
  clock : Clock U
  J : Type
  [finite : Fintype J]
  D : Profiles clock J
  amplitude : α → ℝ
  weight : ℚ
  shape : Space (J → ℂ) (Profiles.count J) → ι → ℂ
  unit : Space (J → ℂ) (Profiles.count J) → ℂ
  analytic_shape : AnalyticAt ℝ shape (D.point,0)
  analytic_unit : AnalyticAt ℝ unit (D.point,0)
  anchor : shape (D.point,0) = p
  active : unit (D.point,0) ≠ 0
  positive : ∀ᶠ x in U.tested, 0 < amplitude x.1
  coeff : ∀ᶠ x in U.tested, ∀ i, f i (project x) = shape (D.current x) i
  gain : ∀ᶠ x in U.tested, (clock.offset (project x):ℂ)*g (project x) =
    ↑(amplitude x.1*Real.exp ((weight:ℝ)*clock.log x)) * unit (D.current x)
public instance (P : Packet U g f p) : Fintype P.J := P.finite
theorem packet (hg : Expr U g) (hn : ∀ᶠ z in U.base, g z ≠ 0)
    (hf : ∀ i, Expr U (f i)) (hl : ∀ i, Tendsto (f i) U.line (𝓝 (p i))) :
    Nonempty (Packet U g f p) := by
  let F := fun j : Option ι => j.elim g f
  have hF : ∀ j, Controlled U (F j) := by rintro (_|j); exact hg.control; exact (hf _).control
  obtain ⟨C,_,S,hS⟩ := Scheme.complete hF (fun _ => 0)
  obtain ⟨v,hv,ht⟩ := S.phase_limit none hn
  let J := Option (S.J ⊕ ι)
  let phase : Term α := ⟨fun a _ => S.phase none a,0⟩
  let t := fun j : J => j.elim phase (Sum.elim S.input (fun i => S.output (some i)))
  let c := fun j : J => j.elim v (Sum.elim S.point (fun i => p i/S.shape S.point (some i)))
  have ha : ∀ j : J, Tendsto (C.value (t j)) U.line (𝓝 (c j)) := by
    rintro (_|i|i)
    · exact ht.congr' (.of_forall fun _ => by simp [t,phase,Clock.value,Term.eval])
    · exact S.converges i
    exact S.output_limit (i := some i) (hl i)
  have hb : ∀ j : J, (t j).weight ≠ 0 → c j = 0 := by
    rintro (_|i|i) he
    · exact (he rfl).elim
    · exact hS.1 i he
    exact hS.2 (some i) he _ (ha (some (.inr i)))
  let D : Profiles C J := ⟨t,c,ha,hb⟩
  let E := Space (J → ℂ) (Profiles.count J)
  let pick := fun (x : E) (i : S.J) => Profiles.join x (some (.inl i))
  have hp : pick (c,0) = S.point := by ext; simp [pick,Profiles.join_zero,c]
  let sh := fun (x : E) i => Profiles.join x (some (.inr i))*S.shape (pick x) (some i)
  let u := fun (x : E) => (sign C.direction:ℂ)*Profiles.join x none*S.shape (pick x) none
  have hj := analyticAt_pi_iff.mp (Profiles.analytic_join (c,0))
  have hk : AnalyticAt ℝ pick (c,0) := AnalyticAt.pi fun i => hj _
  have hL := analyticAt_pi_iff.mp (S.analytic.comp_of_eq hk hp)
  have hs := D.current_join
  have hu : ∀ᶠ x in U.tested, pick (D.current x) = S.args (project x) :=
    hs.mono fun _ h => funext fun i => h (some (.inl i))
  refine ⟨⟨C,J,D,S.amount none,(S.output none).weight+1,sh,u,
    AnalyticAt.pi (fun i => (hj _).mul (hL _)),(analyticAt_const.mul (hj none)).mul (hL none),
    ?_,?_,U.from_base.eventually (S.amount_pos none hn),?_,?_⟩⟩
  · change sh (c,0) = p
    funext i
    simp only [sh,Profiles.join_zero,hp]
    exact div_mul_cancel₀ _ (S.margin (some i))
  · change u (c,0) ≠ 0
    simp only [u,Profiles.join_zero,hp]
    have hn' : sign C.direction ≠ 0 := by unfold sign; split <;> norm_num
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hn') hv) (S.margin none)
  · filter_upwards [hs,hu,U.from_base.eventually S.formula] with x h₁ h₂ he i
    simp only [sh,h₁,h₂]
    exact he (some i)
  filter_upwards [hs,hu,S.gain_formula none hn] with x h₁ h₂ he
  have hc : C.value (D.term none) (project x) = S.phase none x.1 := by
    simp [D,t,phase,Clock.value,Term.eval,project]
  simp only [u,h₁,h₂,Rat.cast_add,Rat.cast_one,hc]
  exact he
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.ScenePacket
section -- module Hilbert16.Interior.SceneScalar
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar
variable {X : Type} {F : Ultrafilter X} {m : ℕ}
theorem real_limit {z : X → ℂ} {l : ℂ} (ht : Tendsto z F (𝓝 l))
    (hr : ∀ᶠ x in F, conj (z x) = z x) : conj l = l :=
  tendsto_nhds_unique ((Complex.continuous_conj.continuousAt.tendsto.comp ht).congr' hr) ht
theorem real_vector_limit {a : X → Coeff m} {n : Coeff m}
    (ht : Tendsto a F (𝓝 n)) (hr : ∀ᶠ x in F, RealVector (a x)) : RealVector n :=
  fun i => real_limit (tendsto_pi_nhds.mp ht i) (hr.mono fun _ h => h i)
theorem cast_re {a : ℂ} (ha : conj a = a) : (a.re:ℂ) = a := by
  refine Complex.ext rfl ?_
  have h := congrArg Complex.im ha
  simp only [Complex.conj_im] at h
  simp only [Complex.ofReal_im]
  linarith
theorem real_active {a : ℂ} (ha : conj a = a) (hn : a ≠ 0) : a.re ≠ 0 :=
  Complex.ofReal_ne_zero.mp (by rw [cast_re ha]; exact hn)
theorem real_derivative {f : ℂ → ℂ} {t : ℝ} {v : ℂ} (h : HasDerivAt f v (t:ℂ))
    (hr : ∀ t : ℝ, conj (f t) = f t) : (v.re:ℂ) = v := by
  have he := h.real_of_complex.ofReal_comp
  have hh : (fun s : ℝ => (↑(f s).re:ℂ)) = fun s : ℝ => f s := funext fun s => cast_re (hr s)
  rw [hh] at he
  exact he.unique h.comp_ofReal
public def quotient (b : ℂ) (a d : Coeff m) (z : ℂ) := b * poly a z / poly d z
theorem quotient_simple {b : ℂ} {a d : Coeff m} {y : ℝ} (hb : conj b = b)
    (ha : RealVector a) (hd : RealVector d) (hn : b ≠ 0) (hv : poly d y ≠ 0)
    (hz : poly a y ≠ 0 ∨ deriv (poly a) y ≠ 0) :
    (quotient b a d y).re ≠ 0 ∨ deriv (fun z : ℝ => (quotient b a d z).re) y ≠ 0 := by
  have hr (t : ℝ) : conj (quotient b a d t) = quotient b a d t := by simp [quotient,hb,ha.eval,hd.eval]
  by_cases h : poly a y = 0
  swap
  · exact .inl (real_active (hr y) (div_ne_zero (mul_ne_zero hn h) hv))
  have he := ((at_poly a (y:ℂ)).differentiableAt.hasDerivAt.const_mul b).div
    (at_poly d (y:ℂ)).differentiableAt.hasDerivAt hv
  have hd' : HasDerivAt (quotient b a d) (b * deriv (poly a) y / poly d y) (y:ℂ) :=
    he.congr_deriv (by simp only [h,mul_zero,zero_mul,sub_zero]; field_simp)
  right
  rw [hd'.real_of_complex.deriv]
  refine Complex.ofReal_ne_zero.mp ?_
  rw [real_derivative hd' hr]
  exact div_ne_zero (mul_ne_zero hn (hz.resolve_left (not_not.mpr h))) hv
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneScalar
section -- module Hilbert16.Interior.SceneQuotient
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Diagonal Dulac
variable {α ι : Type} [Fintype ι] {U : Generic α}
  {g : ScalarAt α} {f : ι → ScalarAt α} {p : ι → ℂ} {m : ℕ}
theorem Packet.real (B : Packet U g f p) (hr : ∀ᶠ z in U.line, conj (g z) = g z) :
    conj (B.unit (B.D.point,0)) = B.unit (B.D.point,0) := by
  have h := B.analytic_unit.continuousAt.tendsto.comp B.D.current_limit
  refine real_limit (F := U.filter) (h.mono_left U.tested_le) ?_
  filter_upwards [show ∀ᶠ x in U.filter, conj (g (project x)) = g (project x) from hr,
    B.positive.filter_mono U.tested_le,B.gain.filter_mono U.tested_le] with x hr ha he
  have hc := congrArg conj he
  simp only [map_mul,Complex.conj_ofReal,hr] at hc
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_pos ha (Real.exp_pos _)).ne') (hc.symm.trans he)
namespace Field
variable (A : Field U m)
public def baseGain (z : Line α) := A.gain z/A.clock.offset z
theorem baseGain_ne : ∀ᶠ z in U.base, A.baseGain z ≠ 0 :=
  (A.active.and A.clock.valid).mono fun _ h => div_ne_zero h.1 (Complex.ofReal_ne_zero.mpr h.2)
theorem baseGain_real : ∀ᶠ z in U.line, conj (A.baseGain z) = A.baseGain z := by
  filter_upwards [A.real] with z h
  simp [baseGain,h.1]
public def coeffs (i : Bool × Fin (m+1)) (z : Line α) := if i.1 then A.num z i.2 else A.den z i.2
variable {A}
public def Node.coeffs (N : A.Node) (i : Bool × Fin (m+1)) := if i.1 then N.n i.2 else N.d i.2
theorem Node.packet (N : A.Node) : Nonempty (Packet U A.baseGain A.coeffs N.coeffs) := by
  refine Scene.packet (A.hg.div A.clock.expr_offset.expr) A.baseGain_ne ?_ ?_
  · rintro ⟨b,i⟩
    cases b
    · exact A.hd i
    exact A.hn i
  rintro ⟨b,i⟩
  cases b
  · exact tendsto_pi_nhds.mp N.den_limit i
  exact tendsto_pi_nhds.mp N.num_limit i
end Field
namespace Packet
variable {A : Field U m} {N : A.Node} (B : Packet U A.baseGain A.coeffs N.coeffs)
public abbrev W := Space (B.J → ℂ) (Profiles.count B.J)
public def array (b : Bool) (w : B.W) (i : Fin (m+1)) := B.shape w (b,i)
public def kernel (w : B.W × ℝ) := (quotient (B.unit w.1) (B.array true w.1) (B.array false w.1) w.2).re
theorem array_num : B.array true (B.D.point,0) = N.n := funext fun i => congrFun B.anchor (true,i)
theorem array_den : B.array false (B.D.point,0) = N.d := funext fun i => congrFun B.anchor (false,i)
theorem analytic_kernel : AnalyticAt ℝ B.kernel ((B.D.point,0),N.y) := by
  let x : B.W × ℝ := ((B.D.point,0),N.y)
  have h (b) : AnalyticAt ℝ (B.array b) x.1 := AnalyticAt.pi fun i => analyticAt_pi_iff.mp B.analytic_shape (b,i)
  have ht : AnalyticAt ℝ (fun w : B.W × ℝ => (w.2:ℂ)) x := (Complex.ofRealCLM.analyticAt _).comp analyticAt_snd
  have hf (b) : AnalyticAt ℝ (fun w : B.W × ℝ => poly (B.array b w.1) w.2) x :=
    ((analytic_poly _).restrictScalars (𝕜 := ℝ)).comp (((h b).comp analyticAt_fst).prod ht)
  have hd : poly (B.array false x.1) x.2 ≠ 0 := by unfold x; rw [array_den]; exact N.regular
  exact (Complex.reCLM.analyticAt _).comp
    (((B.analytic_unit.comp_of_eq (analyticAt_fst (p := x)) rfl).mul (hf true)).div (hf false) hd)
theorem regular_kernel (h : poly N.n N.y ≠ 0 ∨ deriv (poly N.n) N.y ≠ 0) :
    B.kernel ((B.D.point,0),N.y) ≠ 0 ∨ Root.slope B.kernel ((B.D.point,0),N.y) ≠ 0 := by
  have hn := real_vector_limit N.num_limit (A.real.mono fun _ h => h.2.1)
  have hd := real_vector_limit N.den_limit (A.real.mono fun _ h => h.2.2)
  simpa only [Root.slope,kernel,array_num,array_den] using
    (quotient_simple (B.real A.baseGain_real) hn hd B.active N.regular h)
end Packet
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneQuotient
section -- module Hilbert16.Interior.SceneKernel
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Diagonal Dulac
variable {α : Type} {U : Generic α} {V : α → Plane → Plane} {m : ℕ}
  {A : Field U m} {N : A.Node} (B : Packet U A.baseGain A.coeffs N.coeffs)
theorem Field.Node.valid (N : A.Node) : ∀ᶠ x in U.tested, A.valid (project x) (A.state.sample x) := by
  have hd : Tendsto (A.den ∘ project) U.tested (𝓝 N.d) :=
    tendsto_pi_nhds.mpr fun i => (A.hd i).lim (tendsto_pi_nhds.mp N.den_limit i)
  have h := (analytic_poly (N.d,(N.y:ℂ))).continuousAt.tendsto.comp
    (hd.prodMk_nhds (Complex.continuous_ofReal.continuousAt.tendsto.comp (A.state.track.lift N.state_limit)))
  exact h.eventually_ne N.regular
public def Packet.price (x : Point α) := B.amplitude x.1*Real.exp ((B.weight:ℝ)*B.clock.log x)
theorem Packet.equation (h : A.trueFor V) :
    ∀ᶠ x in U.tested, (V x.1 x.2).1 ≠ 0 ∧ speed A.state.sample x (V x.1 x.2) =
      B.price x*B.kernel (B.D.current x,A.state.sample x)*speed B.clock.log x (V x.1 x.2) := by
  filter_upwards [Scene.equation.log h N.valid,A.clock.log_deriv,B.clock.log_deriv,
    B.coeff,B.gain,U.from_base.eventually A.clock.valid,U.from_base.eventually B.clock.valid]
    with x h ho ht he hg ha hb
  let z := project x
  let v := V x.1 x.2
  let y := A.state.sample x
  let w := B.D.current x
  have hn : A.num z = B.array true w := funext fun i => he (true,i)
  have hd : A.den z = B.array false w := funext fun i => he (false,i)
  have hp : ↑(B.clock.offset z/A.clock.offset z)*A.value z y =
      (B.price x:ℂ)*quotient (B.unit w) (B.array true w) (B.array false w) y := by
    unfold Field.value quotient
    rw [← hn,← hd,Complex.ofReal_div]
    change (B.clock.offset z:ℂ)*(A.gain z/A.clock.offset z) = (B.price x:ℂ)*B.unit w at hg
    linear_combination (poly (A.num z) y / poly (A.den z) y)*hg
  have hq : (B.clock.offset z/A.clock.offset z)*(A.value z y).re = B.price x*B.kernel (w,y) := by
    simpa only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,kernel] using
      congrArg Complex.re hp
  refine ⟨h.1,?_⟩
  rw [h.2,ho.2,ht.2]
  change (A.value z y).re*(v.1/A.clock.offset z) = B.price x*B.kernel (w,y)*(v.1/B.clock.offset z)
  rw [← hq]
  change B.clock.offset z ≠ 0 at hb
  field_simp
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneKernel
section -- module Hilbert16.Interior.SceneRatios
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Scalar Dulac
variable {α : Type} {U : Generic α} {V : α → Plane → Plane} {m : ℕ}
  {a : Line α → Coeff m} {D : Coordinate U} {i : Fin (m+1)}
public def extra (a : Coeff m) (i k : Fin (m+1)) := if k = i then 0 else a k/a i
public def exponent (i k : Fin (m+1)) := (k.val:ℤ)-i.val
public def relative (a : Coeff m) (i k : Fin (m+1)) (u : ℂ) := extra a i k*u^(exponent i k)
public def correction (a : Coeff m) (i : Fin (m+1)) (u : ℂ) := 1+∑ k, relative a i k u
theorem expr_extra (ha : ∀ k, Expr U (fun z => a z k)) (i k) : Expr U (fun z => extra (a z) i k) := by
  unfold extra
  split
  · exact Expr.const U 0
  exact (ha k).div (ha i)
theorem relative_eq (a : Coeff m) (i k : Fin (m+1)) (hk : k ≠ i) {u : ℂ} (hu : u ≠ 0) :
    relative a i k u = dilate a u k / dilate a u i := by
  simp only [relative,extra,if_neg hk,exponent,zpow_sub₀ hu,zpow_natCast,dilate,div_mul_div_comm]
theorem poly_correct (a : Coeff m) (i : Fin (m+1)) (hi : a i ≠ 0) {u : ℂ} (hu : u ≠ 0) :
    poly a u = dilate a u i * correction a i u := by
  have hn : dilate a u i ≠ 0 := mul_ne_zero hi (pow_ne_zero _ hu)
  have he (k) : dilate a u k = (if k = i then dilate a u i else 0) + dilate a u i*relative a i k u := by
    by_cases h : k = i
    · simp [h,relative,extra]
    simp only [if_neg h,zero_add,relative_eq a i k h hu,mul_div_cancel₀ _ hn]
  change ∑ k, dilate a u k = _
  rw [Finset.sum_congr rfl (fun k _ => he k),Finset.sum_add_distrib,← Finset.mul_sum]
  simp [correction,mul_add]
namespace Dominant
variable (h : Dominant D a i) (ha : ∀ k, Expr U (fun z => a z k))
include h ha
theorem small (k : Fin (m+1)) :
    Tendsto (fun x => relative (a (project x)) i k (D.sample x)) U.tested (𝓝 0) := by
  have he : Track U (fun x => relative (a (project x)) i k (D.sample x)) := by
    have hv := (expr_extra ha i k).control.trace.track.cmul ((D.track.zpow (exponent i k)).cast)
    convert hv using 1
    ext x
    simp only [relative,Pi.mul_apply,Function.comp_apply,Complex.ofReal_zpow]
  refine he.lift_complex ?_
  by_cases hk : k = i
  · simp only [relative,extra,if_pos hk,zero_mul]; exact tendsto_const_nhds
  refine (h.2 k hk).congr' (D.nonzero.mono fun x hx => ?_)
  exact (relative_eq _ _ _ hk (Complex.ofReal_ne_zero.mpr hx)).symm
theorem unit_limit :
    Tendsto (fun x => correction (a (project x)) i (D.sample x)) U.tested (𝓝 1) := by
  have he := tendsto_finsetSum Finset.univ (fun k _ => h.small ha k)
  simpa only [Finset.sum_const_zero,add_zero,correction] using he.const_add 1
theorem valid : ∀ᶠ x in U.tested, poly (a (project x)) (D.sample x) ≠ 0 := by
  filter_upwards [(h.unit_limit ha).eventually_ne one_ne_zero,U.from_base.eventually h.1,D.nz] with x he hi hn
  have hv := Complex.ofReal_ne_zero.mpr hn
  rw [poly_correct _ _ hi hv]
  exact mul_ne_zero (mul_ne_zero hi (pow_ne_zero _ hv)) he
end Dominant
namespace Monomial
variable (W : Monomial U V)
public def cost (z : Line α) := W.A.baseGain z*W.A.num z W.i/W.A.den z W.k
public def power := exponent W.k W.i-1
theorem expr_cost : Expr U W.cost :=
  ((W.A.hg.div W.A.clock.expr_offset.expr).mul (W.A.hn _)).div (W.A.hd _)
theorem cost_ne : ∀ᶠ z in U.base, W.cost z ≠ 0 := by
  filter_upwards [W.A.baseGain_ne,W.hn.1,W.hd.1] with x hg hn hd
  exact div_ne_zero (mul_ne_zero hg hn) hd
theorem relative_value :
    ∀ᶠ x in U.tested, let z := project x; let u := W.A.state.sample x
      W.A.value z u / (u*W.A.clock.offset z:ℝ) =
        W.cost z*(u:ℂ)^W.power * (correction (W.A.num z) W.i u / correction (W.A.den z) W.k u) := by
  filter_upwards [U.from_base.eventually W.hn.1,U.from_base.eventually W.hd.1,W.A.state.nz] with x hn hd hu
  have he := Complex.ofReal_ne_zero.mpr hu
  simp only [Field.value,poly_correct _ _ hn he,poly_correct _ _ hd he,cost,Field.baseGain,power,
    exponent,zpow_sub₀ he,zpow_natCast,zpow_one,Complex.ofReal_mul,dilate,div_eq_mul_inv,mul_inv_rev]
  ring
end Monomial
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneRatios
section -- module Hilbert16.Interior.SceneInvariant
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Hilbert16.Interior.Scene
open Diagonal
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
  {r : Fin n → ℚ} {l : ℚ} {b : Space Q n → ℝ} {p : Q} {a : Space Q n}
omit [NormedSpace ℝ Q] in
theorem profiles_between {δ s t u : ℝ} (h : u ∈ Icc s t)
    (hs : monomials r a s ∈ closedBall (p,0) δ) (ht : monomials r a t ∈ closedBall (p,0) δ) :
    monomials r a u ∈ closedBall (p,0) δ := by
  have hd := (dist_nonneg.trans (mem_closedBall.mp hs))
  simp only [mem_closedBall,Prod.dist_eq,monomials,dist_zero_right,max_le_iff,
    pi_norm_le_iff_of_nonneg hd,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] at hs ht ⊢
  refine ⟨hs.1,fun i => ?_⟩
  rcases le_total 0 (r i:ℝ) with hi|hi
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2 hi))
      (abs_nonneg _)).trans (ht.2 i)
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h.1 hi))
    (abs_nonneg _)).trans (hs.2 i)
theorem invariant_at (D : Correction r l b p) : ∃ R : Space Q n → ℝ, ∀ᶠ w in 𝓝 (p,0),
    ∀ a t, monomials r a t = w → D.invariant 1 a t = R a := by
  classical
  obtain ⟨δ,hd,h⟩ := Metric.mem_nhds_iff.mp D.near
  let K := closedBall (p,(0:Amplitudes n)) (δ/2)
  have hK : ∀ w ∈ K, D.At w := fun _ hw => h (closedBall_subset_ball (half_lt_self hd) hw)
  have hh (a : Space Q n) {s t : ℝ} (hs : monomials r a s ∈ K) (ht : monomials r a t ∈ K) :
      D.invariant 1 a s = D.invariant 1 a t := by
    rcases lt_trichotomy s t with hl|rfl|hl
    · exact (D.constant hl (fun _ hu => hK _ (profiles_between hu hs ht)) 1 t (right_mem_Icc.mpr hl.le)).symm
    · rfl
    exact D.constant hl (fun _ hu => hK _ (profiles_between hu ht hs)) 1 s (right_mem_Icc.mpr hl.le)
  let t := fun a => Classical.epsilon (fun t => monomials r a t ∈ K)
  refine ⟨fun a => D.invariant 1 a (t a),?_⟩
  filter_upwards [closedBall_mem_nhds (p,(0:Amplitudes n)) (half_pos hd)] with w hw a s hs
  exact hh a (hs.symm ▸ hw) (Classical.epsilon_spec (show ∃ t, monomials r a t ∈ K from ⟨s,hs.symm ▸ hw⟩))
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneInvariant
section -- module Hilbert16.Interior.SceneIdentity
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior
open Dulac
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (D : Frame P)
namespace Frame
public def current (w : (P × Plane) × Plane) := (w.1.1,w.2)
theorem analytic_current (w : (P × Plane) × Plane) : AnalyticAt ℝ current w :=
  (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
public def centered : Frame (P × Plane) where
  region := both (D.region.pull Prod.fst (fun _ => analyticAt_fst)) (D.region.pull current analytic_current)
  t w := D.t (current w)
  z w := D.z (current w) - D.z w.1
  analytic_t w h := (D.analytic_t _ ((mem_both _ _ _).mp h).2).comp (analytic_current w)
  analytic_z w h := ((D.analytic_z _ ((mem_both _ _ _).mp h).2).comp (analytic_current w)).sub
    ((D.analytic_z _ ((mem_both _ _ _).mp h).1).comp analyticAt_fst)
theorem center_derivative (p : P) (x y : Plane) :
    fderiv ℝ (D.centered.state (p,x)) y = fderiv ℝ (D.state p) y := by
  change fderiv ℝ (fun y => D.state p y-D.state p x) y = _
  rw [fderiv_sub_const]
variable {D}
theorem Regular.centered {p : P} {V : Plane → Plane} {S : Set Plane} (h : D.Regular p V S)
    {x : Plane} (hx : x ∈ S) : D.centered.Regular (p,x) V S := by
  refine ⟨h.open_U,fun y hy => (mem_both _ _ _).mpr ⟨h.sub _ hx,h.sub _ hy⟩,h.av,h.inc,fun y hy => ?_⟩
  rw [center_derivative]
  exact h.transverse _ hy
end Frame
namespace Bridge.Framed
variable {D} [FiniteDimensional ℝ P]
theorem centered (h : Framed D) : Framed D.centered := by
  have k (U : Set ((P × Plane) × Plane)) : Formula U Frame.current := Code.first.fst.pair Code.second
  have hj (x) (hx : x ∈ D.centered.region.U) := (mem_both _ _ _).mp hx
  exact ⟨(h.region.pull (ha := fun _ => analyticAt_fst) Code.first).both
    (h.region.pull (ha := Frame.analytic_current) (k _)),h.t.comp (k _) (fun x hx => (hj x hx).2),
    (h.z.comp (k _) (fun x hx => (hj x hx).2)).sub (h.z.comp Code.first (fun x hx => (hj x hx).1))⟩
theorem center_input (h : Framed D) : Formula (Prod.fst '' D.centered.region.U) D.z :=
  h.z.mono (by rintro _ ⟨x,hx,rfl⟩; exact ((mem_both _ _ _).mp hx).1)
end Bridge.Framed
namespace Scene
public def zeroBox : Box ℝ 0 :=
  ⟨⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩,false,false,1,zero_lt_one,fun _ => 0⟩
theorem identity_transfer [FiniteDimensional ℝ P] {M : Set Bridge.Atom} (hM : Bridge.Supply M)
    (hD : Bridge.Framed D) :
    ∃ T : Terminal P, Bridge.WrittenEntry M T.entry ∧ ∀ p V S x y, D.Regular p V S →
      (∀ q ∈ S, fderiv ℝ (D.state p) q (V q) = 0) → T.entry.test p V S x y := by
  obtain ⟨O,K,ρ,A,ho,hm,hc⟩ := hM.box (pack ℝ) zeroBox (p := 0)
    ⟨fun i => Fin.elim0 i,1,by simp [zeroBox]⟩ analyticAt_const
  let L : Box.Label P ℝ 0 := ⟨zeroBox,O,_,_,_,A,D.centered,fun _ => (0,0,0),fun _ _ => analyticAt_const⟩
  refine ⟨.small (pack ℝ) 0 L,Bridge.small L hD.centered (.const _) hm hc,fun p V S x y h hv => ?_⟩
  have hz (u : Plane) : ‖L.B.X (L.g (p,x)) (L.D.time (p,x) u)‖ < L.A.cap := by
    rw [show L.B.X _ _ = 0 from Subsingleton.elim _ _,norm_zero]
    exact A.pos
  refine ⟨?_,ho,?_,hz x,hz y,?_⟩
  · refine fun u hu => ⟨h.centered hu,fun q hq _ => ?_⟩
    simp only [L,Frame.center_derivative,hv q hq,Box.gain,zero_mul]
  · have he : L.peakGain p x y = 0 := by simp [Box.Label.peakGain,Box.amount,Box.gain,L]
    change zeroBox.Gains (L.D.length (p,x) (x,y)) (L.peakGain p x y) A.cap
    rw [he]
    exact zeroBox.gains_of_zero A.pos
  change |D.state p x-D.state p x| < A.cap
  simpa only [sub_self,abs_zero] using A.pos
end Scene
end Hilbert16.Interior
end
end -- module Hilbert16.Interior.SceneIdentity
section -- module Hilbert16.Interior.SceneConstant
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac
variable {d : ℕ} {U : Generic (RegularField d)} (S : Stationary U RegularField.V)
theorem Stationary.still : ∀ᶠ x in U.tested, (x.1.V x.2).1 ≠ 0 ∧ speed S.A.state.sample x (x.1.V x.2) = 0 := by
  have hv := (Track.poly S.A.hd S.A.state.track).lift_nonzero S.valid
  have hh := equation.log S.motion hv
  filter_upwards [hh,U.from_base.eventually S.vanishes] with x hh h
  exact ⟨hh.1,by simpa [Field.value,Scalar.poly,h] using hh.2⟩
include S in
theorem Stationary.covered : covered U := by
  intro M hM
  let D := S.A.state
  let C := S.A.clock
  obtain ⟨A⟩ := C.represent_log.pair D.represent
  obtain ⟨b,hb⟩ := C.orientation (S.still.mono fun _ h => h.1)
  have h : ∀ᶠ x in U.tested, (x.1.V x.2).1 ≠ 0 ∧ A.agrees x ∧
      0 < speed C.log x (oriented b x.1.V x.2) ∧ transverse C.log D.sample x ∧
      speed D.sample x (oriented b x.1.V x.2) = 0 := by
    filter_upwards [S.still,A.exactAt,hb,Coordinate.cross C D] with x h₁ h₂ h₃ h₄
    refine ⟨h₁.1,h₂,h₃,h₄,?_⟩
    cases b <;> simp [oriented,speed_neg,D,h₁.2]
  obtain ⟨I,hi⟩ := U.patch h
  refine ⟨I.test,I.decides,I.supports,⟨A.param,A.pick,fun a x hx => (hi a x (interior_subset hx)).1,
    fun P g => ?_⟩⟩
  obtain ⟨T,hw,hT⟩ := identity_transfer (A.frame g) hM (A.framed g)
  refine ⟨1,fun _ => T,fun _ => hw,fun a p hp x y _ => ?_⟩
  let J := interior (region I.test a)
  have hj := fun q (hq : q ∈ J) => (hi a q (interior_subset hq)).2
  have he := fun q hq => (hj q hq).1
  have hR : (A.frame g).Regular p (oriented b a.V) J :=
    A.regular g hp isOpen_interior he (fun q _ => analytic_oriented a b q)
      (fun q hq => (hj q hq).2.1) (fun q hq => (hj q hq).2.2.1)
  have hv : ∀ q ∈ J, fderiv ℝ ((A.frame g).state p) q (oriented b a.V q) = 0 := by
    intro q hq
    rw [(A.derivative g hp isOpen_interior he hq _).2]
    exact (hj q hq).2.2.2
  refine ⟨J,Subset.rfl,0,?_⟩
  cases b
  · exact .inr (hT _ _ _ y x hR hv)
  exact .inl (hT _ _ _ x y hR hv)
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneConstant
section -- module Hilbert16.Interior.SceneCover
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac
variable {d : ℕ} {U : Generic (RegularField d)} {t z : Point (RegularField d) → ℝ} {b : Bool}
public structure LocalFrame (U : Generic (RegularField d)) (t z : Point (RegularField d) → ℝ) (b : Bool) : Prop where
  clock : Realized U t
  state : Realized U z
  vertical : ∀ᶠ x in U.tested, (x.1.V x.2).1 ≠ 0
  inc : ∀ᶠ x in U.tested, 0 < speed t x (oriented b x.1.V x.2)
  cross : ∀ᶠ x in U.tested, transverse t z x
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
public structure OnFrame (t z : Point (RegularField d) → ℝ) (D : Frame P) (p : P) (a : RegularField d)
    (S : Set Plane) : Prop where
  time : ∀ x ∈ S, D.time p x = t (a,x)
  state : ∀ x ∈ S, D.state p x = z (a,x)
  dt : ∀ x ∈ S, ∀ v, fderiv ℝ (D.time p) x v = speed t (a,x) v
  dz : ∀ x ∈ S, ∀ v, fderiv ℝ (D.state p) x v = speed z (a,x) v
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
theorem LocalFrame.cover {M : Set Bridge.Atom} (H : LocalFrame U t z b) (q : RegularField d → Q) {ok : Point (RegularField d) → Prop}
    (he : ∀ᶠ x in U.tested, ok x)
    (ht : ∀ (P : FiniteSpace) (D : Frame P.X) (g : P.X →L[ℝ] Q), Bridge.Framed D →
      ∃ T : Terminal P.X, Bridge.WrittenEntry M T.entry ∧
      ∀ a p S, g p = q a → D.Regular p (oriented b a.V) S → OnFrame t z D p a S →
      (∀ x ∈ S, ok (a,x)) → ∀ x y, Surface.Runs (oriented b a.V) S x y →
        T.entry.test p (oriented b a.V) S x y) : coveredOn M U := by
  obtain ⟨A⟩ := H.clock.pair H.state
  obtain ⟨I,hi⟩ := U.patch (H.vertical.and (A.exactAt.and (H.inc.and (H.cross.and he))))
  let W := A.param.X × Q
  refine ⟨I.test,I.decides,I.supports,⟨pack W,fun a => (A.pick a,q a),
    fun a x hx => (hi a x (interior_subset hx)).1,fun P g => ?_⟩⟩
  let k : P.X →L[ℝ] A.param.X := (ContinuousLinearMap.fst ℝ _ _).comp g
  let l : P.X →L[ℝ] Q := (ContinuousLinearMap.snd ℝ _ _).comp g
  obtain ⟨T,hw,hT⟩ := ht P (A.frame k) l (A.framed k)
  refine ⟨1,fun _ => T,fun _ => hw,fun a p hp x y hr => ?_⟩
  let J := interior (region I.test a)
  have hk : k p = A.pick a := congrArg Prod.fst hp
  have hl : l p = q a := congrArg Prod.snd hp
  have hj := fun u (hu : u ∈ J) => (hi a u (interior_subset hu)).2
  have he (u) (hu : u ∈ J) : A.agrees (a,u) := (hj u hu).1
  have hR : (A.frame k).Regular p (oriented b a.V) J :=
    A.regular k hk isOpen_interior he (fun u _ => analytic_oriented a b u)
      (fun u hu => (hj u hu).2.1) (fun u hu => (hj u hu).2.2.1)
  have hF : OnFrame t z (A.frame k) p a J :=
    ⟨fun u hu => (A.matched k hk (he u hu)).2.1,fun u hu => (A.matched k hk (he u hu)).2.2,
      fun _ hu v => (A.derivative k hk isOpen_interior he hu v).1,
      fun _ hu v => (A.derivative k hk isOpen_interior he hu v).2⟩
  have h := hT a p J hl hR hF (fun u hu => (hj u hu).2.2.2)
  refine ⟨J,Subset.rfl,0,?_⟩
  cases b
  · exact .inr (h y x (Assembly.reverse_run hr))
  exact .inl (h x y hr)
theorem orient_speed {x : Point (RegularField d)} {u : ℝ}
    (h : speed z x (x.1.V x.2) = u*speed t x (x.1.V x.2)) (b : Bool) :
    speed z x (oriented b x.1.V x.2) = u*speed t x (oriented b x.1.V x.2) := by
  cases b
  · simp [oriented,speed_neg,h]
  exact h
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneCover
section -- module Hilbert16.Interior.SceneLayers
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Hilbert16.Interior.Scene
open Diagonal
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n : ℕ}
theorem near_box {p : Q} {ok : KernelArg Q n → Prop} (h : ∀ᶠ w in 𝓝 (p,0,0), ok w) :
    ∃ (O : Domain Q) (K : Set Q) (ρ : ℝ), p ∈ O.U ∧ O.U ⊆ K ∧ IsCompact K ∧ 0 < ρ ∧
      ∀ w ∈ K ×ˢ closedBall 0 ρ ×ˢ Icc (-ρ) ρ, ok w := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨O,ho,hs⟩ := inner_domain (closedBall_mem_nhds p (half_pos hr))
  refine ⟨O,closedBall p (r/2),r/2,ho,hs,isCompact_closedBall ..,half_pos hr,fun w hw => h ?_⟩
  rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,dist_zero_right w.2.2,Real.norm_eq_abs]
  exact ⟨(mem_closedBall.mp hw.1).trans_lt (half_lt_self hr),
    (mem_closedBall.mp hw.2.1).trans_lt (half_lt_self hr),(abs_le.mpr hw.2.2).trans_lt (half_lt_self hr)⟩
theorem local_box (B : Box Q n) {p : Q} (h : AnalyticAt ℝ B.f (p,0,0)) :
    ∃ (O : Domain Q) (K : Set Q) (ρ : ℝ), 0 < ρ ∧ p ∈ O.U ∧ Nonempty (B.Kit O K ρ ρ) := by
  obtain ⟨O,K,ρ,ho,hs,hk,hρ,ha⟩ := near_box h.eventually_analyticAt
  exact ⟨O,K,ρ,hρ,ho,B.kit O hk hs hρ hρ ha⟩
theorem local_root (B : Damped Q n) {p : Q} (h : AnalyticAt ℝ B.f (p,0,0))
    (hu : AnalyticAt ℝ B.unit (p,0)) (hp : 0 < B.unit (p,0)) :
    ∃ (O : Domain Q) (K : Set Q) (ρ : ℝ), 0 < ρ ∧ p ∈ O.U ∧ Nonempty (B.Kit O K ρ ρ) := by
  have ht : ContinuousAt (fun w : KernelArg Q n => (w.1,w.2.1)) (p,0,0) := by fun_prop
  obtain ⟨O,K,ρ,ho,hs,hk,hρ,ha⟩ := near_box (h.eventually_analyticAt.and
    (ht.tendsto.eventually (hu.eventually_analyticAt.and (hu.continuousAt (Ioi_mem_nhds hp)))))
  have hi (v) (hv : v ∈ K ×ˢ closedBall (0:Amplitudes n) ρ) :=
    (ha (v.1,v.2,0) ⟨hv.1,hv.2,neg_nonpos.mpr hρ.le,hρ.le⟩).2
  exact ⟨O,K,ρ,hρ,ho,B.kit O hk hs hρ hρ
    ⟨fun w hw => (ha w hw).1,fun v hv => (hi v hv).1,fun v hv => (hi v hv).2.le⟩⟩
public def direction (u : ℚ) := decide (u < 0)
theorem direction_rate (u : ℚ) : rate (direction u) |(u:ℝ)| = u := by
  by_cases h : u < 0
  · simp [direction,rate,h,abs_of_neg (show (u:ℝ) < 0 by exact_mod_cast h)]
  simp [direction,rate,h,abs_of_nonneg (show (0:ℝ) ≤ u by exact_mod_cast le_of_not_gt h)]
public def profile (r : Fin n → ℚ) (hr : ∀ i, r i ≠ 0) : Profile n :=
  ⟨fun i => direction (r i),fun i => |(r i:ℝ)|,fun i => abs_pos.mpr (by exact_mod_cast hr i)⟩
public def box (r : Fin n → ℚ) (hr : ∀ i, r i ≠ 0) (l : ℚ) (f : KernelArg Q n → ℝ) : Box Q n where
  layers := profile r hr
  weighted := decide (l ≠ 0)
  start := direction l
  lam := if l = 0 then 1 else |(l:ℝ)|
  pos := by split; exact zero_lt_one; rename_i h; exact abs_pos.mpr (by exact_mod_cast h)
  f := f
omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
theorem box_r (r : Fin n → ℚ) (hr) (l : ℚ) (f : KernelArg Q n → ℝ) :
    (box r hr l f).r = |(l:ℝ)| := by by_cases h : l = 0 <;> simp [box,Box.r,h]
omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
theorem box_X (r : Fin n → ℚ) (hr) (l : ℚ) (f : KernelArg Q n → ℝ) (v : Space Q n) (b t : ℝ) :
    (box r hr l f).X (v.1,v.2,b) t = (monomials r v t).2 := by
  funext i
  simp only [box,Box.X,profile,wave,direction_rate,monomials]
omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
theorem box_gain (r : Fin n → ℚ) (hr) (l : ℚ) (f : KernelArg Q n → ℝ) (v : Space Q n) (b t : ℝ) :
    (box r hr l f).gain (v.1,v.2,b) t = b*Real.exp ((l:ℝ)*t) := by
  rw [Box.gain,box_r]
  simp only [box,wave,direction_rate]
theorem profile_grid (r : Fin n → ℚ) (hr) : Bridge.listed (profile r hr) :=
  fun i => ⟨|r i|,by simp [profile]⟩
omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
theorem box_grid (r : Fin n → ℚ) (hr) (l : ℚ) (f : KernelArg Q n → ℝ) :
    Bridge.ordinary (box r hr l f) := by
  refine ⟨profile_grid r hr,?_⟩
  by_cases h : l = 0
  · exact ⟨1,by simp [box,h]⟩
  exact ⟨|l|,by simp [box,h]⟩
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneLayers
section -- module Hilbert16.Interior.SceneTest
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {d n : ℕ}
  {U : Generic (RegularField d)} {t z : Point (RegularField d) → ℝ} {b : Bool}
public def argument (B : Box Q n) (q : RegularField d → Box.Params Q n) (t z : Point (RegularField d) → ℝ)
    (x : Point (RegularField d)) : KernelArg Q n := ((q x.1).1,B.X (q x.1) (t x),z x)
omit [FiniteDimensional ℝ Q] in
theorem near_input {p : Q} {O : Domain Q} (ho : p ∈ O.U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w : KernelArg Q n in 𝓝 (p,0,0), w.1 ∈ O.U ∧ ‖w.2.1‖ < δ ∧ |w.2.2| < δ := by
  have ha : ContinuousAt (fun w : KernelArg Q n => ‖w.2.1‖) (p,0,0) := by fun_prop
  have hb : ContinuousAt (fun w : KernelArg Q n => |w.2.2|) (p,0,0) := by fun_prop
  exact (continuousAt_fst.tendsto.eventually (O.isOpen.mem_nhds ho)).and
    ((ha.tendsto.eventually_lt_const (by simpa using hδ)).and
    (hb.tendsto.eventually_lt_const (by simpa using hδ)))
theorem local_margin {X : Type} [TopologicalSpace X] {f : X → ℝ} {p : X}
    (h : ContinuousAt f p) (hn : f p ≠ 0) :
    ∃ m σ : ℝ, 0 < m ∧ |σ| = 1 ∧ ∀ᶠ x in 𝓝 p, m ≤ σ*f x := by
  rcases lt_or_gt_of_ne hn with h₀|h₀
  · refine ⟨-f p/2,-1,by linarith,by norm_num,?_⟩
    filter_upwards [h.tendsto.eventually_lt_const (show f p < f p/2 by linarith)] with x hx
    linarith
  refine ⟨f p/2,1,by linarith,by norm_num,?_⟩
  filter_upwards [h.tendsto.eventually_const_lt (half_lt_self h₀)] with x hx
  linarith
theorem LocalFrame.box (H : LocalFrame U t z b) (B : Box Q n) (q : RegularField d → Box.Params Q n) {p : Q}
    (hr : Bridge.ordinary B) (ha : AnalyticAt ℝ B.f (p,0,0)) (hn : B.f (p,0,0) ≠ 0)
    (hl : Tendsto (argument B q t z) U.tested (𝓝 (p,0,0)))
    (hp : ∀ᶠ x in U.tested, 0 ≤ (q x.1).2.2)
    (he : ∀ᶠ x in U.tested, speed z x (x.1.V x.2) =
      B.gain (q x.1) (t x)*B.f (argument B q t z x)*speed t x (x.1.V x.2)) : covered U := by
  intro M hM
  obtain ⟨O,K,ρ,A,ho,hO,hC⟩ := hM.box (pack Q) B hr ha
  obtain ⟨m,σ,hm,hs,hL⟩ := local_margin ha.continuousAt hn
  let δ := min A.cap (m*Real.exp (-B.r)*A.cap/2)
  have hd : 0 < δ := lt_min A.pos (half_pos (mul_pos (mul_pos hm (Real.exp_pos _)) A.pos))
  have hh := hl.eventually ((near_input ho hd).and hL)
  refine H.cover q (he.and (hp.and hh)) fun P D g hD =>
    ⟨.box (pack Q) n B O K ρ ρ A D g,Bridge.box g A hD hO hC,?_⟩
  intro a p S hq hR hF hh x y hr
  let V := oriented b a.V
  have hid (u) (hu : u ∈ S) :
      ((g p).1,B.X (g p) (D.time p u),D.state p u) = argument B q t z (a,u) := by
    rw [hF.time _ hu,hF.state _ hu,hq]; rfl
  have hv : B.Relation D g p V S := by
    intro u hu
    rw [hid u hu,hF.time u hu,hq,Frame.speed,hF.dt u hu,hF.dz u hu]
    exact orient_speed (hh u hu).1 b
  have hi (u) (hu : u ∈ S) :
      (g p).1 ∈ O.U ∧ ‖B.X (g p) (D.time p u)‖ < δ ∧ |D.state p u| < δ := by
    rw [hq,hF.time u hu,hF.state u hu]
    exact (hh u hu).2.2.1
  have hδ : δ ≤ A.cap := min_le_left ..
  have hx := hi _ hr.start
  have hy := hi _ hr.stop
  have hb : 0 ≤ (g p).2.2 := by rw [hq]; exact (hh _ hr.start).2.1
  have hu : B.Unit D g p S m σ := by
    intro u hu
    rw [hid u hu]
    exact (hh u hu).2.2.2
  have hxy : |D.state p y-D.state p x| < m*Real.exp (-B.r)*A.cap :=
    (abs_sub _ _).trans_lt (by have hh : δ ≤ m*Real.exp (-B.r)*A.cap/2 := min_le_right ..; linarith [hx.2.2,hy.2.2])
  exact ⟨hR,hv,fun u hu => ((hi u hu).2.2.le.trans hδ).trans A.small,hx.1,hb,hx.2.1.trans_le hδ,
    hy.2.1.trans_le hδ,hx.2.2.trans_le hδ,m,σ,hs,hm,hu,hxy⟩
theorem LocalFrame.root (H : LocalFrame U t z b) (B : Damped Q n) (q : RegularField d → Box.Params Q n) {p : Q}
    (hr : Bridge.ordinary B.toBox) (ha : AnalyticAt ℝ B.f (p,0,0)) (hu : AnalyticAt ℝ B.unit (p,0)) (hv : 0 < B.unit (p,0))
    (hl : Tendsto (argument B.toBox q t z) U.tested (𝓝 (p,0,0)))
    (hp : ∀ᶠ x in U.tested, 0 < (q x.1).2.2)
    (hb : B.weighted = false)
    (he : ∀ᶠ x in U.tested, speed z x (x.1.V x.2) =
      B.velocity (q x.1) (t x) (z x)*speed t x (x.1.V x.2)) : covered U := by
  intro M hM
  let J : Domain Plane := Domain.whole
  obtain ⟨O,K,ρ,A,ho,hO,hC⟩ := hM.root (pack Q) B hb hr ha hu hv
  have hh := hl.eventually (near_input ho A.pos)
  refine H.cover q (he.and (hp.and hh)) fun P D g hD =>
    ⟨.root (pack Q) n B O K ρ ρ A J D g,Bridge.root g A hD hO Bridge.Margins.whole hC,?_⟩
  intro a p S hq hR hF hh x y hr
  let V := oriented b a.V
  have hv : B.Relation D g p V S := by
    intro u hu
    rw [hF.time u hu,hF.state u hu,hq,Frame.speed,hF.dt u hu,hF.dz u hu]
    exact orient_speed (hh u hu).1 b
  have hi (u) (hu : u ∈ S) :
      (g p).1 ∈ O.U ∧ ‖B.toBox.X (g p) (D.time p u)‖ < A.cap ∧ |D.state p u| < A.cap := by
    rw [hq,hF.time u hu,hF.state u hu]
    exact (hh u hu).2.2
  have hx := hi _ hr.start
  have hy := hi _ hr.stop
  have hb : 0 < (g p).2.2 := by rw [hq]; exact (hh _ hr.start).2.1
  exact ⟨hR,hv,fun u hu => (hi u hu).2.2.le.trans A.small,hx.1,hb,hx.2.1,hy.2.1,hx.2.2,mem_univ _⟩
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneTest
section -- module Hilbert16.Interior.SceneGain
noncomputable section
open Set Filter Topology
namespace Hilbert16.Interior
open Dulac
variable {Q P : Type} {n : ℕ}
theorem Box.charge_gain (B : Box Q n) (hr : 0 < B.r) (q : Box.Params Q n)
    {s t : ℝ} (ht : s ≤ t) :
    |B.amount q (s,t)| * charge B.r (t-s) = |B.gain q t-B.gain q s|/B.r := by
  have hc : 0 ≤ charge B.r (t-s) := by
    simpa [charge] using charge_mono B.r hr.le (sub_nonneg.mpr ht)
  have ha : |rate B.start B.r| = B.r := by
    cases B.start <;> simp [rate,abs_of_pos hr]
  have he : B.amount q (s,t)*charge B.r (t-s) = (B.gain q t-B.gain q s)/rate B.start B.r := by
    unfold Box.amount Box.gain
    rw [mul_assoc,← primitive_sub]
    simp only [primitive,if_neg hr.ne']
    ring
  simpa only [abs_mul,abs_div,abs_of_nonneg hc,ha] using congrArg abs he
variable [NormedAddCommGroup P] [NormedSpace ℝ P] (D : Frame P)
namespace Frame
public def ignore : Frame (P × Plane) where
  region := D.region.pull current analytic_current
  t w := D.t (current w)
  z w := D.z (current w)
  analytic_t w h := (D.analytic_t _ h).comp (analytic_current w)
  analytic_z w h := (D.analytic_z _ h).comp (analytic_current w)
variable {D}
theorem Regular.ignore {p : P} {V : Plane → Plane} {S : Set Plane}
    (h : D.Regular p V S) (x : Plane) : D.ignore.Regular (p,x) V S :=
  ⟨h.open_U,fun y hy => h.sub y hy,h.av,h.inc,h.transverse⟩
end Frame
variable {D}
theorem Bridge.Framed.ignore [FiniteDimensional ℝ P] (h : Bridge.Framed D) : Bridge.Framed D.ignore := by
  have k (U : Set ((P × Plane) × Plane)) : Formula U Frame.current := Code.first.fst.pair Code.second
  exact ⟨h.region.pull (ha := Frame.analytic_current) (k _),h.t.comp (k _) (fun _ hx => hx),
    h.z.comp (k _) (fun _ hx => hx)⟩
end Hilbert16.Interior
end
end -- module Hilbert16.Interior.SceneGain
section -- module Hilbert16.Interior.SceneLimited
noncomputable section
open Set Filter Topology
namespace Hilbert16.Interior.Scene
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {d n : ℕ}
  {U : Generic (RegularField d)} {t z : Point (RegularField d) → ℝ} {b : Bool}
theorem LocalFrame.limited (H : LocalFrame U t z b) (B : Box Q n) (q : RegularField d → Box.Params Q n) {p : Q}
    (hr : Bridge.ordinary B) (ha : AnalyticAt ℝ B.f (p,0,0)) (hn : 0 < B.r)
    (hl : Tendsto (argument B q t z) U.tested (𝓝 (p,0,0))) {L : ℝ}
    (hp : Tendsto (fun x => B.gain (q x.1) (t x)) U.tested (𝓝 L))
    (he : ∀ᶠ x in U.tested, speed z x (x.1.V x.2) =
      B.gain (q x.1) (t x)*B.f (argument B q t z x)*speed t x (x.1.V x.2)) : covered U := by
  intro M hM
  obtain ⟨O,K,ρ,A,ho,hO,hC⟩ := hM.box (pack Q) B hr ha
  let δ := Real.exp (-B.r)*A.cap*B.r/2
  have hd : 0 < δ := half_pos (mul_pos (mul_pos (Real.exp_pos _) A.pos) hn)
  have hg := (hp.sub_const L).abs.eventually_lt_const (show |L-L| < δ by simpa using hd)
  have hh := hl.eventually (near_input ho A.pos)
  refine H.cover q (he.and (hg.and hh)) fun P D g hD => ?_
  let J : Box.Label P.X Q n := ⟨B,O,K,ρ,ρ,A,D.ignore,fun s => g s.1,fun _ _ => (g.analyticAt _).comp analyticAt_fst⟩
  refine ⟨.small (pack Q) n J,Bridge.small J hD.ignore (Bridge.Code.first.apply g) hO hC,?_⟩
  intro a p S hq hR hF hh x y hr
  let V := oriented b a.V
  have hv : J.Relation p V S := by
    refine fun w _ => ⟨hR.ignore w,fun u hu _ => ?_⟩
    change fderiv ℝ (D.state p) u (V u) = B.gain (g p) (D.time p u) *
      B.f ((g p).1,B.X (g p) (D.time p u),D.state p u)*D.speed p V u
    rw [hF.time _ hu,hF.state _ hu,hq,Frame.speed,hF.dt u hu,hF.dz u hu]
    exact orient_speed (hh u hu).1 b
  have hi (u) (hu : u ∈ S) :
      |B.gain (g p) (D.time p u)-L| < δ ∧
      (g p).1 ∈ O.U ∧ ‖B.X (g p) (D.time p u)‖ < A.cap ∧ |D.state p u| < A.cap := by
    rw [hq,hF.time u hu,hF.state u hu]
    exact (hh u hu).2
  have hx := hi _ hr.start
  have hy := hi _ hr.stop
  refine ⟨hv,hx.2.1,?_,hx.2.2.1,hy.2.2.1,hx.2.2.2⟩
  have hu := hR.positive hr
  change 0 < D.time p y-D.time p x at hu
  change B.Gains (D.time p y-D.time p x) (B.amount (g p) (D.time p x,D.time p y)) A.cap
  apply B.gains_of_charge hu.le
  rw [B.charge_gain hn _ (sub_nonneg.mp hu.le),div_lt_iff₀ hn]
  have ht := abs_sub_le (B.gain (g p) (D.time p y)) L (B.gain (g p) (D.time p x))
  rw [abs_sub_comm L] at ht
  exact ht.trans_lt ((add_lt_add hy.1 hx.1).trans_eq (add_halves _))
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneLimited
section -- module Hilbert16.Interior.SceneUnit
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Diagonal
variable {d : ℕ} {U : Generic (RegularField d)} {t z : Point (RegularField d) → ℝ} {b : Bool}
theorem speed_sub (x : Point (RegularField d)) (v : Plane) (u : ℝ) :
    speed (fun w => z w-u) x v = speed z x v := by unfold speed; rw [fderiv_sub_const]
theorem LocalFrame.shift (H : LocalFrame U t z b) (u : ℝ) :
    LocalFrame U t (fun x => z x-u) b := by
  refine ⟨H.clock,H.state.map (v := fun z : ℝ => z-u) (Bridge.Code.var.sub (.const u)) (fun _ => analyticAt_id.sub analyticAt_const),
    H.vertical,H.inc,?_⟩
  filter_upwards [H.cross] with x h
  obtain ⟨v,hv,hw⟩ := h
  exact ⟨v,hv,by rw [speed_sub]; exact hw⟩
variable {m : ℕ} {A : Field U m} {N : A.Node} (B : Packet U A.baseGain A.coeffs N.coeffs)
theorem Packet.frame (h : A.trueFor RegularField.V) :
    ∃ b, LocalFrame U B.clock.log A.state.sample b := by
  have hv := (B.equation h).mono fun _ h => h.1
  obtain ⟨b,hb⟩ := B.clock.orientation hv
  exact ⟨b,B.clock.represent_log,A.state.represent,hv,hb,Coordinate.cross _ _⟩
theorem Packet.ordinary (h : A.trueFor RegularField.V)
    (hn : B.kernel ((B.D.point,0),N.y) ≠ 0 ∨ B.weight ≠ 0 ∧ ∃ L, Tendsto B.price U.tested (𝓝 L)) :
    covered U := by
  obtain ⟨b,H⟩ := B.frame h
  let z := fun x => A.state.sample x-N.y
  let Q := B.J → ℂ
  let n := Profiles.count B.J
  let f := fun w : KernelArg Q n => B.kernel ((w.1,w.2.1),w.2.2+N.y)
  let F := box B.D.exponents (fun i => B.D.weight_ne _) B.weight f
  let q := fun a => ((B.D.initial a).1,(B.D.initial a).2,B.amplitude a)
  have ha : AnalyticAt ℝ f (B.D.point,0,0) := by
    let v := fun w : KernelArg Q n => ((w.1,w.2.1),w.2.2+N.y)
    have hv : AnalyticAt ℝ v (B.D.point,0,0) :=
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
        ((analyticAt_snd.comp analyticAt_snd).add analyticAt_const)
    exact B.analytic_kernel.comp_of_eq hv (by simp)
  have he (x) : argument F q B.clock.log z x = ((B.D.current x).1,(B.D.current x).2,z x) := by
    exact Prod.ext rfl (Prod.ext (box_X _ _ _ _ (B.D.initial x.1) _ _) rfl)
  have hz : Tendsto z U.tested (𝓝 0) := by
    simpa only [sub_self] using (A.state.track.lift N.state_limit).sub_const N.y
  have hl : Tendsto (argument F q B.clock.log z) U.tested (𝓝 (B.D.point,0,0)) :=
    (B.D.current_limit.fst_nhds.prodMk_nhds (B.D.current_limit.snd_nhds.prodMk_nhds hz)).congr'
      (.of_forall fun x => (he x).symm)
  have hg (x) : F.gain (q x.1) (B.clock.log x) = B.price x := box_gain ..
  have hv : ∀ᶠ x in U.tested, speed z x (x.1.V x.2) =
      F.gain (q x.1) (B.clock.log x)*F.f (argument F q B.clock.log z x)*speed B.clock.log x (x.1.V x.2) := by
    filter_upwards [B.equation h] with x hx
    rw [he,hg]
    simpa only [F,box,f,Prod.mk.eta,z,sub_add_cancel,speed_sub] using hx.2
  have hr := box_grid B.D.exponents (fun i => B.D.weight_ne _) B.weight f
  rcases hn with hn|⟨hn,L,hL⟩
  · have hn' : F.f (B.D.point,0,0) ≠ 0 := by simpa only [F,box,f,zero_add] using hn
    exact (H.shift N.y).box F q hr ha hn' hl (B.positive.mono fun _ h => h.le) hv
  have hw : 0 < F.r := by
    have he : F.r = |(B.weight:ℝ)| := box_r ..
    rw [he]
    exact abs_pos.mpr (by exact_mod_cast hn)
  exact (H.shift N.y).limited F q hr ha hw hl (hL.congr' (.of_forall fun x => (hg x).symm)) hv
theorem Packet.nonvanishing (h : A.trueFor RegularField.V) (hn : B.kernel ((B.D.point,0),N.y) ≠ 0) :
    covered U := B.ordinary h (.inl hn)
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneUnit
section -- module Hilbert16.Interior.SceneDamp
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Diagonal
public def orient (e : Bool) (q : ℚ) := if e then q else -q
theorem orient_ne {q : ℚ} (h : q ≠ 0) (e : Bool) : orient e q ≠ 0 := by cases e <;> simp [orient,h]
theorem orient_mul (e : Bool) (q : ℚ) (s : ℝ) : (orient e q:ℝ)*(sign e*s) = (q:ℝ)*s := by
  cases e <;> simp [orient,sign]
theorem orient_profiles {Q : Type} {n : ℕ} (e : Bool) (r : Fin n → ℚ) (a : Space Q n) (s : ℝ) :
    monomials (fun i => orient e (r i)) a (sign e*s) = monomials r a s := by
  simp only [monomials,orient_mul]
namespace Damping
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
  {r : Fin n → ℚ} {l : ℚ} {f : Space Q n × ℝ → ℝ} {p : Q} {y : ℝ}
  (D : Root.Normal r l f p y) (hr : ∀ i, r i ≠ 0) (e : Bool)
public def force (u : KernelArg Q n) := sign e*D.coupled ((u.1,u.2.1),u.2.2)
public def unit (u : Space Q n) :=
  -sign e*D.clock.unit (D.clock.inv u)*Real.exp (-(l:ℝ)*D.clock.g (D.clock.inv u))
public def damp : Damped Q n where
  toBox := box (fun i => orient e (r i)) (fun i => orient_ne (hr i) e) (orient e l) (force D e)
  unit := unit D e
theorem analytic_force : AnalyticAt ℝ (force D e) (p,0,0) := analyticAt_const.mul
  (D.analytic_coupled.comp_of_eq ((analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
    (analyticAt_snd.comp analyticAt_snd)) rfl)
theorem analytic_unit : AnalyticAt ℝ (unit D e) (p,0) :=
  (analyticAt_const.mul (D.clock.analytic_unit.comp_of_eq D.clock.analytic_inv D.clock.anchor)).mul
    (analyticAt_const.mul (D.clock.analytic_g.comp_of_eq D.clock.analytic_inv D.clock.anchor)).rexp'
theorem orientation : ∃ e, 0 < -sign e*D.clock.unit (p,0) := by
  rcases lt_or_gt_of_ne D.clock.near.self_of_nhds.nonzero with h|h
  · exact ⟨true,by simpa [sign] using h⟩
  exact ⟨false,by simpa [sign] using h⟩
theorem unit_positive (h : 0 < -sign e*D.clock.unit (p,0)) : 0 < unit D e (p,0) := by
  rw [unit,D.clock.anchor]; exact mul_pos h (Real.exp_pos _)
public def amount (e : Bool) (l : ℚ) (b c : ℝ) : ℝ := if l = 0 then b*(-sign e*c) else b
public def clock (a : Space Q n) (s : ℝ) := sign e*D.clock.time a s
theorem input (a : Space Q n) (b s : ℝ) :
    (damp D hr e).toBox.X (a.1,a.2,b) (clock D e a s) = (warp r D.clock.g (monomials r a s)).2 := by
  unfold damp clock
  rw [box_X,orient_profiles,warp_monomials]
  rfl
theorem gain (a : Space Q n) (b s : ℝ) :
    (damp D hr e).toBox.gain (a.1,a.2,b) (clock D e a s) = b*Real.exp ((l:ℝ)*D.clock.time a s) := by
  unfold damp clock
  rw [box_gain,orient_mul]
theorem zero_invariant (h : l = 0) (a : Space Q n) (s : ℝ) :
    D.clock.invariant 1 a s = D.clock.unit (monomials r a s) := by
  simp [Correction.invariant,Correction.unit,divisor,h]
theorem coefficient (a : Space Q n) (b c s : ℝ)
    (h : D.clock.At (monomials r a s)) (hc : D.clock.invariant 1 a s = c) :
    (damp D hr e).toBox.gain (a.1,a.2,amount e l b c) (clock D e a s) *
      (if (damp D hr e).weighted then unit D e (warp r D.clock.g (monomials r a s)) else 1) =
        -sign e*(b*Real.exp ((l:ℝ)*s))*D.clock.unit (monomials r a s) := by
  rw [gain]
  by_cases hl : l = 0
  · rw [zero_invariant D hl] at hc
    simp [damp,box,orient,hl,amount,← hc]; ring
  have he : Real.exp ((l:ℝ)*D.clock.time a s)*Real.exp (-(l:ℝ)*D.clock.g (monomials r a s)) =
      Real.exp ((l:ℝ)*s) := by
    rw [← Real.exp_add,Correction.time]
    congr 1; ring
  simp only [damp,box,amount,hl,↓reduceIte,decide_eq_true (orient_ne hl e),unit,h.left]
  linear_combination -sign e*b*D.clock.unit (monomials r a s)*he
theorem velocity (a : Space Q n) (b c s z : ℝ)
    (h : D.clock.At (monomials r a s)) (hc : D.clock.invariant 1 a s = c)
    (hz : D.coupled ((a.1,0),z) = 0) :
    (damp D hr e).velocity (a.1,a.2,amount e l b c) (clock D e a s) z =
      sign e*(b*Real.exp ((l:ℝ)*s)*D.clock.unit (monomials r a s)*z +
        D.coupled (warp r D.clock.g (monomials r a s),z)) := by
  let w := warp r D.clock.g (monomials r a s)
  have hw : (a.1,w.2) = w := rfl
  rw [Damped.velocity,input]
  change sign e*D.coupled ((a.1,w.2),z) - sign e*D.coupled ((a.1,0),z) -
    (damp D hr e).toBox.gain _ _*(if (damp D hr e).weighted then unit D e (a.1,w.2) else 1)*z = _
  rw [hw,hz,coefficient D hr e a b c s h hc]
  ring
end Damping
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneDamp
section -- module Hilbert16.Interior.SceneSpeed
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac
variable {α Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {t z : Point α → ℝ} {x : Point α} {v : Plane}
public def Smooth (f : Point α → ℝ) (x : Point α) := DifferentiableAt ℝ (fun y => f (x.1,y)) x.2
theorem Smooth.deriv (ht : Smooth t x) (v : Plane) :
    HasDerivAt (fun s => t (x.1,path x.2 v s)) (speed t x v) 0 :=
  ht.hasFDerivAt.comp_hasDerivAt_of_eq _ (path_deriv _ _) (path_zero ..).symm
theorem Smooth.change {f : α → ℝ → ℝ} {s : ℝ} (ht : Smooth t x) (hd : HasDerivAt (f x.1) s (t x)) :
    speed (fun w => f w.1 (t w)) x v = s*speed t x v := by
  refine speed_of_path (hd.differentiableAt.comp x.2 (f := fun y => t (x.1,y)) ht) ?_
  exact hd.comp_of_eq _ (ht.deriv v) (by rw [path_zero])
theorem Smooth.move {f : α → ℝ → Q} {u : Q × ℝ → ℝ} {r : Q}
    (ht : Smooth t x) (hz : Smooth z x) (hd : HasDerivAt (f x.1) r (t x))
    (hu : DifferentiableAt ℝ u (f x.1 (t x),z x)) :
    speed (fun w => u (f w.1 (t w),z w)) x v =
      fderiv ℝ u (f x.1 (t x),z x) (speed t x v • r,speed z x v) := by
  refine speed_of_path (hu.comp x.2 (f := fun y => (f x.1 (t (x.1,y)),z (x.1,y))) ((hd.differentiableAt.comp x.2 (f := fun y => t (x.1,y)) ht).prodMk hz)) ?_
  have h := (hd.scomp_of_eq _ (ht.deriv v) (by rw [path_zero])).prodMk (hz.deriv v)
  exact hu.hasFDerivAt.comp_hasDerivAt_of_eq _ h (by simp only [path_zero])
theorem change_cross {f : Q × ℝ → ℝ} {p : Q} {y : ℝ} (D : Root.Change f p y) :
    ∀ᶠ w in 𝓝 (p,y), fderiv ℝ D.ψ w (0,1) ≠ 0 := by
  have h := D.root.self_of_nhds.2.2.2
  rw [D.initial] at h
  have he : Root.slope D.ψ (p,y) = fderiv ℝ D.ψ (p,y) (0,1) :=
    (D.hψ.differentiableAt.hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y p).prodMk (hasDerivAt_id' y))).deriv
  have ht : ContinuousAt (fun w => fderiv ℝ D.ψ w (0,1)) (p,y) :=
    D.hψ.fderiv.continuousAt.clm_apply continuousAt_const
  exact ht.eventually_ne (by rw [← he,h]; exact one_ne_zero)
theorem change_anchor {f : Q × ℝ → ℝ} {p : Q} {y : ℝ} (D : Root.Change f p y) : D.ψ (p,y) = 0 := by
  simpa only [D.initial] using D.root.self_of_nhds.2.2.1
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneSpeed
section -- module Hilbert16.Interior.SceneStraight
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Damping
open Diagonal Dulac
variable {α Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
  {r : Fin n → ℚ} {l : ℚ} {f : Space Q n × ℝ → ℝ} {p : Q} {y : ℝ}
  (D : Root.Normal r l f p y) (e : Bool) (a : α → Space Q n) (t z : Point α → ℝ)
public def arg (r : Fin n → ℚ) (a : α → Space Q n) (t : Point α → ℝ) (x : Point α) := monomials r (a x.1) (t x)
public def time (x : Point α) := clock D e (a x.1) (t x)
public def state (x : Point α) := D.root.ψ (arg r a t x,z x)
variable {a t z} {x : Point α} {v : Plane}
theorem dt (ht : Smooth t x) (h : D.clock.At (arg r a t x)) :
    speed (time D e a t) x v = sign e*D.clock.rate (arg r a t x)*speed t x v :=
  ht.change (f := fun u => clock D e (a u)) ((D.clock.time_deriv h).const_mul (sign e))
theorem dz (ht : Smooth t x) (hz : Smooth z x) (h : D.At (arg r a t x,z x)) :
    speed (state D a t z) x v =
      fderiv ℝ D.root.ψ (arg r a t x,z x) (speed t x v • vector r (arg r a t x),speed z x v) :=
  ht.move (f := fun u => monomials r (a u)) hz (monomial_deriv r (a x.1) (t x)) h.analytic.differentiableAt
theorem cross (ht : Smooth t x) (hz : Smooth z x) (h : D.At (arg r a t x,z x))
    (hv : transverse t z x) (ha : fderiv ℝ D.root.ψ (arg r a t x,z x) (0,1) ≠ 0) :
    transverse (time D e a t) (state D a t z) x := by
  obtain ⟨v,hv,hu⟩ := hv
  refine ⟨v,by rw [dt D e ht h.regular,hv,mul_zero],?_⟩
  rw [dz D ht hz h,hv,zero_smul,
    show (0,speed z x v) = speed z x v • ((0,1):Space Q n × ℝ) by ext <;> simp,
    map_smul,smul_eq_mul]
  exact mul_ne_zero hu ha
theorem relation (ht : Smooth t x) (hz : Smooth z x) (h : D.At (arg r a t x,z x))
    (b : ℝ) (he : speed z x v = b*f (arg r a t x,z x)*speed t x v) :
    speed (state D a t z) x v = sign e*(b*D.clock.unit (arg r a t x)*state D a t z x +
      D.coupled (warp r D.clock.g (arg r a t x),state D a t z x))*speed (time D e a t) x v := by
  let w := arg r a t x
  have hh : (speed t x v • vector r w,speed z x v) = speed t x v • (vector r w,b*f (w,z x)) :=
    Prod.ext rfl (he.trans (mul_comm ..))
  rw [dt D e ht h.regular,dz D ht hz h,hh,map_smul,smul_eq_mul,h.velocity b]
  simp only [state,Root.Normal.coordinates]
  cases e <;> simp [sign] <;> ring
variable {U : Generic α} [FiniteDimensional ℝ Q]
theorem formula_monomials (r : Fin n → ℚ) :
    Bridge.Formula univ (fun w : Space Q n × ℝ => monomials r w.1 w.2) :=
  Bridge.Code.first.fst.pair (Bridge.Code.pi fun i =>
    (Bridge.Code.first.snd.proj i).mul ((Bridge.Code.const _).mul .second).exp)
theorem represent_arg (ht : Realized U t) : Realized U (arg r a t) := by
  let f := fun w : Space Q n × ℝ => monomials r w.1 w.2
  have hf (w) : AnalyticAt ℝ f w := by
    refine (analyticAt_fst.comp analyticAt_fst).prod (AnalyticAt.pi fun i => ?_)
    let h := (ContinuousLinearMap.proj i : Amplitudes n →L[ℝ] ℝ)
    exact ((h.analyticAt _).comp (analyticAt_snd.comp analyticAt_fst)).mul
      (analyticAt_const.mul analyticAt_snd).rexp'
  exact ((Realized.parameter U a).pair ht).map (formula_monomials r) hf
theorem represent_time (ht : Realized U t) (hl : Tendsto (arg r a t) U.tested (𝓝 (p,0))) :
    Realized U (time D e a t) :=
  (ht.pair ((represent_arg ht).compact hl D.clock.analytic_g)).map
    (v := fun w : ℝ × ℝ => sign e*(w.1+w.2)) ((Bridge.Code.const _).mul (Bridge.Code.first.add .second))
    fun _ => analyticAt_const.mul (analyticAt_fst.add analyticAt_snd)
theorem represent_state (ht : Realized U t) (hz : Realized U z)
    (hl : Tendsto (arg r a t) U.tested (𝓝 (p,0))) (hs : Tendsto z U.tested (𝓝 y)) :
    Realized U (state D a t z) :=
  ((represent_arg ht).pair hz).compact (hl.prodMk_nhds hs) D.root.hψ
end Hilbert16.Interior.Scene.Damping
end
end -- module Hilbert16.Interior.SceneStraight
section -- module Hilbert16.Interior.SceneSimple
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Diagonal Dulac
variable {d : ℕ} {U : Generic (RegularField d)} {t z : Point (RegularField d) → ℝ}
namespace Damping
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n : ℕ}
  {r : Fin n → ℚ} {l : ℚ} {f : Space Q n × ℝ → ℝ} {p : Q} {y : ℝ}
  (D : Root.Normal r l f p y) {a : RegularField d → Space Q n} {b : Bool}
  (H : LocalFrame U t z b) (hl : Tendsto (arg r a t) U.tested (𝓝 (p,0)))
  (hs : Tendsto z U.tested (𝓝 y)) (ht : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth z x)
public def flip (e b : Bool) := if e then b else !b
theorem flipped (e b : Bool) (x : Point (RegularField d)) :
    speed t x (oriented (flip e b) x.1.V x.2) = sign e*speed t x (oriented b x.1.V x.2) := by
  cases e <;> cases b <;> simp [flip,oriented,speed_neg,sign]
include H hl hs ht in
theorem frame (e : Bool) : LocalFrame U (time D e a t) (state D a t z) (flip e b) := by
  have hg := hl.prodMk_nhds hs
  have ha := hg.eventually D.near
  refine ⟨represent_time D e H.clock hl,represent_state D H.clock H.state hl hs,H.vertical,?_,?_⟩
  · filter_upwards [ha,ht,H.inc] with x h hh hp
    rw [dt D e hh.1 h.regular,flipped]
    cases e <;> simpa [sign] using mul_pos h.regular.positive hp
  filter_upwards [ha,ht,H.cross,hg.eventually (change_cross D.root)] with x h hh hv he
  exact cross D e hh.1 hh.2 h hv he
include H hl hs ht D in
theorem cover (hr : ∀ i, r i ≠ 0) {B : RegularField d → ℝ} (hp : ∀ᶠ x in U.tested, 0 < B x.1)
    (h : l = 0)
    (he : ∀ᶠ x in U.tested, speed z x (x.1.V x.2) =
      (B x.1*Real.exp ((l:ℝ)*t x))*f (arg r a t x,z x)*speed t x (x.1.V x.2)) : covered U := by
  obtain ⟨e,h₀⟩ := orientation D
  obtain ⟨R,hR⟩ := invariant_at D.clock
  let q := fun x => ((a x).1,(a x).2,amount e l (B x) (R (a x)))
  let F := damp D hr e
  let T := time D e a t
  let Z := state D a t z
  have hc : ∀ᶠ x in U.tested, D.clock.invariant 1 (a x.1) (t x) = R (a x.1) :=
    (hl.eventually hR).mono fun x h => h (a x.1) (t x) rfl
  have hk := (hl.prodMk_nhds hs).eventually D.near
  have hm : ∀ᶠ x in U.tested, 0 < (q x.1).2.2 := by
    have hd := ((D.clock.analytic_unit.continuousAt.tendsto.comp hl).const_mul (-sign e)).eventually_const_lt h₀
    filter_upwards [hc,hp,hd] with x hc hp hd
    change 0 < amount e l (B x.1) (R (a x.1))
    rw [amount,if_pos h,← hc,zero_invariant D h]
    exact mul_pos hp hd
  have hz : Tendsto Z U.tested (𝓝 0) := by
    rw [← change_anchor D.root]
    exact D.root.hψ.continuousAt.tendsto.comp (hl.prodMk_nhds hs)
  have hw := (analytic_warp r D.clock.analytic_g).continuousAt.tendsto.comp hl
  rw [warp_zero] at hw
  have hi : Tendsto (argument F.toBox q T Z) U.tested (𝓝 (p,0,0)) := by
    refine (hw.fst_nhds.prodMk_nhds (hw.snd_nhds.prodMk_nhds hz)).congr' (.of_forall fun x => ?_)
    exact Prod.ext rfl (Prod.ext (input D hr e (a x.1) _ (t x)).symm rfl)
  have hb : F.weighted = false := by simp [F,damp,box,h,orient]
  refine (frame D H hl hs ht e).root F q (box_grid _ (fun i => orient_ne (hr i) e) (orient e l) (force D e)) (analytic_force D e) (analytic_unit D e) (unit_positive D e h₀) hi hm hb ?_
  filter_upwards [hk,hc,ht,he,hl.fst_nhds.eventually D.zero] with x h hc ht he hz
  change speed Z x _ = (damp D hr e).velocity ((a x.1).1,(a x.1).2,amount e l (B x.1) (R (a x.1)))
    (clock D e (a x.1) (t x)) (Z x)*speed T x _
  rw [velocity D hr e _ _ _ _ _ h.regular hc (hz (Z x) 0).2]
  exact relation D e ht.1 ht.2 h _ he
end Damping
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneSimple
section -- module Hilbert16.Interior.SceneJoint
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Profiles Diagonal
variable {α ι Q : Type} [Fintype ι] {n : ℕ}
public def joint (r β : Fin n → ℚ) (a : Space Q n) (s v : ℝ) : Space Q n :=
  (a.1,fun i => a.2 i * Real.exp ((r i:ℝ)*s+(β i:ℝ)*v))
public structure Array2 (α ι : Type) where
  coeff : α → ι → ℂ
  a : ι → ℚ
  b : ι → ℚ
namespace Array2
variable (A : Array2 α ι)
public def eval (c : α) (s v : ℝ) (i : ι) := A.coeff c i * ↑(Real.exp ((A.a i:ℝ)*s+(A.b i:ℝ)*v))
public def fixed (c : α) (i : ι) := if A.a i = 0 ∧ A.b i = 0 then A.coeff c i else 0
public def moving (c : α) (i : ι) := if A.a i = 0 ∧ A.b i = 0 then 0 else A.coeff c i
public def weight (i : ι) := if A.a i = 0 ∧ A.b i = 0 then 1 else A.a i
public def r (j : Fin (count ι)) := A.weight ((index ι).symm j).1
public def β (j : Fin (count ι)) := A.b ((index ι).symm j).1
public def pick (c : α) := (A.fixed c,Profiles.split (A.moving c))
theorem nontrivial (i) : A.r i ≠ 0 ∨ A.β i ≠ 0 := by
  unfold r β weight
  split
  · exact .inl one_ne_zero
  rename_i h
  exact not_and_or.mp h
public def current (t v : Point α → ℝ) (x : Point α) := joint A.r A.β (A.pick x.1) (t x) (v x)
theorem physical (c : α) (s v : ℝ) :
    joint A.r A.β (A.pick c) s v = (A.fixed c,Profiles.split (A.eval c s v - A.fixed c)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  let j := ((index ι).symm i).1
  have he : A.eval c s v j-A.fixed c j = A.moving c j*↑(Real.exp ((A.r i:ℝ)*s+(A.β i:ℝ)*v)) := by
    by_cases h : A.a j = 0 ∧ A.b j = 0
    · simp [eval,fixed,moving,h.1,h.2]
    simp only [eval,fixed,moving,if_neg h,sub_zero]
    rw [show A.r i = A.a j from if_neg h]; rfl
  simp only [joint,pick,Profiles.split,Pi.sub_apply]
  dsimp only [j] at he
  rw [he]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,ite_mul,mul_zero,zero_add,sub_zero]
theorem recover (t v : Point α → ℝ) (x : Point α) :
    join (A.current t v x) = A.eval x.1 (t x) (v x) := by
  rw [current,physical,join_split,add_sub_cancel]
theorem limit {U : Generic α} {t v : Point α → ℝ} {p : ι → ℂ}
    (he : ∀ i, Tendsto (fun x => A.eval x.1 (t x) (v x) i) U.tested (𝓝 (p i)))
    (hv : ∀ i, ¬ (A.a i = 0 ∧ A.b i = 0) → p i = 0) :
    Tendsto (A.current t v) U.tested (𝓝 (p,0)) := by
  have hf : Tendsto (fun x : Point α => A.fixed x.1) U.tested (𝓝 p) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    by_cases h : A.a i = 0 ∧ A.b i = 0
    · simpa [eval,fixed,h.1,h.2] using he i
    simp only [fixed,if_neg h,hv i h]; exact tendsto_const_nhds
  have h := (tendsto_pi_nhds.mpr he).sub hf
  rw [sub_self] at h
  have hh := hf.prodMk_nhds (continuous_split.continuousAt.tendsto.comp h)
  rw [split_zero] at hh
  exact hh.congr' (.of_forall fun x => (A.physical x.1 (t x) (v x)).symm)
end Array2
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneJoint
section -- module Hilbert16.Interior.SceneLogState
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac
variable {α : Type} {U : Generic α} (D : Coordinate U)
theorem sign_ne (e : Bool) : sign e ≠ 0 := by cases e <;> norm_num [sign]
theorem power_log {e : Bool} {v : ℝ} (hv : 0 < sign e*v) (n : ℤ) :
    v^n = (sign e)^n*Real.exp ((n:ℝ)*Real.log v) := by
  have hl : Real.log (sign e*v) = Real.log v := by cases e <;> simp [sign]
  rw [← hl,mul_comm (n:ℝ),← Real.rpow_def_of_pos hv,Real.rpow_intCast,← mul_zpow,← mul_assoc,sign_inv,one_mul]
namespace Coordinate
public def log (x : Point α) := Real.log (D.sample x)
theorem represent_log : Realized U D.log := by
  obtain ⟨e,he⟩ := D.track.sign D.nonzero
  have h := D.represent.map (v := fun u : ℝ => sign e*u) ((Bridge.Code.const _).mul .var) (fun _ => analyticAt_const.mul analyticAt_id)
  refine (h.log he).congr (.of_forall fun _ => ?_)
  cases e <;> simp [log,sign]
theorem log_deriv : ∀ᶠ x in U.tested, Smooth D.log x ∧
    ∀ v, Scene.speed D.log x v = Scene.speed D.sample x v / D.sample x := by
  filter_upwards [D.differential,D.nz] with x h hn
  have ht : Smooth D.sample x := h.1
  refine ⟨h.1.log hn,fun v => ?_⟩
  exact (ht.change (f := fun _ => Real.log) (Real.hasDerivAt_log hn)).trans (div_eq_inv_mul ..).symm
theorem log_cross (C : Clock U) : ∀ᶠ x in U.tested, transverse C.log D.log x := by
  filter_upwards [Coordinate.cross C D,D.log_deriv,D.nz] with x h ht hn
  obtain ⟨v,hv,hz⟩ := h
  exact ⟨v,hv,by rw [ht.2]; exact div_ne_zero hz hn⟩
end Coordinate
variable {m : ℕ} (A : Field U m) {V : α → Plane → Plane}
theorem Field.log_equation (C : Clock U) (h : A.trueFor V)
    (hv : ∀ᶠ x in U.tested, A.valid (project x) (A.state.sample x)) :
    ∀ᶠ x in U.tested, (V x.1 x.2).1 ≠ 0 ∧
      speed A.state.log x (V x.1 x.2) =
        ((C.offset (project x):ℂ) * (A.value (project x) (A.state.sample x) /
          (A.state.sample x*A.clock.offset (project x):ℝ))).re * speed C.log x (V x.1 x.2) := by
  filter_upwards [equation.log h hv,A.state.log_deriv,A.clock.log_deriv,C.log_deriv,U.from_base.eventually C.valid]
    with x h hs ht hd hn
  refine ⟨h.1,?_⟩
  rw [hs.2,h.2,ht.2,hd.2]
  simp only [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    mul_zero,zero_mul,sub_zero,mul_inv_rev]
  field_simp
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneLogState
section -- module Hilbert16.Interior.SceneJointPrice
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base Diagonal
variable {α ι : Type} [Fintype ι] {U : Generic α} {C : Clock U}
  {f : ι → ScalarAt α} (D : Coordinate U)
public def Array2.build (C : Clock U) (e : Bool) (t : ι → Term α) (w : ι → ℤ) : Array2 α ι :=
  ⟨fun a i => (t i).coefficient a (C.center a) * ↑((sign e)^(w i)),
    fun i => (t i).weight,fun i => w i⟩
omit [Fintype ι] in
theorem Array2.eval_build (C : Clock U) (e : Bool) (t : ι → Term α) (w : ι → ℤ)
    (he : ∀ᶠ x in U.tested, 0 < sign e * D.sample x) :
    ∀ᶠ x in U.tested, ∀ i, (Array2.build C e t w).eval x.1 (C.log x) (D.log x) i =
      C.value (t i) (project x)*(D.sample x:ℂ)^w i := by
  filter_upwards [he,U.from_base.eventually C.positive] with x h ht i
  change 0 < C.τ (project x) at ht
  rw [← Complex.ofReal_zpow,power_log h]
  simp only [Array2.eval,Array2.build,Rat.cast_intCast,Real.exp_add,Clock.value,Term.eval,
    Real.rpow_def_of_pos ht,Clock.log,Coordinate.log,Complex.ofReal_mul,mul_comm (Real.log _)]
  change _ = (t i).coefficient x.1 (C.center x.1) * _ * _
  ring
namespace Scheme
variable (S : Scheme C f) (i : ι) (w : ℤ)
theorem joint_limit (h : Tendsto (fun x => f i (project x)*(D.sample x:ℂ)^w) U.tested (𝓝 0)) :
    Tendsto (fun x => C.value (S.output i) (project x)*(D.sample x:ℂ)^w) U.tested (𝓝 0) := by
  have hu := (analyticAt_pi_iff.mp S.analytic i).continuousAt.tendsto.comp S.lim
  have he := h.div hu (S.margin i)
  rw [zero_div] at he
  refine he.congr' ?_
  filter_upwards [U.from_base.eventually S.formula,hu.eventually_ne (S.margin i)] with x hx hn
  simp only [Function.comp_apply] at hn ⊢
  refine (div_eq_iff hn).mpr ?_
  simp only [hx i]
  exact mul_right_comm _ _ _
theorem joint_gain {e : Bool} (he : ∀ᶠ x in U.tested, 0 < sign e * D.sample x)
    (hn : ∀ᶠ x in U.base, f i x ≠ 0) :
    ∀ᶠ x in U.tested, (C.offset (project x):ℂ)*f i (project x)*(D.sample x:ℂ)^w =
      (↑(S.amount i x.1*Real.exp ((((S.output i).weight:ℝ)+1)*C.log x+(w:ℝ)*D.log x)):ℂ) *
        ((↑((sign e)^w):ℂ)*sign C.direction*S.phase i x.1*S.shape (S.args (project x)) i) := by
  filter_upwards [S.gain_formula i hn,he] with x hg he
  rw [hg,← Complex.ofReal_zpow,power_log he,Real.exp_add]
  simp only [Complex.ofReal_mul,Coordinate.log]
  ring
end Scheme
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneJointPrice
section -- module Hilbert16.Interior.SceneJointPacket
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base Diagonal
variable {α ι : Type} [Fintype ι] {U : Generic α}
  (C : Clock U) (D : Coordinate U) (g : ScalarAt α) (k : ℤ) (f : ι → ScalarAt α) (w : ι → ℤ)
public structure JointPacket where
  clock : Clock U
  nearer : clock.nearer C.center
  J : Type
  [finite : Fintype J]
  A : Array2 α J
  point : J → ℂ
  limit : Tendsto (A.current clock.log D.log) U.tested (𝓝 (point,0))
  amplitude : α → ℝ
  weight : ℚ
  shape : Space (J → ℂ) (Profiles.count J) → ι → ℂ
  unit : Space (J → ℂ) (Profiles.count J) → ℂ
  analytic_shape : AnalyticAt ℝ shape (point,0)
  analytic_unit : AnalyticAt ℝ unit (point,0)
  anchor : shape (point,0) = 0
  active : unit (point,0) ≠ 0
  positive : ∀ᶠ x in U.tested, 0 < amplitude x.1
  coeff : ∀ᶠ x in U.tested, ∀ i, f i (project x)*(D.sample x:ℂ)^w i = shape (A.current clock.log D.log x) i
  gain : ∀ᶠ x in U.tested, (clock.offset (project x):ℂ)*g (project x)*(D.sample x:ℂ)^k =
    ↑(amplitude x.1*Real.exp ((weight:ℝ)*clock.log x+(k:ℝ)*D.log x)) * unit (A.current clock.log D.log x)
public instance (P : JointPacket C D g k f w) : Fintype P.J := P.finite
theorem joint_packet (hg : Expr U g) (hn : ∀ᶠ z in U.base, g z ≠ 0)
    (hf : ∀ i, Expr U (f i))
    (hl : ∀ i, Tendsto (fun x => f i (project x)*(D.sample x:ℂ)^w i) U.tested (𝓝 0)) :
    Nonempty (JointPacket C D g k f w) := by
  let F := fun j : Option ι => j.elim g f
  have hF : ∀ j, Controlled U (F j) := by rintro (_|j); exact hg.control; exact (hf _).control
  obtain ⟨T,hT,S,hS⟩ := Scheme.prepare hF C.center
  obtain ⟨v,hv,ht⟩ := S.phase_limit none hn
  obtain ⟨e,he⟩ := D.track.sign D.nonzero
  let J := Option (S.J ⊕ ι)
  let phase : Term α := ⟨fun a _ => S.phase none a,0⟩
  let t := fun j : J => j.elim phase (Sum.elim S.input (fun i => S.output (some i)))
  let b := fun j : J => j.elim 0 (Sum.elim (fun _ => 0) w)
  let c := fun j : J => j.elim v (Sum.elim S.point (fun _ => 0))
  let A := Array2.build T e t b
  have ha := Array2.eval_build D T e t b he
  have hd : ∀ j : J, Tendsto (fun x => A.eval x.1 (T.log x) (D.log x) j) U.tested (𝓝 (c j)) := by
    intro j
    have h₁ : Tendsto (fun x => T.value (t j) (project x)*(D.sample x:ℂ)^b j) U.tested (𝓝 (c j)) := by
      rcases j with _|i|i
      · have h₂ := (Expr.parameter (U := U) (S.phase none)).lim ht
        simpa [c,t,b,phase,Clock.value,Term.eval,project,Function.comp_def] using h₂
      · simpa [c,t,b,Function.comp_def] using (T.expr _).lim (S.converges i)
      exact S.joint_limit D (some i) (w i) (hl i)
    exact h₁.congr' (ha.mono fun _ h => (h j).symm)
  have hz : ∀ j, ¬ (A.a j = 0 ∧ A.b j = 0) → c j = 0 := by
    rintro (_|i|i) h
    · exact (h ⟨rfl,by simp [A,Array2.build,b]⟩).elim
    · exact hS i (fun he => h ⟨he,by simp [A,Array2.build,b]⟩)
    rfl
  let E := Space (J → ℂ) (Profiles.count J)
  let pick := fun (x : E) (i : S.J) => Profiles.join x (some (.inl i))
  have hp : pick (c,0) = S.point := by ext; simp [pick,Profiles.join_zero,c]
  let sh := fun (x : E) i => Profiles.join x (some (.inr i))*S.shape (pick x) (some i)
  let σ := (↑((sign e)^k):ℂ)*sign T.direction
  let u := fun (x : E) => σ*Profiles.join x none*S.shape (pick x) none
  have hj := analyticAt_pi_iff.mp (Profiles.analytic_join (c,0))
  have hk : AnalyticAt ℝ pick (c,0) := AnalyticAt.pi fun i => hj _
  have hL := analyticAt_pi_iff.mp (S.analytic.comp_of_eq hk hp)
  have hs : ∀ᶠ x in U.tested, ∀ i, Profiles.join (A.current T.log D.log x) i =
      T.value (t i) (project x)*(D.sample x:ℂ)^b i := by
    filter_upwards [ha] with x h i
    rw [Array2.recover]; exact h i
  have hu : ∀ᶠ x in U.tested, pick (A.current T.log D.log x) = S.args (project x) := by
    filter_upwards [hs] with x h
    funext i
    simpa [pick,Scheme.args,t,b] using h (some (.inl i))
  refine ⟨⟨T,hT,J,A,c,A.limit hd hz,S.amount none,(S.output none).weight+1,sh,u,
    AnalyticAt.pi (fun i => (hj _).mul (hL _)),(analyticAt_const.mul (hj none)).mul (hL none),
    ?_,?_,U.from_base.eventually (S.amount_pos none hn),?_,?_⟩⟩
  · ext i; simp [sh,Profiles.join_zero,c]
  · have hh : σ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (zpow_ne_zero _ (sign_ne e)))
      (Complex.ofReal_ne_zero.mpr (sign_ne T.direction))
    simp only [u,Profiles.join_zero,hp]
    exact mul_ne_zero (mul_ne_zero hh hv) (S.margin none)
  · filter_upwards [hs,hu,U.from_base.eventually S.formula] with x h₁ h₂ he i
    have hh : f i (project x) = T.value (S.output (some i)) (project x)*S.shape (S.args (project x)) (some i) :=
      he (some i)
    simp only [sh,h₁,h₂,hh]
    exact mul_right_comm _ _ _
  filter_upwards [hs,hu,S.joint_gain D none k he hn] with x h₁ h₂ he
  have hc : Profiles.join (A.current T.log D.log x) none = S.phase none x.1 := by
    simp [h₁,t,b,phase,Clock.value,Term.eval,project]
  simp only [u,h₂,Rat.cast_add,Rat.cast_one,hc]
  exact he
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneJointPacket
section -- module Hilbert16.Interior.SceneAnnular
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Diagonal Dulac
variable {α ι : Type} [Fintype ι] {U : Generic α} {V : α → Plane → Plane}
  {C : Clock U} {D : Coordinate U} {g : ScalarAt α} {f : ι → ScalarAt α} {k : ℤ} {w : ι → ℤ}
theorem JointPacket.real (B : JointPacket C D g k f w) (hr : ∀ᶠ z in U.line, conj (g z) = g z) :
    conj (B.unit (B.point,0)) = B.unit (B.point,0) := by
  have h := B.analytic_unit.continuousAt.tendsto.comp B.limit
  refine real_limit (F := U.filter) (h.mono_left U.tested_le) ?_
  filter_upwards [show ∀ᶠ x in U.filter, conj (g (project x)) = g (project x) from hr,
    B.positive.filter_mono U.tested_le,B.gain.filter_mono U.tested_le] with x hr ha he
  have hc := congrArg conj he
  simp only [map_mul,map_zpow₀,Complex.conj_ofReal,hr] at hc
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_pos ha (Real.exp_pos _)).ne') (hc.symm.trans he)
namespace Monomial
variable (W : Monomial U V)
public abbrev Ix := Bool × Fin (W.m+1)
public def weights (j : W.Ix) := exponent (if j.1 then W.i else W.k) j.2
public def data (j : W.Ix) (z : Line α) :=
  if j.1 then extra (W.A.num z) W.i j.2 else extra (W.A.den z) W.k j.2
public abbrev Label := JointPacket W.A.clock W.A.state W.cost W.power W.data W.weights
theorem label : Nonempty W.Label := by
  refine joint_packet _ _ _ _ _ _ W.expr_cost W.cost_ne ?_ ?_
  · rintro ⟨b,i⟩
    cases b
    · exact expr_extra W.A.hd _ _
    exact expr_extra W.A.hn _ _
  rintro ⟨b,i⟩
  cases b
  · exact W.hd.small W.A.hd i
  exact W.hn.small W.A.hn i
theorem real_cost : ∀ᶠ z in U.line, conj (W.cost z) = W.cost z := by
  filter_upwards [W.A.baseGain_real,W.A.real] with z hg h
  simp [cost,hg,h.2.1 W.i,h.2.2 W.k]
namespace Label
variable {W} (B : W.Label)
public abbrev X := Space (B.J → ℂ) (Profiles.count B.J)
public def part (b : Bool) (x : B.X) := 1+∑ i, B.shape x (b,i)
public def kernel (x : B.X) := (B.unit x*(part B true x/part B false x)).re
@[simp] theorem part_anchor (b : Bool) : part B b (B.point,0) = 1 := by simp [part,B.anchor]
theorem analytic : AnalyticAt ℝ (kernel B) (B.point,0) := by
  have ha (b) : AnalyticAt ℝ (part B b) (B.point,0) :=
    analyticAt_const.add (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_pi_iff.mp B.analytic_shape (b,i))
  exact (Complex.reCLM.analyticAt _).comp (B.analytic_unit.mul ((ha true).div (ha false) (by simp)))
theorem unit_ne : kernel B (B.point,0) ≠ 0 := by
  simp only [kernel,part_anchor,div_one,mul_one]
  exact real_active (JointPacket.real B W.real_cost) B.active
public def price (x : Point α) := B.amplitude x.1*Real.exp ((B.weight:ℝ)*B.clock.log x+(W.power:ℝ)*W.A.state.log x)
theorem motion :
    ∀ᶠ x in U.tested, (V x.1 x.2).1 ≠ 0 ∧
      speed W.A.state.log x (V x.1 x.2) =
        price B x * kernel B (B.A.current B.clock.log W.A.state.log x) * speed B.clock.log x (V x.1 x.2) := by
  filter_upwards [W.A.log_equation B.clock W.motion (W.hd.valid W.A.hd),W.relative_value,
    B.coeff,B.gain] with x h hv he hg
  let z := project x
  let u := W.A.state.sample x
  let w := B.A.current B.clock.log W.A.state.log x
  have hn : correction (W.A.num z) W.i u = part B true w :=
    congrArg (1+·) (Finset.sum_congr rfl (fun i _ => he (true,i)))
  have hd : correction (W.A.den z) W.k u = part B false w :=
    congrArg (1+·) (Finset.sum_congr rfl (fun i _ => he (false,i)))
  refine ⟨h.1,?_⟩
  rw [h.2,hv,hn,hd,← mul_assoc,← mul_assoc,hg,mul_assoc]
  change (↑(price B x)*(B.unit w*(part B true w/part B false w)):ℂ).re * _ = _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl
end Label
end Monomial
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneAnnular
section -- module Hilbert16.Interior.SceneLogTrack
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Projection
variable {α : Type} {U : Generic α} {f g : Point α → ℝ}
theorem Track.congr (h : Track U f) (he : f =ᶠ[U.tested] g) : Track U g := by
  obtain ⟨S,hs⟩ := h
  obtain ⟨T,ht⟩ := U.patch he
  let J := S.inter T
  exact ⟨J,(hs.restrict J.decides.yes (fun _ _ h => ⟨h.1,h.2.1⟩)).congr (fun _ _ h => ht _ _ ⟨h.1,h.2.2⟩)⟩
theorem Track.parameter (U : Generic α) (b : α → ℝ) : Track U (fun x => b x.1) :=
  ⟨Patch.whole U,Known.parameter (Patch.whole U).decides.yes b⟩
theorem Track.inv (h : Track U f) : Track U (fun x => (f x)⁻¹) := by
  obtain ⟨A,hA⟩ := h
  exact ⟨A,hA.inv⟩
theorem Track.trichotomy (h : Track U f) (hp : ∀ᶠ x in U.tested, 0 < f x) :
    Tendsto f U.tested (𝓝 0) ∨ Tendsto (fun x => (f x)⁻¹) U.tested (𝓝 0) ∨
      ∃ l, 0 < l ∧ Tendsto f U.tested (𝓝 l) := by
  by_cases h₀ : Tendsto f U.filter (𝓝 0)
  · exact .inl (h.lift h₀)
  obtain ⟨_,l,hl⟩ := reciprocal_limit h₀
  by_cases hh : l = 0
  · exact .inr (.inl (h.inv.lift (hh ▸ hl)))
  have he : Tendsto f U.filter (𝓝 l⁻¹) := by simpa only [inv_inv] using hl.inv₀ hh
  have hv : 0 ≤ l⁻¹ := ge_of_tendsto he ((hp.filter_mono U.tested_le).mono fun _ h => h.le)
  exact .inr (.inr ⟨l⁻¹,lt_of_le_of_ne hv (inv_ne_zero hh).symm,h.lift he⟩)
theorem Clock.track_exp (C : Clock U) (q : ℚ) : Track U (fun x => Real.exp ((q:ℝ)*C.log x)) := by
  refine (C.expr_offset.absPower q).trace.track.congr ?_
  filter_upwards [U.from_base.eventually C.abs_eq,U.from_base.eventually C.positive] with x h he
  change |C.offset (project x)|^(q:ℝ) = _
  rw [Clock.offset,← h,Real.rpow_def_of_pos (show 0 < C.τ (project x) from he),mul_comm]
  rfl
theorem Coordinate.track_exp (D : Coordinate U) (q : ℚ) :
    Track U (fun x => Real.exp ((q:ℝ)*D.log x)) := by
  obtain ⟨I,hI⟩ := D.track
  have he : Track U (fun x => |D.sample x|^(q:ℝ)) := ⟨I,hI.abs.rpow (fun _ _ _ => abs_nonneg _) q⟩
  refine he.congr ?_
  filter_upwards [D.nz] with x hx
  rw [Real.rpow_def_of_pos (abs_pos.mpr hx),Real.log_abs,mul_comm]
  rfl
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneLogTrack
section -- module Hilbert16.Interior.SceneSheet
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Diagonal Dulac
variable {d : ℕ} (U : Generic (RegularField d))
public abbrev Reading (d : ℕ) := Point (RegularField d) → ℝ
public structure Sheet where
  t : Reading d
  v : Reading d
  dir : Bool
  frame : LocalFrame U t v dir
  smooth : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth v x
  Q : FiniteSpace
  n : ℕ
  point : Q.X
  a : RegularField d → Space Q.X n
  r : Fin n → ℚ
  β : Fin n → ℚ
  powers : ∀ i, r i ≠ 0 ∨ β i ≠ 0
  limit : Tendsto (fun x => joint r β (a x.1) (t x) (v x)) U.tested (𝓝 (point,0))
  f : Space Q.X n → ℝ
  analytic : AnalyticAt ℝ f (point,0)
  active : f (point,0) ≠ 0
  B : RegularField d → ℝ
  positive : ∀ᶠ x in U.tested, 0 < B x.1
  l : ℚ
  k : ℚ
  tracked : Track U (fun x => B x.1*Real.exp ((l:ℝ)*t x+(k:ℝ)*v x))
  motion : ∀ᶠ x in U.tested, speed v x (x.1.V x.2) =
    B x.1*Real.exp ((l:ℝ)*t x+(k:ℝ)*v x)*f (joint r β (a x.1) (t x) (v x))*speed t x (x.1.V x.2)
variable {U} {W : Monomial U RegularField.V}
namespace Monomial.Label
variable (B : W.Label)
public def sheet : Sheet U := by
  have hv := (motion B).mono fun _ h => h.1
  let b := (B.clock.orientation hv).choose
  have hb := (B.clock.orientation hv).choose_spec
  let k : ℚ := W.power
  have ht := (Track.parameter U B.amplitude).mul
    ((B.clock.track_exp B.weight).mul (W.A.state.track_exp k))
  refine ⟨B.clock.log,W.A.state.log,b,
    ⟨B.clock.represent_log,W.A.state.represent_log,hv,hb,W.A.state.log_cross B.clock⟩,
    (B.clock.log_deriv.and W.A.state.log_deriv).mono (fun _ h => ⟨h.1.1,h.2.1⟩),
    pack (B.J → ℂ),_,B.point,B.A.pick,B.A.r,B.A.β,B.A.nontrivial,B.limit,
    kernel B,analytic B,unit_ne B,B.amplitude,B.positive,B.weight,k,?_,?_⟩
  · exact ht.congr (.of_forall fun _ => by simp only [Pi.mul_apply,Real.exp_add])
  filter_upwards [motion B] with x hx
  simp only [k,Rat.cast_intCast]
  exact hx.2
end Monomial.Label
namespace Sheet
variable (A : Sheet U)
public def price (x : Point (RegularField d)) := A.B x.1*Real.exp ((A.l:ℝ)*A.t x+(A.k:ℝ)*A.v x)
public def current (x : Point (RegularField d)) := joint A.r A.β (A.a x.1) (A.t x) (A.v x)
public def ratio (x : Point (RegularField d)) := A.price x*A.f (A.current x)
theorem price_pos : ∀ᶠ x in U.tested, 0 < A.price x :=
  A.positive.mono fun _ h => mul_pos h (Real.exp_pos _)
theorem unit_limit : Tendsto (A.f ∘ A.current) U.tested (𝓝 (A.f (A.point,0))) :=
  A.analytic.continuousAt.tendsto.comp A.limit
theorem sign : ∃ e : Bool, ∀ᶠ x in U.tested, 0 < Scene.sign e*A.ratio x := by
  rcases lt_or_gt_of_ne A.active with h|h
  · refine ⟨false,?_⟩
    filter_upwards [A.price_pos,A.unit_limit.eventually_lt_const h] with x hp hv
    simpa [Scene.sign,ratio] using mul_neg_of_pos_of_neg hp hv
  refine ⟨true,?_⟩
  filter_upwards [A.price_pos,A.unit_limit.eventually_const_lt h] with x hp hv
  simpa [Scene.sign,ratio] using mul_pos hp hv
theorem slope (b : Bool) : ∀ᶠ x in U.tested, speed A.v x (oriented b x.1.V x.2) =
    A.ratio x*speed A.t x (oriented b x.1.V x.2) := A.motion.mono fun _ h => orient_speed h b
end Sheet
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneSheet
section -- module Hilbert16.Interior.SceneCollect
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Collect
open Diagonal
variable {Q : Type} {n : ℕ} (r β : Fin n → ℚ) (s : ℚ) (a : Space Q n)
public def rate (i) := r i + s*β i
public def exponents (i) := if rate r β s i = 0 then 1 else rate r β s i
theorem nonzero (i) : exponents r β s i ≠ 0 := by unfold exponents; split <;> simp_all
public def extract (x : Space Q n) : Space (Space Q n) n :=
  ((x.1,fun i => if rate r β s i = 0 then x.2 i else 0),fun i => if rate r β s i = 0 then 0 else x.2 i)
public def slide (β : Fin n → ℚ) (x : Space Q n) (v : ℝ) := monomials β x v
public def initial (h : ℝ) := extract r β s (slide β a h)
public def recover (β : Fin n → ℚ) (w : Space (Space Q n) n × ℝ) : Space Q n :=
  slide β (w.1.1.1,w.1.1.2+w.1.2) w.2
theorem gather (h t v : ℝ) (z : ℝ) (hz : z = v-(s:ℝ)*t-h) :
    monomials (exponents r β s) (initial r β s a h) t =
      extract r β s (slide β (joint r β a t v) (-z)) := by
  have he (i) : (slide β (joint r β a t v) (-z)).2 i =
      (slide β a h).2 i * Real.exp ((rate r β s i:ℝ)*t) := by
    simp only [slide,joint,monomials,rate,hz,Rat.cast_add,Rat.cast_mul,mul_assoc,← Real.exp_add]
    congr 2; ring
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_)
  · change (if rate r β s i = 0 then (slide β a h).2 i else 0) =
      if rate r β s i = 0 then (slide β (joint r β a t v) (-z)).2 i else 0
    rw [he]
    split <;> simp_all
  change (if rate r β s i = 0 then 0 else (slide β a h).2 i)*Real.exp ((exponents r β s i:ℝ)*t) =
    if rate r β s i = 0 then 0 else (slide β (joint r β a t v) (-z)).2 i
  rw [he]
  by_cases h : rate r β s i = 0 <;> simp [exponents,h]
theorem recover_slide (x : Space Q n) (u : ℝ) :
    recover β (extract r β s (slide β x (-u)),u) = x := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : rate r β s i = 0 <;>
    simp [recover,extract,slide,monomials,hi,mul_assoc,← Real.exp_add]
theorem anchor (p : Q) (v : ℝ) : recover β (((p,0),0),v) = (p,0) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp [recover,slide,monomials]
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]
theorem analytic_slide (w : Space Q n × ℝ) : AnalyticAt ℝ (fun y : Space Q n × ℝ => slide β y.1 y.2) w := by
  refine (analyticAt_fst.comp analyticAt_fst).prod (AnalyticAt.pi fun i => ?_)
  let h := (ContinuousLinearMap.proj i : Amplitudes n →L[ℝ] ℝ)
  exact ((h.analyticAt _).comp (analyticAt_snd.comp analyticAt_fst)).mul
    (analyticAt_const.mul analyticAt_snd).rexp'
theorem analytic_recover (w : Space (Space Q n) n × ℝ) : AnalyticAt ℝ (recover β) w := by
  let v := fun u : Space (Space Q n) n × ℝ => ((u.1.1.1,u.1.1.2+u.1.2),u.2)
  have h : AnalyticAt ℝ v w := ((analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)).prod
    ((analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)).add (analyticAt_snd.comp analyticAt_fst))).prod analyticAt_snd
  exact (analytic_slide β _).comp h
theorem analytic_extract (w : Space Q n) : AnalyticAt ℝ (extract r β s) w := by
  have h (i) : AnalyticAt ℝ (fun u : Space Q n => u.2 i) w :=
    ((ContinuousLinearMap.proj i : Amplitudes n →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd
  unfold extract
  refine (analyticAt_fst.prod (AnalyticAt.pi fun i => ?_)).prod (AnalyticAt.pi fun i => ?_)
  all_goals split <;> first | exact h _ | exact analyticAt_const
theorem limit {X : Type} {F : Filter X} {f : X → Space Q n} {z : X → ℝ} {p : Q} {v : ℝ}
    (hf : Tendsto f F (𝓝 (p,0))) (hz : Tendsto z F (𝓝 v)) :
    Tendsto (fun x => extract r β s (slide β (f x) (-z x))) F (𝓝 ((p,0),0)) := by
  have h := (analytic_slide β _).continuousAt.tendsto.comp (hf.prodMk_nhds hz.neg)
  have h₀ : slide β (p,0) (-v) = (p,0) := Prod.ext rfl (funext fun i => by simp [slide,monomials])
  have h₁ : extract r β s (p,0) = ((p,0),0) := by simp [extract]; rfl
  rw [h₀] at h
  rw [← h₁]
  exact (analytic_extract r β s _).continuousAt.tendsto.comp h
end Hilbert16.Interior.Scene.Collect
end
end -- module Hilbert16.Interior.SceneCollect
section -- module Hilbert16.Interior.SceneExchange
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Diagonal
variable {d : ℕ} {U : Generic (RegularField d)} {t z : Reading d}
theorem transverse.swap {x : Point (RegularField d)} (h : transverse t z x)
    {v : Plane} (hv : speed t x v ≠ 0) : transverse z t x := by
  obtain ⟨w,ht,hz⟩ := h
  refine ⟨speed z x w • v - speed z x v • w,?_,?_⟩
  · unfold speed
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  unfold speed at *
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ht,mul_zero,sub_zero]
  exact mul_ne_zero hz hv
theorem joint_swap {Q : Type} {n : ℕ} (r β : Fin n → ℚ) (a : Space Q n) (t v : ℝ) :
    joint β r a v t = joint r β a t v := by simp only [joint,add_comm]
namespace Sheet
variable (A : Sheet U)
theorem reverse_price (x : Point (RegularField d)) :
    (A.B x.1)⁻¹*Real.exp (((-A.k:ℚ):ℝ)*A.v x+((-A.l:ℚ):ℝ)*A.t x) = (A.price x)⁻¹ := by
  simp only [Rat.cast_neg,neg_mul,← neg_add_rev,Real.exp_neg,price,mul_inv_rev,mul_comm]
theorem exchange : ∃ b, LocalFrame U A.v A.t b := by
  obtain ⟨e,he⟩ := A.sign
  refine ⟨Damping.flip e A.dir,A.frame.state,A.frame.clock,A.frame.vertical,?_,?_⟩
  · filter_upwards [he,A.frame.inc,A.slope A.dir] with x h hi hs
    rw [Damping.flipped,hs,← mul_assoc]
    exact mul_pos h hi
  exact (A.frame.cross.and A.frame.inc).mono fun x h => h.1.swap h.2.ne'
public def swap : Sheet U where
  t := A.v
  v := A.t
  dir := A.exchange.choose
  frame := A.exchange.choose_spec
  smooth := A.smooth.mono fun _ h => h.symm
  Q := A.Q
  n := A.n
  point := A.point
  a := A.a
  r := A.β
  β := A.r
  powers i := (A.powers i).symm
  limit := A.limit.congr' (.of_forall fun _ => (joint_swap ..).symm)
  f w := (A.f w)⁻¹
  analytic := A.analytic.inv A.active
  active := inv_ne_zero A.active
  B x := (A.B x)⁻¹
  positive := A.positive.mono fun _ h => inv_pos.mpr h
  l := -A.k
  k := -A.l
  tracked := A.tracked.inv.congr (.of_forall fun x => (A.reverse_price x).symm)
  motion := by
    filter_upwards [A.motion,A.price_pos,A.unit_limit.eventually_ne A.active] with x h hp hv
    rw [A.reverse_price,joint_swap,h]
    change _ = (A.price x)⁻¹*(A.f (A.current x))⁻¹*(A.price x*A.f (A.current x)*_)
    change A.f (A.current x) ≠ 0 at hv
    field_simp
theorem swap_price (x) : A.swap.price x = (A.price x)⁻¹ := A.reverse_price x
end Sheet
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneExchange
section -- module Hilbert16.Interior.SceneLine
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac
variable {d : ℕ} {U : Generic (RegularField d)} {t v : Reading d} {b : Bool}
public def residual (t v : Reading d) (s h : RegularField d → ℝ) (x : Point (RegularField d)) :=
  v x-s x.1*t x-h x.1
variable (s h : RegularField d → ℝ) {x : Point (RegularField d)}
theorem Smooth.residual (ht : Smooth t x) (hv : Smooth v x) : Smooth (Scene.residual t v s h) x :=
  (hv.sub (ht.const_mul (s x.1))).sub_const (h x.1)
theorem speed_residual (ht : Smooth t x) (hv : Smooth v x) (w : Plane) :
    speed (residual t v s h) x w = speed v x w-s x.1*speed t x w :=
  speed_of_path (ht.residual s h hv) (((hv.deriv w).sub ((ht.deriv w).const_mul (s x.1))).sub_const (h x.1))
theorem Realized.residual (ht : Realized U t) (hv : Realized U v) : Realized U (Scene.residual t v s h) := by
  let a := fun y : Plane × Plane => y.1.2-y.2.1*y.1.1-y.2.2
  have ha (w) : AnalyticAt ℝ a w :=
    ((analyticAt_snd.comp analyticAt_fst).sub ((analyticAt_fst.comp analyticAt_snd).mul
      (analyticAt_fst.comp analyticAt_fst))).sub (analyticAt_snd.comp analyticAt_snd)
  have hc : Bridge.Formula univ a := (Bridge.Code.first.snd.sub (Bridge.Code.second.fst.mul Bridge.Code.first.fst)).sub Bridge.Code.second.snd
  exact ((ht.pair hv).pair (Realized.parameter U (fun p => (s p,h p)) )).map hc ha
theorem LocalFrame.residual (H : LocalFrame U t v b) (hs : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth v x) :
    LocalFrame U t (Scene.residual t v s h) b := by
  refine ⟨H.clock,H.clock.residual s h H.state,H.vertical,H.inc,?_⟩
  filter_upwards [H.cross,hs] with x h' hs
  obtain ⟨w,h₁,h₂⟩ := h'
  exact ⟨w,h₁,by rw [speed_residual s h hs.1 hs.2,h₁,mul_zero,sub_zero]; exact h₂⟩
namespace Sheet
variable (A : Sheet U)
public def slopeAt : ℚ := -A.l/A.k
public def intercept (a : RegularField d) := -Real.log (A.B a)/A.k
public def deviation := residual A.t A.v (fun _ => (A.slopeAt:ℝ)) A.intercept
theorem log_price (h : A.k ≠ 0) : ∀ᶠ x in U.tested, (A.k:ℝ)*A.deviation x = Real.log (A.price x) := by
  have hk : (A.k:ℝ) ≠ 0 := by exact_mod_cast h
  filter_upwards [A.positive] with x hx
  rw [price,Real.log_mul hx.ne' (Real.exp_ne_zero _),Real.log_exp]
  simp only [deviation,residual,slopeAt,intercept,Rat.cast_div,Rat.cast_neg]
  field_simp; ring
theorem price_eq (h : A.k ≠ 0) : ∀ᶠ x in U.tested, A.price x = Real.exp ((A.k:ℝ)*A.deviation x) := by
  filter_upwards [A.log_price h,A.price_pos] with x he hp
  rw [he,Real.exp_log hp]
theorem deviation_limit (h : A.k ≠ 0) {l : ℝ} (hl : 0 < l) (hp : Tendsto A.price U.tested (𝓝 l)) :
    Tendsto A.deviation U.tested (𝓝 (Real.log l/A.k)) := by
  have hk : (A.k:ℝ) ≠ 0 := by exact_mod_cast h
  refine (((Real.continuousAt_log hl.ne').tendsto.comp hp).div_const (A.k:ℝ)).congr' ?_
  filter_upwards [A.log_price h] with x he
  simp only [Function.comp_apply,← he,mul_div_cancel_left₀ _ hk]
end Sheet
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneLine
section -- module Hilbert16.Interior.SceneUnweighted
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Diagonal
variable {d : ℕ} {U : Generic (RegularField d)} {t z : Point (RegularField d) → ℝ} {b : Bool}
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {n : ℕ} {p : Q} {y : ℝ} {r : Fin n → ℚ} {a : RegularField d → Space Q n}
  {f : Space Q n × ℝ → ℝ}
theorem LocalFrame.unweighted (H : LocalFrame U t z b) (hr : ∀ i, r i ≠ 0)
    (hl : Tendsto (Damping.arg r a t) U.tested (𝓝 (p,0))) (hs : Tendsto z U.tested (𝓝 y))
    (ht : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth z x)
    (he : ∀ᶠ x in U.tested, speed z x (x.1.V x.2) = f (Damping.arg r a t x,z x)*speed t x (x.1.V x.2))
    (ha : AnalyticAt ℝ f ((p,0),y)) (hv : f ((p,0),y) ≠ 0 ∨ Root.slope f ((p,0),y) ≠ 0) :
    covered U := by
  by_cases h : f ((p,0),y) = 0
  · obtain ⟨D⟩ := Root.normalize r 0 ha h (hv.resolve_left (not_not.mpr h))
    refine Damping.cover D H hl hs ht hr (B := fun _ => 1) (.of_forall fun _ => zero_lt_one) rfl ?_
    simpa only [Rat.cast_zero,zero_mul,Real.exp_zero,one_mul] using he
  let v := fun w : KernelArg Q n => ((w.1,w.2.1),w.2.2+y)
  let F := Scene.box r hr 0 (f ∘ v)
  let q := fun u => ((a u).1,(a u).2,(1:ℝ))
  let w := fun x => z x-y
  have hv : AnalyticAt ℝ v (p,0,0) :=
    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
      ((analyticAt_snd.comp analyticAt_snd).add analyticAt_const)
  have ha' : AnalyticAt ℝ F.f (p,0,0) := ha.comp_of_eq hv (by simp [v])
  have hh (x) : argument F q t w x =
      ((Damping.arg r a t x).1,(Damping.arg r a t x).2,w x) :=
    Prod.ext rfl (Prod.ext (box_X _ _ _ _ (a x.1) _ _) rfl)
  have hz : Tendsto w U.tested (𝓝 0) := by simpa only [sub_self] using hs.sub_const y
  have hi : Tendsto (argument F q t w) U.tested (𝓝 (p,0,0)) :=
    (hl.fst_nhds.prodMk_nhds (hl.snd_nhds.prodMk_nhds hz)).congr' (.of_forall fun x => (hh x).symm)
  have hn : F.f (p,0,0) ≠ 0 := by simpa only [F,Scene.box,v,Function.comp_apply,zero_add] using h
  refine (H.shift y).box F q (box_grid r hr 0 (f ∘ v)) ha' hn hi (.of_forall fun _ => zero_le_one) ?_
  filter_upwards [he] with x hx
  change speed w x _ = F.gain _ _ * F.f (argument F q t w x) * _
  have hg : F.gain (q x.1) (t x) = 1 := by
    have he := box_gain r hr 0 (f ∘ v) (a x.1) 1 (t x)
    simpa only [Rat.cast_zero,zero_mul,Real.exp_zero,one_mul] using he
  rw [hg,hh,one_mul]
  simpa only [F,Scene.box,v,Function.comp_apply,Prod.mk.eta,w,sub_add_cancel,speed_sub] using hx
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneUnweighted
section -- module Hilbert16.Interior.SceneComparable
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Sheet
open Diagonal Dulac
variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)
public def repr (a : RegularField d) := Collect.initial A.r A.β A.slopeAt (A.a a) (A.intercept a)
public def times := Collect.exponents A.r A.β A.slopeAt
public def kernel (w : Space (Space A.Q.X A.n) A.n × ℝ) :=
  Real.exp ((A.k:ℝ)*w.2)*A.f (Collect.recover A.β w) - (A.slopeAt:ℝ)
theorem reg_kernel (y : ℝ) : AnalyticAt ℝ A.kernel (((A.point,0),0),y) :=
  ((analyticAt_const.mul analyticAt_snd).rexp'.mul
    (A.analytic.comp_of_eq (Collect.analytic_recover A.β _) (Collect.anchor ..))).sub analyticAt_const
theorem simple_kernel (hk : A.k ≠ 0) (y : ℝ) : Root.slope A.kernel (((A.point,0),0),y) ≠ 0 := by
  have he : (fun z => A.kernel (((A.point,0),0),z)) =
      fun z => Real.exp ((A.k:ℝ)*z)*A.f (A.point,0)-(A.slopeAt:ℝ) := by ext; simp [kernel,Collect.anchor]
  have hd := (((((hasDerivAt_id' y).const_mul (A.k:ℝ)).exp).mul_const (A.f (A.point,0))).sub_const (A.slopeAt:ℝ)).deriv
  unfold Root.slope
  rw [he,hd,mul_one]
  exact mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (by exact_mod_cast hk)) A.active
theorem collect (x) : Damping.arg A.times A.repr A.t x =
    Collect.extract A.r A.β A.slopeAt (Collect.slide A.β (A.current x) (-A.deviation x)) :=
  Collect.gather _ _ _ _ _ _ _ _ rfl
theorem comparable (hk : A.k ≠ 0) {l : ℝ} (hl : 0 < l) (hp : Tendsto A.price U.tested (𝓝 l)) : covered U := by
  have hs := A.deviation_limit hk hl hp
  have hF : LocalFrame U A.t A.deviation A.dir := A.frame.residual _ _ A.smooth
  have hL : Tendsto (Damping.arg A.times A.repr A.t) U.tested (𝓝 ((A.point,0),0)) :=
    (Collect.limit A.r A.β A.slopeAt A.limit hs).congr' (.of_forall fun x => (A.collect x).symm)
  refine hF.unweighted (Collect.nonzero A.r A.β A.slopeAt) hL hs ?_ ?_ (A.reg_kernel _) (.inr (A.simple_kernel hk _))
  · exact A.smooth.mono fun _ h => ⟨h.1,h.1.residual _ _ h.2⟩
  filter_upwards [A.motion,A.price_eq hk,A.smooth] with x h he hs
  change speed A.deviation x _ = A.kernel (Damping.arg A.times A.repr A.t x,A.deviation x)*_
  rw [kernel,collect,Collect.recover_slide,← he]
  change speed A.v x _ = A.price x*A.f (A.current x)*speed A.t x _ at h
  unfold deviation
  rw [speed_residual _ _ hs.1 hs.2,h]
  ring
end Hilbert16.Interior.Scene.Sheet
end
end -- module Hilbert16.Interior.SceneComparable
section -- module Hilbert16.Interior.SceneTinyLabel
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Tiny
open Diagonal Dulac
variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)
public abbrev Q := Space A.Q.X A.n
public abbrev Param := Q A × ℝ
public def kernel (w : KernelArg (Q A) A.n) :=
  Real.exp ((A.k:ℝ)*w.2.2)*A.f (Collect.recover A.β ((w.1,w.2.1),w.2.2))
public def B := box (Collect.exponents A.r A.β 0) (Collect.nonzero A.r A.β 0) A.l (kernel A)
public def args (w : Param A × ℝ) : Box.Params (Q A) A.n :=
  let v := Collect.initial A.r A.β 0 w.1.1 w.2
  (v.1,v.2,w.1.2*Real.exp ((A.k:ℝ)*w.2))
public def target (p : RegularField d) := (A.a p,A.B p)
theorem analytic : AnalyticAt ℝ (B A).f ((A.point,0),0,0) := by
  let x : KernelArg (Q A) A.n := ((A.point,0),0,0)
  let q := fun w : KernelArg (Q A) A.n => ((w.1,w.2.1),w.2.2)
  have h : AnalyticAt ℝ q x := (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
    (analyticAt_snd.comp analyticAt_snd)
  exact (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)).rexp'.mul
    ((A.analytic.comp_of_eq (Collect.analytic_recover A.β _) (Collect.anchor A.β A.point 0)).comp_of_eq h rfl)
theorem analytic_args (w : Param A × ℝ) : AnalyticAt ℝ (args A) w := by
  have h : AnalyticAt ℝ (fun w : Param A × ℝ => Collect.initial A.r A.β 0 w.1.1 w.2) w :=
    (Collect.analytic_extract A.r A.β 0 _).comp ((Collect.analytic_slide A.β _).comp
      ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd))
  exact (analyticAt_fst.comp h).prod ((analyticAt_snd.comp h).prod
    ((analyticAt_snd.comp analyticAt_fst).mul (analyticAt_const.mul analyticAt_snd).rexp'))
public def shift (w : Q A) (z : ℝ) := Collect.extract A.r A.β 0 (Collect.slide A.β w (-z))
theorem fields (x : Point (RegularField d)) (v : ℝ) :
    let a := args A (target A x.1,v)
    (a.1,(B A).X a (A.t x)) = shift A (A.current x) (A.v x-v) := by
  let w := Collect.initial A.r A.β 0 (A.a x.1) v
  have he := Collect.gather A.r A.β 0 (A.a x.1) v (A.t x) (A.v x) (A.v x-v) (by simp)
  exact Eq.trans (b := monomials (Collect.exponents A.r A.β 0) w (A.t x))
    (Prod.ext rfl (box_X _ _ _ _ w _ _)) he
theorem gain (x : Point (RegularField d)) (v : ℝ) :
    (B A).gain (args A (target A x.1,v)) (A.t x) = A.price x*Real.exp (-(A.k:ℝ)*(A.v x-v)) := by
  rw [show (B A).gain (args A (target A x.1,v)) (A.t x) = (A.B x.1*Real.exp ((A.k:ℝ)*v))*Real.exp ((A.l:ℝ)*A.t x)
      from box_gain _ _ _ _ (Collect.initial A.r A.β 0 (A.a x.1) v) _ _]
  simp only [Sheet.price,mul_assoc,← Real.exp_add]
  congr 2; ring
theorem equation (x : Point (RegularField d)) (v : ℝ) :
    let a := args A (target A x.1,v)
    (B A).gain a (A.t x)*(B A).f (a.1,(B A).X a (A.t x),A.v x-v) = A.ratio x := by
  let z := A.v x-v
  let a := args A (target A x.1,v)
  change (B A).gain a _*(Real.exp ((A.k:ℝ)*z)*A.f (Collect.recover A.β ((a.1,(B A).X a _),z))) = _
  rw [fields,shift,Collect.recover_slide,gain,Sheet.ratio]
  rw [← mul_assoc,mul_assoc (A.price x),← Real.exp_add]
  simp [z]
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {O : Domain (Q A)}
  {K : Set (Q A)} {ρ : ℝ} (G : (B A).Kit O K ρ ρ) (D : Frame P) (g : P →L[ℝ] Param A)
public def label : Box.Label P (Q A) A.n where
  B := B A
  O := O
  K := K
  ρ := ρ
  R := ρ
  A := G
  D := D.centered
  g w := args A (g w.1,D.z w)
  analytic _w h := (analytic_args A _).comp
    (((g.analyticAt _).comp analyticAt_fst).prod (D.analytic_z _ ((mem_both _ _ _).mp h).1))
end Hilbert16.Interior.Scene.Tiny
end
end -- module Hilbert16.Interior.SceneTinyLabel
section -- module Hilbert16.Interior.SceneVariation
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac
variable {α : Type} {V : Plane → Plane} {S : Set Plane} {p : α} {x y : Plane} {f g : Point α → ℝ}
theorem run_compare (hr : Surface.Runs V S x y)
    (he : ∀ z ∈ S, Smooth f (p,z) ∧ Smooth g (p,z) ∧ speed f (p,z) (V z) ≤ speed g (p,z) (V z)) :
    f (p,y)-f (p,x) ≤ g (p,y)-g (p,x) := by
  obtain ⟨T,γ,hT,rfl,rfl,hγ⟩ := hr
  let h := fun t => g (p,γ t)-f (p,γ t)
  have hh (t) (ht : t ∈ Icc 0 T) : ∃ a, 0 ≤ a ∧ HasDerivAt h a t := by
    obtain ⟨hv,hw⟩ := hγ t ht
    obtain ⟨hf,hg,hs⟩ := he _ hw
    exact ⟨_,sub_nonneg.mpr hs,(hg.hasFDerivAt.comp_hasDerivAt t hv).sub (hf.hasFDerivAt.comp_hasDerivAt t hv)⟩
  have hm : MonotoneOn h (Icc 0 T) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht => (hh t ht).choose_spec.2.continuousAt.continuousWithinAt)
    (fun t ht => (hh t (interior_subset ht)).choose_spec.2.differentiableAt.differentiableWithinAt)
    (fun t ht => by obtain ⟨a,ha,he⟩ := hh t (interior_subset ht); rw [he.deriv]; exact ha)
  have he := hm (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT.le
  unfold h at he
  linarith
theorem run_variation (hr : Surface.Runs V S x y)
    (he : ∀ z ∈ S, Smooth f (p,z) ∧ Smooth g (p,z) ∧ |speed f (p,z) (V z)| ≤ speed g (p,z) (V z)) :
    |f (p,y)-f (p,x)| ≤ g (p,y)-g (p,x) := by
  have hp := run_compare hr (fun u hu => ⟨(he u hu).1,(he u hu).2.1,(le_abs_self _).trans (he u hu).2.2⟩)
  have hn : -f (p,y) - -f (p,x) ≤ g (p,y)-g (p,x) := by
    refine run_compare (f := fun x => -f x) hr fun u hu => ?_
    obtain ⟨hf,hg,hh⟩ := he u hu
    refine ⟨hf.neg,hg,?_⟩
    have h : speed (fun x => -f x) (p,u) (V u) = -speed f (p,u) (V u) :=
      speed_of_path hf.neg (hf.deriv (V u)).neg
    rw [h]
    exact (neg_le_abs _).trans hh
  exact abs_le.mpr ⟨by linarith,hp⟩
variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)
namespace Sheet
theorem price_deriv {x : Point (RegularField d)} (ht : Smooth A.t x) (hv : Smooth A.v x) :
    Smooth A.price x ∧ ∀ v, speed A.price x v =
      A.price x*((A.l:ℝ)*speed A.t x v+(A.k:ℝ)*speed A.v x v) := by
  have hs : Smooth A.price x :=
    ((ht.const_mul (A.l:ℝ)).add (hv.const_mul (A.k:ℝ))).exp.const_mul (A.B x.1)
  refine ⟨hs,fun v => speed_of_path hs ?_⟩
  have h := (((ht.deriv v).const_mul (A.l:ℝ)).add ((hv.deriv v).const_mul (A.k:ℝ))).exp.const_mul (A.B x.1)
  exact h.congr_deriv (by simp [path_zero,mul_assoc,price])
theorem primitive (hl : A.l ≠ 0) (hp : Tendsto A.price U.tested (𝓝 0)) :
    ∃ g : Reading d, Tendsto g U.tested (𝓝 0) ∧ ∀ᶠ x in U.tested, Smooth A.v x ∧ Smooth g x ∧
      |speed A.v x (oriented A.dir x.1.V x.2)| ≤ speed g x (oriented A.dir x.1.V x.2) := by
  have hn : (A.l:ℝ) ≠ 0 := by exact_mod_cast hl
  let c := (|A.f (A.point,0)|+1)/(A.l:ℝ)
  let g := fun x => c*A.price x
  have hg : Tendsto g U.tested (𝓝 0) := by simpa only [mul_zero] using hp.const_mul c
  have hs : Tendsto A.ratio U.tested (𝓝 0) := by
    have h := hp.mul A.unit_limit
    rw [zero_mul] at h
    exact h
  have ha := ((hs.const_mul (A.k:ℝ)).const_add (A.l:ℝ)).const_mul c
  have he : |A.f (A.point,0)| < c*((A.l:ℝ)+(A.k:ℝ)*0) := by simp [c,hn]
  have hm := A.unit_limit.abs.eventually_lt ha he
  refine ⟨g,hg,?_⟩
  filter_upwards [A.smooth,A.slope A.dir,A.frame.inc,A.price_pos,hm] with x hd hv ht hp hf
  let v := oriented A.dir x.1.V x.2
  obtain ⟨ha,hb⟩ := A.price_deriv hd.1 hd.2
  have he : Smooth g x := ha.const_mul c
  have hr : speed g x v = c*speed A.price x v := speed_of_path he ((ha.deriv v).const_mul c)
  refine ⟨hd.2,he,?_⟩
  rw [hr,hb,hv,abs_mul,abs_of_pos ht,ratio,abs_mul,abs_of_pos hp]
  have h := mul_le_mul_of_nonneg_left hf.le (mul_nonneg hp.le ht.le)
  simp only [Function.comp_apply,ratio] at h
  calc
    _ = A.price x * speed A.t x (oriented A.dir x.1.V x.2) * |A.f (A.current x)| := by ring
    _ ≤ A.price x * speed A.t x (oriented A.dir x.1.V x.2) * (c * (↑A.l + ↑A.k * (A.price x * A.f (A.current x)))) := h
    _ = _ := by dsimp only [v]; ring
end Sheet
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneVariation
section -- module Hilbert16.Interior.SceneTiny
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Diagonal
variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)
theorem uniform_near {E : Type} [PseudoMetricSpace E] {p : E} {ok : E × ℝ → Prop}
    (h : ∀ᶠ w in 𝓝 (p,0), ok w) :
    ∃ δ > 0, ∀ᶠ w in 𝓝 p, ∀ z : ℝ, |z| < δ → ok (w,z) := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ,hδ,?_⟩
  filter_upwards [Metric.ball_mem_nhds p hδ] with w hw z hz
  apply h
  simpa only [Metric.mem_ball,Prod.dist_eq,dist_zero_right,Real.norm_eq_abs,max_lt_iff]
    using And.intro (Metric.mem_ball.mp hw) hz
namespace Tiny
variable {O : Domain (Q A)} {K : Set (Q A)} {ρ : ℝ} (G : (B A).Kit O K ρ ρ)
public def ok (x : Point (RegularField d)) (v : ℝ) :=
  let a := args A (target A x.1,v)
  a.1 ∈ O.U ∧ ‖(B A).X a (A.t x)‖ < G.cap ∧ |(B A).gain a (A.t x)| < G.cap
theorem near (ho : (A.point,0) ∈ O.U) (hp : Tendsto A.price U.tested (𝓝 0)) :
    ∃ δ > 0, ∀ᶠ x in U.tested, ∀ v, |A.v x-v| < δ → ok A G x v := by
  let W := (Q A × ℝ) × ℝ
  let p : Q A × ℝ := ((A.point,0),0)
  let u := fun w : W => shift A w.1.1 w.2
  let v := fun w : W => w.1.2*Real.exp (-(A.k:ℝ)*w.2)
  have hu : Tendsto u (𝓝 (p,0)) (𝓝 ((A.point,0),0)) :=
    Collect.limit A.r A.β 0 (continuousAt_fst.tendsto.comp continuousAt_fst.tendsto) continuousAt_snd.tendsto
  have hv : Tendsto v (𝓝 (p,0)) (𝓝 0) := by
    have he : ContinuousAt v (p,0) := by unfold v; fun_prop
    simpa only [v,p,zero_mul] using he.tendsto
  have h := (hu.fst_nhds.prodMk_nhds (hu.snd_nhds.prodMk_nhds hv)).eventually (near_input ho G.pos)
  obtain ⟨δ,hδ,ht⟩ := uniform_near h
  refine ⟨δ,hδ,?_⟩
  filter_upwards [(A.limit.prodMk_nhds hp).eventually ht] with x hx y hy
  have hh := hx _ hy
  change (shift A (A.current x) (A.v x-y)).1 ∈ O.U ∧ ‖(shift A (A.current x) (A.v x-y)).2‖ < G.cap ∧
    |A.price x*Real.exp (-(A.k:ℝ)*(A.v x-y))| < G.cap at hh
  rw [← fields,← gain] at hh
  exact hh
theorem test (hl : A.l ≠ 0) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (D : Frame P)
    (g : P →L[ℝ] Param A) {a : RegularField d} {p : P} {S : Set Plane} {x y : Plane}
    (hq : g p = target A a) (hR : D.Regular p (oriented A.dir a.V) S) (hF : OnFrame A.t A.v D p a S)
    (he : ∀ u ∈ S, speed A.v (a,u) (oriented A.dir a.V u) = A.ratio (a,u)*speed A.t (a,u) (oriented A.dir a.V u))
    (hx : x ∈ S) (hy : y ∈ S) (h₁ : ok A G (a,x) (A.v (a,x))) (h₂ : ok A G (a,y) (A.v (a,x))) :
    (Entry.small (label A G D g)).test p (oriented A.dir a.V) S x y := by
  let L := label A G D g
  have hg (u) (hu : u ∈ S) : L.g (p,u) = args A (target A a,A.v (a,u)) := by
    change args A (g p,D.state p u) = _
    rw [hq,hF.state _ hu]
  have ht (w u) (hu : u ∈ S) : L.D.time (p,w) u = A.t (a,u) := hF.time _ hu
  have hs (w) (hw : w ∈ S) (u) (hu : u ∈ S) : L.D.state (p,w) u = A.v (a,u)-A.v (a,w) :=
    congrArg₂ (·-·) (hF.state _ hu) (hF.state _ hw)
  have hrel : L.Relation p (oriented A.dir a.V) S := by
    refine fun w hw => ⟨hR.centered hw,fun u hu _ => ?_⟩
    dsimp only
    rw [hg w hw,ht w u hu,hs w hw u hu]
    change fderiv ℝ (D.centered.state (p,w)) u _ = (B A).gain _ _*(B A).f (_, (B A).X _ _, _)*D.speed _ _ _
    rw [Frame.center_derivative,equation A (a,u) (A.v (a,w)),Frame.speed,hF.dt _ hu,hF.dz _ hu]
    exact he u hu
  have hc : |L.peakGain p x y| < G.cap := by
    simp only [Box.Label.peakGain,Box.amount,peak,hg _ hx,ht x x hx,ht x y hy]
    split
    · exact h₁.2.2
    exact h₂.2.2
  have hw : (B A).weighted = true := by simp [B,Scene.box,hl]
  refine ⟨hrel,?_,(B A).gains_of_tiny hw hc,?_,?_,?_⟩
  · rw [hg _ hx]; exact h₁.1
  · rw [hg _ hx,ht _ _ hx]; exact h₁.2.1
  · rw [hg _ hx,ht _ _ hy]; exact h₂.2.1
  rw [hs _ hx _ hx,sub_self,abs_zero]
  exact G.pos
open Bridge (Code Formula)
theorem coded_args : Formula univ (args A) := by
  have hv : Formula univ (Collect.extract (Q := A.Q.X) A.r A.β 0) := by
    refine (Code.first.pair (Code.pi fun i => ?_)).pair (Code.pi fun i => ?_)
    · by_cases h : Collect.rate A.r A.β 0 i = 0
      · simpa only [Collect.extract,h,↓reduceIte] using (Code.second.proj i : Formula (univ : Set (Q A)) _)
      simpa only [Collect.extract,h,↓reduceIte] using (Code.const (0:ℝ) : Formula (univ : Set (Q A)) _)
    by_cases h : Collect.rate A.r A.β 0 i = 0
    · simpa only [Collect.extract,h,↓reduceIte] using (Code.const (0:ℝ) : Formula (univ : Set (Q A)) _)
    simpa only [Collect.extract,h,↓reduceIte] using (Code.second.proj i : Formula (univ : Set (Q A)) _)
  have hg : Formula univ (fun w : Param A × ℝ => Collect.initial A.r A.β 0 w.1.1 w.2) :=
    ((Code.first.fst.pair Code.second).map (Damping.formula_monomials A.β)).map hv
  exact hg.fst.pair (hg.snd.pair (Code.first.snd.mul ((Code.const _).mul Code.second).exp))
end Tiny
theorem Sheet.tiny (hl : A.l ≠ 0) (hp : Tendsto A.price U.tested (𝓝 0)) : covered U := by
  intro M hM
  obtain ⟨O,K,ρ,G,ho,hO,hC⟩ := hM.box (pack (Tiny.Q A)) (Tiny.B A) (box_grid _ (Collect.nonzero A.r A.β 0) A.l (Tiny.kernel A)) (Tiny.analytic A)
  obtain ⟨δ,hδ,he⟩ := Tiny.near A G ho hp
  obtain ⟨v,hv,hr⟩ := A.primitive hl hp
  have hh := hv.abs.eventually_lt_const (show |(0:ℝ)| < δ/2 by simpa using half_pos hδ)
  refine A.frame.cover (Tiny.target A) ((A.slope A.dir).and (he.and (hh.and hr))) fun P D g hD =>
    ⟨.small (pack (Tiny.Q A)) A.n (Tiny.label A G D g),Bridge.small _ hD.centered
      (((Bridge.Code.first.apply g).pair hD.center_input).map (Tiny.coded_args A)) hO hC,?_⟩
  intro a p S hq hR hF he x y hr
  have hx := he _ hr.start
  have hy := he _ hr.stop
  have hb := run_variation hr (fun u hu => (he u hu).2.2.2)
  have ht : |A.v (a,y)-A.v (a,x)| < δ := by
    linarith [(abs_lt.mp hx.2.2.1).1,(abs_lt.mp hy.2.2.1).2]
  exact Tiny.test A G hl D g hq hR hF (fun u hu => (he u hu).1) hr.start hr.stop
    (hx.2.1 _ (by simpa using hδ)) (hy.2.1 _ ht)
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneTiny
section -- module Hilbert16.Interior.SceneCone
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Affine
open TwoClock
variable {m n : ℕ}
public def rates (r β : Fin n → ℚ) (σ l : ℝ) : Rates n where
  left i := decide ((r i:ℝ)+(β i:ℝ)*σ*l < 0)
  α i := rate (decide ((r i:ℝ)+(β i:ℝ)*σ*l < 0)) (r i)
  β i := rate (decide ((r i:ℝ)+(β i:ℝ)*σ*l < 0)) ((β i:ℝ)*σ)
theorem physical (r β : Fin n → ℚ) (σ l : ℝ) (a : Amplitudes n) (k t : ℝ) (i : Fin n) :
    (rates r β σ l).physical a k t i = a i*Real.exp (((r i:ℝ)+(β i:ℝ)*σ*k)*t) := by
  by_cases h : (r i:ℝ)+(β i:ℝ)*σ*l < 0 <;> simp [Rates.physical,rates,wave,rate,h,add_comm]
theorem at_limit (r β : Fin n → ℚ) (σ l : ℝ) (i) :
    (rates r β σ l).α i + (rates r β σ l).β i*l = |(r i:ℝ)+(β i:ℝ)*σ*l| := by
  by_cases h : (r i:ℝ)+(β i:ℝ)*σ*l < 0
  · simp [rates,rate,h,abs_of_neg h]; ring
  simp [rates,rate,h,abs_of_nonneg (le_of_not_gt h)]
variable (u : Fin m → ℚ) (r β : Fin n → ℚ) (σ l : ℝ)
  (hr : ∀ i, (r i:ℝ)+(β i:ℝ)*σ*l ≠ 0)
public def cone : Cone m n where
  slow := rates 0 u σ 1
  fast := rates r β σ l
  minimum i := |(r i:ℝ)+(β i:ℝ)*σ*l|/2
  positive i := half_pos (abs_pos.mpr (hr i))
  low := 0
  high := l+1
  nonneg := le_rfl
theorem slow_rate (i : Fin m) (k : ℝ) :
    (rates 0 u σ 1).α i + (rates 0 u σ 1).β i*k = |(u i:ℝ)*σ| *k := by
  have h₀ : (rates 0 u σ 1).α i = 0 := by simp [rates,rate]
  have h := at_limit 0 u σ 1 i
  simp only [Pi.zero_apply,Rat.cast_zero,h₀,zero_add,mul_one] at h
  rw [h₀,h,zero_add]
theorem neighborhood (hu : ∀ i, u i ≠ 0) (hs : σ ≠ 0) :
    ∀ᶠ k in 𝓝 l, 0 < k → (cone u r β σ l hr).slopes k := by
  let A := rates r β σ l
  have h (i) : ∀ᶠ k in 𝓝 l, |(r i:ℝ)+(β i:ℝ)*σ*l|/2 < A.α i + A.β i*k := by
    have hc : ContinuousAt (fun k => A.α i+A.β i*k) l := by fun_prop
    apply hc.tendsto.eventually_const_lt
    rw [at_limit]
    exact half_lt_self (abs_pos.mpr (hr i))
  filter_upwards [Iio_mem_nhds (lt_add_one l),eventually_all.mpr h] with k hk h hp
  refine ⟨hp,hk,fun i => ?_,h⟩
  change 0 < (rates 0 u σ 1).α i + (rates 0 u σ 1).β i*k
  rw [slow_rate]
  exact mul_pos (abs_pos.mpr (mul_ne_zero (by exact_mod_cast hu i) hs)) hp
end Hilbert16.Interior.Scene.Affine
end
end -- module Hilbert16.Interior.SceneCone
section -- module Hilbert16.Interior.SceneFast
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Diagonal Dulac
variable {α : Type} {U : Generic α} {n : ℕ} {f : Fin n → Point α → ℝ} {x : Point α}
theorem smooth_sum (h : ∀ i, Smooth (f i) x) (v : Plane) :
    Smooth (fun x => ∑ i, f i x) x ∧ speed (fun x => ∑ i, f i x) x v = ∑ i, speed (f i) x v := by
  have hh : Smooth (fun x => ∑ i, f i x) x := DifferentiableAt.fun_sum fun i _ => h i
  exact ⟨hh,speed_of_path hh (HasDerivAt.fun_sum fun i _ => (h i).deriv v)⟩
variable {Q : Type} (r β : Fin n → ℚ) (a : α → Space Q n) (t z : Point α → ℝ)
public def fast (x : Point α) := (joint r β (a x.1) (t x) (z x)).2
theorem absolute_deriv (i : Fin n) (ht : Smooth t x) (hz : Smooth z x) (v : Plane) :
    let y := fun x => |fast r β a t z x i|
    Smooth y x ∧ speed y x v = y x*((r i:ℝ)*speed t x v + (β i:ℝ)*speed z x v) := by
  let y := fun u : Point α => |(a u.1).2 i| * Real.exp ((r i:ℝ)*t u + (β i:ℝ)*z u)
  have he : (fun x => |fast r β a t z x i|) = y := by ext; simp [fast,joint,abs_mul,y]
  rw [he]
  have h : Smooth y x :=
    ((ht.const_mul (r i:ℝ)).add (hz.const_mul (β i:ℝ))).exp.const_mul |(a x.1).2 i|
  refine ⟨h,speed_of_path h ?_⟩
  have hh := (((ht.deriv v).const_mul (r i:ℝ)).add ((hz.deriv v).const_mul (β i:ℝ))).exp.const_mul |(a x.1).2 i|
  exact hh.congr_deriv (by simp [path_zero,mul_assoc,y])
theorem fast_primitive {w : Point α → Plane} {u : Point α → ℝ}
    (hl : Tendsto (fast r β a t z) U.tested (𝓝 0))
    (hs : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth z x ∧ 0 < u x)
    (hv : ∀ i, ∃ l : ℝ, l ≠ 0 ∧ Tendsto
      (fun x => ((r i:ℝ)*speed t x (w x)+(β i:ℝ)*speed z x (w x))/u x) U.tested (𝓝 l))
    (C : ℝ) :
    ∃ g : Point α → ℝ, Tendsto g U.tested (𝓝 0) ∧ ∀ᶠ x in U.tested,
      Smooth g x ∧ C*‖fast r β a t z x‖*u x ≤ speed g x (w x) := by
  choose l hn hm using hv
  let M := |C|+1
  have hM : 0 < M := by unfold M; positivity
  let c := fun i => (M+1)/l i
  let y := fast r β a t z
  let H := fun i x => c i*|y x i|
  have h₀ (i) : Tendsto (H i) U.tested (𝓝 0) := by
    simpa only [Pi.zero_apply,abs_zero,mul_zero] using ((tendsto_pi_nhds.mp hl i).abs.const_mul (c i))
  have h₁ (i) : ∀ᶠ x in U.tested, Smooth (H i) x ∧ |y x i| *(M*u x) ≤ speed (H i) x (w x) := by
    have he : M < c i*l i := by simp [c,hn i]
    filter_upwards [hs,((hm i).const_mul (c i)).eventually_const_lt he] with x hs hv
    obtain ⟨ha,hb⟩ := absolute_deriv r β a t z i hs.1 hs.2.1 (w x)
    have h : Smooth (H i) x := ha.const_mul (c i)
    have hh : speed (H i) x (w x) = c i*speed (fun x => |y x i|) x (w x) :=
      speed_of_path h ((ha.deriv _).const_mul (c i))
    rw [← mul_div_assoc,lt_div_iff₀ hs.2.2] at hv
    refine ⟨h,?_⟩
    rw [hh,hb,mul_left_comm (c i)]
    exact mul_le_mul_of_nonneg_left hv.le (abs_nonneg _)
  let g := fun x => ∑ i, H i x
  have hg : Tendsto g U.tested (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => h₀ i)
  refine ⟨g,hg,?_⟩
  filter_upwards [hs,eventually_all.mpr h₁] with x hs h
  obtain ⟨ha,hb⟩ := smooth_sum (fun i => (h i).1) (w x)
  refine ⟨ha,?_⟩
  have ht : ‖y x‖ ≤ ∑ i, |y x i| := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))).mpr fun i => ?_
    exact Finset.single_le_sum (f := fun i => |y x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  calc
    _ ≤ M*‖y x‖*u x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)) hs.2.2.le
    _ = ‖y x‖*(M*u x) := by ring
    _ ≤ (∑ i, |y x i|)*(M*u x) := mul_le_mul_of_nonneg_right ht (mul_pos hM hs.2.2).le
    _ ≤ _ := by rw [Finset.sum_mul,hb]; exact Finset.sum_le_sum fun i _ => (h i).2
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneFast
section -- module Hilbert16.Interior.SceneEnvelope
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Hilbert16.Interior.Scene
open Diagonal
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {m n : ℕ} {p : Q} {f : KernelArg (Space Q m) n → ℝ}
theorem local_envelope (E : Profile n) (h : AnalyticAt ℝ f ((p,0),0,0)) :
    ∃ (O : Domain Q) (K : Set Q) (d ρ : ℝ), p ∈ O.U ∧ O.U ⊆ K ∧ 0 < d ∧ 0 < ρ ∧
      Nonempty (Envelope f (K ×ˢ closedBall 0 d) ρ ρ E) := by
  obtain ⟨L,M,ρ,ho,hk,hM,hρ,h⟩ := near_box h.eventually_analyticAt
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp (L.isOpen.mem_nhds ho)
  obtain ⟨O,hp,hO⟩ := inner_domain (closedBall_mem_nhds p (half_pos hδ))
  let K := closedBall p (δ/2)
  have hs : K ×ˢ closedBall 0 (δ/2) ⊆ M := by
    intro w hw
    apply hk (he ?_)
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨(mem_closedBall.mp hw.1).trans_lt (half_lt_self hδ),
      (mem_closedBall.mp hw.2).trans_lt (half_lt_self hδ)⟩
  exact ⟨O,K,δ/2,ρ,hp,hO,half_pos hδ,hρ,Envelope.construct E
    ((isCompact_closedBall ..).prod (isCompact_closedBall ..)) hρ hρ
    (fun w hw => h w ⟨hs hw.1,hw.2⟩)⟩
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneEnvelope
section -- module Hilbert16.Interior.SceneLineData
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Affine
open Dulac Diagonal TwoClock
variable {Q : Type} {m n : ℕ}
public abbrev W (Q : Type) (m n : ℕ) := Space (Space Q m) n
public def reset (x : W Q m n) : W Q m n := (x.1,0)
public def slide (u : Fin m → ℚ) (β : Fin n → ℚ) (x : W Q m n) (s : ℝ) : W Q m n :=
  (monomials u x.1 s,(monomials β x s).2)
public def current (u : Fin m → ℚ) (r β : Fin n → ℚ) (x : W Q m n) (t v : ℝ) : W Q m n :=
  (monomials u x.1 v,(joint r β x t v).2)
variable (u : Fin m → ℚ) (r β : Fin n → ℚ) (σ l : ℝ)
theorem current_slide (x : W Q m n) (t v s : ℝ) :
    slide u β (current u r β x t v) s = current u r β x t (v+s) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_) <;>
    simp only [slide,current,monomials,joint,mul_assoc,← Real.exp_add,mul_add,add_assoc]
theorem slide_reset (x : W Q m n) (s : ℝ) :
    slide u β (reset x) s = reset (slide u β x s) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp [slide,reset,monomials]
theorem slide_anchor (a : Q) (s : ℝ) : slide u β ((a,0),0) s = ((a,0),0) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_) <;> simp [slide,monomials]
public def kernel (F : W Q m n → ℝ) (x : KernelArg (Space Q m) n) :=
  F (slide u β (x.1,x.2.1) x.2.2)
public def args (a : W Q m n) (c s : ℝ) : Info Q m n :=
  let x := slide u β a s
  (x.1,x.2,c)
variable (hr : ∀ i, (r i:ℝ)+(β i:ℝ)*σ*l ≠ 0)
public def view (C : Cone m n) (a : Info Q m n) (t : ℝ) : W Q m n :=
  ((a.1.1,C.slow.physical a.1.2 a.2.2 t),C.fast.physical a.2.1 a.2.2 t)
theorem fields (a : W Q m n) (c s t : ℝ) :
    view (cone u r β σ l hr) (args u β a c s) t = current u r β a t (s+σ*c*t) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_) <;>
    simp only [view,cone,args,physical,slide,current,monomials,joint,mul_assoc,← Real.exp_add,
      Pi.zero_apply,Rat.cast_zero,zero_add] <;> congr 2 <;> ring
theorem field_eq (F : W Q m n → ℝ) (a : W Q m n) (c s t v : ℝ) :
    (cone u r β σ l hr).velocity (kernel u β F) (args u β a c s) t (v-σ*c*t-s) =
      F (current u r β a t v)-F (reset (current u r β a t v)) := by
  let x := view (cone u r β σ l hr) (args u β a c s) t
  let z := v-σ*c*t-s
  have he : slide u β x z = current u r β a t v := by
    unfold x
    rw [fields,current_slide,show s+σ*c*t+z = v by unfold z; ring]
  change F (slide u β x z) - F (slide u β (reset x) z) = _
  rw [slide_reset,he]
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]
theorem analytic_slide (x : W Q m n × ℝ) : AnalyticAt ℝ (fun x : W Q m n × ℝ => slide u β x.1 x.2) x :=
  ((Collect.analytic_slide u _).comp ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)).prod
    (analyticAt_snd.comp (Collect.analytic_slide β _))
theorem analytic_kernel {F : W Q m n → ℝ} {p : Q} (h : AnalyticAt ℝ F ((p,0),0)) :
    AnalyticAt ℝ (kernel u β F) ((p,0),0,0) := by
  let x : KernelArg (Space Q m) n := ((p,0),0,0)
  have he : AnalyticAt ℝ (fun x : KernelArg (Space Q m) n => ((x.1,x.2.1),x.2.2)) x :=
    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)
  exact h.comp_of_eq ((analytic_slide u β _).comp he) (slide_anchor u β p 0)
theorem analytic_args (x : (W Q m n × ℝ) × ℝ) :
    AnalyticAt ℝ (fun w : (W Q m n × ℝ) × ℝ => args u β w.1.1 w.1.2 w.2) x := by
  have h := (analytic_slide u β _).comp (((analyticAt_fst.comp (analyticAt_fst (p := x))).prod analyticAt_snd))
  exact (analyticAt_fst.comp h).prod ((analyticAt_snd.comp h).prod (analyticAt_snd.comp analyticAt_fst))
end Hilbert16.Interior.Scene.Affine
end
end -- module Hilbert16.Interior.SceneLineData
section -- module Hilbert16.Interior.SceneAffine
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Affine
open Dulac Diagonal TwoClock
variable {Q : Type} {m n : ℕ}
theorem slide_zero (u : Fin m → ℚ) (β : Fin n → ℚ) (x : W Q m n) : slide u β x 0 = x := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_) <;> simp [slide,monomials]
theorem near_anchor [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {p : Q} {O : Domain Q} (ho : p ∈ O.U) {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) :
    ∀ᶠ w : W Q m n in 𝓝 ((p,0),0), w.1.1 ∈ O.U ∧ ‖w.1.2‖ < d ∧ ‖w.2‖ < δ := by
  have h := (tendsto_id : Tendsto id (𝓝 (((p,0),0) : W Q m n)) (𝓝 (((p,0),0) : W Q m n)))
  exact (h.fst_nhds.fst_nhds.eventually (O.isOpen.mem_nhds ho)).and
    ((h.fst_nhds.snd_nhds.norm.eventually_lt_const (by simpa using hd)).and
     (h.snd_nhds.norm.eventually_lt_const (by simpa using hδ)))
variable {d : ℕ} (U : Generic (RegularField d))
public structure Data where
  t : Reading d
  v : Reading d
  b : Bool
  frame : LocalFrame U t v b
  smooth : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth v x
  Q : FiniteSpace
  m : ℕ
  n : ℕ
  a : RegularField d → W Q.X m n
  u : Fin m → ℚ
  r : Fin n → ℚ
  β : Fin n → ℚ
  p : Q.X
  limit : Tendsto (fun x => current u r β (a x.1) (t x) (v x)) U.tested (𝓝 ((p,0),0))
  σ : ℝ
  c : RegularField d → ℝ
  l : ℝ
  positive : ∀ᶠ x in U.tested, 0 < c x.1
  speed_limit : Tendsto (fun x => c x.1) U.tested (𝓝 l)
  active : σ ≠ 0
  slow : ∀ i, u i ≠ 0
  quick : ∀ i, (r i:ℝ)+(β i:ℝ)*σ*l ≠ 0
  F : W Q.X m n → ℝ
  analytic : AnalyticAt ℝ F ((p,0),0)
  motion : ∀ᶠ x in U.tested,
    let w := current u r β (a x.1) (t x) (v x)
    speed v x (x.1.V x.2) = (σ*c x.1+(F w-F (reset w)))*speed t x (x.1.V x.2)
namespace Data
variable {U} (A : Data U)
public def C := cone A.u A.r A.β A.σ A.l A.quick
public def atPoint (x : Point (RegularField d)) := current A.u A.r A.β (A.a x.1) (A.t x) (A.v x)
public def err (x : Point (RegularField d)) := A.F (A.atPoint x)-A.F (reset (A.atPoint x))
public def angle (p : RegularField d) := A.σ*A.c p
public def dev := residual A.t A.v A.angle 0
public def w (x : Point (RegularField d)) := oriented A.b x.1.V x.2
theorem error_limit : Tendsto A.err U.tested (𝓝 0) := by
  have h := A.analytic.continuousAt.tendsto
  have hr := (h.comp A.limit).sub (h.comp (A.limit.fst_nhds.prodMk_nhds tendsto_const_nhds))
  rw [sub_self] at hr
  exact hr
theorem relation : ∀ᶠ x in U.tested, speed A.v x (A.w x) = (A.angle x.1+A.err x)*speed A.t x (A.w x) :=
  A.motion.mono fun _ h => orient_speed h A.b
theorem dev_speed : ∀ᶠ x in U.tested, Smooth A.dev x ∧ speed A.dev x (A.w x) = A.err x*speed A.t x (A.w x) := by
  filter_upwards [A.smooth,A.relation] with x hs he
  refine ⟨hs.1.residual _ _ hs.2,?_⟩
  rw [dev,speed_residual _ _ hs.1 hs.2,he]
  ring
theorem primitive {M : ℝ} (he : ∀ᶠ x in U.tested, |A.err x| ≤ M*‖(A.atPoint x).2‖) :
    ∃ g : Reading d, Tendsto g U.tested (𝓝 0) ∧ ∀ᶠ x in U.tested, Smooth A.dev x ∧ Smooth g x ∧
      |speed A.dev x (A.w x)| ≤ speed g x (A.w x) := by
  let z := fun x => speed A.t x (A.w x)
  have h := (A.speed_limit.const_mul A.σ).add A.error_limit
  rw [add_zero] at h
  have hv (i) : ∃ l : ℝ, l ≠ 0 ∧ Tendsto
      (fun x => ((A.r i:ℝ)*speed A.t x (A.w x)+(A.β i:ℝ)*speed A.v x (A.w x))/z x) U.tested (𝓝 l) := by
    refine ⟨_,A.quick i,?_⟩
    have hh := (h.const_mul (A.β i:ℝ)).const_add (A.r i:ℝ)
    rw [← mul_assoc] at hh
    refine hh.congr' ?_
    filter_upwards [A.relation,A.frame.inc] with x hx hz
    rw [hx,eq_div_iff (show z x ≠ 0 from hz.ne')]
    unfold angle z
    ring
  obtain ⟨g,hg,hb⟩ := fast_primitive A.r A.β A.a A.t A.v A.limit.snd_nhds
    ((A.smooth.and A.frame.inc).mono fun _ h => ⟨h.1.1,h.1.2,h.2⟩) hv M
  refine ⟨g,hg,?_⟩
  filter_upwards [hb,he,A.dev_speed,A.frame.inc] with x hb he hs hi
  refine ⟨hs.1,hb.1,?_⟩
  rw [hs.2,abs_mul,abs_of_pos (show 0 < speed A.t x (A.w x) from hi)]
  exact (mul_le_mul_of_nonneg_right he hi.le).trans hb.2
end Data
end Hilbert16.Interior.Scene.Affine
end
end -- module Hilbert16.Interior.SceneAffine
section -- module Hilbert16.Interior.SceneAffineLabel
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Affine
open Bridge (Formula Code)
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {m n : ℕ}
theorem formula_args (u : Fin m → ℚ) (β : Fin n → ℚ) :
    Formula univ (fun w : (W Q m n × ℝ) × ℝ => args u β w.1.1 w.1.2 w.2) :=
  ((Code.first.fst.fst.pair .second).map (Damping.formula_monomials u)).pair
    (((Code.first.fst.pair .second).map (Damping.formula_monomials β)).snd.pair Code.first.snd)
end Hilbert16.Interior.Scene.Affine
namespace Hilbert16.Interior.Scene.Affine.Data
open Dulac Diagonal TwoClock
variable {d : ℕ} {U : Generic (RegularField d)} (A : Data U)
public abbrev Param := W A.Q.X A.m A.n × ℝ
public def target (x : RegularField d) : A.Param := (A.a x,A.c x)
public abbrev Kit (K : Set A.Q.X) (h ρ : ℝ) :=
  Envelope (Affine.kernel A.u A.β A.F) (TwoClock.working K h) ρ ρ A.C.envelope
variable {O : Domain A.Q.X} {K : Set A.Q.X} {h ρ : ℝ} (G : A.Kit K h ρ)
theorem bound (ho : A.p ∈ O.U) (hk : O.U ⊆ K) (hd : 0 < h) :
    ∀ᶠ x in U.tested, |A.err x| ≤ G.C*‖(A.atPoint x).2‖ := by
  filter_upwards [A.limit.eventually (near_anchor ho hd G.radius)] with x hx
  let y := A.atPoint x
  have hr := G.bound y.1 ⟨hk hx.1,mem_closedBall_zero_iff.mpr hx.2.1.le⟩ y.2 hx.2.2.le 0
    (by simpa using G.radius.le)
  simp only [Affine.kernel,slide_zero] at hr
  exact hr
public def good (O : Domain A.Q.X) (x : Point (RegularField d)) (v : ℝ) :=
  let b := view A.C (args A.u A.β (A.a x.1) (A.c x.1) v) (A.t x)
  b.1.1 ∈ O.U ∧ ‖b.1.2‖ < h ∧ ‖b.2‖ < G.cap
theorem near (ho : A.p ∈ O.U) (hd : 0 < h) :
    ∃ δ > 0, ∀ᶠ x in U.tested, ∀ v, |A.dev x-v| < δ → A.good G O x v := by
  let p : W A.Q.X A.m A.n := ((A.p,0),0)
  have hs := (analytic_slide A.u A.β (p,0)).continuousAt.tendsto
  rw [slide_zero] at hs
  obtain ⟨δ,hδ,he⟩ := uniform_near (hs.eventually (near_anchor ho hd G.pos))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [A.limit.eventually he] with x hx v hv
  have hh := hx (v-A.dev x) (by rwa [abs_sub_comm])
  have he : slide A.u A.β (A.atPoint x) (v-A.dev x) = view A.C (args A.u A.β (A.a x.1) (A.c x.1) v) (A.t x) := by
    rw [atPoint,current_slide,C,fields]
    simp only [dev,residual,angle,Pi.zero_apply,sub_zero]
    congr 1; ring
  unfold good
  rw [← he]
  exact hh
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hk : O.U ⊆ K) (hd : 0 < h) (D : Frame P) (g : P →L[ℝ] A.Param)
public def label : TwoClock.Label P A.Q.X A.m A.n where
  C := A.C
  f := Affine.kernel A.u A.β A.F
  O := O
  K := K
  sub := hk
  d := h
  ρ := ρ
  R := ρ
  G := G
  pos := hd
  D := D.centered
  g w := args A.u A.β (g w.1).1 (g w.1).2 (D.z w)
  analytic _ h := (analytic_args A.u A.β _).comp
    (((g.analyticAt _).comp analyticAt_fst).prod (D.analytic_z _ ((mem_both _ _ _).mp h).1))
theorem test {a : RegularField d} {p : P} {S : Set Plane} {x y : Plane}
    (hq : g p = A.target a) (hR : D.Regular p (oriented A.b a.V) S) (hF : OnFrame A.t A.dev D p a S)
    (he : ∀ u ∈ S, speed A.dev (a,u) (A.w (a,u)) = A.err (a,u)*speed A.t (a,u) (A.w (a,u)))
    (hx : x ∈ S) (hy : y ∈ S) (hc : A.C.slopes (A.c a))
    (h₁ : A.good G O (a,x) (A.dev (a,x))) (h₂ : A.good G O (a,y) (A.dev (a,x))) :
    (Entry.two (A.label G hk hd D g)).test p (oriented A.b a.V) S x y := by
  let L := A.label G hk hd D g
  have hg (u) (hu : u ∈ S) : L.g (p,u) = args A.u A.β (A.a a) (A.c a) (A.dev (a,u)) := by
    change args A.u A.β (g p).1 (g p).2 (D.state p u) = _
    rw [hq,hF.state _ hu]; rfl
  have ht (w u) (hu : u ∈ S) : L.D.time (p,w) u = A.t (a,u) := hF.time _ hu
  have hs (w) (hw : w ∈ S) (u) (hu : u ∈ S) : L.D.state (p,w) u = A.dev (a,u)-A.dev (a,w) :=
    congrArg₂ (·-·) (hF.state _ hu) (hF.state _ hw)
  have hv (u s) : L.C.velocity L.f (args A.u A.β (A.a a) (A.c a) s) (A.t (a,u)) (A.dev (a,u)-s) =
      A.err (a,u) := by
    simp only [dev,residual,angle,Pi.zero_apply,sub_zero]
    exact Affine.field_eq _ _ _ _ _ A.quick _ _ _ _ _ _
  have hrel : L.Relation p (oriented A.b a.V) S := by
    refine fun w hw => ⟨hR.centered hw,fun u hu _ => ?_⟩
    rw [hg w hw,ht w u hu,hs w hw u hu,hv]
    change fderiv ℝ (D.centered.state (p,w)) u _ = _*D.speed _ _ _
    rw [Frame.center_derivative,Frame.speed,hF.dt _ hu,hF.dz _ hu]
    exact he u hu
  have small (u) (hu : u ∈ S) (hs : A.good G O (a,u) (A.dev (a,x))) : L.Small p x u := by
    unfold Label.Small
    rw [hg x hx,ht _ _ hu]
    exact hs.2
  refine ⟨hrel,?_,?_,small _ hx h₁,small _ hy h₂,?_⟩
  · rw [hg _ hx]; exact h₁.1
  · rw [hg _ hx]; exact hc
  rw [hs _ hx _ hx,sub_self,abs_zero]
  exact G.pos
theorem pure_cone : Bridge.pure A.C := by
  intro i
  have h := slow_rate A.u A.σ i 0
  have k := slow_rate A.u A.σ i 1
  simp only [mul_zero,add_zero] at h
  simp only [h,mul_one,zero_add] at k
  exact ⟨h,k.symm ▸ abs_pos.mpr (mul_ne_zero (show (A.u i:ℝ) ≠ 0 by exact_mod_cast A.slow i) A.active)⟩
theorem lattice : Bridge.lattice A.C := by
  have h (q : ℚ) (b : Bool) : Bridge.rational (rate b (q:ℝ)) := by
    cases b
    · exact ⟨q,rfl⟩
    exact ⟨-q,by simp [rate]⟩
  have k (q : ℚ) (b : Bool) : Bridge.rational (rate b ((q:ℝ)*A.σ)/|A.σ|) := by
    rcases lt_or_gt_of_ne A.active with hn|hp
    · rw [abs_of_neg hn,show rate b ((q:ℝ)*A.σ)/(-A.σ) = rate b ((-q:ℚ):ℝ) by
        cases b <;> simp [rate,div_neg_eq_neg_div,neg_div,A.active]]
      exact h _ _
    rw [abs_of_pos hp,show rate b ((q:ℝ)*A.σ)/A.σ = rate b (q:ℝ) by
      cases b <;> simp [rate,neg_div,A.active]]
    exact h _ _
  exact ⟨|A.σ|,abs_pos.mpr A.active,fun _ => k _ _,fun _ => ⟨h _ _,k _ _⟩⟩
include A in
theorem covered : Scene.covered U := by
  intro M hM
  obtain ⟨O,K,h,ρ,G,ho,hO,hk,hd,hC⟩ := hM.two A.Q A.C A.pure_cone A.lattice (analytic_kernel A.u A.β A.analytic)
  obtain ⟨δ,hδ,he⟩ := A.near G ho hd
  obtain ⟨v,hv,hr⟩ := A.primitive (A.bound G ho hk hd)
  have hh := hv.abs.eventually_lt_const (show |(0:ℝ)| < δ/2 by simpa using half_pos hδ)
  have hc := A.positive.mp (A.speed_limit.eventually (neighborhood A.u A.r A.β A.σ A.l A.quick A.slow A.active))
  have hF : LocalFrame U A.t A.dev A.b := A.frame.residual _ _ A.smooth
  refine hF.cover A.target ((A.dev_speed.and hc).and (he.and (hh.and hr))) fun P D g hD =>
    ⟨.two A.Q A.m A.n (A.label G hk hd D g),Bridge.two _ hD.centered
      (((Bridge.Code.first.apply g).pair hD.center_input).map (formula_args A.u A.β)) hO hC,?_⟩
  intro a p S hq hR hF he x y hr
  have hx := he _ hr.start
  have hy := he _ hr.stop
  have hb := run_variation hr (fun u hu => (he u hu).2.2.2)
  have ht : |A.dev (a,y)-A.dev (a,x)| < δ := by
    linarith [(abs_lt.mp hx.2.2.1).1,(abs_lt.mp hy.2.2.1).2]
  exact A.test G hk hd D g hq hR hF (fun u hu => (he u hu).1.1.2) hr.start hr.stop hx.1.2
    (hx.2.1 _ (by simpa using hδ)) (hy.2.1 _ ht)
end Hilbert16.Interior.Scene.Affine.Data
end
end -- module Hilbert16.Interior.SceneAffineLabel
section -- module Hilbert16.Interior.SceneAttach
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Affine
open Diagonal
variable {Q : Type} {m n : ℕ}
public def attach (w : W Q m n) (s : ℝ) : W (Q × ℝ) m n := (((w.1.1,s),w.1.2),w.2)
public def detach (w : W (Q × ℝ) m n) : W Q m n := ((w.1.1.1,w.1.2),w.2)
public def linked (F : W Q m n → ℝ) (w : W (Q × ℝ) m n) := w.1.1.2*F (detach w)
theorem attach_current (u : Fin m → ℚ) (r β : Fin n → ℚ) (a : W Q m n) (s t v : ℝ) :
    current u r β (attach a s) t v = attach (current u r β a t v) s := rfl
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] {p : Q} {F : W Q m n → ℝ} {s : ℝ}
theorem analytic_linked (h : AnalyticAt ℝ F ((p,0),0)) :
    AnalyticAt ℝ (linked F) (((p,s),0),0) := by
  let w := ((((p,s),0),0) : W (Q × ℝ) m n)
  have hg := analyticAt_fst.comp (analyticAt_fst (𝕜 := ℝ) (p := w))
  exact (analyticAt_snd.comp hg).mul (h.comp_of_eq
    (((analyticAt_fst.comp hg).prod (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd) rfl)
omit [NormedSpace ℝ Q] in
theorem attach_limit {α : Type} {L : Filter α} {f : α → W Q m n} {g : α → ℝ}
    (hf : Tendsto f L (𝓝 ((p,0),0))) (hg : Tendsto g L (𝓝 s)) :
    Tendsto (fun x => attach (f x) (g x)) L (𝓝 (((p,s),0),0)) :=
  ((hf.fst_nhds.fst_nhds.prodMk_nhds hg).prodMk_nhds hf.fst_nhds.snd_nhds).prodMk_nhds hf.snd_nhds
end Hilbert16.Interior.Scene.Affine
end
end -- module Hilbert16.Interior.SceneAttach
section -- module Hilbert16.Interior.SceneSplit
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Split
open Dulac Diagonal Hilbert16.Interior.Scene.Affine
variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)
public abbrev S := Space A.Q.X A.n
public abbrev Y := W A.Q.X A.n A.n
public def u (i : Fin A.n) := if A.r i = 0 then A.β i else 1
public def r (i : Fin A.n) := if A.r i = 0 then 1 else A.r i
public def β (i : Fin A.n) := if A.r i = 0 then 0 else A.β i
theorem slow (i) : u A i ≠ 0 := by
  by_cases h : A.r i = 0 <;> simp [u,h]
  exact (A.powers i).resolve_left (not_not.mpr h)
theorem quick {l : ℝ} (h : ∀ i, A.r i ≠ 0 → (A.r i:ℝ)+(A.β i:ℝ)*l ≠ 0) (i) :
    (r A i:ℝ)+(β A i:ℝ)*l ≠ 0 := by
  by_cases he : A.r i = 0
  · simp [r,β,he]
  simpa [r,β,he] using h i he
public def split (a : S A) : Y A :=
  ((a.1,fun i => if A.r i = 0 then a.2 i else 0),fun i => if A.r i = 0 then 0 else a.2 i)
public def join (a : Y A) : S A := (a.1.1,a.1.2+a.2)
public def target (p : RegularField d) := split A (A.a p)
public def current (x : Point (RegularField d)) := split A (A.current x)
theorem joined (a : S A) : join A (split A a) = a := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases h : A.r i = 0 <;> simp [join,split,h]
theorem analytic_join (a : Y A) : AnalyticAt ℝ (join A) a :=
  (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).add analyticAt_snd)
theorem joined_zero (a : S A) : join A (a,0) = a := by simp [join]
theorem fields (a : S A) (t v : ℝ) :
    Affine.current (u A) (r A) (β A) (split A a) t v = split A (joint A.r A.β a t v) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_) <;>
    by_cases h : A.r i = 0 <;> simp [Affine.current,u,r,β,split,monomials,joint,h]
theorem atPoint (x : Point (RegularField d)) :
    Affine.current (u A) (r A) (β A) (target A x.1) (A.t x) (A.v x) = current A x :=
  fields A _ _ _
theorem pure (x : Point (RegularField d)) : monomials (u A) (target A x.1).1 (A.v x) = (current A x).1 :=
  congrArg Prod.fst (atPoint A x)
theorem limit : Tendsto (current A) U.tested (𝓝 ((A.point,0),0)) := by
  have h : Continuous (split A) := by
    refine (continuous_fst.prodMk (continuous_pi fun i => ?_)).prodMk (continuous_pi fun i => ?_) <;>
      split <;> fun_prop
  have hh := h.continuousAt.tendsto.comp A.limit
  have he : split A (A.point,0) = ((A.point,0),0) := by
    refine Prod.ext (Prod.ext rfl (funext fun _ => ?_)) (funext fun _ => ?_) <;> simp [split]
  rw [he] at hh
  exact hh
variable {l : ℚ} {b : S A → ℝ} (D : Correction (u A) l b A.point)
public def shift (w : Y A) := slide (u A) (β A) w (D.g w.1)
public def recover (w : Y A) := slide (u A) (β A) w (-D.g (D.inv w.1))
public def time (x : Point (RegularField d)) := D.time (target A x.1).1 (A.v x)
theorem analytic_recover : AnalyticAt ℝ (recover A D) ((A.point,0),0) :=
  (analytic_slide _ _ _).comp (analyticAt_id.prod
    ((D.analytic_g.comp_of_eq D.analytic_inv D.anchor).comp_of_eq analyticAt_fst rfl).neg)
theorem anchor : recover A D ((A.point,0),0) = ((A.point,0),0) := slide_anchor ..
theorem undo (w : Y A) (h : D.At w.1) : recover A D (shift A D w) = w := by
  unfold recover
  rw [show (shift A D w).1 = warp (u A) D.g w.1 from rfl,h.left]
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_) <;>
    simp [shift,slide,monomials,mul_assoc,← Real.exp_add]
theorem reset_recover (w : Y A) : recover A D (reset w) = reset (recover A D w) :=
  slide_reset (u A) (β A) w (-D.g (D.inv w.1))
theorem shift_limit : Tendsto (fun x => shift A D (current A x)) U.tested (𝓝 ((A.point,0),0)) := by
  have h : AnalyticAt ℝ (shift A D) ((A.point,0),0) :=
    (analytic_slide _ _ _).comp (analyticAt_id.prod (D.analytic_g.comp_of_eq analyticAt_fst rfl))
  have ht := h.continuousAt.tendsto.comp (limit A)
  rw [show shift A D ((A.point,0),0) = ((A.point,0),0) from slide_anchor ..] at ht
  exact ht
theorem shifted (x : Point (RegularField d)) :
    Affine.current (u A) (r A) (β A) (target A x.1) (A.t x) (time A D x) = shift A D (current A x) := by
  unfold time Correction.time shift
  rw [pure,← current_slide,atPoint]
end Hilbert16.Interior.Scene.Split
end
end -- module Hilbert16.Interior.SceneSplit
section -- module Hilbert16.Interior.SceneSplitCorrection
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Split
open Dulac Diagonal Hilbert16.Interior.Scene.Affine
variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)
  {l : ℚ} {b : S A → ℝ} (D : Correction (u A) l b A.point)
theorem pure_limit : Tendsto (fun x => monomials (u A) (target A x.1).1 (A.v x)) U.tested (𝓝 (A.point,0)) :=
  (limit A).fst_nhds.congr' (.of_forall fun x => (pure A x).symm)
theorem represent : Realized U (time A D) :=
  (A.frame.state.pair ((Damping.represent_arg (a := fun x => (target A x).1) A.frame.state).compact
    (pure_limit A) D.analytic_g)).map
      (v := fun w : ℝ × ℝ => w.1+w.2) (Bridge.Code.first.add .second) fun _ => analyticAt_fst.add analyticAt_snd
theorem jacobian : ∀ᶠ x in U.tested, Smooth (time A D) x ∧
    0 < D.rate (current A x).1 ∧ ∀ v, speed (time A D) x v = D.rate (current A x).1*speed A.v x v := by
  filter_upwards [A.smooth,(pure_limit A).eventually D.near] with x hs hh
  have hm := D.time_deriv hh
  rw [← pure]
  exact ⟨hm.differentiableAt.comp x.2 (f := fun y => A.v (x.1,y)) hs.2,hh.positive,
    fun _ => hs.2.change (f := fun z => D.time (target A z).1) hm⟩
theorem frame : LocalFrame U A.t (time A D) A.dir := by
  refine ⟨A.frame.clock,represent A D,A.frame.vertical,A.frame.inc,?_⟩
  filter_upwards [A.frame.cross,jacobian A D] with x h he
  obtain ⟨v,hv,hw⟩ := h
  exact ⟨v,hv,by rw [he.2.2]; exact mul_ne_zero he.2.1.ne' hw⟩
public def factor (w : Y A) := A.f (join A (recover A D w))/A.f (recover A D w).1
theorem analytic_factor : AnalyticAt ℝ (factor A D) ((A.point,0),0) := by
  have h := analytic_recover A D
  refine (A.analytic.comp_of_eq ((analytic_join A _).comp h) ?_).div
    (A.analytic.comp_of_eq (analyticAt_fst.comp h) ?_) ?_
  · simp only [Function.comp_apply,anchor,joined_zero]
  · simp only [anchor]
  simpa only [Function.comp_apply,anchor] using A.active
theorem factor_full (x : Point (RegularField d)) (h : D.At (current A x).1) :
    factor A D (shift A D (current A x)) = A.f (A.current x)/A.f (current A x).1 := by
  rw [factor,undo _ _ _ h,current,joined]
theorem factor_reset (x : Point (RegularField d)) (h : D.At (current A x).1) (hn : A.f (current A x).1 ≠ 0) :
    factor A D (reset (shift A D (current A x))) = 1 := by
  rw [factor,reset_recover,undo _ _ _ h,reset,joined_zero,div_self hn]
end Hilbert16.Interior.Scene.Split
end
end -- module Hilbert16.Interior.SceneSplitCorrection
section -- module Hilbert16.Interior.SceneFlat
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Diagonal
variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)
theorem Sheet.flat_price (hl : A.l = 0) (hk : A.k = 0) (x) : A.price x = A.B x.1 := by
  simp [price,hl,hk]
namespace Split
open Hilbert16.Interior.Scene.Affine
public def base (w : S A) := (A.f w)⁻¹
public abbrev D₀ := Correction (u A) 0 (base A) A.point
public def σ := A.f (A.point,0)
theorem invariant₀ (D : D₀ A) :
    ∃ R : RegularField d → ℝ, Tendsto (fun x => R x.1) U.tested (𝓝 (σ A)⁻¹) ∧
      ∀ᶠ x in U.tested, R x.1 = D.unit (current A x).1 := by
  obtain ⟨R,hr⟩ := invariant_at D
  have he : ∀ᶠ x in U.tested, R (target A x.1).1 = D.unit (current A x).1 := by
    filter_upwards [(limit A).fst_nhds.eventually hr] with x hx
    rw [← hx _ _ (pure A x)]
    simp [Correction.invariant,Correction.unit,divisor,pure]
  have ht := D.analytic_unit.continuousAt.tendsto.comp (limit A).fst_nhds
  have hh : D.unit (A.point,0) = (σ A)⁻¹ := by
    simpa [Correction.unit,divisor,base,σ] using D.origin.self_of_nhds.1.symm
  rw [hh] at ht
  exact ⟨fun p => R (target A p).1,ht.congr' (he.mono fun _ h => h.symm),he⟩
theorem velocity (D : D₀ A) {R : RegularField d → ℝ}
    (hl : A.l = 0) (hk : A.k = 0)
    (he : ∀ᶠ x in U.tested, R x.1 = D.unit (current A x).1) :
    ∀ᶠ x in U.tested, let w := shift A D (current A x)
      factor A D (reset w) = 1 ∧ speed (time A D) x (x.1.V x.2) =
      (A.B x.1/R x.1)*factor A D w*speed A.t x (x.1.V x.2) := by
  have hf := (A.analytic.continuousAt.tendsto.comp (limit A).fst_nhds).eventually_ne A.active
  filter_upwards [he,hf,(limit A).fst_nhds.eventually D.near,A.motion,jacobian A D] with x he hf hs hm hd
  refine ⟨factor_reset A D x hs hf,?_⟩
  change speed A.v x _ = A.price x*A.f (A.current x)*speed A.t x _ at hm
  have h := hs.factor
  rw [← he] at h
  have hh := hs.nonzero
  rw [← he] at hh
  have h₀ : D.rate (current A x).1 = (A.f (current A x).1)⁻¹/R x.1 :=
    (eq_div_iff hh).mpr ((mul_comm ..).trans h.symm)
  rw [hd.2.2,hm,A.flat_price hl hk,factor_full A D x hs,h₀]
  ring
theorem affine {l : ℝ} (hl : A.l = 0) (hk : A.k = 0) (ht : Tendsto A.price U.tested (𝓝 l))
    (h : ∀ i, A.r i ≠ 0 → (A.r i:ℝ)+(A.β i:ℝ)*(σ A*l) ≠ 0) : Nonempty (Data U) := by
  obtain ⟨D⟩ : Nonempty (D₀ A) := Diagonal.correction _ _ (A.analytic.inv A.active) (inv_ne_zero A.active)
  obtain ⟨R,hR,he⟩ := invariant₀ A D
  have hn : σ A ≠ 0 := A.active
  let b := fun p => A.B p/R p
  let c := fun p => b p/σ A
  have hm (p) : σ A*c p = b p := by unfold c; field_simp
  have hB := ht.congr' (.of_forall (A.flat_price hl hk))
  have hb : Tendsto (fun x => b x.1) U.tested (𝓝 (σ A*l)) := by
    have hdiv := hB.div hR (inv_ne_zero hn)
    rw [show l / (σ A)⁻¹ = σ A * l by rw [div_inv_eq_mul, mul_comm]] at hdiv
    exact hdiv.congr fun x => by simp [b, div_inv_eq_mul, mul_comm]
  have hc : Tendsto (fun x => c x.1) U.tested (𝓝 l) := by
    simpa [hn] using hb.div_const (σ A)
  have hp : ∀ᶠ x in U.tested, 0 < c x.1 := by
    have hh : 0 < (σ A)⁻¹*σ A := by simp [hn]
    filter_upwards [A.positive,(hR.mul_const (σ A)).eventually_const_lt hh] with x ha hr
    unfold c b
    rw [div_div]
    exact div_pos ha hr
  let a := fun p => attach (target A p) (b p)
  have hval (x) : Affine.current (u A) (r A) (β A) (a x.1) (A.t x) (time A D x) =
      attach (shift A D (current A x)) (b x.1) := by rw [show a x.1 = _ from rfl,attach_current,shifted]
  refine ⟨⟨A.t,time A D,A.dir,frame A D,(A.smooth.and (jacobian A D)).mono (fun _ h => ⟨h.1.1,h.2.1⟩),
    pack (A.Q.X × ℝ),A.n,A.n,a,u A,r A,β A,(A.point,σ A*l),
    (attach_limit (shift_limit A D) hb).congr' (.of_forall fun x => (hval x).symm),
    σ A,c,l,hp,hc,hn,slow A,?_,linked (factor A D),analytic_linked (analytic_factor A D),?_⟩⟩
  · intro i; rw [mul_assoc]; exact quick A h i
  filter_upwards [velocity A D hl hk he] with x hx
  dsimp only [pack]
  rw [hval x,hm]
  let w := shift A D (current A x)
  change speed (time A D) x _ = (b x.1+(b x.1*factor A D w-b x.1*factor A D (reset w)))*_
  rw [hx.1,hx.2]
  unfold b w
  ring
end Split
theorem Sheet.flat {l : ℝ} (hl : A.l = 0) (hk : A.k = 0) (ht : Tendsto A.price U.tested (𝓝 l))
    (h : ∀ i, A.r i ≠ 0 → (A.r i:ℝ)+(A.β i:ℝ)*(A.f (A.point,0)*l) ≠ 0) : covered U :=
  (Split.affine A hl hk ht h).some.covered
theorem Sheet.flat_small (hl : A.l = 0) (hk : A.k = 0) (ht : Tendsto A.price U.tested (𝓝 0)) : covered U :=
  A.flat hl hk ht (by simp)
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneFlat
section -- module Hilbert16.Interior.SceneAction
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Action
open Dulac Diagonal
variable {α Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ} {r : Fin n → ℚ}
  {l : ℚ} {b : Space Q n → ℝ} {p : Q} (D : Correction r l b p)
  (U : Generic α) (a : α → Space Q n) (B : α → ℝ) (t : Point α → ℝ)
public def gain (l : ℚ) (B : α → ℝ) (t : Point α → ℝ) (x : Point α) := B x.1*Real.exp ((l:ℝ)*t x)
theorem sign_sq (e : Bool) : sign e ^ 2 = 1 := by cases e <;> norm_num [sign]
theorem sign_nonzero (e : Bool) : sign e ≠ 0 := by cases e <;> norm_num [sign]
theorem sign_positive {x : ℝ} (h : x ≠ 0) : ∃ e, 0 < sign e*x := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨false,by simpa [sign] using h⟩
  exact ⟨true,by simpa [sign] using h⟩
theorem analytic_ratio (hl : l ≠ 0) : AnalyticAt ℝ D.ratio (p,0) ∧ D.ratio (p,0) = 0 := by
  have hz := (D.shifted hl).self_of_nhds.2
  have hn := D.near.self_of_nhds.nonzero
  change D.denominator (p,0) + D.R (p,0) ≠ 0 at hn
  rw [hz,add_zero] at hn
  have ha : AnalyticAt ℝ D.denominator (p,0) :=
    (analyticAt_const.mul (D.analytic_H.comp_of_eq (analyticAt_fst.prod analyticAt_const) rfl)).mul
      (analyticAt_const.mul D.analytic_g).rexp'
  exact ⟨D.analytic_R.div ha hn,by simp [Correction.ratio,hz]⟩
public structure Data where
  active : l ≠ 0
  point : Tendsto (Damping.arg r a t) U.tested (𝓝 (p,0))
  e : Bool
  k : α → ℝ
  γ : α → ℝ
  positive : ∀ᶠ x in U.tested, 0 < k x.1
  coefficient : ∀ p, sign e*k p = B p*D.H (zeroProfiles (a p))
  invariant : ∀ᶠ x in U.tested, γ x.1 = D.gamma (a x.1) (sign e) (B x.1) (t x)
  big : Tendsto (fun x => (gain l B t x)⁻¹) U.tested (𝓝 0)
theorem exists_data (hl : l ≠ 0) (ht : Tendsto (Damping.arg r a t) U.tested (𝓝 (p,0)))
    (hp : ∀ᶠ x in U.tested, 0 < B x.1) (hg : Tendsto (fun x => (gain l B t x)⁻¹) U.tested (𝓝 0)) :
    Nonempty (Data D U a B t) := by
  have hh : D.H (p,0) ≠ 0 := by
    have hn := D.near.self_of_nhds.nonzero
    intro hh
    simp [Correction.unit,divisor,zeroProfiles,hh,(D.shifted hl).self_of_nhds.2] at hn
  obtain ⟨e,he⟩ := sign_positive hh
  obtain ⟨R,hR⟩ := invariant_at D
  let k := fun x => B x*(sign e*D.H (zeroProfiles (a x)))
  let γ := fun x => sign e*(B x*R (a x))/(l:ℝ)
  refine ⟨⟨hl,ht,e,k,γ,?_,?_,?_,hg⟩⟩
  · have hm := D.analytic_H.continuousAt.tendsto.comp (ht.fst_nhds.prodMk_nhds tendsto_const_nhds)
    exact (hp.and ((hm.const_mul (sign e)).eventually_const_lt he)).mono fun _ h => mul_pos h.1 h.2
  · intro z
    unfold k
    cases e <;> simp [sign]
  filter_upwards [ht.eventually hR] with x hx
  unfold γ
  rw [← hx (a x.1) (t x) rfl]
  simp [Correction.gamma,Correction.invariant,mul_assoc]
namespace Data
variable {D U a B t} (A : Data D U a B t)
public def w (x : Point α) := D.action (a x.1) (A.k x.1) (t x)
public def ratio (x : Point α) := A.γ x.1/A.w x
theorem pos : ∀ᶠ x in U.tested, 0 < A.w x := A.positive.mono fun _ h => D.action_positive _ h _
theorem unit : ∀ᶠ x in U.tested, gain l B t x*D.unit (Damping.arg r a t x) =
    (l:ℝ)*sign A.e*(A.w x+A.γ x.1) := by
  filter_upwards [A.invariant] with x hx
  rw [hx]
  exact D.unit_eq _ A.active (sign_sq _) (A.coefficient _) _
theorem detune : ∀ᶠ x in U.tested, A.ratio x = D.ratio (Damping.arg r a t x) := by
  filter_upwards [A.positive,A.invariant] with x hp hx
  rw [ratio,hx]
  exact D.ratio_eq _ A.active (sign_sq _) hp (A.coefficient _) _
theorem limit : Tendsto A.ratio U.tested (𝓝 0) := by
  obtain ⟨ha,he⟩ := analytic_ratio D A.active
  rw [← he]
  exact (ha.continuousAt.tendsto.comp A.point).congr' (A.detune.mono fun _ h => h.symm)
theorem inv_limit : Tendsto (fun x => (A.w x)⁻¹) U.tested (𝓝 0) := by
  let b := fun y => D.unit y-D.R y
  have hn : b (p,0) ≠ 0 := by
    simpa [b,(D.shifted A.active).self_of_nhds.2] using D.near.self_of_nhds.nonzero
  have ha := (D.analytic_unit.sub D.analytic_R).continuousAt.tendsto.comp A.point
  have hh := ((A.big.const_mul ((l:ℝ)*sign A.e)).div ha hn)
  simp only [mul_zero,zero_div] at hh
  refine hh.congr' (.of_forall fun x => ?_)
  have he := D.base_eq (a x.1) (A.coefficient x.1) (t x)
  have h₀ : (l:ℝ)*sign A.e ≠ 0 := mul_ne_zero (by exact_mod_cast A.active) (sign_nonzero _)
  let y := Damping.arg r a t x
  change (l:ℝ)*sign A.e*(gain l B t x)⁻¹ / (D.denominator y+D.R y-D.R y) = (A.w x)⁻¹
  change gain l B t x*D.denominator y = (l:ℝ)*sign A.e*A.w x at he
  rw [add_sub_cancel_right,div_eq_mul_inv,mul_assoc,← mul_inv,he,mul_inv,← mul_assoc,mul_inv_cancel₀ h₀,one_mul]
theorem high (q : ℝ) (hq : 0 < q) : ∀ᶠ x in U.tested, q < A.w x := by
  filter_upwards [A.pos,A.inv_limit.eventually_lt_const (inv_pos.mpr hq)] with x hp hi
  exact (inv_lt_inv₀ hp hq).mp hi
end Data
end Hilbert16.Interior.Scene.Action
end
end -- module Hilbert16.Interior.SceneAction
section -- module Hilbert16.Interior.SceneActionFrame
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Action.Data
open Dulac Diagonal
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n d : ℕ}
    {r : Fin n → ℚ} {l : ℚ} {b : Space Q n → ℝ} {p : Q} {D : Correction r l b p}
    {U : Generic (RegularField d)} {a : RegularField d → Space Q n} {B : RegularField d → ℝ}
    {t z : Reading d} {e : Bool} (A : Data D U a B t)
public def rate (_A : Data D U a B t) (x : Point (RegularField d)) := D.rate (Damping.arg r a t x)
theorem realized (ht : Realized U t) : Realized U A.w := by
  have ha := (Damping.represent_arg (a := a) ht).compact A.point D.analytic_g
  have hh := (Realized.parameter U A.k).pair (ht.pair ha)
  exact hh.map (v := fun w : ℝ × Plane => w.1*Real.exp ((l:ℝ)*(w.2.1+w.2.2)))
    (Bridge.Code.first.mul ((Bridge.Code.const _).mul (Bridge.Code.second.fst.add Bridge.Code.second.snd)).exp)
    fun _ => analyticAt_fst.mul (analyticAt_const.mul
      ((analyticAt_fst.comp analyticAt_snd).add (analyticAt_snd.comp analyticAt_snd))).rexp'
omit [FiniteDimensional ℝ Q] in
theorem jacobian (hs : ∀ᶠ x in U.tested, Smooth t x) :
    ∀ᶠ x in U.tested, Smooth A.w x ∧ 0 < A.rate x ∧
      ∀ v, speed A.w x v = (l:ℝ)*A.w x*A.rate x*speed t x v := by
  filter_upwards [hs,A.point.eventually D.near] with x ht h
  have hd := D.action_deriv (a x.1) h (A.k x.1)
  exact ⟨hd.differentiableAt.comp x.2 (f := fun y => t (x.1,y)) ht,h.positive,
    fun _ => ht.change (f := fun u => D.action (a u) (A.k u)) hd⟩
theorem frame (H : LocalFrame U t z e) (hs : ∀ᶠ x in U.tested, Smooth t x) :
    ∃ b, LocalFrame U A.w z b := by
  obtain ⟨i,hi⟩ := sign_positive (show (l:ℝ) ≠ 0 by exact_mod_cast A.active)
  refine ⟨Damping.flip i e,A.realized H.clock,H.state,H.vertical,?_,?_⟩
  · filter_upwards [A.jacobian hs,H.inc,A.pos] with x hd ht hp
    rw [hd.2.2,Damping.flipped]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_pos (mul_pos (mul_pos hi hp) hd.2.1) ht
  filter_upwards [H.cross,A.jacobian hs] with x hc hd
  obtain ⟨v,hv,hh⟩ := hc
  exact ⟨v,by rw [hd.2.2,hv,mul_zero],hh⟩
omit [FiniteDimensional ℝ Q] in
theorem speed_eq (hs : ∀ᶠ x in U.tested, Smooth t x) :
    ∀ᶠ x in U.tested, ∀ v, sign A.e*(1+A.ratio x)*speed A.w x v =
      gain l B t x*b (Damping.arg r a t x)*speed t x v := by
  filter_upwards [A.jacobian hs,A.unit,A.point.eventually D.near,A.pos] with x hd he hh hp v
  rw [hd.2.2,hh.factor,← mul_assoc (gain _ _ _ _),he]
  unfold ratio rate
  field_simp
end Hilbert16.Interior.Scene.Action.Data
end
end -- module Hilbert16.Interior.SceneActionFrame
section -- module Hilbert16.Interior.SceneActionRoot
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.ActionRoot
open Dulac Diagonal
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n d : ℕ}
    {r : Fin n → ℚ} {l : ℚ} {f : Space Q n × ℝ → ℝ} {p : Q} {y : ℝ}
    (D : Root.Normal r l f p y) {U : Generic (RegularField d)}
    {a : RegularField d → Space Q n} {B : RegularField d → ℝ}
    {t z : Reading d} {b : Bool} (A : Action.Data D.clock U a B t)
public def clock (x : Point (RegularField d)) :=
  sign (!A.e)*(Real.log (A.k x.1)+(l:ℝ)*D.clock.time (a x.1) (t x))
theorem action {x : Point (RegularField d)} (hp : 0 < A.k x.1) :
    Additive.action (!A.e) (clock D A x) = A.w x := by
  have he (e : Bool) (t : ℝ) : Additive.slope e (sign e*t) = t := by cases e <;> simp [Additive.slope,sign]
  rw [Additive.action,clock,he,Real.exp_add,Real.exp_log hp]
  rfl
public def initial (x : RegularField d) : Space Q n :=
  ((a x).1,fun i => (a x).2 i * Real.exp (-(r i/l:ℚ)*Real.log (A.k x)))
public def weights (i : Fin n) := orient (!A.e) (r i / l)
theorem weight_ne (hr : ∀ i, r i ≠ 0) (i : Fin n) : weights D A i ≠ 0 :=
  orient_ne (div_ne_zero (hr i) A.active) _
theorem profiles (x : Point (RegularField d)) :
    monomials (weights D A) (initial D A x.1) (clock D A x) =
      warp r D.clock.g (Damping.arg r a t x) := by
  unfold Damping.arg
  rw [warp_monomials]
  unfold weights clock
  rw [orient_profiles]
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [monomials,Correction.time,initial,mul_assoc,← Real.exp_add,Rat.cast_div]
  have hl : (l:ℝ) ≠ 0 := by exact_mod_cast A.active
  congr 2
  field_simp
  ring
theorem dt {x : Point (RegularField d)} (ht : Smooth t x)
    (h : D.clock.At (Damping.arg r a t x)) (v : Plane) :
    speed (clock D A) x v = sign (!A.e)*(l:ℝ)*D.clock.rate (Damping.arg r a t x)*speed t x v := by
  have he := ((((D.clock.time_deriv h).const_mul (l:ℝ)).const_add (Real.log (A.k x.1))).const_mul (sign (!A.e)))
  have hh := ht.change (v := v)
    (f := fun u s => sign (!A.e)*(Real.log (A.k u)+(l:ℝ)*D.clock.time (a u) s)) he
  unfold clock Damping.arg
  simpa only [mul_assoc] using hh
variable [FiniteDimensional ℝ Q]
theorem realized (ht : Realized U t) : Realized U (clock D A) := by
  have hc := Damping.represent_time D true ht A.point
  have hp := Realized.parameter U (fun x => Real.log (A.k x))
  have he := (hp.pair hc).map (v := fun x : Plane => sign (!A.e)*(x.1+(l:ℝ)*x.2))
    ((Bridge.Code.const _).mul (Bridge.Code.first.add ((Bridge.Code.const _).mul .second)))
    fun _ => analyticAt_const.mul (analyticAt_fst.add (analyticAt_const.mul analyticAt_snd))
  exact he.congr (.of_forall fun x => by simp [clock,Damping.time,Damping.clock,sign])
theorem frame (H : LocalFrame U t z b) (hs : Tendsto z U.tested (𝓝 y))
    (ht : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth z x) :
    ∃ i, LocalFrame U (clock D A) (Damping.state D a t z) i := by
  obtain ⟨i,hi⟩ := Action.sign_positive (mul_ne_zero (Action.sign_nonzero (!A.e)) (show (l:ℝ) ≠ 0 by exact_mod_cast A.active))
  have hj := Damping.frame D H A.point hs ht true
  have hh := A.point.eventually D.clock.near
  refine ⟨Damping.flip i b,realized D A H.clock,hj.state,H.vertical,?_,?_⟩
  · filter_upwards [ht,hh,H.inc] with x hx he hp
    rw [dt D A hx.1 he,Damping.flipped]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_pos (mul_pos hi he.positive) hp
  filter_upwards [ht,hh,hj.cross] with x hx he hc
  obtain ⟨v,hv,hz⟩ := hc
  rw [Damping.dt D true hx.1 he] at hv
  have h₀ := (mul_eq_zero.mp hv).resolve_left (mul_ne_zero (Action.sign_nonzero _) he.positive.ne')
  exact ⟨v,by rw [dt D A hx.1 he,h₀,mul_zero],hz⟩
end Hilbert16.Interior.Scene.ActionRoot
end
end -- module Hilbert16.Interior.SceneActionRoot
section -- module Hilbert16.Interior.SceneActionMotion
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.ActionRoot
open Dulac Diagonal
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n d : ℕ}
    {r : Fin n → ℚ} {l : ℚ} {f : Space Q n × ℝ → ℝ} {p : Q} {y : ℝ}
    (D : Root.Normal r l f p y) {U : Generic (RegularField d)}
    {a : RegularField d → Space Q n} {B : RegularField d → ℝ}
    {t z : Reading d} {b : Bool} (A : Action.Data D.clock U a B t) (hr : ∀ i, r i ≠ 0)
public def force (w : KernelArg Q n) := (l:ℝ)⁻¹*D.coupled ((w.1,w.2.1),w.2.2)
public def model := box (weights D A) (weight_ne D A hr) 0 (force D)
public def param (u : RegularField d) : Box.Params Q n := ((initial D A u).1,(initial D A u).2,A.γ u)
theorem analytic_force : AnalyticAt ℝ (force D) (p,0,0) := analyticAt_const.mul
  (D.analytic_coupled.comp_of_eq ((analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
    (analyticAt_snd.comp analyticAt_snd)) rfl)
theorem input (x : Point (RegularField d)) :
    (model D A hr).X (param D A x.1) (clock D A x) = (warp r D.clock.g (Damping.arg r a t x)).2 := by
  rw [model,param,box_X,profiles]
theorem velocity {x : Point (RegularField d)} {s : ℝ} (hp : 0 < A.k x.1)
    (hu : Action.gain l B t x*D.clock.unit (Damping.arg r a t x) = (l:ℝ)*sign A.e*(A.w x+A.γ x.1))
    (hz : D.coupled (((a x.1).1,0),s) = 0) :
    Additive.velocity (!A.e) (model D A hr) (param D A x.1) (clock D A x) s*(sign (!A.e)*(l:ℝ)) =
      Action.gain l B t x*D.clock.unit (Damping.arg r a t x)*s +
        D.coupled (warp r D.clock.g (Damping.arg r a t x),s) := by
  let u := warp r D.clock.g (Damping.arg r a t x)
  have he : ((a x.1).1,u.2) = u := rfl
  have hl : (l:ℝ) ≠ 0 := by exact_mod_cast A.active
  rw [Additive.velocity,input,action D A hp,hu]
  change (Additive.slope (!A.e) 1 * ((l:ℝ)⁻¹*D.coupled (((a x.1).1,u.2),s)-
    (l:ℝ)⁻¹*D.coupled (((a x.1).1,0),s))-(A.w x+A.γ x.1)*s)*(sign (!A.e)*(l:ℝ)) = _ + D.coupled (u,s)
  rw [he,hz]
  cases A.e <;> simp only [Additive.slope,sign,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte] <;> field_simp <;> ring
theorem motion (hs : Tendsto z U.tested (𝓝 y)) (ht : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth z x)
    (he : ∀ᶠ x in U.tested, speed z x (x.1.V x.2) =
      Action.gain l B t x*f (Damping.arg r a t x,z x)*speed t x (x.1.V x.2)) :
    ∀ᶠ x in U.tested, speed (Damping.state D a t z) x (x.1.V x.2) =
      Additive.velocity (!A.e) (model D A hr) (param D A x.1) (clock D A x) (Damping.state D a t z x)*
        speed (clock D A) x (x.1.V x.2) := by
  filter_upwards [ht,he,(A.point.prodMk_nhds hs).eventually D.near,A.positive,A.unit,
    A.point.fst_nhds.eventually D.zero] with x ht he h hp hu hz
  rw [Damping.relation D true ht.1 ht.2 h _ he,Damping.dt D true ht.1 h.regular,dt D A ht.1 h.regular,
    ← velocity D A hr hp hu (hz _ 0).2]
  simp only [sign,↓reduceIte,one_mul,mul_assoc]
theorem limit (hs : Tendsto z U.tested (𝓝 y)) :
    Tendsto (argument (model D A hr) (param D A) (clock D A) (Damping.state D a t z)) U.tested (𝓝 (p,0,0)) := by
  have ht := D.root.hψ.continuousAt.tendsto.comp (A.point.prodMk_nhds hs)
  rw [change_anchor] at ht
  have hw := (analytic_warp r D.clock.analytic_g).continuousAt.tendsto.comp A.point
  rw [warp_zero] at hw
  refine (hw.fst_nhds.prodMk_nhds (hw.snd_nhds.prodMk_nhds ht)).congr' (.of_forall fun x => ?_)
  exact Prod.ext rfl (Prod.ext (input D A hr x).symm rfl)
end Hilbert16.Interior.Scene.ActionRoot
end
end -- module Hilbert16.Interior.SceneActionMotion
section -- module Hilbert16.Interior.SceneActionLabel
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Diagonal
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n d : ℕ}
    {r : Fin n → ℚ} {l : ℚ} {f : Space Q n × ℝ → ℝ} {p : Q} {y : ℝ}
    {U : Generic (RegularField d)} {a : RegularField d → Space Q n} {B : RegularField d → ℝ}
    {t z : Reading d} {b : Bool}
theorem LocalFrame.large (H : LocalFrame U t z b) (M : Box Q n) (q : RegularField d → Box.Params Q n) (up : Bool)
    (hr : Bridge.listed M.layers) (ha : AnalyticAt ℝ M.f (p,0,0))
    (hl : Tendsto (argument M q t z) U.tested (𝓝 (p,0,0)))
    (hv : Tendsto (fun x => (q x.1).2.2/Additive.action up (t x)) U.tested (𝓝 0))
    (hw : ∀ L : ℝ, 0 < L → ∀ᶠ x in U.tested, L < Additive.action up (t x))
    (he : ∀ᶠ x in U.tested, speed z x (x.1.V x.2) =
      Additive.velocity up M (q x.1) (t x) (z x)*speed t x (x.1.V x.2)) : covered U := by
  intro T hT
  obtain ⟨O,K,ρ,A,ho,hO,hC⟩ := hT.large (pack Q) M up hr ha
  let δ := min (Additive.cap M.layers A.amplitude) A.G.cap
  have hd : 0 < δ := lt_min (div_pos A.positive (Real.exp_pos _)) A.G.pos
  have hi := hl.eventually (near_input ho hd)
  have hv := hv.abs.eventually_lt_const (show |(0:ℝ)| < A.width by simpa using A.pos)
  have hw := (hw (A.low+1) (by linarith [A.nonneg])).mono fun _ h => (lt_add_one _).trans h
  refine H.cover q ((he.and hi).and (hv.and hw)) fun P D g hD =>
    ⟨.large (pack Q) n M O K ρ ρ A D up g,Bridge.large g A up hD hO hC,?_⟩
  intro a p S hq hR hF hh x y hr
  have he : Additive.Relation M D up g p (oriented b a.V) S := by
    intro u hu
    rw [hF.time u hu,hF.state u hu,hq,Frame.speed,hF.dt u hu,hF.dz u hu]
    exact orient_speed (hh u hu).1.1 b
  have hi (u) (hu : u ∈ S) :
      (g p).1 ∈ O.U ∧ ‖M.X (g p) (D.time p u)‖ < Additive.cap M.layers A.amplitude ∧ |D.state p u| < A.G.cap := by
    rw [hq,hF.time u hu,hF.state u hu]
    exact ⟨(hh u hu).1.2.1, (hh u hu).1.2.2.1.trans_le (min_le_left ..), (hh u hu).1.2.2.2.trans_le (min_le_right ..)⟩
  have hv (u) (hu : u ∈ S) : |Additive.detuning D up g (p,u)| < A.width := by
    change |(g p).2.2/Additive.action up (D.time p u)| < _
    rw [hq,hF.time u hu]
    exact (hh _ hu).2.1
  have hw (u) (hu : u ∈ S) : A.low < Additive.action up (D.time p u) := by
    rw [hF.time u hu]
    exact (hh _ hu).2.2
  have hx := hi _ hr.start
  have hy := hi _ hr.stop
  refine ⟨hR,hv,he,fun u hu => (hi u hu).2.2.le.trans A.G.small,hx.1,hx.2.1,hy.2.1,hx.2.2,?_⟩
  unfold Additive.q peak
  split
  · exact hw _ hr.start
  exact hw _ hr.stop
namespace ActionRoot
theorem cover (D : Root.Normal r l f p y) (A : Action.Data D.clock U a B t) (hr : ∀ i, r i ≠ 0)
    (H : LocalFrame U t z b) (hs : Tendsto z U.tested (𝓝 y)) (ht : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth z x)
    (he : ∀ᶠ x in U.tested, speed z x (x.1.V x.2) =
      Action.gain l B t x*f (Damping.arg r a t x,z x)*speed t x (x.1.V x.2)) : covered U := by
  obtain ⟨i,F⟩ := frame D A H hs ht
  refine F.large (model D A hr) (param D A) (!A.e) (profile_grid _ (weight_ne D A hr)) (analytic_force D) (limit D A hr hs) ?_ ?_ (motion D A hr hs ht he)
  · refine A.limit.congr' ?_
    filter_upwards [A.positive] with x hx
    rw [action D A hx]
    rfl
  intro L hL
  filter_upwards [A.positive,A.high L hL] with x hx hh
  rw [action D A hx]
  exact hh
end ActionRoot
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneActionLabel
section -- module Hilbert16.Interior.SceneCaseRoot
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Diagonal Dulac
variable {d : ℕ} {U : Generic (RegularField d)} {t z : Point (RegularField d) → ℝ}
variable {m : ℕ} {A : Field U m} {N : A.Node} (B : Packet U A.baseGain A.coeffs N.coeffs)
theorem Packet.root (h : A.trueFor RegularField.V) (hz : B.kernel ((B.D.point,0),N.y) = 0)
    (hs : Root.slope B.kernel ((B.D.point,0),N.y) ≠ 0) : covered U := by
  obtain ⟨b,H⟩ := B.frame h
  obtain ⟨D⟩ := Root.normalize B.D.exponents B.weight B.analytic_kernel hz hs
  have ht := (B.clock.log_deriv.and A.state.differential).mono fun _ h => And.intro h.1.1 h.2.1
  let g := Action.gain B.weight B.amplitude B.clock.log
  have hv : Track U g := (Track.parameter U B.amplitude).mul (B.clock.track_exp B.weight)
  have hp : ∀ᶠ x in U.tested, 0 < g x := B.positive.mono fun _ h => mul_pos h (Real.exp_pos _)
  have he := (B.equation h).mono fun _ h => h.2
  have hf := A.state.track.lift N.state_limit
  by_cases hl : B.weight = 0
  · exact Damping.cover D H (a := B.D.initial) B.D.current_limit hf ht
      (fun _ => B.D.weight_ne _) B.positive hl he
  rcases hv.trichotomy hp with hz|hbig|⟨L,_,hL⟩
  · exact B.ordinary h (.inr ⟨hl,0,hz⟩)
  · obtain ⟨W⟩ := Action.exists_data D.clock U B.D.initial B.amplitude B.clock.log hl B.D.current_limit B.positive hbig
    exact ActionRoot.cover D W (fun _ => B.D.weight_ne _) H hf ht he
  exact B.ordinary h (.inr ⟨hl,L,hL⟩)
theorem Regular.covered (W : Regular U RegularField.V) : covered U := by
  obtain ⟨B⟩ := W.node.packet
  by_cases h : B.kernel ((B.D.point,0),W.node.y) = 0
  · exact B.root W.motion h ((B.regular_kernel W.simple).resolve_left (not_not.mpr h))
  exact B.nonvanishing W.motion h
theorem partition_of_monomial {d : ℕ}
    (h : ∀ U : Generic (RegularField d), Monomial U RegularField.V → covered U) :
    ∃ P : FiniteSpace, Nonempty (Partition d P.X) := by
  refine partition_of_local fun U => ?_
  rcases classify U with h₀|h₀|h₀
  · exact h₀.elim Stationary.covered
  · exact h₀.elim Regular.covered
  exact h₀.elim (h U)
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneCaseRoot
section -- module Hilbert16.Interior.SceneActionDomain
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Frame
open Dulac
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (D : Frame P) (g : P →L[ℝ] ℝ)
public def clamp : Frame P := by
  let h := fun w : P × Plane => 2*g w.1
  have hh (w) : AnalyticAt ℝ h w := analyticAt_const.mul ((g.analyticAt _).comp analyticAt_fst)
  let E := D.region.restrict (fun w => D.t w + h w) (fun w hw => (D.analytic_t w hw).add (hh w))
  let F := E.restrict (fun w => D.t w - h w) (fun w hw => (D.analytic_t w hw.1).sub (hh w))
  exact ⟨F,D.t,D.z,fun w hw => D.analytic_t w hw.1.1,fun w hw => D.analytic_z w hw.1.1⟩
theorem mem_clamp (x : P × Plane) :
    x ∈ (D.clamp g).region.U ↔ x ∈ D.region.U ∧ 0 < D.t x ∧ |g x.1 / D.t x| < 1/2 := by
  change ((x ∈ D.region.U ∧ 0 < D.t x+2*g x.1) ∧ 0 < D.t x-2*g x.1) ↔ _
  constructor
  · rintro ⟨⟨hx,hu⟩,hv⟩
    have ht : 0 < D.t x := by linarith
    refine ⟨hx,ht,?_⟩
    rw [abs_div,abs_of_pos ht,div_lt_iff₀ ht,abs_lt]
    constructor <;> linarith
  rintro ⟨hx,ht,he⟩
  rw [abs_div,abs_of_pos ht,div_lt_iff₀ ht,abs_lt] at he
  exact ⟨⟨hx,by linarith [he.1]⟩,by linarith [he.2]⟩
variable {D} {p : P} {V : Plane → Plane} {S : Set Plane}
theorem Regular.clamp (h : D.Regular p V S)
    (he : ∀ u ∈ S, 0 < D.time p u ∧ |g p / D.time p u| < 1/2) :
    (D.clamp g).Regular p V S :=
  ⟨h.open_U,fun u hu => (D.mem_clamp g _).mpr ⟨h.sub u hu,he u hu⟩,h.av,h.inc,h.transverse⟩
end Hilbert16.Interior.Frame
namespace Hilbert16.Interior.Bridge.Framed
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {D : Frame P}
theorem clamp (h : Framed D) (g : P →L[ℝ] ℝ) : Framed (D.clamp g) := by
  have hu : (D.clamp g).region.U ⊆ D.region.U := fun _ hx => hx.1.1
  refine ⟨?_,h.t.mono hu,h.z.mono hu⟩
  have hk : Formula D.region.U (fun w => 2*g w.1) := (Code.const 2).mul (Code.first.apply g)
  dsimp only [Frame.clamp]
  apply Margins.restrict _ ((h.t.sub hk).mono inter_subset_left)
  exact h.region.restrict (h.t.add hk)
end Hilbert16.Interior.Bridge.Framed
end
end -- module Hilbert16.Interior.SceneActionDomain
section -- module Hilbert16.Interior.SceneHighLists
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.High
open Dulac Diagonal Hilbert16.Interior.Additive Hilbert16.Interior.Scene.Affine
variable {Q : Type} {m n : ℕ} (u : Fin m → ℚ) (r β : Fin n → ℚ)
  (e : Bool) (hu : ∀ i, u i ≠ 0) (hr : ∀ i, r i ≠ 0)
public def quick : Profile n := profile (fun i => orient e (r i)/4)
  (fun i => div_ne_zero (orient_ne (hr i) _) (by norm_num))
public def weights : Amplitudes n := fun i => β i
theorem scaled (i) : rate ((quick r e hr).endAt i) (4*(quick r e hr).r i) = (r i:ℝ)*sign e := by
  have h (q : ℚ) : rate (direction q) (4*|(q:ℝ)|) = 4*(q:ℝ) := by
    rw [show rate (direction q) (4*|(q:ℝ)|) = 4*rate (direction q) |(q:ℝ)| by
      cases direction q <;> simp [rate],direction_rate]
  simp only [quick,profile,h]
  cases e <;> simp [sign,orient] <;> ring
public def base (e : Bool) (γ w : ℝ) := sign e*(w+γ*Real.log w)
public def view (a : Annulus.Info Q m n) (w : ℝ) : W Q m n :=
  ((a.1.1,(ListData.slow (profile u hu)).val a.1.2 a.2.2 w),
   (ListData.quick (quick r e hr) (weights β)).val a.2.1 a.2.2 w)
theorem fields (a : W Q m n) (γ s w : ℝ) :
    view u r β e hu hr (args 0 r a γ s) w = current u r β a (s+base e γ w) (Real.log w) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_)
  · have h₀ (b : Bool) : rate b 0 = 0 := by cases b <;> simp [rate]
    simp [view,ListData.val,ListData.slow,profile,direction_rate,h₀,monomial,args,slide,current,monomials]
  simp only [view,ListData.val,ListData.quick,scaled,weights,monomial,args,slide,current,monomials,joint,
    mul_assoc,← Real.exp_add,base]
  congr 2; ring
theorem slide_first (a : W Q m n) (t v s : ℝ) :
    slide 0 r (current u r β a t v) s = current u r β a (t+s) v := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_)
  · simp [slide,current,monomials]
  simp only [slide,current,monomials,joint,mul_assoc,← Real.exp_add]
  congr 2; ring
theorem field_eq (F : W Q m n → ℝ) (a : W Q m n) (γ s w t : ℝ) :
    Annulus.velocity (profile u hu) (quick r e hr) (weights β) (Affine.kernel 0 r F)
      (args 0 r a γ s) w (t-base e γ w-s) =
        F (current u r β a t (Real.log w))-F (reset (current u r β a t (Real.log w))) := by
  let x := view u r β e hu hr (args 0 r a γ s) w
  let z := t-base e γ w-s
  have he : slide 0 r x z = current u r β a t (Real.log w) := by
    unfold x
    rw [fields,slide_first,show s+base e γ w+z = t by unfold z; ring]
  change F (slide 0 r x z) - F (slide 0 r (reset x) z) = _
  rw [slide_reset,he]
public def normed (u : Fin m → ℚ) (l : ℚ) := fun i => u i/l
theorem powers (a : W Q m n) (l : ℚ) (hl : l ≠ 0) (k t v : ℝ) (hk : 0 < k) :
    current (normed u l) r (normed β l) (slide (normed u l) (normed β l) a (-Real.log k)) t
      (Real.log (k*Real.exp ((l:ℝ)*v))) = current u r β a t v := by
  have hl' : (l:ℝ) ≠ 0 := by exact_mod_cast hl
  rw [Real.log_mul hk.ne' (Real.exp_ne_zero _),Real.log_exp]
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_) <;>
    simp only [current,slide,monomials,joint,normed,Rat.cast_div,mul_assoc,← Real.exp_add] <;>
    congr 2 <;> field_simp <;> ring
end Hilbert16.Interior.Scene.High
end
end -- module Hilbert16.Interior.SceneHighLists
section -- module Hilbert16.Interior.SceneHigh
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.High
open Dulac Diagonal Hilbert16.Interior.Scene.Affine
variable {d : ℕ} (U : Generic (RegularField d))
public structure Data where
  t : Reading d
  w : Reading d
  b : Bool
  frame : LocalFrame U w t b
  smooth : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth w x
  Q : FiniteSpace
  m : ℕ
  n : ℕ
  a : RegularField d → W Q.X m n
  u : Fin m → ℚ
  r : Fin n → ℚ
  β : Fin n → ℚ
  p : Q.X
  limit : Tendsto (fun x => current u r β (a x.1) (t x) (Real.log (w x))) U.tested (𝓝 ((p,0),0))
  e : Bool
  γ : RegularField d → ℝ
  pos : ∀ᶠ x in U.tested, 0 < w x
  high : Tendsto (fun x => (w x)⁻¹) U.tested (𝓝 0)
  small : Tendsto (fun x => γ x.1/w x) U.tested (𝓝 0)
  slow : ∀ i, u i ≠ 0
  quick : ∀ i, r i ≠ 0
  F : W Q.X m n → ℝ
  analytic : AnalyticAt ℝ F ((p,0),0)
  motion : ∀ᶠ x in U.tested,
    let y := current u r β (a x.1) (t x) (Real.log (w x))
    speed t x (x.1.V x.2) = (sign e*(1+γ x.1/w x)+(F y-F (reset y)))*speed w x (x.1.V x.2)
namespace Data
variable {U} (A : Data U)
public def atPoint (x : Point (RegularField d)) := current A.u A.r A.β (A.a x.1) (A.t x) (Real.log (A.w x))
public def err (x : Point (RegularField d)) := A.F (A.atPoint x)-A.F (reset (A.atPoint x))
public def angle (x : Point (RegularField d)) := sign A.e*(1+A.γ x.1/A.w x)
public def dev (x : Point (RegularField d)) := A.t x-base A.e (A.γ x.1) (A.w x)
public def V (x : Point (RegularField d)) := oriented A.b x.1.V x.2
public def log := Real.log ∘ A.w
theorem relation : ∀ᶠ x in U.tested, speed A.t x (A.V x) = (A.angle x+A.err x)*speed A.w x (A.V x) :=
  A.motion.mono fun _ h => orient_speed h A.b
theorem error_limit : Tendsto A.err U.tested (𝓝 0) := by
  have h := A.analytic.continuousAt.tendsto
  have hr := (h.comp A.limit).sub (h.comp (A.limit.fst_nhds.prodMk_nhds tendsto_const_nhds))
  rw [sub_self] at hr
  exact hr
theorem jacobian : ∀ᶠ x in U.tested, Smooth A.dev x ∧ Smooth A.log x ∧ ∀ v,
    speed A.dev x v = speed A.t x v-A.angle x*speed A.w x v ∧
    speed A.log x v = (A.w x)⁻¹*speed A.w x v := by
  filter_upwards [A.smooth,A.pos] with x hs hp
  have ha : Smooth A.log x := hs.2.log hp.ne'
  have hb : Smooth A.dev x := hs.1.sub ((hs.2.add (ha.const_mul (A.γ x.1))).const_mul (sign A.e))
  refine ⟨hb,ha,fun v => ?_⟩
  have he : speed A.log x v = (A.w x)⁻¹*speed A.w x v :=
    hs.2.change (f := fun _ => Real.log) (Real.hasDerivAt_log hp.ne')
  refine ⟨speed_of_path hb ?_,he⟩
  have ht := (hs.1.deriv v).sub (((hs.2.deriv v).add ((ha.deriv v).const_mul (A.γ x.1))).const_mul (sign A.e))
  exact ht.congr_deriv (by rw [he]; unfold angle; ring)
theorem dev_speed : ∀ᶠ x in U.tested, Smooth A.dev x ∧ speed A.dev x (A.V x) = A.err x*speed A.w x (A.V x) := by
  filter_upwards [A.jacobian,A.relation] with x hs he
  exact ⟨hs.1,by rw [(hs.2.2 _).1,he]; ring⟩
theorem centered : LocalFrame U A.w A.dev A.b := by
  have ha := A.frame.clock
  have hb := (A.frame.state.pair ha).pair ((Realized.parameter U A.γ).pair (ha.log A.pos))
  have hz : Realized U A.dev := hb.map (v := fun w : Plane × Plane => w.1.1-sign A.e*(w.1.2+w.2.1*w.2.2))
    (Bridge.Code.first.fst.sub ((Bridge.Code.const _).mul (Bridge.Code.first.snd.add (Bridge.Code.second.fst.mul Bridge.Code.second.snd))))
    fun _ => (analyticAt_fst.comp analyticAt_fst).sub (analyticAt_const.mul ((analyticAt_snd.comp analyticAt_fst).add
      ((analyticAt_fst.comp analyticAt_snd).mul (analyticAt_snd.comp analyticAt_snd))))
  refine ⟨ha,hz,A.frame.vertical,A.frame.inc,?_⟩
  filter_upwards [A.frame.cross,A.jacobian] with x hc hh
  obtain ⟨v,h₁,h₂⟩ := hc
  exact ⟨v,h₁,by rw [(hh.2.2 _).1,h₁,mul_zero,sub_zero]; exact h₂⟩
theorem primitive {M : ℝ} (he : ∀ᶠ x in U.tested, |A.err x| ≤ M*‖(A.atPoint x).2‖) :
    ∃ g : Reading d, Tendsto g U.tested (𝓝 0) ∧ ∀ᶠ x in U.tested, Smooth A.dev x ∧ Smooth g x ∧
      |speed A.dev x (A.V x)| ≤ speed g x (A.V x) := by
  let z := fun x => speed A.w x (A.V x)
  have h := ((A.small.const_add 1).const_mul (sign A.e)).add A.error_limit
  simp only [add_zero,mul_one] at h
  have hv (i) : ∃ l : ℝ, l ≠ 0 ∧ Tendsto
      (fun x => ((A.r i:ℝ)*speed A.t x (A.V x)+(A.β i:ℝ)*speed A.log x (A.V x))/z x) U.tested (𝓝 l) := by
    refine ⟨(A.r i:ℝ)*sign A.e,mul_ne_zero (by exact_mod_cast A.quick i) (Action.sign_nonzero _),?_⟩
    have hh := (h.const_mul (A.r i:ℝ)).add (A.high.const_mul (A.β i:ℝ))
    rw [mul_zero,add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [A.relation,A.jacobian,A.frame.inc] with x hx he hz
    rw [hx,(he.2.2 _).2,eq_div_iff (show z x ≠ 0 from hz.ne')]
    unfold angle z
    ring
  obtain ⟨g,hg,hb⟩ := fast_primitive A.r A.β A.a A.t A.log A.limit.snd_nhds
    ((A.smooth.and (A.jacobian.and A.frame.inc)).mono fun _ h => ⟨h.1.1,h.2.1.2.1,h.2.2⟩) hv M
  refine ⟨g,hg,?_⟩
  filter_upwards [hb,he,A.dev_speed,A.frame.inc] with x hb he hs hi
  refine ⟨hs.1,hb.1,?_⟩
  rw [hs.2,abs_mul,abs_of_pos (show 0 < speed A.w x (A.V x) from hi)]
  exact (mul_le_mul_of_nonneg_right he hi.le).trans hb.2
end Data
end Hilbert16.Interior.Scene.High
end
end -- module Hilbert16.Interior.SceneHigh
section -- module Hilbert16.Interior.SceneHighLabel
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.High.Data
open Dulac Diagonal Hilbert16.Interior.Additive Hilbert16.Interior.Scene.Affine
variable {d : ℕ} {U : Generic (RegularField d)} (A : High.Data U)
public abbrev Param := W A.Q.X A.m A.n × ℝ
public def target (x : RegularField d) : A.Param := (A.a x,A.γ x)
public def S := profile A.u A.slow
public def E := High.quick A.r A.e A.quick
public def κ := weights A.β
public abbrev Kit (K : Set A.Q.X) (h ρ : ℝ) :=
  Annulus.Kit (Affine.kernel 0 A.r A.F) K h ρ ρ A.S A.E A.κ
variable {O : Domain A.Q.X} {K : Set A.Q.X} {h ρ : ℝ} (G : A.Kit K h ρ)
theorem bound (ho : A.p ∈ O.U) (hk : O.U ⊆ K) :
    ∀ᶠ x in U.tested, |A.err x| ≤ G.G.C*‖(A.atPoint x).2‖ := by
  filter_upwards [A.limit.eventually (near_anchor ho G.slowPos G.G.radius)] with x hx
  let y := A.atPoint x
  have hr := G.G.bound y.1 ⟨hk hx.1,mem_closedBall_zero_iff.mpr hx.2.1.le⟩ y.2 hx.2.2.le 0
    (by simpa using G.G.radius.le)
  simp only [Affine.kernel,slide_zero] at hr
  exact hr
public def good (O : Domain A.Q.X) (x : Point (RegularField d)) (v : ℝ) :=
  let y := High.view A.u A.r A.β A.e A.slow A.quick (args 0 A.r (A.a x.1) (A.γ x.1) v) (A.w x)
  y.1.1 ∈ O.U ∧ ‖y.1.2‖ < (ListData.slow A.S).cap G.slowCap ∧
    ‖y.2‖ < (ListData.quick A.E A.κ).cap G.fastCap
theorem near (ho : A.p ∈ O.U) :
    ∃ δ > 0, ∀ᶠ x in U.tested, ∀ v, |A.dev x-v| < δ → A.good G O x v := by
  let p : W A.Q.X A.m A.n := ((A.p,0),0)
  have hs := (analytic_slide 0 A.r (p,0)).continuousAt.tendsto
  rw [slide_zero] at hs
  obtain ⟨δ,hδ,he⟩ := uniform_near (hs.eventually (near_anchor ho
    ((ListData.slow A.S).positive G.slow_pos) ((ListData.quick A.E A.κ).positive G.fast_pos)))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [A.limit.eventually he] with x hx v hv
  have hh := hx (v-A.dev x) (by rwa [abs_sub_comm])
  have he : slide 0 A.r (A.atPoint x) (v-A.dev x) =
      High.view A.u A.r A.β A.e A.slow A.quick (args 0 A.r (A.a x.1) (A.γ x.1) v) (A.w x) := by
    rw [atPoint,slide_first,High.fields,dev]
    congr 1; ring
  unfold good
  rw [← he]
  exact hh
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hk : O.U ⊆ K) (D : Frame P) (g : P →L[ℝ] A.Param)
public def tilt : P →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ _ _).comp g
public def label {a : ℝ} (ha : 0 < a) (hb : a < 1/2) : Annulus.Label P A.Q.X A.m A.n where
  S := A.S
  E := A.E
  β := A.κ
  f := Affine.kernel 0 A.r A.F
  O := O
  K := K
  sub := hk
  d := h
  ρ := ρ
  R := ρ
  A := G
  δ := a
  pos := ha
  small := hb.le
  D := (D.clamp (A.tilt g)).centered
  g w := args 0 A.r (g w.1).1 (g w.1).2 (D.z w)
  analytic _ h := (analytic_args 0 A.r _).comp
    (((g.analyticAt _).comp analyticAt_fst).prod ((D.clamp (A.tilt g)).analytic_z _ ((mem_both _ _ _).mp h).1))
  positive _ h := ((D.mem_clamp (A.tilt g) _).mp ((mem_both _ _ _).mp h).2).2.1
  detune _ h := ((D.mem_clamp (A.tilt g) _).mp ((mem_both _ _ _).mp h).2).2.2
theorem test {c : ℝ} (ha : 0 < c) (hb : c < 1/2) {a : RegularField d} {p : P} {T : Set Plane} {x y : Plane}
    (hq : g p = A.target a) (hR : D.Regular p (oriented A.b a.V) T) (hF : OnFrame A.w A.dev D p a T)
    (he : ∀ u ∈ T, speed A.dev (a,u) (A.V (a,u)) = A.err (a,u)*speed A.w (a,u) (A.V (a,u)))
    (hx : x ∈ T) (hy : y ∈ T) (hc : ∀ u ∈ T, G.low < A.w (a,u) ∧ |A.γ a/A.w (a,u)| < c)
    (h₁ : A.good G O (a,x) (A.dev (a,x))) (h₂ : A.good G O (a,y) (A.dev (a,x))) :
    (Entry.annulus (A.label G hk D g ha hb)).test p (oriented A.b a.V) T x y := by
  let L := A.label G hk D g ha hb
  have hg (u) (hu : u ∈ T) : L.g (p,u) = args 0 A.r (A.a a) (A.γ a) (A.dev (a,u)) := by
    change args 0 A.r (g p).1 (g p).2 (D.state p u) = _
    rw [hq,hF.state _ hu]; rfl
  have ht (w u) (hu : u ∈ T) : L.D.time (p,w) u = A.w (a,u) := hF.time _ hu
  have hs (w) (hw : w ∈ T) (u) (hu : u ∈ T) : L.D.state (p,w) u = A.dev (a,u)-A.dev (a,w) :=
    congrArg₂ (·-·) (hF.state _ hu) (hF.state _ hw)
  have hv (u s) : Annulus.velocity L.S L.E L.β L.f (args 0 A.r (A.a a) (A.γ a) s) (A.w (a,u)) (A.dev (a,u)-s) =
      A.err (a,u) := High.field_eq _ _ _ _ A.slow A.quick _ _ _ _ _ _
  have hr : (D.clamp (A.tilt g)).Regular p (oriented A.b a.V) T := by
    refine hR.clamp _ fun u hu => ?_
    rw [hF.time _ hu,show A.tilt g p = A.γ a from congrArg Prod.snd hq]
    exact ⟨G.positive.trans (hc _ hu).1,(hc _ hu).2.trans hb⟩
  have hrel : L.Relation p (oriented A.b a.V) T := by
    refine fun w hw => ⟨hr.centered hw,fun u hu _ => ?_⟩
    rw [hg w hw,ht w u hu,hs w hw u hu,hv]
    change fderiv ℝ (D.centered.state (p,w)) u _ = _*D.speed _ _ _
    rw [Frame.center_derivative,Frame.speed,hF.dt _ hu,hF.dz _ hu]
    exact he u hu
  have small (u) (hu : u ∈ T) (hs : A.good G O (a,u) (A.dev (a,x))) : L.Small p x u := by
    unfold Annulus.Label.Small
    rw [hg x hx,ht _ _ hu]
    exact hs.2
  refine ⟨hrel,?_,?_,?_,small _ hx h₁,small _ hy h₂,?_⟩
  · rw [hg _ hx]; exact h₁.1
  · rw [ht _ _ hx]; exact (hc _ hx).1
  · rw [hg _ hx,ht _ _ hx]; exact (hc _ hx).2
  rw [hs _ hx _ hx,sub_self,abs_zero]
  exact G.G.pos
include A in
theorem covered : Scene.covered U := by
  intro M hM
  obtain ⟨O,K,h,ρ,G,c,ho,hO,hk,ha,hb,hC⟩ := hM.annulus A.Q A.S A.E A.κ (profile_grid _ A.slow)
    (profile_grid _ (fun i => div_ne_zero (orient_ne (A.quick i) A.e) (by norm_num : (4:ℚ) ≠ 0))) (fun i => ⟨A.β i,rfl⟩) (analytic_kernel 0 A.r A.analytic)
  have hq := G.positive
  obtain ⟨δ,hδ,he⟩ := A.near G ho
  obtain ⟨v,hv,hr⟩ := A.primitive (A.bound G ho hk)
  have hh := hv.abs.eventually_lt_const (show |(0:ℝ)| < δ/2 by simpa using half_pos hδ)
  have hc : ∀ᶠ x in U.tested, G.low < A.w x ∧ |A.γ x.1/A.w x| < c := by
    filter_upwards [A.pos,A.high.eventually_lt_const (inv_pos.mpr hq),
      A.small.abs.eventually_lt_const (show |(0:ℝ)| < c by simpa using ha)] with x hp hi hd
    exact ⟨(inv_lt_inv₀ hp hq).mp hi,hd⟩
  refine A.centered.cover A.target ((A.dev_speed.and hc).and (he.and (hh.and hr))) fun P D g hD =>
    ⟨.annulus A.Q A.m A.n (A.label G hk D g ha hb),Bridge.annulus _ (hD.clamp (A.tilt g)).centered
      (((Bridge.Code.first.apply g).pair (hD.clamp (A.tilt g)).center_input).map (formula_args 0 A.r)) hO hC,?_⟩
  intro a p T hq hR hF he x y hr
  have hx := he _ hr.start
  have hy := he _ hr.stop
  have hv := run_variation hr (fun u hu => (he u hu).2.2.2)
  have ht : |A.dev (a,y)-A.dev (a,x)| < δ := by
    linarith [(abs_lt.mp hx.2.2.1).1,(abs_lt.mp hy.2.2.1).2]
  exact A.test G hk D g ha hb hq hR hF (fun u hu => (he u hu).1.1.2) hr.start hr.stop (fun u hu => (he u hu).1.2)
    (hx.2.1 _ (by simpa using hδ)) (hy.2.1 _ ht)
end Hilbert16.Interior.Scene.High.Data
end
end -- module Hilbert16.Interior.SceneHighLabel
section -- module Hilbert16.Interior.SceneHighCorrection
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Split
open Dulac Diagonal Hilbert16.Interior.Scene.Affine
variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)
public abbrev D₁ := Correction (u A) (-A.k) (base A) A.point
public def original (x : RegularField d) := (target A x).1
public abbrev Record (D : D₁ A) := Action.Data D U (original A) A.swap.B A.v
theorem reverse_gain (hl : A.l = 0) (x) : Action.gain (-A.k) A.swap.B A.v x = A.swap.price x := by
  change _ = A.swap.B x.1*Real.exp (((-A.k:ℚ):ℝ)*A.v x + ((-A.l:ℚ):ℝ)*A.t x)
  simp [Action.gain,hl]
variable (D : D₁ A)
theorem record (hl : A.l = 0) (hk : A.k ≠ 0) (ht : Tendsto A.price U.tested (𝓝 0)) :
    Nonempty (Record A D) := by
  refine Action.exists_data _ _ _ _ _ (neg_ne_zero.mpr hk) (pure_limit A) A.swap.positive (ht.congr' ?_)
  exact .of_forall fun x => by dsimp only; rw [reverse_gain A hl,A.swap_price,inv_inv]
variable (G : Record A D)
public def high (w : Y A) := sign G.e*(1+D.ratio (recover A D w).1)/factor A D w
theorem analytic_high : AnalyticAt ℝ (high A D G) ((A.point,0),0) := by
  have hh := (Action.analytic_ratio D G.active).1
  have ha := hh.comp_of_eq (analyticAt_fst.comp (analytic_recover A D)) (by simp [anchor])
  have hn : factor A D ((A.point,0),0) ≠ 0 := by simp [factor,anchor,joined_zero,A.active]
  exact (analyticAt_const.mul (analyticAt_const.add ha)).div (analytic_factor A D) hn
theorem physical (x : Point (RegularField d)) : Damping.arg (u A) (original A) A.v x = (current A x).1 :=
  pure A x
theorem high_motion (hl : A.l = 0) :
    ∀ᶠ x in U.tested, let y := shift A D (current A x)
      speed A.t x (x.1.V x.2) = (sign G.e*(1+G.ratio x)+(high A D G y-high A D G (reset y)))*
        speed G.w x (x.1.V x.2) := by
  have hf := (A.analytic.continuousAt.tendsto.comp (limit A).fst_nhds).eventually_ne A.active
  have hs := G.speed_eq (A.smooth.mono fun _ h => h.2)
  filter_upwards [G.detune,hs,hf,(limit A).fst_nhds.eventually D.near,A.swap.motion] with x he hs hn hh hm
  let y := shift A D (current A x)
  let v := x.1.V x.2
  rw [physical] at he hs
  have h₀ : high A D G (reset y) = sign G.e*(1+G.ratio x) := by
    unfold high y
    rw [factor_reset _ _ _ hh hn,div_one,reset_recover,undo _ _ _ hh,he]
    rfl
  have h₁ : high A D G y = sign G.e*(1+G.ratio x)/(A.f (A.current x)/A.f (current A x).1) := by
    unfold high y
    rw [factor_full _ _ _ hh,undo _ _ _ hh,he]
  change speed A.t x v = A.swap.price x*(A.f (joint A.β A.r (A.a x.1) (A.v x) (A.t x)))⁻¹*speed A.v x v at hm
  rw [joint_swap,← reverse_gain _ hl] at hm
  change speed A.t x v = (sign G.e*(1+G.ratio x)+(high A D G y-high A D G (reset y)))*speed G.w x v
  rw [h₀,show ∀ u v : ℝ, u+(v-u)=v by intros; ring,h₁,div_mul_eq_mul_div,hs,hm]
  change A.f (current A x).1 ≠ 0 at hn
  simp only [base,Sheet.current,div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp
end Hilbert16.Interior.Scene.Split
end
end -- module Hilbert16.Interior.SceneHighCorrection
section -- module Hilbert16.Interior.SceneSteep
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Diagonal
variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)
namespace Split
open Hilbert16.Interior.Scene.Affine
theorem additive (hl : A.l = 0) (hk : A.k ≠ 0) (ht : Tendsto A.price U.tested (𝓝 0)) :
    Nonempty (High.Data U) := by
  obtain ⟨D⟩ : Nonempty (D₁ A) := Diagonal.correction _ _ (A.analytic.inv A.active) (inv_ne_zero A.active)
  obtain ⟨G⟩ := record A D hl hk ht
  have hs := A.smooth.mono fun _ h => h.2
  obtain ⟨b,H⟩ := G.frame A.swap.frame hs
  let s := High.normed (u A) (-A.k)
  let z := High.normed (β A) (-A.k)
  let a := fun p => slide s z (target A p) (-Real.log (G.k p))
  have he : ∀ᶠ x in U.tested, Affine.current s (r A) z (a x.1) (A.t x) (Real.log (G.w x)) =
      shift A D (current A x) := by
    filter_upwards [G.positive] with x hx
    exact (High.powers (u A) (r A) (β A) (target A x.1) (-A.k) G.active (G.k x.1) (A.t x) (time A D x) hx).trans
      (shifted A D x)
  have hr (i) : r A i ≠ 0 := by by_cases h : A.r i = 0 <;> simp [r,h]
  refine ⟨⟨A.t,G.w,b,H,(A.smooth.and (G.jacobian hs)).mono (fun _ h => ⟨h.1.1,h.2.1⟩),
    A.Q,A.n,A.n,a,s,r A,z,A.point,(shift_limit A D).congr' (he.mono fun _ h => h.symm),
    G.e,G.γ,G.pos,G.inv_limit,G.limit,(fun i => div_ne_zero (slow A i) G.active),hr,
    high A D G,analytic_high A D G,?_⟩⟩
  filter_upwards [he,high_motion A D G hl] with x he hm
  rw [he]
  exact hm
end Split
theorem Sheet.shallow (hl : A.l = 0) (hk : A.k ≠ 0) (ht : Tendsto A.price U.tested (𝓝 0)) : covered U :=
  (Split.additive A hl hk ht).some.covered
theorem Sheet.small (ht : Tendsto A.price U.tested (𝓝 0)) : covered U := by
  by_cases h : A.l = 0
  · by_cases h' : A.k = 0
    · exact A.flat_small h h' ht
    exact A.shallow h h' ht
  exact A.tiny h ht
theorem Sheet.steep (ht : Tendsto (fun x => (A.price x)⁻¹) U.tested (𝓝 0)) : covered U :=
  A.swap.small (ht.congr' (.of_forall fun x => (A.swap_price x).symm))
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneSteep
section -- module Hilbert16.Interior.SceneRationalSlope
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac
variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)
theorem Sheet.or_rational : covered U ∨
    A.k = 0 ∧ ∃ q : ℚ, q ≠ 0 ∧ Tendsto A.ratio U.tested (𝓝 (q:ℝ)) := by
  rcases A.tracked.trichotomy A.price_pos with ht|ht|⟨s,hs,ht⟩
  · exact .inl (A.small ht)
  · exact .inl (A.steep ht)
  change Tendsto A.price U.tested (𝓝 s) at ht
  by_cases hk : A.k = 0
  swap
  · exact .inl (A.comparable hk hs ht)
  by_cases hl : A.l = 0
  swap
  · exact .inl (A.swap.comparable (neg_ne_zero.mpr hl) (inv_pos.mpr hs)
      ((ht.inv₀ hs.ne').congr' (.of_forall fun _ => (A.swap_price _).symm)))
  by_cases h : ∀ i, A.r i ≠ 0 → (A.r i:ℝ)+(A.β i:ℝ)*(A.f (A.point,0)*s) ≠ 0
  · exact .inl (A.flat hl hk ht h)
  push Not at h
  obtain ⟨i,hr,h⟩ := h
  have hb : A.β i ≠ 0 := by
    intro he
    simp [he,hr] at h
  let q := -A.r i / A.β i
  have he : (q:ℝ) = s*A.f (A.point,0) := by
    rw [show (q:ℝ) = -(A.r i:ℝ)/(A.β i:ℝ) by simp [q],div_eq_iff (show (A.β i:ℝ) ≠ 0 by exact_mod_cast hb)]
    linear_combination -h
  exact .inr ⟨hk,q,div_ne_zero (neg_ne_zero.mpr hr) hb,he.symm ▸ ht.mul A.unit_limit⟩
theorem Annular.covered (H : Annular U RegularField.V) : covered U := by
  obtain ⟨B⟩ := H.monomial.label
  rcases (Monomial.Label.sheet B).or_rational with h|⟨h,_⟩
  · exact h
  change ((H.monomial.power:ℤ):ℚ) = 0 at h
  have he : H.monomial.power = 0 := by exact_mod_cast h
  change (((H.j.val+1:ℕ):ℤ)-0)-1 = 0 at he
  have := H.positive
  omega
theorem ready.covered (h : ready U RegularField.V) : covered U := by
  rcases h with h|h|h
  · exact h.elim Stationary.covered
  · exact h.elim Regular.covered
  exact h.elim Annular.covered
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneRationalSlope
section -- module Hilbert16.Interior.SceneReweight
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac
variable {α : Type} {U : Generic α} {V : α → Plane → Plane} {m : ℕ}
public def Scale.tilt {C : Clock U} (D : Clock U) (h : D.nearer C.center) (q : ℚ) : Scale C where
  clock := D
  nearer := h
  radius := ⟨fun _ => 1,q,fun _ => zero_le_one⟩
  positive := D.positive.mono fun _ h => mul_pos zero_lt_one (Real.rpow_pos_of_pos h _)
namespace Field
variable (A : Field U m) (S : Scale A.clock)
theorem bin_speed : ∀ᶠ x in U.tested, ∀ v,
    speed (A.bin S).state.log x v = speed A.state.log x v - S.γ*speed S.clock.log x v := by
  let D := (A.bin S).state
  have hh := U.from_base.eventually (A.state.transform_speed (RealExpr.const U 0) S.expr S.active)
  filter_upwards [hh,D.differential,A.state.differential,D.log_deriv,A.state.log_deriv,S.clock.log_deriv,
    U.from_base.eventually S.rate,U.from_base.eventually S.active,U.from_base.eventually S.clock.valid,A.state.nz]
    with x he hd ha hd' ha' ht hr hs hn hu v
  let z := project x
  have he := he x.2.2 v
  change S.s z*D.speed z x.2.2 v =
    A.state.speed z x.2.2 v-v.1*(dx (fun _ => 0) z+dx S.s z*D.sample x) at he
  rw [show dx (fun _ => 0) z = 0 by simp [dx],zero_add] at he
  have he' : D.speed z x.2.2 v =
      (A.state.speed z x.2.2 v-v.1*(dx S.s z*D.sample x))/S.s z :=
    (eq_div_iff hs).mpr ((mul_comm ..).trans he)
  have hr' : dx S.s z = S.γ*S.s z/S.clock.offset z := (eq_div_iff hn).mpr ((mul_comm ..).trans hr)
  change speed D.log x v = _
  rw [hd'.2,ha'.2,ht.2,hd.2,ha.2,he',hr',show D.sample x = _ from A.bin_state S x]
  unfold z
  field_simp
theorem classify_fixed (h : A.trueFor V) (ha : A.separated) :
    ready U V ∨ ∃ i k, Dominant A.state A.num i ∧ Dominant A.state A.den k := by
  by_cases hn : ∀ᶠ z in U.line, A.num z ≠ 0
  swap
  · exact .inl (.inl (A.zero_case h ha hn))
  rcases split (D := A.state) A.clock A.hn hn with ⟨i,hi⟩|ht
  swap
  · exact .inl (A.comparable h ha ht)
  rcases split (D := A.state) A.clock A.hd (A.active_den ha) with ⟨k,hk⟩|ht
  · exact .inr ⟨i,k,hi,hk⟩
  exact .inl (A.comparable h ha ht)
end Field
theorem separated_seed {d : ℕ} (U : Generic (RegularField d)) :
    ∃ A : Field U d, A.trueFor RegularField.V ∧ A.separated := by
  let f := fun p : RegularField d => data d p.val.1 p.val.2
  have he : Connector.system ∘ f = RegularField.V := funext fun p =>
    data_correct p.property.1 p.property.2.1
  have hn (p) : ¬ Poles.Vertical (f p).1 :=
    Poles.nonvertical p.property.2.2 (fun z => congrArg Prod.fst (congrFun (congrFun he p) z))
  obtain ⟨b,hb⟩ := U.direction (fun _ => 0)
  let C : Clock U := ⟨fun _ => 0,b,hb⟩
  obtain ⟨c,hc,h⟩ := pole_center (expr_horizontal U (Prod.fst ∘ f))
    (active_horizontal U (Prod.fst ∘ f) hn) (fun x => x.2.2)
  refine ⟨seed U f C hc,he ▸ seed_true U f C hc,?_⟩
  simp only [Field.separated,seed,Coordinate.sample,Coordinate.transform_val,div_one]
  simpa only [originState,Coordinate.val,one_mul,add_zero] using h
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.SceneReweight
section -- module Hilbert16.Interior.SceneFinal
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac
variable {d : ℕ} {U : Generic (RegularField d)} (W : Monomial U RegularField.V)
theorem Monomial.slow {f : Reading d} (ht : Tendsto f U.tested (𝓝 0))
    (he : ∀ᶠ x in U.tested, speed W.A.state.log x (x.1.V x.2) = f x*speed W.A.clock.log x (x.1.V x.2)) :
    covered U := by
  obtain ⟨B⟩ := W.label
  let A := Label.sheet B
  rcases A.or_rational with h|⟨_,q,hq,h⟩
  · exact h
  let S := Scale.tilt B.clock B.nearer 0
  obtain ⟨l,hl⟩ := S.ratio_limit
  have hn : ∀ᶠ x in U.tested, f x*S.ratio (project x) = A.ratio x := by
    filter_upwards [A.motion,he,A.frame.vertical,B.clock.log_deriv,W.A.clock.log_deriv,
      U.from_base.eventually B.clock.valid,U.from_base.eventually W.A.clock.valid]
      with x hm he hv hd hu hi hj
    let v := x.1.V x.2
    change speed W.A.state.log x v = A.ratio x*speed B.clock.log x v at hm
    rw [he,hu.2,hd.2] at hm
    change f x*(B.clock.offset (project x)/W.A.clock.offset (project x)) = _
    unfold v at hm
    field_simp at hm ⊢
    exact hm
  have hr := (ht.mono_left U.tested_le).mul (show Tendsto (S.ratio ∘ project) U.filter (𝓝 l) from hl)
  rw [zero_mul] at hr
  have hz := tendsto_nhds_unique (h.mono_left U.tested_le) (hr.congr' (hn.filter_mono U.tested_le))
  exact (hq (by exact_mod_cast hz)).elim
theorem Monomial.separated_cover (hs : W.A.separated) : covered U := by
  obtain ⟨B⟩ := W.label
  let A := Label.sheet B
  rcases A.or_rational with h|⟨_,q,_,ht⟩
  · exact h
  let S := Scale.tilt B.clock B.nearer q
  let H := W.A.bin S
  have hh := W.A.bin_true S W.motion
  rcases H.classify_fixed hh (W.A.bin_separated S hs) with h|⟨i,k,hi,hk⟩
  · exact h.covered
  let N : Monomial U RegularField.V := ⟨_,H,hh,i,k,hi,hk⟩
  have he := ht.sub_const (q:ℝ)
  rw [sub_self] at he
  refine N.slow he ?_
  filter_upwards [W.A.bin_speed S,A.motion] with x hx hm
  let v := x.1.V x.2
  change speed (W.A.bin S).state.log x v = (A.ratio x-(q:ℝ))*speed B.clock.log x v
  rw [hx,sub_mul]
  exact congrArg (fun a => a-(q:ℝ)*speed B.clock.log x v) hm
theorem complete (U : Generic (RegularField d)) : covered U := by
  obtain ⟨A,h,hs⟩ := separated_seed U
  rcases A.classify_fixed h hs with hh|⟨i,k,hi,hk⟩
  · exact hh.covered
  exact Monomial.separated_cover ⟨d,A,h,i,k,hi,hk⟩ hs
end Hilbert16.Interior.Scene
namespace Hilbert16.Interior
theorem finite_partition (d : ℕ) : ∃ P : FiniteSpace, Nonempty (Partition d P.X) :=
  Scene.partition_of_local Scene.complete
theorem finite_atlas (d : ℕ) : ∃ P : FiniteSpace, ∃ k : ℕ, Nonempty (Atlas d P.X (Fin k)) := by
  obtain ⟨P,⟨A⟩⟩ := finite_partition d
  exact ⟨P,A.count,⟨A.atlas⟩⟩
end Hilbert16.Interior
end
end -- module Hilbert16.Interior.SceneFinal
section -- module Hilbert16.Interior.BridgeFinal
noncomputable section
open Set
namespace Hilbert16.Interior.Bridge
theorem written_atlas (d : ℕ) {T : Set Atom} (hT : Supply T) :
    ∃ P : FiniteSpace, ∃ k : ℕ, ∃ A : Atlas d P.X (Fin k), ∀ i, WrittenEntry T (A.chart i).entry := by
  obtain ⟨P,A,h⟩ := Scene.written_partition (d := d) (fun U => Scene.complete U T hT)
  exact ⟨P,A.count,A.atlas,h⟩
theorem transfer_atlas (d : ℕ) :
    ∃ P : FiniteSpace, ∃ k : ℕ, ∃ A : Atlas d P.X (Fin k), ∀ i, WrittenEntry transfers (A.chart i).entry :=
  written_atlas d supply_transfers
theorem elimination (d : ℕ) {T : Set Atom} (hT : Supply T) (ht : Tests T) : AtlasElimination d := by
  obtain ⟨P,k,A,hA⟩ := written_atlas d hT
  exact atlas_elimination A hA ht
theorem theoremA_of_tests {T : Set Atom} (hT : Supply T) (ht : Tests T) : TheoremA :=
  theoremA_of_elimination fun d _ => elimination d hT ht
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeFinal
section -- module Hilbert16.Insertion.ChannelsFinal
namespace Hilbert16.Interior.Bridge
variable {R : Rings}
theorem theoremA_of_channels {T : Set Atom} (hs : Supply T)
    (ht : ∀ a ∈ T, a.Channels R) (he : InitialElimination R) : TheoremA :=
  theoremA_of_tests hs (tests_of_channels ht he)
theorem theoremA_of_transfer_channels (ht : ∀ a ∈ transfers, a.Channels R)
    (he : InitialElimination R) : TheoremA :=
  theoremA_of_channels supply_transfers ht he
end Hilbert16.Interior.Bridge
end -- module Hilbert16.Insertion.ChannelsFinal
section -- module Hilbert16.Interior.LinkAction
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Hilbert16.Interior.Additive
theorem inverse_rate {δ x : ℝ} (hδ : -(1/2:ℝ) < δ) (hx : 1 ≤ x) :
    HasDerivAt (fun t => logSpan (t,δ)) (Real.exp (logSpan (x,δ))+δ)⁻¹ x := by
  let u := logSpan (x,δ)
  obtain ⟨hu,hv⟩ := solved (v := (x,δ)) hδ hx
  let f := fun t => logSpan (t,δ)
  have hh : AnalyticAt ℝ f x :=
    (analytic_logSpan (v := (x,δ)) hδ hx).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hd := hh.differentiableAt.hasDerivAt
  have he : f ∘ advance δ =ᶠ[𝓝 u] id :=
    (isOpen_Ioi.eventually_mem hu).mono fun _ hs => agrees hδ hs rfl
  have ha : HasDerivAt f (deriv f x) (advance δ u) := by rwa [hv]
  have hm := ((ha.comp u (deriv_advance δ u)).congr_of_eventuallyEq he.symm).unique (hasDerivAt_id u)
  refine hd.congr_deriv ?_
  rw [← one_div,eq_div_iff (velocity_pos hδ hu).ne']
  exact hm
public def length (v : Params) := corrected v - lower v
public def params (v : Params) : Plane := (length v / lower v,delta v)
public structure Region (y : Plane) : Prop where
  sign : 0 ≤ y.1
  small : |y.2| < 1/2
public def turn (y : Plane) (t : ℝ) := logSpan (1+y.1*t,y.2)
public def stretch (y : Plane) (t : ℝ) := Real.exp (turn y t)
public def clockRate (y : Plane) (t : ℝ) := stretch y t + y.2
variable {y : Plane} (h : Region y) {t : ℝ}
theorem region {v : Params} (h : Corner v) : Region (params v) :=
  ⟨div_nonneg (sub_nonneg.mpr h.order) h.pos.le,h.small⟩
namespace Region
include h
theorem allowed : -(1/2:ℝ) < y.2 := (abs_lt.mp h.small).1
theorem sufficient (ht : 0 ≤ t) : 1 ≤ 1+y.1*t := le_add_of_nonneg_right (mul_nonneg h.sign ht)
theorem solved (ht : 0 ≤ t) : turn y t ∈ branch ∧ advance y.2 (turn y t) = 1+y.1*t :=
  Additive.solved h.allowed (h.sufficient ht)
theorem positive (ht : 0 ≤ t) : 0 < clockRate y t := velocity_pos h.allowed (h.solved ht).1
theorem analytic (ht : 0 ≤ t) : AnalyticAt ℝ (fun u : Plane × ℝ => turn u.1 u.2) (y,t) :=
  (analytic_logSpan (v := (1+y.1*t,y.2)) h.allowed (h.sufficient ht)).comp_of_eq
    ((analyticAt_const.add ((analyticAt_fst.comp analyticAt_fst).mul analyticAt_snd)).prod
     (analyticAt_snd.comp analyticAt_fst)) rfl
theorem deriv (ht : 0 ≤ t) : HasDerivAt (turn y) (y.1/clockRate y t) t := by
  refine ((inverse_rate h.allowed (h.sufficient ht)).comp t
    (((hasDerivAt_id' t).const_mul y.1).const_add 1)).congr_deriv ?_
  simp only [clockRate,stretch,turn,div_eq_mul_inv,mul_one,mul_comm]
theorem zero : turn y 0 = 0 := agrees h.allowed zero_mem (by simp [advance])
theorem mono : MonotoneOn (turn y) (Ici 0) := by
  intro a ha b hb hab
  refine ((advance_mono h.allowed).le_iff_le (h.solved ha).1 (h.solved hb).1).mp ?_
  rw [(h.solved ha).2,(h.solved hb).2]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hab h.sign) 1
theorem nonneg (ht : 0 ≤ t) : 0 ≤ turn y t := h.zero ▸ h.mono (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) ht ht
theorem one_le (ht : 0 ≤ t) : 1 ≤ stretch y t := Real.one_le_exp (h.nonneg ht)
end Region
theorem total {v : Params} (hv : Corner v) : turn (params v) 1 = span v := by
  unfold turn params length span
  rw [mul_one,sub_div,div_self hv.pos.ne']
  congr 2
  ring
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkAction
section -- module Hilbert16.Interior.LinkActionCut
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Hilbert16.Interior.Additive
public def cut (y : Plane) (u d : ℝ) : Plane := (d*y.1/stretch y u,y.2/stretch y u)
variable {y : Plane} (h : Region y) {u d t : ℝ}
namespace Region
include h
theorem cut_size (hu : 0 ≤ u) (hd : 0 ≤ d) :
    0 ≤ (cut y u d).1 ∧ (cut y u d).1 ≤ d*y.1 ∧ |(cut y u d).2| ≤ |y.2| := by
  have hv := mul_nonneg hd h.sign
  refine ⟨div_nonneg hv (Real.exp_pos _).le,div_le_self hv (h.one_le hu),?_⟩
  change |y.2/Real.exp (turn y u)| ≤ _
  rw [abs_div,abs_of_pos (Real.exp_pos _)]
  exact div_le_self (abs_nonneg _) (h.one_le hu)
theorem sliced (hu : 0 ≤ u) (hd : 0 ≤ d) : Region (cut y u d) :=
  ⟨(h.cut_size hu hd).1,(h.cut_size hu hd).2.2.trans_lt h.small⟩
theorem turn_cut (hu : 0 ≤ u) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    turn (cut y u d) t = turn y (u+d*t) - turn y u := by
  have hv : u ≤ u+d*t := le_add_of_nonneg_right (mul_nonneg hd ht)
  have hb := sub_nonneg.mpr (h.mono hu (hu.trans hv) hv)
  refine agrees (h.sliced hu hd).allowed (lt_of_lt_of_le Additive.zero_mem hb) ?_
  have ha := (h.solved hu).2
  have he := (h.solved (hu.trans hv)).2
  change advance (y.2/stretch y u) (turn y (u+d*t) - turn y u) = 1 + d*y.1/stretch y u*t
  unfold advance stretch at *
  rw [Real.exp_sub]
  field_simp
  linarith
theorem stretch_cut (hu : 0 ≤ u) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    stretch (cut y u d) t = stretch y (u+d*t)/stretch y u := by
  unfold stretch; rw [h.turn_cut hu hd ht,Real.exp_sub]
theorem rate_cut (hu : 0 ≤ u) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    clockRate (cut y u d) t = clockRate y (u+d*t)/stretch y u := by
  unfold clockRate; rw [h.stretch_cut hu hd ht,add_div]; rfl
theorem analytic_cut (hu : 0 ≤ u) : AnalyticAt ℝ (fun y => cut y u d) y := by
  have ha := ((h.analytic hu).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).rexp'
  exact ((analyticAt_const.mul analyticAt_fst).div ha (Real.exp_ne_zero _)).prod
    (analyticAt_snd.div ha (Real.exp_ne_zero _))
end Region
public def base (up : Bool) (u d : ℝ) := if up then u else 1-(u+d)
theorem base_pos {u d : ℝ} (up : Bool) (hu : u ∈ Time) (hv : u+d ∈ Time) : 0 ≤ base up u d := by
  cases up
  · exact sub_nonneg.mpr hv.2
  exact hu.1
theorem base_side (up : Bool) (u d t : ℝ) :
    side up (u+d*t) = base up u d + d*side up t := by
  cases up <;> simp only [side,base,Bool.false_eq_true,↓reduceIte]
  ring
theorem side_time (up : Bool) {t : ℝ} (ht : t ∈ Time) : side up t ∈ Time := by
  cases up
  · exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  exact ht
theorem side_deriv (up : Bool) (t : ℝ) : HasDerivAt (side up) (Additive.slope up 1) t := by
  cases up
  · exact (hasDerivAt_id' t).const_sub 1
  exact hasDerivAt_id' t
theorem side_side (up : Bool) (t : ℝ) : side up (side up t) = t := by cases up <;> simp [side]
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionCut
section -- module Hilbert16.Interior.LinkActionTime
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Hilbert16.Interior.Additive
public def atTime (v : Params) (t : ℝ) := lower v*stretch (params v) t
public def logTime (v : Params) (up : Bool) (t : ℝ) := side up (turn (params v) (side up t)/span v)
public def lineTime (v : Params) (t : ℝ) := (atTime v t - lower v)/width v
public structure Strict (v : Params) : Prop extends Corner v where
  lt : lower v < corrected v
namespace Strict
variable {v : Params} (h : Strict v) (up : Bool)
include h
theorem region : Region (params v) := Action.region h.toCorner
theorem width_pos : 0 < width v := sub_pos.mpr (h.toCorner.strict h.lt)
theorem span_pos : 0 < span v := by
  have he := h.toCorner.strict h.lt
  change lower v < lower v*Real.exp (span v) at he
  have hp := h.pos
  by_contra! hh
  exact he.not_ge (mul_le_of_le_one_right hp.le (Real.exp_le_one_iff.mpr hh))
theorem lift_zero : atTime v 0 = lower v := by simp [atTime,stretch,h.region.zero]
theorem lift_one : atTime v 1 = upper v := by rw [atTime,stretch,total h.toCorner]; rfl
theorem log_zero : logTime v up 0 = 0 := by
  cases up <;> simp [logTime,side,h.region.zero,total h.toCorner,h.span_pos.ne']
theorem log_one : logTime v up 1 = 1 := by
  cases up <;> simp [logTime,side,h.region.zero,total h.toCorner,h.span_pos.ne']
theorem line_zero : lineTime v 0 = 0 := by simp [lineTime,h.lift_zero]
theorem line_one : lineTime v 1 = 1 := by rw [lineTime,h.lift_one,← width,div_self h.width_pos.ne']
theorem log_point (t : ℝ) : point up v (logTime v up t) = atTime v (side up t) := by
  rw [point,logTime,side_side,mul_div_cancel₀ _ h.span_pos.ne']
  rfl
theorem line_point (t : ℝ) : line v (lineTime v t) = atTime v t := by
  rw [line,lineTime,mul_div_cancel₀ _ h.width_pos.ne'];ring
theorem in_turn {t : ℝ} (ht : t ∈ Time) : turn (params v) t ∈ Icc 0 (span v) :=
  ⟨h.region.nonneg ht.1,(h.region.mono ht.1 (show (1:ℝ) ∈ Ici 0 by simp) ht.2).trans_eq (total h.toCorner)⟩
theorem in_log {t : ℝ} (ht : t ∈ Time) : logTime v up t ∈ Time := by
  have hh := h.in_turn (side_time up ht)
  exact side_time _ ⟨div_nonneg hh.1 h.span_pos.le,(div_le_one h.span_pos).mpr hh.2⟩
theorem in_lift {t : ℝ} (ht : t ∈ Time) : atTime v t ∈ Icc (lower v) (upper v) :=
  ⟨le_mul_of_one_le_right h.pos.le (h.region.one_le ht.1),
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h.in_turn ht).2) h.pos.le⟩
theorem in_line {t : ℝ} (ht : t ∈ Time) : lineTime v t ∈ Time :=
  ⟨div_nonneg (sub_nonneg.mpr (h.in_lift ht).1) h.width_pos.le,
    (div_le_one h.width_pos).mpr (sub_le_sub_right (h.in_lift ht).2 _)⟩
theorem clock_eq {t : ℝ} (ht : 0 ≤ t) : clock v (atTime v t) = lower v+length v*t := by
  have he := (h.region.solved ht).2
  rw [clock,atTime,mul_div_cancel_left₀ _ h.pos.ne',stretch,Real.log_exp]
  change Real.exp _ + delta v * turn (params v) t = 1+length v/lower v*t at he
  have hh := congrArg (lower v * ·) he
  rw [mul_add,mul_add,mul_one,← mul_assoc (lower v) (length v/lower v),mul_div_cancel₀ _ h.pos.ne'] at hh
  linarith
theorem log_rate {t : ℝ} (ht : t ∈ Time) :
    HasDerivAt (logTime v up) ((params v).1/clockRate (params v) (side up t)/span v) t := by
  have hb := ((h.region.deriv (side_time up ht).1).comp t (side_deriv up t)).div_const (span v)
  refine ((side_deriv up _).comp t hb).congr_deriv ?_
  cases up <;> simp [Additive.slope,neg_div]
theorem line_rate {t : ℝ} (ht : t ∈ Time) : HasDerivAt (lineTime v)
    (length v * (stretch (params v) t / clockRate (params v) t) / width v) t := by
  have hh := ((h.region.deriv ht.1).exp.const_mul (lower v)).sub_const (lower v)
  refine (hh.div_const (width v)).congr_deriv ?_
  change lower v * (stretch (params v) t * (length v / lower v / clockRate (params v) t)) / width v = _
  simp only [div_eq_mul_inv]
  linear_combination (length v*stretch (params v) t*(clockRate (params v) t)⁻¹*(width v)⁻¹) * (mul_inv_cancel₀ h.pos.ne')
end Strict
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionTime
section -- module Hilbert16.Interior.LinkActionLayers
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Hilbert16.Interior.Additive
public def height (y : Plane) (e : Bool) := if e then 0 else Real.log (1+y.1)
public def power (e : Bool) (b : ℝ) (y : Plane) (t : ℝ) := Real.exp (b*(turn y t-height y e))
public def inner (up e : Bool) := if up then e else !e
public def weights {n : ℕ} (E : Profile n) (up : Bool) (i : Fin n) := rate (inner up (E.endAt i)) (E.r i)
public def values {n : ℕ} (E : Profile n) (up : Bool) (β a : Amplitudes n) (y : Plane) (t : ℝ) (i : Fin n) :=
  a i*power (inner up (E.endAt i)) (β i) y (side up t)
public def four {n : ℕ} (E : Profile n) : Profile n :=
  ⟨E.endAt,fun i => 4*E.r i,fun i => mul_pos (by norm_num) (E.positive i)⟩
variable {v : Params} (h : Strict v) {n : ℕ} (E : Profile n)
namespace Strict
include h
theorem sum_eq : 1 + (params v).1 = corrected v/lower v := by
  unfold params length
  rw [sub_div,div_self h.pos.ne']; ring
theorem log_anchor (e : Bool) (t : ℝ) :
    Real.log (atTime v t/Additive.anchor e v) = turn (params v) t - height (params v) e := by
  cases e
  · simp only [Additive.anchor,height,Bool.false_eq_true,↓reduceIte,h.sum_eq,atTime,stretch]
    have hc := (h.pos.trans h.lt).ne'
    rw [Real.log_div (mul_ne_zero h.pos.ne' (Real.exp_ne_zero _)) hc,Real.log_div hc h.pos.ne',
      Real.log_mul h.pos.ne' (Real.exp_ne_zero _),Real.log_exp]
    ring
  simp [Additive.anchor,height,atTime,stretch,h.pos.ne']
theorem fast_eq (e : Bool) (r b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fast e r b v (atTime v t) = Interior.layer e (4*r) (length v) t * power e b (params v) t := by
  simp only [fast,exponent,h.log_anchor,h.clock_eq ht,Interior.layer,power,← Real.exp_add]
  congr 1
  cases e <;> simp only [rate,Additive.anchor,side,length,Bool.false_eq_true,↓reduceIte] <;> ring
theorem slow_eq (a : Amplitudes n) {t : ℝ} (ht : 0 ≤ t) :
    powers E a v (atTime v t) = values E true (weights E true) a (params v) t := by
  funext i
  simp [powers,Additive.slow,h.fast_eq _ _ _ ht,Interior.layer,values,weights,inner,side]
theorem quick_eq (β a : Amplitudes n) {t : ℝ} (ht : 0 ≤ t) :
    quick E β a v (atTime v t) =
      values E true β ((four E).val a (length v) t) (params v) t := by
  funext i
  simp only [quick,h.fast_eq _ _ _ ht,values,Profile.val,four,inner,side,↓reduceIte,mul_assoc]
theorem rescaled (up : Bool) (a : Amplitudes n) (t : ℝ) :
    E.val (Additive.rescale E up v a) (span v) (logTime v up t) =
      values E up (weights E up) a (params v) t := by
  have he := h.log_anchor false 1
  rw [h.lift_one,total h.toCorner] at he
  change Real.log (upper v/corrected v) = span v - height (params v) false at he
  funext i
  simp only [Profile.val,Interior.layer,Additive.rescale,endUnit,he,values,power,weights,inner,logTime]
  cases up <;> cases E.endAt i <;>
    simp only [Bool.false_eq_true,Bool.true_eq_false,Bool.not_true,Bool.not_false,↓reduceIte,
      side,height,rate,mul_assoc,← Real.exp_add] <;> congr 2 <;> field_simp [h.span_pos.ne'] <;> ring
end Strict
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionLayers
section -- module Hilbert16.Interior.LinkActionLocal
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Hilbert16.Interior.Additive
public def start (e : Bool) : ℝ := if e then 0 else 1
public def travelled (up : Bool) (y : Plane) (t : ℝ) := turn y (side up t)
public def monomial (up e : Bool) (b : ℝ) (y : Plane) (t : ℝ) :=
  Real.exp (b*(travelled up y t-travelled up y (start e)))
theorem start_mem (e : Bool) : start e ∈ Time := by cases e <;> simp [start,Time]
variable {n : ℕ} (E : Profile n) (up : Bool) (β : Amplitudes n)
public def scale (a : Amplitudes n) (y : Plane) (t : ℝ) (i : Fin n) := a i*monomial up (E.endAt i) (β i) y t
public def transmit (a : Amplitudes n) (y : Plane) (u d : ℝ) (i : Fin n) :=
  values E up β a y (u+d*start (E.endAt i)) i
theorem scale_zero (y : Plane) (t : ℝ) : scale E up β 0 y t = 0 := by ext; simp [scale]
theorem restrict_profiles (a : Amplitudes n) {y : Plane} (hy : Region y) {u d t : ℝ}
    (hu : u ∈ Time) (hd : 0 ≤ d) (hv : u+d ∈ Time) (ht : t ∈ Time) :
    scale E up β (transmit E up β a y u d) (cut y (base up u d) d) t =
      values E up β a y (u+d*t) := by
  have he (s : ℝ) (hs : s ∈ Time) : travelled up (cut y (base up u d) d) s =
      turn y (side up (u+d*s))-turn y (base up u d) := by
    rw [travelled,hy.turn_cut (base_pos _ hu hv) hd (side_time up hs).1,base_side]
  funext i
  simp only [scale,transmit,values,power,monomial,he t ht,he _ (start_mem _),mul_assoc,← Real.exp_add]
  congr 2
  ring
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {p : X} {s : X → ℝ} {a : X → Amplitudes n} {y : X → Plane}
theorem analytic_side (hs : AnalyticAt ℝ s p) : AnalyticAt ℝ (fun x => side up (s x)) p := by
  cases up
  · exact analyticAt_const.sub hs
  exact hs
theorem analytic_turn (hy : AnalyticAt ℝ y p) (hr : Region (y p)) (hs : AnalyticAt ℝ s p)
    (ht : s p ∈ Time) : AnalyticAt ℝ (fun x => travelled up (y x) (s x)) p :=
  (hr.analytic (side_time _ ht).1).comp_of_eq (hy.prod (analytic_side up hs)) rfl
theorem analytic_values (hy : AnalyticAt ℝ y p) (hr : Region (y p)) (ha : AnalyticAt ℝ a p)
    (hs : AnalyticAt ℝ s p) (ht : s p ∈ Time) :
    AnalyticAt ℝ (fun x => values E up β (a x) (y x) (s x)) p := by
  have h (e : Bool) : AnalyticAt ℝ (fun x => height (y x) e) p := by
    cases e
    · exact (analyticAt_log (add_pos_of_pos_of_nonneg zero_lt_one hr.sign)).comp_of_eq
        (analyticAt_const.add (analyticAt_fst.comp hy)) rfl
    exact analyticAt_const
  exact AnalyticAt.pi fun i => (analyticAt_pi_iff.mp ha i).mul
    (analyticAt_const.mul ((analytic_turn up hy hr hs ht).sub (h _))).rexp'
theorem analytic_scale (hy : AnalyticAt ℝ y p) (hr : Region (y p)) (ha : AnalyticAt ℝ a p)
    (hs : AnalyticAt ℝ s p) (ht : s p ∈ Time) :
    AnalyticAt ℝ (fun x => scale E up β (a x) (y x) (s x)) p :=
  AnalyticAt.pi fun i => (analyticAt_pi_iff.mp ha i).mul
    (analyticAt_const.mul ((analytic_turn up hy hr hs ht).sub
      (analytic_turn up hy hr analyticAt_const (start_mem _)))).rexp'
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionLocal
section -- module Hilbert16.Interior.LinkActionRoot
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Hilbert16.Interior.Additive
variable {Q : Type} {n : ℕ} (E : Profile n) (up : Bool) (f : KernelArg Q n → ℝ)
public abbrev Ordinary (Q : Type) (n : ℕ) := Q × Amplitudes n × Plane
public abbrev Input (Q : Type) (n : ℕ) := Ordinary Q n × ℝ
public def rateG (up : Bool) (y : Plane) (t : ℝ) := Additive.slope up y.1 / clockRate y (side up t)
public def perturb (g : Amplitudes n → Plane → ℝ → Amplitudes n) (x : Ordinary Q n × Plane) :=
  let y := x.1.2.2
  rateG up y x.2.1 * (f (x.1.1,g x.1.2.1 y x.2.1,x.2.2)-f (x.1.1,0,x.2.2))
public def root (x : Input Q n × Plane) :=
  -x.1.2*x.2.2 + perturb up f (values E up (weights E up)) (x.1.1,x.2)
public def pack (x : Additive.Input Q n) : Input Q n := ((x.1,x.2.1,params x.2.2),length x.2.2)
theorem root_eq (x : Additive.Input Q n) (h : Strict x.2.2) {t : ℝ} (ht : t ∈ Time) (z : ℝ) :
    (Additive.kernel E up).field f (x,logTime x.2.2 up t,z) *
      ((params x.2.2).1/clockRate (params x.2.2) (side up t)/span x.2.2) =
    root E up f (pack x,t,z) := by
  simp only [Residual.field,Additive.kernel,root,perturb,rateG,pack,h.log_point,h.rescaled]
  have hh : atTime x.2.2 (side up t) + delta x.2.2 * lower x.2.2 =
      lower x.2.2 * clockRate (params x.2.2) (side up t) := by unfold atTime clockRate params; ring
  rw [hh]
  have he := (h.region.positive (side_time up ht).1).ne'
  rw [show (params x.2.2).1 = length x.2.2 / lower x.2.2 from rfl]
  cases up <;> simp only [Additive.slope,Bool.false_eq_true,↓reduceIte] <;>
    field_simp [he,h.pos.ne',h.span_pos.ne'] <;> ring
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]
public def pathG (x : Additive.Input Q n × ℝ) (t : ℝ) :=
  solution ((Additive.kernel E up).field f) x (logTime x.1.2.2 up t)
theorem motionG {x : Additive.Input Q n × ℝ} (h : Strict x.1.2.2)
    (hv : x ∈ valid ((Additive.kernel E up).field f)) {t : ℝ} (ht : t ∈ Time) :
    HasDerivAt (pathG E up f x) (root E up f (pack x.1,t,pathG E up f x t)) t :=
  ((((solves hv).2 _ (h.in_log up ht)).1.comp t (h.log_rate up ht))).congr_deriv (root_eq E up f _ h ht _)
theorem limitsG {x : Additive.Input Q n × ℝ} (h : Strict x.1.2.2) (hv : x ∈ valid ((Additive.kernel E up).field f)) :
    pathG E up f x 0 = x.2 ∧ pathG E up f x 1 = endpoint ((Additive.kernel E up).field f) x := by
  simp only [pathG,h.log_zero,h.log_one,endpoint,(solves hv).1,and_self]
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionRoot
section -- module Hilbert16.Interior.LinkActionAnnulus
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Hilbert16.Interior.Additive
variable {Q : Type} {m n : ℕ} (S : Profile m) (E : Profile n) (β : Amplitudes n)
    (f : KernelArg (Q × Amplitudes m) n → ℝ)
public def rateH (y : Plane) (t : ℝ) := stretch y t / clockRate y t
public def layers (x : Input (Q × Amplitudes m) n × Plane) :=
  let y := x.1.1.2.2
  let a := values S true (weights S true) x.1.1.1.2 y x.2.1
  let b := values E true β ((four E).val x.1.1.2.1 x.1.2 x.2.1) y x.2.1
  x.1.2 * rateH y x.2.1 * (f ((x.1.1.1.1,a),b,x.2.2)-f ((x.1.1.1.1,a),0,x.2.2))
theorem layers_eq (x : Annulus.Arg Q m n) (h : Strict x.2.2) {t : ℝ} (ht : t ∈ Time) (z : ℝ) :
    (Annulus.kernel S E β).field f (x,lineTime x.2.2 t,z) *
      (length x.2.2 * rateH (params x.2.2) t / width x.2.2) =
    layers S E β f (pack x,t,z) := by
  simp only [Residual.field,Annulus.kernel,layers,pack,h.line_point,h.slow_eq _ _ ht.1,h.quick_eq _ _ _ ht.1,
    zero_mul,sub_zero]
  field_simp [h.width_pos.ne']
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]
public def pathH (x : Annulus.Arg Q m n × ℝ) (t : ℝ) :=
  solution ((Annulus.kernel S E β).field f) x (lineTime x.1.2.2 t)
theorem motionH {x : Annulus.Arg Q m n × ℝ} (h : Strict x.1.2.2)
    (hv : x ∈ valid ((Annulus.kernel S E β).field f)) {t : ℝ} (ht : t ∈ Time) :
    HasDerivAt (pathH S E β f x) (layers S E β f (pack x.1,t,pathH S E β f x t)) t :=
  ((((solves hv).2 _ (h.in_line ht)).1.comp t (h.line_rate ht))).congr_deriv (layers_eq S E β f _ h ht _)
theorem limitsH {x : Annulus.Arg Q m n × ℝ} (h : Strict x.1.2.2) (hv : x ∈ valid ((Annulus.kernel S E β).field f)) :
    pathH S E β f x 0 = x.2 ∧ pathH S E β f x 1 = endpoint ((Annulus.kernel S E β).field f) x := by
  simp only [pathH,h.line_zero,h.line_one,endpoint,(solves hv).1,and_self]
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionAnnulus
section -- module Hilbert16.Interior.LinkActionRate
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Hilbert16.Interior.Additive
variable {y : Plane} (h : Region y) {u d t : ℝ}
namespace Region
include h
theorem restrictG (up : Bool) (hu : u ∈ Time) (hd : 0 ≤ d) (hv : u+d ∈ Time) (ht : t ∈ Time) :
    rateG up (cut y (base up u d) d) t = d * rateG up y (u+d*t) := by
  have he := (Real.exp_ne_zero (turn y (base up u d)))
  change stretch y _ ≠ 0 at he
  rw [rateG,h.rate_cut (base_pos _ hu hv) hd (side_time _ ht).1,rateG,base_side]
  have hh (a b c : ℝ) (h : b ≠ 0) : (a/b)/(c/b) = a/c := by
    by_cases hc : c = 0
    · simp [hc]
    field_simp
  cases up <;> simp only [Additive.slope,cut,Bool.false_eq_true,↓reduceIte,← neg_div,
    hh _ _ _ he] <;> ring
theorem restrictH (hu : 0 ≤ u) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    rateH (cut y u d) t = rateH y (u+d*t) := by
  rw [rateH,h.stretch_cut hu hd ht,h.rate_cut hu hd ht,rateH]
  have h₀ := (h.positive (add_nonneg hu (mul_nonneg hd ht))).ne'
  have h₁ : stretch y u ≠ 0 := Real.exp_ne_zero _
  field_simp
end Region
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {p : X} {s : X → ℝ} {v : X → Plane}
theorem analyticG (up : Bool) (hy : AnalyticAt ℝ v p) (hr : Region (v p)) (hs : AnalyticAt ℝ s p)
    (ht : s p ∈ Time) : AnalyticAt ℝ (fun x => rateG up (v x) (s x)) p := by
  have ha : AnalyticAt ℝ (fun x => Additive.slope up (v x).1) p := by
    cases up
    · exact (analyticAt_fst.comp hy).neg
    exact analyticAt_fst.comp hy
  exact ha.div ((analytic_turn up hy hr hs ht).rexp'.add (analyticAt_snd.comp hy)) (hr.positive (side_time _ ht).1).ne'
theorem analyticH (hy : AnalyticAt ℝ v p) (hr : Region (v p)) (hs : AnalyticAt ℝ s p)
    (ht : s p ∈ Time) : AnalyticAt ℝ (fun x => rateH (v x) (s x)) p := by
  have ha := (analytic_turn true hy hr hs ht).rexp'
  exact ha.div (ha.add (analyticAt_snd.comp hy)) (hr.positive ht.1).ne'
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionRate
section -- module Hilbert16.Interior.LinkActionAnalytic
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q X : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n : ℕ} {f : KernelArg Q n → ℝ} {x : X} {v : X → Q} {w : X → Amplitudes n} {j : X → ℝ}
theorem difference (hv : AnalyticAt ℝ v x) (hw : AnalyticAt ℝ w x) (hz : AnalyticAt ℝ j x)
    (ha : AnalyticAt ℝ f (v x,w x,j x)) (hb : AnalyticAt ℝ f (v x,0,j x)) :
    AnalyticAt ℝ (fun t => f (v t,w t,j t)-f (v t,0,j t)) x :=
  (ha.comp_of_eq (hv.prod (hw.prod hz)) rfl).sub (hb.comp_of_eq (hv.prod (analyticAt_const.prod hz)) rfl)
variable (E : Profile n) (up : Bool) (S : Profile m) (β : Amplitudes n)
  {F : KernelArg (Q × Amplitudes m) n → ℝ} {q : Q} {a : Amplitudes n} {b : Amplitudes m}
  {y : Plane} {L t z : ℝ}
theorem analytic_root (hy : Region y) (ht : t ∈ Time) (ha : AnalyticAt ℝ f (q,values E up (weights E up) a y t,z))
    (hb : AnalyticAt ℝ f (q,0,z)) : AnalyticAt ℝ (root E up f) (((q,a,y),L),t,z) := by
  let x : Input Q n × Plane := (((q,a,y),L),t,z)
  have hv : AnalyticAt ℝ (fun w : Input Q n × Plane => w.1.1) x := analyticAt_fst.comp analyticAt_fst
  have hs : AnalyticAt ℝ (fun w : Input Q n × Plane => w.2.1) x := analyticAt_fst.comp analyticAt_snd
  have hu := analyticAt_snd.comp (analyticAt_snd.comp hv)
  have hw := analytic_values E up (weights E up) hu hy (analyticAt_fst.comp (analyticAt_snd.comp hv)) hs ht
  exact ((analyticAt_snd.comp analyticAt_fst).neg.mul (analyticAt_snd.comp analyticAt_snd)).add
    ((analyticG up hu hy hs ht).mul (difference (analyticAt_fst.comp hv) hw (analyticAt_snd.comp analyticAt_snd) ha hb))
theorem analytic_layers (hy : Region y) (ht : t ∈ Time)
    (ha : AnalyticAt ℝ F ((q,values S true (weights S true) b y t),values E true β ((four E).val a L t) y t,z))
    (hb : AnalyticAt ℝ F ((q,values S true (weights S true) b y t),0,z)) :
    AnalyticAt ℝ (layers S E β F) ((((q,b),a,y),L),t,z) := by
  let P := Input (Q × Amplitudes m) n × Plane
  let x : P := ((((q,b),a,y),L),t,z)
  have hv : AnalyticAt ℝ (fun w : P => w.1.1) x := analyticAt_fst.comp analyticAt_fst
  have hl : AnalyticAt ℝ (fun w : P => w.1.2) x := analyticAt_snd.comp analyticAt_fst
  have hs : AnalyticAt ℝ (fun w : P => w.2.1) x := analyticAt_fst.comp analyticAt_snd
  have hu := analyticAt_snd.comp (analyticAt_snd.comp hv)
  have hj := analyticAt_fst.comp hv
  have hq := (analyticAt_fst.comp hj).prod (analytic_values S true (weights S true) hu hy (analyticAt_snd.comp hj) hs ht)
  have hw := analytic_values E true β hu hy ((four E).analytic_val (analyticAt_fst.comp (analyticAt_snd.comp hv)) hl hs) hs ht
  exact (hl.mul (analyticH hu hy hs ht)).mul (difference hq hw (analyticAt_snd.comp analyticAt_snd) ha hb)
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionAnalytic
section -- module Hilbert16.Interior.LinkActionPath
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m n : ℕ}
public abbrev Point (Q : Type) (n : ℕ) := Additive.Input Q n × ℝ
public abbrev Target (Q : Type) (n : ℕ) := Input Q n × ℝ
public def target (x : Point Q n) : Target Q n := (pack x.1,x.2)
public def Y (x : Point Q n) := params x.1.2.2
public structure Path (F : Additive.Input Q n × Plane → ℝ) (H : Input Q n × Plane → ℝ)
    (v : Point Q n → ℝ → ℝ) (r : ℝ) (x : Point Q n) : Prop where
  strict : Strict x.1.2.2
  valid : x ∈ Interior.valid F
  bound : ∀ t ∈ Time, |v x t| ≤ r
  normalized : Solves H (target x) (v x)
  finish : v x 1 = endpoint F x
theorem Path.same {F : Additive.Input Q n × Plane → ℝ} {H : Input Q n × Plane → ℝ}
    {v : Point Q n → ℝ → ℝ} {r : ℝ} {x : Point Q n} (h : Path F H v r x) :
    endpoint H (target x) = endpoint F x := h.normalized.endpoint.trans h.finish
variable (E : Profile n) (up : Bool) {K : Set Q} {f : KernelArg Q n → ℝ} {r : ℝ}
public structure GoodG (f : KernelArg Q n → ℝ) (r : ℝ) (x : Point Q n) : Prop where
  path : Path ((Additive.kernel E up).field f) (root E up f) (pathG E up f) r x
  slow : ∀ t ∈ Time, ‖values E up (weights E up) x.1.2.1 (Y x) t‖ ≤ r
theorem goodG [CompleteSpace Q] (G : Envelope f K r r E) {x : Point Q n}
    (h : Strict x.1.2.2) (hk : x.1.1 ∈ K) (ha : ‖x.1.2.1‖ ≤ Additive.cap E G.cap) (hz : |x.2| ≤ G.cap) :
    GoodG E up f r x := by
  obtain ⟨hv,hb,_⟩ := Additive.solve E up G h.toCorner hk ha hz
  have ht t (ht : t ∈ Time) : ‖values E up (weights E up) x.1.2.1 (Y x) t‖ ≤ r := by
    rw [Y,← h.rescaled]
    refine (E.norm_val_le _ h.span_pos.le (h.in_log up ht)).trans (?_ : _ ≤ r)
    exact ((pi_norm_le_iff_of_nonneg G.pos.le).mpr (Additive.rescale_bound E up h.toCorner ha)).trans G.small
  have hs t (ht : t ∈ Time) := (hb _ (h.in_log up ht)).le
  obtain ⟨h₀,h₁⟩ := limitsG E up f h hv
  refine ⟨⟨h,hv,hs,⟨h₀,fun t he => ⟨motionG E up f h hv he,?_⟩⟩,h₁⟩,ht⟩
  have hg a (ha : ‖a‖ ≤ r) := G.analytic (x.1.1,a,pathG E up f x t)
    ⟨hk,mem_closedBall_zero_iff.mpr ha,abs_le.mp (hs _ he)⟩
  exact analytic_root E up h.region he (hg _ (ht _ he)) (hg 0 (by simpa using G.radius.le))
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionPath
section -- module Hilbert16.Interior.LinkActionOrbit
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Hilbert16.Interior.Additive
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m n : ℕ}
    (S : Profile m) (E : Profile n) (β : Amplitudes n)
    {K : Set Q} {f : KernelArg (Q × Amplitudes m) n → ℝ} {r : ℝ}
public abbrev Wide (Q : Type) (m n : ℕ) := Point (Q × Amplitudes m) n
public def slowH (x : Wide Q m n) := values S true (weights S true) x.1.1.2 (Y x)
public def fastH (x : Wide Q m n) (t : ℝ) := values E true β ((four E).val x.1.2.1 (length x.1.2.2) t) (Y x) t
public structure GoodH (f : KernelArg (Q × Amplitudes m) n → ℝ) (r : ℝ) (x : Wide Q m n) : Prop where
  path : Path ((Annulus.kernel S E β).field f) (layers S E β f) (pathH S E β f) r x
  slow : ∀ t ∈ Time, ‖slowH S x t‖ ≤ r
  fast : ∀ t ∈ Time, ‖fastH E β x t‖ ≤ r
theorem goodH [CompleteSpace Q] (G : Envelope f (Annulus.range K r) r r E) {x : Wide Q m n}
    (hl : lower x.1.2.2 < corrected x.1.2.2) (ha : Annulus.At S E β G x.1) (hz : |x.2| ≤ G.cap) :
    GoodH S E β f r x := by
  have h : Strict x.1.2.2 := ⟨ha.corner,hl⟩
  obtain ⟨hv,hb,_⟩ := ha.solve hz
  have hs t (ht : t ∈ Time) : ‖slowH S x t‖ ≤ r := by
    rw [slowH,Y,← h.slow_eq S _ ht.1]
    exact h.toCorner.powers_bound S (h.in_lift ht) ha.slow
  have hf t (ht : t ∈ Time) : ‖fastH E β x t‖ ≤ r := by
    rw [fastH,Y,← h.quick_eq E β _ ht.1,← h.line_point t]
    exact (G.controls (h.toCorner.quick_bound E β (h.in_line ht) ha.fast ha.slope)).trans
      (G.size_bound h.width_pos.le (h.in_line ht))
  have hh t (ht : t ∈ Time) := (hb _ (h.in_line ht)).le
  obtain ⟨h₀,h₁⟩ := limitsH S E β f h hv
  refine ⟨⟨h,hv,hh,⟨h₀,fun t ht => ⟨motionH S E β f h hv ht,?_⟩⟩,h₁⟩,hs,hf⟩
  have hg a (ha' : ‖a‖ ≤ r) := G.analytic ((x.1.1.1,slowH S x t),a,pathH S E β f x t)
    ⟨⟨ha.inside,mem_closedBall_zero_iff.mpr (hs _ ht)⟩,mem_closedBall_zero_iff.mpr ha',abs_le.mp (hh _ ht)⟩
  exact analytic_layers E S β h.region ht (hg _ (hf _ ht)) (hg 0 (by simpa using G.radius.le))
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionOrbit
section -- module Hilbert16.Interior.LinkActionFlat
noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m n : ℕ} {δ L : ℝ}
theorem flat_region (hδ : |δ| < 1/2) : Region (0,δ) := ⟨le_rfl,hδ⟩
theorem flat_turn (hδ : |δ| < 1/2) (t : ℝ) : turn (0,δ) t = 0 :=
  Additive.agrees (flat_region hδ).allowed Additive.zero_mem (by simp [Additive.advance])
theorem flat_values (E : Profile n) (up : Bool) (β a : Amplitudes n) (hδ : |δ| < 1/2) (t : ℝ) :
    values E up β a (0,δ) t = a := by ext; simp [values,power,flat_turn hδ,height]
variable {E : Profile n} {S : Profile m} {β : Amplitudes n} {up : Bool}
    {f : KernelArg Q n → ℝ} {K : Set Q} {p : Q} {r : ℝ} {a : Amplitudes n} {z : ℝ}
theorem flatG (G : Envelope f K r r E) (hδ : |δ| < 1/2) (hL : 0 ≤ L)
    (hp : p ∈ K) (ha : ‖a‖ ≤ r) (hz : |z| ≤ r) : ((((p,a,(0,δ)),L),z) : Target Q n) ∈ valid (root E up f) := by
  let s := fun t => z*Real.exp (-L*t)
  refine ⟨s,by simp [s],fun t ht => ?_⟩
  have he : |s t| ≤ r := by
    rw [show |s t| = |z| *Real.exp (-L*t) by rw [abs_mul,abs_of_pos (Real.exp_pos _)]]
    exact (mul_le_of_le_one_right (abs_nonneg z) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) ht.1))).trans hz
  have hu b (hb : ‖b‖ ≤ r) := G.analytic (p,b,s t) ⟨hp,mem_closedBall_zero_iff.mpr hb,abs_le.mp he⟩
  refine ⟨?_,analytic_root E up (flat_region hδ) ht (by rw [flat_values _ _ _ _ hδ]; exact hu _ ha)
    (hu _ (by simpa using G.radius.le))⟩
  refine (((hasDerivAt_id' t).const_mul (-L)).exp.const_mul z).congr_deriv ?_
  simp only [root,perturb,rateG,Additive.slope,neg_zero,ite_self,zero_div,zero_mul,add_zero,s]
  ring
theorem flatH {F : KernelArg (Q × Amplitudes m) n → ℝ} (G : Envelope F (Additive.Annulus.range K r) r r E)
    {b : Amplitudes m} (hδ : |δ| < 1/2) (hL : 0 ≤ L)
    (hp : p ∈ K) (hb : ‖b‖ ≤ r) (ha : ‖a‖ ≤ G.cap) (hz : |z| ≤ G.cap) :
    (((((p,b),a,(0,δ)),L),z) : Target (Q × Amplitudes m) n) ∈ valid (layers S E β F) := by
  have hi : (p,b) ∈ Additive.Annulus.range K r := ⟨hp,mem_closedBall_zero_iff.mpr hb⟩
  have h₂ : 0 ≤ 2*L := mul_nonneg zero_le_two hL
  have hl (t : ℝ) (ht : t ∈ Time) : ‖(four E).val a L t‖ ≤ G.size (2*L) t := by
    refine G.controls fun i => ?_
    have hs := (side_time (E.endAt i) ht).1
    have he : Interior.layer (E.endAt i) (4*E.r i) L t ≤ Interior.layer (E.endAt i) (E.r i) (2*L) t := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hs)
      linarith [mul_nonneg (E.positive i).le hL]
    rw [Profile.val,abs_mul,abs_of_pos (layer_positive ..)]
    exact mul_le_mul ((norm_le_pi_norm a i).trans ha) he (layer_positive ..).le G.pos.le
  have hk (t : ℝ) : |L*rateH (0,δ) t| ≤ 2*L := by
    have hh : 0 < 1+δ := by linarith [(abs_lt.mp hδ).1]
    have hc : 1/(1+δ) ≤ 2 := (div_le_iff₀ hh).mpr (by linarith [(abs_lt.mp hδ).1])
    simp only [rateH,clockRate,stretch,flat_turn hδ,Real.exp_zero,abs_mul,abs_of_nonneg hL,
      abs_of_pos (one_div_pos.mpr hh)]
    linarith [mul_le_mul_of_nonneg_left hc hL]
  refine (G.solve h₂ hz (fun u hu => ?_) (fun t ht v hv => ?_)).1
  · have he : ‖(four E).val a L u.1‖ ≤ r := (hl _ hu.1).trans (G.size_bound h₂ hu.1)
    have hg c (hc : ‖c‖ ≤ r) := G.analytic ((p,b),c,u.2) ⟨hi,mem_closedBall_zero_iff.mpr hc,hu.2⟩
    refine analytic_layers E S β (flat_region hδ) hu.1 ?_ ?_
    · simp only [flat_values _ _ _ _ hδ]; exact hg _ he
    simp only [flat_values _ _ _ _ hδ]; exact hg 0 (by simpa using G.radius.le)
  refine ⟨_,hi,_,hl t ht,0,le_rfl,?_⟩
  simp only [layers,flat_values _ _ _ _ hδ,zero_mul,add_zero]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hk t) (abs_nonneg _)
end Hilbert16.Interior.Links.Action
end
end -- module Hilbert16.Interior.LinkActionFlat
section -- module Hilbert16.Transfer.Charts.RealForm
noncomputable section
namespace Hilbert16.Transfer
open Flags Filter Set Topology
variable {X X' Y Y' : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedSpace ℂ Y'] [IsScalarTower ℝ ℂ Y']
public structure RealForm (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] where
  toC : X →L[ℝ] Y
  re : Y →L[ℝ] X
  left : ∀ x, re (toC x)=x
  other : ∀ x, re (Complex.I • toC x)=0
  split : ∀ y, ∃ x, y=toC (re y)+Complex.I • toC x
namespace RealForm
variable (D : RealForm X Y)
public def scalar : RealForm ℝ ℂ :=
  ⟨Complex.ofRealCLM,Complex.reCLM,fun _ => rfl,by simp,fun z => ⟨z.im,by apply Complex.ext <;> simp⟩⟩
public def prod (E : RealForm X' Y') : RealForm (X × X') (Y × Y') where
  toC := D.toC.prodMap E.toC
  re := D.re.prodMap E.re
  left x := Prod.ext (D.left x.1) (E.left x.2)
  other x := Prod.ext (D.other x.1) (E.other x.2)
  split y := by
    obtain ⟨x,hx⟩ := D.split y.1
    obtain ⟨x',hx'⟩ := E.split y.2
    exact ⟨(x,x'),Prod.ext hx hx'⟩
public def pi (I : Type) [Fintype I] : RealForm (I → X) (I → Y) where
  toC := ContinuousLinearMap.pi fun i => D.toC.comp (ContinuousLinearMap.proj i)
  re := ContinuousLinearMap.pi fun i => D.re.comp (ContinuousLinearMap.proj i)
  left x := funext fun i => D.left (x i)
  other x := funext fun i => D.other (x i)
  split y := by
    choose x hx using fun i => D.split (y i)
    exact ⟨x,funext hx⟩
public def pull (a : X' ≃L[ℝ] X) : RealForm X' Y where
  toC := D.toC.comp a.toContinuousLinearMap
  re := a.symm.toContinuousLinearMap.comp D.re
  left x := by simp [D.left]
  other x := by simp [D.other]
  split y := by
    obtain ⟨x,hx⟩ := D.split y
    exact ⟨a.symm x,by simpa using hx⟩
public def extend (g : X →L[ℝ] ℝ) : Y →L[ℂ] ℂ := StrongDual.extendRCLike (g.comp D.re)
lemma extend_eq (g : X →L[ℝ] ℝ) (x : X) : D.extend g (D.toC x)=g x := by
  change (g (D.re (D.toC x)):ℂ) - Complex.I * g (D.re (Complex.I • D.toC x))=_
  simp [D.left,D.other]
variable [FiniteDimensional ℝ X]
public def basis (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    X ≃L[ℝ] (Fin (Module.finrank ℝ X) → ℝ) := (Module.finBasis ℝ X).equivFun.toContinuousLinearEquiv
public def canonical (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :=
  (scalar.pi _).pull (basis X)
theorem exists_local {F : X → ℝ} {x : X} (hf : AnalyticAt ℝ F x) :
    ∃ G : Y → ℂ, AnalyticAt ℂ G (D.toC x) ∧ ∀ᶠ y in 𝓝 x, G (D.toC y) = F y := by
  let a := basis X
  let A : Y →L[ℂ] (Fin (Module.finrank ℝ X) → ℂ) :=
    ContinuousLinearMap.pi fun i => D.extend ((ContinuousLinearMap.proj i).comp a.toContinuousLinearMap)
  have he (x) : A (D.toC x)=Complexify.lift (a x) := funext fun _ => D.extend_eq _ _
  obtain ⟨G,hG,hh⟩ := Complexify.exists_local (hf.comp_of_eq (a.symm.analyticAt (a x)) (a.symm_apply_apply x))
  refine ⟨G ∘ A,hG.comp_of_eq (A.analyticAt _) (he x),?_⟩
  filter_upwards [a.continuous.continuousAt.eventually hh] with y hy
  simpa [he] using hy
end RealForm
end Hilbert16.Transfer
end
end -- module Hilbert16.Transfer.Charts.RealForm
section -- module Hilbert16.Transfer.Charts.Identity
noncomputable section
namespace Hilbert16.Transfer
open Flags Filter Set Topology
variable {X X' Y Y' : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedSpace ℂ Y'] [IsScalarTower ℝ ℂ Y']
namespace RealForm
variable (D : RealForm X Y)
lemma reals : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  simpa using hx
public def tube (U : Set Y) := U ∩ (D.toC ∘ D.re) ⁻¹' U
lemma open_tube {U : Set Y} (ho : IsOpen U) : IsOpen (D.tube U) :=
  ho.inter (ho.preimage (D.toC.continuous.comp D.re.continuous))
@[simp] lemma toC_mem {U : Set Y} {x : X} : D.toC x ∈ D.tube U ↔ D.toC x ∈ U := by simp [tube,D.left]
theorem identity {F G : Y → ℂ} {U : Set Y} (ho : IsOpen U) (hv : Convex ℝ U)
    (hf : AnalyticOnNhd ℂ F U) (hg : AnalyticOnNhd ℂ G U)
    (he : ∀ x, D.toC x ∈ U → F (D.toC x)=G (D.toC x)) : EqOn F G (D.tube U) := by
  intro y hy
  obtain ⟨v,hv'⟩ := D.split y
  let a := D.toC (D.re y)
  let b := D.toC v
  let f : ℂ → Y := fun z => a + z • b
  have hi : f Complex.I = y := hv'.symm
  let O := f ⁻¹' U
  have ha (z) : AnalyticAt ℂ f z := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h₀ : (0:ℂ) ∈ O := by simpa [O,f,a] using hy.2
  have hc : Convex ℝ O := by
    intro u hu w hw s t hs ht hst
    change a+(s • u+t • w) • b ∈ U
    have he : a+(s • u+t • w) • b = s • f u + t • f w := by
      simp only [f,add_smul,smul_add,smul_assoc]
      rw [add_add_add_comm,← add_smul,hst,one_smul]
    rw [he]
    exact hv hu hw hs ht hst
  have hu : ∃ᶠ z in 𝓝[≠] (0:ℂ), F (f z) = G (f z) := by
    have hp : ∀ᶠ z : ℝ in 𝓝[≠] 0, F (f z) = G (f z) := by
      have hb := (ha 0).continuousAt.eventually (ho.eventually_mem h₀)
      filter_upwards [reals.eventually (hb.filter_mono nhdsWithin_le_nhds)] with z hz
      have he' : f z = D.toC (D.re y + z • v) := by
        rw [map_add,map_smul]
        exact congrArg (a+·) (IsScalarTower.algebraMap_smul ℂ z b)
      rw [he'] at hz ⊢
      exact he _ hz
    exact fun hn => hp.frequently (reals.eventually hn)
  have hh := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (U := O)
    (fun z hz => (hf _ hz).comp (ha z)) (fun z hz => (hg _ hz).comp (ha z))
    hc.isPreconnected h₀ hu (show Complex.I ∈ O by simpa [O,hi] using hy.1)
  simpa only [Function.comp_apply,hi] using hh
end RealForm
end Hilbert16.Transfer
end
end -- module Hilbert16.Transfer.Charts.Identity
section -- module Hilbert16.Transfer.Charts.Extension
noncomputable section
namespace Hilbert16.Transfer
open Flags Filter Set Topology
variable {X X' Y Y' : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedSpace ℂ Y'] [IsScalarTower ℝ ℂ Y']
namespace RealForm
variable (D : RealForm X Y)
open Metric
theorem unique {f g : Y → ℂ} {x : X} (hf : AnalyticAt ℂ f (D.toC x)) (hg : AnalyticAt ℂ g (D.toC x))
    (he : ∀ᶠ u in 𝓝 x, f (D.toC u)=g (D.toC u)) : f =ᶠ[𝓝 (D.toC x)] g := by
  have ht := D.re.continuous.tendsto (D.toC x)
  rw [D.left] at ht
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and (ht.eventually he)))
  let U := ball (D.toC x) r
  have hc : EqOn f g (D.tube U) := D.identity isOpen_ball (convex_ball _ _)
    (fun _ h' => (h h').1) (fun _ h' => (h h').2.1) (fun _ h' => by simpa [D.left] using (h h').2.2)
  exact ((D.open_tube isOpen_ball).eventually_mem (D.toC_mem.mpr (mem_ball_self hr))).mono fun _ hu => hc hu
public structure Chart (F : X → ℝ) where
  U : Set Y
  G : Y → ℂ
  openU : IsOpen U
  convexU : Convex ℝ U
  hol : AnalyticOnNhd ℂ G U
  same : ∀ x, D.toC x ∈ U → G (D.toC x) = F x
variable {F : X → ℝ} {x : X}
lemma chart [FiniteDimensional ℝ X] (hf : AnalyticAt ℝ F x) : ∃ H : D.Chart F, D.toC x ∈ H.U := by
  obtain ⟨G,hg,he⟩ := D.exists_local hf
  have ht := D.re.continuous.tendsto (D.toC x)
  rw [D.left] at ht
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hg.eventually_analyticAt.and (ht.eventually he))
  exact ⟨⟨ball (D.toC x) r,G,isOpen_ball,convex_ball _ _,fun _ h' => (h h').1,
    fun _ h' => by simpa [D.left] using (h h').2⟩,mem_ball_self hr⟩
lemma overlap (H G : D.Chart F) {y : Y} (hh : y ∈ D.tube H.U) (hg : y ∈ D.tube G.U) : H.G y = G.G y :=
  D.identity (H.openU.inter G.openU) (H.convexU.inter G.convexU) (H.hol.mono inter_subset_left)
    (G.hol.mono inter_subset_right) (fun x h => (H.same x h.1).trans (G.same _ h.2).symm)
    ⟨⟨hh.1,hg.1⟩,hh.2,hg.2⟩
open scoped Classical in
public def extension (F : X → ℝ) (y : Y) := if h : ∃ H : D.Chart F, y ∈ D.tube H.U then h.choose.G y else 0
lemma on_chart (H : D.Chart F) {y : Y} (hy : y ∈ D.tube H.U) : D.extension F y=H.G y := by
  have he : ∃ H : D.Chart F, y ∈ D.tube H.U := ⟨H,hy⟩
  rw [extension,dif_pos he]
  exact D.overlap he.choose H he.choose_spec hy
theorem extended [FiniteDimensional ℝ X] (hf : AnalyticAt ℝ F x) :
    AnalyticAt ℂ (D.extension F) (D.toC x) ∧ D.extension F (D.toC x)=F x := by
  obtain ⟨H,hH⟩ := D.chart hf
  have ht := D.toC_mem.mpr hH
  have he : D.extension F =ᶠ[𝓝 (D.toC x)] H.G :=
    ((D.open_tube H.openU).eventually_mem ht).mono fun _ hx => D.on_chart H hx
  exact ⟨(H.hol _ hH).congr he.symm,he.self_of_nhds.trans (H.same x hH)⟩
end RealForm
end Hilbert16.Transfer
end
end -- module Hilbert16.Transfer.Charts.Extension
section -- module Hilbert16.Transfer.Layer.Fixed
noncomputable section
namespace Hilbert16.Transfer.AnalyticSeries
open Set Filter Topology Metric
open scoped NNReal ENNReal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
variable {S : Set E} {R : ℝ} {A : (E → ℂ) → (E → ℂ)} {f g : E → ℂ} {M : ℝ}
public structure Bounded (S : Set E) (R : ℝ) (f : E → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ f S
  norm : ∀ x ∈ S, ‖f x‖ ≤ R
lemma Bounded.sub (h : Bounded S R f) (k : Bounded S M g) : Bounded S (R+M) (f-g) :=
  ⟨fun _ hx => (h.hol _ hx).sub (k.hol _ hx),
   fun x hx => (norm_sub_le _ _).trans (add_le_add (h.norm x hx) (k.norm x hx))⟩
lemma Bounded.zero (hR : 0 ≤ R) : Bounded S R 0 :=
  ⟨fun _ _ => analyticAt_const,fun _ _ => by simpa using hR⟩
public structure Contract (A : (E → ℂ) → (E → ℂ)) (S : Set E) (R : ℝ) : Prop where
  openS : IsOpen S
  nonneg : 0 ≤ R
  maps : ∀ {f}, Bounded S R f → Bounded S R (A f)
  lip : ∀ {f g M}, Bounded S R f → Bounded S R g → 0 ≤ M → Bounded S M (f-g) →
    Bounded S (M/2) (A f-A g)
public def iterate (A : (E → ℂ) → (E → ℂ)) : ℕ → E → ℂ
  | 0 => 0
  | n+1 => A (iterate A n)
public def delta (A : (E → ℂ) → (E → ℂ)) (n : ℕ) := iterate A (n+1)-iterate A n
public def solution (A : (E → ℂ) → (E → ℂ)) (x : E) := ∑' n, delta A n x
namespace Contract
variable (h : Contract A S R)
include h
lemma bound (n) : Bounded S R (iterate A n) := by
  induction n with
  | zero => exact Bounded.zero h.nonneg
  | succ n ih => exact h.maps ih
lemma diff (n) : Bounded S (R*(1/2:ℝ)^n) (delta A n) := by
  induction n with
  | zero => simpa [delta,iterate] using h.bound 1
  | succ n ih =>
    rw [show R*(1/2:ℝ)^(n+1)=R*(1/2:ℝ)^n/2 by rw [pow_succ]; ring]
    exact h.lip (h.bound (n+1)) (h.bound n) (mul_nonneg h.nonneg (by positivity)) ih
lemma sums {x} (hx : x ∈ S) : HasSum (fun n => delta A n x) (solution A x) :=
  (((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left R).of_norm_bounded
    (fun n => (h.diff n).norm x hx)).hasSum
omit h [NormedAddCommGroup E] [NormedSpace ℂ E] in
lemma telescopes (x : E) (n : ℕ) : ∑ i ∈ Finset.range n, delta A i x = iterate A n x := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => rw [Finset.sum_range_succ,ih,delta,Pi.sub_apply,add_sub_cancel]
lemma limit {x} (hx : x ∈ S) : Tendsto (fun n => iterate A n x) atTop (𝓝 (solution A x)) := by
  simpa only [telescopes] using (h.sums hx).tendsto_sum_nat
theorem good : Bounded S R (solution A) :=
  ⟨on_open h.openS ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left R)
    (fun n => (h.diff n).hol) (fun n => (h.diff n).norm),
   fun _ hx => le_of_tendsto (h.limit hx).norm (.of_forall fun n => (h.bound n).norm _ hx)⟩
lemma tail (n : ℕ) : Bounded S (2*R*(1/2:ℝ)^n) (solution A - iterate A n) := by
  refine ⟨(h.good.sub (h.bound n)).hol,fun x hx => ?_⟩
  have ht := (hasSum_nat_add_iff' n).mpr (h.sums hx)
  rw [telescopes] at ht
  have hr : HasSum (fun k : ℕ => (1/2:ℝ)^k) 2 := by
    have h0 := hasSum_geometric_of_norm_lt_one (ξ := (1/2:ℝ)) (by norm_num)
    rwa [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h0
  exact (ht.norm_le_of_bounded (hr.mul_right (R*(1/2:ℝ)^n))
    (fun k => ((h.diff (k+n)).norm x hx).trans_eq (by rw [pow_add]; ring))).trans_eq (by ring)
theorem fixed : EqOn (A (solution A)) (solution A) S := by
  intro x hx
  have hr := h.nonneg
  have hi (n : ℕ) : ‖A (solution A) x-iterate A (n+1) x‖ ≤ (2*R*(1/2:ℝ)^n)/2 :=
    (h.lip h.good (h.bound n) (by positivity) (h.tail n)).norm x hx
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (2*R)
  have hq := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub ((h.limit hx).comp (tendsto_add_atTop_nat 1))).norm
    (hp.div_const 2) (.of_forall hi)
  simpa [sub_eq_zero] using hq
end Contract
end Hilbert16.Transfer.AnalyticSeries
end
end -- module Hilbert16.Transfer.Layer.Fixed
section -- module Hilbert16.Transfer.Slow.Law
noncomputable section
namespace Hilbert16.Transfer.Slow
open Set Filter Topology Metric ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
public structure Uniform (p : P) (b R : ℝ) (U : Phase P → ℂ) : Prop where
  hol : ∀ {s z}, s ∈ tube b → ‖z‖ < 2 → AnalyticAt ℂ U ((p,s),z)
  bound : ∀ {s z}, s ∈ tube b → ‖z‖ < 2 → ‖U ((p,s),z)‖ ≤ R
public structure Normal (p : P) (b r : ℝ) (U : Phase P → ℂ) : Prop extends Uniform p b r U where
  slope0 : ∀ {s}, s ∈ tube b → slope U ((p,s),0) = 0
public structure Law (P : Type) where
  initial : P → ℂ
  step : P → ℂ
  field : Phase P → ℂ
  radius : ℝ
  size : ℝ
  width : ℝ
  small : ℝ
  wpos : 0 < width
  wle : width ≤ 1
  spos : 0 < small
  radius_le : small + 4*small*Real.exp (2*size) ≤ radius
  mpos : 0 ≤ size
namespace Law
variable {L : Law P} {p : P} {b : ℝ} {s z : ℂ} {U V : Phase P → ℂ}
public structure Valid (L : Law P) (p : P) : Prop where
  hol : ∀ {s z}, s ∈ tube L.width → ‖z‖ ≤ L.radius → AnalyticAt ℂ L.field ((p,s),z)
  hstep : AnalyticAt ℂ L.step p
  hinitial : AnalyticAt ℂ L.initial p
  initial_le : ‖L.initial p‖ ≤ L.small
  bound : ∀ {s z}, s ∈ tube L.width → ‖z‖ ≤ L.radius → ‖L.field ((p,s),z)‖ ≤ L.size
  deriv_bound : ∀ {s z}, s ∈ tube L.width → ‖z‖ ≤ L.radius → ‖slope L.field ((p,s),z)‖ ≤ L.size
  lip : ∀ {s v w}, s ∈ tube L.width → ‖v‖ ≤ L.radius → ‖w‖ ≤ L.radius →
    ‖L.field ((p,s),v)-L.field ((p,s),w)‖ ≤ L.size*‖v-w‖
  deriv_lip : ∀ {s v w}, s ∈ tube L.width → ‖v‖ ≤ L.radius → ‖w‖ ≤ L.radius →
    ‖slope L.field ((p,s),v)-slope L.field ((p,s),w)‖ ≤ L.size*‖v-w‖
omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma small_le (L : Law P) : L.small ≤ L.radius :=
  (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) L.spos.le) (Real.exp_pos _).le)).trans L.radius_le
public def coeff (L : Law P) (U : Phase P → ℂ) (w : P × ℂ) := slope L.field (w,U (w,0))
public def amplitude (L : Law P) (U : Phase P → ℂ) (w : P × ℂ) :=
  (L.initial w.1-U ((w.1,0),1)) * Complex.exp (line (L.coeff U) w)
public def lift (L : Law P) (U : Phase P → ℂ) (w : Phase P) := U w + w.2*L.amplitude U w.1
public def error (L : Law P) (U : Phase P → ℂ) (w : Phase P) :=
  speed (L.lift U) w - L.field (w.1,L.lift U w)
public def update (L : Law P) (U : Phase P → ℂ) (w : Phase P) := L.step w.1.1*invert (L.error U) w
lemma lift_initial (L : Law P) (U : Phase P → ℂ) (p : P) : L.lift U ((p,0),1) = L.initial p := by
  simp [lift,amplitude,line]
variable (h : L.Valid p) (hb : b ≤ L.width) (hu : Uniform p b L.small U)
include h hb hu
lemma coeff_good (hs : s ∈ tube b) :
    AnalyticAt ℂ (L.coeff U) (p,s) ∧ ‖L.coeff U (p,s)‖ ≤ L.size := by
  have ht := tube_mono hb hs
  have hv := (hu.bound hs (z := 0) (by norm_num)).trans L.small_le
  have ha := (hu.hol hs (z := 0) (by norm_num)).comp_of_eq (x := (p,s))
    (analyticAt_id.prod (analyticAt_const (v := (0:ℂ)))) rfl
  exact ⟨(slope_hol (h.hol ht hv)).comp_of_eq (analyticAt_id.prod ha) rfl,h.deriv_bound ht hv⟩
lemma coeff_line (hs : s ∈ tube b) :
    AnalyticAt ℂ (line (L.coeff U)) (p,s) ∧ ‖line (L.coeff U) (p,s)‖ ≤ 2*L.size := by
  have h' t := coeff_good h hb hu (tube_mul_time hs t)
  exact ⟨line_hol (fun t => (h' t).1),
    (line_bound (fun t => (h' t).1) (fun t => (h' t).2)).trans
    (mul_le_mul_of_nonneg_right (tube_bound (hb.trans L.wle) hs) L.mpos)⟩
lemma amplitude_deriv (hs : s ∈ tube b) :
    HasDerivAt (fun x => L.amplitude U (p,x)) (L.amplitude U (p,s)*L.coeff U (p,s)) s := by
  have hd := line_deriv (fun t => (coeff_good h hb hu (tube_mul_time hs t)).1)
  exact (hd.cexp.const_mul (L.initial p-U ((p,0),1))).congr_deriv (mul_assoc _ _ _).symm
variable (hp : 0 < b)
include hp
lemma amplitude_hol (hs : s ∈ tube b) : AnalyticAt ℂ (L.amplitude U) (p,s) := by
  have ht : AnalyticAt ℂ (fun w : P × ℂ => ((w.1,(0:ℂ)),(1:ℂ))) (p,s) :=
    (analyticAt_fst.prod analyticAt_const).prod analyticAt_const
  have ha := (hu.hol (tube_zero hp) (z := 1) (by norm_num)).comp_of_eq ht rfl
  exact ((h.hinitial.comp_of_eq analyticAt_fst rfl).sub ha).mul (coeff_line h hb hu hs).1.cexp
lemma amplitude_bound (hs : s ∈ tube b) : ‖L.amplitude U (p,s)‖ ≤ 2*L.small*Real.exp (2*L.size) := by
  have hi := hu.bound (tube_zero hp) (z := 1) (by norm_num)
  have hc := (coeff_line h hb hu hs).2
  rw [amplitude,norm_mul]
  apply mul_le_mul _ ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hc))
    (norm_nonneg _) (mul_nonneg (by norm_num) L.spos.le)
  exact (norm_sub_le _ _).trans (by linarith [h.initial_le])
theorem lift_uniform : Uniform p b L.radius (L.lift U) := by
  constructor
  · intro s z hs hz
    exact (hu.hol hs hz).add (analyticAt_snd.mul ((amplitude_hol h hb hu hp hs).comp_of_eq analyticAt_fst rfl))
  intro s z hs hz
  apply le_trans _ L.radius_le
  calc
    _ ≤ ‖U ((p,s),z)‖ + ‖z‖*‖L.amplitude U (p,s)‖ := by rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ L.small + 2*(2*L.small*Real.exp (2*L.size)) :=
      add_le_add (hu.bound hs hz) (mul_le_mul hz.le (amplitude_bound h hb hu hp hs) (norm_nonneg _) (by norm_num))
    _ = _ := by ring
lemma error_hol (hs : s ∈ tube b) (hz : ‖z‖ < 2) : AnalyticAt ℂ (L.error U) ((p,s),z) := by
  have hl := lift_uniform h hb hu hp
  have hv := hl.hol hs hz
  exact (speed_hol hv).sub ((h.hol (tube_mono hb hs) (hl.bound hs hz)).comp_of_eq (analyticAt_fst.prod hv) rfl)
end Law
end Hilbert16.Transfer.Slow
end
end -- module Hilbert16.Transfer.Slow.Law
section -- module Hilbert16.Transfer.Slow.Step
noncomputable section
namespace Hilbert16.Transfer.Slow
open Set Filter Topology Metric ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
public def euler (F : Phase P → ℂ) (w : Phase P) := w.2*slope F w-F w
namespace Law
variable {L : Law P} {p : P} {b : ℝ} {s z : ℂ} {U V : Phase P → ℂ}
variable (h : L.Valid p) (hb : b ≤ L.width) (hu : Normal p b L.small U) (hp : 0 < b)
include h hb hu hp
lemma lift_slope (hs : s ∈ tube b) (hz : ‖z‖ < 2) :
    slope (L.lift U) ((p,s),z) = slope U ((p,s),z) + L.amplitude U (p,s) := by
  have hd := slope_deriv ((lift_uniform h hb hu.toUniform hp).hol hs hz)
  have he := (slope_deriv (hu.hol hs hz)).add ((hasDerivAt_id' z).mul_const (L.amplitude U (p,s)))
  simpa only [one_mul] using hd.unique he
lemma lift_euler (hs : s ∈ tube b) (hz : ‖z‖ < 2) :
    euler (L.lift U) ((p,s),z) = euler U ((p,s),z) := by
  rw [euler,lift_slope h hb hu hp hs hz,lift,euler]
  ring
lemma lift_slope_zero (hs : s ∈ tube b) : slope (L.lift U) ((p,s),0) = L.amplitude U (p,s) := by
  rw [lift_slope h hb hu hp hs (by norm_num),hu.slope0 hs,zero_add]
theorem error_slope_zero (hs : s ∈ tube b) : slope (L.error U) ((p,s),0) = 0 := by
  have hz : ‖(0:ℂ)‖ < 2 := by norm_num
  have hl := lift_uniform h hb hu.toUniform hp
  have hv := hl.hol hs hz
  have ha : (fun t => slope (L.lift U) ((p,t),0)) =ᶠ[𝓝 s] fun t => L.amplitude U (p,t) :=
    ((tube_open b).eventually_mem hs).mono fun _ ht => lift_slope_zero h hb hu hp ht
  have hv' := (speed_deriv (slope_hol hv)).unique
    ((amplitude_deriv h hb hu.toUniform hs).congr_of_eventuallyEq ha)
  have hd := slope_deriv (error_hol h hb hu.toUniform hp hs hz)
  have hg := (slope_deriv (h.hol (tube_mono hb hs) (hl.bound hs hz))).comp_of_eq 0 (slope_deriv hv) rfl
  rw [hd.unique ((slope_deriv (speed_hol hv)).sub hg), mixed hv,hv',lift_slope_zero h hb hu hp hs,
    show L.lift U ((p,s),0) = U ((p,s),0) by simp [lift],coeff]
  ring
lemma update_hol (hs : s ∈ tube b) (hz : ‖z‖ < 2) : AnalyticAt ℂ (L.update U) ((p,s),z) := by
  have hi : AnalyticAt ℂ (invert (L.error U)) ((p,s),z) :=
    invert_hol fun _ => error_hol h hb hu.toUniform hp hs (by simpa)
  exact (h.hstep.comp_of_eq (analyticAt_fst.comp analyticAt_fst) rfl).mul hi
lemma update_slope (hs : s ∈ tube b) (hz : ‖z‖ < 2) :
    slope (L.update U) ((p,s),z) = L.step p*slope (invert (L.error U)) ((p,s),z) := by
  have hi : AnalyticAt ℂ (invert (L.error U)) ((p,s),z) :=
    invert_hol fun _ => error_hol h hb hu.toUniform hp hs (by simpa)
  exact (slope_deriv (update_hol h hb hu hp hs hz)).unique ((slope_deriv hi).const_mul (L.step p))
lemma update_slope_zero (hs : s ∈ tube b) : slope (L.update U) ((p,s),0) = 0 := by
  rw [update_slope h hb hu hp hs (by norm_num),
    (slopes_zero (error_hol h hb hu.toUniform hp hs (by norm_num))).2,mul_zero]
theorem update_equation (hs : s ∈ tube b) (hz : ‖z‖ < 2) :
    euler (L.update U) ((p,s),z) = L.step p*L.error U ((p,s),z) := by
  have he := invert_equation hz (fun _ ht => error_hol h hb hu.toUniform hp hs ht)
  rw [error_slope_zero h hb hu hp hs,mul_zero,sub_zero] at he
  rw [euler,update_slope h hb hu hp hs hz,update,← he]
  ring
end Law
end Hilbert16.Transfer.Slow
end
end -- module Hilbert16.Transfer.Slow.Step
section -- module Hilbert16.Transfer.Slow.Difference
noncomputable section
namespace Hilbert16.Transfer.Slow
open Set Filter Topology Metric ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
namespace Uniform
variable {p : P} {U V : Phase P → ℂ} {b c R S : ℝ}
lemma restrict (h : Uniform p b R U) (hc : c ≤ b) : Uniform p c R U :=
  ⟨fun ht hz => h.hol (tube_mono hc ht) hz,fun ht hz => h.bound (tube_mono hc ht) hz⟩
lemma widen (h : Uniform p b R U) (hc : R ≤ S) : Uniform p b S U :=
  ⟨h.hol,fun ht hz => (h.bound ht hz).trans hc⟩
lemma positive (h : Uniform p b R U) (hb : 0 < b) : 0 ≤ R :=
  (norm_nonneg _).trans (h.bound (tube_zero hb) (z := 0) (by norm_num))
lemma speeds (h : Uniform p b R U) {d} (hd : 0 < d) (hc : c+d ≤ b) :
    Uniform p c (R/d) (speed U) := by
  have he := h.restrict (le_trans (le_add_of_nonneg_right hd.le) hc)
  refine ⟨fun hs hz => speed_hol (he.hol hs hz),?_⟩
  intro s z hs hz
  rw [← (speed_deriv (he.hol hs hz)).deriv]
  exact cauchy hd fun _ ht => ⟨(speed_deriv (h.hol (tube_loss hc hs ht) hz)).differentiableAt,
    h.bound (tube_loss hc hs ht) hz⟩
lemma eulers (h : Uniform p b R U) {s z} (hs : s ∈ tube b) (hz : ‖z‖ ≤ 1) :
    ‖euler U ((p,s),z)‖ ≤ 3*R := by
  have hz' : ‖z‖ < 2 := by linarith
  have hb : ‖slope U ((p,s),z)‖ ≤ R/(1/2) := by
    rw [← (slope_deriv (h.hol hs hz')).deriv]
    refine cauchy (by norm_num) fun t ht => ?_
    change dist t z ≤ 1/2 at ht
    rw [dist_eq_norm] at ht
    have hv : ‖t‖ < 2 := by linarith [norm_sub_norm_le t z]
    exact ⟨(slope_deriv (h.hol hs hv)).differentiableAt,h.bound hs hv⟩
  unfold euler
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  linarith [mul_le_of_le_one_left (norm_nonneg (slope U ((p,s),z))) hz,h.bound hs hz']
end Uniform
lemma Normal.restrict {p : P} {U : Phase P → ℂ} {b c R : ℝ} (h : Normal p b R U) (hc : c ≤ b) :
    Normal p c R U := ⟨h.toUniform.restrict hc,fun ht => h.slope0 (tube_mono hc ht)⟩
lemma exp_lip {R : ℝ} {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖Complex.exp z-Complex.exp w‖ ≤ Real.exp R*‖z-w‖ := by
  refine (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (fun _ _ => Complex.differentiableAt_exp) (fun t ht => ?_)
    (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hz)
  rw [Complex.deriv_exp]
  exact (Complex.norm_exp_le_exp_norm t).trans (Real.exp_le_exp.mpr (mem_closedBall_zero_iff.mp ht))
namespace Law
variable {L : Law P} {p : P} {b : ℝ} {s z : ℂ} {U V : Phase P → ℂ}
public def gain (L : Law P) := 1+2*Real.exp (2*L.size)*(1+4*L.small*L.size)
omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma gain_pos (L : Law P) : 0 < L.gain := by
  have := L.spos
  have := L.mpos
  unfold gain
  positivity
variable (h : L.Valid p) (hb : b ≤ L.width) (hp : 0 < b)
  (hu : Uniform p b L.small U) (hv : Uniform p b L.small V) {D : ℝ}
  (hd : Uniform p b D (U-V))
include h hb hp hu hv hd
lemma line_diff (hs : s ∈ tube b) :
    ‖line (L.coeff U) (p,s)-line (L.coeff V) (p,s)‖ ≤ 2*(L.size*D) := by
  have h₁ t := (coeff_good h hb hu (tube_mul_time hs t)).1
  have h₂ t := (coeff_good h hb hv (tube_mul_time hs t)).1
  rw [line,line,← mul_sub,← mean_sub h₁ h₂,← line]
  refine (line_bound (f := L.coeff U-L.coeff V) (fun t => (h₁ t).sub (h₂ t)) ?_).trans
    (mul_le_mul_of_nonneg_right (tube_bound (hb.trans L.wle) hs) (mul_nonneg L.mpos (hd.positive hp)))
  intro t
  have ht := tube_mul_time hs t
  have hz : ‖(0:ℂ)‖ < 2 := by norm_num
  exact (h.deriv_lip (tube_mono hb ht) ((hu.bound ht hz).trans L.small_le)
    ((hv.bound ht hz).trans L.small_le)).trans (mul_le_mul_of_nonneg_left (hd.bound ht hz) L.mpos)
lemma amplitude_diff (hs : s ∈ tube b) :
    ‖L.amplitude U (p,s)-L.amplitude V (p,s)‖ ≤ Real.exp (2*L.size)*(1+4*L.small*L.size)*D := by
  let E := Real.exp (2*L.size)
  have he := (exp_lip (coeff_line h hb hu hs).2 (coeff_line h hb hv hs).2).trans
    (mul_le_mul_of_nonneg_left (line_diff h hb hp hu hv hd hs) (Real.exp_pos _).le)
  have hv' := (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (coeff_line h hb hv hs).2)
  have hz : ‖(1:ℂ)‖ < 2 := by norm_num
  have h₀ : ‖L.initial p-U ((p,0),1)‖ ≤ 2*L.small :=
    (norm_sub_le _ _).trans (by linarith [h.initial_le,hu.bound (tube_zero hp) hz])
  have h₁ : ‖V ((p,0),1)-U ((p,0),1)‖ ≤ D := by rw [norm_sub_rev]; exact hd.bound (tube_zero hp) hz
  let a := Complex.exp (line (L.coeff U) (p,s))
  let b' := Complex.exp (line (L.coeff V) (p,s))
  rw [show L.amplitude U (p,s)-L.amplitude V (p,s) =
    (L.initial p-U ((p,0),1))*(a-b') + (V ((p,0),1)-U ((p,0),1))*b' by unfold amplitude a b'; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  calc
    _ ≤ 2*L.small*(E*(2*(L.size*D))) + D*E :=
      add_le_add (mul_le_mul h₀ he (norm_nonneg _) (mul_nonneg (by norm_num) L.spos.le))
        (mul_le_mul h₁ hv' (norm_nonneg _) (hd.positive hp))
    _ = _ := by unfold E; ring
theorem lift_diff : Uniform p b (L.gain*D) (L.lift U-L.lift V) := by
  refine ⟨fun hs hz => ((lift_uniform h hb hu hp).hol hs hz).sub ((lift_uniform h hb hv hp).hol hs hz),?_⟩
  intro s z hs hz
  rw [show (L.lift U-L.lift V) ((p,s),z) = (U-V) ((p,s),z)+z*(L.amplitude U (p,s)-L.amplitude V (p,s)) by
    simp only [Pi.sub_apply,lift]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (hd.bound hs hz)
    (mul_le_mul hz.le (amplitude_diff h hb hp hu hv hd hs) (norm_nonneg _) (by norm_num))).trans_eq (by unfold gain; ring)
end Law
end Hilbert16.Transfer.Slow
end
end -- module Hilbert16.Transfer.Slow.Difference
section -- module Hilbert16.Transfer.Slow.Budget
noncomputable section
namespace Hilbert16.Transfer.Slow
open Set Filter Topology Metric ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
lemma Uniform.inverse {p : P} {U : Phase P → ℂ} {b R : ℝ}
    (h : Uniform p b R U) : Uniform p b (8*R) (invert U) :=
  ⟨fun hs hz => invert_hol (fun _ => h.hol hs (by simpa)),
   fun hs hz => invert_bound (fun _ => h.hol hs (by simpa)) (fun _ => h.bound hs (by simpa))⟩
lemma speed_sub {U V : Phase P → ℂ} {w} (hu : AnalyticAt ℂ U w) (hv : AnalyticAt ℂ V w) :
    speed (U-V) w = speed U w-speed V w := by
  simp [speed,fderiv_sub hu.differentiableAt hv.differentiableAt]
lemma euler_sub {U V : Phase P → ℂ} {w} (hu : AnalyticAt ℂ U w) (hv : AnalyticAt ℂ V w) :
    euler (U-V) w = euler U w-euler V w := by
  simp [euler,ODE.slope,fderiv_sub hu.differentiableAt hv.differentiableAt]
  ring
namespace Law
variable {L : Law P} {p : P} {b : ℝ} {s z : ℂ} {U V : Phase P → ℂ}
public def budget (L : Law P) := max (8*(L.radius+L.size)/L.small) (8*(1+L.size)*L.gain)
public def ratio (L : Law P) (p : P) (d : ℝ) := ‖L.step p‖*L.budget/d
omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma bpos (L : Law P) : 0 < L.budget := by
  have := L.gain_pos
  have := L.mpos
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma ratio_nonneg (L : Law P) (p : P) {d : ℝ} (hd : 0 < d) : 0 ≤ L.ratio p d :=
  div_nonneg (mul_nonneg (norm_nonneg _) L.bpos.le) hd.le
variable {c d D : ℝ} (h : L.Valid p) (hb : b ≤ L.width) (hc : 0 < c) (hd : 0 < d)
  (he : c+d ≤ b) (hu : Normal p b L.small U)
include h hb hc hd he hu
theorem update_bound : Uniform p c (L.ratio p d * L.small) (L.update U) := by
  have hcb : c ≤ b := by linarith
  have hp := hc.trans_le hcb
  have h₁ : d ≤ 1 := by linarith [L.wle]
  have hv := lift_uniform h hb hu.toUniform hp
  have he' : Uniform p c (L.radius/d+L.size) (L.error U) := by
    refine ⟨fun hs hz => error_hol h hb hu.toUniform hp (tube_mono hcb hs) hz,?_⟩
    intro s z hs hz
    have ht := tube_mono hcb hs
    exact (norm_sub_le _ _).trans (add_le_add ((hv.speeds hd he).bound hs hz)
      (h.bound (tube_mono hb ht) (hv.bound ht hz)))
  refine ⟨fun hs hz => update_hol h hb hu hp (tube_mono hcb hs) hz,?_⟩
  intro s z hs hz
  have hk : 8*(L.radius+L.size) ≤ L.budget*L.small := (div_le_iff₀ L.spos).mp (le_max_left _ _)
  have hm : L.size ≤ L.size/d := (le_div_iff₀ hd).mpr (mul_le_of_le_one_right L.mpos h₁)
  unfold update
  rw [norm_mul]
  calc
    _ ≤ ‖L.step p‖ * (8*(L.radius/d+L.size)) := mul_le_mul_of_nonneg_left (he'.inverse.bound hs hz) (norm_nonneg _)
    _ ≤ ‖L.step p‖ * (8*(L.radius/d+L.size/d)) := by gcongr
    _ = ‖L.step p‖/d * (8*(L.radius+L.size)) := by ring
    _ ≤ ‖L.step p‖/d*(L.budget*L.small) := by gcongr
    _ = _ := by unfold ratio; ring
theorem update_normal (hk : L.ratio p d ≤ 1) : Normal p c L.small (L.update U) :=
  ⟨(update_bound h hb hc hd he hu).widen (mul_le_of_le_one_left L.spos.le hk),
    fun hs => update_slope_zero h hb hu (by linarith) (tube_mono (by linarith) hs)⟩
variable (hv : Normal p b L.small V) (hf : Uniform p b D (U-V))
include hv hf
theorem update_diff : Uniform p c (L.ratio p d * D) (L.update U-L.update V) := by
  have hcb : c ≤ b := by linarith
  have hp := hc.trans_le hcb
  have h₁ : d ≤ 1 := by linarith [L.wle]
  have hu' := lift_uniform h hb hu.toUniform hp
  have hv' := lift_uniform h hb hv.toUniform hp
  have ht' := lift_diff h hb hp hu.toUniform hv.toUniform hf
  have he' : Uniform p c (L.gain*D/d+L.size*(L.gain*D)) (L.error U-L.error V) := by
    refine ⟨fun hs hz => (error_hol h hb hu.toUniform hp (tube_mono hcb hs) hz).sub
      (error_hol h hb hv.toUniform hp (tube_mono hcb hs) hz),?_⟩
    intro s z hs hz
    have ht := tube_mono hcb hs
    have hi := (ht'.speeds hd he).bound hs hz
    rw [speed_sub (hu'.hol ht hz) (hv'.hol ht hz)] at hi
    rw [Pi.sub_apply,error,error,sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add hi
      ((h.lip (tube_mono hb ht) (hu'.bound ht hz) (hv'.bound ht hz)).trans
      (mul_le_mul_of_nonneg_left (ht'.bound ht hz) L.mpos)))
  refine ⟨fun hs hz => (update_hol h hb hu hp (tube_mono hcb hs) hz).sub
    (update_hol h hb hv hp (tube_mono hcb hs) hz),?_⟩
  intro s z hs hz
  have hk : 8*(1+L.size)*L.gain ≤ L.budget := le_max_right _ _
  have hD := hf.positive hp
  have hm : L.size*(L.gain*D) ≤ L.size*(L.gain*D)/d :=
    (le_div_iff₀ hd).mpr (mul_le_of_le_one_right (mul_nonneg L.mpos (mul_nonneg L.gain_pos.le hD)) h₁)
  have ha (t : Time) : AnalyticAt ℂ (L.error U) ((p,s),z*circle t) :=
    error_hol h hb hu.toUniform hp (tube_mono hcb hs) (by simpa)
  have ha' (t : Time) : AnalyticAt ℂ (L.error V) ((p,s),z*circle t) :=
    error_hol h hb hv.toUniform hp (tube_mono hcb hs) (by simpa)
  rw [Pi.sub_apply,update,update,← mul_sub,invert,invert,← mul_sub,← mean_sub ha ha',← invert,norm_mul]
  calc
    _ ≤ ‖L.step p‖ * (8*(L.gain*D/d+L.size*(L.gain*D))) :=
      mul_le_mul_of_nonneg_left (he'.inverse.bound hs hz) (norm_nonneg _)
    _ ≤ ‖L.step p‖ * (8*(L.gain*D/d+L.size*(L.gain*D)/d)) := by gcongr
    _ = ‖L.step p‖/d*D*(8*(1+L.size)*L.gain) := by ring
    _ ≤ ‖L.step p‖/d*D*L.budget := by gcongr
    _ = _ := by unfold ratio; ring
end Law
end Hilbert16.Transfer.Slow
end
end -- module Hilbert16.Transfer.Slow.Budget
section -- module Hilbert16.Transfer.Slow.Iteration
noncomputable section
namespace Hilbert16.Transfer.Slow
open Set Filter Topology Metric ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
namespace Law
variable {L : Law P} {p : P} {b : ℝ} {s z : ℂ} {U V : Phase P → ℂ}
public def series (L : Law P) : ℕ → Phase P → ℂ
  | 0 => 0
  | j+1 => L.update (L.series j)
public def profile (L : Law P) (j : ℕ) := L.lift (L.series j)
public def cost (L : Law P) := 2*L.budget/L.width
omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma cost_pos (L : Law P) : 0 < L.cost := div_pos (mul_pos (by norm_num) L.bpos) L.wpos
lemma zero_normal : Normal p b L.small (0 : Phase P → ℂ) := by
  refine ⟨⟨fun _ _ => analyticAt_const, fun _ _ => ?_⟩,fun _ => ?_⟩
  · simpa using L.spos.le
  simp [ODE.slope]
variable (h : L.Valid p) {d : ℝ}
include h
theorem series_normal (hd : 0 < d) (hr : L.ratio p d ≤ 1) (j : ℕ)
    (hb : 0 < b) (he : b+(j:ℝ)*d ≤ L.width) : Normal p b L.small (L.series j) := by
  induction j generalizing b with
  | zero => exact zero_normal
  | succ j ih =>
    have he' : (b+d)+(j:ℝ)*d ≤ L.width := by push_cast at he; linarith
    have hu := ih (add_pos hb hd) he'
    exact update_normal h ((le_add_of_nonneg_right (by positivity)).trans he') hb hd le_rfl hu hr
theorem series_diff (hd : 0 < d) (hr : L.ratio p d ≤ 1) (j : ℕ)
    (hb : 0 < b) (he : b+((j:ℝ)+1)*d ≤ L.width) :
    Uniform p b (L.ratio p d^(j+1)*L.small) (L.series (j+1)-L.series j) := by
  induction j generalizing b with
  | zero =>
    have he' : b+d ≤ L.width := by simpa using he
    simpa [series] using update_bound h he' hb hd le_rfl (zero_normal (p := p) (L := L))
  | succ j ih =>
    have he' : (b+d)+((j:ℝ)+1)*d ≤ L.width := by push_cast at he; linarith
    have hm := add_pos hb hd
    have hu := series_normal h hd hr (j+1) hm (by simpa using he')
    have hv := series_normal h hd hr j hm (by linarith)
    have hw := update_diff h ((le_add_of_nonneg_right (by positivity)).trans he') hb hd le_rfl hu hv (ih hm he')
    rw [← mul_assoc,← pow_succ'] at hw
    exact hw
public def scale (L : Law P) (j : ℕ) (p : P) := L.cost*((j:ℝ)+1)*‖L.step p‖
public structure Order (L : Law P) (p : P) (j : ℕ) : Prop where
  first : Normal p (L.width/2) L.small (L.series j)
  next : Normal p (L.width/2) L.small (L.series (j+1))
  decay : Uniform p (L.width/2) (L.scale j p^(j+1)*L.small) (L.series (j+1)-L.series j)
theorem order (j : ℕ) (he : L.scale j p ≤ 1) : L.Order p j := by
  let d := L.width/(2*((j:ℝ)+1))
  have h₀ := L.wpos
  have hb := half_pos h₀
  have hd : 0 < d := by unfold d; positivity
  have heq : L.ratio p d = L.scale j p := by unfold ratio scale cost d; field_simp
  have hr := heq.le.trans he
  have hw : L.width/2+((j:ℝ)+1)*d ≤ L.width := by
    apply le_of_eq
    unfold d
    field_simp
    ring
  refine ⟨series_normal h hd hr j hb (by linarith),series_normal h hd hr (j+1) hb (by simpa using hw),?_⟩
  rw [← heq]
  exact series_diff h hd hr j hb hw
lemma profile_bound (j) (he : L.scale j p ≤ 1) : Uniform p (L.width/2) L.radius (L.profile j) :=
  lift_uniform h (half_le_self L.wpos.le) (order h j he).first.toUniform (half_pos L.wpos)
lemma profile_diff (j) (he : L.scale j p ≤ 1) :
    Uniform p (L.width/2) (L.gain*(L.scale j p^(j+1)*L.small)) (L.profile (j+1)-L.profile j) := by
  have h' := order h j he
  exact lift_diff h (half_le_self L.wpos.le) (half_pos L.wpos) h'.next.toUniform h'.first.toUniform h'.decay
end Law
end Hilbert16.Transfer.Slow
end
end -- module Hilbert16.Transfer.Slow.Iteration
section -- module Hilbert16.Transfer.Slow.Residual
noncomputable section
namespace Hilbert16.Transfer.Slow
open Set Filter Topology Metric ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
public def path (p : P) (q : ℂ) (t : ℝ) : Phase P := ((p,t),signal (-q) t)
lemma phase_le {q : ℂ} (hq : 0 ≤ q.re) (t : Time) : ‖signal (-q) t‖ ≤ 1 := by
  rw [signal,← wave_apply]
  rw [norm_wave,Real.exp_le_one_iff,Complex.neg_re]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) t.2.1
lemma path_deriv {p : P} {q : ℂ} {t : ℝ} {U : Phase P → ℂ} (h : AnalyticAt ℂ U (path p q t)) :
    HasDerivAt (fun t => U (path p q t)) (speed U (path p q t) - q*signal (-q) t*slope U (path p q t)) t := by
  have hv := (((hasDerivAt_const (t:ℂ) p).prodMk (hasDerivAt_id' (t:ℂ))).prodMk
    (((hasDerivAt_id' (t:ℂ)).const_mul (-q)).cexp))
  have hd := (h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (t:ℂ) hv rfl).comp_of_eq t (ofReal_deriv t) rfl
  refine hd.congr_deriv ?_
  rw [mul_one,mul_one,show (((0:P),1),Complex.exp (-q*(t:ℂ)) * -q) =
    (((0,1),0):Phase P) - (q*signal (-q) t) • (0,1) by simp [signal,mul_comm],map_sub,map_smul]
  rfl
lemma euler_hol {U : Phase P → ℂ} {w} (h : AnalyticAt ℂ U w) : AnalyticAt ℂ (euler U) w :=
  (analyticAt_snd.mul (slope_hol h)).sub h
namespace Law
variable {L : Law P} {p : P} {b : ℝ} {s z : ℂ} {U V : Phase P → ℂ}
variable (h : L.Valid p) {q : ℂ} (hq : 0 < q.re) (hi : q * L.step p = 1) {j : ℕ}
  (he : L.scale j p ≤ 1)
include h hq hi he
theorem approximation :
    ∃ r : Arc, ‖r‖ ≤ ‖q‖*(3*(L.scale j p^(j+1)*L.small)) ∧
      let f := fun t => L.profile j (path p q t)
      f 0 = L.initial p ∧ ∀ t : Time, ‖f t‖ ≤ L.radius ∧
        HasDerivAt f (-q*f t+L.field ((p,clock t),f t)+r t) (t:ℝ) := by
  let U := L.series (j+1)-L.series j
  have hp := half_pos L.wpos
  have hb := half_le_self L.wpos.le
  have ho := order h j he
  have hs (t : Time) := tube_time hp t
  have hz (t : Time) : ‖signal (-q) t‖ < 2 := (phase_le hq.le t).trans_lt (by norm_num)
  have hu (t : Time) : AnalyticAt ℂ U (path p q t) := ho.decay.hol (hs t) (hz t)
  let r : Arc := ⟨fun t => q*euler U (path p q t),continuous_iff_continuousAt.mpr fun t =>
    continuousAt_const.mul ((path_deriv (euler_hol (hu t))).continuousAt.comp continuous_subtype_val.continuousAt)⟩
  have hw := ho.decay.positive hp
  refine ⟨r,(ContinuousMap.norm_le _ (by positivity)).mpr ?_,?_,?_⟩
  · intro t
    change ‖q * euler U (path p q t)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ho.decay.eulers (hs t) (phase_le hq.le t)) (norm_nonneg _)
  · simp [profile,path,lift_initial]
  intro t
  have hv := profile_bound h j he
  refine ⟨hv.bound (hs t) (hz t), (path_deriv (hv.hol (hs t) (hz t))).congr_deriv ?_⟩
  have he' := update_equation h hb ho.first hp (hs t) (hz t)
  change euler (L.series (j+1)) (path p q t) = L.step p*L.error (L.series j) (path p q t) at he'
  have he'' := lift_euler h hb ho.first hp (hs t) (hz t)
  change euler (L.profile j) (path p q t) = euler (L.series j) (path p q t) at he''
  have ht : r t = L.error (L.series j) (path p q t)-q * euler (L.profile j) (path p q t) := by
    change q * euler (L.series (j+1)-L.series j) (path p q t) = _
    rw [euler_sub (w := path p q t) (ho.next.hol (hs t) (hz t)) (ho.first.hol (hs t) (hz t)),
      he',← he'',mul_sub,← mul_assoc,hi,one_mul]
  rw [ht]
  change _ = -q*L.profile j (path p q t) + _ + (speed (L.profile j) (path p q t) -
    L.field ((p,clock t),L.profile j (path p q t)) - q*(signal (-q) t*slope (L.profile j) (path p q t)-_))
  ring
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : State E → ℂ} {Q A : E → ℂ}
  {B : Set E} {x : E} {u : Arc}
theorem endpoint (H : Stable g Q A B L.radius L.size) (hx : x ∈ B) (hu : ‖u‖ ≤ L.radius)
    (hu' : ODE.step g Q A (x,u) = u) (hed : ∀ s z, L.field ((p,s),z) = g (x,s,z))
    (heq : Q x = q) (ha : L.initial p = A x) :
    ‖u right - L.profile j ((p,1),Complex.exp (-q))‖ ≤
      6*L.small*‖q‖/q.re*L.scale j p^(j+1) := by
  obtain ⟨r,hr,h₀,hd⟩ := approximation h hq hi he
  have ht := H.compare hx hu hu' (h₀.trans ha) (fun t => (hd t).1)
    (r := r) (fun t => by rw [heq,← hed]; exact (hd t).2) right
  rw [heq] at ht
  have ha' : path p q (right:ℝ) = ((p,1),Complex.exp (-q)) := by simp [path,right,signal]
  rw [ha'] at ht
  refine ht.trans ?_
  calc
    _ ≤ 2 * (‖q‖*(3*(L.scale j p^(j+1)*L.small))/q.re) := by gcongr
    _ = _ := by ring
end Law
end Hilbert16.Transfer.Slow
end
end -- module Hilbert16.Transfer.Slow.Residual
section -- module Hilbert16.Transfer.Slow.Taylor
noncomputable section
namespace Hilbert16.Transfer.Slow
open Set Filter Topology Metric ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
namespace Taylor
public def term (f : ℂ → ℂ) (n : ℕ) := iteratedDeriv n f 0 / n.factorial
public def expand (f : ℂ → ℂ) (n : ℕ) (z : ℂ) := ∑ k ∈ Finset.range n, term f k*z^k
public structure Disc (f : ℂ → ℂ) (r M : ℝ) : Prop where
  pos : 0 < r
  hol : ∀ z, ‖z‖ ≤ r → AnalyticAt ℂ f z
  bound : ∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ M
variable {f g : ℂ → ℂ} {r M : ℝ} {z : ℂ}
lemma Disc.nonneg (h : Disc f r M) : 0 ≤ M :=
  (norm_nonneg _).trans (h.bound 0 (by simpa using h.pos.le))
lemma Disc.diff (h : Disc f r M) : DiffContOnCl ℂ f (ball 0 r) :=
  ⟨fun _ hx => (h.hol _ (mem_ball_zero_iff.mp hx).le).differentiableAt.differentiableWithinAt,
   fun _ hx => (h.hol _ (mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hx))).continuousAt.continuousWithinAt⟩
theorem Disc.coefficient (h : Disc f r M) (n : ℕ) : ‖term f n‖ ≤ M/r^n := by
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n h.pos h.diff
    (fun _ hw => h.bound _ (mem_closedBall_zero_iff.mp (sphere_subset_closedBall hw)))
  rw [term,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast n.factorial_pos)]
  exact hd.trans_eq (by ring)
lemma Disc.sums (h : Disc f r M) (hz : ‖z‖ < r) :
    HasSum (fun k => term f k*z^k) (f z) := by
  have hs := Complex.hasSum_taylorSeries_on_ball h.diff.1 (mem_ball_zero_iff.mpr hz)
  simpa only [sub_zero,smul_eq_mul,term,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hs
theorem Disc.truncate (h : Disc f r M) (hz : ‖z‖/r ≤ 1/2) (n : ℕ) :
    ‖f z - expand f n z‖ ≤ 2*M*(‖z‖/r)^n := by
  have hq := div_nonneg (norm_nonneg z) h.pos.le
  have ht := h.sums ((div_lt_one h.pos).mp (hz.trans_lt (by norm_num)))
  have hv := (hasSum_nat_add_iff' n).mpr ht
  have hr : HasSum (fun k : ℕ => (1/2:ℝ)^k) 2 := by
    have h0 := hasSum_geometric_of_norm_lt_one (ξ := (1/2:ℝ)) (by norm_num)
    rwa [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h0
  refine (hv.norm_le_of_bounded (hr.mul_right (M*(‖z‖/r)^n)) ?_).trans_eq (by ring)
  intro k
  rw [norm_mul,norm_pow]
  calc
    _ ≤ (M/r^(k+n))*‖z‖^(k+n) := mul_le_mul_of_nonneg_right (h.coefficient _) (by positivity)
    _ = (‖z‖/r)^k*(M*(‖z‖/r)^n) := by rw [div_pow,div_pow,pow_add,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hz _) (mul_nonneg h.nonneg (pow_nonneg hq _))
lemma term_sub (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    term (f-g) n = term f n-term g n := by
  simp only [term,iteratedDeriv_sub hf.contDiffAt hg.contDiffAt,sub_div]
theorem coefficient_zero {n j : ℕ} (hn : n < j)
    (h : ∀ᶠ d in 𝓝[>] (0:ℝ), Disc f d (M*d^j)) : term f n = 0 := by
  have hu : ∀ᶠ d in 𝓝[>] (0:ℝ), ‖term f n‖ ≤ M*d^(j-n) := by
    filter_upwards [h] with d hd
    refine (hd.coefficient n).trans_eq ?_
    rw [pow_sub₀ d hd.pos.ne' hn.le]
    ring
  have ht : Tendsto (fun d : ℝ => M*d^(j-n)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun d : ℝ => M*d^(j-n)) := by fun_prop
    simpa [zero_pow (by omega : j-n ≠ 0)] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto ht hu) (norm_nonneg _))
theorem hol {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E × ℂ → ℂ} {p : E}
    (h : AnalyticAt ℂ F (p,0)) (j : ℕ) : AnalyticAt ℂ (fun p => term (fun z => F (p,z)) j) p := by
  have hh := ((Interior.Scalar.jet_analytic j h).comp_of_eq (x := p)
    (analyticAt_id.prod (analyticAt_const (v := (0:ℂ)))) rfl)
  exact hh.mul (analyticAt_const (v := (j.factorial:ℂ)⁻¹))
end Taylor
end Hilbert16.Transfer.Slow
end
end -- module Hilbert16.Transfer.Slow.Taylor
section -- module Hilbert16.Transfer.Slow.Family
noncomputable section
namespace Hilbert16.Transfer.Slow
open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
public structure Family (J : Set Y) where
  read : ℕ → (Y × ℂ) × ℂ → ℂ
  C : ℝ
  M : ℝ
  pos : 0 < C
  nonneg : 0 ≤ M
  hol : ∀ (j : ℕ) y, y ∈ J → ∀ z w, ‖z‖ ≤ 1 → C*((j:ℝ)+1)*‖w‖ ≤ 1 → AnalyticAt ℂ (read j) ((y,z),w)
  bound : ∀ (j : ℕ) y, y ∈ J → ∀ z w, ‖z‖ ≤ 1 → C*((j:ℝ)+1)*‖w‖ ≤ 1 → ‖read j ((y,z),w)‖ ≤ M
  decay : ∀ (j : ℕ) y, y ∈ J → ∀ z, ‖z‖ ≤ 1 → ∃ B : ℝ, 0 ≤ B ∧
    ∀ᶠ w in 𝓝 (0:ℂ), ‖read (j+1) ((y,z),w)-read j ((y,z),w)‖ ≤ B*‖w‖^(j+1)
namespace Family
variable {J : Set Y} (F : Family J) {y : Y} {z w : ℂ}
public def scale (j : ℕ) := F.C*((j:ℝ)+1)
lemma scale_pos (j : ℕ) : 0 < F.scale j := mul_pos F.pos (by positivity)
public def layer (k : ℕ) (p : Y × ℂ) := Taylor.term (fun w => F.read k (p,w)) k
public def coeff (v k : ℕ) (y : Y) := Taylor.term (fun z => F.layer k (y,z)) v
lemma layer_hol (hy : y ∈ J) (hz : ‖z‖ ≤ 1) (k : ℕ) : AnalyticAt ℂ (F.layer k) (y,z) :=
  Taylor.hol (F.hol k y hy z 0 hz (by simp)) k
lemma coeff_hol (hy : y ∈ J) (v k : ℕ) : AnalyticAt ℂ (F.coeff v k) y :=
  Taylor.hol (F.layer_hol hy (by norm_num) k) v
lemma disc (hy : y ∈ J) (hz : ‖z‖ ≤ 1) (j : ℕ) :
    Taylor.Disc (fun w => F.read j ((y,z),w)) (F.scale j)⁻¹ F.M := by
  have hi {w : ℂ} (hw : ‖w‖ ≤ (F.scale j)⁻¹) : F.scale j*‖w‖ ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left hw (F.scale_pos j).le).trans_eq (mul_inv_cancel₀ (F.scale_pos _).ne')
  refine ⟨inv_pos.mpr (F.scale_pos j),fun w hw => ?_,fun w hw => F.bound j y hy z w hz (hi hw)⟩
  exact (F.hol j y hy z w hz (hi hw)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
lemma adjacent (hy : y ∈ J) (hz : ‖z‖ ≤ 1) {j k : ℕ} (hk : k ≤ j) :
    Taylor.term (fun w => F.read (j+1) ((y,z),w)) k = Taylor.term (fun w => F.read j ((y,z),w)) k := by
  let f := fun i w => F.read i ((y,z),w)
  have ha (i : ℕ) : AnalyticAt ℂ (f i) 0 :=
    (F.disc hy hz i).hol _ (by simpa using (F.disc hy hz i).pos.le)
  obtain ⟨B,hB,he⟩ := F.decay j y hy z hz
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp ((ha (j+1)).sub (ha j) |>.eventually_analyticAt.and he)
  have hv : ∀ᶠ d in 𝓝[>] (0:ℝ), Taylor.Disc (f (j+1)-f j) d (B*d^(j+1)) := by
    filter_upwards [(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with d hd hp
    have he' {w : ℂ} (hw : ‖w‖ ≤ d) := h (y := w) (by simpa using hw.trans_lt hd)
    exact ⟨hp,fun w hw => (he' hw).1,fun w hw => (he' hw).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) hB)⟩
  have he' := Taylor.coefficient_zero (Nat.lt_succ_of_le hk) hv
  rw [Taylor.term_sub (ha _) (ha _),sub_eq_zero] at he'
  exact he'
theorem fixed (hy : y ∈ J) (hz : ‖z‖ ≤ 1) {j k : ℕ} (hk : k ≤ j) :
    Taylor.term (fun w => F.read j ((y,z),w)) k = F.layer k (y,z) := by
  induction j,hk using Nat.le_induction with
  | base => rfl
  | succ j hj ih => exact (F.adjacent hy hz hj).trans ih
lemma phase (hy : y ∈ J) {k j : ℕ} (hk : k ≤ j) :
    Taylor.Disc (fun z => F.layer k (y,z)) 1 (F.M*(F.scale j)^k) := by
  refine ⟨by norm_num,fun z hz => (F.layer_hol hy hz k).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,?_⟩
  intro z hz
  simpa [F.fixed hy hz hk,inv_pow] using (F.disc hy hz j).coefficient k
end Family
end Hilbert16.Transfer.Slow
end
end -- module Hilbert16.Transfer.Slow.Family
section -- module Hilbert16.Transfer.Slow.Truncate
noncomputable section
namespace Hilbert16.Transfer.Slow
open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
namespace Family
variable {J : Set Y} (F : Family J) {y : Y} {z w : ℂ}
public def pref := F.M*Real.exp 1
public def base := F.C*Real.exp 1
theorem coeff_bound (hy : y ∈ J) (v k : ℕ) : ‖F.coeff v k y‖ ≤ Gevrey.major F.pref F.base k := by
  have hk := (F.phase hy (k := k) le_rfl).coefficient v
  rw [one_pow,div_one] at hk
  have h := (div_le_iff₀ (by exact_mod_cast k.factorial_pos : 0 < (k.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ (k:ℝ)+1) k)
  rw [Real.exp_add,show Real.exp (k:ℝ) = Real.exp 1 ^ k by rw [← Real.exp_nat_mul,mul_one]] at h
  apply hk.trans
  rw [scale,mul_pow,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg F.nonneg (pow_nonneg F.pos.le k))).trans_eq
    (by unfold Gevrey.major pref base; rw [mul_pow]; ring)
public def sum (j K : ℕ) (y : Y) (z w : ℂ) :=
  ∑ k ∈ Finset.range (j+1), Taylor.expand (fun z => F.layer k (y,z)) (K+1) z * w^k
lemma sum_eq (j K : ℕ) (y : Y) (z w : ℂ) :
    F.sum j K y z w = ∑ v ∈ Finset.range (K+1), z^v * ∑ k ∈ Finset.range (j+1), F.coeff v k y*w^k := by
  simp only [sum,Taylor.expand,coeff,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro k _
  ring
private lemma half_sum (j : ℕ) : (∑ k ∈ Finset.range j, (1/2:ℝ)^k) ≤ 2 := by
  have hs : HasSum (fun k : ℕ => (1/2:ℝ)^k) 2 := by
    have h0 := hasSum_geometric_of_norm_lt_one (ξ := (1/2:ℝ)) (by norm_num)
    rwa [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h0
  exact (hs.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq hs.tsum_eq
theorem approximate (hy : y ∈ J) (hz : ‖z‖ ≤ 1/2) {j} (hw : F.scale j*‖w‖ ≤ 1/2) (K : ℕ) :
    ‖F.read j ((y,z),w)-F.sum j K y z w‖ ≤
      2*F.M*(F.scale j*‖w‖)^(j+1) + 4*F.M*‖z‖^(K+1) := by
  have hz' : ‖z‖ ≤ 1 := by linarith
  have hd := (F.disc hy hz' j).truncate (z := w) (by simpa [mul_comm] using hw) (j+1)
  rw [div_inv_eq_mul,mul_comm ‖w‖] at hd
  let g := fun w => F.read j ((y,z),w)
  have ht (k : ℕ) (hk : k ∈ Finset.range (j+1)) :
      ‖Taylor.term g k*w^k - Taylor.expand (fun z => F.layer k (y,z)) (K+1) z*w^k‖ ≤
        2*F.M*‖z‖^(K+1)*(1/2:ℝ)^k := by
    have hk' : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hv := (F.phase hy hk').truncate (z := z) (by simpa using hz) (K+1)
    rw [div_one] at hv
    unfold g
    rw [F.fixed hy hz' hk',← sub_mul,norm_mul,norm_pow]
    have hm := F.nonneg
    calc
      _ ≤ (2*(F.M*F.scale j^k)*‖z‖^(K+1))*‖w‖^k := mul_le_mul_of_nonneg_right hv (by positivity)
      _ = (2*F.M*‖z‖^(K+1))*(F.scale j*‖w‖)^k := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (F.scale_pos j).le (norm_nonneg _)) hw _) (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Taylor.expand g (j+1) w) _).trans (add_le_add hd ?_)
  rw [Taylor.expand,sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ht).trans ?_)
  rw [← Finset.mul_sum]
  have hm := F.nonneg
  exact (mul_le_mul_of_nonneg_left (half_sum _) (by positivity)).trans_eq (by ring)
end Family
end Hilbert16.Transfer.Slow
end
end -- module Hilbert16.Transfer.Slow.Truncate
section -- module Hilbert16.Transfer.Slow.Data
noncomputable section
namespace Hilbert16.Transfer.Slow
open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
public structure Data (J : Set Y) where
  openJ : IsOpen J
  L : Law (Y × ℂ)
  C : ℝ
  cost_le : L.cost ≤ C
  step : L.step = Prod.snd
  good : ∀ y ∈ J, ∀ w, C*‖w‖ ≤ 1 → L.Valid (y,w)
namespace Data
variable {J : Set Y} (D : Data J) {y : Y} {z w : ℂ}
lemma pos : 0 < D.C := D.L.cost_pos.trans_le D.cost_le
lemma rpos : 0 < D.L.radius := D.L.spos.trans_le D.L.small_le
public def read (j : ℕ) (p : Phase Y) := D.L.profile j (((p.1.1,p.2),1),p.1.2)
lemma scale (j : ℕ) : D.L.scale j (y,w) ≤ D.C*((j:ℝ)+1)*‖w‖ := by
  rw [Law.scale,D.step]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right D.cost_le (by positivity)) (norm_nonneg _)
lemma valid {j : ℕ} (hy : y ∈ J) (h : D.C*((j:ℝ)+1)*‖w‖ ≤ 1) : D.L.Valid (y,w) := by
  refine D.good _ hy _ (le_trans ?_ h)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right D.pos.le (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    (norm_nonneg _)
lemma profile (j : ℕ) (hy : y ∈ J) (hz : ‖z‖ ≤ 1) (hw : D.C*((j:ℝ)+1)*‖w‖ ≤ 1) :
    AnalyticAt ℂ (D.read j) ((y,z),w) ∧ ‖D.read j ((y,z),w)‖ ≤ D.L.radius := by
  have hp := Law.profile_bound (D.valid hy hw) j ((D.scale j).trans hw)
  have hs := tube_one (half_pos D.L.wpos)
  have ht : ‖z‖ < 2 := by linarith
  exact ⟨(hp.hol hs ht).comp_of_eq
    ((((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod analyticAt_const).prod
      (analyticAt_snd.comp analyticAt_fst)) rfl,hp.bound hs ht⟩
public def family : Family J where
  read := D.read
  C := D.C
  M := D.L.radius
  pos := D.pos
  nonneg := D.rpos.le
  hol := fun j _ hy _ _ hz hw => (D.profile j hy hz hw).1
  bound := fun j _ hy _ _ hz hw => (D.profile j hy hz hw).2
  decay j y hy z hz := by
    have hc := D.L.cost_pos
    have hg := D.L.gain_pos
    have hs := D.L.spos
    refine ⟨D.L.gain*(D.L.cost*((j:ℝ)+1))^(j+1)*D.L.small,by positivity,?_⟩
    have hi : Continuous (fun w : ℂ => D.C*((j:ℝ)+1)*‖w‖) := by fun_prop
    filter_upwards [hi.continuousAt.eventually_lt continuousAt_const
      (show D.C*((j:ℝ)+1)*‖(0:ℂ)‖ < 1 by simp)] with w hw
    have he := Law.profile_diff (D.valid hy hw.le) j ((D.scale j).trans hw.le)
    have ht := he.bound (tube_one (half_pos D.L.wpos)) (show ‖z‖ < 2 by linarith)
    rw [Law.scale,D.step,mul_pow] at ht
    exact ht.trans_eq (by ring)
public def far := max 1 (max D.C (max (2*D.L.size) (D.L.size/(D.L.radius-D.L.small))))
public def domain := {u : ℂ × Y | D.far < u.1.re ∧ u.2 ∈ J}
public def arg (u : ℂ × Y) := (u.2,u.1⁻¹)
public def velocity (u : State (ℂ × Y)) := D.L.field ((arg u.1,u.2.1),u.2.2)
public def input (u : ℂ × Y) := D.L.initial (arg u)
lemma one_le : 1 ≤ D.far := le_max_left _ _
lemma re_pos {u} (hu : u ∈ D.domain) : 0 < u.1.re :=
  zero_lt_one.trans (D.one_le.trans_lt hu.1)
lemma ne_zero {u} (hu : u ∈ D.domain) : u.1 ≠ 0 := fun he => by simpa [he] using D.re_pos hu
lemma arg_hol {u} (hu : u ∈ D.domain) : AnalyticAt ℂ arg u :=
  analyticAt_snd.prod (analyticAt_fst.inv (D.ne_zero hu))
lemma arg_good {u} (hu : u ∈ D.domain) : D.L.Valid (arg u) := by
  refine D.good _ hu.2 _ ?_
  rw [norm_inv,← div_eq_mul_inv,div_le_one (norm_pos_iff.mpr (D.ne_zero hu))]
  exact ((le_max_left _ _).trans (le_max_right _ _)).trans
    (hu.1.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
theorem stable : Stable D.velocity Prod.fst D.input D.domain D.L.radius D.L.size := by
  refine ⟨(isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
    (D.openJ.preimage continuous_snd), D.rpos,D.L.mpos,
    fun _ h => (D.arg_good h).hinitial.comp (D.arg_hol h),fun _ _ => analyticAt_fst,?_,?_,?_,?_⟩
  · intro u hu
    have he := D.re_pos hu
    have hr : 0 < D.L.radius-D.L.small := by
      have hp := D.L.spos
      linarith [D.L.radius_le,show 0 < 4*D.L.small*Real.exp (2*D.L.size) by positivity]
    have ht := hu.1
    simp only [far,max_lt_iff] at ht
    refine ⟨he,?_,(div_le_iff₀ he).mpr (by linarith [ht.2.2.1])⟩
    have hi := (D.arg_good hu).initial_le
    have hk : D.L.size/u.1.re < D.L.radius-D.L.small :=
      (div_lt_iff₀ he).mpr (by simpa [mul_comm] using (div_lt_iff₀ hr).mp ht.2.2.2)
    unfold input
    linarith
  · intro u hu t z hz
    exact ((D.arg_good hu).hol (tube_time D.L.wpos t) hz).comp_of_eq
      ((((D.arg_hol hu).comp_of_eq analyticAt_fst rfl).prod (analyticAt_fst.comp analyticAt_snd)).prod
        (analyticAt_snd.comp analyticAt_snd)) rfl
  · exact fun u hu t _ hz => (D.arg_good hu).bound (tube_time D.L.wpos t) hz
  exact fun u hu t _ _ hz hw => (D.arg_good hu).lip (tube_time D.L.wpos t) hz hw
end Data
end Hilbert16.Transfer.Slow
end
end -- module Hilbert16.Transfer.Slow.Data
section -- module Hilbert16.Transfer.Slow.Solution
noncomputable section
namespace Hilbert16.Transfer.Slow
open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
namespace Data
variable {J : Set Y} (D : Data J) {y : Y} {z w : ℂ}
variable [CompleteSpace Y] {q : ℂ} {u : ℂ × Y}
public def arc : ℂ × Y → Arc := D.stable.solution.choose
public def endpt (u : ℂ × Y) := D.arc u right
lemma arc_spec (h : u ∈ D.domain) : ‖D.arc u‖ < D.L.radius ∧
    ODE.step D.velocity Prod.fst D.input (u,D.arc u) = D.arc u :=
  D.stable.solution.choose_spec.2 u h
theorem endpt_hol (h : u ∈ D.domain) : AnalyticAt ℂ D.endpt u :=
  ((ContinuousMap.evalCLM ℂ right : Arc →L[ℂ] ℂ).analyticAt _).comp (D.stable.solution.choose_spec.1 u h)
theorem endpt_bound (h : u ∈ D.domain) : ‖D.endpt u‖ < D.L.radius :=
  ((D.arc u).norm_coe_le_norm _).trans_lt (D.arc_spec h).1
theorem endpt_eq {f : ℝ → ℂ} (h : u ∈ D.domain) (h₀ : f 0 = D.input u)
    (hb : ∀ t : Time, ‖f t‖ ≤ D.L.radius)
    (hd : ∀ t : Time, HasDerivAt f (-u.1*f t+D.velocity (u,clock t,f t)) (t:ℝ)) :
    D.endpt u = f 1 := by
  obtain ⟨hv,he⟩ := D.arc_spec h
  have ht := D.stable.compare (r := 0) h hv.le he h₀ hb (by simpa using hd) right
  simpa [endpt,right,sub_eq_zero] using ht
theorem endpt_actual (h : u ∈ D.domain) :
    ∃ f : ℝ → ℂ, f 0 = D.input u ∧ f 1 = D.endpt u ∧ ∀ t : Time,
      ‖f t‖ < D.L.radius ∧ HasDerivAt f (-u.1*f t+D.velocity (u,clock t,f t)) (t:ℝ) := by
  obtain ⟨hv,he⟩ := D.arc_spec h
  obtain ⟨f,hf,hd⟩ := D.stable.actual h hv.le he
  exact ⟨f,hf,(hd right).1,fun t => ⟨by rw [(hd t).1]; exact ((D.arc u).norm_coe_le_norm t).trans_lt hv,(hd t).2⟩⟩
theorem estimate (hu : (q,y) ∈ D.domain) {j : ℕ} (hs : D.family.scale j*‖q⁻¹‖ ≤ 1/2) (K : ℕ) :
    ‖D.endpt (q,y)-D.family.sum j K y (Complex.exp (-q)) q⁻¹‖ ≤
      8*D.L.radius*‖q‖*(1/2:ℝ)^(j+1) + 4*D.L.radius*Real.exp (-((K:ℝ)+1)*q.re) := by
  have hq := D.re_pos hu
  have h₁ : 1 ≤ q.re := D.one_le.trans hu.1.le
  have hnorm : 1 ≤ ‖q‖ := h₁.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hw : ‖Complex.exp (-q)‖ ≤ 1/2 := by
    rw [Complex.norm_exp,Complex.neg_re,Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp q.re])
  have hh : D.L.scale j (y,q⁻¹) ≤ 1/2 := (D.scale j).trans hs
  have hi : q*D.L.step (y,q⁻¹) = 1 := by rw [D.step]; exact mul_inv_cancel₀ (D.ne_zero hu)
  obtain ⟨hv,he⟩ := D.arc_spec hu
  have ht := Law.endpoint (D.arg_good hu) hq hi (hh.trans (by norm_num)) D.stable hu hv.le he (fun _ _ => rfl) rfl rfl
  have hz := D.family.approximate hu.2 hw hs K
  rw [Complex.norm_exp,Complex.neg_re,← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one,
    show ((K:ℝ)+1)*(-q.re) = -((K:ℝ)+1)*q.re by ring] at hz
  have hr := D.rpos
  have hsm := D.L.spos
  have hp := D.L.cost_pos
  have hs' := D.family.scale_pos j
  have hb : 0 ≤ D.L.scale j (y,q⁻¹) := by unfold Law.scale; positivity
  have h' : 6*D.L.small*‖q‖/q.re ≤ 6*D.L.radius*‖q‖ :=
    (div_le_self (by positivity) h₁).trans (by gcongr; exact D.L.small_le)
  have h'' : 2*D.L.radius ≤ 2*D.L.radius*‖q‖ := le_mul_of_one_le_right (by positivity) hnorm
  calc
    _ ≤ ‖D.endpt (q,y)-D.read j ((y,Complex.exp (-q)),q⁻¹)‖ +
      ‖D.read j ((y,Complex.exp (-q)),q⁻¹)-D.family.sum j K y (Complex.exp (-q)) q⁻¹‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 6*D.L.small*‖q‖/q.re*D.L.scale j (y,q⁻¹)^(j+1) +
      (2*D.L.radius*(D.family.scale j*‖q⁻¹‖)^(j+1)+4*D.L.radius*Real.exp (-((K:ℝ)+1)*q.re)) := add_le_add ht hz
    _ ≤ 6*D.L.radius*‖q‖*(1/2:ℝ)^(j+1) +
      (2*D.L.radius*‖q‖*(1/2:ℝ)^(j+1)+4*D.L.radius*Real.exp (-((K:ℝ)+1)*q.re)) := by gcongr
    _ = _ := by ring
end Data
end Hilbert16.Transfer.Slow
end
end -- module Hilbert16.Transfer.Slow.Solution
section -- module Hilbert16.Transfer.Slow.Optimal
noncomputable section
namespace Hilbert16.Transfer
open Set Filter Topology
variable {X : Type} {l : Filter X} {Q : X → ℂ}
lemma One.Domain.real (h : One.Domain l Q) : Tendsto (fun x => (Q x).re) l atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [h.cone.eventually_ge_atTop (max 0 b),h.large.eventually_ge_atTop (Real.exp 1)] with x hx hv
  have ht : 1 ≤ Real.log (2+‖Q x‖) := (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
  exact (le_max_right _ _).trans ((le_mul_of_one_le_right (le_max_left _ _) ht).trans
    ((le_div_iff₀ (by linarith)).mp hx))
namespace Slow
lemma scale_optimal {C a t : ℝ} (hc : 0 < C) (ha : 0 < a) (hs : a ≤ 1/(4*C)) (ht : 4*C ≤ t) :
    C*((⌊a*t⌋₊:ℝ)+1)*t⁻¹ ≤ 1/2 := by
  have ht' : 0 < t := by linarith
  have hf := Nat.floor_le (mul_pos ha ht').le
  have h₁ := (le_div_iff₀ (by positivity : 0 < 4*C)).mp hs
  rw [← div_eq_mul_inv,div_le_iff₀ ht']
  nlinarith only [mul_le_mul_of_nonneg_left hf hc.le,mul_le_mul_of_nonneg_right h₁ ht'.le,ht]
lemma half_optimal (a t : ℝ) : (1/2:ℝ)^(⌊a*t⌋₊+1) ≤ Real.exp (-a/2*t) := by
  have hp : (1:ℝ)/2 ≤ Real.exp (-1/2) := by linarith [Real.add_one_le_exp (-1/2)]
  refine (pow_le_pow_left₀ (by norm_num) hp _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_add,Nat.cast_one]
  linarith [Nat.lt_floor_add_one (a*t)]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
namespace Family
variable {J : Set Y} (F : Family J) {y : Y} {z w : ℂ}
public def columns : One.Columns Y := fun k v m y => if v = 0 then F.coeff k m y else 0
public def cutoff {ρ : ℝ} (hρ : 0 < ρ) : One.Cutoff ρ := One.Cutoff.choose hρ F.pref F.base
  (mul_nonneg F.nonneg (Real.exp_pos _).le) (mul_nonneg F.pos.le (Real.exp_pos _).le)
lemma columns_hol (k v m : ℕ) : AnalyticOnNhd ℂ (F.columns k v m) J := by
  unfold columns
  split_ifs
  · exact fun _ h => F.coeff_hol h _ _
  exact fun _ _ => analyticAt_const
lemma columns_bound {ρ : ℝ} (hρ : 0 < ρ) (k v m : ℕ) (hy : y ∈ J) :
    ‖F.columns k v m y‖ ≤ Gevrey.major (F.cutoff hρ).C (F.cutoff hρ).K m := by
  unfold columns
  split_ifs
  · exact F.coeff_bound hy _ _
  rw [norm_zero]
  exact Gevrey.major_nonneg (F.cutoff hρ).prefactor (F.cutoff hρ).base m
theorem frozen (Q : X → ℂ) (u : X → Y) (K : ℕ) (a : ℝ) (x : X) :
    One.rows 1 Q (One.frozen a Q (fun v i k x => F.columns v i k (u x))) K x =
      F.sum ⌊a*‖Q x‖⌋₊ K (u x) (Complex.exp (-Q x)) (Q x)⁻¹ := by
  rw [F.sum_eq]
  simp only [One.rows,One.row,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,mul_one,Expansion.weight]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_nat_mul]
  push_cast
  rw [neg_mul,mul_neg]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp [One.frozen,One.Cutoff.frozen,One.Cutoff.term,columns,Gevrey.sum,div_eq_mul_inv,inv_pow]
  · intro i _ hi
    simp [One.frozen,One.Cutoff.frozen,One.Cutoff.term,columns,Gevrey.sum,hi]
  simp
end Family
namespace Data
variable {J : Set Y} (D : Data J) {y : Y} {z w : ℂ}
variable [CompleteSpace Y] {u : X → Y}
omit [CompleteSpace Y] in
lemma far_eventually (h : One.Domain l Q) (hu : ∀ᶠ x in l, u x ∈ J) :
    ∀ᶠ x in l, (Q x,u x) ∈ D.domain := (h.real.eventually_gt_atTop D.far).and hu
theorem approximates (h : One.Domain l Q) (hu : ∀ᶠ x in l, u x ∈ J) :
    One.Approximates l 1 Q (fun v i k x => D.family.columns v i k (u x)) (fun x => D.endpt (Q x,u x)) := by
  intro K
  have hp := D.pos
  have hr := D.rpos
  refine ⟨0,?_⟩
  filter_upwards [(eventually_lt_nhds (by positivity : 0 < 1/(4*D.C))).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with a ha ha'
  change 0 < a at ha'
  have hc : 0 < a/4 := by positivity
  refine ⟨8*D.L.radius,a/4,hc,?_⟩
  filter_upwards [D.far_eventually h hu,h.large.eventually_ge_atTop (4*D.C),
    h.large.eventually (Defects.poly_exp 1 1 hc)] with x hx hi he
  simp only [one_mul,pow_one] at he
  simp only [Pi.sub_apply,pow_zero,mul_one,one_mul,D.family.frozen]
  have hw : D.family.scale ⌊a*‖Q x‖⌋₊ * ‖(Q x)⁻¹‖ ≤ 1/2 := by
    rw [norm_inv]
    exact scale_optimal hp ha' ha.le hi
  have hv := mul_le_mul he (half_optimal a ‖Q x‖) (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_add,show a/4*‖Q x‖ + -a/2*‖Q x‖ = -(a/4)*‖Q x‖ by ring] at hv
  refine (D.estimate hx hw K).trans ?_
  rw [mul_add,add_comm (8*D.L.radius*Real.exp (-((K:ℝ)+1)*(Q x).re)),mul_assoc (8*D.L.radius)]
  exact add_le_add (mul_le_mul_of_nonneg_left hv (by positivity)) (by gcongr; norm_num)
end Data
end Slow
end Hilbert16.Transfer
end
end -- module Hilbert16.Transfer.Slow.Optimal
section -- module Hilbert16.Transfer.Slow.Model
noncomputable section
namespace Hilbert16.Transfer.Slow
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
  g := D.family.columns
  E := fun _ => D.family.cutoff hp
  background := hb
  affine := ha
  analytic := fun k v _ m => D.family.columns_hol k v m
  bound := fun k v _ m _ hy => D.family.columns_bound hp k v m hy
  endpoint u Q h hu := by
    obtain ⟨_,hs,_,hu⟩ := hu
    have ht := hu.mono fun _ hx => hs hx
    exact ⟨⟨D.L.radius,(D.far_eventually h ht).mono fun _ hx => ⟨D.endpt_hol hx,(D.endpt_bound hx).le⟩⟩,
      D.approximates h ht⟩
theorem certified [l.NeBot] : ∃ T : Tree n Y (n+1),
    T.root = (D.model hr hc hp ha hb).value ∧ L.Certified bg J T le_rfl ∧
    ∀ᶠ A in atTop, L.HoloAll A bg J T.root :=
  (D.model hr hc hp ha hb).certified
end Data
end Hilbert16.Transfer.Slow
end
end -- module Hilbert16.Transfer.Slow.Model
section -- module Hilbert16.Transfer.Slow.Germ
noncomputable section
namespace Hilbert16.Transfer.Slow
open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma compact_margin {X : Type} [PseudoMetricSpace X] {S : Set X} {P : X → Prop}
    (hS : IsCompact S) (h : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, P y) :
    ∃ d > (0:ℝ), ∀ x ∈ S, ∀ y, dist y x ≤ d → P y := by
  obtain ⟨d,hd,h'⟩ := hS.exists_cthickening_subset_open (isOpen_interior (s := {y | P y}))
    (fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx))
  exact ⟨d,hd,fun x hx y hy => interior_subset (h' (mem_cthickening_of_dist_le y x d S hx hy))⟩
lemma slope_lip {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {f : P × ℂ → ℂ} {p : P} {R M : ℝ}
    (h : ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ f (p,z) ∧ ‖slope f (p,z)‖ ≤ M)
    {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) : ‖f (p,z)-f (p,w)‖ ≤ M*‖z-w‖ := by
  refine (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (fun _ ht => (slope_deriv (h _ (mem_closedBall_zero_iff.mp ht)).1).differentiableAt)
    (fun t ht => ?_) (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hz)
  obtain ⟨hv,he⟩ := h _ (mem_closedBall_zero_iff.mp ht)
  rwa [(slope_deriv hv).deriv]
theorem exists_data {y₀ : Y} {g : Phase (Y × ℂ) → ℂ} {a : Y × ℂ → ℂ}
    (hg : ∀ t : Time, AnalyticAt ℂ g (((y₀,0),clock t),0))
    (ha : AnalyticAt ℂ a (y₀,0)) (ha₀ : a (y₀,0) = 0) :
    ∃ d : ℝ, 0 < d ∧ ∃ D : Data (ball y₀ d), D.L.field = g ∧ D.L.initial = a := by
  let sp := fun t : Time => ((((y₀,0),clock t),0) : Phase (Y × ℂ))
  have hc : IsCompact (range sp) := isCompact_range ((continuous_const.prodMk clock.continuous).prodMk continuous_const)
  let N := fun u => ‖g u‖ + ‖slope g u‖ + ‖slope (slope g) u‖
  have hv (u) (h : AnalyticAt ℂ g u) : ContinuousAt N u :=
    (h.continuousAt.norm.add (slope_hol h).continuousAt.norm).add (slope_hol (slope_hol h)).continuousAt.norm
  have hj (u) (hu : u ∈ range sp) : AnalyticAt ℂ g u := by obtain ⟨t,rfl⟩ := hu; exact hg t
  obtain ⟨m,hm⟩ := hc.exists_bound_of_continuousOn (fun u hu => (hv u (hj u hu)).continuousWithinAt)
  let M := |m| + 1
  have kp : 0 < M := by unfold M; positivity
  have ht (u) (hu : u ∈ range sp) : ∀ᶠ w in 𝓝 u, AnalyticAt ℂ g w ∧ N w ≤ M := by
    have he : N u < M := by unfold M; linarith [le_abs_self m,(le_abs_self _).trans (hm u hu)]
    exact (hj u hu).eventually_analyticAt.and (((hv u (hj u hu)).eventually_lt continuousAt_const he).mono (fun _ h => h.le))
  obtain ⟨R,hR,h⟩ := compact_margin hc ht
  let r := R/(1+4*Real.exp (2*M))
  have hr : 0 < r := by unfold r; positivity
  let L : Law (Y × ℂ) := {
    initial := a, step := Prod.snd, field := g, radius := R, size := M, width := min R 1, small := r
    wpos := lt_min hR one_pos, wle := min_le_right _ _, spos := hr, mpos := kp.le
    radius_le := by unfold r; apply le_of_eq; field_simp }
  have hb : ‖a (y₀,0)‖ < r := by simpa [ha₀] using hr
  obtain ⟨e,he,h₀⟩ := Metric.eventually_nhds_iff.mp
    (ha.eventually_analyticAt.and (ha.continuousAt.norm.eventually_lt continuousAt_const hb))
  let d := min R (e/2)
  have hd : 0 < d := lt_min hR (half_pos he)
  let C := max L.cost d⁻¹
  have hgood (y : Y) (hy : y ∈ ball y₀ d) (w : ℂ) (hw : C*‖w‖ ≤ 1) : L.Valid (y,w) := by
    have hw' : ‖w‖ ≤ d := by
      have hk := (mul_le_mul_of_nonneg_right (le_max_right L.cost d⁻¹) (norm_nonneg w)).trans hw
      rwa [← div_eq_inv_mul,div_le_one hd] at hk
    have hu : dist (y,w) (y₀,0) ≤ d := by rw [Prod.dist_eq,dist_zero_right]; exact max_le hy.le hw'
    have ha' := h₀ (hu.trans_lt ((min_le_right _ _).trans_lt (half_lt_self he)))
    have h' (s : ℂ) (hs : s ∈ tube L.width) (z : ℂ) (hz : ‖z‖ ≤ R) :
        AnalyticAt ℂ g (((y,w),s),z) ∧ ‖g (((y,w),s),z)‖ ≤ M ∧
          ‖slope g (((y,w),s),z)‖ ≤ M ∧ ‖slope (slope g) (((y,w),s),z)‖ ≤ M := by
      obtain ⟨t,ht⟩ := mem_iUnion.mp hs
      have hv' : dist (((y,w),s),z) (sp t) ≤ R := by
        unfold sp
        rw [Prod.dist_eq,Prod.dist_eq,dist_zero_right]
        exact max_le (max_le (hu.trans (min_le_left _ _)) (ht.le.trans (min_le_left _ _))) hz
      obtain ⟨hg',hn⟩ := h _ (mem_range_self t) _ hv'
      have h₁ := norm_nonneg (g (((y,w),s),z))
      have h₂ := norm_nonneg (slope g (((y,w),s),z))
      have h₃ := norm_nonneg (slope (slope g) (((y,w),s),z))
      unfold N at hn
      exact ⟨hg',by linarith,by linarith,by linarith⟩
    refine ⟨fun hs hz => (h' _ hs _ hz).1,analyticAt_snd,ha'.1,ha'.2.le,
      fun hs hz => (h' _ hs _ hz).2.1,fun hs hz => (h' _ hs _ hz).2.2.1,?_,?_⟩
    · exact fun hs hz hw => slope_lip (fun _ hv => ⟨(h' _ hs _ hv).1,(h' _ hs _ hv).2.2.1⟩) hz hw
    exact fun hs hz hw => slope_lip (fun _ hv => ⟨slope_hol (h' _ hs _ hv).1,(h' _ hs _ hv).2.2.2⟩) hz hw
  exact ⟨d,hd,⟨isOpen_ball,L,C,le_max_left _ _,rfl,hgood⟩,rfl,rfl⟩
end Hilbert16.Transfer.Slow
end
end -- module Hilbert16.Transfer.Slow.Germ
section -- module Hilbert16.Transfer.Layer.Rotate
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
public abbrev Space (P : Type) := P × ℂ × ℂ
public def flow (q : ℂ) (x : Space P) (t : ℂ) := (x.1,x.2.1*Complex.exp (-q*t),x.2.2*Complex.exp (q*t))
public def dir (x : Space P) : Space P := (0,-x.2.1,x.2.2)
public def lie (f : Space P → ℂ) (x : Space P) := fderiv ℂ f x (dir x)
public def rotate : Space P →L[ℂ] C(Time,Space P) := LinearMap.mkContinuous {
  toFun := fun x => ⟨fun t => (x.1,x.2.1*reverse t,x.2.2*circle t),
    continuous_const.prodMk ((continuous_const.mul reverse.continuous).prodMk (continuous_const.mul circle.continuous))⟩
  map_add' := fun _ _ => ContinuousMap.ext fun _ => by simp [add_mul]
  map_smul' := fun _ _ => ContinuousMap.ext fun _ => by simp [mul_assoc]
} 1 (by
  intro x
  rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg _)]
  intro t
  change max ‖x.1‖ (max ‖x.2.1*reverse t‖ ‖x.2.2*circle t‖) ≤ max _ (max _ _)
  rw [norm_mul,norm_mul,reverse_norm,circle_norm,mul_one,mul_one])
lemma rotate_apply (x : Space P) (t : Time) : rotate x t = (x.1,x.2.1*reverse t,x.2.2*circle t) := rfl
lemma flow_rotate (x : Space P) (t : Time) : flow turn x t = rotate x t := by
  rw [rotate_apply,circle,reverse,wave_apply,wave_apply]; rfl
omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
@[simp] lemma flow_zero (q : ℂ) (x : Space P) : flow q x 0 = x := by simp [flow]
omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
@[simp] lemma flow_turn (x : Space P) : flow turn x 1 = x := by
  simp [flow,turn,Complex.exp_neg,Complex.exp_two_pi_mul_I]
lemma flow_deriv (q : ℂ) (x : Space P) (t : ℂ) :
    HasDerivAt (flow q x) (q • dir (flow q x t)) t := by
  refine ((hasDerivAt_const t x.1).prodMk
    (((((hasDerivAt_id' t).const_mul (-q)).cexp).const_mul x.2.1).prodMk
    ((((hasDerivAt_id' t).const_mul q).cexp).const_mul x.2.2))).congr_deriv ?_
  simp [dir,flow,mul_comm,mul_left_comm]
lemma along {q : ℂ} {x : Space P} {t : ℝ} {f : Space P → ℂ} (h : AnalyticAt ℂ f (flow q x t)) :
    HasDerivAt (fun t : ℝ => f (flow q x t)) (q*lie f (flow q x t)) t := by
  have hv := h.differentiableAt.hasFDerivAt.comp_hasDerivAt _ (flow_deriv q x t)
  exact (hv.comp_of_eq t (ofReal_deriv t) rfl).congr_deriv (by simp [lie])
public def read (f : Space P → ℂ) (x : Space P) : Arc := substitute f (rotate x)
public def mean (b : Arc) (f : Space P → ℂ) (x : Space P) := integral (b*read f x)
public def avg (f : Space P → ℂ) := mean 1 f
public def raw (f : Space P → ℂ) := mean (turn • ramp) f
public def solve (f : Space P → ℂ) := raw f-avg (raw f)
variable {b : Arc} {f : Space P → ℂ} {x : Space P} (h : ∀ t : Time, AnalyticAt ℂ f (rotate x t))
include h
lemma read_eq (t : Time) : read f x t = f (rotate x t) := substitute_apply (fun t => (h t).continuousAt) t
lemma read_hol : AnalyticAt ℂ (read f) x :=
  (substitution h).1.comp (rotate.analyticAt x)
lemma mean_hol : AnalyticAt ℂ (mean b f) x :=
  (integral.analyticAt _).comp (analyticAt_const.mul (read_hol h))
lemma read_deriv (v : Space P) (t : Time) : fderiv ℂ (read f) x v t = fderiv ℂ f (rotate x t) (rotate v t) := by
  have he := (substitution h).1.differentiableAt.hasFDerivAt.comp x (rotate (P := P)).hasFDerivAt
  change fderiv ℂ (substitute f ∘ rotate) x v t = _
  rw [he.fderiv,ContinuousLinearMap.comp_apply,substitution_deriv h]
lemma mean_deriv (v : Space P) :
    fderiv ℂ (mean b f) x v = integral (b*(fderiv ℂ (read f) x v)) := by
  have hj := (read_hol h).differentiableAt.hasFDerivAt.const_mul b
  have hh := (integral.hasFDerivAt.comp x hj).fderiv
  exact DFunLike.congr_fun hh v
lemma orbit_deriv (t : Time) :
    HasDerivAt (fun s : ℝ => f (flow turn x s)) ((turn • fderiv ℂ (read f) x (dir x)) t) (t:ℝ) := by
  refine (along (q := turn) (x := x) (by rw [flow_rotate]; exact h t)).congr_deriv ?_
  rw [flow_rotate,ContinuousMap.smul_apply,smul_eq_mul,read_deriv h]
  simp [lie,rotate_apply,dir]
lemma avg_lie : lie (avg f) x = 0 := by
  have he := integral_FTC (orbit_deriv h)
  simp only [map_smul,smul_eq_mul,Complex.ofReal_zero,Complex.ofReal_one,flow_zero,flow_turn,sub_self] at he
  rw [lie,avg,mean_deriv h,one_mul]
  exact (mul_eq_zero.mp he).resolve_left turn_ne
lemma raw_lie : lie (raw f) x = f x-avg f x := by
  let g := fun t : ℝ => ((t:ℂ)-1/2)*f (flow turn x t)
  let v := read f x + (turn • ramp)*fderiv ℂ (read f) x (dir x)
  have hd (t : Time) : HasDerivAt g (v t) (t:ℝ) := by
    refine (((ofReal_deriv t).sub_const (1/2)).mul (orbit_deriv h t)).congr_deriv ?_
    rw [flow_rotate,← read_eq h]
    change 1*_ + ramp t*(turn*_) = _ + (turn*ramp t)*_
    ring
  have hh := integral_FTC hd
  simp only [v,g,map_add,Complex.ofReal_zero,Complex.ofReal_one,flow_zero,flow_turn] at hh
  rw [lie,raw,mean_deriv h,avg,mean,one_mul]
  linear_combination hh
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Rotate
section -- module Hilbert16.Transfer.Layer.Fibres
noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
public structure Good (a b : ℂ) : Prop where
  lhs : ‖a‖ < 2
  rhs : ‖b‖ < 2
  both : ‖a*b‖ < 2
variable {p : P} {M N : ℝ} {f g : Space P → ℂ} {a b : ℂ}
lemma Good.unit (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : Good a b :=
  ⟨ha.trans_lt (by norm_num),hb.trans_lt (by norm_num),by
    rw [norm_mul]; exact ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb).trans_lt (by norm_num)⟩
lemma Good.one (hb : ‖b‖ < 2) : Good 1 b := ⟨by norm_num,hb,by simpa using hb⟩
lemma Good.base (h : Good a b) : Good 1 (a*b) := .one h.both
lemma rotate_prod (a b : ℂ) (t : Time) : (a*reverse t)*(b*circle t) = a*b := by
  rw [mul_mul_mul_comm,reverse_circle,mul_one]
lemma Good.rotate (h : Good a b) (t : Time) : Good (a*reverse t) (b*circle t) :=
  ⟨by simpa using h.lhs,by simpa using h.rhs,by rw [rotate_prod]; exact h.both⟩
public structure Fibre (p : P) (M : ℝ) (f : Space P → ℂ) : Prop where
  hol : ∀ {a b}, Good a b → AnalyticAt ℂ f (p,a,b)
  bound : ∀ {a b}, Good a b → ‖f (p,a,b)‖ ≤ M
lemma read_congr {x : Space P} (h : ∀ t, AnalyticAt ℂ f (rotate x t)) (u : Arc)
    (he : ∀ t, f (rotate x t) = u t) : read f x = u :=
  ContinuousMap.ext fun t => (read_eq h t).trans (he t)
lemma read_sub {x : Space P} (h : ∀ t, AnalyticAt ℂ f (rotate x t))
    (k : ∀ t, AnalyticAt ℂ g (rotate x t)) : read (f-g) x = read f x-read g x :=
  read_congr (fun t => (h t).sub (k t)) _ fun t => by rw [ContinuousMap.sub_apply,read_eq h,read_eq k]; rfl
lemma mean_sub {x : Space P} {v : Arc} (h : ∀ t, AnalyticAt ℂ f (rotate x t))
    (k : ∀ t, AnalyticAt ℂ g (rotate x t)) : mean v (f-g) x = mean v f x-mean v g x := by
  rw [mean,read_sub h k,mul_sub,map_sub]; rfl
lemma constant {f : ℝ → ℂ} (h : ∀ t : Time, HasDerivAt f 0 (t:ℝ)) (t : Time) : f t = f 0 := by
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (t:ℝ)) (f := f)
    (f' := fun _ => (0:ℂ)) (fun s hs => by
      rw [uIcc_of_le t.2.1] at hs
      exact h ⟨s,hs.1,hs.2.trans t.2.2⟩) intervalIntegrable_const
  simpa [sub_eq_zero] using hd.symm
namespace Fibre
variable (h : Fibre p M f)
include h
lemma nonneg : 0 ≤ M := (norm_nonneg _).trans (h.bound (Good.one (b := 0) (by norm_num)))
lemma sub (k : Fibre p N g) : Fibre p (M+N) (f-g) :=
  ⟨fun h' => (h.hol h').sub (k.hol h'),fun h' => (norm_sub_le _ _).trans (add_le_add (h.bound h') (k.bound h'))⟩
lemma spin (hs : Good a b) (t : Time) : AnalyticAt ℂ f (rotate (p,a,b) t) := h.hol (hs.rotate t)
lemma weighted (v : Arc) (hv : ∀ t, ‖v t‖ ≤ N) : Fibre p (N*M) (mean v f) := by
  refine ⟨fun hs => mean_hol (h.spin hs),fun hs => ?_⟩
  have hn := (norm_nonneg _).trans (hv left)
  refine (integral_bound _).trans ((ContinuousMap.norm_le _ (mul_nonneg hn h.nonneg)).mpr fun t => ?_)
  rw [ContinuousMap.mul_apply,read_eq (h.spin hs),norm_mul]
  exact mul_le_mul (hv t) (h.bound (hs.rotate t)) (norm_nonneg _) hn
lemma average : Fibre p M (avg f) := by
  simpa [avg] using h.weighted 1 (N := 1) (by simp)
lemma primitive : Fibre p (8*M) (raw f) := by
  refine h.weighted _ (fun t => ?_)
  rw [ContinuousMap.smul_apply,norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_ramp t)).trans norm_turn
lemma inverse : Fibre p (16*M) (solve f) := by
  rw [show 16*M=8*M+8*M by ring]
  exact h.primitive.sub h.primitive.average
lemma invariant {q : ℂ} (hs : ∀ t : Time, Good (a*Complex.exp (-q*t)) (b*Complex.exp (q*t))) (t : Time) :
    avg f (flow q (p,a,b) t) = avg f (p,a,b) := by
  have hd (w : Time) : HasDerivAt (fun s : ℝ => avg f (flow q (p,a,b) s)) 0 (w:ℝ) := by
    have hi := along (q := q) (x := (p,a,b)) (t := w) (h.average.hol (hs w))
    have he : lie (avg f) (flow q (p,a,b) w) = 0 := avg_lie (h.spin (hs w))
    rwa [he,mul_zero] at hi
  simpa using constant hd t
lemma stationary (hs : Good a b) (t : Time) : avg f (rotate (p,a,b) t) = avg f (p,a,b) := by
  rw [← flow_rotate]
  refine h.invariant (fun w => ?_) t
  simpa [circle,reverse,wave_apply] using hs.rotate w
lemma idempotent (hs : Good a b) : avg (avg f) (p,a,b) = avg f (p,a,b) := by
  have he : read (avg f) (p,a,b) = ContinuousMap.const Time (avg f (p,a,b)) :=
    read_congr (h.average.spin hs) _ (h.stationary hs)
  change integral (1*_) = _
  rw [he,one_mul,integral_const]
lemma solve_avg (hs : Good a b) : avg (solve f) (p,a,b) = 0 := by
  rw [avg,solve,mean_sub (h.primitive.spin hs) (h.primitive.average.spin hs)]
  exact sub_eq_zero.mpr (h.primitive.idempotent hs).symm
lemma solve_lie (hs : Good a b) : lie (solve f) (p,a,b) = f (p,a,b)-avg f (p,a,b) := by
  rw [lie,solve,fderiv_sub (h.primitive.hol hs).differentiableAt (h.primitive.average.hol hs).differentiableAt,sub_apply]
  change lie (raw f) _ - lie (avg (raw f)) _ = _
  rw [avg_lie (h.primitive.spin hs),raw_lie (h.spin hs),sub_zero]
lemma solve_sub (k : Fibre p N g) (hs : Good a b) :
    solve (f-g) (p,a,b) = solve f (p,a,b)-solve g (p,a,b) := by
  have hr {a b} (ht : Good a b) : raw (f-g) (p,a,b) = raw f (p,a,b)-raw g (p,a,b) :=
    mean_sub (h.spin ht) (k.spin ht)
  have hp : read (raw (f-g)) (p,a,b) = read (raw f) (p,a,b)-read (raw g) (p,a,b) := by
    refine read_congr ((h.sub k).primitive.spin hs) _ (fun t => ?_)
    rw [ContinuousMap.sub_apply,read_eq (h.primitive.spin hs),read_eq (k.primitive.spin hs)]
    exact hr (hs.rotate t)
  simp only [solve,Pi.sub_apply,avg,mean,one_mul,hr hs,hp,map_sub]
  ring
end Fibre
end Hilbert16.Transfer.Layer
end
end -- module Hilbert16.Transfer.Layer.Fibres
end
namespace H16_SM
open scoped Classical Topology
public def m21 : Prop := type_of% @Hilbert16.Transfer.Slow.Data.scale
end H16_SM
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := H16CutA → H16_SM.m21
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → H16_SM.m5 → H16_SM.m6 → H16_SM.m7 → H16_SM.m8 → H16_SM.m9 → H16_SM.m10 → H16_SM.m11 → H16_SM.m12 → H16_SM.m13 → H16_SM.m14 → H16_SM.m15 → H16_SM.m16 → H16_SM.m17 → H16_SM.m18 → H16_SM.m19 → H16_SM.m20 → H16_SM.m21 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 => h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 (h1 hc)
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
