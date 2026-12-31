import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); v2[19] wrapped on R_A. -/
section
variable [_ca : H16CutA]
section -- module Hilbert16.Interior.Straightening
namespace Hilbert16.Interior.Root
open Set Filter Function Diagonal
open scoped Topology
noncomputable section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
  {r : Fin n → ℚ} {l : ℚ} {f : Space P n × ℝ → ℝ} {p : P} {z₀ : ℝ}
public structure Normal (r : Fin n → ℚ) (l : ℚ) (f : Space P n × ℝ → ℝ) (p : P) (z₀ : ℝ) where
  root : Change f (p,0) z₀
  clock : Correction r l root.b p
theorem normalize [CompleteSpace P] (r : Fin n → ℚ) (l : ℚ)
    (ha : AnalyticAt ℝ f ((p,0),z₀)) (h₀ : f ((p,0),z₀) = 0) (hn : slope f ((p,0),z₀) ≠ 0) :
    Nonempty (Normal r l f p z₀) := by
  obtain ⟨D⟩ := linearize ha h₀ hn
  obtain ⟨C⟩ := correction r l D.hb D.simple
  exact ⟨⟨D,C⟩⟩
namespace Normal
variable (A : Normal r l f p z₀)
public def force (w : Space P n × ℝ) :=
  A.root.force (vector r) (A.clock.inv w.1,w.2) / A.root.b (A.clock.inv w.1)
public def independent (w : (Space P n × ℝ) × ℝ) := A.force w.1 * w.2
public def coupled (w : Space P n × ℝ) := A.force w * A.clock.unit (A.clock.inv w.1)
theorem analytic_force : AnalyticAt ℝ A.force ((p,0),0) := by
  have hi : AnalyticAt ℝ (fun w : Space P n × ℝ => A.clock.inv w.1) ((p,0),0) :=
    A.clock.analytic_inv.comp_of_eq analyticAt_fst rfl
  have hg := A.root.analytic_force (vector r) (analytic_vector r (p,0))
  exact (hg.comp_of_eq (hi.prod analyticAt_snd) (Prod.ext A.clock.anchor rfl)).div
    (A.root.hb.comp_of_eq hi A.clock.anchor) (by simpa [A.clock.anchor] using A.root.simple)
theorem analytic_independent (u : ℝ) : AnalyticAt ℝ A.independent (((p,0),0),u) :=
  (A.analytic_force.comp_of_eq analyticAt_fst rfl).mul analyticAt_snd
theorem analytic_coupled : AnalyticAt ℝ A.coupled ((p,0),0) :=
  A.analytic_force.mul ((A.clock.analytic_unit.comp_of_eq A.clock.analytic_inv A.clock.anchor
    ).comp_of_eq analyticAt_fst rfl)
theorem zero : ∀ᶠ a in 𝓝 p, ∀ v u, A.independent (((a,0),v),u) = 0 ∧ A.coupled ((a,0),v) = 0 := by
  have ht : Tendsto (fun a : P => (a,0)) (𝓝 p) (𝓝 ((p,0):Space P n)) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.eventually A.clock.left] with a ha v u
  rw [warp_zero] at ha
  simp [independent,coupled,force,ha,A.root.force_zero (vector r) (vector_zero r a)]
public def coordinates (w : Space P n × ℝ) := (warp r A.clock.g w.1,A.root.ψ w)
public structure At (w : Space P n × ℝ) : Prop where
  regular : A.clock.At w.1
  analytic : AnalyticAt ℝ A.root.ψ w
  force_eq : A.coupled (A.coordinates w) = A.independent (A.coordinates w,A.clock.unit w.1)
  velocity : ∀ a : ℝ,
    fderiv ℝ A.root.ψ w (vector r w.1,a*f w) =
      A.clock.rate w.1 * (a*A.clock.unit w.1*A.root.ψ w + A.coupled (A.coordinates w))
theorem near : ∀ᶠ w in 𝓝 ((p,0),z₀), A.At w := by
  filter_upwards [A.root.hψ.eventually_analyticAt,A.root.transport (vector r),
    continuousAt_fst.tendsto.eventually A.clock.near] with w ha ht hc
  refine ⟨hc,ha,by simp [coupled,independent,coordinates,hc.left],fun a => ?_⟩
  have hs := hc.positive.ne'
  have hn := hc.nonzero
  rw [ht a]
  simp only [coupled,coordinates,force,hc.left,hc.factor]
  field_simp
public def state (x : Space P n) (y : ℝ → ℝ) (t : ℝ) := A.root.ψ (monomials r x t,y t)
theorem motion {x : Space P n} {y : ℝ → ℝ} {t a : ℝ}
    (h : A.At (monomials r x t,y t)) (hd : HasDerivAt y (a*f (monomials r x t,y t)) t) :
    HasDerivAt (A.state x y) (A.clock.rate (monomials r x t) *
      (a*A.clock.unit (monomials r x t)*A.state x y t +
        A.coupled (monomials r x (A.clock.time x t),A.state x y t))) t := by
  have hh := h.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt t ((monomial_deriv r x t).prodMk hd)
  rw [h.velocity a] at hh
  simp only [coordinates,warp_monomials] at hh
  exact hh
end Normal
end
end Hilbert16.Interior.Root
end -- module Hilbert16.Interior.Straightening
section -- module Hilbert16.Interior.RootAction
namespace Hilbert16.Interior
open Set Filter Function Diagonal
open scoped Topology
noncomputable section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
  {r : Fin n → ℚ} {l : ℚ} {b : Space P n → ℝ} {p : P}
namespace Diagonal.Correction
variable (C : Correction r l b p) (x : Space P n)
public def action (k t : ℝ) := k*Real.exp ((l:ℝ)*C.time x t)
public def gamma (σ B t : ℝ) := σ*C.invariant B x t / (l:ℝ)
public def denominator (u : Space P n) := (l:ℝ)*C.H (zeroProfiles u)*Real.exp ((l:ℝ)*C.g u)
public def ratio (u : Space P n) := C.R u/C.denominator u
theorem action_positive {k : ℝ} (hk : 0 < k) (t : ℝ) : 0 < C.action x k t :=
  mul_pos hk (Real.exp_pos _)
theorem action_deriv {t : ℝ} (h : C.At (monomials r x t)) (k : ℝ) :
    HasDerivAt (C.action x k) ((l:ℝ)*C.action x k t*C.rate (monomials r x t)) t :=
  ((((C.time_deriv h).const_mul (l:ℝ)).exp).const_mul k).congr_deriv (by unfold action; ring)
theorem gamma_constant {s t : ℝ} (hst : s < t) (h : ∀ u ∈ Icc s t, C.At (monomials r x u))
    (σ B : ℝ) : ∀ u ∈ Icc s t, C.gamma x σ B u = C.gamma x σ B s := by
  intro u hu
  unfold gamma
  rw [C.constant hst h B u hu]
theorem base_eq {B σ k : ℝ} (hc : σ*k = B*C.H (zeroProfiles x)) (t : ℝ) :
    B*Real.exp ((l:ℝ)*t)*C.denominator (monomials r x t) = (l:ℝ)*σ*C.action x k t := by
  simp only [denominator,show zeroProfiles (monomials r x t) = zeroProfiles x from rfl,action,time,
    mul_add,Real.exp_add]
  linear_combination -(l:ℝ)*Real.exp ((l:ℝ)*t)*Real.exp ((l:ℝ)*C.g (monomials r x t))*hc
theorem invariant_eq {B σ : ℝ} (hl : l ≠ 0) (hs : σ^2=1) (t : ℝ) :
    C.invariant B x t = (l:ℝ)*σ*C.gamma x σ B t := by
  have hl' : (l:ℝ) ≠ 0 := by exact_mod_cast hl
  unfold gamma
  field_simp
  rw [hs]
  simp
theorem unit_eq {B σ k : ℝ} (hl : l ≠ 0) (hs : σ^2 = 1) (hc : σ*k = B*C.H (zeroProfiles x)) (t : ℝ) :
    B*Real.exp ((l:ℝ)*t)*C.unit (monomials r x t) =
      (l:ℝ)*σ*(C.action x k t + C.gamma x σ B t) := by
  change B*Real.exp ((l:ℝ)*t)*(C.denominator _ + C.R _) = _
  rw [mul_add,C.base_eq x hc]
  change _ + C.invariant B x t = _
  rw [C.invariant_eq x hl hs,mul_add]
theorem ratio_eq {B σ k : ℝ} (hl : l ≠ 0) (hs : σ^2=1) (hk : 0 < k)
    (hc : σ*k = B*C.H (zeroProfiles x)) (t : ℝ) :
    C.gamma x σ B t / C.action x k t = C.ratio (monomials r x t) := by
  have he : (l:ℝ)*σ ≠ 0 := by
    apply mul_ne_zero (by exact_mod_cast hl)
    intro h
    simp [h] at hs
  have hb := C.base_eq x hc t
  have hne : B*Real.exp ((l:ℝ)*t) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hb
    exact (mul_ne_zero he (C.action_positive x hk t).ne') hb.symm
  rw [← mul_div_mul_left _ _ he,← C.invariant_eq x hl hs,← hb,invariant,mul_div_mul_left _ _ hne]
  rfl
theorem small_ratio (hl : l ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (p,0), |C.ratio w| < ε := by
  have hz := (C.shifted hl).self_of_nhds.2
  have hn := C.near.self_of_nhds.nonzero
  change C.denominator (p,0) + C.R (p,0) ≠ 0 at hn
  rw [hz,add_zero] at hn
  have ha : AnalyticAt ℝ C.denominator (p,0) :=
    (analyticAt_const.mul (C.analytic_H.comp_of_eq (analyticAt_fst.prod analyticAt_const) rfl)).mul
      (analyticAt_const.mul C.analytic_g).rexp'
  have hr : AnalyticAt ℝ C.ratio (p,0) := C.analytic_R.div ha hn
  exact hr.continuousAt.abs (Iio_mem_nhds (by simpa [ratio,hz] using hε))
end Diagonal.Correction
namespace Root.Normal
variable {f : Space P n × ℝ → ℝ} {z₀ : ℝ} (A : Normal r l f p z₀)
/-- The root equation in action time, multiplied by the derivative
of action with respect to logarithmic time. -/
theorem action_motion {x : Space P n} {y : ℝ → ℝ} {B σ k t : ℝ} (hl : l ≠ 0)
    (hs : σ^2 = 1) (hk : 0 < k) (hc : σ*k = B*A.clock.H (zeroProfiles x))
    (h : A.At (monomials r x t,y t))
    (hd : HasDerivAt y (B*Real.exp ((l:ℝ)*t)*f (monomials r x t,y t)) t) :
    let w := A.clock.action x k t
    let γ := A.clock.gamma x σ B t
    let g := A.coupled (monomials r x (A.clock.time x t),A.state x y t)/(l:ℝ)
    HasDerivAt (A.state x y)
      (deriv (A.clock.action x k) t * (σ*(1+γ/w)*A.state x y t + g/w)) t := by
  have hn : (l:ℝ) ≠ 0 := by exact_mod_cast hl
  have hw := (A.clock.action_positive x hk t).ne'
  dsimp only
  refine (A.motion h hd).congr_deriv ?_
  rw [A.clock.unit_eq x hl hs hc, (A.clock.action_deriv x h.regular k).deriv]
  field_simp
end Root.Normal
end
end Hilbert16.Interior
end -- module Hilbert16.Interior.RootAction
section -- module Hilbert16.Interior.BridgeCorners
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {O : Domain Q} {K : Set Q} {ρ R : ℝ} {n m : ℕ}
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {V : Set X} {H : Set Y} {x : X}
theorem closed_value (hx : x ∈ closure V) {f : X → Y} (hc : Continuous f) (hk : IsClosed H)
    (hm : ∀ z ∈ V, f z ∈ H) : f x ∈ H := closure_minimal hm (hk.preimage hc) hx
theorem closed_bound (hx : x ∈ closure V) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hm : ∀ z ∈ V, f z ≤ g z) : f x ≤ g x := closure_minimal hm (isClosed_le hf hg) hx
omit [FiniteDimensional ℝ Q] in
theorem closed_corner (hk : IsClosed K) (d : ℝ) : IsClosed (Model.corner (n := n) K d) := by
  have h (i) : Continuous (Model.slots (P := Q) (n := n) i) :=
    continuous_iff_continuousAt.mpr fun _ => (Model.analytic_slots _ _).continuousAt
  exact (hk.preimage continuous_fst.fst).inter ((isClosed_le continuous_fst.snd.fst.norm continuous_const).inter
    ((isClosed_le continuous_const (h 0)).inter ((isClosed_le continuous_const (h 4)).inter
      ((isClosed_le (h 3).abs continuous_const).inter ((isClosed_le (h 1).abs continuous_const).inter
        ((isClosed_le (h 2).abs continuous_const).inter (isClosed_le continuous_snd.abs continuous_const)))))))
public abbrev boxAtom {B : Box Q n} (A : B.Kit O K ρ R) (hk : IsClosed K) (b : Bool) : Atom :=
  ⟨space _,space ℝ,(A.domain b).U,(A.domain b).isOpen,endpoint (B.model b).field,fun _ h =>
    analytic_endpoint (A.solves b (closure_minimal (fun _ hx =>
      Model.domain_sub O A.subset A.pos hx.1.1) (closed_corner hk _) h))⟩
public abbrev rootAtom {B : Damped Q n} (A : B.Kit O K ρ R) (hk : IsClosed K) (J : Domain Plane) : Atom where
  A := space (Damped.Independent Q n × ℝ)
  B := space ℝ
  box := (A.domain J).U
  openBox := (A.domain J).isOpen
  f := endpoint B.F
  extension := by
    intro w hw
    have he := continuous_iff_continuousAt.mpr fun x => (B.analytic_encode x).continuousAt
    exact analytic_endpoint (B.encoded_valid (A.solves (closed_value hw ((he.comp continuous_fst).prodMk continuous_snd)
      (closed_corner hk _) (fun x hx => Model.domain_sub O A.subset A.pos ((A.mem_domain J x).mp hx).1))))
theorem cone_closed (C : TwoClock.Cone m n) : IsClosed {v | C.closed v} := by
  apply isClosed_of_closure_subset
  intro x hx
  have hc {k : ℕ} (A : TwoClock.Rates k) (i : Fin k) : Continuous (fun x => A.speed x i) :=
    continuous_iff_continuousAt.mpr fun x => (A.analytic_speed x i).continuousAt
  exact ⟨closed_bound hx continuous_const continuous_fst (fun _ h => h.1),
    closed_bound hx (continuous_const.mul continuous_fst) continuous_snd (fun _ h => h.2.1),
    closed_bound hx continuous_snd (continuous_const.mul continuous_fst) (fun _ h => h.2.2.1),
    fun i => closed_bound hx continuous_const (hc _ i) (fun _ h => h.2.2.2.1 i),
    fun i => closed_bound hx (continuous_const.mul continuous_fst) (hc _ i) (fun _ h => h.2.2.2.2 i)⟩
public abbrev coneAtom (C : TwoClock.Cone m n) {f : KernelArg (Q × Amplitudes m) n → ℝ} {d : ℝ}
    (G : Envelope f (TwoClock.working K d) ρ R C.envelope) (hk : IsClosed K) (hs : O.U ⊆ K) (hd : 0 < d) : Atom where
  A := space (TwoClock.Input Q m n × ℝ)
  B := space ℝ
  box := (C.domain O d G.cap).U
  openBox := (C.domain O d G.cap).isOpen
  f := endpoint (C.kernel.field f)
  extension := by
    intro w hw
    have hi (x) (hx : x ∈ (C.domain O d G.cap).U) := C.admits O G hs hd hx
    have ha : TwoClock.At C G w.1 :=
      ⟨closed_value hw continuous_fst.snd.snd (cone_closed C) (fun x hx => (hi x hx).1.cone),
       closed_value hw continuous_fst.fst.fst hk (fun x hx => (hi x hx).1.inside),
       closed_bound hw continuous_fst.fst.snd.norm continuous_const (fun x hx => (hi x hx).1.slow),
       closed_bound hw continuous_fst.snd.fst.norm continuous_const (fun x hx => (hi x hx).1.fast)⟩
    exact (ha.solve (closed_bound hw continuous_snd.abs continuous_const (fun x hx => (hi x hx).2))).2.2
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeCorners
section -- module Hilbert16.Interior.BridgeActionCorners
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac Hilbert16.Interior.Additive
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {O : Domain Q} {K : Set Q} {ρ R : ℝ} {n m : ℕ}
theorem action_closed {X : Type} [TopologicalSpace X] {V : Set X} {v : X → Additive.Params} {x : X}
    (hx : x ∈ closure V) (hv : Continuous v) {q δ : ℝ} (hq : 0 < q) (hd : 0 < δ) (hs : δ < 1/2)
    (h : ∀ y ∈ V, v y ∈ (Additive.domain q δ).U) : Corner (v x) ∧ q ≤ lower (v x) := by
  have hr y hy := (Additive.mem_domain q δ hd.le).mp (h y hy)
  have hp := closed_bound hx continuous_const hv.fst (fun y hy => (hr y hy).1.le)
  exact ⟨⟨hq.trans_le hp,closed_bound hx hv.fst hv.snd.fst (fun y hy => (hr y hy).2.1.le),
    (closed_bound hx hv.snd.snd.abs continuous_const (fun y hy => (hr y hy).2.2.le)).trans_lt hs⟩,hp⟩
public abbrev largeAtom {B : Box Q n} (A : Additive.Kit B O K ρ R) (hk : IsClosed K) (hq : 0 < A.low)
    (hs : A.width < 1/2) (up : Bool) : Atom where
  A := space (Additive.Input Q n × ℝ)
  B := space ℝ
  box := A.domain.U
  openBox := A.domain.isOpen
  f := endpoint ((Additive.kernel B.layers up).field B.f)
  extension := by
    intro w hw
    have hi (x) (hx : x ∈ A.domain.U) := (mem_inputBox _ A.positive A.G.pos x).mp hx
    have ha := action_closed hw continuous_fst.snd.snd hq A.pos hs (fun x hx => (hi x hx).2.2.1)
    exact (Additive.solve _ up A.G (w := w.1) ha.1
      (closed_value hw continuous_fst.fst hk (fun x hx => A.subset (hi x hx).1))
      (closed_bound hw continuous_fst.snd.fst.norm continuous_const (fun x hx => (hi x hx).2.1.le))
      (closed_bound hw continuous_snd.abs continuous_const (fun x hx => (hi x hx).2.2.2.le))).2.2
public abbrev annulusAtom {S : Profile m} {E : Profile n} {β : Amplitudes n}
    {f : KernelArg (Q × Amplitudes m) n → ℝ} {d δ : ℝ}
    (G : Annulus.Kit f K d ρ R S E β) (hk : IsClosed K) (ho : O.U ⊆ K) (hd : 0 < δ) (hs : δ < 1/2) : Atom where
  A := space (Annulus.Arg Q m n × ℝ)
  B := space ℝ
  box := (G.dom O δ).U
  openBox := (G.dom O δ).isOpen
  f := endpoint ((Annulus.kernel S E β).field f)
  extension := by
    intro w hw
    have hi (x) (hx : x ∈ (G.dom O δ).U) := (G.mem_dom O δ x).mp hx
    have ha := action_closed hw continuous_fst.snd.snd G.positive hd hs (fun x hx => (hi x hx).2.2.2.1)
    have h : Annulus.At S E β G.G w.1 :=
      ⟨ha.1,closed_value hw continuous_fst.fst.fst hk (fun x hx => ho (hi x hx).1),
       (le_div_iff₀ (Real.exp_pos _)).mp (closed_bound hw continuous_fst.fst.snd.norm continuous_const
        (fun x hx => (hi x hx).2.1.le)),
       (le_div_iff₀ (Real.exp_pos _)).mp (closed_bound hw continuous_fst.snd.fst.norm continuous_const
        (fun x hx => (hi x hx).2.2.1.le)),
       fun i => (G.slope i).trans (mul_le_mul_of_nonneg_right ha.2 (E.positive i).le)⟩
    exact (h.solve (closed_bound hw continuous_snd.abs continuous_const (fun x hx => (hi x hx).2.2.2.2.le))).2.2
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeActionCorners
section -- module Hilbert16.Interior.BridgeSupply
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {O : Domain Q} {K : Set Q} {ρ R : ℝ} {n m : ℕ}
public def rootBand (weighted : Bool) (N : ℝ) : Domain Plane :=
  if weighted then Domain.whole.restrict (fun w => N-w.2) (fun _ _ => analyticAt_const.sub analyticAt_snd)
  else Domain.whole
theorem band_margin (b : Bool) (N : ℝ) : Margins (rootBand b N) := by
  cases b
  · exact Margins.whole
  simp only [rootBand,↓reduceIte]
  exact Margins.whole.restrict ((Code.const N).sub Code.second)
omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
theorem mem_band (B : Damped Q n) (N : ℝ) (p : Box.Params Q n) (s t : ℝ)
    (hs : B.weighted → B.toBox.gain p s < N) (ht : B.weighted → B.toBox.gain p t < N) :
    (B.coeff (p,s,t)).2.2 ∈ (rootBand B.weighted N).U := by
  unfold rootBand
  split
  next h =>
    refine ⟨mem_univ _,?_⟩
    change 0 < N-(B.coeff (p,s,t)).2.2.2
    rw [sub_pos]
    simp only [Damped.coeff,h,↓reduceIte,Box.amount,peak]
    split
    · exact hs h
    exact ht h
  exact mem_univ _
public def pure (C : TwoClock.Cone m n) := ∀ i, C.slow.α i = 0 ∧ 0 < C.slow.β i
public def rational (x : ℝ) := ∃ q : ℚ, x = q
public def listed (E : Profile n) := ∀ i, rational (E.r i)
public def ordinary (B : Box Q n) := listed B.layers ∧ rational B.lam
public def lattice (C : TwoClock.Cone m n) := ∃ s : ℝ, 0 < s ∧
  (∀ i, rational (C.slow.β i/s)) ∧ ∀ i, rational (C.fast.α i) ∧ rational (C.fast.β i/s)
public structure Supply (T : Set Atom) : Prop where
  box : ∀ (Q : FiniteSpace) {n} (B : Box Q.X n) {p : Q.X}, ordinary B → AnalyticAt ℝ B.f (p,0,0) →
    ∃ O K ρ, ∃ A : B.Kit O K ρ ρ, p ∈ O.U ∧ Margins O ∧ boxAtoms T A
  root : ∀ (Q : FiniteSpace) {n} (B : Damped Q.X n) {p : Q.X}, B.weighted = false → ordinary B.toBox → AnalyticAt ℝ B.f (p,0,0) →
    AnalyticAt ℝ B.unit (p,0) → 0 < B.unit (p,0) →
    ∃ O K ρ, ∃ A : B.Kit O K ρ ρ, p ∈ O.U ∧ Margins O ∧
      Code T (A.domain Domain.whole).U (endpoint B.F)
  large : ∀ (Q : FiniteSpace) {n} (B : Box Q.X n) (up : Bool) {p : Q.X}, listed B.layers → AnalyticAt ℝ B.f (p,0,0) →
    ∃ O K ρ, ∃ A : Additive.Kit B O K ρ ρ, p ∈ O.U ∧ Margins O ∧
      Code T A.domain.U (endpoint ((Additive.kernel B.layers up).field B.f))
  two : ∀ (Q : FiniteSpace) {m n} (C : TwoClock.Cone m n) {p : Q.X}
    {f : KernelArg (Q.X × Amplitudes m) n → ℝ}, pure C → lattice C → AnalyticAt ℝ f ((p,0),0,0) →
    ∃ O : Domain Q.X, ∃ K d ρ, ∃ G : Envelope f (TwoClock.working K d) ρ ρ C.envelope,
      p ∈ O.U ∧ Margins O ∧ O.U ⊆ K ∧ 0 < d ∧ Code T (C.domain O d G.cap).U (endpoint (C.kernel.field f))
  annulus : ∀ (Q : FiniteSpace) {m n} (S : Profile m) (E : Profile n) (β : Amplitudes n)
    {p : Q.X} {f : KernelArg (Q.X × Amplitudes m) n → ℝ}, listed S → listed E →
    (∀ i, rational (β i)) → AnalyticAt ℝ f ((p,0),0,0) →
    ∃ O : Domain Q.X, ∃ K d ρ, ∃ G : Additive.Annulus.Kit f K d ρ ρ S E β, ∃ δ,
      p ∈ O.U ∧ Margins O ∧ O.U ⊆ K ∧ 0 < δ ∧ δ < 1/2 ∧
      Code T (G.dom O δ).U (endpoint ((Additive.Annulus.kernel S E β).field f))
public inductive TransferAtom : Atom → Prop
  | box (Q : FiniteSpace) {n} {B : Box Q.X n} {O K ρ}
      (A : B.Kit O K ρ ρ) (hk : IsCompact K) (b : Bool) (hg : ordinary B) : TransferAtom (boxAtom A hk.isClosed b)
  | root (Q : FiniteSpace) {n} {B : Damped Q.X n} {O K ρ}
      (A : B.Kit O K ρ ρ) (hk : IsCompact K) (hw : B.weighted = false) (hg : ordinary B.toBox) :
      TransferAtom (rootAtom A hk.isClosed Domain.whole)
  | large (Q : FiniteSpace) {n} {B : Box Q.X n} {O K ρ}
      (A : Additive.Kit B O K ρ ρ) (hk : IsCompact K) (hq : 0 < A.low) (hs : A.width < 1/2) (up : Bool)
      (hg : listed B.layers) : TransferAtom (largeAtom A hk.isClosed hq hs up)
  | two (Q : FiniteSpace) {m n} (C : TwoClock.Cone m n) (hp : pure C) (hg : lattice C)
      {f : KernelArg (Q.X × Amplitudes m) n → ℝ} {O : Domain Q.X} {K d ρ}
      (G : Envelope f (TwoClock.working K d) ρ ρ C.envelope) (hk : IsCompact K) (hs : O.U ⊆ K) (hd : 0 < d) :
      TransferAtom (coneAtom C G hk.isClosed hs hd)
  | annulus (Q : FiniteSpace) {m n} {S : Profile m} {E : Profile n} {β : Amplitudes n}
      {f : KernelArg (Q.X × Amplitudes m) n → ℝ} {O : Domain Q.X} {K d ρ δ}
      (G : Additive.Annulus.Kit f K d ρ ρ S E β) (hk : IsCompact K) (ho : O.U ⊆ K) (hd : 0 < δ) (hs : δ < 1/2)
      (hg : listed S) (hf : listed E) (hb : ∀ i, rational (β i)) : TransferAtom (annulusAtom G hk.isClosed ho hd hs)
public def transfers : Set Atom := {a | TransferAtom a}
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeSupply
section -- module Hilbert16.Interior.BridgeRadii
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Bridge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem quad_radius [FiniteDimensional ℝ E] {p : E} {s : Set E} (h : s ∈ 𝓝 p) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, Domain.quad (x-p) < c → x ∈ s := by
  let e := Domain.coords E
  have hs : e.symm ⁻¹' s ∈ 𝓝 (e p) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using h)
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r^2,sq_pos_of_pos hr,fun x hx => ?_⟩
  have hb : e x ∈ Metric.ball (e p) r := by
    rw [Metric.mem_ball,dist_eq_norm,← map_sub]
    exact (sq_lt_sq₀ (norm_nonneg _) hr.le).mp hx
  simpa using he hb
theorem inner_domain [FiniteDimensional ℝ E] {p : E} {s : Set E} (h : s ∈ 𝓝 p) :
    ∃ A : Domain E, p ∈ A.U ∧ Margins A ∧ A.U ⊆ s := by
  obtain ⟨c,hc,hs⟩ := quad_radius h
  let a := fun x => c-Domain.quad (x-p)
  have ha (x) : AnalyticAt ℝ a x :=
    analyticAt_const.sub ((Domain.analytic_quad _).comp (analyticAt_id.sub analyticAt_const))
  exact ⟨Domain.whole.restrict a (fun x _ => ha x),⟨mem_univ _,by simp [a,Domain.quad,hc]⟩,
    Margins.whole.restrict ((Code.const c).sub ((Code.var.sub (.const p)).quad)),fun _ h => hs _ (sub_pos.mp h.2)⟩
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n : ℕ}
theorem near_box {p : Q} {ok : KernelArg Q n → Prop} (h : ∀ᶠ w in 𝓝 (p,0,0), ok w) :
    ∃ (O : Domain Q) (K : Set Q) (ρ : ℝ), p ∈ O.U ∧ Margins O ∧ O.U ⊆ K ∧ IsCompact K ∧ 0 < ρ ∧
      ∀ w ∈ K ×ˢ closedBall 0 ρ ×ˢ Icc (-ρ) ρ, ok w := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨O,ho,hm,hs⟩ := inner_domain (closedBall_mem_nhds p (half_pos hr))
  refine ⟨O,closedBall p (r/2),r/2,ho,hm,hs,isCompact_closedBall ..,half_pos hr,fun w hw => h ?_⟩
  rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,dist_zero_right w.2.2,Real.norm_eq_abs]
  exact ⟨(mem_closedBall.mp hw.1).trans_lt (half_lt_self hr),
    (mem_closedBall.mp hw.2.1).trans_lt (half_lt_self hr),(abs_le.mpr hw.2.2).trans_lt (half_lt_self hr)⟩
variable {m : ℕ} {p : Q} {f : KernelArg (Q × Amplitudes m) n → ℝ}
theorem local_envelope (E : Profile n) (h : AnalyticAt ℝ f ((p,0),0,0)) :
    ∃ (O : Domain Q) (K : Set Q) (d ρ : ℝ), p ∈ O.U ∧ Margins O ∧ O.U ⊆ K ∧ IsCompact K ∧ 0 < d ∧ 0 < ρ ∧
      Nonempty (Envelope f (K ×ˢ closedBall 0 d) ρ ρ E) := by
  obtain ⟨L,M,ρ,ho,_,hk,hM,hρ,h⟩ := near_box h.eventually_analyticAt
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp (L.isOpen.mem_nhds ho)
  obtain ⟨O,hp,hm,hO⟩ := inner_domain (closedBall_mem_nhds p (half_pos hδ))
  let K := closedBall p (δ/2)
  have hs : K ×ˢ closedBall 0 (δ/2) ⊆ M := by
    intro w hw
    apply hk (he ?_)
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨(mem_closedBall.mp hw.1).trans_lt (half_lt_self hδ),
      (mem_closedBall.mp hw.2).trans_lt (half_lt_self hδ)⟩
  exact ⟨O,K,δ/2,ρ,hp,hm,hO,isCompact_closedBall ..,half_pos hδ,hρ,Envelope.construct E
    ((isCompact_closedBall ..).prod (isCompact_closedBall ..)) hρ hρ
    (fun w hw => h w ⟨hs hw.1,hw.2⟩)⟩
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeRadii
section -- module Hilbert16.Interior.BridgeTransfers
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Bridge
theorem supply_transfers : Supply transfers := by
  constructor
  · intro Q n B p hg h
    obtain ⟨O,K,ρ,ho,hm,hs,hk,hρ,ha⟩ := near_box h.eventually_analyticAt
    obtain ⟨A⟩ := B.kit O hk hs hρ hρ ha
    exact ⟨O,K,ρ,A,ho,hm,fun b => Code.atom (.transfer (TransferAtom.box Q A hk b hg))⟩
  · intro Q n B p hw hg h hu hp
    have ht : ContinuousAt (fun w : KernelArg Q.X n => (w.1,w.2.1)) (p,0,0) := by fun_prop
    obtain ⟨O,K,ρ,ho,hm,hs,hk,hρ,ha⟩ := near_box (h.eventually_analyticAt.and
      (ht.tendsto.eventually (hu.eventually_analyticAt.and (hu.continuousAt (Ioi_mem_nhds hp)))))
    have hi (v) (hv : v ∈ K ×ˢ closedBall (0:Amplitudes n) ρ) :=
      (ha (v.1,v.2,0) ⟨hv.1,hv.2,neg_nonpos.mpr hρ.le,hρ.le⟩).2
    obtain ⟨A⟩ := B.kit O hk hs hρ hρ
      ⟨fun w hw => (ha w hw).1,fun v hv => (hi v hv).1,fun v hv => (hi v hv).2.le⟩
    exact ⟨O,K,ρ,A,ho,hm,Code.atom (.transfer (TransferAtom.root Q A hk hw hg))⟩
  · intro Q n B up p hg h
    obtain ⟨O,K,ρ,ho,hm,hs,hk,hρ,ha⟩ := near_box h.eventually_analyticAt
    obtain ⟨G⟩ := Envelope.construct B.layers hk hρ hρ ha
    let A : Additive.Kit B O K ρ ρ := ⟨G,hs,1,1/4,zero_le_one,by norm_num,by norm_num⟩
    exact ⟨O,K,ρ,A,ho,hm,Code.atom (.transfer (TransferAtom.large Q A hk zero_lt_one (by norm_num [A]) up hg))⟩
  · intro Q m n C p f hc hg h
    obtain ⟨O,K,d,ρ,ho,hm,hs,hk,hd,_,⟨G⟩⟩ := local_envelope C.envelope h
    exact ⟨O,K,d,ρ,G,ho,hm,hs,hd,Code.atom (.transfer (TransferAtom.two Q C hc hg G hk hs hd))⟩
  intro Q m n S E β p f hg hf hw h
  obtain ⟨O,K,d,ρ,ho,hm,hs,hk,hd,_,⟨G⟩⟩ := local_envelope E h
  obtain ⟨q,hq,hb⟩ := Additive.threshold E β
  let A : Additive.Annulus.Kit f K d ρ ρ S E β := ⟨G,hd,q,hq,hb⟩
  have he : (0:ℝ) < 1/4 := by norm_num
  have hj : (1:ℝ)/4 < 1/2 := by norm_num
  exact ⟨O,K,d,ρ,A,1/4,ho,hm,hs,he,hj,Code.atom (.transfer (TransferAtom.annulus Q A hk hs he hj hg hf hw))⟩
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Interior.BridgeTransfers
section -- module Hilbert16.Interior.Mask
noncomputable section
open Set
namespace Hilbert16.Mask
variable {ι E Y : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
public def margin (a : E → ℝ) (f : ι → E → ℝ) (k : Finset ι) (z : E) := a z ^ 2 * ∏ i ∈ k, f i z ^ 2
public def eqn (g : E → Y) (f : ι → E → ℝ) (k : Finset ι) (z : E) :=
  Domain.quad (g z,fun i : ι => if i ∈ k then 0 else f i z)
variable {a : E → ℝ} {f : ι → E → ℝ} {g : E → Y} {z : E} {k : Finset ι}
omit [Fintype ι] [DecidableEq ι] in
theorem analytic_margin (ha : AnalyticAt ℝ a z) (hf : ∀ i, AnalyticAt ℝ (f i) z) :
    AnalyticAt ℝ (margin a f k) z :=
  (ha.fun_pow 2).mul (k.analyticAt_fun_prod fun i _ => (hf i).fun_pow 2)
theorem analytic_eqn (hg : AnalyticAt ℝ g z) (hf : ∀ i, AnalyticAt ℝ (f i) z) :
    AnalyticAt ℝ (eqn g f k) z := by
  have h (i : ι) : AnalyticAt ℝ (fun x => if i ∈ k then 0 else f i x) z := by
    split_ifs
    · exact analyticAt_const
    exact hf i
  exact (Domain.analytic_quad _).comp (hg.prod (analyticAt_pi_iff.mpr h))
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι] in
theorem positive : 0 < margin a f k z ↔ a z ≠ 0 ∧ ∀ i ∈ k, f i z ≠ 0 := by
  unfold margin
  constructor
  · intro h
    obtain ⟨ha,hf⟩ := mul_ne_zero_iff.mp h.ne'
    rw [Finset.prod_ne_zero_iff] at hf
    exact ⟨fun h => ha (by simp [h]),fun i hi h => hf i hi (by simp [h])⟩
  rintro ⟨ha,hf⟩
  exact mul_pos (sq_pos_of_ne_zero ha) (Finset.prod_pos fun i hi => sq_pos_of_ne_zero (hf i hi))
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem zero : eqn g f k z = 0 ↔ g z = 0 ∧ ∀ i ∉ k, f i z = 0 := by
  let h := fun i : ι => if i ∈ k then 0 else f i z
  change Domain.quad (g z,h) = 0 ↔ _
  rw [show Domain.quad (g z,h) = 0 ↔ (g z,h) = 0 by simp [Domain.quad]]
  constructor
  · intro he
    refine ⟨congrArg Prod.fst he,fun i hi => ?_⟩
    simpa [h,hi] using congrFun (congrArg Prod.snd he) i
  rintro ⟨hg,hf⟩
  refine Prod.ext hg ?_
  funext i
  by_cases hi : i ∈ k
  · simp [h,hi]
  simp [h,hi,hf i hi]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem choose (ha : a z ≠ 0) (hg : g z = 0) :
    ∃ k, 0 < margin a f k z ∧ eqn g f k z = 0 := by
  let k := Finset.univ.filter (fun i => f i z ≠ 0)
  have h (i) : i ∈ k ↔ f i z ≠ 0 := by simp [k]
  exact ⟨k,positive.mpr ⟨ha,fun i hi => (h i).mp hi⟩,zero.mpr ⟨hg,fun i hi => not_ne_iff.mp ((h i).not.mp hi)⟩⟩
end Hilbert16.Mask
end
end -- module Hilbert16.Interior.Mask
section -- module Hilbert16.Interior.GlobalGraph
noncomputable section
open Filter Set Function
open scoped Topology
namespace Hilbert16.GlobalGraph
variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {t : X → ℝ} {u : X → E}
public structure Sheet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Set ℝ
  op : IsOpen I
  intv : I.OrdConnected
  f : ℝ → E
  analytic : AnalyticOnNhd ℝ f I
public def Sheet.atPoint (S : Sheet E) (t : X → ℝ) (u : X → E) (x : X) :=
  t x ∈ S.I ∧ u =ᶠ[𝓝 x] S.f ∘ t
public def Related (t : X → ℝ) (u : X → E) (x y : X) :=
  ∃ S : Sheet E, S.atPoint t u x ∧ S.atPoint t u y
variable {x y z : X}
omit [CompleteSpace E] in
theorem Related.symm (h : Related t u x y) : Related t u y x := by
  obtain ⟨S,hx,hy⟩ := h
  exact ⟨S,hy,hx⟩
omit [CompleteSpace E] in
theorem Related.values (h : Related t u x y) (e : t x = t y) : u x = u y := by
  obtain ⟨S,hx,hy⟩ := h
  exact hx.2.self_of_nhds.trans ((congrArg S.f e).trans hy.2.self_of_nhds.symm)
omit [CompleteSpace E] in
theorem Related.trans (h : Related t u x y) (h' : Related t u y z)
    (hc : Continuous t) (ho : 𝓝 (t y) ≤ map t (𝓝 y)) : Related t u x z := by
  classical
  obtain ⟨S,hx,hy⟩ := h
  obtain ⟨T,hy',hz⟩ := h'
  have he : S.f =ᶠ[𝓝 (t y)] T.f := ho (hy.2.symm.trans hy'.2)
  have he' : EqOn S.f T.f (S.I ∩ T.I) :=
    (S.analytic.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      (T.analytic.mono inter_subset_right) (S.intv.inter T.intv).isPreconnected ⟨hy.1,hy'.1⟩ he
  let f := fun a => if a ∈ S.I then S.f a else T.f a
  have hs {a} (ha : a ∈ S.I) : S.f =ᶠ[𝓝 a] f := by
    filter_upwards [S.op.eventually_mem ha] with b hb
    simp [f,hb]
  have ht {a} (ha : a ∈ T.I) : T.f =ᶠ[𝓝 a] f := by
    filter_upwards [T.op.eventually_mem ha] with b hb
    by_cases h : b ∈ S.I
    · simpa [f,h] using (he' ⟨h,hb⟩).symm
    simp [f,h]
  have hf : AnalyticOnNhd ℝ f (S.I ∪ T.I) := by
    rintro a (ha|ha)
    · exact (S.analytic a ha).congr (hs ha)
    exact (T.analytic a ha).congr (ht ha)
  let V : Sheet E := ⟨S.I ∪ T.I,S.op.union T.op,(IsPreconnected.union (t y) hy.1 hy'.1
    S.intv.isPreconnected T.intv.isPreconnected).ordConnected,f,hf⟩
  exact ⟨V,⟨Or.inl hx.1,hx.2.trans (hc.continuousAt.eventually (hs hx.1))⟩,
    ⟨Or.inr hz.1,hz.2.trans (hc.continuousAt.eventually (ht hz.1))⟩⟩
theorem near (hc : ContinuousAt t x) {f : ℝ → E} (hf : AnalyticAt ℝ f (t x))
    (h : u =ᶠ[𝓝 x] f ∘ t) : ∀ᶠ y in 𝓝 x, Related t u x y := by
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  let S : Sheet E := ⟨Metric.ball (t x) r,Metric.isOpen_ball,(convex_ball _ _).ordConnected,f,ha⟩
  filter_upwards [hc (Metric.ball_mem_nhds _ hr),eventually_eventually_nhds.mpr h] with y hy he
  exact ⟨S,⟨Metric.mem_ball_self hr,h⟩,hy,he⟩
theorem along [PreconnectedSpace X] (hc : Continuous t) (ho : ∀ x, 𝓝 (t x) ≤ map t (𝓝 x))
    (h : ∀ x, ∃ f : ℝ → E, AnalyticAt ℝ f (t x) ∧ u =ᶠ[𝓝 x] f ∘ t) (x y : X) : Related t u x y := by
  have he (a) : ∀ᶠ b in 𝓝 a, Related t u a b := by
    obtain ⟨f,hf,h⟩ := h a
    exact near hc.continuousAt hf h
  let S := {b | Related t u x b}
  have hS : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun a ha =>
        (he a).mono fun b hb h' => ha (Related.trans h' hb.symm hc (ho b))
    exact isOpen_iff_mem_nhds.mpr fun a ha => (he a).mono fun b hb => Related.trans ha hb hc (ho a)
  have hxy : univ ⊆ S := isPreconnected_univ.subset_isClopen hS ⟨x,mem_univ _,(he x).self_of_nhds⟩
  exact hxy (mem_univ y)
theorem factor [PreconnectedSpace X] (hc : Continuous t) (ho : ∀ x, 𝓝 (t x) ≤ map t (𝓝 x))
    (h : ∀ x, ∃ f : ℝ → E, AnalyticAt ℝ f (t x) ∧ u =ᶠ[𝓝 x] f ∘ t) :
    ∃ S : Sheet E, S.I = range t ∧ ∀ x, u x = S.f (t x) := by
  classical
  let f := fun s => if h : s ∈ range t then u h.choose else 0
  have he (x) : u x = f (t x) := by
    have hx := mem_range_self (f := t) x
    rw [show f (t x) = u hx.choose from dif_pos hx]
    exact (along hc ho h x _).values hx.choose_spec.symm
  have hf : AnalyticOnNhd ℝ f (range t) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨g,hg,hu⟩ := h x
    have he' : g =ᶠ[𝓝 (t x)] f := ho x (hu.mono fun y hy => hy.symm.trans (he y))
    exact hg.congr he'
  have hopen : IsOpen (range t) := (IsOpenMap.of_nhds_le ho).isOpen_range
  exact ⟨⟨range t,hopen,(isPreconnected_range hc).ordConnected,f,hf⟩,rfl,he⟩
end Hilbert16.GlobalGraph
end
end -- module Hilbert16.Interior.GlobalGraph
section -- module Hilbert16.Interior.LocalFactor
noncomputable section
open Set Function Filter
open scoped Topology
namespace Hilbert16.GlobalGraph
variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A : X → Y} {x : X}
theorem levels (h : AnalyticAt ℝ A x) (hi : Surjective (fderiv ℝ A x)) :
    ∃ R : Y × X → X, AnalyticAt ℝ R (A x,x) ∧ R (A x,x) = x ∧
      (∀ᶠ z in 𝓝 (A x,x), A (R z) = z.1) ∧ (∀ᶠ y in 𝓝 x, R (A y,y) = y) :=
  regular_levels h hi
theorem right_inverse (h : AnalyticAt ℝ A x) (hi : Surjective (fderiv ℝ A x)) :
    ∃ R : Y → X, AnalyticAt ℝ R (A x) ∧ R (A x) = x ∧ ∀ᶠ y in 𝓝 (A x), A (R y) = y := by
  obtain ⟨R,hR,hx,hr,_⟩ := levels h hi
  have he : AnalyticAt ℝ (fun y => (y,x)) (A x) := analyticAt_id.prod analyticAt_const
  exact ⟨_,hR.comp_of_eq he rfl,hx,he.continuousAt.eventually hr⟩
theorem local_factor {s : Set Y} {u : X → E} (h : AnalyticAt ℝ A x)
    (hi : Surjective (fderiv ℝ A x)) (hu : AnalyticAt ℝ u x)
    (hf : ∀ᶠ y in 𝓝 x, A y ∈ s → ∀ v, fderiv ℝ A y v = 0 → fderiv ℝ u y v = 0) :
    ∃ f : Y → E, AnalyticAt ℝ f (A x) ∧ ∀ᶠ y in 𝓝 x, A y ∈ s → u y = f (A y) := by
  obtain ⟨R,hR,hx,hr,he⟩ := levels h hi
  have ht : Tendsto R (𝓝 (A x,x)) (𝓝 x) := by
    simpa only [hx] using hR.continuousAt.tendsto
  obtain ⟨T,hT,U,hU,hm⟩ := mem_nhds_prod_iff.mp (hr.and (hR.eventually_analyticAt.and
    (ht.eventually (h.eventually_analyticAt.and (hu.eventually_analyticAt.and hf)))))
  obtain ⟨r,hp,hb⟩ := Metric.mem_nhds_iff.mp hU
  let B := Metric.ball x r
  have hconst (t : Y) (ht : t ∈ T) (hs : t ∈ s) (y : X) (hy : y ∈ B) :
      u (R (t,y)) = u (R (t,x)) := by
    let g := fun w => R (t,w)
    let f := u ∘ g
    have hd (w : X) (hw : w ∈ B) : HasFDerivAt f (0 : X →L[ℝ] E) w := by
      obtain ⟨ha,hg,hA,hu,hf⟩ := hm (show (t,w) ∈ T ×ˢ U from ⟨ht,hb hw⟩)
      have hg' : AnalyticAt ℝ g w := hg.comp (analyticAt_const.prod analyticAt_id)
      have h₀ : A ∘ g =ᶠ[𝓝 w] fun _ => t :=
        (Metric.isOpen_ball.eventually_mem hw).mono fun v hv => (hm (show (t,v) ∈ T ×ˢ U from ⟨ht,hb hv⟩)).1
      have hv := hg'.differentiableAt.hasFDerivAt
      have he := (hA.differentiableAt.hasFDerivAt.comp w hv).unique
        ((hasFDerivAt_const t w).congr_of_eventuallyEq h₀)
      refine (hu.differentiableAt.hasFDerivAt.comp w hv).congr_fderiv ?_
      ext v
      exact hf (ha.symm ▸ hs) _ (DFunLike.congr_fun he v)
    exact (convex_ball x r).is_const_of_fderivWithin_eq_zero (f := f)
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffOn _ hw))
      hy (Metric.mem_ball_self hp)
  let f := fun t => u (R (t,x))
  have hg : AnalyticAt ℝ (fun t => (t,x)) (A x) := analyticAt_id.prod analyticAt_const
  refine ⟨f,(hu.comp_of_eq hR hx).comp_of_eq hg rfl,?_⟩
  filter_upwards [he,h.continuousAt hT,Metric.ball_mem_nhds _ hp] with y hy ht hb hs
  exact (congrArg u hy).symm.trans (hconst _ ht hs _ hb)
end Hilbert16.GlobalGraph
end
end -- module Hilbert16.Interior.LocalFactor
section -- module Hilbert16.Interior.Locus
noncomputable section
open Set Function Filter
open scoped Topology
namespace Hilbert16.GlobalGraph
variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
public structure Locus (F : X → Y) (s : Set X) : Prop where
  analytic : AnalyticOnNhd ℝ F s
  regular : ∀ x ∈ s, Surjective (fderiv ℝ F x)
  zero : ∀ x ∈ s, F x = 0
  near : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, F y = 0 → y ∈ s
  conn : IsPreconnected s
variable {F : X → Y} {s : Set X} {u : X → E} {x : X}
public def source (U : Set X) (F : X → Y) := {x ∈ U | F x = 0}
public def component {U : Set X} {F : X → Y} (a : source U F) : Set X := Subtype.val '' connectedComponent a
theorem component_locus {U : Set X} (ho : IsOpen U) (hF : AnalyticOnNhd ℝ F U)
    (hr : ∀ x ∈ source U F, Surjective (fderiv ℝ F x)) (a : source U F) :
    Locus F (component a) := by
  have : LocallyConnectedSpace (source U F) := regular_locallyConnectedSpace ho
    (fun z hz => (hF z hz).contDiffAt) hr
  have hs : component a ⊆ source U F := by rintro _ ⟨w,_,rfl⟩; exact w.property
  refine ⟨fun _ hx => hF _ (hs hx).1,fun _ hx => hr _ (hs hx),fun _ hx => (hs hx).2,?_,
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn⟩
  rintro _ ⟨w,hw,rfl⟩
  have ht := isOpen_connectedComponent.mem_nhds hw
  rw [Topology.IsInducing.subtypeVal.nhds_eq_comap,mem_comap] at ht
  obtain ⟨V,hV,hv⟩ := ht
  filter_upwards [hV,ho.eventually_mem w.property.1] with z hz hu he
  exact ⟨⟨z,hu,he⟩,hv hz,rfl⟩
public def combined (F : X → Y) (u : X → E) (x : X) := (F x,u x)
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ E] in
theorem combined_deriv (hf : AnalyticAt ℝ F x) (hu : AnalyticAt ℝ u x) :
    fderiv ℝ (combined F u) x = (fderiv ℝ F x).prod (fderiv ℝ u x) :=
  (hf.differentiableAt.hasFDerivAt.prodMk hu.differentiableAt.hasFDerivAt).fderiv
variable (h : Locus F s)
namespace Locus
include h in
theorem lift (hx : x ∈ s) (hu : AnalyticAt ℝ u x)
    (hr : Surjective ((fderiv ℝ F x).prod (fderiv ℝ u x))) :
    ∃ g : E → X, AnalyticAt ℝ g (u x) ∧ g (u x) = x ∧
      ∀ᶠ t in 𝓝 (u x), g t ∈ s ∧ u (g t) = t := by
  have hF := h.analytic x hx
  rw [← combined_deriv hF hu] at hr
  obtain ⟨R,hR,he,hr⟩ := right_inverse (hF.prod hu) hr
  let i := fun t : E => (F x,t)
  have hi : AnalyticAt ℝ i (u x) := analyticAt_const.prod analyticAt_id
  have ha : AnalyticAt ℝ (R ∘ i) (u x) := hR.comp_of_eq hi rfl
  have ht : Tendsto (R ∘ i) (𝓝 (u x)) (𝓝 x) := by
    simpa only [show (R ∘ i) (u x) = x from he] using ha.continuousAt.tendsto
  refine ⟨R ∘ i,ha,he,?_⟩
  filter_upwards [hi.continuousAt.eventually hr,ht.eventually (h.near x hx)] with t ht hz
  exact ⟨hz ((congrArg Prod.fst ht).trans (h.zero _ hx)),congrArg Prod.snd ht⟩
include h in
theorem open_at (x : s) (hu : AnalyticAt ℝ u x.val)
    (hr : Surjective ((fderiv ℝ F x.val).prod (fderiv ℝ u x.val))) :
    𝓝 (u x.val) ≤ map (fun z : s => u z.val) (𝓝 x) := by
  obtain ⟨g,hg,hx,he⟩ := h.lift x.property hu hr
  intro U hU
  rw [mem_map,Topology.IsInducing.subtypeVal.nhds_eq_comap,mem_comap] at hU
  obtain ⟨V,hV,hv⟩ := hU
  have ht : Tendsto g (𝓝 (u x.val)) (𝓝 x.val) := by simpa only [hx] using hg.continuousAt.tendsto
  filter_upwards [ht hV,he] with t ht he
  exact he.2 ▸ hv (show (⟨g t,he.1⟩ : s) ∈ Subtype.val ⁻¹' V from ht)
include h in
theorem constant (hu : AnalyticOnNhd ℝ u s)
    (hk : ∀ x ∈ s, ∀ v, fderiv ℝ F x v = 0 → fderiv ℝ u x v = 0) : (u '' s).Subsingleton := by
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp h.conn
  have he (x : s) : ∀ᶠ y : s in 𝓝 x, u y.val = u x.val := by
    obtain ⟨f,_,he⟩ := local_factor (s := {0}) (h.analytic _ x.property) (h.regular _ x.property)
      (hu _ x.property) ((h.near _ x.property).mono fun y hy h' => hk y (hy h'))
    have hc := he.self_of_nhds (h.zero _ x.property)
    filter_upwards [continuous_subtype_val.continuousAt.eventually he] with y hy
    rw [hc,hy (h.zero _ y.property),h.zero _ y.property,h.zero _ x.property]
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have hs : IsClopen {z : s | u z.val = u y} := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun z hz => (he z).mono fun _ hw h => hz (hw.symm.trans h)
    exact isOpen_iff_mem_nhds.mpr fun z hz => (he z).mono fun _ hw => hw.trans hz
  exact isPreconnected_univ.subset_isClopen hs ⟨⟨y,hy⟩,mem_univ _,rfl⟩ (mem_univ (⟨x,hx⟩ : s))
end Locus
end Hilbert16.GlobalGraph
end
end -- module Hilbert16.Interior.Locus
section -- module Hilbert16.Interior.LocusGraph
noncomputable section
open Set Function Filter
open scoped Topology
namespace Hilbert16.GlobalGraph
variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : X → Y} {s : Set X} {u : X → E} {t : X → ℝ}
public structure Projects (F : X → Y) (s : Set X) (t : X → ℝ) (u : X → E) : Prop where
  locus : Locus F s
  time : AnalyticOnNhd ℝ t s
  value : AnalyticOnNhd ℝ u s
  rank : ∀ x ∈ s, Surjective ((fderiv ℝ F x).prod (fderiv ℝ t x))
  kernel : ∀ x ∈ s, ∀ v, fderiv ℝ F x v = 0 → fderiv ℝ t x v = 0 → fderiv ℝ u x v = 0
variable (h : Projects F s t u)
namespace Projects
include h in
theorem graph : ∃ S : Sheet E, S.I = t '' s ∧ ∀ x ∈ s, u x = S.f (t x) := by
  have := FiniteDimensional.complete ℝ E
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp h.locus.conn
  let T := fun x : s => t x.val
  let U := fun x : s => u x.val
  have hc : Continuous T := h.time.continuousOn.domRestrict
  have ho (x : s) : 𝓝 (T x) ≤ map T (𝓝 x) :=
    h.locus.open_at x (h.time _ x.property) (h.rank _ x.property)
  have hm (x : s) : ∃ g : ℝ → E, AnalyticAt ℝ g (T x) ∧ U =ᶠ[𝓝 x] g ∘ T := by
    let A := combined F t
    have ha (y) (hy : y ∈ s) : AnalyticAt ℝ A y := (h.locus.analytic y hy).prod (h.time y hy)
    have hd (y) (hy : y ∈ s) : fderiv ℝ A y = (fderiv ℝ F y).prod (fderiv ℝ t y) :=
      combined_deriv (h.locus.analytic y hy) (h.time y hy)
    have hi : Surjective (fderiv ℝ A x.val) := by rw [hd _ x.property]; exact h.rank _ x.property
    have hk : ∀ᶠ y in 𝓝 x.val, (A y).1 = 0 → ∀ v, fderiv ℝ A y v = 0 → fderiv ℝ u y v = 0 := by
      filter_upwards [h.locus.near _ x.property] with y hy hz v hv
      rw [hd y (hy hz)] at hv
      exact h.kernel y (hy hz) v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
    obtain ⟨g,hg,he⟩ := local_factor (s := {z : Y × ℝ | z.1 = 0}) (ha _ x.property) hi (h.value _ x.property) hk
    have h₀ : (0,T x) = A x.val := Prod.ext (h.locus.zero _ x.property).symm rfl
    refine ⟨fun r => g (0,r),hg.comp_of_eq (analyticAt_const.prod analyticAt_id) h₀,?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually he] with y hy
    have hz := h.locus.zero _ y.property
    exact (hy hz).trans (congrArg g (Prod.ext hz rfl))
  obtain ⟨S,hS,hg⟩ := factor hc ho hm
  refine ⟨S,hS.trans ?_,fun x hx => hg ⟨x,hx⟩⟩
  ext r
  constructor
  · rintro ⟨x,rfl⟩
    exact mem_image_of_mem _ x.property
  rintro ⟨x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩
include h in
omit [FiniteDimensional ℝ E] in
theorem tangent {g : ℝ → E} (he : ∀ x ∈ s, u x = g (t x)) {x : X} (hx : x ∈ s) :
    ∃ v, fderiv ℝ F x v = 0 ∧ fderiv ℝ t x v = 1 ∧ fderiv ℝ u x v = deriv g (t x) := by
  obtain ⟨q,hq,h₀,h₁⟩ := h.locus.lift hx (h.time _ hx) (h.rank _ hx)
  let v := deriv q (t x)
  have hv := hq.differentiableAt.hasDerivAt
  have hF : F ∘ q =ᶠ[𝓝 (t x)] 0 := h₁.mono fun _ hy => h.locus.zero _ hy.1
  have ht : t ∘ q =ᶠ[𝓝 (t x)] id := h₁.mono fun _ hy => hy.2
  have hu : u ∘ q =ᶠ[𝓝 (t x)] g := h₁.mono fun _ hy => (he _ hy.1).trans (congrArg g hy.2)
  refine ⟨v,?_,?_,?_⟩
  · have h' := ((h.locus.analytic _ hx).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hv h₀.symm)
    exact h'.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hF)
  · have h' := ((h.time _ hx).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hv h₀.symm)
    exact h'.unique ((hasDerivAt_id _).congr_of_eventuallyEq ht)
  have h' := ((h.value _ hx).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hv h₀.symm)
  exact (h'.congr_of_eventuallyEq hu.symm).deriv.symm
include h in
omit [FiniteDimensional ℝ E] in
theorem factors_derivative {g : ℝ → E} (he : ∀ x ∈ s, u x = g (t x)) {x : X} (hx : x ∈ s)
    {w : X} (hw : fderiv ℝ F x w = 0) : fderiv ℝ u x w = fderiv ℝ t x w • deriv g (t x) := by
  obtain ⟨v,hv,ht,hu⟩ := h.tangent he hx
  have h' := h.kernel x hx (w - fderiv ℝ t x w • v)
    (by simp [map_sub,map_smul,hw,hv]) (by simp [map_sub,map_smul,ht])
  simpa only [map_sub,map_smul,hu,sub_eq_zero] using h'
end Projects
end Hilbert16.GlobalGraph
end
end -- module Hilbert16.Interior.LocusGraph
section -- module Hilbert16.Interior.Division
open Function Filter
open scoped Topology
noncomputable section
namespace Hilbert16.Weierstrass
public abbrev Split (m : ℕ) := Coeffs m × B
public def residual (m : ℕ) (z : Split m × Split m) : B :=
  multiply m (z.1.1,z.2.2) + combo m (basisVector 0) z.2.1 - z.1.2
theorem analytic_residual (m : ℕ) (z : Split m × Split m) : AnalyticAt ℝ (residual m) z :=
  (((analyticAt_multiply m _).comp
      ((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_snd.comp analyticAt_snd))).add
    (((combo m (basisVector 0)).analyticAt _).comp (analyticAt_fst.comp analyticAt_snd))).sub
    (analyticAt_snd.comp analyticAt_fst)
theorem invert_residual (m : ℕ) (b : B) :
    ∃ g : Split m → Split m, AnalyticAt ℝ g (0,b) ∧
      ∀ᶠ z in 𝓝 (0,b), residual m (z,g z) = 0 := by
  let d := differential m (basisVector 0)
  have hd : Bijective d := differential_bijective _ _ (by simp)
  obtain ⟨w,hw⟩ := hd.2 b
  let p : Split m := (0,b)
  have he (x : Split m) : residual m (p,x) = d x - b := by
    unfold residual
    rw [show p.1 = 0 from rfl,multiply_zero]
    rfl
  have ha := analytic_residual m (p,w)
  have hi : ((fderiv ℝ (residual m) (p,w)).comp
      (ContinuousLinearMap.inr ℝ (Split m) (Split m))).IsInvertible := by
    have hf : fderiv ℝ (fun x => residual m (p,x)) w =
        (fderiv ℝ (residual m) (p,w)).comp (ContinuousLinearMap.inr ℝ (Split m) (Split m)) :=
      (ha.differentiableAt.hasFDerivAt.comp w (hasFDerivAt_prodMk_right p _)).fderiv
    rw [← hf,funext he,(d.hasFDerivAt.sub_const b).fderiv]
    exact ⟨ContinuousLinearEquiv.ofBijective d
      (LinearMap.ker_eq_bot.mpr hd.1) (LinearMap.range_eq_top.mpr hd.2),rfl⟩
  have hc : ContDiffAt ℝ ⊤ (residual m) (p,w) := ha.contDiffAt
  refine ⟨_,(hc.contDiffAt_implicitFunction top_ne_bot hi).analyticAt,?_⟩
  simpa only [he,hw,sub_self] using hc.eventually_apply_implicitFunction top_ne_bot hi
public def tailPoly {m : ℕ} (c : Coeffs m) (t : ℝ) := ∑ i, c i*t^i.val
public def distinguished {m : ℕ} (c : Coeffs m) (t : ℝ) := t^m + tailPoly c t
theorem eval_residual (m : ℕ) (z w : Split m) (h : residual m (z,w) = 0) (t : ℝ)
    (ht : ∀ n b, ev t (shift n b) = t^n * ev t b) (h₀ : ev t (basisVector 0) = 1) :
    ev t z.2 = distinguished z.1 t * ev t w.2 + tailPoly w.1 t := by
  have he : z.2 = multiply m (z.1,w.2) + combo m (basisVector 0) w.1 := (sub_eq_zero.mp h).symm
  rw [he,combo_apply]
  simp [multiply,distinguished,tailPoly,ht,h₀,map_sum,add_mul,Finset.sum_mul,mul_assoc]
theorem scale_tail {m : ℕ} (r : ℝ) (hr : r ≠ 0) (c : Coeffs m) (t : ℝ) :
    distinguished (fun i => c i * r^i.val/r^m) (t/r) = distinguished c t / r^m := by
  unfold distinguished tailPoly
  rw [div_pow,add_div,div_eq_mul_inv (∑ _, _) _,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow]
  field_simp
theorem unscale_tail {m : ℕ} (r : ℝ) (c : Coeffs m) (t : ℝ) :
    tailPoly c (t/r) = tailPoly (fun i => c i / r^i.val) t := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow]
  ring
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E}
theorem divide {m : ℕ} {c : E → Coeffs m} (hc : AnalyticAt ℝ c a) (hc' : c a = 0)
    {f : E × ℝ → ℝ} (hf : AnalyticAt ℝ f (a,0)) :
    ∃ (d : E → Coeffs m) (u : E × ℝ → ℝ), AnalyticAt ℝ d a ∧ AnalyticAt ℝ u (a,0) ∧
      ∀ᶠ z in 𝓝 (a,0), f z = distinguished (c z.1) z.2 * u z + tailPoly (d z.1) z.2 := by
  obtain ⟨r,b,hr,hb,he⟩ := exists_lift hf
  let c' := fun x i => c x i * r^i.val / r^m
  have hca : AnalyticAt ℝ c' a := AnalyticAt.pi fun i =>
    (((analyticAt_pi_iff.mp hc i).mul analyticAt_const).div_const)
  have hc₀ : c' a = 0 := by ext; simp [c',hc']
  obtain ⟨F,hF,h⟩ := invert_residual m (b a)
  let w := fun x => (c' x,b x)
  let v := F ∘ w
  have hw : AnalyticAt ℝ w a := hca.prod hb
  have hw₀ : w a = (0,b a) := by simp [w,hc₀]
  have hv : AnalyticAt ℝ v a := hF.comp_of_eq hw hw₀
  let d := fun x i => (v x).1 i / r^i.val
  let u := fun z : E × ℝ => ev (z.2/r) (v z.1).2 / r^m
  have hd : AnalyticAt ℝ d a := AnalyticAt.pi fun i =>
    (analyticAt_pi_iff.mp (analyticAt_fst.comp hv) i).div_const
  have ht : AnalyticAt ℝ (fun z : E × ℝ => z.2/r) (a,0) := analyticAt_snd.div_const
  have hg : AnalyticAt ℝ (fun z : E × ℝ => (v z.1).2) (a,0) :=
    (analyticAt_snd.comp hv).comp_of_eq analyticAt_fst rfl
  have hu : AnalyticAt ℝ u (a,0) :=
    ((analyticAt_ev (v a).2).comp_of_eq (ht.prod hg) (by simp)).div_const
  refine ⟨d,u,hd,hu,?_⟩
  have ht' : Tendsto (fun z : E × ℝ => z.2/r) (𝓝 (a,0)) (𝓝 0) := by simpa using ht.continuousAt.tendsto
  have hw' : Tendsto (fun z : E × ℝ => w z.1) (𝓝 (a,0)) (𝓝 (0,b a)) := by
    rw [← hw₀]
    exact hw.continuousAt.tendsto.comp continuousAt_fst.tendsto
  filter_upwards [he,ht'.eventually eventually_ev,hw'.eventually h] with z he ht hw
  have hz := eval_residual m (w z.1) (v z.1) hw (z.2/r) ht.1 (by simp [ht.2])
  change ev (z.2/r) (b z.1) = distinguished (c' z.1) (z.2/r) * ev (z.2/r) (v z.1).2 +
    tailPoly (v z.1).1 (z.2/r) at hz
  rw [he,hz,show distinguished (c' z.1) (z.2/r) = distinguished (c z.1) z.2 / r^m from
    scale_tail _ hr.ne' _ _,unscale_tail,div_mul_eq_mul_div,mul_div_assoc]
theorem divide_germ {g : E × ℝ → ℝ} (hg : AnalyticAt ℝ g (a,0))
    (hord : ¬ (fun t : ℝ => g (a,t)) =ᶠ[𝓝 0] 0) :
    ∃ m : ℕ, ∀ f : E × ℝ → ℝ, AnalyticAt ℝ f (a,0) →
      ∃ (d : E → Coeffs m) (u : E × ℝ → ℝ), AnalyticAt ℝ d a ∧ AnalyticAt ℝ u (a,0) ∧
        ∀ᶠ z in 𝓝 (a,0), f z = g z * u z + tailPoly (d z.1) z.2 := by
  obtain ⟨m,c,v,hc,hc',hv,hv',he⟩ := exists_weierstrass hg hord
  refine ⟨m,fun f hf => ?_⟩
  obtain ⟨d,u,hd,hu,he'⟩ := divide hc hc' hf
  refine ⟨d,u/v,hd,hu.div hv hv',?_⟩
  filter_upwards [he,he',hv.continuousAt.eventually_ne hv'] with z hz hz' hn
  change g z = distinguished (c z.1) z.2 * v z at hz
  rw [hz,hz',Pi.div_apply,mul_assoc,mul_div_cancel₀ _ hn]
end Hilbert16.Weierstrass
end
end -- module Hilbert16.Interior.Division
section -- module Hilbert16.Interior.GermReduction
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Flags.AnalyticGerm
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E} {b : F}
public abbrev RealGerm (a : E) := AnalyticGerm ℝ ℝ a
public def pull (u : E → F) (hu : AnalyticAt ℝ u a) (he : u a = b) : RealGerm b →+* RealGerm a where
  toFun g := ⟨g.val.compTendsto u (he ▸ hu.continuousAt.tendsto),by
    refine ⟨g.rep ∘ u,g.analytic.comp_of_eq hu he,?_⟩
    conv_rhs => rw [← of_rep g]
    rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' x y := by
    apply Subtype.ext
    rw [← of_rep x,← of_rep y]
    rfl
  map_add' x y := by
    apply Subtype.ext
    rw [← of_rep x,← of_rep y]
    rfl
theorem pull_of {u : E → F} (hu : AnalyticAt ℝ u a) (he : u a = b)
    {f : F → ℝ} (hf : AnalyticAt ℝ f b) : pull u hu he (of f hf) = of (f ∘ u) (hf.comp_of_eq hu he) := rfl
theorem of_sum {ι : Type} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i, AnalyticAt ℝ (f i) a) :
    of (fun z => ∑ i ∈ s, f i z) (s.analyticAt_fun_sum fun i _ => hf i) = ∑ i ∈ s, of (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert i t h ih =>
    simp only [Finset.sum_insert h]
    rw [← ih]
    rfl
theorem of_pow {f : E → ℝ} (hf : AnalyticAt ℝ f a) (m : ℕ) :
    of (fun x => f x ^ m) (hf.fun_pow m) = of f hf ^ m := by
  induction m with
  | zero => simp; rfl
  | succ n ih =>
    simp only [pow_succ]
    rw [← ih]
    rfl
variable {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
public def remainder (p : R →+* S) (v : S) (c : Fin m → R) := ∑ i, p (c i) * v^i.val
public def coefficients (p : R →+* S) (v : S) (m : ℕ) (I : Ideal S) : Submodule R (Fin m → R) where
  carrier := {c | remainder p v c ∈ I}
  zero_mem' := by simp [remainder]
  add_mem' {a b} ha hb := by
    change remainder p v (a+b) ∈ I
    simpa [remainder,add_mul,Finset.sum_add_distrib] using I.add_mem ha hb
  smul_mem' r a ha := by
    change remainder p v (r • a) ∈ I
    simpa [remainder,smul_eq_mul,Finset.mul_sum,mul_assoc] using I.mul_mem_left (p r) ha
theorem fg_of_remainders [IsNoetherianRing R] (p : R →+* S) (v : S) {I : Ideal S} {g : S}
    (hg : g ∈ I) (h : ∀ f ∈ I, ∃ (u : S) (c : Fin m → R), f = g*u + remainder p v c) : I.FG := by
  classical
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian (coefficients p v m I)
  let t := insert g (s.image (remainder p v))
  let J := Ideal.span (t : Set S)
  have hj : g ∈ J := Ideal.subset_span (Finset.mem_insert_self ..)
  have ht : J ≤ I := by
    apply Ideal.span_le.mpr
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact hg
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hf
    exact (show c ∈ coefficients p v m I from hs ▸ Submodule.subset_span hc)
  have hm : coefficients p v m I ≤ coefficients p v m J := by
    rw [← hs,Submodule.span_le]
    exact fun c hc => Ideal.subset_span (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc))
  refine ⟨t,le_antisymm ht fun f hf => ?_⟩
  obtain ⟨u,c,rfl⟩ := h f hf
  have hc : c ∈ coefficients p v m I := by
    change remainder p v c ∈ I
    simpa using I.sub_mem hf (I.mul_mem_right u hg)
  exact J.add_mem (J.mul_mem_right u hj) (hm hc)
end Hilbert16.Flags.AnalyticGerm
end
end -- module Hilbert16.Interior.GermReduction
section -- module Hilbert16.Interior.Noetherian
noncomputable section
open Set Function Filter
open scoped Topology
namespace Hilbert16.Flags.AnalyticGerm
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E}
private theorem fg_coordinates {I : Ideal (RealGerm a)} {g : RealGerm a} (hg : g ∈ I)
    [IsNoetherianRing (RealGerm (0 : F))]
    {v : F × ℝ → E} {w : E → F × ℝ}
    (hv : AnalyticAt ℝ v 0) (hv₀ : v 0 = a) (hw : AnalyticAt ℝ w a) (hw₀ : w a = 0)
    (he : ∀ z, v (w z) = z) (ho : ¬ (fun t : ℝ => g.rep (v (0,t))) =ᶠ[𝓝 0] 0) : I.FG := by
  obtain ⟨m,hm⟩ := Weierstrass.divide_germ (a := (0:F)) (g.analytic.comp_of_eq hv hv₀) ho
  let p := fun z => (w z).1
  let t := fun z => (w z).2
  have hp : AnalyticAt ℝ p a := analyticAt_fst.comp hw
  have hp₀ : p a = 0 := congrArg Prod.fst hw₀
  have ht : AnalyticAt ℝ t a := analyticAt_snd.comp hw
  apply fg_of_remainders (m := m) (pull p hp hp₀) (of t ht) hg
  intro f _
  obtain ⟨d,u,hd,hu,hf⟩ := hm _ (f.analytic.comp_of_eq hv hv₀)
  have hu' := hu.comp_of_eq hw hw₀
  let c := fun i y => d y i
  have hc (i) : AnalyticAt ℝ (c i) 0 := analyticAt_pi_iff.mp hd i
  let b := fun (i : Fin m) z => c i (p z) * t z ^ i.val
  have hb (i) : AnalyticAt ℝ (b i) a := ((hc i).comp_of_eq hp hp₀).mul (ht.fun_pow _)
  let r := fun z => ∑ i, b i z
  have hr : AnalyticAt ℝ r a := Finset.univ.analyticAt_fun_sum fun i _ => hb i
  have heq : f.rep =ᶠ[𝓝 a] (g.rep * (u ∘ w)) + r := by
    have hw' : Tendsto w (𝓝 a) (𝓝 0) := hw₀ ▸ hw.continuousAt.tendsto
    filter_upwards [hw'.eventually hf] with z hz
    simpa only [comp_apply,he,Pi.add_apply,Pi.mul_apply,r,b,c,p,t,Weierstrass.tailPoly] using hz
  have heq' := (of_eq f.analytic ((g.analytic.mul hu').add hr)).mpr heq
  rw [of_add (g.analytic.mul hu') hr,of_mul g.analytic hu',of_rep g,of_rep f] at heq'
  refine ⟨of _ hu',fun i => of _ (hc i),heq'.trans ?_⟩
  have hrem : of r hr = remainder (pull p hp hp₀) (of t ht) (fun i => of _ (hc i)) := by
    rw [show of r hr = ∑ i, of _ (hb i) from of_sum Finset.univ hb]
    apply Finset.sum_congr rfl
    intro i _
    rw [pull_of hp hp₀ (hc i),← of_pow ht i.val]
    rfl
  rw [hrem]
private theorem fg_of_nonzero [FiniteDimensional ℝ F] {I : Ideal (RealGerm a)} {g : RealGerm a} (hg : g ∈ I) (hn : g ≠ 0)
    [IsNoetherianRing (RealGerm (0 : F))] (e : (F × ℝ) ≃L[ℝ] E) : I.FG := by
  let v := fun z => a + e z
  let w := fun z => e.symm (z-a)
  have hv : AnalyticAt ℝ v 0 := analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)
  have hw : AnalyticAt ℝ w a := (e.symm.toContinuousLinearMap.analyticAt _).comp
    (analyticAt_id.sub analyticAt_const)
  have hv₀ : v 0 = a := by simp [v]
  have hw₀ : w a = 0 := by simp [w]
  have he (z) : v (w z) = z := by simp [v,w]
  have ho : ¬ (g.rep ∘ v) =ᶠ[𝓝 0] 0 := by
    intro h
    apply hn
    rw [← of_rep g,of_eq_zero]
    filter_upwards [(show Tendsto w (𝓝 a) (𝓝 0) from hw₀ ▸ hw.continuousAt.tendsto).eventually h]
      with z hz
    simpa only [comp_apply,he,Pi.zero_apply] using hz
  obtain ⟨s,hs⟩ := WeierstrassCoordinates.vertical_germ (g.analytic.comp_of_eq hv hv₀) ho
  refine fg_coordinates (v := v ∘ s) (w := s.symm ∘ w) hg
    (hv.comp_of_eq (s.toContinuousLinearMap.analyticAt _) s.map_zero) (by simp [hv₀])
    ((s.symm.toContinuousLinearMap.analyticAt _).comp hw) (by simp [hw₀]) ?_ hs
  exact fun z => by simp [he]
theorem real_noetherian [FiniteDimensional ℝ E] (a : E) : IsNoetherianRing (RealGerm a) := by
  generalize hn : Module.finrank ℝ E = n
  induction n generalizing E with
  | zero =>
    have : Subsingleton E := Module.finrank_zero_iff.mp hn
    apply isNoetherianRing_of_surjective ℝ (RealGerm a) (constant a)
    intro g
    refine ⟨g.rep a,?_⟩
    have he : (fun _ : E => g.rep a) =ᶠ[𝓝 a] g.rep :=
      Eventually.of_forall fun z => congrArg g.rep (Subsingleton.elim a z)
    exact ((of_eq analyticAt_const g.analytic).mpr he).trans (of_rep g)
  | succ n ih =>
    let F := Fin n → ℝ
    have : IsNoetherianRing (RealGerm (0 : F)) := ih _ (by simp [F])
    let e : (F × ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod,hn]
      simp [F])
    apply (isNoetherianRing_iff_ideal_fg _).mpr
    intro I
    by_cases h : ∃ g ∈ I, g ≠ 0
    · obtain ⟨g,hg,hn⟩ := h
      exact fg_of_nonzero hg hn e
    push Not at h
    have he : I = ⊥ := bot_unique fun g hg => h g hg
    rw [he]
    exact Submodule.fg_bot
end Hilbert16.Flags.AnalyticGerm
end
end -- module Hilbert16.Interior.Noetherian
section -- module Hilbert16.Interior.Probe
noncomputable section
open Set Function Filter
open scoped Topology
namespace Hilbert16.Probe
open Flags.AnalyticGerm
variable {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {x : E} {K : Set E}
public def Combination [Fintype κ] (f : E → ℝ) (g : κ → E → ℝ) (x : E) :=
  ∃ c : κ → E → ℝ, (∀ i, AnalyticAt ℝ (c i) x) ∧
    ∀ᶠ z in 𝓝 x, f z = ∑ i, c i z * g i z
omit [FiniteDimensional ℝ E] in
theorem Combination.near [Fintype κ] {f : E → ℝ} {g : κ → E → ℝ} (h : Combination f g x) :
    ∀ᶠ y in 𝓝 x, Combination f g y := by
  obtain ⟨c,hc,he⟩ := h
  filter_upwards [eventually_all.mpr fun i => (hc i).eventually_analyticAt,
    eventually_eventually_nhds.mpr he] with y hy he
  exact ⟨c,hy,he⟩
omit [FiniteDimensional ℝ E] in
theorem of_span [Fintype κ] {f : E → ℝ} {g : κ → E → ℝ} (hf : AnalyticAt ℝ f x)
    (hg : ∀ i, AnalyticAt ℝ (g i) x)
    (h : of f hf ∈ Submodule.span (RealGerm x) (range fun i => of (g i) (hg i))) :
    Combination f g x := by
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  let w := fun i => (b i).rep * g i
  have hw (i) : AnalyticAt ℝ (w i) x := (b i).analytic.mul (hg i)
  have he : of (fun z => ∑ i, w i z) (Finset.univ.analyticAt_fun_sum fun i _ => hw i) = of f hf := by
    rw [of_sum Finset.univ hw,← hb]
    apply Finset.sum_congr rfl
    intro i _
    rw [show of _ (hw i) = of _ (b i).analytic * of _ (hg i) from rfl,of_rep]
    rfl
  exact ⟨fun i => (b i).rep,fun i => (b i).analytic,(of_eq _ _).mp he.symm⟩
theorem finite_generators {g : κ → E → ℝ} (hg : ∀ i, AnalyticAt ℝ (g i) x) (k : κ) :
    ∃ S : Finset κ, k ∈ S ∧ ∀ i, Combination (g i) (fun j : ↥S => g j.val) x := by
  classical
  have : IsNoetherianRing (RealGerm x) := real_noetherian x
  let b := fun i => of (g i) (hg i)
  obtain ⟨U,hu,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range b)).mp
    (IsNoetherian.noetherian (Submodule.span (RealGerm x) (range b)))
  choose l hl using (show ∀ u : U, ∃ j, b j = u.val from fun u => hu u.property)
  let S := insert k (Finset.univ.image l)
  have hs : (U : Set (RealGerm x)) ⊆ range (fun j : ↥S => b j.val) := by
    intro y hy
    let u : U := ⟨y,hy⟩
    exact ⟨⟨l u,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ u))⟩,hl u⟩
  refine ⟨S,Finset.mem_insert_self ..,fun i => of_span (hg i) (fun j : ↥S => hg j.val) ?_⟩
  apply Submodule.span_mono hs
  rw [← he]
  exact Submodule.subset_span (mem_range_self i)
public def test (v : ι → E → E) (f : E → ℝ) : List ι → E → ℝ
  | [] => f
  | i::w => fun z => fderiv ℝ (test v f w) z (v i z)
variable {v : ι → E → E} {f : E → ℝ}
omit [FiniteDimensional ℝ E] in
theorem analytic (hv : ∀ i, AnalyticAt ℝ (v i) x) (hf : AnalyticAt ℝ f x) (w : List ι) :
    AnalyticAt ℝ (test v f w) x := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact analytic_bilin (ContinuousLinearMap.id ℝ _) ih.fderiv (hv i)
public def Closed (v : ι → E → E) (f : E → ℝ) (S : Finset (List ι)) (x : E) : Prop :=
  [] ∈ S ∧ ∀ (w : ↥S) (i : ι),
    Combination (test v f (i::w.val)) (fun j : ↥S => test v f j.val) x
theorem local_closed [Fintype ι] (hv : ∀ i, AnalyticAt ℝ (v i) x) (hf : AnalyticAt ℝ f x) :
    ∃ S : Finset (List ι), ∀ᶠ y in 𝓝 x, Closed v f S y := by
  obtain ⟨S,hs,he⟩ := finite_generators (analytic hv hf) []
  refine ⟨S,(Eventually.of_forall fun _ => hs).and ?_⟩
  exact eventually_all.mpr fun w : ↥S => eventually_all.mpr fun i => (he (i::w.val)).near
theorem finite_cover [Fintype ι] (hk : IsCompact K) (hv : ∀ i, AnalyticOnNhd ℝ (v i) K)
    (hf : AnalyticOnNhd ℝ f K) :
    ∃ S : Finset (List ι), ∀ x ∈ K, ∃ T ⊆ S, Closed v f T x := by
  classical
  choose s hs using (show ∀ x : K, ∃ S : Finset (List ι), ∀ᶠ y in 𝓝 x.val, Closed v f S y from
    fun x => local_closed (fun i => hv i _ x.property) (hf _ x.property))
  let U := fun x : K => interior {y | Closed v f (s x) y}
  have hu : K ⊆ ⋃ x, U x := fun x hx =>
    mem_iUnion_of_mem ⟨x,hx⟩ (mem_interior_iff_mem_nhds.mpr (hs ⟨x,hx⟩))
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover U (fun _ => isOpen_interior) hu
  refine ⟨t.biUnion s,fun x hx => ?_⟩
  obtain ⟨u,hu,hx⟩ := mem_iUnion₂.mp (ht hx)
  exact ⟨s u,Finset.subset_biUnion_of_mem s hu,interior_subset (s := {y | Closed v f (s u) y}) hx⟩
end Hilbert16.Probe
end
end -- module Hilbert16.Interior.Probe
section -- module Hilbert16.Interior.ProbePath
noncomputable section
open Set Function Filter
open scoped Topology
namespace Hilbert16.Probe
variable {κ ι : Type} [Fintype κ] [Fintype ι]
public abbrev Vec (κ : Type) := κ → ℝ
public def mat (z : κ → κ → ℝ) : Vec κ →L[ℝ] Vec κ :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Matrix.of z))
theorem mat_apply (z : κ → κ → ℝ) (u : Vec κ) (i : κ) :
    mat z u i = ∑ j, z i j*u j := rfl
theorem mat_continuous : Continuous (mat (κ := κ)) := by
  let L : (κ → κ → ℝ) →ₗ[ℝ] (Vec κ →L[ℝ] Vec κ) := {
    toFun := mat
    map_add' := by intro x y; ext u i; simp [mat_apply,add_mul,Finset.sum_add_distrib]
    map_smul' := by intro c x; ext u i; simp [mat_apply,Finset.mul_sum,mul_assoc] }
  exact L.continuous_of_finiteDimensional
theorem zero_path {a : ℝ} {y : ℝ → Vec κ} {q : ℝ → κ → κ → ℝ}
    (hq : ContinuousAt q a) (h₀ : y a = 0)
    (hy : ∀ᶠ t in 𝓝 a, ∀ i, HasDerivAt (fun s => y s i) (∑ j, q t i j * y t j) t) :
    y =ᶠ[𝓝 a] 0 := by
  let A := fun t => mat (q t)
  have hc : ContinuousAt A a := mat_continuous.continuousAt.comp hq
  have h : ∀ᶠ t in 𝓝 a, ‖A t‖₊ < ‖A a‖₊ + 1 :=
    hc.nnnorm.eventually_lt continuousAt_const (lt_add_one _)
  refine ODE_solution_unique_of_eventually (v := fun t z => A t z)
    (s := fun _ => univ) (K := ‖A a‖₊ + 1) ?_ ?_ ?_ h₀
  · exact h.mono fun t ht => ((A t).lipschitz.weaken ht.le).lipschitzOnWith
  · exact hy.mono fun t ht => ⟨hasDerivAt_pi.mpr ht,mem_univ _⟩
  exact Eventually.of_forall fun t => ⟨by simp,mem_univ _⟩
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : ι → E → E} {f : E → ℝ} {x : E} {S : Finset (List ι)}
theorem Closed.path (h : Closed v f S x) (hv : ∀ i, AnalyticAt ℝ (v i) x)
    (hf : AnalyticAt ℝ f x) (hz : ∀ w ∈ S, test v f w x = 0) {γ : ℝ → E} {a : ℝ}
    {p : ℝ → ι → ℝ} (hp : ContinuousAt p a) (hx : γ a = x)
    (hd : ∀ᶠ t in 𝓝 a, HasDerivAt γ (∑ i, p t i • v i (γ t)) t) :
    f ∘ γ =ᶠ[𝓝 a] 0 := by
  classical
  let u := fun w : ↥S => test v f w.val
  choose c hc he using h.2
  let y := fun t w => u w (γ t)
  let q := fun t w j => ∑ i, p t i * c w i j (γ t)
  have hγ : Tendsto γ (𝓝 a) (𝓝 x) := hx ▸ hd.self_of_nhds.continuousAt.tendsto
  have hq : ContinuousAt q a := by
    refine continuousAt_pi.mpr fun w => continuousAt_pi.mpr fun j => ?_
    exact tendsto_finsetSum _ fun i _ =>
      ((continuous_apply i).continuousAt.comp hp).mul ((hc w i j).continuousAt.comp_of_eq
        hd.self_of_nhds.continuousAt hx)
  have h₀ : y a = 0 := by funext w; simpa [y,u,hx] using hz w.val w.property
  have hy : ∀ᶠ t in 𝓝 a, ∀ w, HasDerivAt (fun s => y s w) (∑ j, q t w j * y t j) t := by
    refine eventually_all.mpr fun w : ↥S => ?_
    filter_upwards [hd,hγ.eventually (analytic hv hf w.val).eventually_analyticAt,
      hγ.eventually (eventually_all.mpr (he w))] with t hd hu he
    refine (hu.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
    simp only [map_sum,map_smul,smul_eq_mul]
    change ∑ i, p t i * test v f (i::w.val) (γ t) = _
    simp_rw [he,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [q,y,u,Finset.sum_mul,mul_assoc]
  exact (zero_path hq h₀ hy).mono fun _ ht => congrFun ht ⟨[],h.1⟩
end Hilbert16.Probe
end
end -- module Hilbert16.Interior.ProbePath
section -- module Hilbert16.Interior.ProbeRays
noncomputable section
open Set Function Filter
open scoped Topology
namespace Hilbert16.Probe
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem on_rays {f : X → ℝ} {x : X} (hf : AnalyticAt ℝ f x)
    (h : ∀ u, (fun t : ℝ => f (x + t • u)) =ᶠ[𝓝 0] 0) : f =ᶠ[𝓝 x] 0 := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds _ hr] with y hy
  have ha : AnalyticOnNhd ℝ (fun t : ℝ => f (x + t • (y-x))) (Icc 0 1) := by
    intro t ht
    have hin : x + t • (y-x) ∈ Metric.ball x r := by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by simpa [dist_eq_norm] using hy)
    exact (he hin).comp (f := fun t : ℝ => x + t • (y-x))
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have hh := ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => (0:ℝ)) (fun _ _ => analyticAt_const)
    isPreconnected_Icc (left_mem_Icc.mpr zero_le_one) (h (y-x)) (right_mem_Icc.mpr zero_le_one)
  simpa using hh
theorem fiber_paths {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {F : X → Y} {f : X → ℝ} {x : X}
    (hF : AnalyticAt ℝ F x) (hi : Surjective (fderiv ℝ F x)) (hf : AnalyticAt ℝ f x)
    (h : ∀ γ : ℝ → X, AnalyticAt ℝ γ 0 → γ 0 = x → (∀ᶠ t in 𝓝 0, F (γ t) = F x) →
      f ∘ γ =ᶠ[𝓝 0] 0) : ∀ᶠ z in 𝓝 x, F z = F x → f z = 0 := by
  obtain ⟨R,hR,hx,he⟩ := regular_retraction hF hi
  have hz : f ∘ R =ᶠ[𝓝 x] 0 := by
    apply on_rays (hf.comp_of_eq hR hx)
    intro u
    let g := fun t : ℝ => x + t • u
    have hg : AnalyticAt ℝ g 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have h0 : g 0 = x := by simp [g]
    apply h (R ∘ g) (hR.comp_of_eq hg h0) (by simp [h0,hx])
    exact ((show Tendsto g (𝓝 0) (𝓝 x) from h0 ▸ hg.continuousAt.tendsto).eventually he).mono
      fun _ hh => hh.1
  filter_upwards [hz,he] with z hz he hF
  simpa [he.2 hF] using hz
variable {ι : Type} {v : ι → X → X} {f : X → ℝ} {x : X}
theorem first_nonzero [DecidableEq ι] (hf : f x = 0) {w : List ι} (hw : test v f w x ≠ 0) :
    ∃ j ∈ w.tails.toFinset, test v f j x = 0 ∧ ∃ i, fderiv ℝ (test v f j) x (v i x) ≠ 0 := by
  induction w with
  | nil => exact (hw hf).elim
  | cons i w ih =>
    by_cases he : test v f w x = 0
    · exact ⟨w,by simp,he,i,hw⟩
    obtain ⟨j,hj,he,hv⟩ := ih he
    exact ⟨j,by simpa using Finset.mem_insert_of_mem (b := i::w) hj,he,hv⟩
end Hilbert16.Probe
end
end -- module Hilbert16.Interior.ProbeRays
section -- module Hilbert16.Interior.TangentDirections
noncomputable section
open Set Function Module
namespace Hilbert16.TangentDirections
variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
public def solve (A : Y →L[ℝ] Y) : Y →ₗ[ℝ] Y :=
  let b := finBasis ℝ Y
  b.equivFun.symm.toLinearMap.comp
    ((Matrix.cramer (LinearMap.toMatrix b b A.toLinearMap)).comp b.equivFun.toLinearMap)
theorem cramer (A : Y →L[ℝ] Y) (y : Y) : A (solve A y) = determinant A • y := by
  let b := finBasis ℝ Y
  let M := LinearMap.toMatrix b b A.toLinearMap
  have he : b.equivFun (solve A y) = Matrix.cramer M (b.equivFun y) :=
    b.equivFun.apply_symm_apply _
  apply b.equivFun.injective
  rw [map_smul]
  have hm : M.det = determinant A := LinearMap.det_toMatrix b _
  rw [← hm,← Matrix.mulVec_cramer,← he]
  exact (LinearMap.toMatrix_mulVec_repr b b A.toLinearMap _).symm
theorem analytic_solve (z : (Y →L[ℝ] Y) × Y) : AnalyticAt ℝ (fun w => solve w.1 w.2) z := by
  let b := finBasis ℝ Y
  let c := b.equivFun.symm.toContinuousLinearEquiv
  have h : AnalyticAt ℝ (fun w : (Y →L[ℝ] Y) × Y =>
      Matrix.cramer (LinearMap.toMatrix b b w.1.toLinearMap) (b.equivFun w.2)) z := by
    apply analyticAt_pi_iff.mpr
    intro i
    simp_rw [Matrix.cramer_apply,Matrix.det_apply']
    apply Finset.analyticAt_fun_sum
    intro σ _
    apply analyticAt_const.mul
    apply Finset.analyticAt_fun_prod
    intro j _
    let q := LinearMap.toContinuousLinearMap (b.coord (σ j))
    simp_rw [Matrix.updateCol_apply,LinearMap.toMatrix_apply]
    by_cases hj : j = i
    · subst j
      simp only [↓reduceIte]
      exact (q.analyticAt _).comp (analyticAt_snd (𝕜 := ℝ) (p := z))
    simp only [hj,↓reduceIte]
    exact (q.analyticAt _).comp (((ContinuousLinearMap.apply ℝ Y (b j)).analyticAt _).comp (analyticAt_fst (𝕜 := ℝ) (p := z)))
  exact (c.toContinuousLinearMap.analyticAt _).comp h
public def tangent (A : X →L[ℝ] Y) (B : Y →L[ℝ] X) : X →ₗ[ℝ] X :=
  determinant (A.comp B) • LinearMap.id -
    B.toLinearMap.comp ((solve (A.comp B)).comp A.toLinearMap)
omit [FiniteDimensional ℝ X] in
theorem tangent_eq (A : X →L[ℝ] Y) (B : Y →L[ℝ] X) (u : X) :
    tangent A B u = determinant (A.comp B) • u - B (solve (A.comp B) (A u)) := rfl
omit [FiniteDimensional ℝ X] in
theorem null (A : X →L[ℝ] Y) (B : Y →L[ℝ] X) (u : X) : A (tangent A B u) = 0 := by
  rw [tangent_eq,map_sub,map_smul]
  exact sub_eq_zero.mpr (cramer (A.comp B) (A u)).symm
omit [FiniteDimensional ℝ X] in
theorem on_ker {A : X →L[ℝ] Y} (B : Y →L[ℝ] X) {u : X} (hu : A u = 0) :
    tangent A B u = determinant (A.comp B) • u := by simp [tangent_eq,hu]
theorem expansion {A : X →L[ℝ] Y} {B : Y →L[ℝ] X} {u : X} (hu : A u = 0)
    (hd : determinant (A.comp B) ≠ 0) : u = ∑ i, ((finBasis ℝ X).repr u i /
      determinant (A.comp B)) • tangent A B (finBasis ℝ X i) := by
  simp only [div_eq_inv_mul,mul_smul,← Finset.smul_sum,← map_smul,← map_sum,
    Basis.sum_repr]
  rw [map_smul,on_ker B hu,inv_smul_smul₀ hd]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [FiniteDimensional ℝ X] in
theorem analytic_tangent {A : E → X →L[ℝ] Y} {z : E} (h : AnalyticAt ℝ A z)
    (B : Y →L[ℝ] X) (u : X) : AnalyticAt ℝ (fun w => tangent (A w) B u) z := by
  have hc : AnalyticAt ℝ (fun w => (A w).comp B) z :=
    analytic_bilin (ContinuousLinearMap.compL ℝ Y X Y) h analyticAt_const
  have ha : AnalyticAt ℝ (fun w => A w u) z := ((ContinuousLinearMap.apply ℝ Y u).analyticAt _).comp h
  have hv := (analytic_solve ((A z).comp B,A z u)).comp_of_eq (hc.prod ha) rfl
  change AnalyticAt ℝ (fun w => solve ((A w).comp B) (A w u)) z at hv
  have hd : AnalyticAt ℝ (fun w => determinant ((A w).comp B) • u) z :=
    ((analytic_determinant ((A z).comp B)).comp_of_eq hc rfl).smul analyticAt_const
  rw [show (fun w => tangent (A w) B u) = (fun w => determinant ((A w).comp B) • u) -
    (fun w => B (solve ((A w).comp B) (A w u))) from funext fun w => tangent_eq _ _ _]
  exact hd.sub ((B.analyticAt _).comp hv)
end Hilbert16.TangentDirections
end
end -- module Hilbert16.Interior.TangentDirections
section -- module Hilbert16.Interior.TangentPaths
noncomputable section
open Set Function Module Filter
open scoped Topology
namespace Hilbert16.TangentDirections
variable {P X Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
public abbrev Index (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] := Fin (finrank ℝ X)
public def dir (F : P × X → Y) (B : Y →L[ℝ] X) (i : Index X) (z : P × X) : P × X :=
  (0,tangent (jac F z) B (finBasis ℝ X i))
public def minor (F : P × X → Y) (B : Y →L[ℝ] X) (z : P × X) :=
  determinant ((jac F z).comp B)
variable {F : P × X → Y} {B : Y →L[ℝ] X} {z : P × X} {p : P} {x : X}
theorem analytic_dir (h : AnalyticAt ℝ F z) (i : Index X) : AnalyticAt ℝ (dir F B i) z :=
  analyticAt_const.prod (analytic_tangent (analytic_jac h) B _)
omit [FiniteDimensional ℝ X] in
theorem analytic_minor (h : AnalyticAt ℝ F z) : AnalyticAt ℝ (minor F B) z :=
  (analytic_determinant _).comp (analytic_bilin (ContinuousLinearMap.compL ℝ Y X Y)
    (analytic_jac h) analyticAt_const)
theorem lifted_path (hF : AnalyticAt ℝ F (p,x)) (hd : minor F B (p,x) ≠ 0)
    {γ : ℝ → X} (ha : AnalyticAt ℝ γ 0) (hx : γ 0 = x) (hz : ∀ᶠ t in 𝓝 0, F (p,γ t) = F (p,x)) :
    ∃ c : ℝ → Index X → ℝ, ContinuousAt c 0 ∧ ∀ᶠ t in 𝓝 0,
      HasDerivAt (fun s => (p,γ s)) (∑ i, c t i • dir F B i (p,γ t)) t := by
  let g := fun t => (p,γ t)
  have hg : AnalyticAt ℝ g 0 := analyticAt_const.prod ha
  have hg₀ : g 0 = (p,x) := by simp [g,hx]
  have hgt : Tendsto g (𝓝 0) (𝓝 (p,x)) := hg₀ ▸ hg.continuousAt.tendsto
  let c := fun t i => (finBasis ℝ X).repr (deriv γ t) i / minor F B (g t)
  have hm : AnalyticAt ℝ (minor F B) (p,x) := analytic_minor hF
  have hc : ContinuousAt c 0 := by
    refine continuousAt_pi.mpr fun i => ?_
    let b := LinearMap.toContinuousLinearMap ((finBasis ℝ X).coord i)
    exact (b.continuous.continuousAt.comp ha.deriv.continuousAt).div
      (hm.continuousAt.comp_of_eq hg.continuousAt hg₀) (hg₀.symm ▸ hd)
  refine ⟨c,hc,?_⟩
  filter_upwards [ha.eventually_analyticAt,hgt.eventually hF.eventually_analyticAt,
    hgt.eventually (hm.continuousAt.eventually_ne hd),eventually_eventually_nhds.mpr hz] with t ha hf hd he
  have hv := (hasDerivAt_const t p).prodMk ha.differentiableAt.hasDerivAt
  have h₀ : jac F (p,γ t) (deriv γ t) = 0 :=
    (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt t hv).unique
      ((hasDerivAt_const t (F (p,x))).congr_of_eventuallyEq he)
  refine hv.congr_deriv ?_
  have hi := congrArg (ContinuousLinearMap.inr ℝ P X) (expansion h₀ hd)
  simp only [map_sum,map_smul] at hi
  exact hi
theorem vanishing {f : P × X → ℝ} (hF : AnalyticAt ℝ F (p,x)) (hf : AnalyticAt ℝ f (p,x))
    (hd : minor F B (p,x) ≠ 0) {S : Finset (List (Index X))}
    (hs : Probe.Closed (dir F B) f S (p,x)) (hz : ∀ w ∈ S, Probe.test (dir F B) f w (p,x) = 0) :
    ∀ᶠ y in 𝓝 x, F (p,y) = F (p,x) → f (p,y) = 0 := by
  have hi : Surjective (fderiv ℝ (fun y => F (p,y)) x) := by
    rw [← jac_eq hF]
    intro y
    obtain ⟨w,hw⟩ := ((determinant_ne_zero _).mp hd).2 y
    exact ⟨B w,hw⟩
  exact Probe.fiber_paths (hF.comp (analyticAt_const.prod analyticAt_id)) hi
    (hf.comp (analyticAt_const.prod analyticAt_id)) fun γ ha hx he => by
    obtain ⟨c,hc,hd⟩ := lifted_path hF hd ha hx he
    exact hs.path (analytic_dir hF) hf hz hc (congrArg (Prod.mk p) hx) hd
end Hilbert16.TangentDirections
end
end -- module Hilbert16.Interior.TangentPaths
section -- module Hilbert16.Interior.RankIncrease
noncomputable section
open Set Function Module Filter
open scoped Topology
namespace Hilbert16.TangentDirections
variable {P X Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem prod_surjective {A : X →L[ℝ] Y} {b : X →L[ℝ] ℝ} (hA : Surjective A)
    {u : X} (hu : A u = 0) (hb : b u ≠ 0) : Surjective (A.prod b) := by
  rintro ⟨y,t⟩
  obtain ⟨x,hx⟩ := hA y
  refine ⟨x+((t-b x)/b u) • u,?_⟩
  change (A _,b _) = _
  simp [map_add,map_smul,hu,hb,hx]
public def lift (F : P × X → Y) (f : P × X → ℝ) (z : P × X) := (F z,f z)
variable {K : Set (P × X)} {F : P × X → Y} {f : P × X → ℝ} {z : P × X}
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem jac_lift (hF : AnalyticAt ℝ F z) (hf : AnalyticAt ℝ f z) :
    jac (lift F f) z = (jac F z).prod (jac f z) := by
  unfold jac lift
  rw [(hF.differentiableAt.hasFDerivAt.prodMk hf.differentiableAt.hasFDerivAt).fderiv]
  rfl
public def RegularTests (K : Set (P × X)) (F : P × X → Y) (f : P × X → ℝ)
    (S : Finset (P × X → ℝ)) (p : P) (x : X) : Prop :=
  (p,x) ∈ K → f (p,x) = 0 →
    (∀ᶠ y in 𝓝 x, F (p,y) = F (p,x) → f (p,y) = 0) ∨
      ∃ g ∈ S, g (p,x) = 0 ∧ Surjective (jac (lift F g) (p,x))
theorem tests_of_minor (hk : IsCompact K) (hF : AnalyticOnNhd ℝ F K) (hf : AnalyticOnNhd ℝ f K)
    (B : Y →L[ℝ] X) : ∃ S : Finset (P × X → ℝ),
      (∀ g ∈ S, AnalyticOnNhd ℝ g K) ∧ ∀ p x, minor F B (p,x) ≠ 0 → RegularTests K F f S p x := by
  classical
  let v := dir F B
  let t := Probe.test v f
  have hv (i) : AnalyticOnNhd ℝ (v i) K := fun z hz => analytic_dir (hF z hz) _
  have ht (i) : AnalyticOnNhd ℝ (t i) K := fun z hz => Probe.analytic (fun j => hv j z hz) (hf z hz) i
  obtain ⟨W,hW⟩ := Probe.finite_cover hk hv hf
  let S := W.biUnion fun w => w.tails.toFinset
  refine ⟨S.image t,?_,fun p x hd hx h0 => ?_⟩
  · rintro g hg
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hg
    exact ht j
  obtain ⟨T,hT,hc⟩ := hW _ hx
  by_cases h : ∀ w ∈ T, t w (p,x) = 0
  · exact Or.inl (vanishing (hF _ hx) (hf _ hx) hd hc h)
  push Not at h
  obtain ⟨w,hw,h⟩ := h
  obtain ⟨j,hj,hz,i,hi⟩ := Probe.first_nonzero h0 h
  have hj' : j ∈ S := Finset.mem_biUnion.mpr ⟨w,hT hw,hj⟩
  refine Or.inr ⟨t j,Finset.mem_image_of_mem _ hj',hz,?_⟩
  rw [jac_lift (hF _ hx) (ht j _ hx)]
  have hs : Surjective (jac F (p,x)) := by
    intro y
    obtain ⟨u,hu⟩ := ((determinant_ne_zero _).mp hd).2 y
    exact ⟨B u,hu⟩
  exact prod_surjective hs (null _ B (finBasis ℝ X i)) hi
theorem finite_rank_tests (hk : IsCompact K) (hF : AnalyticOnNhd ℝ F K) (hf : AnalyticOnNhd ℝ f K) :
    ∃ S : Finset (P × X → ℝ), (∀ g ∈ S, AnalyticOnNhd ℝ g K) ∧
      ∀ p x, Surjective (jac F (p,x)) → RegularTests K F f S p x := by
  classical
  choose s hs ht using (show ∀ i : MinorIndex X Y, ∃ S : Finset (P × X → ℝ),
    (∀ g ∈ S, AnalyticOnNhd ℝ g K) ∧ ∀ p x, minor F (columns i) (p,x) ≠ 0 →
      RegularTests K F f S p x from fun i => tests_of_minor hk hF hf (columns i))
  refine ⟨Finset.univ.biUnion s,?_,fun p x hi hx hz => ?_⟩
  · intro g hg
    obtain ⟨i,_,hg⟩ := Finset.mem_biUnion.mp hg
    exact hs _ _ hg
  obtain ⟨i,hi⟩ := exists_columns_bijective hi
  rcases ht i p x ((determinant_ne_zero _).mpr hi) hx hz with h|⟨g,hg,h⟩
  · exact Or.inl h
  exact Or.inr ⟨g,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hg⟩,h⟩
end Hilbert16.TangentDirections
end
end -- module Hilbert16.Interior.RankIncrease
section -- module Hilbert16.Interior.PlaneLocus
noncomputable section
open Set Function Filter Dulac
open scoped Topology
namespace Hilbert16.Geometry
open GlobalGraph TangentDirections
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : X → Y} {s : Set X} {u : X → Plane} {i : Bool} {V : Plane → Plane}
theorem eq_of_axes {a b : Plane} (i : Bool) (h : axis i a = axis i b)
    (h' : axis (!i) a = axis (!i) b) : a = b := by
  cases i
  · exact Prod.ext h' h
  exact Prod.ext h h'
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem one_kernel {A : X →L[ℝ] Y} {D : X →L[ℝ] Plane}
    (h : Surjective (A.prod ((axis i).comp D))) (hi : ¬ Surjective (A.prod D))
    {v : X} (hv : A v = 0) (hw : axis i (D v) = 0) : D v = 0 := by
  apply eq_of_axes i (by simpa using hw)
  rw [map_zero]
  by_contra hn
  apply hi
  have H := prod_surjective h (u := v) (b := (axis (!i)).comp D) (Prod.ext hv hw) hn
  rintro ⟨y,t⟩
  obtain ⟨w,h⟩ := H ((y,axis i t),axis (!i) t)
  exact ⟨w,Prod.ext (congrArg (fun z => z.1.1) h)
    (eq_of_axes i (congrArg (fun z => z.1.2) h) (congrArg Prod.snd h))⟩
public def Active (F : X → Y) (u : X → Plane) (i : Bool) (x : X) :=
  ∃ v, fderiv ℝ F x v = 0 ∧ axis i (fderiv ℝ u x v) ≠ 0
public def Crossing (F : X → Y) (u : X → Plane) (V : Plane → Plane) (x : X) :=
  ∃ v, fderiv ℝ F x v = 0 ∧ det (V (u x)) (fderiv ℝ u x v) ≠ 0
public def LowRank (F : X → Y) (u : X → Plane) (x : X) :=
  ¬ Surjective ((fderiv ℝ F x).prod (fderiv ℝ u x))
theorem lowRank_at_edge (h : Locus F s) (hu : AnalyticOnNhd ℝ u s) {x : X} (hx : x ∈ s)
    (he : u x ∉ interior (u '' s)) : LowRank F u x := by
  intro h'
  obtain ⟨g,_,_,he'⟩ := h.lift hx (hu x hx) h'
  exact he (mem_interior_iff_mem_nhds.mpr (he'.mono fun t h => ⟨g t,h⟩))
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem projects_of_lowRank (h : Locus F s) (hu : AnalyticOnNhd ℝ u s)
    (hi : ∀ x ∈ s, Active F u i x) (he : ∀ x ∈ s, LowRank F u x) :
    Projects F s ((axis i) ∘ u) u := by
  have hd (x) (hx : x ∈ s) : fderiv ℝ ((axis i) ∘ u) x = (axis i).comp (fderiv ℝ u x) :=
    ((axis i).hasFDerivAt.comp x (hu x hx).differentiableAt.hasFDerivAt).fderiv
  have hr (x) (hx : x ∈ s) : Surjective ((fderiv ℝ F x).prod ((axis i).comp (fderiv ℝ u x))) := by
    obtain ⟨v,hv,hw⟩ := hi x hx
    exact prod_surjective (h.regular _ hx) hv hw
  refine ⟨h,fun x hx => ((axis i).analyticAt _).comp (hu x hx),hu,
    fun x hx => by rw [hd x hx]; exact hr x hx,?_⟩
  intro x hx v hv hw
  rw [hd x hx] at hw
  exact one_kernel (hr x hx) (he x hx) hv hw
theorem det_smul_right (a b : Plane) (r : ℝ) : det a (r • b) = r * det a b := by
  change a.1*(r*b.2)-a.2*(r*b.1) = r*(a.1*b.2-a.2*b.1)
  ring
theorem crossing_graph {t : X → ℝ} {g : ℝ → Plane} (h : Projects F s t u)
    (he : ∀ x ∈ s, u x = g (t x)) {x : X} (hx : x ∈ s) :
    Crossing F u V x ↔ det (V (g (t x))) (deriv g (t x)) ≠ 0 := by
  rw [← he x hx]
  constructor
  · rintro ⟨v,hv,hd⟩ hz
    rw [h.factors_derivative he hx hv,det_smul_right,hz,mul_zero] at hd
    exact hd rfl
  intro hd
  obtain ⟨v,hv,_,hu⟩ := h.tangent he hx
  exact ⟨v,hv,hu.symm ▸ hd⟩
public def Kind (V : Plane → Plane) (U : Set Plane) :=
  U.Subsingleton ∨ (∀ x ∈ U, V x = 0) ∨ TransversePiece V U ∨ TangentPiece V U
public def UniformTest (s : Set X) (f : X → Prop) := (∀ x ∈ s, f x) ∨ (∀ x ∈ s, ¬ f x)
theorem image_kind (h : Locus F s) (hu : AnalyticOnNhd ℝ u s) (he : ∀ x ∈ s, LowRank F u x)
    (ha : ∀ i, UniformTest s (Active F u i)) (hz : UniformTest s (fun x => V (u x) = 0))
    (hc : UniformTest s (Crossing F u V)) : Kind V (u '' s) := by
  rcases hz with hz|hz
  · exact Or.inr (Or.inl (by rintro _ ⟨x,hx,rfl⟩; exact hz x hx))
  by_cases hi : ∃ i, ∀ x ∈ s, Active F u i x
  swap
  · left
    apply h.constant hu
    intro x hx v hv
    have hk (i) : axis i (fderiv ℝ u x v) = 0 := by
      by_contra hd
      exact ((ha i).resolve_left (fun h => hi ⟨i,h⟩)) x hx ⟨v,hv,hd⟩
    exact Prod.ext (hk true) (hk false)
  obtain ⟨i,hi⟩ := hi
  have hh := projects_of_lowRank h hu hi he
  obtain ⟨S,hS,hs⟩ := hh.graph
  have he : u '' s = S.f '' S.I := by
    rw [hS,image_image]
    exact image_congr hs
  have hd : ∀ x ∈ S.I, HasDerivAt S.f (deriv S.f x) x := fun x hx => (S.analytic x hx).differentiableAt.hasDerivAt
  have hdn : ContinuousOn (deriv S.f) S.I := fun x hx => (S.analytic x hx).deriv.continuousAt.continuousWithinAt
  right
  right
  rcases hc with hc|hc
  · refine Or.inl ⟨S.I,S.f,deriv S.f,he,S.intv,hd,hdn,?_⟩
    rw [hS]
    rintro _ ⟨x,hx,rfl⟩
    exact (crossing_graph hh hs hx).mp (hc x hx)
  refine Or.inr ⟨S.I,S.f,deriv S.f,he,S.op,S.intv,hd,hdn,?_⟩
  rw [hS]
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨(hs x hx) ▸ hz x hx,not_ne_iff.mp fun h' => hc x hx ((crossing_graph hh hs hx).mpr h')⟩
end Hilbert16.Geometry
end
end -- module Hilbert16.Interior.PlaneLocus
section -- module Hilbert16.Interior.RegularCover
noncomputable section
open Set Function Module Filter
open scoped Topology
namespace Hilbert16.RegularCover
open TangentDirections
variable {P X : Type}
public structure Cover (P X : Type) where
  good : (P → Set X) → Prop
  empty : good (fun _ => ∅)
  mono : ∀ {s t : P → Set X}, (∀ p, s p ⊆ t p) → good t → good s
  union : ∀ {s t : P → Set X}, good s → good t → good (fun p => s p ∪ t p)
variable (C : Cover P X)
theorem Cover.all {ι : Type} [Fintype ι] {s : ι → P → Set X} (h : ∀ i, C.good (s i)) :
    C.good (fun p => ⋃ i, s i p) := by
  classical
  have ht (k : Finset ι) : C.good (fun a => ⋃ i ∈ k, s i a) := by
    induction k using Finset.induction_on with
    | empty => simpa using C.empty
    | insert i k _ ih => simpa using C.union (h i) ih
  simpa using ht Finset.univ
variable {Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
public def regular (s : P → Set X) (F : P × X → Y) (p : P) :=
  {x ∈ s p | F (p,x) = 0 ∧ Surjective (jac F (p,x))}
public def persistent (s : P → Set X) (F : P × X → Y) (f : P × X → ℝ) (p : P) :=
  {x ∈ regular s F p | ∀ᶠ y in 𝓝 x, F (p,y) = 0 → f (p,y) = 0}
public def Step (K : Set (P × X)) (s : P → Set X) (F : P × X → Y) :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → P × X → ℝ) (t : ι → P → Set X),
    (∀ i, AnalyticOnNhd ℝ (f i) K) ∧
    (∀ p x, x ∈ regular s F p → ∃ i, x ∈ t i p ∧ f i (p,x) = 0) ∧
    ∀ i, C.good (persistent (t i) F (f i))
theorem of_regular {K : Set (P × X)} (hK : IsCompact K) {s : P → Set X}
    (hs : ∀ p x, x ∈ s p → (p,x) ∈ K)
    (h : ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
      (F : P × X → Y), AnalyticOnNhd ℝ F K → Step C K s F) : C.good s := by
  classical
  have H (n : ℕ) : ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
      (F : P × X → Y), finrank ℝ X < finrank ℝ Y+n → AnalyticOnNhd ℝ F K → C.good (regular s F) := by
    induction n with
    | zero =>
      intro Y _ _ _ F hn _
      refine C.mono (fun p x hx => ?_) C.empty
      have ht := (jac F (p,x)).toLinearMap.finrank_le_finrank_of_surjective hx.2.2
      omega
    | succ n ih =>
      intro Y _ _ _ F hn hF
      obtain ⟨ι,k,f,t,hf,ht,hgood⟩ := h Y F hF
      let : Fintype ι := k
      choose U hu hv using fun i => finite_rank_tests hK hF (hf i)
      let B := fun (i : ι) (g : ↥(U i)) => regular s (lift F g.val)
      have hb (i : ι) (g : ↥(U i)) : C.good (B i g) := by
        apply ih (Y × ℝ)
        · rw [finrank_prod,finrank_self]
          omega
        exact fun z hz => (hF z hz).prod (hu _ _ g.property z hz)
      refine C.mono ?_ (C.all (fun i => C.union (hgood i) (C.all (hb i))))
      intro p x hx
      obtain ⟨i,hi,h₀⟩ := ht p x hx
      refine mem_iUnion_of_mem i ?_
      rcases hv i p x hx.2.2 (hs _ _ hx.1) h₀ with h|⟨g,hg,hg₀,hr⟩
      · exact Or.inl ⟨⟨hi,hx.2⟩,h.mono fun _ h he => h (he.trans hx.2.1.symm)⟩
      exact Or.inr (mem_iUnion_of_mem (⟨g,hg⟩ : ↥(U i)) ⟨hx.1,Prod.ext hx.2.1 hg₀,hr⟩)
  have hz := H (finrank ℝ X+1) (Fin 0 → ℝ) (fun _ => 0) (by omega) (fun _ _ => analyticAt_const)
  refine C.mono ?_ hz
  exact fun _ _ hx => ⟨hx,rfl,fun y => ⟨0,Subsingleton.elim _ y⟩⟩
end Hilbert16.RegularCover
end
end -- module Hilbert16.Interior.RegularCover
section -- module Hilbert16.Interior.Cuts
namespace Hilbert16.Geometry
open Dulac Filter Set
open scoped Topology
noncomputable section
namespace Cuts
variable (S : Finset ℝ)
public def below (x : ℝ) := S.filter (fun z => z < x)
public def gap (k : ℕ) := {x : ℝ | x ∉ S ∧ (below S x).card = k}
theorem monotone : Monotone (below S) := by
  intro a b hab t ht
  obtain ⟨hs,ha⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨hs,ha.trans_le hab⟩
theorem open_gap (k : ℕ) : IsOpen (gap S k) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hc⟩
  have hs : ∀ᶠ y in 𝓝 x, ∀ t ∈ S, t ≠ y ∧ (t < y ↔ t < x) := by
    apply (eventually_all_finset S).mpr
    intro t ht
    have hn : t ≠ x := fun e => hx (e ▸ ht)
    rcases lt_or_gt_of_ne hn with h|h
    · filter_upwards [lt_mem_nhds h] with y hy
      exact ⟨hy.ne,iff_of_true hy h⟩
    filter_upwards [gt_mem_nhds h] with y hy
    exact ⟨hy.ne',iff_of_false hy.not_gt h.not_gt⟩
  filter_upwards [hs] with y hy
  have he : below S y = below S x := Finset.filter_congr fun t ht => (hy t ht).2
  exact ⟨fun h => (hy y h).1 rfl,he ▸ hc⟩
theorem connected_gap (k : ℕ) : (gap S k).OrdConnected := by
  refine ⟨fun a ha b hb t ht => ?_⟩
  have he : below S a = below S b :=
    Finset.eq_of_subset_of_card_le (monotone S (ht.1.trans ht.2)) (by rw [ha.2,hb.2])
  have ht' : below S t = below S a :=
    le_antisymm ((monotone S ht.2).trans he.ge) (monotone S ht.1)
  refine ⟨fun h => ?_,ht' ▸ ha.2⟩
  have htb : t < b := ht.2.lt_of_ne (fun e => hb.1 (e ▸ h))
  have hm : t ∈ below S b := Finset.mem_filter.mpr ⟨h,htb⟩
  rw [← he] at hm
  exact (Finset.mem_filter.mp hm).2.not_ge ht.1
theorem find {k : ℕ} (hk : S.card ≤ k) {x : ℝ} (hx : x ∉ S) :
    ∃ j : Fin (k+1), x ∈ gap S j.val := by
  exact ⟨⟨(below S x).card,Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hk)⟩,hx,rfl⟩
theorem enumerate {k : ℕ} (hk : S.card ≤ k) : ∃ f : Fin k → ℝ, ∀ x ∈ S, ∃ j, f j = x := by
  have h : Fintype.card S ≤ k := by simpa using hk
  let i := Fin.castLEEmb h
  let e : S ↪ Fin k := (Fintype.equivFin S).toEmbedding.trans i
  let f := fun j => if h : ∃ x, e x = j then (Classical.choose h).val else 0
  refine ⟨f,fun x hx => ?_⟩
  let u : S := ⟨x,hx⟩
  have he : ∃ t, e t = e u := ⟨u,rfl⟩
  refine ⟨e u,?_⟩
  unfold f
  rw [dif_pos he,e.injective (Classical.choose_spec he)]
end Cuts
public structure Pieces (V : Plane → Plane) (s : Set Plane) (r t : ℕ) where
  hit : Fin r → Set Plane
  tangent : Fin t → Set Plane
  hit_type : ∀ i, (hit i).Subsingleton ∨ TransversePiece V (hit i)
  tangent_type : ∀ i, TangentPiece V (tangent i)
  cover : ∀ x ∈ s, V x = 0 ∨ (∃ i, x ∈ hit i) ∨ (∃ i, x ∈ tangent i)
theorem empty_tangent (V : Plane → Plane) : TangentPiece V ∅ := by
  exact ⟨∅,fun _ => 0,fun _ => 0,by simp,isOpen_empty,ordConnected_empty,by simp,
    continuousOn_const,by simp⟩
end
end Hilbert16.Geometry
end -- module Hilbert16.Interior.Cuts
section -- module Hilbert16.Interior.Stratify
namespace Hilbert16.Geometry
open Dulac Filter Set
open scoped Topology
noncomputable section
variable {V : Plane → Plane} {s : Set Plane} {n m : ℕ}
namespace Pieces
public def reindex {ι τ : Type} [Fintype ι] [Fintype τ] (H : ι → Set Plane) (T : τ → Set Plane)
    (hH : ∀ i, (H i).Subsingleton ∨ TransversePiece V (H i))
    (hT : ∀ i, TangentPiece V (T i))
    (hc : ∀ x ∈ s, V x = 0 ∨ (∃ i, x ∈ H i) ∨ (∃ i, x ∈ T i)) :
    Pieces V s (Fintype.card ι) (Fintype.card τ) where
  hit j := H ((Fintype.equivFin ι).symm j)
  tangent j := T ((Fintype.equivFin τ).symm j)
  hit_type _ := hH _
  tangent_type _ := hT _
  cover x hx := by
    rcases hc x hx with h|⟨i,h⟩|⟨i,h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨Fintype.equivFin ι i,by simpa⟩)
    exact Or.inr (Or.inr ⟨Fintype.equivFin τ i,by simpa⟩)
public def collect {k : ℕ} {b : Fin k → Set Plane} (p : ∀ i, Pieces V (b i) n m) :
    Pieces V (⋃ i, b i) (k*n) (k*m) := by
  let H := fun i : Fin k × Fin n => (p i.1).hit i.2
  let T := fun i : Fin k × Fin m => (p i.1).tangent i.2
  have h : ∀ x ∈ ⋃ i, b i, V x = 0 ∨ (∃ i, x ∈ H i) ∨ (∃ i, x ∈ T i) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rcases (p i).cover _ hi with h|⟨j,h⟩|⟨j,h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨(i,j),h⟩)
    exact Or.inr (Or.inr ⟨(i,j),h⟩)
  simpa using reindex H T (fun i => (p i.1).hit_type _) (fun i => (p i.1).tangent_type _) h
public def subdivision {α : Type} {K : Set Plane} (p : Pieces V s n m) (C : α → Set Plane)
    (ho : ∀ i, IsOpen (C i)) (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hv : ∀ x ∈ K, (V x).1 = 0 → x ∉ ⋃ i, C i)
    (hc : ∀ x ∈ K, x ∉ ⋃ i, C i → V x = 0 ∨ x ∈ s) : Subdivision K α n m V where
  cell := C
  open_cell := ho
  disjoint := hd
  vertical := hv
  hit := p.hit
  tangent := p.tangent
  hit_type := p.hit_type
  tangent_type := p.tangent_type
  cover x hx h := (hc _ hx h).elim Or.inl (p.cover x)
end Pieces
public def Classified (V : Plane → Plane) (σ v : ℝ → Plane) (I : Set ℝ) :=
  (∀ t ∈ I, V (σ t) = 0) ∨ (∀ t ∈ I, det (V (σ t)) (v t) ≠ 0) ∨
    ∀ t ∈ I, V (σ t) ≠ 0 ∧ det (V (σ t)) (v t) = 0
variable {σ v : ℝ → Plane} {I : Set ℝ}
theorem classify_cut (ho : IsOpen I) (hi : I.OrdConnected)
    (hd : ∀ t ∈ I, HasDerivAt σ (v t) t) (hc : ContinuousOn v I)
    {S : Finset ℝ} (hk : S.card ≤ n)
    (h : ∀ k : Fin (n+1), Classified V σ v (I ∩ Cuts.gap S k.val)) :
    Nonempty (Pieces V (σ '' I) (n+(n+1)) (n+1)) := by
  obtain ⟨f,hf⟩ := Cuts.enumerate S hk
  have hg (k : Fin (n+1)) : ∃ H T : Set Plane,
      (H.Subsingleton ∨ TransversePiece V H) ∧ TangentPiece V T ∧
      ∀ t ∈ I ∩ Cuts.gap S k.val, V (σ t) = 0 ∨ σ t ∈ H ∨ σ t ∈ T := by
    let J := I ∩ Cuts.gap S k.val
    have hJ : J.OrdConnected := hi.inter (Cuts.connected_gap S k.val)
    rcases h k with h|h|h
    · exact ⟨∅,∅,Or.inl subsingleton_empty,empty_tangent V,fun t ht => Or.inl (h t ht)⟩
    · exact ⟨σ '' J,∅,Or.inr ⟨J,σ,v,rfl,hJ,fun t ht => hd t ht.1,hc.mono inter_subset_left,h⟩,
        empty_tangent V,fun t ht => Or.inr (Or.inl (mem_image_of_mem _ ht))⟩
    exact ⟨∅,σ '' J,Or.inl subsingleton_empty,⟨J,σ,v,rfl,ho.inter (Cuts.open_gap S k.val),hJ,
      fun t ht => hd t ht.1,hc.mono inter_subset_left,h⟩,
      fun t ht => Or.inr (Or.inr (mem_image_of_mem _ ht))⟩
  choose H T hH hT hcover using hg
  let h' := Sum.elim (fun i : Fin n => {σ (f i)}) H
  have hh (j) : (h' j).Subsingleton ∨ TransversePiece V (h' j) := by
    rcases j with i | i
    · exact Or.inl subsingleton_singleton
    exact hH i
  have hm : ∀ x ∈ σ '' I, V x = 0 ∨ (∃ i, x ∈ h' i) ∨ (∃ i, x ∈ T i) := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases hb : t ∈ S
    · obtain ⟨i,hi⟩ := hf t hb
      exact Or.inr (Or.inl ⟨Sum.inl i,by simp [h',hi]⟩)
    obtain ⟨i,hi⟩ := Cuts.find S hk hb
    rcases hcover i _ ⟨ht,hi⟩ with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨Sum.inr i,h⟩)
    exact Or.inr (Or.inr ⟨i,h⟩)
  exact ⟨by simpa using Pieces.reindex h' T hh hT hm⟩
end
end Hilbert16.Geometry
end -- module Hilbert16.Interior.Stratify
section -- module Hilbert16.Interior.PlaneCover
noncomputable section
open Set Function Dulac
namespace Hilbert16.Geometry
public def Classed (V : Plane → Plane) (A : Set Plane) (n : ℕ) :=
  ∃ S : Finset (Set Plane), S.card ≤ n ∧ (∀ s ∈ S, Kind V s) ∧ ∀ x ∈ A, ∃ s ∈ S, x ∈ s
variable {V : Plane → Plane} {A B : Set Plane} {n m : ℕ}
namespace Classed
theorem empty : Classed V ∅ 0 := ⟨∅,by simp,by simp,by simp⟩
theorem mono (h : Classed V A n) (h' : B ⊆ A) : Classed V B n := by
  obtain ⟨S,hs,ht,h⟩ := h
  exact ⟨S,hs,ht,fun x hx => h x (h' hx)⟩
theorem union (h : Classed V A n) (h' : Classed V B m) : Classed V (A ∪ B) (n+m) := by
  classical
  obtain ⟨S,hs,ht,h⟩ := h
  obtain ⟨T,hs',ht',h'⟩ := h'
  refine ⟨S ∪ T,(Finset.card_union_le ..).trans (Nat.add_le_add hs hs'),?_,?_⟩
  · exact fun s hs => (Finset.mem_union.mp hs).elim (ht s) (ht' s)
  rintro x (hx|hx)
  · obtain ⟨s,hs,he⟩ := h x hx
    exact ⟨s,Finset.mem_union_left _ hs,he⟩
  obtain ⟨s,hs,he⟩ := h' x hx
  exact ⟨s,Finset.mem_union_right _ hs,he⟩
theorem pieces (h : Classed V A n) : Nonempty (Pieces V A n n) := by
  classical
  obtain ⟨S,hs,ht,h⟩ := h
  let j : S ↪ Fin n := (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb (by simpa using hs))
  let f := fun i => if h : ∃ s, j s = i then (Classical.choose h : ↥S).val else ∅
  have he (s : ↥S) : f (j s) = s.val := by
    have h' : ∃ w, j w = j s := ⟨s,rfl⟩
    unfold f
    rw [dif_pos h',j.injective (Classical.choose_spec h')]
  let H := fun i => if (f i).Subsingleton ∨ TransversePiece V (f i) then f i else ∅
  let T := fun i => if TangentPiece V (f i) then f i else ∅
  refine ⟨⟨H,T,?_,?_,?_⟩⟩
  · intro i
    unfold H
    split_ifs with hi
    · exact hi
    exact Or.inl subsingleton_empty
  · intro i
    unfold T
    split_ifs with hi
    · exact hi
    exact empty_tangent _
  intro x hx
  obtain ⟨s,hs,hx⟩ := h _ hx
  let i := j ⟨s,hs⟩
  have he' : f i = s := he _
  rcases ht s hs with hk|hk|hk|hk
  · exact Or.inr (Or.inl ⟨i,by simpa [H,he',hk] using hx⟩)
  · exact Or.inl (hk _ hx)
  · exact Or.inr (Or.inl ⟨i,by simpa [H,he',hk] using hx⟩)
  exact Or.inr (Or.inr ⟨i,by simpa [T,he',hk] using hx⟩)
theorem components {X : Type} [TopologicalSpace X] {s : Set X} {u : X → Plane}
    (hn : ENat.card (ConnectedComponents X) ≤ n)
    (hk : ∀ x ∈ s, Kind V (u '' connectedComponent x)) : Classed V (u '' s) n := by
  classical
  let C := ConnectedComponents X
  have : Finite C := ENat.card_lt_top.mp (hn.trans_lt (ENat.natCast_lt_top n))
  let : Fintype C := Fintype.ofFinite _
  have hn' : Fintype.card C ≤ n := by
    rw [ENat.card_eq_coe_fintype_card] at hn
    exact_mod_cast hn
  choose x hx using (ConnectedComponents.surjective_coe : Surjective (ConnectedComponents.mk : X → C))
  let A := fun c => u '' connectedComponent (x c)
  let S := (Finset.univ.image A).filter (Kind V)
  refine ⟨S,(Finset.card_filter_le ..).trans (Finset.card_image_le.trans hn'),
    fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  let c := ConnectedComponents.mk z
  have he : A c = u '' connectedComponent z := by
    unfold A
    rw [ConnectedComponents.coe_eq_coe.mp (hx c)]
  exact ⟨A c,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ c),he.symm ▸ hk z hz⟩,
    he.symm ▸ mem_image_of_mem _ mem_connectedComponent⟩
end Classed
variable {α P X : Type} (p : α → P) (u : P × X → Plane) (W : α → Plane → Plane)
public def cover : RegularCover.Cover P X where
  good s := ∃ n, ∀ a, Classed (W a) ((fun x => u (p a,x)) '' s (p a)) n
  empty := ⟨0,fun _ => by rw [image_empty]; exact Classed.empty⟩
  mono h ht := by
    obtain ⟨n,hn⟩ := ht
    exact ⟨n,fun a => (hn a).mono (image_mono (h _))⟩
  union hs ht := by
    obtain ⟨n,hn⟩ := hs
    obtain ⟨m,hm⟩ := ht
    exact ⟨n+m,fun a => by rw [image_union]; exact (hn a).union (hm a)⟩
end Hilbert16.Geometry
end
end -- module Hilbert16.Interior.PlaneCover
section -- module Hilbert16.Interior.SmallTube
noncomputable section
open Set Filter Function
open scoped Topology
namespace Hilbert16.SmallTube
variable {X : Type} [TopologicalSpace X] [T2Space X]
theorem separated {Z : Set X} (hZ : IsCompact Z) {x y : Z}
    (h : ConnectedComponents.mk x ≠ ConnectedComponents.mk y) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ Z ⊆ U ∪ V ∧ x.val ∈ U ∧ y.val ∈ V := by
  classical
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  have hy : y ∉ connectedComponent x := fun he => h (ConnectedComponents.coe_eq_coe'.mpr he).symm
  rw [connectedComponent_eq_iInter_isClopen,mem_iInter] at hy
  push Not at hy
  obtain ⟨⟨S,hS,hx⟩,hy⟩ := hy
  have hd : Disjoint (Subtype.val '' S) (Subtype.val '' Sᶜ) := by
    apply disjoint_left.mpr
    rintro z ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
    exact hb ((Subtype.ext he).symm ▸ ha)
  obtain ⟨U,V,hu,hv,hs,ht,hd⟩ := SeparatedNhds.of_isCompact_isCompact
    (hS.1.isCompact.image continuous_subtype_val)
    (hS.2.isClosed_compl.isCompact.image continuous_subtype_val) hd
  refine ⟨U,V,hu,hv,hd,?_,hs ⟨x,hx,rfl⟩,ht ⟨y,hy,rfl⟩⟩
  intro z hz
  by_cases he : (⟨z,hz⟩ : Z) ∈ S
  · exact Or.inl (hs ⟨⟨z,hz⟩,he,rfl⟩)
  exact Or.inr (ht ⟨⟨z,hz⟩,he,rfl⟩)
theorem stable {K : Set X} (hk : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K)
    {x y : ↥(K ∩ f ⁻¹' Iic 0)} (h : ConnectedComponents.mk x ≠ ConnectedComponents.mk y) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ S : Set X, S ⊆ K ∩ f ⁻¹' Iio t →
      ∀ a b : S, a.val = x.val → b.val = y.val → ConnectedComponents.mk a ≠ ConnectedComponents.mk b := by
  have hz : IsCompact (K ∩ f ⁻¹' Iic 0) :=
    hk.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hk.isClosed isClosed_Iic) inter_subset_left
  obtain ⟨U,V,hu,hv,hd,hz',hx,hy⟩ := separated hz h
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), K ∩ f ⁻¹' Iio t ⊆ U ∪ V := by
    by_cases he : (K \ (U ∪ V)).Nonempty
    · obtain ⟨z,hz,hm⟩ := (hk.diff (hu.union hv)).exists_isMinOn he (hf.mono sdiff_subset)
      have hp : 0 < f z := lt_of_not_ge fun h' => hz.2 (hz' ⟨hz.1,h'⟩)
      filter_upwards [eventually_lt_nhds hp] with t ht z' hz''
      by_contra h'
      exact ht.not_ge ((hm ⟨hz''.1,h'⟩).trans hz''.2.le)
    exact Eventually.of_forall fun _ z hz => by_contra fun h' => he ⟨z,hz.1,h'⟩
  filter_upwards [ht] with t ht S hs a b ha hb he
  have hC : IsPreconnected (connectedComponent a) := isPreconnected_connectedComponent
  obtain ⟨c,_,hc,hc'⟩ := hC _ _ (hu.preimage continuous_subtype_val)
    (hv.preimage continuous_subtype_val) (fun w _ => ht (hs w.property))
    ⟨a,mem_connectedComponent,show a.val ∈ U from ha.symm ▸ hx⟩
    ⟨b,ConnectedComponents.coe_eq_coe'.mp he.symm,show b.val ∈ V from hb.symm ▸ hy⟩
  exact disjoint_left.mp hd hc hc'
omit [T2Space X] in
theorem bound {N : ℕ} (h : ∀ {ι : Type} [Fintype ι] (x : ι → X),
    Injective (fun i => ConnectedComponents.mk (x i)) → Fintype.card ι ≤ N) :
    ENat.card (ConnectedComponents X) ≤ N := by
  classical
  let C := ConnectedComponents X
  choose x hx using (ConnectedComponents.surjective_coe : Surjective (ConnectedComponents.mk : X → C))
  have H (s : Finset C) : s.card ≤ N := by
    have hi : Injective (fun z : ↥s => ConnectedComponents.mk (x z.val)) := by
      intro z w he
      exact Subtype.ext ((hx _).symm.trans (he.trans (hx _)))
    simpa only [Fintype.card_coe] using h _ hi
  by_cases hf : (univ : Set C).Finite
  · have : Finite C := finite_univ_iff.mp hf
    let : Fintype C := Fintype.ofFinite C
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast H Finset.univ
  obtain ⟨s,_,hs⟩ := (show (univ : Set C).Infinite from hf).exists_subset_card_eq (N+1)
  have := H s
  omega
end Hilbert16.SmallTube
end
end -- module Hilbert16.Interior.SmallTube
section -- module Hilbert16.Interior.Tube
noncomputable section
open Set Filter Function
open scoped Topology
namespace Hilbert16.Datum
variable {P X Y E Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
namespace Tube
public abbrev Space (P X : Type) := (P × (ℝ × ℝ)) × X
public def base : Space P X →L[ℝ] P × X :=
  ((ContinuousLinearMap.fst ℝ P _).comp (ContinuousLinearMap.fst ℝ _ X)).prod
    (ContinuousLinearMap.snd ℝ _ X)
public def pars : Space P X →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ P _).comp (ContinuousLinearMap.fst ℝ _ X)
variable (D : Datum P X Y)
public def limit (z : Space P X) : ℝ := ((pars (P := P) (X := X)) z).1 - D.rho ((base (P := P) (X := X)) z)
public def width (z : Space P X) : ℝ := ((pars (P := P) (X := X)) z).2 - Domain.quad (D.f ((base (P := P) (X := X)) z))
theorem expr_limit : Expr D (base (P := P) (X := X)) (limit D) :=
  (Expr.linear ((ContinuousLinearMap.fst ℝ _ _).comp (pars (P := P) (X := X))) .var).sub
    (Expr.lift (base (P := P) (X := X)) (fun w => ⟨((w.1,0),w.2),rfl⟩) (Expr.barrier (D := D)))
theorem expr_width : Expr D (base (P := P) (X := X)) (width D) :=
  (Expr.linear ((ContinuousLinearMap.snd ℝ _ _).comp (pars (P := P) (X := X))) .var).sub
    (Expr.lift (base (P := P) (X := X)) (fun w => ⟨((w.1,0),w.2),rfl⟩) (Expr.eqn (D := D)).quad)
public def tube : Datum (P × (ℝ × ℝ)) X (Fin 0 → ℝ) where
  dom := ((D.dom.pull (base (P := P) (X := X)) ((base (P := P) (X := X))).analyticAt).restrict (limit D) (expr_limit D).analytic).restrict
    (width D) (fun z hz => (expr_width D).analytic z hz.1)
  f := fun _ => 0
  analytic := fun _ _ => analyticAt_const
theorem mem {p : P} {R t : ℝ} {x : X} : x ∈ (tube D).fibre (p,R,t) ↔
    (p,x) ∈ D.dom.U ∧ D.rho (p,x) < R ∧ Domain.quad (D.f (p,x)) < t := by
  change ((((p,x) ∈ D.dom.U ∧ 0 < R-D.rho (p,x)) ∧ 0 < t-Domain.quad (D.f (p,x))) ∧
    (0 : Fin 0 → ℝ) = 0) ↔ _
  simp only [sub_pos,and_true,and_assoc]
theorem rank : (tube D).FullRank := fun _ _ _ y => ⟨0,Subsingleton.elim _ y⟩
theorem presentation {h : E → Z} {π : P × X →L[ℝ] E} {U : Set E}
    (r : D.Presentation h π U) : (tube D).Presentation h (π.comp (base (P := P) (X := X))) U := by
  have hs : (tube D).dom.U ⊆ (base (P := P) (X := X)) ⁻¹' D.dom.U := fun _ hx => hx.1.1
  refine ⟨r.analytic, fun _ hz => r.maps (hs hz), (JetPoly.const _).rational, ?_⟩
  intro i
  refine Fin.cases ((r.expr (expr_width D)).mono hs) (fun j => ?_) i
  refine Fin.cases ((r.expr (expr_limit D)).mono hs) (fun k => ?_) j
  exact ((r.margins k).pull (base (P := P) (X := X))).mono hs
theorem transfer (h : (tube D).ComponentBound) : D.ComponentBound := by
  classical
  obtain ⟨n,hn⟩ := h
  refine ⟨n,fun p => SmallTube.bound ?_⟩
  intro ι _ x hx
  obtain ⟨R,hR⟩ := (finite_range (fun i => D.rho (p,(x i).val))).bddAbove
  let K := {u | (p,u) ∈ D.dom.U ∧ D.rho (p,u) ≤ R+1}
  have hK : IsCompact K := by
    have ht := (D.slice p).compact_sublevel 0 (R+1)
    simp only [Domain.tilted,zero_apply,add_zero] at ht
    exact ht
  let f := fun u => Domain.quad (D.eqn p u)
  have hf : ContinuousOn f K := fun u hu =>
    ((Domain.analytic_quad _).comp (D.analytic_eqn p u hu.1)).continuousAt.continuousWithinAt
  let S := K ∩ f ⁻¹' Iic 0
  have hz : S ⊆ D.fibre p := by
    rintro u ⟨hu,he⟩
    have he' : Domain.quad (D.f (p,u)) = 0 := le_antisymm he (sq_nonneg _)
    refine ⟨hu.1,?_⟩
    simpa [Domain.quad] using he'
  have hb (i) : D.rho (p,(x i).val) < R+1 := (hR (mem_range_self i)).trans_lt (lt_add_one R)
  have h0 (i) : f (x i).val = 0 := by simp [f,eqn,Domain.quad,(x i).property.2]
  let y : ι → S := fun i => ⟨(x i).val,⟨(x i).property.1,(hb i).le⟩,(h0 i).le⟩
  have hy : Injective (fun i => ConnectedComponents.mk (y i)) := by
    intro i j he
    exact hx (ConnectedComponents.coe_eq_coe'.mpr ((continuous_inclusion hz).mapsTo_connectedComponent _
      (ConnectedComponents.coe_eq_coe'.mp he)))
  let T := fun t => (tube D).fibre (p,R+1,t)
  have ht (t) : T t ⊆ K ∩ f ⁻¹' Iio t := by
    intro w hw
    obtain ⟨hu,hr,hw⟩ := (mem D).mp hw
    exact ⟨⟨hu,hr.le⟩,hw⟩
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j, i ≠ j → ∀ a b : T t,
      a.val = (x i).val → b.val = (x j).val → ConnectedComponents.mk a ≠ ConnectedComponents.mk b := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    exact (SmallTube.stable hK hf (hy.ne hij)).mono fun t h _ => h _ (ht t)
  obtain ⟨t,hpos,hsep⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  let w : ι → T t := fun i => ⟨(x i).val,(mem D).mpr ⟨(x i).property.1,hb i,(h0 i).trans_lt hpos⟩⟩
  have hw : Injective (fun i => ConnectedComponents.mk (w i)) := by
    intro i j he
    by_contra hij
    exact hsep i j hij (w i) (w j) rfl rfl he
  have h' := (ENat.card_le_card_of_injective hw).trans (hn _)
  rw [ENat.card_eq_coe_fintype_card] at h'
  exact_mod_cast h'
end Tube
variable {D : Datum P X Y} {h : E → Z} {π : P × X →L[ℝ] E} {U : Set E}
/-- The fibres may be singular or unbounded. -/
theorem Presentation.bound_of_jetDomain {G : Domain E}
    (r : D.Presentation h π G.U) (hh : JetDomain G h) : D.ComponentBound :=
  Tube.transfer D ((Tube.tube D).counting_principle (Tube.rank D)
    (hh.finiteRegularSystems (Tube.presentation D r)))
/-- Compact control of the basic arguments over the domain suffices. -/
theorem Presentation.bound_of_compact {K : Set E} (r : D.Presentation h π U)
    (hK : IsCompact K) (hh : AnalyticOnNhd ℝ h K) (hm : MapsTo π D.dom.U K) :
    D.ComponentBound :=
  Tube.transfer D ((Tube.tube D).counting_of_HF (Tube.rank D)
    ((Tube.presentation D r).HF_of_compact hK hh (fun _ hz => hm hz.1.1.1)))
end Hilbert16.Datum
end
end -- module Hilbert16.Interior.Tube
section -- module Hilbert16.Interior.Projections
noncomputable section
open Set Filter Function
open scoped Topology
namespace Hilbert16.Projection
/-- Membership is constant on every interval avoiding S. -/
public def Splits (S : Finset ℝ) (A : Set ℝ) : Prop :=
  ∀ {I : Set ℝ}, I.OrdConnected → (∀ x ∈ I, x ∉ S) → ∀ x ∈ I, ∀ y ∈ I, x ∈ A ↔ y ∈ A
variable {A B : Set ℝ} {S T : Finset ℝ}
theorem Splits.mono (h : Splits S A) (hst : S ⊆ T) : Splits T A :=
  fun hI hT => h hI (fun x hx h' => hT x hx (hst h'))
theorem Splits.compl (h : Splits S A) : Splits S Aᶜ :=
  fun hi hs _ hx _ hy => (h hi hs _ hx _ hy).not
theorem interval (h : A.OrdConnected) : Splits {sInf A,sSup A} A := by
  intro I hi hs
  have H {x y} (hx : x ∈ I) (hy : y ∈ I) (ha : x ∈ A) : y ∈ A := by
    by_contra hb
    rcases le_total x y with hxy | hyx
    · have hm : y ∈ upperBounds A := fun z hz =>
        le_of_not_ge fun h' => hb (h.out ha hz ⟨hxy,h'⟩)
      have he := hi.out hx hy ⟨le_csSup ⟨_,hm⟩ ha,csSup_le ⟨_,ha⟩ hm⟩
      exact hs _ he (by simp)
    have hm : y ∈ lowerBounds A := fun z hz =>
      le_of_not_ge fun h' => hb (h.out hz ha ⟨h',hyx⟩)
    have he := hi.out hy hx ⟨le_csInf ⟨_,ha⟩ hm,csInf_le ⟨_,hm⟩ ha⟩
    exact hs _ he (by simp)
  exact fun _ hx _ hy => ⟨H hx hy,H hy hx⟩
public def Uniform {α : Type} (s : α → Set ℝ) :=
  ∃ n : ℕ, ∀ a, ∃ S : Finset ℝ, S.card ≤ n ∧ Splits S (s a)
variable {α ι : Type} {s t : α → Set ℝ}
theorem Uniform.inter (hs : Uniform s) (ht : Uniform t) : Uniform (fun a => s a ∩ t a) := by
  obtain ⟨n,hn⟩ := hs
  obtain ⟨m,hm⟩ := ht
  refine ⟨n+m,fun a => ?_⟩
  obtain ⟨S,hs,hs'⟩ := hn a
  obtain ⟨T,ht,ht'⟩ := hm a
  refine ⟨S ∪ T,(Finset.card_union_le ..).trans (Nat.add_le_add hs ht),?_⟩
  intro I hi h x hx y hy
  exact and_congr (hs'.mono Finset.subset_union_left hi h x hx y hy)
    (ht'.mono Finset.subset_union_right hi h x hx y hy)
theorem Uniform.compl (hs : Uniform s) : Uniform (fun a => (s a)ᶜ) := by
  obtain ⟨n,hn⟩ := hs
  refine ⟨n,fun a => ?_⟩
  obtain ⟨S,hs,hs'⟩ := hn a
  exact ⟨S,hs,hs'.compl⟩
theorem Uniform.union (hs : Uniform s) (ht : Uniform t) : Uniform (fun a => s a ∪ t a) := by
  simpa only [compl_inter,compl_compl] using (hs.compl.inter ht.compl).compl
theorem iUnion [Fintype ι] {s : ι → α → Set ℝ} (hs : ∀ i, Uniform (s i)) :
    Uniform (fun a => ⋃ i, s i a) := by
  classical
  have h (k : Finset ι) : Uniform (fun a => ⋃ i ∈ k, s i a) := by
    induction k using Finset.induction_on with
    | empty => exact ⟨0,fun _ => ⟨∅,by simp,by simp [Splits]⟩⟩
    | insert i k _ ih => simpa using (hs i).union ih
  simpa using h Finset.univ
theorem image {X : Type} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {n : ℕ} (hn : ENat.card (ConnectedComponents X) ≤ n) :
    ∃ S : Finset ℝ, S.card ≤ 2*n ∧ Splits S (range f) := by
  classical
  let C := ConnectedComponents X
  have : Finite C := ENat.card_lt_top.mp (hn.trans_lt (ENat.natCast_lt_top n))
  let : Fintype C := Fintype.ofFinite _
  choose p hp using (ConnectedComponents.surjective_coe : Surjective (ConnectedComponents.mk : X → C))
  let H := fun i => f '' connectedComponent (p i)
  let S := Finset.univ.image (fun i => sInf (H i))
  let T := Finset.univ.image (fun i => sSup (H i))
  have hn' : Fintype.card C ≤ n := by
    rw [ENat.card_eq_coe_fintype_card] at hn
    exact_mod_cast hn
  have hs : S.card ≤ n := Finset.card_image_le.trans hn'
  have ht : T.card ≤ n := Finset.card_image_le.trans hn'
  refine ⟨S ∪ T,(Finset.card_union_le ..).trans (by omega),?_⟩
  have hh (i : C) : Splits (S ∪ T) (H i) := by
    have hd : (H i).OrdConnected := (isPreconnected_connectedComponent.image _ hf.continuousOn).ordConnected
    apply Splits.mono (interval hd)
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,by simp,rfl⟩)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,by simp,rfl⟩)
  intro I hi h
  have hm {x y} (hx : x ∈ I) (hy : y ∈ I) : x ∈ range f → y ∈ range f := by
    rintro ⟨z,rfl⟩
    let i := ConnectedComponents.mk z
    have hz : f z ∈ H i := ⟨z,ConnectedComponents.coe_eq_coe'.mp (hp i).symm,rfl⟩
    obtain ⟨w,_,he⟩ := (hh i hi h _ hx _ hy).mp hz
    exact ⟨w,he⟩
  exact fun _ hx _ hy => ⟨hm hx hy,hm hy hx⟩
theorem project {P X Y : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Datum P X Y} (h : D.ComponentBound)
    (p : α → P) (f : (a : α) → D.fibre (p a) → ℝ) (hf : ∀ a, Continuous (f a)) :
    Uniform (fun a => range (f a)) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨2*n,fun a => image (hf a) (hn _)⟩
end Hilbert16.Projection
end
end -- module Hilbert16.Interior.Projections
section -- module Hilbert16.Interior.BasicSets
noncomputable section
open Set
namespace Hilbert16.Projection
variable {α β : Type}
variable {P X Y E F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
public def output (D : Datum P X Y) (p : α → P) (u : P × X → E) (a : α) : Set E :=
  (fun x => u (p a,x)) '' D.fibre (p a)
public structure CompactData (D : Datum P X Y) (u : P × X → E) (K : Set (P × X)) : Prop where
  compact : IsCompact K
  inside : D.dom.U ⊆ K
  eqn : AnalyticOnNhd ℝ D.f K
  margins : ∀ i, AnalyticOnNhd ℝ (D.dom.g i) K
  analytic : AnalyticOnNhd ℝ u K
public inductive Basic {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] : (α → Set E) → Prop where
  | of_data {P X Y : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (D : Datum P X Y) (p : α → P) (u : P × X → E) (K : Set (P × X))
    (h : CompactData D u K) : Basic (output D p u)
variable {s : α → Set E}
namespace Basic
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem map (h : Basic s) (f : E → F) (hf : ∀ x, AnalyticAt ℝ f x) :
    Basic (fun a => f '' s a) := by
  obtain ⟨D,p,u,K,h⟩ := h
  have he : (fun a => f '' output D p u a) = output D p (f ∘ u) := by
    funext a
    exact image_image _ _ _
  rw [he]
  exact .of_data _ _ _ K ⟨h.compact,h.inside,h.eqn,h.margins,fun z hz => (hf _).comp (h.analytic z hz)⟩
omit [FiniteDimensional ℝ E] in
theorem reparam (h : Basic s) (b : β → α) : Basic (fun i => s (b i)) := by
  obtain ⟨D,p,u,K,h⟩ := h
  exact .of_data D (p ∘ b) u K h
omit [FiniteDimensional ℝ E] in
theorem equation (h : Basic s) (f : E → F) (hf : ∀ x, AnalyticAt ℝ f x) :
    Basic (fun a => {x ∈ s a | f x = 0}) := by
  obtain ⟨D,p,u,K,h⟩ := h
  let g := fun z => (D.f z,f (u z))
  have hg : AnalyticOnNhd ℝ g K := fun z hz => (h.eqn z hz).prod ((hf _).comp (h.analytic z hz))
  let G := Datum.mk D.dom g (fun z hz => hg _ (h.inside hz))
  have he : (fun a => {x ∈ output D p u a | f x = 0}) = output G p u := by
    ext a x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,he⟩
      exact ⟨y,⟨hy.1,Prod.ext hy.2 he⟩,rfl⟩
    rintro ⟨y,⟨hy,he⟩,rfl⟩
    exact ⟨⟨y,⟨hy,congrArg Prod.fst he⟩,rfl⟩,congrArg Prod.snd he⟩
  rw [he]
  exact .of_data _ _ _ K ⟨h.compact,h.inside,hg,h.margins,h.analytic⟩
omit [FiniteDimensional ℝ E] in
theorem positive (h : Basic s) (f : E → ℝ) (hf : ∀ x, AnalyticAt ℝ f x) :
    Basic (fun a => {x ∈ s a | 0 < f x}) := by
  obtain ⟨D,p,u,K,h⟩ := h
  have hg : AnalyticOnNhd ℝ (f ∘ u) K := fun z hz => (hf _).comp (h.analytic z hz)
  let U := D.dom.restrict (f ∘ u) (fun z hz => hg _ (h.inside hz))
  let G := Datum.mk U D.f (fun z hz => D.analytic z hz.1)
  have he : (fun a => {x ∈ output D p u a | 0 < f x}) = output G p u := by
    ext a x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,he⟩
      exact ⟨y,⟨⟨hy.1,he⟩,hy.2⟩,rfl⟩
    rintro ⟨y,⟨⟨hy,hf⟩,he⟩,rfl⟩
    exact ⟨⟨y,⟨hy,he⟩,rfl⟩,hf⟩
  rw [he]
  exact .of_data _ _ _ K ⟨h.compact,fun _ hz => h.inside hz.1,h.eqn,fun i => Fin.cases hg h.margins i,h.analytic⟩
theorem uniform {s : α → Set ℝ} (h : Basic s) : Uniform s := by
  obtain ⟨D,p,u,K,h⟩ := h
  have hd : D.ComponentBound := D.presentation_basic.bound_of_compact h.compact
    (fun z hz => (h.eqn z hz).prod (analyticAt_pi_iff.mpr fun i => h.margins i z hz)) h.inside
  let f := fun a (x : D.fibre (p a)) => u (p a,x.val)
  have hc (a) : Continuous (f a) := continuous_iff_continuousAt.mpr fun x =>
    (h.analytic _ (h.inside x.property.1)).continuousAt.comp (x := x) (f := fun z : D.fibre (p a) => (p a,z.val))
      (continuousAt_const.prodMk continuous_subtype_val.continuousAt)
  have he : output D p u = fun a => range (f a) := by
    ext a x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
    rintro ⟨y,rfl⟩
    exact ⟨y.val,y.property,rfl⟩
  rw [he]
  exact project hd p f hc
end Basic
end Hilbert16.Projection
end
end -- module Hilbert16.Interior.BasicSets
section -- module Hilbert16.Interior.BasicProduct
noncomputable section
open Set
namespace Hilbert16.Projection
variable {α : Type}
variable {P X Y P' X' Y' E F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [FiniteDimensional ℝ X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [FiniteDimensional ℝ Y']
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
private theorem margins_all {ι : Type} [Fintype ι] {U : ι → Domain E} {K : Set E}
    (hg : ∀ i j, AnalyticOnNhd ℝ ((U i).g j) K) :
    ∀ k, AnalyticOnNhd ℝ ((Domain.all U).g k) K := fun _ => hg _ _
theorem CompactData.prod {D : Datum P X Y} {D' : Datum P' X' Y'}
    {u : P × X → E} {v : P' × X' → F} {K : Set (P × X)} {L : Set (P' × X')}
    (hK : CompactData D u K) (hL : CompactData D' v L)
    (p : α → P) (q : α → P') :
    Basic (fun a => output D p u a ×ˢ output D' q v a) := by
  classical
  let W := (P × P') × (X × X')
  let H := fun z : W => (z.1.1,z.2.1)
  let M := fun z : W => (z.1.2,z.2.2)
  have hH (z) : AnalyticAt ℝ H z :=
    (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_snd)
  have hM (z) : AnalyticAt ℝ M z :=
    (analyticAt_snd.comp analyticAt_fst).prod (analyticAt_snd.comp analyticAt_snd)
  let A := H ⁻¹' K ∩ M ⁻¹' L
  have hA : IsCompact A := by
    let g := fun z : (P × X) × (P' × X') => ((z.1.1,z.2.1),(z.1.2,z.2.2))
    have he : A = g '' (K ×ˢ L) := by
      ext z
      constructor
      · exact fun h => ⟨(H z,M z),h,rfl⟩
      rintro ⟨z,h,rfl⟩
      exact h
    rw [he]
    exact (hK.compact.prod hL.compact).image (by unfold g; fun_prop)
  let T := fun b : Bool => if b then D.dom.pull H hH else D'.dom.pull M hM
  let U := Domain.all T
  have hU (z) : z ∈ U.U ↔ H z ∈ D.dom.U ∧ M z ∈ D'.dom.U := by
    rw [Domain.mem_all]
    constructor
    · exact fun h => ⟨h true,h false⟩
    rintro ⟨h,h'⟩ (_|_)
    · exact h'
    exact h
  have hu : U.U ⊆ A := fun z hz =>
    ⟨hK.inside ((hU z).mp hz).1,hL.inside ((hU z).mp hz).2⟩
  have hm : ∀ i, AnalyticOnNhd ℝ (U.g i) A := by
    apply margins_all
    rintro (_|_) j z hz
    · exact (hL.margins j _ hz.2).comp (hM z)
    exact (hK.margins j _ hz.1).comp (hH z)
  let f := fun z => (D.f (H z),D'.f (M z))
  let w := fun z => (u (H z),v (M z))
  have hf : AnalyticOnNhd ℝ f A := fun z hz =>
    ((hK.eqn _ hz.1).comp (hH z)).prod ((hL.eqn _ hz.2).comp (hM z))
  have hw : AnalyticOnNhd ℝ w A := fun z hz =>
    ((hK.analytic _ hz.1).comp (hH z)).prod ((hL.analytic _ hz.2).comp (hM z))
  let G := Datum.mk U f (fun z hz => hf z (hu hz))
  let r := fun a => (p a,q a)
  have he : (fun a => output D p u a ×ˢ output D' q v a) = output G r w := by
    ext a z
    constructor
    · rintro ⟨⟨x,hx,hex⟩,⟨y,hy,hey⟩⟩
      exact ⟨(x,y),⟨(hU _).mpr ⟨hx.1,hy.1⟩,Prod.ext hx.2 hy.2⟩,Prod.ext hex hey⟩
    rintro ⟨x,⟨hx,he⟩,rfl⟩
    obtain ⟨h,h'⟩ := (hU _).mp hx
    exact ⟨⟨x.1,⟨h,congrArg Prod.fst he⟩,rfl⟩,⟨x.2,⟨h',congrArg Prod.snd he⟩,rfl⟩⟩
  rw [he]
  exact .of_data _ _ _ A ⟨hA,hu,hf,hm,hw⟩
theorem Basic.prod {s : α → Set E} {t : α → Set F} (hs : Basic s) (ht : Basic t) :
    Basic (fun a => s a ×ˢ t a) := by
  obtain ⟨D,p,u,K,h⟩ := hs
  obtain ⟨D',q,v,L,h'⟩ := ht
  exact h.prod h' p q
theorem Basic.parameter [FiniteDimensional ℝ E] {p : α → E} {K : Set E}
    (hk : IsCompact K) (hp : ∀ a, p a ∈ K) : Basic (fun a => {p a}) := by
  let B : Domain (E × ℝ) := Domain.whole
  let f := B.tilted 0
  have hf (z) : AnalyticAt ℝ f z := B.analytic_tilted _ _ (mem_univ z)
  obtain ⟨R,hR⟩ := (hk.prod (isCompact_singleton (x := (0:ℝ)))).bddAbove_image
    (show ContinuousOn f _ from (continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt).continuousOn)
  let g := fun z => R+1 - f z
  have hg (z) : AnalyticAt ℝ g z := analyticAt_const.sub (hf z)
  let U := B.restrict g (fun z _ => hg z)
  let G : Datum E ℝ ℝ := ⟨U,Prod.snd,fun _ _ => analyticAt_snd⟩
  let L := {z ∈ B.U | f z ≤ R+1}
  have hL : CompactData G Prod.fst L := by
    refine ⟨B.compact_sublevel _ _,fun _ hz => ⟨hz.1,(sub_pos.mp hz.2).le⟩,
      fun _ _ => analyticAt_snd,?_,fun _ _ => analyticAt_fst⟩
    intro i
    exact Fin.cases (fun z _ => hg z) (fun j => Fin.elim0 j) i
  have he : (fun a => {p a}) = output G p Prod.fst := by
    ext a y
    constructor
    · intro h
      have hb : f (p a,0) ≤ R := hR ⟨(p a,0),⟨hp a,mem_singleton _⟩,rfl⟩
      exact ⟨0,⟨⟨mem_univ _,sub_pos.mpr (hb.trans_lt (lt_add_one _))⟩,rfl⟩,h.symm⟩
    rintro ⟨z,_,rfl⟩
    exact mem_singleton _
  rw [he]
  exact .of_data _ _ _ L hL
end Hilbert16.Projection
end
end -- module Hilbert16.Interior.BasicProduct
section -- module Hilbert16.Interior.Presented
noncomputable section
open Set
namespace Hilbert16.Projection
variable {α β E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public inductive Presented {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (α → Set E) → Prop where
  | empty : Presented (fun _ => ∅)
  | basic {s : α → Set E} : Basic s → Presented s
  | union {s t : α → Set E} : Presented s → Presented t → Presented (fun a => s a ∪ t a)
namespace Presented
variable {s : α → Set E}
theorem uniform {s : α → Set ℝ} (hs : Presented s) : Uniform s := by
  induction hs with
  | empty => exact ⟨0,fun _ => ⟨∅,by simp,by simp [Splits]⟩⟩
  | basic h => exact h.uniform
  | union _ _ ih ih' => exact ih.union ih'
theorem all [Fintype ι] {s : ι → α → Set E} (hs : ∀ i, Presented (s i)) :
    Presented (fun a => ⋃ i, s i a) := by
  classical
  have h (k : Finset ι) : Presented (fun a => ⋃ i ∈ k, s i a) := by
    induction k using Finset.induction_on with
    | empty => simpa using (empty (α := α) (E := E))
    | insert i k _ ih => simpa using (hs i).union ih
  simpa using h Finset.univ
theorem reparam (hs : Presented s) (b : β → α) : Presented (fun i => s (b i)) := by
  induction hs with
  | empty => exact .empty
  | basic h => exact .basic (h.reparam b)
  | union _ _ ih ih' => exact ih.union ih'
theorem map (hs : Presented s) (f : E → F) (hf : ∀ x, AnalyticAt ℝ f x) :
    Presented (fun a => f '' s a) := by
  induction hs with
  | empty => simpa using (empty (α := α) (E := F))
  | basic h => exact .basic (h.map f hf)
  | union _ _ ih ih' => simpa only [image_union] using ih.union ih'
theorem prod {t : α → Set F} (hs : Presented s) (ht : Presented t) :
    Presented (fun a => s a ×ˢ t a) := by
  induction hs with
  | empty => simpa using (empty (α := α) (E := E × F))
  | basic h =>
    induction ht with
    | empty => simpa using (empty (α := α) (E := E × F))
    | basic h' => exact .basic (h.prod h')
    | union _ _ ih ih' => simpa only [prod_union] using ih.union ih'
  | union _ _ ih ih' => simpa only [union_prod] using ih.union ih'
theorem test (hs : Presented s) (p : E → Prop)
    (h : ∀ {s : α → Set E}, Basic s → Basic (fun a => {x ∈ s a | p x})) :
    Presented (fun a => {x ∈ s a | p x}) := by
  induction hs with
  | empty => simpa using (empty (α := α) (E := E))
  | basic h' => exact .basic (h h')
  | @union s t _ _ ih ih' =>
    have he : (fun a => {x ∈ s a ∪ t a | p x}) =
        fun a => {x ∈ s a | p x} ∪ {x ∈ t a | p x} := by
      ext a x
      exact or_and_right
    rw [he]
    exact ih.union ih'
theorem equation [FiniteDimensional ℝ F] (hs : Presented s) (f : E → F)
    (hf : ∀ x, AnalyticAt ℝ f x) : Presented (fun a => {x ∈ s a | f x = 0}) :=
  hs.test _ fun h => h.equation f hf
theorem positive (hs : Presented s) (f : E → ℝ)
    (hf : ∀ x, AnalyticAt ℝ f x) : Presented (fun a => {x ∈ s a | 0 < f x}) :=
  hs.test _ fun h => h.positive f hf
theorem inter [FiniteDimensional ℝ E] {t : α → Set E} (hs : Presented s) (ht : Presented t) :
    Presented (fun a => s a ∩ t a) := by
  have he : (fun a => s a ∩ t a) =
      fun a => Prod.fst '' {z ∈ s a ×ˢ t a | z.1 - z.2 = 0} := by
    ext a x
    constructor
    · exact fun h => ⟨(x,x),⟨h,sub_self _⟩,rfl⟩
    rintro ⟨z,⟨⟨h,h'⟩,he⟩,rfl⟩
    exact ⟨h,(sub_eq_zero.mp he).symm ▸ h'⟩
  rw [he]
  exact ((hs.prod ht).equation _ (fun _ => analyticAt_fst.sub analyticAt_snd)).map _ (fun _ => analyticAt_fst)
end Presented
end Hilbert16.Projection
end
end -- module Hilbert16.Interior.Presented
section -- module Hilbert16.Interior.FiniteSamples
noncomputable section
open Set
namespace Hilbert16.Projection
variable {A : Set ℝ} {S : Finset ℝ}
theorem Splits.crossing (h : Splits S A) {x y : ℝ} (hxy : x ≤ y)
    (hn : ¬ (x ∈ A ↔ y ∈ A)) : ∃ w ∈ S, w ∈ Icc x y := by
  by_contra! he
  exact hn (h ordConnected_Icc (fun w hw hs => he w hs hw)
    x (left_mem_Icc.mpr hxy) y (right_mem_Icc.mpr hxy))
public def Crossing (A : Set ℝ) := {p : ℝ × ℝ // p.1 ≤ p.2 ∧ ¬ (p.1 ∈ A ↔ p.2 ∈ A)}
theorem of_crossings (h : ∀ x : Crossing A, ∃ w ∈ S, w ∈ Icc x.val.1 x.val.2) : Splits S A := by
  intro I hi hs x hx y hy
  have H {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y) : x ∈ A ↔ y ∈ A := by
    by_contra he
    obtain ⟨w,hw,hm⟩ := h ⟨(x,y),hxy,he⟩
    exact hs _ (hi.out hx hy hm) hw
  rcases le_total x y with h|h
  · exact H hx hy h
  exact (H hy hx h).symm
theorem finite_samples {n : ℕ}
    (h : ∀ t : Finset ℝ, ∃ B : Set ℝ, ∃ S : Finset ℝ, S.card ≤ n ∧ Splits S B ∧
      ∀ x ∈ t, x ∈ A ↔ x ∈ B) : ∃ S : Finset ℝ, S.card ≤ n ∧ Splits S A := by
  classical
  let C := Crossing A
  let F (x : C) := ⋃ i : Fin n, (fun z : Fin n → EReal => z i) ⁻¹' Icc (x.val.1 : EReal) x.val.2
  have hf (x) : IsClosed (F x) := isClosed_iUnion_of_finite fun i => isClosed_Icc.preimage (continuous_apply i)
  have he (s : Finset C) : (⋂ i ∈ s, F i).Nonempty := by
    let t := s.image (fun x => x.val.1) ∪ s.image (fun x => x.val.2)
    obtain ⟨B,S,hn,hh,hb⟩ := h t
    obtain ⟨z,hz⟩ := Geometry.Cuts.enumerate S hn
    refine ⟨fun i => (z i : EReal),mem_iInter₂.mpr fun x hx => ?_⟩
    have h₁ := hb _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
    have h₂ := hb _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    obtain ⟨w,hw,hw'⟩ := hh.crossing x.property.1
      (fun h' => x.property.2 (h₁.trans (h'.trans h₂.symm)))
    obtain ⟨i,rfl⟩ := hz w hw
    exact mem_iUnion.mpr ⟨i,EReal.coe_le_coe_iff.mpr hw'.1,EReal.coe_le_coe_iff.mpr hw'.2⟩
  obtain ⟨z,hz⟩ := CompactSpace.iInter_nonempty hf he
  let S := Finset.univ.image (fun i => (z i).toReal)
  have hn : S.card ≤ n := Finset.card_image_le.trans_eq (by simp)
  refine ⟨S,hn,of_crossings fun x => ?_⟩
  obtain ⟨i,h₁,h₂⟩ := mem_iUnion.mp (mem_iInter.mp hz x)
  have ht : z i ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) h₂
  have hb : z i ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h₁
  refine ⟨(z i).toReal,Finset.mem_image_of_mem _ (Finset.mem_univ i),?_,?_⟩
  · exact EReal.toReal_le_toReal h₁ (EReal.coe_ne_bot _) ht
  exact EReal.toReal_le_toReal h₂ hb (EReal.coe_ne_top _)
theorem Uniform.of_samples {α β : Type} {s : α → Set ℝ} {t : β → Set ℝ} (ht : Uniform t)
    (h : ∀ a (k : Finset ℝ), ∃ b, ∀ x ∈ k, x ∈ s a ↔ x ∈ t b) : Uniform s := by
  obtain ⟨n,hn⟩ := ht
  refine ⟨n,fun a => finite_samples fun k => ?_⟩
  obtain ⟨b,hb⟩ := h a k
  obtain ⟨S,hs,hs'⟩ := hn b
  exact ⟨t b,S,hs,hs',hb⟩
end Hilbert16.Projection
end
end -- module Hilbert16.Interior.FiniteSamples
section -- module Hilbert16.Interior.ProjectedCuts
noncomputable section
open Dulac Set
namespace Hilbert16.Geometry
variable {α : Type} {V : α → Plane → Plane}
  {σ v : α → ℝ → Plane} {I : α → Set ℝ}
theorem projected_cuts (ho : ∀ a, IsOpen (I a)) (hi : ∀ a, (I a).OrdConnected)
    (hd : ∀ a t, t ∈ I a → HasDerivAt (σ a) (v a t) t)
    (hc : ∀ a, ContinuousOn (v a) (I a))
    (hz : Projection.Uniform (fun a => {t ∈ I a | V a (σ a t) = 0}))
    (he : Projection.Uniform (fun a => {t ∈ I a | det (V a (σ a t)) (v a t) = 0})) :
    ∃ n, ∀ a, Nonempty (Pieces (V a) (σ a '' I a) (n+(n+1)) (n+1)) := by
  classical
  obtain ⟨r,hr⟩ := hz
  obtain ⟨s,hs⟩ := he
  refine ⟨r+s,fun a => ?_⟩
  obtain ⟨R,hr,hR⟩ := hr a
  obtain ⟨S,hs,hS⟩ := hs a
  apply classify_cut (ho a) (hi a) (hd a) (hc a)
    ((Finset.card_union_le R S).trans (Nat.add_le_add hr hs))
  intro k
  let J := I a ∩ Cuts.gap (R ∪ S) k.val
  have hj : J.OrdConnected := (hi a).inter (Cuts.connected_gap _ _)
  have hav : ∀ t ∈ J, t ∉ R ∪ S := fun _ h => h.2.1
  by_cases h : ∃ t ∈ J, V a (σ a t) = 0
  · obtain ⟨t,ht,h⟩ := h
    exact Or.inl fun u hu => ((hR.mono Finset.subset_union_left hj hav _ ht _ hu).mp ⟨ht.1,h⟩).2
  push Not at h
  by_cases h' : ∃ t ∈ J, det (V a (σ a t)) (v a t) = 0
  · obtain ⟨t,ht,h'⟩ := h'
    exact Or.inr (Or.inr fun u hu => ⟨h _ hu,
      ((hS.mono Finset.subset_union_right hj hav _ ht _ hu).mp ⟨ht.1,h'⟩).2⟩)
  push Not at h'
  exact Or.inr (Or.inl h')
end Hilbert16.Geometry
end
end -- module Hilbert16.Interior.ProjectedCuts
section -- module Hilbert16.Interior.Secants
noncomputable section
open Dulac Set Filter
open scoped Topology
namespace Hilbert16.Geometry
public def secant (V : Plane → Plane) (σ : ℝ → Plane) (I : Set ℝ) (δ r : ℝ) :=
  {t ∈ I | t+r ∈ I ∧ det (V (σ t)) (σ (t+r) - σ t)^2 < δ*r^2}
theorem secant_test (u w : Plane) (δ : ℝ) {r : ℝ} (hr : 0 < r) :
    det u w ^ 2 < δ*r^2 ↔ det u (r⁻¹ • w)^2 < δ := by
  have he : det u (r⁻¹ • w) = det u w / r := by
    unfold det
    change u.1 * (r⁻¹ * w.2) - u.2 * (r⁻¹ * w.1) = _
    rw [div_eq_mul_inv]
    ring
  rw [he,div_pow,div_lt_iff₀ (sq_pos_of_pos hr)]
variable {V : Plane → Plane} {σ v : ℝ → Plane} {I : Set ℝ}
theorem secant_limit (ho : IsOpen I) (hd : ∀ t ∈ I, HasDerivAt σ (v t) t) (t : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      (t ∈ I ∧ det (V (σ t)) (v t) = 0) ↔ t ∈ secant V σ I δ r := by
  by_cases ht : t ∈ I
  swap
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simp [secant,ht]
  let f := fun w => det (V (σ t)) w ^ 2
  have hc : Continuous f := by unfold f det; fun_prop
  have hl := hc.continuousAt.tendsto.comp (hd t ht).tendsto_slope_zero_right
  have hi : ∀ᶠ r in 𝓝[>] (0:ℝ), t+r ∈ I := by
    have h : ContinuousAt (fun r : ℝ => t+r) 0 := continuousAt_const.add continuousAt_id
    exact (h.eventually (ho.eventually_mem (by simpa using ht))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  by_cases he : det (V (σ t)) (v t) = 0
  · filter_upwards [hpos] with δ hδ
    have ht' : f (v t) < δ := by simpa [f,he] using hδ
    filter_upwards [hl (gt_mem_nhds ht'),hi,hpos] with r hv hm hr
    exact iff_of_true ⟨ht,he⟩ ⟨ht,hm,(secant_test _ _ _ hr).mpr hv⟩
  have hp : 0 < f (v t) := sq_pos_of_ne_zero he
  filter_upwards [(eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds] with δ hδ
  filter_upwards [hl (lt_mem_nhds hδ),hpos] with r hv hr
  exact iff_of_false (fun h => he h.2) (fun h => hv.not_gt ((secant_test _ _ _ hr).mp h.2.2))
public abbrev Trial := ↥(Ioo (0:ℝ) 1)
variable {α : Type}
theorem secant_uniform {V : α → Plane → Plane} {σ v : α → ℝ → Plane} {I : α → Set ℝ}
    (ho : ∀ a, IsOpen (I a))
    (hd : ∀ a t, t ∈ I a → HasDerivAt (σ a) (v a t) t)
    (hs : Projection.Uniform (fun z : α × (Trial × Trial) =>
      secant (V z.1) (σ z.1) (I z.1) z.2.1 z.2.2)) :
    Projection.Uniform (fun a => {t ∈ I a | det (V a (σ a t)) (v a t) = 0}) := by
  apply hs.of_samples
  intro a k
  have H : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨δ,hδ,h⟩ := (H.and ((eventually_all_finset k).mpr fun t _ =>
    secant_limit (V := V a) (ho a) (hd a) t)).exists
  obtain ⟨r,hr,h'⟩ := (H.and ((eventually_all_finset k).mpr h)).exists
  exact ⟨(a,⟨δ,hδ⟩,⟨r,hr⟩),h'⟩
theorem secant_cuts {V : α → Plane → Plane} {σ v : α → ℝ → Plane} {I : α → Set ℝ}
    (ho : ∀ a, IsOpen (I a)) (hi : ∀ a, (I a).OrdConnected)
    (hd : ∀ a t, t ∈ I a → HasDerivAt (σ a) (v a t) t)
    (hc : ∀ a, ContinuousOn (v a) (I a))
    (hz : Projection.Uniform (fun a => {t ∈ I a | V a (σ a t) = 0}))
    (hs : Projection.Uniform (fun z : α × (Trial × Trial) =>
      secant (V z.1) (σ z.1) (I z.1) z.2.1 z.2.2)) :
    ∃ n, ∀ a, Nonempty (Pieces (V a) (σ a '' I a) (n+(n+1)) (n+1)) := by
  apply projected_cuts ho hi hd hc hz
  exact secant_uniform ho hd hs
end Hilbert16.Geometry
end
end -- module Hilbert16.Interior.Secants
section -- module Hilbert16.Interior.GraphCuts
noncomputable section
open Dulac Set
namespace Hilbert16.Geometry
open Projection
namespace CutGraph
public abbrev Point := ℝ × Plane × Plane
public abbrev Pair := (Point × Point) × (ℝ × ℝ)
public def point (V : Plane → Plane) (σ : ℝ → Plane) (t : ℝ) : Point :=
  (t,σ t,V (σ t))
public def matchStep (z : Pair) : ℝ := z.1.2.1 - (z.1.1.1 + z.2.2)
public def test (z : Pair) : ℝ := z.2.1*z.2.2^2 - det z.1.1.2.2 (z.1.2.2.1-z.1.1.2.1)^2
theorem analytic_match (z : Pair) : AnalyticAt ℝ matchStep z := by
  exact (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)).sub
    ((analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)).add (analyticAt_snd.comp analyticAt_snd))
theorem analytic_test (z : Pair) : AnalyticAt ℝ test z := by
  have h : AnalyticAt ℝ (fun w : Pair => w.1.1.2) z :=
    analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  have h' : AnalyticAt ℝ (fun w : Pair => w.1.2.2) z :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hu := analyticAt_snd.comp h
  have hv := (analyticAt_fst.comp h').sub (analyticAt_fst.comp h)
  have hd := ((analyticAt_fst.comp hu).mul (analyticAt_snd.comp hv)).sub
    ((analyticAt_snd.comp hu).mul (analyticAt_fst.comp hv))
  exact ((analyticAt_fst.comp analyticAt_snd).mul ((analyticAt_snd.comp analyticAt_snd).fun_pow 2)).sub
    (hd.fun_pow 2)
variable {α : Type} {V : α → Plane → Plane} {σ v : α → ℝ → Plane} {I : α → Set ℝ}
theorem singular (h : Presented (fun a => point (V a) (σ a) '' I a)) :
    Presented (fun a => {t ∈ I a | V a (σ a t) = 0}) := by
  let vel := fun z : Point => z.2.2
  have he : (fun a => {t ∈ I a | V a (σ a t) = 0}) = fun a =>
      Prod.fst '' {z ∈ point (V a) (σ a) '' I a | vel z = 0} := by
    ext a t
    constructor
    · rintro ⟨ht,hv⟩
      exact ⟨_,⟨⟨t,ht,rfl⟩,hv⟩,rfl⟩
    rintro ⟨_,⟨⟨u,hu,rfl⟩,hv⟩,rfl⟩
    exact ⟨hu,hv⟩
  rw [he]
  exact (h.equation vel (fun _ => analyticAt_snd.comp analyticAt_snd)).map _ (fun _ => analyticAt_fst)
theorem secants (h : Presented (fun a => point (V a) (σ a) '' I a)) :
    Presented (fun z : α × (Trial × Trial) =>
      secant (V z.1) (σ z.1) (I z.1) z.2.1 z.2.2) := by
  let A := α × (Trial × Trial)
  let f := fun a : A => point (V a.1) (σ a.1)
  let B := fun a : A => f a '' I a.1
  have hb : Presented B := h.reparam Prod.fst
  let p := fun a : A => (a.2.1.val,a.2.2.val)
  have hp : Presented (fun a => {p a}) := .basic (Basic.parameter
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))
    (fun a => ⟨Ioo_subset_Icc_self a.2.1.property,Ioo_subset_Icc_self a.2.2.property⟩))
  let time := fun z : Pair => z.1.1.1
  have he : (fun z : A => secant (V z.1) (σ z.1) (I z.1) z.2.1 z.2.2) = fun a =>
      time '' {z ∈ {w ∈ (B a ×ˢ B a) ×ˢ {p a} | matchStep w = 0} | 0 < test z} := by
    ext a t
    constructor
    · rintro ⟨ht,ht',hd⟩
      exact ⟨((f a t,f a (t+a.2.2)),p a),
        ⟨⟨⟨⟨mem_image_of_mem _ ht,mem_image_of_mem _ ht'⟩,rfl⟩,sub_self _⟩,sub_pos.mpr hd⟩,rfl⟩
    rintro ⟨⟨⟨x,y⟩,q⟩,⟨⟨⟨⟨⟨u,hu,rfl⟩,⟨w,hw,rfl⟩⟩,rfl⟩,hm⟩,hv⟩,rfl⟩
    have he : w = u + a.2.2 := sub_eq_zero.mp hm
    subst w
    exact ⟨hu,hw,sub_pos.mp hv⟩
  rw [he]
  exact ((((hb.prod hb).prod hp).equation _ analytic_match).positive _ analytic_test).map _
    (fun _ => analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst))
theorem stratification (h : Presented (fun a => point (V a) (σ a) '' I a))
    (ho : ∀ a, IsOpen (I a)) (hi : ∀ a, (I a).OrdConnected)
    (hd : ∀ a t, t ∈ I a → HasDerivAt (σ a) (v a t) t)
    (hc : ∀ a, ContinuousOn (v a) (I a)) :
    ∃ n, ∀ a, Nonempty (Pieces (V a) (σ a '' I a) (n+(n+1)) (n+1)) :=
  secant_cuts ho hi hd hc (singular h).uniform (secants h).uniform
end CutGraph
end Hilbert16.Geometry
end
end -- module Hilbert16.Interior.GraphCuts
section -- module Hilbert16.Interior.SubanalyticCuts
noncomputable section
open Dulac Set
namespace Hilbert16.Geometry.CutGraph
open Projection Connector
variable {d : ℕ} {α : Type} {σ v : α → ℝ → Plane} {I : α → Set ℝ}
public def graph (σ : ℝ → Plane) (I : Set ℝ) := (fun t => (t,σ t)) '' I
public def lift (z : (ℝ × Plane) × Data d) : Point := (z.1.1,z.1.2,system z.2 z.1.2)
theorem analytic_lift (z : (ℝ × Plane) × Data d) : AnalyticAt ℝ lift z := by
  have h : AnalyticAt ℝ (fun w : (ℝ × Plane) × Data d => w.1.2) z :=
    analyticAt_snd.comp analyticAt_fst
  exact (analyticAt_fst.comp analyticAt_fst).prod (h.prod
    (((analytic_val _).comp ((analyticAt_fst.comp analyticAt_snd).prod h)).prod
    ((analytic_val _).comp ((analyticAt_snd.comp analyticAt_snd).prod h))))
theorem bounded (h : Presented (fun a => graph (σ a) (I a))) (p : α → Data d)
    {K : Set (Data d)} (hk : IsCompact K) (hp : ∀ a, p a ∈ K) :
    Presented (fun a => point (system (p a)) (σ a) '' I a) := by
  have he : (fun a => point (system (p a)) (σ a) '' I a) =
      fun a => lift '' (graph (σ a) (I a) ×ˢ {p a}) := by
    ext a z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨((t,σ a t),p a),⟨⟨t,ht,rfl⟩,rfl⟩,rfl⟩
    rintro ⟨⟨_,_⟩,⟨⟨t,ht,rfl⟩,rfl⟩,rfl⟩
    exact ⟨t,ht,rfl⟩
  rw [he]
  exact (h.prod (.basic (Basic.parameter hk hp))).map _ analytic_lift
theorem system_scale (b : ℝ) (p : Data d) (z : Plane) :
    system (b • p) z = b • system p z :=
  Prod.ext (val_scale b p.1 z) (val_scale b p.2 z)
theorem det_scale (b : ℝ) (u w : Plane) : det (b • u) w = b * det u w := by
  change b*u.1*w.2 - b*u.2*w.1 = b*(u.1*w.2-u.2*w.1)
  ring
theorem rescaled {V W : α → Plane → Plane}
    (h : Presented (fun a => point (W a) (σ a) '' I a))
    (hr : ∀ a z, W a z = 0 ↔ V a z = 0)
    (hm : ∀ a z w, det (W a z) w = 0 ↔ det (V a z) w = 0)
    (ho : ∀ a, IsOpen (I a)) (hi : ∀ a, (I a).OrdConnected)
    (hd : ∀ a t, t ∈ I a → HasDerivAt (σ a) (v a t) t)
    (hc : ∀ a, ContinuousOn (v a) (I a)) :
    ∃ n, ∀ a, Nonempty (Pieces (V a) (σ a '' I a) (n+(n+1)) (n+1)) := by
  have ht := secant_uniform (V := W) ho hd (secants h).uniform
  have hs := (singular h).uniform
  simp_rw [hr] at hs
  simp_rw [hm] at ht
  exact projected_cuts ho hi hd hc hs ht
theorem polynomial (h : Presented (fun a => graph (σ a) (I a)))
    (ho : ∀ a, IsOpen (I a)) (hi : ∀ a, (I a).OrdConnected)
    (hd : ∀ a t, t ∈ I a → HasDerivAt (σ a) (v a t) t)
    (hc : ∀ a, ContinuousOn (v a) (I a)) (p : α → Data d) :
    ∃ n, ∀ a, Nonempty (Pieces (system (p a)) (σ a '' I a) (n+(n+1)) (n+1)) := by
  let b := fun a => (‖p a‖ + 1)⁻¹
  let q := fun a => b a • p a
  have hb (a) : 0 < b a := by unfold b; positivity
  have hn (a) : q a ∈ Metric.closedBall 0 1 := by
    rw [mem_closedBall_zero_iff]
    unfold q
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hb a)]
    exact (inv_mul_le_iff₀ (by positivity : 0 < ‖p a‖+1)).mpr (by linarith)
  have hg := bounded h q (isCompact_closedBall _ _) hn
  have hr (a) (z) : system (q a) z = 0 ↔ system (p a) z = 0 := by
    simp only [q,system_scale,smul_eq_zero,(hb a).ne',false_or]
  have hm (a) (z w) : det (system (q a) z) w = 0 ↔ det (system (p a) z) w = 0 := by
    simp only [q,system_scale,det_scale,mul_eq_zero,(hb a).ne',false_or]
  exact rescaled (V := fun a => system (p a)) (W := fun a => system (q a)) hg hr hm ho hi hd hc
/-- The same bound works for every polynomial pair of the declared degree. -/
theorem polynomial_fields (h : Presented (fun a => graph (σ a) (I a)))
    (ho : ∀ a, IsOpen (I a)) (hi : ∀ a, (I a).OrdConnected)
    (hd : ∀ a t, t ∈ I a → HasDerivAt (σ a) (v a t) t)
    (hc : ∀ a, ContinuousOn (v a) (I a)) (d : ℕ) :
    ∃ n, ∀ a (P Q : Poly), P.totalDegree ≤ d → Q.totalDegree ≤ d →
      Nonempty (Pieces (field P Q) (σ a '' I a) (n+(n+1)) (n+1)) := by
  let W := α × Data d
  obtain ⟨n,hn⟩ := polynomial (h.reparam (fun a : W => a.1))
    (fun a => ho a.1) (fun a => hi a.1) (fun a => hd a.1) (fun a => hc a.1) Prod.snd
  refine ⟨n,fun a P Q hP hQ => ?_⟩
  obtain ⟨p,hp⟩ := polynomial_system hP hQ
  rw [← hp]
  exact hn (a,p)
end Hilbert16.Geometry.CutGraph
end
end -- module Hilbert16.Interior.SubanalyticCuts
section -- module Hilbert16.Interior.PlaneTests
noncomputable section
open Set Function Filter Dulac Module
open scoped Topology
namespace Hilbert16.Geometry.PlaneTests
open TangentDirections
variable {P X Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
public abbrev Label := Option (Option Bool)
public def row (b : Option Bool) (w : Plane) : Plane →L[ℝ] ℝ :=
  match b with
  | some i => axis i
  | none => w.1 • axis false - w.2 • axis true
theorem row_none (w z : Plane) : row none w z = det w z := rfl
variable (F : P × X → Y) (u w : P × X → Plane) (B : Y →L[ℝ] X)
public def test (b : Label) (z : P × X) : ℝ :=
  match b with
  | none => Domain.quad (w z)
  | some i => Domain.quad (fun j => row i (w z) (fderiv ℝ u z (dir F B j z)))
variable {F u w B}
theorem analytic {z : P × X} (hF : AnalyticAt ℝ F z) (hu : AnalyticAt ℝ u z)
    (hw : AnalyticAt ℝ w z) (b : Label) : AnalyticAt ℝ (test F u w B b) z := by
  rcases b with _|b
  · exact (Domain.analytic_quad _).comp hw
  have h (j) : AnalyticAt ℝ (fun a => fderiv ℝ u a (dir F B j a)) z :=
    analytic_bilin (ContinuousLinearMap.id ℝ _) hu.fderiv (analytic_dir hF j)
  have ht (j) : AnalyticAt ℝ (fun a => row b (w a) (fderiv ℝ u a (dir F B j a))) z := by
    rcases b with _|i
    · exact ((analyticAt_fst.comp hw).mul (analyticAt_snd.comp (h j))).sub
        ((analyticAt_snd.comp hw).mul (analyticAt_fst.comp (h j)))
    exact ((axis i).analyticAt _).comp (h j)
  exact (Domain.analytic_quad _).comp (analyticAt_pi_iff.mpr ht)
theorem zero {p : P} {x : X} {b : Option Bool} (hF : AnalyticAt ℝ F (p,x))
    (hu : AnalyticAt ℝ u (p,x)) (hd : minor F B (p,x) ≠ 0) :
    test F u w B (some b) (p,x) = 0 ↔ ∀ v, fderiv ℝ (fun y => F (p,y)) x v = 0 →
      row b (w (p,x)) (fderiv ℝ (fun y => u (p,y)) x v) = 0 := by
  rw [← jac_eq hF,← jac_eq hu]
  let A := jac F (p,x)
  let L := (row b (w (p,x))).comp (jac u (p,x))
  let g := fun j => L (tangent A B (finBasis ℝ X j))
  change Domain.quad g = 0 ↔ ∀ v, A v = 0 → L v = 0
  rw [show Domain.quad g = 0 ↔ g = 0 by simp [Domain.quad]]
  constructor
  · intro he v hv
    rw [expansion hv hd,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,show L _ = 0 from congrFun he i,smul_zero]
  intro he
  funext i
  exact he _ (null ..)
variable {p : P} {s : Set X} {V : Plane → Plane}
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem infer_test {A B : X → Prop} (h : UniformTest s A) (he : ∀ x ∈ s, A x ↔ B x) :
    UniformTest s B := by
  rcases h with h|h
  · exact Or.inl fun x hx => (he _ hx).mp (h x hx)
  exact Or.inr fun x hx => (he _ hx).not.mp (h x hx)
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem infer_not {A B : X → Prop} (h : UniformTest s A) (he : ∀ x ∈ s, A x ↔ ¬ B x) :
    UniformTest s B := by
  rcases infer_test h he with h|h
  · exact Or.inr h
  exact Or.inl fun x hx => not_not.mp (h x hx)
public def slice (u : P × X → Y) (p : P) := fun x => u (p,x)
theorem kind (hs : GlobalGraph.Locus (slice F p) s)
    (hF : ∀ x ∈ s, AnalyticAt ℝ F (p,x)) (hu : ∀ x ∈ s, AnalyticAt ℝ u (p,x))
    (hm : ∀ x ∈ s, minor F B (p,x) ≠ 0)
    (hv : ∀ x ∈ s, ∃ b : ℝ, b ≠ 0 ∧ w (p,x) = b • V (u (p,x)))
    (he : ∀ x ∈ s, LowRank (slice F p) (slice u p) x)
    (ht : ∀ b, UniformTest s (fun x => test F u w B b (p,x) = 0)) :
    Kind V (slice u p '' s) := by
  apply image_kind hs (fun x hx => (hu _ hx).comp (analyticAt_const.prod analyticAt_id)) he
  · intro i
    apply infer_not (ht (some (some i)))
    intro x hx
    rw [zero (hF _ hx) (hu _ hx) (hm _ hx)]
    simp only [Active,not_exists,not_and,not_not,row]
    rfl
  · apply infer_test (ht none)
    intro x hx
    obtain ⟨b,hb,hv⟩ := hv x hx
    simp [test,Domain.quad,hv,hb]
  apply infer_not (ht (some none))
  intro x hx
  obtain ⟨b,hb,hv⟩ := hv x hx
  rw [zero (hF _ hx) (hu _ hx) (hm _ hx)]
  simp only [Crossing,not_exists,not_and,not_not,row_none,hv,CutGraph.det_scale,mul_eq_zero,hb,false_or]
  rfl
end Hilbert16.Geometry.PlaneTests
end
end -- module Hilbert16.Interior.PlaneTests
section -- module Hilbert16.Interior.PersistentCover
noncomputable section
open Set Function Filter Dulac
open scoped Topology
namespace Hilbert16.Geometry
open RegularCover GlobalGraph PlaneTests
variable {α P X Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
theorem persistent_component {U : Set X} {F : X → Y} {f : X → ℝ} (ho : IsOpen U)
    (hF : AnalyticOnNhd ℝ F U) (hf : AnalyticOnNhd ℝ f U)
    (hr : ∀ x ∈ source U F, Surjective (fderiv ℝ F x)) (a : source U F)
    (ha : ∀ᶠ y in 𝓝 a.val, F y = 0 → f y = 0) : ∀ x ∈ component a, f x = 0 := by
  let e := fun x => (f x,(0:ℝ))
  have he : AnalyticOnNhd ℝ e U := fun x hx => (hf _ hx).prod analyticAt_const
  have he' : ∀ᶠ v : source U F in 𝓝 a, e v.val ∈ ({0} : Set Plane) := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually ha] with y hy
    exact Prod.ext (hy y.property.2) rfl
  rintro x ⟨z,hz,rfl⟩
  have h := regular_propagation ho hF hr he (ConnectedComponents.coe_eq_coe'.mpr hz).symm
    isClosed_singleton (fun x _ => ⟨id,analyticAt_id,Eventually.of_forall fun _ => Iff.rfl⟩) he'
  exact congrArg Prod.fst h
omit [FiniteDimensional ℝ P] in
theorem regular_cover {p : α → P} {u : P × X → Plane} {W : α → Plane → Plane}
    {D : Datum P X Y} (hn : D.ComponentBound) (hi : D.FullRank)
    {s : P → Set X} (hs : ∀ p x, x ∈ s p → (p,x) ∈ D.dom.U)
    {f : P × X → ℝ} (hf : AnalyticOnNhd ℝ f D.dom.U)
    (H : ∀ a T, Locus (slice D.f (p a)) T → T ⊆ D.fibre (p a) →
       (∀ x ∈ T, f (p a,x) = 0) → (T ∩ s (p a)).Nonempty → Kind (W a) (slice u (p a) '' T)) :
    (cover p u W).good (persistent s D.f f) := by
  obtain ⟨n,hn⟩ := hn
  refine ⟨n,fun a => ?_⟩
  let r := p a
  let U := (D.slice r).U
  let F := slice D.f r
  let S := persistent s D.f f r
  let Z := source U F
  let e := slice u r
  let B := {z : Z | z.val ∈ S}
  have he : e '' S ⊆ (e ∘ Subtype.val) '' B := by
    rintro y ⟨x,hx,rfl⟩
    exact ⟨⟨x,hs _ _ hx.1.1,hx.1.2.1⟩,hx,rfl⟩
  have hU : IsOpen U := (D.slice r).isOpen
  have hF : AnalyticOnNhd ℝ F U := D.analytic_eqn r
  have hg : AnalyticOnNhd ℝ (slice f r) U := fun x hx => (hf _ hx).comp (analyticAt_const.prod analyticAt_id)
  have hI : ∀ x ∈ Z, Surjective (fderiv ℝ F x) := by
    intro x hx
    exact jac_eq (D.analytic (r,x) hx.1) ▸ hi r x hx
  refine (Classed.components (X := Z) (hn r) ?_).mono he
  intro z hz
  have hz' : ∀ᶠ y in 𝓝 z.val, F y = 0 → slice f r y = 0 := hz.2
  have ht : component z ⊆ D.fibre r := by rintro _ ⟨w,_,rfl⟩; exact w.property
  have hu := H a (component z) (component_locus hU hF hI z) ht
    (persistent_component hU hF hg hI z hz') ⟨z.val,⟨z,mem_connectedComponent,rfl⟩,hz.1.1⟩
  rw [component,image_image] at hu
  exact hu
end Hilbert16.Geometry
end
end -- module Hilbert16.Interior.PersistentCover
section -- module Hilbert16.Interior.PlaneRank
noncomputable section
open Set Function Dulac
namespace Hilbert16.Geometry.PlaneTests
open TangentDirections GlobalGraph
variable {P X Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
public def fullTest (F : P × X → Y) (u w : P × X → Plane) (B : Y →L[ℝ] X) : Option Label → P × X → ℝ
  | none => fun z => Domain.quad (fun j : MinorIndex X (Y × Plane) => minor (combined F u) (columns j) z)
  | some i => PlaneTests.test F u w B i
variable {F : P × X → Y} {u w : P × X → Plane} {B : Y →L[ℝ] X} {p : P} {x : X} {z : P × X}
theorem analytic_fullTest (hF : AnalyticAt ℝ F z) (hu : AnalyticAt ℝ u z)
    (hw : AnalyticAt ℝ w z) (b : Option Label) : AnalyticAt ℝ (fullTest F u w B b) z := by
  rcases b with _|b
  · exact (Domain.analytic_quad _).comp (analyticAt_pi_iff.mpr fun j => analytic_minor (hF.prod hu))
  exact analytic hF hu hw b
theorem fullTest_zero (hF : AnalyticAt ℝ F (p,x)) (hu : AnalyticAt ℝ u (p,x)) :
    fullTest F u w B none (p,x) = 0 ↔ ¬ Surjective ((fderiv ℝ (slice F p) x).prod
      (fderiv ℝ (slice u p) x)) := by
  let A := jac (combined F u) (p,x)
  have ha : A = (fderiv ℝ (slice F p) x).prod (fderiv ℝ (slice u p) x) := by
    have h : AnalyticAt ℝ (combined F u) (p,x) := hF.prod hu
    unfold A
    rw [jac_eq h]
    exact combined_deriv (hF.comp (analyticAt_const.prod analyticAt_id))
      (hu.comp (analyticAt_const.prod analyticAt_id))
  let g := fun j : MinorIndex X (Y × Plane) => determinant (A.comp (columns j))
  rw [← ha]
  change Domain.quad g = 0 ↔ ¬ Surjective A
  rw [show Domain.quad g = 0 ↔ g = 0 by simp [Domain.quad]]
  constructor
  · intro he hs
    obtain ⟨i,hi⟩ := exists_columns_bijective hs
    exact (determinant_ne_zero _).mpr hi (congrFun he i)
  intro hs
  funext i
  by_contra hn
  have h := ((determinant_ne_zero _).mp hn).2
  exact hs fun y => by obtain ⟨v,hv⟩ := h y; exact ⟨columns i v,hv⟩
end Hilbert16.Geometry.PlaneTests
end
end -- module Hilbert16.Interior.PlaneRank
section -- module Hilbert16.Interior.PlaneStrata
noncomputable section
open Set Function Filter Dulac
open scoped Topology
namespace Hilbert16.Geometry
open RegularCover GlobalGraph PlaneTests TangentDirections Projection
variable {α P X Y Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {D : Datum P X Z} {u w : P × X → Plane} {K : Set (P × X)}
  {p : α → P} {V : α → Plane → Plane}
public def agrees (a b : Plane) := ∃ t : ℝ, t ≠ 0 ∧ a = t • b
public structure EdgeData (D : Datum P X Z) (u w : P × X → Plane) (K : Set (P × X))
    (p : α → P) (V : α → Plane → Plane) : Prop where
  data : CompactData D u K
  analytic : AnalyticOnNhd ℝ w K
  velocity : ∀ a x, x ∈ D.fibre (p a) → agrees (w (p a,x)) (V a (u (p a,x)))
public def edge (D : Datum P X Z) (u : P × X → Plane) (p : P) :=
  {x ∈ D.fibre p | u (p,x) ∉ interior (slice u p '' D.fibre p)}
namespace EdgeData
variable (h : EdgeData D u w K p V) {F : P × X → Y}
include h in
theorem masked (hF : AnalyticOnNhd ℝ F K) (B : Y →L[ℝ] X) (k : Finset (Option Label)) :
    let t := PlaneTests.fullTest F u w B
    let d := Mask.margin (minor F B) t k
    let f := Mask.eqn D.f t k
    (cover p u V).good (persistent (fun a => {x ∈ edge D u a | 0 < d (a,x)}) F f) := by
  classical
  let t := PlaneTests.fullTest F u w B
  let d := Mask.margin (minor F B) t k
  let f := Mask.eqn D.f t k
  have ht (z) (hz : z ∈ K) (i) : AnalyticAt ℝ (t i) z :=
    PlaneTests.analytic_fullTest (hF z hz) (h.data.analytic z hz) (h.analytic z hz) i
  have hd : AnalyticOnNhd ℝ d K := fun z hz => Mask.analytic_margin (analytic_minor (hF z hz)) (ht z hz)
  have hf : AnalyticOnNhd ℝ f K := fun z hz => Mask.analytic_eqn (h.data.eqn z hz) (ht z hz)
  let U := D.dom.restrict d (hd.mono h.data.inside)
  have hU : U.U ⊆ K := fun _ hz => h.data.inside hz.1
  let G : Datum P X Y := ⟨U,F,hF.mono hU⟩
  have hG : G.FullRank := by
    intro p x hx y
    have he := (Mask.positive.mp hx.1.2).1
    obtain ⟨u,hu⟩ := ((determinant_ne_zero _).mp he).2 y
    exact ⟨B u,hu⟩
  have hb : G.ComponentBound := by
    apply G.presentation_basic.bound_of_compact h.data.compact _ hU
    intro z hz
    exact (hF z hz).prod (analyticAt_pi_iff.mpr fun i => Fin.cases (hd z hz)
      (fun j => h.data.margins j z hz) i)
  let s := fun a => {x ∈ edge D u a | 0 < d (a,x)}
  have hs : ∀ p x, x ∈ s p → (p,x) ∈ G.dom.U := fun _ _ hx => ⟨hx.1.1.1,hx.2⟩
  refine regular_cover hb hG hs (hf.mono hU) ?_
  rintro a T hl hT h₀ ⟨z,hz,he⟩
  have hu (x) (hx : x ∈ T) : (p a,x) ∈ K := hU (hT hx).1
  have hp (x) (hx : x ∈ T) := Mask.positive.mp (hT hx).1.2
  have hq (x) (hx : x ∈ T) := Mask.zero.mp (h₀ _ hx)
  have hi : T ⊆ D.fibre (p a) := fun _ hx => ⟨(hT hx).1.1,(hq _ hx).1⟩
  have hnr : LowRank (slice F (p a)) (slice u (p a)) z := lowRank_at_edge hl
    (fun x hx => (h.data.analytic _ (hu x hx)).comp (analyticAt_const.prod analyticAt_id))
    hz (fun h' => he.1.2 (interior_mono (image_mono hi) h'))
  have hm (x) (hx : x ∈ T) : t none (p a,x) = 0 ↔ LowRank (slice F (p a)) (slice u (p a)) x :=
    fullTest_zero (hF _ (hu x hx)) (h.data.analytic _ (hu x hx))
  have hn : none ∉ k := fun h' => (hp z hz).2 none h' ((hm z hz).mpr hnr)
  have he : ∀ x ∈ T, LowRank (slice F (p a)) (slice u (p a)) x := fun x hx =>
    (hm x hx).mp ((hq x hx).2 none hn)
  refine PlaneTests.kind (F := F) (B := B) (w := w) hl (fun x hx => hF _ (hu x hx))
    (fun x hx => h.data.analytic _ (hu x hx)) (fun x hx => (hp x hx).1)
    (fun x hx => h.velocity _ _ (hi hx)) he ?_
  intro b
  by_cases hb : some b ∈ k
  · exact Or.inr fun x hx => (hp x hx).2 (some b) hb
  exact Or.inl fun x hx => (hq x hx).2 (some b) hb
include h in
theorem step (hF : AnalyticOnNhd ℝ F K) : Step (cover p u V) K (edge D u) F := by
  classical
  let A := MinorIndex X Y × Finset (Option Label)
  let b := fun i : A => columns i.1
  let t := fun i => PlaneTests.fullTest F u w (b i)
  let d := fun i => Mask.margin (minor F (b i)) (t i) i.2
  let f := fun i => Mask.eqn D.f (t i) i.2
  let s := fun i a => {x ∈ edge D u a | 0 < d i (a,x)}
  refine ⟨A,inferInstance,f,s,?_,?_,fun i => h.masked hF (b i) i.2⟩
  · exact fun i z hz => Mask.analytic_eqn (h.data.eqn z hz) (fun j =>
      PlaneTests.analytic_fullTest (hF z hz) (h.data.analytic z hz) (h.analytic z hz) j)
  intro r x hx
  obtain ⟨i,hi⟩ := exists_columns_bijective hx.2.2
  have hm : minor F (columns i) (r,x) ≠ 0 := (determinant_ne_zero _).mpr hi
  obtain ⟨k,hk,he⟩ := Mask.choose (f := PlaneTests.fullTest F u w (columns i)) hm hx.1.1.2
  exact ⟨(i,k),⟨hx.1,hk⟩,he⟩
include h in
theorem stratification : ∃ n, ∀ a, Classed (V a) (output D p u a \ interior (output D p u a)) n := by
  obtain ⟨n,hn⟩ := of_regular (cover p u V) h.data.compact (s := edge D u)
    (fun _ _ hx => h.data.inside hx.1.1) (fun _ _ _ _ _ hF => h.step hF)
  refine ⟨n,fun a => (hn a).mono ?_⟩
  rintro _ ⟨⟨x,hx,rfl⟩,he⟩
  exact ⟨x,⟨hx,he⟩,rfl⟩
end EdgeData
public structure ThinData (D : Datum P X Z) (u w : P × X → Plane) (K : Set (P × X))
    (p : α → P) (V : α → Plane → Plane) : Prop extends EdgeData D u w K p V where
  thin : ∀ a, interior (output D p u a) = ∅
theorem ThinData.stratification (h : ThinData D u w K p V) : ∃ n, ∀ a, Classed (V a) (output D p u a) n := by
  obtain ⟨n,hn⟩ := h.toEdgeData.stratification
  exact ⟨n,fun a => by simpa only [h.thin,sdiff_empty] using hn a⟩
end Hilbert16.Geometry
end
end -- module Hilbert16.Interior.PlaneStrata
section -- module Hilbert16.Interior.ProjectedEdges
noncomputable section
open Set Function Dulac
namespace Hilbert16.Geometry
open Projection
public def rim {X : Type} [TopologicalSpace X] (s : Set X) := s \ interior s
theorem rim_union {X : Type} [TopologicalSpace X] (s t : Set X) : rim (s ∪ t) ⊆ rim s ∪ rim t := by
  rintro x ⟨h|h,he⟩
  · exact Or.inl ⟨h,fun h => he (interior_mono subset_union_left h)⟩
  exact Or.inr ⟨h,fun h => he (interior_mono subset_union_right h)⟩
variable {α : Type} {V : α → Plane → Plane} {T : α → Set (Plane × Plane)}
theorem projected_edges (h : Presented T) (hv : ∀ a x, x ∈ T a → agrees x.2 (V a x.1)) :
    ∃ n, ∀ a, Classed (V a) (rim (Prod.fst '' T a)) n := by
  induction h with
  | empty =>
    refine ⟨0,fun _ => ?_⟩
    simpa [rim] using Classed.empty
  | basic h =>
    obtain ⟨D,p,f,K,h⟩ := h
    let u := Prod.fst ∘ f
    let w := Prod.snd ∘ f
    have hu : CompactData D u K :=
      ⟨h.compact,h.inside,h.eqn,h.margins,fun z hz => analyticAt_fst.comp (h.analytic z hz)⟩
    have he : EdgeData D u w K p V :=
      ⟨hu,fun z hz => analyticAt_snd.comp (h.analytic z hz),fun a x hx => hv a _ ⟨x,hx,rfl⟩⟩
    obtain ⟨n,hn⟩ := he.stratification
    refine ⟨n,fun a => ?_⟩
    rw [show Prod.fst '' output D p f a = output D p u a from image_image ..]
    exact hn a
  | union _ _ ih ih' =>
    obtain ⟨n,hn⟩ := ih (fun a x hx => hv a x (Or.inl hx))
    obtain ⟨m,hm⟩ := ih' (fun a x hx => hv a x (Or.inr hx))
    refine ⟨n+m,fun a => ?_⟩
    rw [image_union]
    exact ((hn a).union (hm a)).mono (rim_union ..)
namespace Edges
open Connector
variable {d : ℕ} {s : α → Set Plane}
public def lift (z : Plane × Data d) : Plane × Plane := (z.1,system z.2 z.1)
theorem analytic_lift (z : Plane × Data d) : AnalyticAt ℝ lift z :=
  analyticAt_fst.prod
    (((analytic_val _).comp ((analyticAt_fst.comp analyticAt_snd).prod analyticAt_fst)).prod
    ((analytic_val _).comp ((analyticAt_snd.comp analyticAt_snd).prod analyticAt_fst)))
theorem polynomial (hs : Presented s) (p : α → Data d) :
    ∃ n, ∀ a, Classed (system (p a)) (rim (s a)) n := by
  let b := fun a => (‖p a‖+1)⁻¹
  let q := fun a => b a • p a
  have hb (a) : 0 < b a := by unfold b; positivity
  have hn (a) : q a ∈ Metric.closedBall 0 1 := by
    rw [mem_closedBall_zero_iff]
    unfold q
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hb a)]
    exact (inv_mul_le_iff₀ (by positivity : 0 < ‖p a‖+1)).mpr (by linarith)
  have hq := Basic.parameter (isCompact_closedBall _ _) hn
  let T := fun a => lift '' (s a ×ˢ {q a})
  have ht : Presented T := (hs.prod (.basic hq)).map _ analytic_lift
  have hv (a) : ∀ x ∈ T a, agrees x.2 (system (p a) x.1) := by
    rintro _ ⟨⟨z,r⟩,⟨_,rfl⟩,rfl⟩
    exact ⟨b a,(hb a).ne',CutGraph.system_scale _ _ _⟩
  have he (a) : Prod.fst '' T a = s a := by
    ext z
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact hy.1
    intro hz
    exact ⟨_,⟨(z,q a),⟨hz,rfl⟩,rfl⟩,rfl⟩
  obtain ⟨n,hn⟩ := projected_edges (V := fun a => system (p a)) ht hv
  exact ⟨n,fun a => by rw [← he a]; exact hn a⟩
theorem polynomial_fields (hs : Presented s) (d : ℕ) :
    ∃ n, ∀ a (P Q : Poly), P.totalDegree ≤ d → Q.totalDegree ≤ d →
      Nonempty (Pieces (field P Q) (rim (s a)) n n) := by
  obtain ⟨n,hn⟩ := polynomial (hs.reparam (fun a : α × Data d => a.1)) Prod.snd
  refine ⟨n,fun a P Q hP hQ => ?_⟩
  obtain ⟨p,hp⟩ := polynomial_system hP hQ
  rw [← hp]
  exact (hn (a,p)).pieces
end Edges
end Hilbert16.Geometry
end
end -- module Hilbert16.Interior.ProjectedEdges
section -- module Hilbert16.Interior.Partition
noncomputable section
open Set Function Dulac
namespace Hilbert16.Geometry
variable {α : Type} {k d : ℕ} {K : Set Plane}
theorem presented_subdivision {s : Fin k × α → Set Plane} (hs : Projection.Presented s) (d : ℕ) :
    ∃ n, ∀ (a : α) (P Q : Poly), P.totalDegree ≤ d → Q.totalDegree ≤ d →
      (∀ i j, i ≠ j → Disjoint (interior (s (i,a))) (interior (s (j,a)))) →
      (∀ x ∈ K, (field P Q x).1 = 0 → x ∉ ⋃ i, interior (s (i,a))) →
      (∀ x ∈ K, field P Q x = 0 ∨ ∃ i, x ∈ s (i,a)) →
      ∃ D : Subdivision K (Fin k) n n (field P Q), D.cell = fun i => interior (s (i,a)) := by
  obtain ⟨n,hn⟩ := Edges.polynomial_fields hs d
  refine ⟨k*n,fun a P Q hp hq hd hv hc => ?_⟩
  let C := fun i => interior (s (i,a))
  let A := fun i => rim (s (i,a))
  let H (i : Fin k) : Pieces (field P Q) (A i) n n := Classical.choice (hn (i,a) P Q hp hq)
  have he : ∀ x ∈ K, x ∉ ⋃ i, C i → field P Q x = 0 ∨ x ∈ ⋃ i, A i := by
    intro x hx hy
    rcases hc x hx with h|⟨i,h⟩
    · exact Or.inl h
    exact Or.inr (mem_iUnion_of_mem i ⟨h,fun h' => hy (mem_iUnion_of_mem i h')⟩)
  exact ⟨(Pieces.collect H).subdivision C (fun _ => isOpen_interior) hd hv he,rfl⟩
end Hilbert16.Geometry
namespace Hilbert16.Interior
open Assembly
public def RegularField (d : ℕ) :=
  {p : Poly × Poly // p.1.totalDegree ≤ d ∧ p.2.totalDegree ≤ d ∧ p.1 ≠ 0}
public def RegularField.V {d : ℕ} (a : RegularField d) := field a.val.1 a.val.2
public structure Partition (d : ℕ) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  count : ℕ
  set : Fin count × RegularField d → Set Plane
  presented : Projection.Presented set
  disjoint : ∀ a i j, i ≠ j → Disjoint (interior (set (i,a))) (interior (set (j,a)))
  vertical : ∀ a x, x ∈ Metric.ball 0 1 → (a.V x).1 = 0 → x ∉ ⋃ i, interior (set (i,a))
  cover : ∀ a x, x ∈ Metric.ball 0 1 → a.V x = 0 ∨ ∃ i, x ∈ set (i,a)
  size : ℕ
  ordinary : Poly → Poly → P
  chart : Fin size → Terminal (Ambient d P)
  fits : ∀ a i x y, Surface.Runs a.V (interior (set (i,a))) x y →
    ∃ U, interior (set (i,a)) ⊆ U ∧ Fits chart (param d P ordinary a.val.1 a.val.2) a.V U x y
variable {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
public def Partition.atlas (p : Partition d P) : Atlas d P (Fin p.count) := by
  let h := Geometry.presented_subdivision (K := Metric.ball 0 1) p.presented d
  let n := h.choose
  have H (a : RegularField d) : ∃ D : Geometry.Subdivision (Metric.ball 0 1) (Fin p.count) n n a.V,
      D.cell = fun i => interior (p.set (i,a)) :=
    h.choose_spec a a.val.1 a.val.2 a.property.1 a.property.2.1
      (p.disjoint a) (p.vertical a) (p.cover a)
  let D := fun a => (H a).choose
  refine ⟨n,n,p.size,p.ordinary,p.chart,fun A B hA hB hn => D ⟨(A,B),hA,hB,hn⟩,?_⟩
  intro A B hA hB hn i x y hxy
  let a : RegularField d := ⟨(A,B),hA,hB,hn⟩
  have he : (D a).cell i = interior (p.set (i,a)) := congrFun (H a).choose_spec i
  rw [he] at hxy ⊢
  exact p.fits a i x y hxy
end Hilbert16.Interior
end
end -- module Hilbert16.Interior.Partition
section -- module Hilbert16.Interior.ScalarJet
namespace Hilbert16.Interior.Scalar
open Filter Set Function
open scoped Topology
noncomputable section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
public def jet (f : P × ℂ → ℂ) (j : ℕ) (w : P × ℂ) := iteratedDeriv j (fun z => f (w.1,z)) w.2
theorem jet_analytic (j : ℕ) {f : P × ℂ → ℂ} {w : P × ℂ} (h : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (jet f j) w := by
  induction j generalizing w with
  | zero =>
    have he : jet f 0 = f := by funext w; simp [jet]
    rwa [he]
  | succ j ih =>
    let H := fun z => fderiv ℂ (jet f j) z (0,1)
    have ha : AnalyticAt ℂ H w :=
      ((ContinuousLinearMap.apply ℂ ℂ ((0,1):P × ℂ)).analyticAt _).comp (ih h).fderiv
    apply ha.congr
    filter_upwards [h.eventually_analyticAt] with q hq
    have hd := (ih hq).differentiableAt.hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' _))
    unfold jet
    rw [iteratedDeriv_succ]
    exact hd.deriv.symm
public def size (m : ℕ) (f : P × ℂ → ℂ) (w : P × ℂ) := ∑ j ∈ Finset.range (m+1), ‖jet f j w‖
omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
theorem size_pos {m j : ℕ} {f : P × ℂ → ℂ} {w : P × ℂ} (hj : j ≤ m) (hn : jet f j w ≠ 0) :
    0 < size m f w :=
  Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),norm_pos_iff.mpr hn⟩
theorem size_continuous {m : ℕ} {f : P × ℂ → ℂ} {K : Set (P × ℂ)}
    (ha : AnalyticOnNhd ℂ f K) : ContinuousOn (size m f) K :=
  continuousOn_finsetSum _ fun j _ w hw => (jet_analytic j (ha w hw)).continuousAt.norm.continuousWithinAt
public abbrev Coeff (m : ℕ) := Fin (m+1) → ℂ
variable {m : ℕ}
public def poly (a : Coeff m) (z : ℂ) := ∑ i, a i*z^i.val
theorem analytic_poly (w : Coeff m × ℂ) : AnalyticAt ℂ (fun q => poly q.1 q.2) w := by
  unfold poly
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (analyticAt_pi_iff.mp analyticAt_fst i).mul (analyticAt_snd.fun_pow _)
theorem at_poly (a : Coeff m) (z : ℂ) : AnalyticAt ℂ (poly a) z :=
  (analytic_poly (a,z)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
theorem poly_deriv (a : Coeff m) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (poly a) z = ∑ i, a i*((i.val.descFactorial k:ℂ)*z^(i.val-k)) := by
  have ha (i : Fin (m+1)) : ContDiffAt ℂ k (fun z : ℂ => a i*z^i.val) z :=
    contDiffAt_const.mul (contDiffAt_id.pow _)
  unfold poly
  rw [iteratedDeriv_fun_sum (fun i _ => ha i)]
  simp [iteratedDeriv_const_mul_field]
theorem leading (a : Coeff m) (i : Fin (m+1)) (z : ℂ)
    (h : ∀ j, i < j → a j = 0) : iteratedDeriv i.val (poly a) z = a i*i.val.factorial := by
  rw [poly_deriv,Finset.sum_eq_single i]
  · simp [Nat.descFactorial_self]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hlt|hgt
    · simp [Nat.descFactorial_of_lt (show j.val < i.val from hlt)]
    simp [h j hgt]
  simp
theorem high {a : Coeff m} (h : a ≠ 0) (z : ℂ) : ∃ j ≤ m, iteratedDeriv j (poly a) z ≠ 0 := by
  have he : ∃ j, a j ≠ 0 := by
    by_contra! h'
    exact h (funext h')
  let s := Finset.univ.filter (fun j => a j ≠ 0)
  have hs : s.Nonempty := by simpa [s,Finset.nonempty_def] using he
  let j := s.max' hs
  have hj := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hg (i) (hi : j < i) : a i = 0 := by
    by_contra hn
    exact hi.not_ge (s.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  refine ⟨j.val,Nat.le_of_lt_succ j.isLt,?_⟩
  rw [leading a j z hg]
  exact mul_ne_zero hj (by exact_mod_cast Nat.factorial_ne_zero j.val)
end
end Hilbert16.Interior.Scalar
end -- module Hilbert16.Interior.ScalarJet
section -- module Hilbert16.Interior.JetBound
namespace Hilbert16.Interior.Scalar
open Set Filter
open scoped Topology
noncomputable section
variable {m q : ℕ}
public abbrev Params (m q : ℕ) := Coeff m × Coeff q
public def num (w : Params m q × ℂ) := poly w.1.1 w.2
public def den (w : Params m q × ℂ) := poly w.1.2 w.2
public def rat (w : Params m q × ℂ) := num w/den w
theorem analytic_num (w : Params m q × ℂ) : AnalyticAt ℂ num w :=
  (analytic_poly _).comp ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)
theorem analytic_den (w : Params m q × ℂ) : AnalyticAt ℂ den w :=
  (analytic_poly _).comp ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
theorem analytic_rat {w : Params m q × ℂ} (h : den w ≠ 0) : AnalyticAt ℂ rat w :=
  (analytic_num w).div (analytic_den w) h
theorem rational_jet {a : Coeff m} {b : Coeff q} {z : ℂ} (h : a ≠ 0) (hn : poly b z ≠ 0) :
    0 < size m rat ((a,b),z) := by
  obtain ⟨j,hj,hk⟩ := high h z
  have he : ∃ i ≤ m, jet rat i ((a,b),z) ≠ 0 := by
    by_contra! h₀
    let f := fun u => poly a u/poly b u
    have hf : AnalyticAt ℂ f z := (at_poly _ _).div (at_poly _ _) hn
    have hm : poly a =ᶠ[𝓝 z] f * poly b := by
      filter_upwards [(at_poly b z).continuousAt.eventually_ne hn] with u hu
      exact (div_mul_cancel₀ _ hu).symm
    apply hk
    rw [hm.iteratedDeriv_eq j,iteratedDeriv_mul hf.contDiffAt (at_poly b z).contDiffAt]
    refine Finset.sum_eq_zero fun i hi => ?_
    have h' : iteratedDeriv i f z = 0 := h₀ i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj)
    simp [h']
  obtain ⟨i,hi,he⟩ := he
  exact size_pos hi he
theorem scaling (u : ℂ) (a : Coeff m) (b : Coeff q) (z : ℂ) :
    rat ((u • a,b),z) = u*rat ((a,b),z) := by
  simp [rat,num,den,poly,mul_assoc,← Finset.mul_sum,mul_div_assoc]
theorem size_scaling (u : ℂ) (a : Coeff m) (b : Coeff q) (z : ℂ) :
    size m rat ((u • a,b),z) = ‖u‖*size m rat ((a,b),z) := by
  unfold size
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [jet,scaling,iteratedDeriv_const_mul_field,norm_mul]
public def compactSet (m q : ℕ) (K : Set ℂ) (D δ : ℝ) : Set (Params m q × ℂ) :=
  ((Metric.sphere 0 1 ×ˢ Metric.closedBall 0 D) ×ˢ K) ∩ {w | δ ≤ ‖den w‖}
theorem compact {K : Set ℂ} (h : IsCompact K) (D δ : ℝ) : IsCompact (compactSet m q K D δ) :=
  (((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).prod h).inter_right
    (isClosed_le continuous_const (continuous_iff_continuousAt.mpr fun x => (analytic_den x).continuousAt.norm))
theorem normalized (m q : ℕ) {K : Set ℂ} (h : IsCompact K) (D : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ w ∈ compactSet m q K D δ, ‖rat w‖ ≤ C ∧ c ≤ size m rat w := by
  let S := compactSet m q K D δ
  have hc : IsCompact S := compact h D δ
  have hn (w) (hw : w ∈ S) : den w ≠ 0 := norm_pos_iff.mp (hδ.trans_le hw.2)
  have ha : AnalyticOnNhd ℂ rat S := fun w hw => analytic_rat (hn w hw)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn ha.continuousOn
  by_cases hs : S.Nonempty
  · obtain ⟨w,hw,hm⟩ := hc.exists_isMinOn hs (size_continuous (m := m) ha)
    have hi : ‖w.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp hw.1.1.1
    have h₀ := rational_jet (a := w.1.1) (b := w.1.2) (z := w.2)
      (norm_pos_iff.mp (hi.symm ▸ zero_lt_one)) (hn w hw)
    exact ⟨_,h₀,max C 1,zero_lt_one.trans_le (le_max_right ..),
      fun v hv => ⟨(hC _ hv).trans (le_max_left ..),hm hv⟩⟩
  exact ⟨1,zero_lt_one,1,zero_lt_one,fun w hw => (hs ⟨w,hw⟩).elim⟩
theorem jet_bounds (m q : ℕ) {K : Set ℂ} (h : IsCompact K) (D : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ (a : Coeff m) (b : Coeff q) (z : ℂ), z ∈ K → ‖b‖ ≤ D →
      δ ≤ ‖poly b z‖ → ‖rat ((a,b),z)‖ ≤ C*‖a‖ ∧ c*‖a‖ ≤ size m rat ((a,b),z) := by
  obtain ⟨c,hc,C,hC,hb⟩ := normalized m q h D hδ
  refine ⟨c,hc,C,hC,fun a b z hz hd he => ?_⟩
  by_cases ha : a = 0
  · subst a
    simp [rat,num,poly]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  let u : ℂ := ‖a‖
  have hp : ‖u‖ = ‖a‖ := by simp [u]
  have hu : u ≠ 0 := norm_pos_iff.mp (hp.symm ▸ norm_pos_iff.mpr ha)
  let p := u⁻¹ • a
  have hp' : ‖p‖ = 1 := by simp [p,norm_smul,hp,ha]
  obtain ⟨h₁,h₂⟩ := hb ((p,b),z)
    ⟨⟨⟨mem_sphere_zero_iff_norm.mpr hp',mem_closedBall_zero_iff.mpr hd⟩,hz⟩,he⟩
  have hi : u • p = a := by simp [p,smul_smul,hu]
  rw [← hp,← hi,scaling,norm_mul,size_scaling]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h₁ (norm_nonneg u)],
    by linarith [mul_le_mul_of_nonneg_left h₂ (norm_nonneg u)]⟩
end
end Hilbert16.Interior.Scalar
end -- module Hilbert16.Interior.JetBound
section -- module Hilbert16.Interior.Depressed
noncomputable section
open Set
namespace Hilbert16.Interior.Scalar
variable {m : ℕ}
public def depressed (z : Coeff m × ℂ) : ℂ := z.2^(m+2) + poly z.1 z.2
theorem analytic_depressed (z : Coeff m × ℂ) : AnalyticAt ℂ depressed z :=
  (analyticAt_snd.fun_pow _).add (analytic_poly _)
theorem past_degree (a : Coeff m) {j : ℕ} (h : m < j) (z : ℂ) : iteratedDeriv j (poly a) z = 0 := by
  rw [poly_deriv]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [Nat.descFactorial_of_lt (show i.val < j by omega)]
theorem depressed_jet (a : Coeff m) (j : ℕ) (z : ℂ) :
    jet depressed j (a,z) = ((m+2).descFactorial j:ℂ)*z^(m+2-j) + iteratedDeriv j (poly a) z := by
  change iteratedDeriv j (fun t : ℂ => t ^ (m+2) + poly a t) z = _
  have h : ContDiffAt ℂ j (fun t : ℂ => t ^ (m+2)) z := contDiffAt_id.pow _
  rw [iteratedDeriv_fun_add h (at_poly a z).contDiffAt]
  simp
theorem depressed_top (a : Coeff m) (z : ℂ) :
    jet depressed (m+2) (a,z) = ((m+2).factorial:ℂ) := by
  rw [depressed_jet,past_degree _ (by omega)]
  rw [Nat.descFactorial_self]
  simp
theorem depressed_lower {a : Coeff m} (h : a ≠ 0) (z : ℂ) : 0 < size (m+1) depressed (a,z) := by
  by_cases hz : z = 0
  · obtain ⟨j,hj,h⟩ := high h z
    apply size_pos (j := j) (by omega)
    rw [depressed_jet,show z^(m+2-j) = 0 from hz.symm ▸ zero_pow (by omega),mul_zero,zero_add]
    exact h
  apply size_pos le_rfl
  rw [depressed_jet,past_degree _ (by omega),add_zero]
  refine mul_ne_zero ?_ (pow_ne_zero _ hz)
  have hp : 0 < (m+2).descFactorial (m+1) := Nat.descFactorial_pos.mpr (by omega)
  exact_mod_cast hp.ne'
theorem depressed_bounds {K : Set (Coeff m)} (hk : IsCompact K) (hn : (0 : Coeff m) ∉ K)
    {D : Set ℂ} (hd : IsCompact D) :
    ∃ c > 0, ∃ C > 0, ∀ a ∈ K, ∀ z ∈ D,
      c ≤ size (m+1) depressed (a,z) ∧ size (m+2) depressed (a,z) ≤ C := by
  let S := K ×ˢ D
  have hs : IsCompact S := hk.prod hd
  have hf : AnalyticOnNhd ℂ depressed S := fun z _ => analytic_depressed z
  obtain ⟨C,hC⟩ := hs.bddAbove_image (size_continuous (m := m+2) hf)
  by_cases hne : S.Nonempty
  · obtain ⟨w,hw,he⟩ := hs.exists_isMinOn hne (size_continuous (m := m+1) hf)
    have h₀ : 0 < size (m+1) depressed w := depressed_lower (fun h => hn (h ▸ hw.1)) w.2
    refine ⟨_,h₀,max C 1,zero_lt_one.trans_le (le_max_right ..),fun a ha z hz => ?_⟩
    have hw : (a,z) ∈ S := ⟨ha,hz⟩
    exact ⟨he hw,(hC (mem_image_of_mem _ hw)).trans (le_max_left ..)⟩
  exact ⟨1,zero_lt_one,1,zero_lt_one,fun a ha z hz => (hne ⟨(a,z),ha,hz⟩).elim⟩
end Hilbert16.Interior.Scalar
end
end -- module Hilbert16.Interior.Depressed
section -- module Hilbert16.Interior.JetMass
noncomputable section
open Set Metric
namespace Hilbert16.Interior.Scalar
public def mass (m : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℝ := ∑ j ∈ Finset.range (m+1), ‖iteratedDeriv j f z‖
variable {m : ℕ} {f g : ℂ → ℂ} {z : ℂ}
theorem entry {n : ℕ} (h : n ≤ m) : ‖iteratedDeriv n f z‖ ≤ mass m f z :=
  Finset.single_le_sum (fun j _ => norm_nonneg (iteratedDeriv j f z)) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
theorem mass_mono {n : ℕ} (h : n ≤ m) : mass n f z ≤ mass m f z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => norm_nonneg _)
theorem mass_add (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    mass m (f+g) z ≤ mass m f z + mass m g z := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [iteratedDeriv_add hf.contDiffAt hg.contDiffAt]
  exact norm_add_le ..
theorem mass_sub (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    mass m (f-g) z ≤ mass m f z + mass m g z := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt]
  exact norm_sub_le ..
theorem mass_mul (v : ℂ) (f : ℂ → ℂ) (m : ℕ) (z : ℂ) :
    mass m (fun t => v*f t) z = ‖v‖ * mass m f z := by
  simp only [mass,iteratedDeriv_const_mul_field,norm_mul,Finset.mul_sum]
theorem mass_id (m : ℕ) (z : ℂ) : mass (m+1) id z = ‖z‖+1 := by
  induction m with
  | zero => simp [mass,Finset.sum_range_succ]
  | succ m ih =>
    unfold mass
    rw [Finset.sum_range_succ]
    change mass (m+1) id z + _ = _
    rw [ih,iteratedDeriv_id]
    simp
public def cauchy (m : ℕ) (r : ℝ) := ∑ j ∈ Finset.range (m+1), (j.factorial:ℝ)/r^j
theorem cauchy_pos (m : ℕ) {r : ℝ} (hr : 0 < r) : 0 < cauchy m r :=
  Finset.sum_pos (by intros; positivity) ⟨0,by simp⟩
theorem mass_cauchy {r M : ℝ} (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall z r))
    (h : ∀ y ∈ sphere z r, ‖f y‖ ≤ M) : mass m f z ≤ cauchy m r * M := by
  have hs : DiffContOnCl ℂ f (ball z r) :=
    ⟨hf.differentiableOn.mono ball_subset_closedBall,hf.continuousOn.mono closure_ball_subset_closedBall⟩
  unfold mass cauchy
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [div_mul_eq_mul_div]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hs h
theorem small_mass (m : ℕ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (f : ℂ → ℂ) (z : ℂ), AnalyticOnNhd ℂ f (closedBall z r) →
      (∀ y ∈ sphere z r, ‖f y‖ ≤ ε) → mass m f z ≤ δ := by
  have hc := cauchy_pos m hr
  refine ⟨δ/cauchy m r,div_pos hδ hc,fun f z hf h => ?_⟩
  simpa only [mul_div_cancel₀ _ hc.ne'] using mass_cauchy (m := m) hr hf h
end Hilbert16.Interior.Scalar
end
end -- module Hilbert16.Interior.JetMass
section -- module Hilbert16.Interior.JetOrder
noncomputable section
open Set Metric
namespace Hilbert16.Interior.Scalar
variable {m : ℕ}
public def state (a : Coeff m) (t : ℂ) := depressed (a,t)
public def linear (η t : ℂ) := η*t
public def reduced (a : Coeff m) (f : ℂ → ℂ) (η : ℂ) := state a + f - linear η
theorem analytic_state (a : Coeff m) (t : ℂ) : AnalyticAt ℂ (state a) t :=
  (analytic_depressed _).comp (analyticAt_const.prod analyticAt_id)
theorem analytic_linear (η t : ℂ) : AnalyticAt ℂ (linear η) t := analyticAt_const.mul analyticAt_id
theorem mass_linear (η z : ℂ) (m : ℕ) : mass (m+1) (linear η) z = ‖η‖*(‖z‖+1) := by
  change mass (m+1) (fun t => η*id t) z = _
  rw [mass_mul,mass_id]
variable {a : Coeff m} {z η : ℂ} {f : ℂ → ℂ}
theorem analytic_reduced (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (reduced a f η) z :=
  ((analytic_state _ _).add hf).sub (analytic_linear _ _)
theorem reduced_lower (hf : AnalyticAt ℂ f z) :
    mass (m+1) (state a) z ≤ mass (m+1) (reduced a f η) z + ‖η‖*(‖z‖+1) + mass (m+1) f z := by
  have hg := analytic_reduced (a := a) (η := η) hf
  have ha := mass_add (m := m+1) hg (analytic_linear η z)
  have hb := mass_sub (m := m+1) (hg.add (analytic_linear η z)) hf
  rw [show reduced a f η + linear η - f = state a by unfold reduced; abel] at hb
  rw [mass_linear] at ha
  linarith
theorem reduced_jet (hf : AnalyticAt ℂ f z) (j : ℕ) :
    iteratedDeriv j (reduced a f η) z = iteratedDeriv j (state a) z + iteratedDeriv j f z -
      η * iteratedDeriv j id z := by
  have hs := analytic_state a z
  unfold reduced
  rw [iteratedDeriv_sub (hs.add hf).contDiffAt (analytic_linear _ _).contDiffAt,
    iteratedDeriv_add hs.contDiffAt hf.contDiffAt]
  change _ + _ - iteratedDeriv j (fun t => η * id t) z = _
  rw [iteratedDeriv_const_mul_field]
theorem reduced_large (hf : AnalyticAt ℂ f z) :
    ‖η‖ ≤ ‖iteratedDeriv 1 (reduced a f η) z‖ + mass (m+2) (state a) z + mass (m+2) f z := by
  have he := reduced_jet (a := a) (η := η) hf 1
  simp only [iteratedDeriv_id,one_ne_zero,↓reduceIte,mul_one] at he
  let s := iteratedDeriv 1 (state a) z
  let t := iteratedDeriv 1 f z
  let g := iteratedDeriv 1 (reduced a f η) z
  have hh : η = s+t-g := by dsimp [s,t,g]; rw [he]; ring
  have hs := entry (f := state a) (z := z) (show 1 ≤ m+2 by omega)
  have ht := entry (f := f) (z := z) (show 1 ≤ m+2 by omega)
  calc
    ‖η‖ = ‖s+t-g‖ := congrArg norm hh
    _ ≤ ‖s‖+‖t‖+‖g‖ := (norm_sub_le ..).trans (by linarith [norm_add_le s t])
    _ ≤ _ := by dsimp [s,t,g]; linarith
theorem reduced_top (hf : AnalyticAt ℂ f z) :
    1 ≤ ‖iteratedDeriv (m+2) (reduced a f η) z‖ + mass (m+2) f z := by
  have he := reduced_jet (a := a) (η := η) hf (m+2)
  rw [iteratedDeriv_id,if_neg (by omega),if_neg (by omega),mul_zero,sub_zero,
    show iteratedDeriv (m+2) (state a) z = ((m+2).factorial:ℂ) from depressed_top a z] at he
  have hs : (1:ℝ) ≤ ((m+2).factorial:ℕ) := by exact_mod_cast Nat.factorial_pos (m+2)
  have hb := norm_sub_le (iteratedDeriv (m+2) (reduced a f η) z) (iteratedDeriv (m+2) f z)
  rw [show iteratedDeriv (m+2) (reduced a f η) z - iteratedDeriv (m+2) f z = _ from
    sub_eq_iff_eq_add.mpr he,Complex.norm_natCast] at hb
  linarith [entry (f := f) (z := z) (le_refl (m+2))]
theorem reduced_upper (hf : AnalyticAt ℂ f z) :
    mass (m+2) (reduced a f η) z ≤ mass (m+2) (state a) z + mass (m+2) f z + ‖η‖*(‖z‖+1) := by
  have h := analytic_state a z
  have hs := mass_add (m := m+2) h hf
  have hb := mass_sub (m := m+2) (h.add hf) (analytic_linear η z)
  rw [mass_linear] at hb
  unfold reduced
  linarith
end Hilbert16.Interior.Scalar
end
end -- module Hilbert16.Interior.JetOrder
section -- module Hilbert16.Interior.JetThresholds
noncomputable section
open Set Metric
namespace Hilbert16.Interior.Scalar
variable {m : ℕ}
/-- The field before division by the nonzero inner scale. -/
public def child (a : Coeff m) (f : ℂ → ℂ) (L γ : ℂ) (t : ℂ) :=
  L*(state a t + f t) - γ*t
theorem child_eq {L : ℂ} (hL : L ≠ 0) (γ : ℂ) (a : Coeff m) (f : ℂ → ℂ) :
    child a f L γ = fun t => L*reduced a f (γ/L) t := by
  funext t
  change L*_ - γ*t = L*(_ - γ/L*t)
  rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ hL]
  rfl
public structure Regimes (m : ℕ) (A B c C : ℝ) (a : Coeff m) (f : ℂ → ℂ) (z L γ : ℂ) : Prop where
  small : ‖γ/L‖ < A → c*‖L‖ ≤ mass (m+1) (child a f L γ) z
  large : B < ‖γ/L‖ → ‖γ‖/2 ≤ ‖iteratedDeriv 1 (child a f L γ) z‖
  middle : A ≤ ‖γ/L‖ → ‖γ/L‖ ≤ B →
    γ ≠ 0 ∧ ‖L‖ ≤ ‖γ‖/A ∧ ‖L‖/2 ≤ ‖iteratedDeriv (m+2) (child a f L γ) z‖ ∧
      mass (m+2) (child a f L γ) z ≤ C*‖γ‖
theorem estimates {A B c C H : ℝ} (hA : 0 < A) (hB : 2*(C+1) ≤ B) (hc : A*(H+1) ≤ c/4)
    (_hC : 0 ≤ C) {a : Coeff m} {z L γ : ℂ} (hL : L ≠ 0) (hz : ‖z‖ ≤ H)
    (hl : c ≤ mass (m+1) (state a) z) (hu : mass (m+2) (state a) z ≤ C)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z) (h₁ : mass (m+2) f z ≤ c/4) (h₂ : mass (m+2) f z ≤ 1/2) :
    Regimes m A B (c/2) ((C+1+B*(H+1))/A) a f z L γ := by
  let η := γ/L
  have hp : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hr : ‖L‖*‖η‖ = ‖γ‖ := by simp only [η,norm_div,mul_div_cancel₀ _ hp.ne']
  have hmul {u : ℝ} (h : ‖η‖ ≤ u) : ‖η‖*(‖z‖+1) ≤ u*(H+1) :=
    mul_le_mul h (by linarith) (by positivity) ((norm_nonneg _).trans h)
  have hm (j) : mass j (child a f L γ) z = ‖L‖ * mass j (reduced a f η) z := by
    rw [child_eq hL,mass_mul]
  have hj (j) : ‖iteratedDeriv j (child a f L γ) z‖ = ‖L‖ * ‖iteratedDeriv j (reduced a f η) z‖ := by
    rw [child_eq hL,iteratedDeriv_const_mul_field,norm_mul]
  constructor
  · intro h
    have ht : c/2 ≤ mass (m+1) (reduced a f η) z := by
      have hm := mass_mono (f := f) (z := z) (show m+1 ≤ m+2 by omega)
      linarith [reduced_lower (a := a) (η := η) hf,hmul h.le]
    rw [hm,mul_comm (c/2)]
    exact mul_le_mul_of_nonneg_left ht hp.le
  · intro h
    change B < ‖η‖ at h
    have ht : ‖η‖/2 ≤ ‖iteratedDeriv 1 (reduced a f η) z‖ := by
      linarith [reduced_large (a := a) (η := η) hf]
    rw [hj,← hr,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ht hp.le
  intro h h'
  have hn : γ ≠ 0 := by intro he; simp [he] at h; linarith
  have hl' : ‖L‖ ≤ ‖γ‖/A := (le_div_iff₀ hA).mpr ((mul_le_mul_of_nonneg_left h hp.le).trans_eq hr)
  have ht : 1/2 ≤ ‖iteratedDeriv (m+2) (reduced a f η) z‖ := by
    linarith [reduced_top (a := a) (η := η) hf]
  have hb : mass (m+2) (reduced a f η) z ≤ C+1+B*(H+1) := by
    linarith [reduced_upper (a := a) (η := η) hf,hmul h']
  refine ⟨hn,hl',?_,?_⟩
  · rw [hj]
    linarith [mul_le_mul_of_nonneg_left ht hp.le]
  rw [hm]
  calc
    _ ≤ (‖γ‖/A)*(C+1+B*(H+1)) := mul_le_mul hl' hb
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := by ring
theorem thresholds {K : Set (Coeff m)} (hk : IsCompact K) (hn : (0 : Coeff m) ∉ K)
    {H r : ℝ} (hH : 0 ≤ H) (hr : 0 < r) :
    ∃ A > 0, ∃ B > A, ∃ c > 0, ∃ C > 0, ∃ ε > 0, ∀ a ∈ K, ∀ z : ℂ, ‖z‖ ≤ H →
      ∀ (f : ℂ → ℂ), AnalyticOnNhd ℂ f (closedBall z r) → (∀ t ∈ sphere z r, ‖f t‖ ≤ ε) →
      ∀ L γ : ℂ, L ≠ 0 → Regimes m A B c C a f z L γ := by
  obtain ⟨c,hc,C,hC,h⟩ := depressed_bounds hk hn (isCompact_closedBall (0:ℂ) H)
  let A := c/4/(H+1)
  let B := A + 2*(C+1)
  have hA : 0 < A := by unfold A; positivity
  have hB : A < B := by unfold B; linarith
  have hp : 0 < B := hA.trans hB
  have hb : 2*(C+1) ≤ B := by unfold B; linarith
  have ha : A*(H+1) ≤ c/4 := (div_mul_cancel₀ _ (by positivity : H+1 ≠ 0)).le
  obtain ⟨ε,hε,he⟩ := small_mass (m+2) hr (by positivity : 0 < min (c/4) (1/2))
  refine ⟨A,hA,B,hB,c/2,by positivity,(C+1+B*(H+1))/A,by positivity,ε,hε,?_⟩
  intro a ha' z hz f hf h₀ L γ hL
  obtain ⟨hl,hu⟩ := h a ha' z (mem_closedBall_zero_iff.mpr hz)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (he f z hf h₀)
  exact estimates hA hb ha hC.le hL hz hl hu (hf z (mem_closedBall_self hr.le)) h₁ h₂
end Hilbert16.Interior.Scalar
end
end -- module Hilbert16.Interior.JetThresholds
section -- module Hilbert16.Interior.JetRetention
noncomputable section
open Set Metric Filter
open scoped Topology
namespace Hilbert16.Interior.Scalar
public def coeff (i : ℕ) (f : ℂ → ℂ) (z : ℂ) := iteratedDeriv i f z / i.factorial
theorem coeff_cauchy {r M : ℝ} (hr : 0 < r) {z : ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall z r)) (h : ∀ y ∈ sphere z r, ‖f y‖ ≤ M) (i : ℕ) :
    ‖coeff i f z‖ ≤ M/r^i := by
  have hs : DiffContOnCl ℂ f (ball z r) :=
    ⟨hf.differentiableOn.mono ball_subset_closedBall,hf.continuousOn.mono closure_ball_subset_closedBall⟩
  have ht := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hr hs h
  rw [coeff,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : (0:ℝ) < i.factorial)]
  simpa only [mul_div_assoc,mul_comm (M/r^i)] using ht
public def inner (i : ℕ) (h : ℂ) (f : ℂ → ℂ) (z s : ℂ) := h*coeff i f z*s^(i-1)
theorem retention_cutoff (i : ℕ) (hi : 2 ≤ i) (G : Finset ℂ) {B r K M : ℝ}
    (hB : 0 < B) (hr : 0 < r) (hM : 0 ≤ M) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ γ ∈ G, ∀ (h : ℂ) (f : ℂ → ℂ) (z s : ℂ),
      ‖h‖ ≤ 2 → ‖s‖ ≤ K*δ → AnalyticOnNhd ℂ f (closedBall z r) → (∀ y ∈ sphere z r, ‖f y‖ ≤ M) →
      inner i h f z s ≠ 0 → γ = 0 ∨ B < ‖γ / inner i h f z s‖ := by
  let g := fun δ => B*(2*(M/r^i)*(K*δ)^(i-1))
  have hg : ContinuousAt g 0 := by unfold g; fun_prop
  have h₀ : g 0 = 0 := by simp [g,zero_pow (by omega : i-1 ≠ 0)]
  apply (eventually_all_finset G).mpr
  intro γ _
  by_cases hn : γ = 0
  · exact Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ => Or.inl hn
  have hp : g 0 < ‖γ‖ := h₀.symm ▸ norm_pos_iff.mpr hn
  filter_upwards [hg.eventually_lt continuousAt_const hp] with δ hd h f z s hh hs hf hu hl
  right
  rw [norm_div,lt_div_iff₀ (norm_pos_iff.mpr hl)]
  refine lt_of_le_of_lt ?_ hd
  have hb := coeff_cauchy hr hf hu i
  simp only [inner,norm_mul,norm_pow,g]
  gcongr
theorem finite_tree {α : Type} (edge : α → α → Prop) (order : α → ℕ) (canRetain : α → Bool)
    (hf : ∀ a, {x | edge a x}.Finite)
    (h : ∀ a b, edge a b → order b < order a ∨
      (order b = order a ∧ canRetain a = true ∧ canRetain b = false)) (a : α) :
    {x | Relation.ReflTransGen edge a x}.Finite := by
  let N := fun b => 2 * order b + if canRetain b then 1 else 0
  have hd (a b) (he : edge a b) : N b < N a := by
    rcases h a b he with h|⟨h,ha,hb⟩
    · unfold N
      split_ifs <;> omega
    simp [N,h,ha,hb]
  have H (n : ℕ) : ∀ a, N a < n → {x | Relation.ReflTransGen edge a x}.Finite := by
    induction n with
    | zero => exact fun _ hn => (Nat.not_lt_zero _ hn).elim
    | succ n ih =>
      intro a hn
      let s := {x | edge a x}
      let t := fun b => {x | Relation.ReflTransGen edge b x}
      have ht (b) (hb : b ∈ s) : (t b).Finite := ih _ ((hd _ _ hb).trans_le (Nat.lt_succ_iff.mp hn))
      refine ((finite_singleton a).union ((hf a).biUnion ht)).subset ?_
      intro x hx
      rcases Relation.ReflTransGen.cases_head hx with he|⟨b,hb,hx⟩
      · exact Or.inl he.symm
      exact Or.inr (mem_iUnion₂.mpr ⟨b,hb,hx⟩)
  exact H _ _ (Nat.lt_succ_self _)
end Hilbert16.Interior.Scalar
end
end -- module Hilbert16.Interior.JetRetention
section -- module Hilbert16.Interior.RootMargin
noncomputable section
open Set Metric
namespace Hilbert16.Interior.Scalar
variable {m : ℕ}
public def algebraic (a : Coeff m) : Polynomial ℂ := ∑ i, Polynomial.C (a i) * Polynomial.X^i.val
theorem algebraic_eval (a : Coeff m) (z : ℂ) : (algebraic a).eval z = poly a z := by
  simp [algebraic,Polynomial.eval_finsetSum,poly]
theorem algebraic_deriv (a : Coeff m) (z : ℂ) : (algebraic a).derivative.eval z = deriv (poly a) z := by
  have hd := (algebraic a).hasDerivAt z
  simp_rw [algebraic_eval] at hd
  exact hd.deriv.symm
theorem algebraic_degree (a : Coeff m) : (algebraic a).natDegree ≤ m := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_C_mul_X_pow_le ..).trans (Nat.le_of_lt_succ i.isLt)
theorem coeff_poly (a : Coeff m) (i : Fin (m+1)) : coeff i.val (poly a) 0 = a i := by
  rw [coeff,poly_deriv,Finset.sum_eq_single i]
  · simp [Nat.descFactorial_self,Nat.factorial_ne_zero]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · simp [Nat.descFactorial_of_lt (show j.val < i.val from h)]
    simp [zero_pow (show j.val-i.val ≠ 0 by omega)]
  simp
theorem prod_ratio (T : Multiset ℂ) {x y : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ T, ‖y-z‖ ≤ C*‖x-z‖) :
    ‖(T.map (y - ·)).prod‖ ≤ C^T.card * ‖(T.map (x - ·)).prod‖ := by
  induction T using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    have h₁ := h z (Multiset.mem_cons_self ..)
    have h₂ := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ,norm_mul]
    calc
      _ ≤ (C*‖x-z‖)*(C^s.card * ‖(s.map (x - ·)).prod‖) :=
        mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
      _ = _ := by ring
theorem poly_ratio (q : Polynomial ℂ) {x y : ℂ} {C : ℝ} (hC : 1 ≤ C) (hq : q.natDegree ≤ m)
    (h : ∀ z, q.eval z = 0 → ‖y-z‖ ≤ C*‖x-z‖) :
    ‖q.eval y‖ ≤ C^m * ‖q.eval x‖ := by
  by_cases he : q = 0
  · simp [he]
  have hp := prod_ratio q.roots (zero_le_one.trans hC)
    (fun z hz => h z ((Polynomial.mem_roots he).mp hz))
  have hc : C^q.roots.card ≤ C^m := pow_le_pow_right₀ hC ((Polynomial.card_roots' q).trans hq)
  rw [(IsAlgClosed.splits q).eval_eq_prod_roots y,(IsAlgClosed.splits q).eval_eq_prod_roots x,
    norm_mul,norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))) (norm_nonneg _)
theorem root_margin {H δ : ℝ} (hH : 1 ≤ H) (hδ : 0 < δ) {a : Coeff m} {x : ℂ}
    (hx : ‖x‖ ≤ H) (h₀ : poly a x = 0)
    (hs : ∀ z, deriv (poly a) z = 0 → δ ≤ ‖x-z‖) :
    ‖a‖ ≤ 2*H*(1+2*H/δ)^m * ‖deriv (poly a) x‖ := by
  let C := 1+2*H/δ
  let D := C^m * ‖deriv (poly a) x‖
  have hp : 0 ≤ H := zero_le_one.trans hH
  have hc : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hd : 0 ≤ D := by unfold D; positivity
  have hb (y : ℂ) (hy : y ∈ closedBall 0 H) : ‖y-x‖ ≤ 2*H :=
    (norm_sub_le ..).trans (by linarith [mem_closedBall_zero_iff.mp hy])
  have ht (y : ℂ) (hy : y ∈ closedBall 0 H) : ‖deriv (poly a) y‖ ≤ D := by
    unfold D
    simp_rw [← algebraic_deriv]
    apply poly_ratio _ hc ((Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le ..).trans (algebraic_degree a)))
    intro z hz
    rw [algebraic_deriv] at hz
    have hm : 2*H ≤ (2*H/δ)*‖x-z‖ := by
      calc
        _ = (2*H/δ)*δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hs _ hz) (by positivity)
    have hh := dist_triangle y x z
    simp only [dist_eq_norm] at hh
    unfold C
    linarith [hb y hy]
  have hu (y) (hy : y ∈ sphere (0:ℂ) 1) : ‖poly a y‖ ≤ D*(2*H) := by
    have hy : y ∈ closedBall 0 H := mem_closedBall_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hy).le.trans hH)
    have h := (convex_closedBall (0:ℂ) H).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (at_poly a t).differentiableAt) ht (mem_closedBall_zero_iff.mpr hx) hy
    rw [h₀,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hb y hy) hd)
  have h₁ : ‖a‖ ≤ D*(2*H) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    simpa only [coeff_poly,one_pow,div_one] using coeff_cauchy zero_lt_one (fun t _ => at_poly a t) hu i.val
  calc
    _ ≤ D*(2*H) := h₁
    _ = _ := by unfold D C; ring
end Hilbert16.Interior.Scalar
end
end -- module Hilbert16.Interior.RootMargin
section -- module Hilbert16.Interior.RootPatches
noncomputable section
open Filter Set Function Metric
open scoped Topology
namespace Hilbert16.Interior.Scalar
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {f : P × ℂ → ℂ} {δ : ℝ}
public structure RootPatch (f : P × ℂ → ℂ) (δ : ℝ) where
  center : P × ℂ
  radius : ℝ
  positive : 0 < radius
  root : P → ℂ
  analytic : AnalyticOnNhd ℂ root (closedBall center.1 radius)
  cert : ∀ p ∈ closedBall center.1 radius, f (p,root p) = 0 ∧ δ ≤ ‖jet f 1 (p,root p)‖
  formula : AnalyticOnNhd ℂ f (closedBall center radius)
  graph : ∀ z ∈ closedBall center radius, f z = 0 ↔ root z.1 = z.2
public def RootPatch.inside (R : RootPatch f δ) := ball R.center (R.radius/2)
theorem local_patch {p : P} {x : ℂ} (ha : AnalyticAt ℂ f (p,x)) (hz : f (p,x) = 0)
    (hd : 0 < δ) (hδ : δ < ‖jet f 1 (p,x)‖) : ∃ R : RootPatch f δ, (p,x) ∈ R.inside := by
  have := FiniteDimensional.complete ℂ P
  have hn : deriv (fun y => f (p,y)) x ≠ 0 := by
    simpa only [jet,iteratedDeriv_one] using norm_pos_iff.mp (hd.trans hδ)
  have hi : ((fderiv ℂ f (p,x)).comp (ContinuousLinearMap.inr ℂ P ℂ)).IsInvertible := by
    have h := (ha.differentiableAt.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)).fderiv
    rw [← h]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hn),by
      ext
      change (1:ℂ) * deriv (fun y => f (p,y)) x = _
      rw [one_mul]
      rfl⟩
  have hc : ContDiffAt ℂ ⊤ f (p,x) := ha.contDiffAt
  let g := hc.implicitFunction top_ne_bot hi
  have hg : AnalyticAt ℂ g p := (hc.contDiffAt_implicitFunction top_ne_bot hi).analyticAt
  have he : g p = x := hc.implicitFunction_apply_self top_ne_bot hi
  have h₀ : ∀ᶠ u in 𝓝 p, f (u,g u) = 0 := by
    simpa only [hz] using hc.eventually_apply_implicitFunction top_ne_bot hi
  have h₁ : ∀ᶠ u in 𝓝 p, δ < ‖jet f 1 (u,g u)‖ := by
    have ht : Tendsto (fun u => (u,g u)) (𝓝 p) (𝓝 (p,x)) := by
      rw [← he]
      exact continuousAt_id.prodMk hg.continuousAt
    exact ht.eventually (continuousAt_const.eventually_lt (jet_analytic 1 ha).continuousAt.norm hδ)
  have h₂ : ∀ᶠ z in 𝓝 (p,x), f z = 0 ↔ g z.1 = z.2 := by
    simpa only [hz] using hc.eventually_apply_eq_iff_implicitFunction top_ne_bot hi
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (hg.eventually_analyticAt.and (h₀.and h₁))
  obtain ⟨s,hs,hb'⟩ := nhds_basis_closedBall.mem_iff.mp (ha.eventually_analyticAt.and h₂)
  let R : RootPatch f δ := ⟨(p,x),min r s,lt_min hr hs,g,
    fun _ h => (hb (closedBall_subset_closedBall (min_le_left ..) h)).1,
    fun _ h => let he := (hb (closedBall_subset_closedBall (min_le_left ..) h)).2
      ⟨he.1,he.2.le⟩,
    fun _ h => (hb' (closedBall_subset_closedBall (min_le_right ..) h)).1,
    fun _ h => (hb' (closedBall_subset_closedBall (min_le_right ..) h)).2⟩
  exact ⟨R,mem_ball_self (half_pos R.positive)⟩
theorem finite_patches {K : Set (P × ℂ)} (hk : IsCompact K) (ha : AnalyticOnNhd ℂ f K)
    (hd : 0 < δ) : ∃ S : Finset (RootPatch f (δ/2)), ∀ z ∈ K, f z = 0 → δ ≤ ‖jet f 1 z‖ →
      ∃ R ∈ S, z ∈ R.inside := by
  classical
  let T := K ∩ (fun z => (f z,‖jet f 1 z‖)) ⁻¹' ({0} ×ˢ Ici δ)
  have ht : IsCompact T := by
    apply hk.of_isClosed_subset _ inter_subset_left
    have hc : ContinuousOn (fun z => (f z,‖jet f 1 z‖)) K := fun z hz =>
      ((ha _ hz).continuousAt.prodMk (jet_analytic 1 (ha _ hz)).continuousAt.norm).continuousWithinAt
    exact hc.preimage_isClosed_of_isClosed hk.isClosed (isClosed_singleton.prod isClosed_Ici)
  have he : T ⊆ ⋃ R : RootPatch f (δ/2), R.inside := by
    rintro ⟨p,x⟩ ⟨hk,h₀,hδ⟩
    obtain ⟨R,hR⟩ := local_patch (ha _ hk) h₀ (half_pos hd) ((half_lt_self hd).trans_le hδ)
    exact mem_iUnion_of_mem R hR
  obtain ⟨S,hS⟩ := ht.elim_finite_subcover RootPatch.inside (fun _ => isOpen_ball) he
  refine ⟨S,fun z hz h h' => ?_⟩
  obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp (hS ⟨hz,h,h'⟩)
  exact ⟨i,hi,hz⟩
theorem separated_patches (m : ℕ) {H r : ℝ} (hH : 1 ≤ H) (hr : 0 < r) :
    ∃ δ > 0, ∃ S : Finset (RootPatch (fun z : Coeff m × ℂ => poly z.1 z.2) δ),
    ∀ (a : Coeff m) (x : ℂ), ‖a‖ = 1 → ‖x‖ ≤ H → poly a x = 0 →
      (∀ z, deriv (poly a) z = 0 → r ≤ ‖x-z‖) → ∃ R ∈ S, (a,x) ∈ R.inside := by
  let D := 2*H*(1+2*H/r)^m
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨S,hS⟩ := finite_patches ((isCompact_sphere (0 : Coeff m) 1).prod (isCompact_closedBall (0:ℂ) H))
    (fun z _ => analytic_poly z) (inv_pos.mpr hd)
  refine ⟨D⁻¹/2,by positivity,S,fun a x ha hx h₀ hs => hS (a,x)
    ⟨mem_sphere_zero_iff_norm.mpr ha,mem_closedBall_zero_iff.mpr hx⟩ h₀ ?_⟩
  have h := root_margin hH hr hx h₀ hs
  rw [ha] at h
  simp only [jet,iteratedDeriv_one]
  exact (inv_le_iff_one_le_mul₀' hd).mpr h
end Hilbert16.Interior.Scalar
end
end -- module Hilbert16.Interior.RootPatches
section -- module Hilbert16.Interior.RootShift
noncomputable section
open Set Function
namespace Hilbert16.Interior.Scalar
variable {m : ℕ}
public def shift (a : Coeff m) (c : ℂ) : Coeff m :=
  fun j => ∑ i, a i*(i.val.choose j.val:ℂ)*c^(i.val-j.val)
public def dilate (a : Coeff m) (s : ℂ) : Coeff m := fun i => a i*s^i.val
public def unit (a : Coeff m) : Coeff m := (‖a‖:ℂ)⁻¹ • a
private theorem binomial (a t : ℂ) (n : Fin (m+1)) :
    ∑ i : Fin (m+1), (n.val.choose i.val:ℂ)*a^(n.val-i.val)*t^i.val = (a+t)^n.val := by
  let f := fun i => (n.val.choose i:ℂ)*a^(n.val-i)*t^i
  change (∑ i : Fin (m+1), f i.val) = _
  rw [Fin.sum_univ_eq_sum_range f,add_comm a,add_pow]
  have he : ∑ i ∈ Finset.range (m+1), f i = ∑ i ∈ Finset.range (n.val+1), f i := by
    symm
    refine Finset.sum_subset (Finset.range_mono n.isLt) ?_
    intro i _ hi
    have h : n.val < i := by simpa using hi
    simp [f,Nat.choose_eq_zero_of_lt h]
  rw [he]
  exact Finset.sum_congr rfl fun i _ => by unfold f; ring
theorem poly_shift (a : Coeff m) (c z : ℂ) : poly (shift a c) z = poly a (c+z) := by
  simp only [poly,shift,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← binomial c z i,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem poly_dilate (a : Coeff m) (s z : ℂ) : poly (dilate a s) z = poly a (s*z) := by
  simp only [poly,dilate,mul_pow,mul_assoc]
theorem poly_unit (a : Coeff m) (z : ℂ) : poly (unit a) z = (‖a‖:ℂ)⁻¹ * poly a z := by
  simp [poly,unit,Finset.mul_sum,mul_assoc]
theorem unit_norm {a : Coeff m} (ha : a ≠ 0) : ‖unit a‖ = 1 := by simp [unit,norm_smul,ha]
theorem shift_nonzero {a : Coeff m} (ha : a ≠ 0) (c : ℂ) : shift a c ≠ 0 := by
  intro he
  have hh : poly a = 0 := by
    funext z
    have h := poly_shift a c (z-c)
    rw [he] at h
    simpa [poly] using h.symm
  obtain ⟨j,_,hj⟩ := high ha 0
  simp [hh] at hj
theorem dilate_nonzero {a : Coeff m} (ha : a ≠ 0) {s : ℂ} (hs : s ≠ 0) : dilate a s ≠ 0 := by
  intro he
  apply ha
  funext i
  have h := congrFun he i
  simpa [dilate,hs] using h
public def framed (a : Coeff m) (c s : ℂ) := unit (dilate (shift a c) s)
theorem framed_eq (a : Coeff m) (c s z : ℂ) :
    poly (framed a c s) z = (‖dilate (shift a c) s‖:ℂ)⁻¹ * poly a (c+s*z) := by
  rw [framed,poly_unit,poly_dilate,poly_shift]
theorem framed_deriv (a : Coeff m) (c s z : ℂ) :
    deriv (poly (framed a c s)) z =
      (‖dilate (shift a c) s‖:ℂ)⁻¹ * (deriv (poly a) (c+s*z)*s) := by
  rw [funext (framed_eq a c s)]
  have ht : HasDerivAt (fun t => c+s*t) s z := by simpa using ((hasDerivAt_id z).const_mul s).const_add c
  exact (((at_poly a _).differentiableAt.hasDerivAt.comp z ht).const_mul _).deriv
end Hilbert16.Interior.Scalar
end
end -- module Hilbert16.Interior.RootShift
section -- module Hilbert16.Interior.BinMargin
noncomputable section
open Set Metric
namespace Hilbert16.Interior.Scalar
variable {m : ℕ}
public def frameAt (a : Coeff m) (c r : ℂ) := dilate (shift a c) r
public def denominatorAt (a : Coeff m) (c r : ℂ) := (poly a c)⁻¹ • frameAt a c r
theorem frame_eval (a : Coeff m) (c r z : ℂ) : poly (frameAt a c r) z = poly a (c+r*z) := by
  rw [frameAt,poly_dilate,poly_shift]
theorem denominator_eval (a : Coeff m) (c r z : ℂ) :
    poly (denominatorAt a c r) z = poly a (c+r*z)/poly a c := by
  rw [denominatorAt,← frame_eval]
  simp [poly,div_eq_inv_mul,Finset.mul_sum,mul_assoc]
public structure Guard (a : Coeff m) : Prop where
  coefficients : ‖a‖ ≤ 2^m
  lower : ∀ z : ℂ, ‖z‖ ≤ 1 → (1/2:ℝ)^m ≤ ‖poly a z‖
private theorem single {b c r z : ℂ} (hr : r ≠ 0) (hb : 2*‖r‖ ≤ ‖c-b‖) (hz : ‖z‖ ≤ 1) :
    1/2 ≤ ‖(c+r*z-b)/(c-b)‖ ∧ ‖(c+r*z-b)/(c-b)‖ ≤ 2 := by
  have h : 0 < ‖c-b‖ := (mul_pos (by norm_num) (norm_pos_iff.mpr hr)).trans_le hb
  have he := abs_norm_sub_norm_le (c+r*z-b) (c-b)
  rw [show c+r*z-b-(c-b) = r*z by ring,norm_mul,abs_le] at he
  have hu : ‖r‖*‖z‖ ≤ ‖r‖ := mul_le_of_le_one_right (norm_nonneg _) hz
  rw [norm_div,le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith
theorem guard {a : Coeff m} {k : ℕ} (hk : k ≤ m) {b : Fin k → ℂ} {l c r : ℂ}
    (hl : l ≠ 0) (hr : r ≠ 0) (he : ∀ z, poly a z = l*∏ i, (z-b i))
    (hb : ∀ i, 2*‖r‖ ≤ ‖c-b i‖) : poly a c ≠ 0 ∧ Guard (denominatorAt a c r) := by
  have hn : poly a c ≠ 0 := by
    rw [he]
    exact mul_ne_zero hl (Finset.prod_ne_zero_iff.mpr fun i _ =>
      norm_pos_iff.mp ((mul_pos (by norm_num) (norm_pos_iff.mpr hr)).trans_le (hb i)))
  let d := denominatorAt a c r
  have H (z : ℂ) (hz : ‖z‖ ≤ 1) : (1/2:ℝ)^m ≤ ‖poly d z‖ ∧ ‖poly d z‖ ≤ 2^m := by
    let v := fun i => (c+r*z-b i)/(c-b i)
    have ht : poly d z = ∏ i, v i := by
      rw [denominator_eval,he,he,mul_div_mul_left _ _ hl,← Finset.prod_div_distrib]
    have h := fun i => single hr (hb i) hz
    rw [ht,norm_prod]
    constructor
    · calc
        _ ≤ (1/2:ℝ)^k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = ∏ _ : Fin k, (1/2:ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod (by intros; norm_num) fun i _ => (h i).1
    calc
      _ ≤ ∏ _ : Fin k, (2:ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (h i).2)
      _ = (2:ℝ)^k := by simp
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk
  have hu (z : ℂ) (hz : z ∈ closedBall 0 1) := (H z (mem_closedBall_zero_iff.mp hz)).2
  refine ⟨hn,(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_,fun z h => (H z h).1⟩
  simpa only [coeff_poly,one_pow,div_one] using coeff_cauchy zero_lt_one (fun t _ => at_poly d t)
    (fun z h => hu z (sphere_subset_closedBall h)) i.val
end Hilbert16.Interior.Scalar
end
end -- module Hilbert16.Interior.BinMargin
section -- module Hilbert16.Interior.BinFrame
noncomputable section
open Set
namespace Hilbert16.Interior.Scalar
variable {m : ℕ}
theorem eval_smul (d : ℂ) (a : Coeff m) (z : ℂ) : poly (d • a) z = d * poly a z := by
  simp [poly,Finset.mul_sum,mul_assoc]
theorem eval_add (a b : Coeff m) (z : ℂ) : poly (a+b) z = poly a z + poly b z := by
  simp [poly,add_mul,Finset.sum_add_distrib]
theorem eval_sub (a b : Coeff m) (z : ℂ) : poly (a-b) z = poly a z - poly b z := by
  simp [poly,sub_mul,Finset.sum_sub_distrib]
public def append (a : Coeff m) : Coeff (m+1) := Fin.snoc a 0
public def raise (a : Coeff m) : Coeff (m+1) := Fin.cons 0 a
theorem eval_append (a : Coeff m) (z : ℂ) : poly (append a) z = poly a z := by
  unfold poly append
  rw [Fin.sum_univ_castSucc]
  simp
theorem eval_raise (a : Coeff m) (z : ℂ) : poly (raise a) z = z * poly a z := by
  unfold poly raise
  rw [Fin.sum_univ_succ]
  simp [pow_succ,mul_comm,mul_left_comm,Finset.mul_sum]
public def boosted (a b : Coeff m) (s γ : ℂ) := s • append a - γ • raise b
theorem boosted_eval (a b : Coeff m) (t γ u : ℂ) :
    poly (boosted a b t γ) u = t*poly a u - γ*(u*poly b u) := by
  rw [boosted,eval_sub,eval_smul,eval_smul,eval_append,eval_raise]
public def binNum (a b : Coeff m) (t γ c r : ℂ) :=
  (r*poly b c)⁻¹ • frameAt (boosted a b t γ) c r
theorem bin_equation {a b : Coeff m} {t γ c r u v du : ℂ}
    (hu : u = c+r*v) (hd : poly a u = poly b u*du) :
    poly (binNum a b t γ c r) v = poly (denominatorAt b c r) v * ((t*du-γ*u)/r) := by
  rw [binNum,eval_smul,frame_eval,boosted_eval,denominator_eval,← hu,hd]
  simp only [mul_inv_rev,div_eq_mul_inv]
  ring
theorem normalized_bounds (m : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ (a : Coeff (m+1)) (b : Coeff m), Guard b →
      ∀ z : ℂ, ‖z‖ ≤ 1 → ‖rat ((a,b),z)‖ ≤ C*‖a‖ ∧ c*‖a‖ ≤ size (m+1) rat ((a,b),z) := by
  obtain ⟨c,hc,C,hC,h⟩ := jet_bounds (m+1) m (isCompact_closedBall (0:ℂ) 1) (2^m)
    (show 0 < (1/2:ℝ)^m by positivity)
  exact ⟨c,hc,C,hC,fun a b hb z hz => h a b z (mem_closedBall_zero_iff.mpr hz) hb.coefficients (hb.lower _ hz)⟩
end Hilbert16.Interior.Scalar
end
end -- module Hilbert16.Interior.BinFrame
section -- module Hilbert16.Interior.BoxCap
noncomputable section
open Set
namespace Hilbert16.Interior.Scalar
variable {m : ℕ}
public def cap (a b : Coeff m) (y : ℂ) := poly b y • shift a y - poly a y • shift b y
theorem shift_zero (a : Coeff m) (y : ℂ) : shift a y 0 = poly a y := by simp [shift,poly]
theorem cap_zero (a b : Coeff m) (y : ℂ) : cap a b y 0 = 0 := by simp [cap,shift_zero,mul_comm]
theorem cap_eval (a b : Coeff m) (y z : ℂ) :
    poly (cap a b y) z = poly b y*poly a (y+z)-poly a y*poly b (y+z) := by
  rw [cap,eval_sub,eval_smul,eval_smul,poly_shift,poly_shift]
theorem cap_equation (a b : Coeff m) (y z d : ℂ) (h₁ : poly b y ≠ 0) (h₂ : poly b (y+z) ≠ 0) :
    poly a (y+z) / poly b (y+z) - d =
      (poly a y / poly b y - d) + poly (cap a b y) z / (poly b y * poly b (y+z)) := by
  rw [cap_eval]
  field_simp
  ring
public def capIndex (i j k : Fin (m+1)) : Fin (m+m+1) := ⟨i.val+(j.val-k.val),by omega⟩
public def cross (a b : Coeff m) (k : Fin (m+1)) (l : Fin (m+m+1)) :=
  ∑ i, ∑ j, if l = capIndex i j k then a i*b j*j.val.choose k.val else 0
public def capPoly (a b : Coeff m) (k : Fin (m+1)) : Coeff (m+m) := cross b a k-cross a b k
theorem cross_eval (a b : Coeff m) (k : Fin (m+1)) (t : ℂ) :
    poly (cross a b k) t = poly a t * shift b t k := by
  simp only [poly,shift,cross,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ite_mul]
  rw [show (capIndex i j k).val = i.val+(j.val-k.val) from rfl,pow_add]
  ring
theorem capPoly_eval (a b : Coeff m) (k : Fin (m+1)) (t : ℂ) :
    poly (capPoly a b k) t = cap a b t k := by
  rw [capPoly,eval_sub,cross_eval,cross_eval]
  rfl
private theorem binomial_rate (i j : ℕ) :
    i.choose j * (i-j) = i.choose (j+1)*(j+1) := by
  cases i with
  | zero => simp
  | succ i => rw [← Nat.choose_mul_succ_eq,mul_comm,Nat.add_one_mul_choose_eq]
theorem shift_rate (a : Coeff m) (j : Fin m) (t : ℂ) :
    HasDerivAt (fun y => shift a y j.castSucc) ((j.succ.val:ℂ)*shift a t j.succ) t := by
  simp only [shift,Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have he : (i.val.choose j.val:ℂ)*(↑(i.val-j.val):ℂ) =
      (i.val.choose j.succ.val:ℂ)*(j.succ.val:ℂ) := by exact_mod_cast binomial_rate i.val j.val
  have hh := ((hasDerivAt_id t).pow (i.val-j.val)).const_mul (a i*(i.val.choose j.val:ℂ))
  have hn : (j.succ.val:ℂ)*(a i*(i.val.choose j.succ.val:ℂ)*t^(i.val-j.succ.val)) =
      (a i*(i.val.choose j.val:ℂ))*((↑(i.val-j.val):ℂ)*t^(i.val-j.val-1)*1) := by
    rw [show i.val-j.val-1 = i.val-j.succ.val by simp [Nat.sub_sub]]
    linear_combination -a i*t^(i.val-j.succ.val)*he
  rw [hn]
  exact hh
theorem cap_simple (a b : Coeff m) (j : Fin m) (t : ℂ) (ha : poly a t = 0)
    (ha' : deriv (poly a) t = 0) (hb : poly b t ≠ 0)
    (h₀ : shift a t j.castSucc = 0) (h₁ : shift a t j.succ ≠ 0) :
    poly (capPoly a b j.castSucc) t = 0 ∧ deriv (poly (capPoly a b j.castSucc)) t ≠ 0 := by
  have hn : (j.succ.val:ℂ) ≠ 0 := by exact_mod_cast (show j.succ.val ≠ 0 by simp)
  have hd := (((at_poly b _).differentiableAt.hasDerivAt.mul (shift_rate a j t)).sub
    ((at_poly a _).differentiableAt.hasDerivAt.mul (shift_rate b j t))).deriv
  have he := funext (capPoly_eval a b j.castSucc)
  rw [he]
  change cap a b t j.castSucc = 0 ∧ deriv (poly b * (fun y => shift a y j.castSucc) -
      poly a * (fun y => shift b y j.castSucc)) t ≠ 0
  rw [hd]
  simp [cap,h₀,ha,ha',hb,h₁]
  simpa using hn
end Hilbert16.Interior.Scalar
end
end -- module Hilbert16.Interior.BoxCap
section -- module Hilbert16.Interior.Balance
noncomputable section
open Set Metric
namespace Hilbert16.Interior.Scalar
variable {m : ℕ}
public def gap (i : Fin (m+1)) := m+2-i.val
public structure Balance (a : Coeff m) (S : ℝ) : Prop where
  nonnegative : 0 ≤ S
  upper : ∀ i, ‖a i‖ ≤ S ^ gap i
  attained : ∃ i, ‖a i‖ = S ^ gap i
theorem gap_pos (i : Fin (m+1)) : 0 < gap i := by unfold gap; omega
theorem exists_balance (a : Coeff m) : ∃ S, Balance a S := by
  let r := fun i => ‖a i‖ ^ (gap i:ℝ)⁻¹
  have hr (i) : 0 ≤ r i := Real.rpow_nonneg (norm_nonneg _) _
  have he (i) : r i ^ gap i = ‖a i‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) (gap_pos i).ne'
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  refine ⟨r j,hr j,fun i => ?_,j,(he j).symm⟩
  rw [← he i]
  exact pow_le_pow_left₀ (hr i) (hj _ (Finset.mem_univ i)) _
public def scaled (a : Coeff m) (s : ℂ) : Coeff m := fun i => a i / s ^ gap i
public def balanceSet (m : ℕ) (K : ℝ) := {a : Coeff m | (K^(m+2))⁻¹ ≤ ‖a‖ ∧ ‖a‖ ≤ K^(m+2)}
theorem compact_balanceSet (m : ℕ) (K : ℝ) : IsCompact (balanceSet m K) := by
  apply (isCompact_closedBall (0 : Coeff m) (K^(m+2))).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  exact fun _ hx => mem_closedBall_zero_iff.mpr hx.2
theorem nonzero_balanceSet (m : ℕ) {K : ℝ} (hK : 1 ≤ K) : (0 : Coeff m) ∉ balanceSet m K :=
  fun h => (by positivity : 0 < (K^(m+2))⁻¹).not_ge (by simpa only [norm_zero] using h.1)
theorem Balance.compact_range {a : Coeff m} {S K : ℝ} {s : ℂ} (h : Balance a S)
    (hK : 1 ≤ K) (hs : s ≠ 0) (hu : S ≤ K*‖s‖) (hl : ‖s‖ ≤ K*S) :
    scaled a s ∈ balanceSet m K := by
  have hpos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hb (i : Fin (m+1)) : K^gap i ≤ K^(m+2) := pow_le_pow_right₀ hK (Nat.sub_le ..)
  have he (i) : ‖scaled a s i‖ = ‖a i‖ / ‖s‖^gap i := by simp [scaled]
  constructor
  · obtain ⟨i,hi⟩ := h.attained
    refine le_trans ?_ (norm_le_pi_norm (scaled a s) i)
    rw [he,hi,le_div_iff₀ (pow_pos hpos _),inv_mul_le_iff₀ (by positivity : 0 < K^(m+2))]
    refine (pow_le_pow_left₀ hpos.le hl _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hb i) (pow_nonneg h.nonnegative _)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [he,div_le_iff₀ (pow_pos hpos _)]
  refine ((h.upper i).trans (pow_le_pow_left₀ h.nonnegative hu _)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (hb i) (by positivity)
theorem Balance.annulus {a : Coeff m} {S K H : ℝ} {s z : ℂ} (h : Balance a S)
    (hK : 1 ≤ K) (hH : 0 < H) (hs : S ≤ K*‖s‖) (hz : H*‖s‖ < ‖z‖) (i : Fin (m+1)) :
    ‖scaled a z i‖ ≤ (K/H)^gap i := by
  have hp : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hz
  have he : S/‖z‖ ≤ K/H := (div_le_div_iff₀ hp hH).mpr (by
    calc
      S*H ≤ K*‖s‖*H := mul_le_mul_of_nonneg_right hs hH.le
      _ = K*(H*‖s‖) := by ring
      _ ≤ K*‖z‖ := mul_le_mul_of_nonneg_left hz.le (by linarith))
  simp only [scaled,norm_div,norm_pow]
  calc
    _ ≤ S^gap i / ‖z‖^gap i := div_le_div_of_nonneg_right (h.upper i) (by positivity)
    _ = (S/‖z‖)^gap i := (div_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (div_nonneg h.nonnegative hp.le) he _
theorem rescale_state {s : ℂ} (hs : s ≠ 0) (a : Coeff m) (z : ℂ) :
    state a (s*z) = s^(m+2) * state (scaled a s) z := by
  unfold state depressed poly
  rw [mul_pow,mul_add,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : s^gap i * s^i.val = s^(m+2) := by
    rw [← pow_add,show gap i + i.val = m+2 by unfold gap; omega]
  change a i*(s*z)^i.val = s^(m+2)*((a i/s^gap i)*z^i.val)
  rw [mul_pow,← he]
  field_simp
end Hilbert16.Interior.Scalar
end
end -- module Hilbert16.Interior.Balance
section -- module Hilbert16.Interior.RootScale
noncomputable section
open Set
namespace Hilbert16.Interior.Scalar
variable {m : ℕ}
theorem comparable_terms {v : Coeff m} (hv : v ≠ 0) (h₀ : ∑ i, v i = 0) :
    ∃ i j, i < j ∧ v i ≠ 0 ∧ v j ≠ 0 ∧
      ‖v i‖ ≤ (m+1:ℕ)*‖v j‖ ∧ ‖v j‖ ≤ (m+1:ℕ)*‖v i‖ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  have hn : v i ≠ 0 := by
    intro h
    apply hv
    funext j
    simpa [h] using hi _ (Finset.mem_univ j)
  let s := Finset.univ.erase i
  have hs : ∑ j ∈ s, v j = -v i :=
    eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add _ _ (Finset.mem_univ i)).trans h₀)
  have hs' : s.Nonempty := by
    by_contra! h
    simp [h] at hs
    exact hn hs
  obtain ⟨j,hj,hk⟩ := Finset.exists_max_image s (fun j => ‖v j‖) hs'
  have hp : (1:ℝ) ≤ (m+1:ℕ) := by exact_mod_cast Nat.le_add_left 1 m
  have h₁ : ‖v i‖ ≤ (m+1:ℕ)*‖v j‖ := by
    calc
      _ = ‖∑ k ∈ s, v k‖ := by rw [hs,norm_neg]
      _ ≤ ∑ k ∈ s, ‖v k‖ := norm_sum_le ..
      _ ≤ ∑ _ ∈ s, ‖v j‖ := Finset.sum_le_sum hk
      _ ≤ ∑ _ : Fin (m+1), ‖v j‖ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
      _ = _ := by simp
  have h₂ : ‖v j‖ ≤ (m+1:ℕ)*‖v i‖ :=
    (hi _ (Finset.mem_univ j)).trans (le_mul_of_one_le_left (norm_nonneg _) hp)
  have hn' : v j ≠ 0 := by intro h; simp [h] at h₁; exact hn h₁
  rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with h|h
  · exact ⟨j,i,h,hn',hn,h₂,h₁⟩
  exact ⟨i,j,h,hn,hn',h₁,h₂⟩
public def rootScale (a : Coeff m) (i j : Fin (m+1)) :=
  (‖a i‖ / ‖a j‖) ^ ((j.val-i.val:ℕ):ℝ)⁻¹
private theorem compare_power {x y C : ℝ} {n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 1 ≤ C)
    (hn : 0 < n) (he : x^n ≤ C*y^n) : x ≤ C*y := by
  refine (pow_le_pow_iff_left₀ hx (mul_nonneg (zero_le_one.trans hc) hy) hn.ne').mp ?_
  rw [mul_pow]
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hy _))
  simpa using (pow_le_pow_right₀ hc hn)
theorem comparable_scale {a : Coeff m} {z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) (he : poly a z = 0) :
    ∃ i j, i < j ∧ a i ≠ 0 ∧ a j ≠ 0 ∧ 0 < rootScale a i j ∧
      ‖z‖ ≤ (m+1:ℕ)*rootScale a i j ∧ rootScale a i j ≤ (m+1:ℕ)*‖z‖ := by
  obtain ⟨i,j,hij,hi,hj,h₁,h₂⟩ := comparable_terms (dilate_nonzero ha hz) he
  have hi' : 0 < ‖a i‖ := norm_pos_iff.mpr (left_ne_zero_of_mul hi)
  have hj' : 0 < ‖a j‖ := norm_pos_iff.mpr (left_ne_zero_of_mul hj)
  have hz' := norm_pos_iff.mpr hz
  let S := rootScale a i j
  let n := j.val-i.val
  let C : ℝ := (m+1:ℕ)
  have hc : 1 ≤ C := by simp [C]
  have hn : 0 < n := by unfold n; omega
  have hS : 0 < S := Real.rpow_pos_of_pos (div_pos hi' hj') _
  have hs : S^n = ‖a i‖/‖a j‖ := Real.rpow_inv_natCast_pow (le_of_lt (div_pos hi' hj')) hn.ne'
  let K := ‖a j‖*‖z‖^i.val
  have hk : 0 < K := by unfold K; positivity
  have hki : ‖dilate a z i‖ = S^n*K := by
    simp only [dilate,norm_mul,norm_pow,hs,K,← mul_assoc,div_mul_cancel₀ _ hj'.ne']
  have hkj : ‖dilate a z j‖ = ‖z‖^n*K := by
    simp only [dilate,norm_mul,norm_pow,K]
    rw [show j.val = n+i.val by unfold n; omega,pow_add]
    ring
  rw [hki,hkj,← mul_assoc (↑(m+1):ℝ)] at h₁ h₂
  exact ⟨i,j,hij,norm_pos_iff.mp hi',norm_pos_iff.mp hj',hS,
    compare_power hz'.le hS.le hc hn (le_of_mul_le_mul_right h₂ hk),
    compare_power hS.le hz'.le hc hn (le_of_mul_le_mul_right h₁ hk)⟩
end Hilbert16.Interior.Scalar
end
end -- module Hilbert16.Interior.RootScale
section -- module Hilbert16.Interior.RootCluster
noncomputable section
open Set Metric
namespace Hilbert16.Interior.Scalar
variable {m : ℕ} {a : Coeff m} {z c : ℂ}
theorem nonconstant (ha : a ≠ 0) (hz : poly a z = 0) : (algebraic a).derivative ≠ 0 := by
  intro h
  have hc := Polynomial.eq_C_of_derivative_eq_zero h
  have ht (t) : poly a t = (algebraic a).coeff 0 := by
    rw [← algebraic_eval]
    conv_lhs => rw [hc,Polynomial.eval_C]
  have he : poly a = 0 := funext fun t => (ht t).trans ((ht z).symm.trans hz)
  obtain ⟨j,_,hj⟩ := high ha z
  simp [he] at hj
public def centers (a : Coeff m) := insert 0 (algebraic a).derivative.roots.toFinset
theorem centers_bound (a : Coeff m) : (centers a).card ≤ (m-1)+1 :=
  (Finset.card_insert_le ..).trans (Nat.add_le_add_right
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right (algebraic_degree a) 1)))) _)
theorem choose_center (ha : a ≠ 0) (hz : poly a z = 0) :
    ∃ c ∈ centers a, ‖z-c‖ ≤ ‖z‖ ∧ ∀ w, deriv (poly a) w = 0 → ‖z-c‖ ≤ ‖z-w‖ := by
  have h : 0 ∈ centers a := Finset.mem_insert_self ..
  obtain ⟨c,hc,he⟩ := Finset.exists_min_image (centers a) (fun c => ‖z-c‖) ⟨0,h⟩
  refine ⟨c,hc,by simpa using he 0 h,fun w hw => he _ (Finset.mem_insert_of_mem ?_)⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (nonconstant ha hz)).mpr
    ((algebraic_deriv _ _).trans hw))
public def change (z c : ℂ) (s : ℝ) : ℂ := (z-c)/s
theorem change_eq (z c : ℂ) {s : ℝ} (hs : 0 < s) : c+s*change z c s = z := by
  have h : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [change,mul_div_cancel₀ _ h,add_sub_cancel]
theorem framed_root (ha : a ≠ 0) (hz : poly a z = 0)
    (he : ∀ w, deriv (poly a) w = 0 → ‖z-c‖ ≤ ‖z-w‖)
    {s H : ℝ} (hs : 0 < s) (hH : 0 < H) (hu : ‖z-c‖ ≤ H*s) (hl : s ≤ H*‖z-c‖) :
    let b := framed a c s
    let u := change z c s
    ‖b‖ = 1 ∧ ‖u‖ ≤ H ∧ poly b u = 0 ∧ ∀ w, deriv (poly b) w = 0 → H⁻¹ ≤ ‖u-w‖ := by
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hn' := dilate_nonzero (shift_nonzero ha c) hn
  have hs' : ‖(s:ℂ)‖ = s := by simp [abs_of_pos hs]
  refine ⟨unit_norm hn',?_,?_,?_⟩
  · rw [change,norm_div,hs',div_le_iff₀ hs]
    exact hu
  · rw [framed_eq,change_eq _ _ hs,hz,mul_zero]
  intro w hw
  rw [framed_deriv] at hw
  have hd : deriv (poly a) (c+s*w) = 0 := by simpa [hn',hn] using hw
  have hi := he _ hd
  have ht : z-(c+s*w) = s*(change z c s-w) := by
    rw [mul_sub]
    linear_combination -(change_eq z c hs)
  rw [ht,norm_mul,hs'] at hi
  apply (inv_le_iff_one_le_mul₀' hH).mpr
  apply le_of_mul_le_mul_right _ hs
  calc
    1*s = s := one_mul _
    _ ≤ H*‖z-c‖ := hl
    _ ≤ H*(s*‖change z c s-w‖) := mul_le_mul_of_nonneg_left hi hH.le
    _ = _ := by ring
theorem root_clusters (m : ℕ) :
    ∃ δ > 0, ∃ S : Finset (RootPatch (fun z : Coeff m × ℂ => poly z.1 z.2) δ),
    ∀ (a : Coeff m) (z : ℂ), a ≠ 0 → poly a z = 0 →
      ∃ c ∈ centers a, ‖z-c‖ ≤ ‖z‖ ∧ (z = c ∨ ∃ i j : Fin (m+1),
        i < j ∧ (shift a c) i ≠ 0 ∧ (shift a c) j ≠ 0 ∧
        let s := rootScale (shift a c) i j
        0 < s ∧ ‖z-c‖ ≤ (m+1:ℕ)*s ∧ s ≤ (m+1:ℕ)*‖z-c‖ ∧ ∃ R ∈ S,
          (framed a c s,change z c s) ∈ R.inside ∧ z = c+s*R.root (framed a c s)) := by
  let H : ℝ := (m+1:ℕ)
  have hH : 1 ≤ H := by simp [H]
  obtain ⟨δ,hδ,S,hS⟩ := separated_patches m hH (inv_pos.mpr (zero_lt_one.trans_le hH))
  refine ⟨δ,hδ,S,fun a z ha hz => ?_⟩
  obtain ⟨c,hc,he,hc'⟩ := choose_center ha hz
  refine ⟨c,hc,he,?_⟩
  by_cases h : z = c
  · exact Or.inl h
  have ht : poly (shift a c) (z-c) = 0 := by simpa [poly_shift] using hz
  obtain ⟨i,j,hij,hi,hj,hs,hu,hl⟩ := comparable_scale (shift_nonzero ha c) (sub_ne_zero.mpr h) ht
  let s := rootScale (shift a c) i j
  obtain ⟨hn,hb,h₀,hr⟩ := framed_root ha hz hc' hs (zero_lt_one.trans_le hH) hu hl
  obtain ⟨R,hR,hx⟩ := hS _ _ hn hb h₀ hr
  refine Or.inr ⟨i,j,hij,hi,hj,hs,hu,hl,R,hR,hx,?_⟩
  have hg := (R.graph _ (ball_subset_closedBall (ball_subset_ball (half_le_self R.positive.le) hx))).mp h₀
  rw [hg,change_eq _ _ hs]
end Hilbert16.Interior.Scalar
end
end -- module Hilbert16.Interior.RootCluster
section -- module Hilbert16.Interior.BaseGerm
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Base
public structure Setting (α X : Type) where
  parameter : X → α
  variableAt : X → ℝ
  reference : X → ℝ
  filter : Ultrafilter X
  distinct : ∀ᶠ x in filter, variableAt x ≠ reference x
  nearest : ∀ c : α → ℝ, ∀ᶠ x in filter, |variableAt x-reference x| ≤ |variableAt x-c (parameter x)|
public structure Term (α : Type) where
  coefficient : α → ℝ → ℂ
  weight : ℚ
variable {α X : Type} (F : Setting α X)
public def Setting.clock (x : X) := |F.variableAt x-F.reference x|
theorem Setting.positive : ∀ᶠ x in F.filter, 0 < F.clock x :=
  F.distinct.mono fun _ h => abs_pos.mpr (sub_ne_zero.mpr h)
public def Term.eval (t : Term α) (p : α) (r τ : ℝ) := t.coefficient p r * ↑(τ^(t.weight:ℝ))
public def value (t : Term α) (x : X) := t.eval (F.parameter x) (F.reference x) (F.clock x)
public def profile {ι : Type} (t : ι → Term α) (x : X) (i : ι) := value F (t i) x
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
public def Germ (z : X → V) (w : V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (t : ι → Term α) (p : ι → ℂ) (f : (ι → ℂ) → V),
    Tendsto (profile F t) F.filter (𝓝 p) ∧ AnalyticAt ℝ f p ∧ f p = w ∧
    ∀ᶠ x in F.filter, z x = f (profile F t x)
namespace Germ
variable {F} {z z' : X → V} {u : X → W} {w : V} {v : W}
theorem congr (h : Germ F z w) (he : ∀ᶠ x in F.filter, z x = z' x) : Germ F z' w := by
  obtain ⟨ι,inst,t,p,f,hp,hf,hw,hz⟩ := h
  exact ⟨ι,inst,t,p,f,hp,hf,hw,(hz.and he).mono fun _ h => h.2.symm.trans h.1⟩
theorem limit (h : Germ F z w) : Tendsto z F.filter (𝓝 w) := by
  obtain ⟨ι,inst,t,p,f,hp,hf,rfl,hz⟩ := h
  exact (hf.continuousAt.tendsto.comp hp).congr' (hz.mono fun _ h => h.symm)
theorem const (F : Setting α X) (w : V) : Germ F (fun _ => w) w :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun _ => w,
    tendsto_pi_nhds.mpr (fun i => nomatch i),analyticAt_const,rfl,.of_forall fun _ => rfl⟩
theorem comp (h : Germ F z w) {g : V → W} (hg : AnalyticAt ℝ g w) :
    Germ F (fun x => g (z x)) (g w) := by
  obtain ⟨ι,inst,t,p,f,hp,hf,rfl,hz⟩ := h
  exact ⟨ι,inst,t,p,g ∘ f,hp,hg.comp hf,rfl,hz.mono fun _ h => congrArg g h⟩
theorem pair (h : Germ F z w) (h' : Germ F u v) : Germ F (fun x => (z x,u x)) (w,v) := by
  obtain ⟨ι,inst,t,p,f,hp,hf,rfl,hz⟩ := h
  obtain ⟨κ,inst',s,q,g,hq,hg,rfl,hu⟩ := h'
  let a : (ι ⊕ κ → ℂ) → (ι → ℂ) := fun x i => x (.inl i)
  let b : (ι ⊕ κ → ℂ) → (κ → ℂ) := fun x i => x (.inr i)
  let e : ι ⊕ κ → ℂ := Sum.elim p q
  have ha : AnalyticAt ℝ a e := AnalyticAt.pi fun i =>
    (ContinuousLinearMap.proj (.inl i : ι ⊕ κ) : (ι ⊕ κ → ℂ) →L[ℝ] ℂ).analyticAt _
  have hb : AnalyticAt ℝ b e := AnalyticAt.pi fun i =>
    (ContinuousLinearMap.proj (.inr i : ι ⊕ κ) : (ι ⊕ κ → ℂ) →L[ℝ] ℂ).analyticAt _
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim t s,e,fun x => (f (a x),g (b x)),?_,?_,rfl,?_⟩
  · refine tendsto_pi_nhds.mpr fun i => ?_
    cases i with
    | inl i => exact tendsto_pi_nhds.mp hp i
    | inr i => exact tendsto_pi_nhds.mp hq i
  · exact ((show AnalyticAt ℝ f (a e) from hf).comp ha).prod
      ((show AnalyticAt ℝ g (b e) from hg).comp hb)
  filter_upwards [hz,hu] with x he hu
  rw [he,hu]
  rfl
theorem term {t : Term α} {w : ℂ} (ht : Tendsto (value F t) F.filter (𝓝 w)) :
    Germ F (value F t) w :=
  ⟨Unit,inferInstance,fun _ => t,fun _ => w,fun p => p (),
    tendsto_pi_nhds.mpr (fun _ => ht),
    (ContinuousLinearMap.proj () : (Unit → ℂ) →L[ℝ] ℂ).analyticAt _,rfl,.of_forall fun _ => rfl⟩
theorem boundedTerm {t : Term α} {C : ℝ} (ht : ∀ᶠ x in F.filter, ‖value F t x‖ ≤ C) :
    ∃ w, Germ F (value F t) w := by
  have hm : Metric.closedBall 0 C ∈ F.filter.map (value F t) := by
    change ∀ᶠ x in F.filter, dist (value F t x) 0 ≤ C
    simpa using ht
  obtain ⟨w,_,hw⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
  exact ⟨w,term hw⟩
end Germ
end Hilbert16.Interior.Base
end
end -- module Hilbert16.Interior.BaseGerm
section -- module Hilbert16.Interior.Euler
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Euler
theorem analytic_power (r : ℝ) {x : ℝ} (h : 0 < x) : AnalyticAt ℝ (fun y : ℝ => y ^ r) x := by
  have he : AnalyticAt ℝ (fun y => Real.exp (Real.log y * r)) x :=
    ((analyticAt_log h).mul analyticAt_const).rexp
  exact he.congr ((eventually_gt_nhds h).mono fun y hy => (Real.rpow_def_of_pos hy r).symm)
theorem compatible {a b x : ℝ} (hx : x ≠ b) :
    |(x-a)/(x-b)| ≤ 2 ∨
      b ≠ a ∧ (x-b)/(b-a) ∈ Ioo (-(1/3)) 1 ∧
        ∀ r : ℝ, |x-a| ^ r = |b-a| ^ r * (1+(x-b)/(b-a)) ^ r := by
  by_cases h : |x-a| ≤ 2*|x-b|
  · left
    rw [abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hx))]
    exact h
  right
  have h : 2*|x-b| < |x-a| := lt_of_not_ge h
  have he : b ≠ a := by intro e; rw [← e] at h; linarith [abs_nonneg (x-b)]
  let q := (x-b)/(b-a)
  have ht : x-b = (b-a)*q := (mul_div_cancel₀ _ (sub_ne_zero.mpr he)).symm
  have hu : x-a = (b-a)*(1+q) := by rw [mul_add,mul_one,← ht]; ring
  rw [ht,hu,abs_mul,abs_mul] at h
  have hs : 2*|q| < |1+q| :=
    lt_of_mul_lt_mul_left (show |b-a| * (2*|q|) < |b-a| * |1+q| by linarith) (abs_nonneg _)
  have hp : 0 < 1+q := by
    by_contra! hn
    rw [abs_of_nonpos hn] at hs
    linarith [neg_le_abs q]
  rw [abs_of_pos hp] at hs
  have hm : q ∈ Ioo (-(1/3)) 1 := ⟨by linarith [neg_le_abs q],by linarith [le_abs_self q]⟩
  refine ⟨he,hm,fun r => ?_⟩
  rw [hu,abs_mul,abs_of_pos hp,Real.mul_rpow (abs_nonneg _) hp.le]
public def profile {ι : Type} (r b : ι → ℝ) (τ : ℝ) := fun i => b i * τ ^ r i
theorem rebase {ι : Type} (r b : ι → ℝ) {τ e : ℝ} (hτ : 0 < τ) (he : 0 < 1+e) :
    profile r b (τ*(1+e)) = profile r (profile r b τ) (1+e) := by
  funext i
  simp only [profile,Real.mul_rpow hτ.le he.le,mul_assoc]
theorem clock_weight {τ e : ℝ} (hτ : 0 < τ) (he : 0 < 1+e) (r c : ℝ) :
    (e/(1+e))*c*(τ*(1+e))^r = c*τ^(r-1)*(τ*e)*(1+e)^(r-1) := by
  rw [Real.mul_rpow hτ.le he.le,Real.rpow_sub_one hτ.ne',Real.rpow_sub_one he.ne']
  field_simp
theorem baseline_analytic {ι : Type} [Fintype ι] (r : ι → ℝ) (z : (ι → ℝ) × ℝ) (h : 0 < 1+z.2) :
    AnalyticAt ℝ (fun w => profile r w.1 (1+w.2)) z := by
  have he : AnalyticAt ℝ (fun w : (ι → ℝ) × ℝ => 1+w.2) z := analyticAt_const.add analyticAt_snd
  exact analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp analyticAt_fst i).mul
    ((analytic_power (r i) h).comp_of_eq he rfl)
theorem relative_bins {K : Set ℝ} (hK : IsCompact K) (hp : K ⊆ Ioi 0) {θ : ℝ} (hθ : 0 < θ) :
    ∃ S : Finset ℝ, ∀ t ∈ K, ∃ a ∈ S, 0 < a ∧ a < t ∧ t < a*(1+θ) := by
  let U := fun a => Ioo a (a*(1+θ))
  have he : K ⊆ ⋃ a, U a := by
    intro t ht
    have ht : 0 < t := hp ht
    obtain ⟨a,h₁,h₂⟩ := exists_between (div_lt_self ht (by linarith : 1 < 1+θ))
    exact mem_iUnion_of_mem a ⟨h₂,(div_lt_iff₀ (by linarith)).mp h₁⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover U (fun _ => isOpen_Ioo) he
  refine ⟨S,fun t ht => ?_⟩
  obtain ⟨a,ha,h₁,h₂⟩ := mem_iUnion₂.mp (hS ht)
  exact ⟨a,ha,pos_of_mul_pos_left ((show 0 < t from hp ht).trans h₂) (by linarith),h₁,h₂⟩
end Hilbert16.Interior.Euler
end
end -- module Hilbert16.Interior.Euler
section -- module Hilbert16.Interior.BaseForm
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Base
variable {α X : Type} {F : Setting α X}
public def power (q : ℚ) (z : ℂ) : ℂ := ↑(‖z‖^(q:ℝ))
theorem analytic_power (q : ℚ) {z : ℂ} (h : z ≠ 0) : AnalyticAt ℝ (power q) z := by
  have hh : AnalyticAt ℝ Complex.normSq z :=
    ((Complex.reCLM.analyticAt z).mul (Complex.reCLM.analyticAt z)).add
      ((Complex.imCLM.analyticAt z).mul (Complex.imCLM.analyticAt z))
  have hq := (Euler.analytic_power ((q:ℝ)/2) (Complex.normSq_pos.mpr h)).comp hh
  refine ((Complex.ofRealCLM.analyticAt _).comp hq).congr (.of_forall fun w => ?_)
  change (↑(Complex.normSq w ^ ((q:ℝ)/2)) : ℂ) = power q w
  rw [← Complex.sq_norm,← Real.rpow_natCast_mul (norm_nonneg _)]
  unfold power
  norm_num
  ring_nf
public def Form (F : Setting α X) (z : X → ℂ) : Prop :=
  ∃ (t : Term α) (u : X → ℂ) (v : ℂ), Germ F u v ∧ v ≠ 0 ∧ ∀ᶠ x in F.filter, z x = value F t x * u x
variable {z u : X → ℂ} {a b : ℂ}
theorem Germ.mul (h : Germ F z a) (k : Germ F u b) : Germ F (fun x => z x*u x) (a*b) :=
  (h.pair k).comp (g := fun p : ℂ × ℂ => p.1*p.2) (analyticAt_fst.mul analyticAt_snd)
theorem Germ.add (h : Germ F z a) (k : Germ F u b) : Germ F (fun x => z x+u x) (a+b) :=
  (h.pair k).comp (g := fun p : ℂ × ℂ => p.1+p.2) (analyticAt_fst.add analyticAt_snd)
theorem Germ.form (h : Germ F z a) (ha : a ≠ 0) : Form F z :=
  ⟨⟨fun _ _ => 1,0⟩,z,a,h,ha,.of_forall fun _ => by simp [value,Term.eval]⟩
namespace Form
theorem congr (h : Form F z) (he : ∀ᶠ x in F.filter, z x = u x) : Form F u := by
  obtain ⟨t,f,p,hp,hn,hz⟩ := h
  exact ⟨t,f,p,hp,hn,(hz.and he).mono fun _ h => h.2.symm.trans h.1⟩
theorem term (F : Setting α X) (t : Term α) : Form F (value F t) :=
  ⟨t,_,1,Germ.const F 1,one_ne_zero,.of_forall fun _ => (mul_one _).symm⟩
theorem parameter (F : Setting α X) (g : α → ℝ → ℂ) :
    Form F (fun x => g (F.parameter x) (F.reference x)) :=
  (term F ⟨g,0⟩).congr (.of_forall fun _ => by simp [value,Term.eval])
theorem const (F : Setting α X) (w : ℂ) : Form F (fun _ => w) := parameter F (fun _ _ => w)
theorem clock (F : Setting α X) : Form F (fun x => (F.clock x:ℂ)) :=
  (term F ⟨fun _ _ => 1,1⟩).congr (.of_forall fun _ => by simp [value,Term.eval])
theorem mul (h : Form F z) (k : Form F u) : Form F (fun x => z x*u x) := by
  obtain ⟨t,f,p,hp,hn,hz⟩ := h
  obtain ⟨s,g,q,hq,hm,hu⟩ := k
  refine ⟨⟨fun p r => t.coefficient p r*s.coefficient p r,t.weight+s.weight⟩,
    _,_,hp.mul hq,mul_ne_zero hn hm,?_⟩
  filter_upwards [hz,hu,F.positive] with x hx hy hh
  simp only [hx,hy,value,Term.eval,Rat.cast_add,Real.rpow_add hh,Complex.ofReal_mul]
  ring
theorem inv (h : Form F z) : Form F (fun x => (z x)⁻¹) := by
  obtain ⟨t,f,p,hp,hn,hz⟩ := h
  refine ⟨⟨fun p r => (t.coefficient p r)⁻¹,-t.weight⟩,_,_,
    hp.comp (g := Inv.inv) (analyticAt_id.inv hn),inv_ne_zero hn,?_⟩
  filter_upwards [hz,F.positive] with x hx hh
  simp [hx,value,Term.eval,Real.rpow_neg hh.le,mul_comm]
theorem div (h : Form F z) (k : Form F u) : Form F (fun x => z x/u x) := by
  simpa [div_eq_mul_inv] using h.mul k.inv
theorem pow (h : Form F z) (n : ℕ) : Form F (fun x => z x^n) := by
  induction n with
  | zero => simpa using const F 1
  | succ n ih => simpa only [pow_succ] using ih.mul h
theorem absPower (h : Form F z) (q : ℚ) : Form F (fun x => power q (z x)) := by
  obtain ⟨t,f,p,hp,hn,hz⟩ := h
  refine ⟨⟨fun p r => power q (t.coefficient p r),t.weight*q⟩,_,_,
    hp.comp (analytic_power q hn),?_,?_⟩
  · unfold power
    exact_mod_cast (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) (q:ℝ)).ne'
  filter_upwards [hz,F.positive] with x hx hh
  simp only [hx,value,Term.eval,power,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hh _),Rat.cast_mul,Real.rpow_mul hh.le,
    ← Complex.ofReal_mul]
  congr 1
  rw [Real.mul_rpow (by positivity) (norm_nonneg _),Real.mul_rpow (norm_nonneg _) (by positivity)]
theorem norm (h : Form F z) : Form F (fun x => (‖z x‖:ℂ)) := by
  simpa [power] using h.absPower 1
theorem bounded (h : Form F z) {C : ℝ} (hc : ∀ᶠ x in F.filter, ‖z x‖ ≤ C) :
    ∃ w, Germ F z w := by
  obtain ⟨t,f,p,hp,hn,hz⟩ := h
  have hpos := norm_pos_iff.mpr hn
  have hh := hp.limit.norm.eventually (eventually_gt_nhds (half_lt_self hpos))
  have hb : ∀ᶠ x in F.filter, ‖value F t x‖ ≤ C/(‖p‖/2) := by
    filter_upwards [hh,hz,hc] with x h he hg
    rw [he,norm_mul] at hg
    exact (le_div_iff₀ (half_pos hpos)).mpr ((mul_le_mul_of_nonneg_left h.le (norm_nonneg _)).trans hg)
  obtain ⟨w,hw⟩ := Germ.boundedTerm hb
  exact ⟨_,(hw.mul hp).congr (hz.mono fun _ h => h.symm)⟩
end Form
end Hilbert16.Interior.Base
end
end -- module Hilbert16.Interior.BaseForm
section -- module Hilbert16.Interior.BasePoly
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Base
variable {α X : Type} {F : Setting α X} {z u k : X → ℂ} {v : ℂ}
namespace Form
theorem noncancel (h : Form F z) (g : Form F u) (hk : Germ F k v) {C : ℝ}
    (hc : ∀ᶠ x in F.filter, max ‖z x‖ ‖u x‖ ≤ C*‖z x+u x*k x‖) :
    Form F (fun x => z x+u x*k x) := by
  have hm : ∃ w : X → ℂ, Form F w ∧ ∀ᶠ x in F.filter, ‖w x‖ = max ‖z x‖ ‖u x‖ := by
    by_cases hh : ∀ᶠ x in F.filter, ‖z x‖ ≤ ‖u x‖
    · exact ⟨u,g,hh.mono fun _ h => (max_eq_right h).symm⟩
    exact ⟨z,h,(Ultrafilter.eventually_not.mpr hh).mono fun _ h => (max_eq_left (le_of_not_ge h)).symm⟩
  obtain ⟨w,hw,hm⟩ := hm
  by_cases hh : ∀ᶠ x in F.filter, w x = 0
  · refine (const F 0).congr ?_
    filter_upwards [hm,hh] with x hm hh
    have he : ‖z x‖ ≤ 0 ∧ ‖u x‖ ≤ 0 := max_le_iff.mp (by simpa [hh] using hm.ge)
    simp [norm_le_zero_iff.mp he.1,norm_le_zero_iff.mp he.2]
  have hn := Ultrafilter.eventually_not.mpr hh
  have he : ∀ᶠ x in F.filter, ‖z x / w x‖ ≤ 1 ∧ ‖u x / w x‖ ≤ 1 := by
    filter_upwards [hm,hn] with x hm hn
    simp only [norm_div,div_le_one (norm_pos_iff.mpr hn)]
    exact max_le_iff.mp hm.ge
  obtain ⟨a,ha⟩ := (h.div hw).bounded (he.mono fun _ h => h.1)
  obtain ⟨b,hb⟩ := (g.div hw).bounded (he.mono fun _ h => h.2)
  have hu := ha.add (hb.mul hk)
  have he : ∀ᶠ x in F.filter, w x*(z x/w x+u x/w x*k x) = z x+u x*k x := by
    filter_upwards [hn] with x hn
    field_simp
  have hp : 1 ≤ C*‖a+b*v‖ := by
    apply ge_of_tendsto (tendsto_const_nhds.mul hu.limit.norm)
    filter_upwards [hm,hn,he,hc] with x hm hn he hc
    rw [← hm,← he,norm_mul,mul_left_comm] at hc
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using hc) (norm_pos_iff.mpr hn)
  exact (hw.mul (hu.form (by rintro he; norm_num [he] at hp))).congr he
theorem offset (F : Setting α X) : Form F (fun x => ((F.variableAt x-F.reference x:ℝ):ℂ)) := by
  by_cases h : ∀ᶠ x in F.filter, F.reference x ≤ F.variableAt x
  · exact (clock F).congr (h.mono fun _ h => by simp [Setting.clock,abs_of_nonneg (sub_nonneg.mpr h)])
  refine ((const F (-1)).mul (clock F)).congr ?_
  filter_upwards [Ultrafilter.eventually_not.mpr h] with x hx
  simp [Setting.clock,abs_of_neg (sub_neg.mpr (lt_of_not_ge hx))]
theorem linear (F : Setting α X) (a : α → ℂ) : Form F (fun x => F.variableAt x - a (F.parameter x)) := by
  have ht (x) : (F.reference x:ℂ)-a (F.parameter x) + (↑(F.variableAt x-F.reference x):ℂ)*1 =
      F.variableAt x-a (F.parameter x) := by push_cast; ring
  have hb := parameter F (fun p r => (r:ℂ)-a p)
  refine (hb.noncancel (offset F) (Germ.const F 1) (C := 2) ?_).congr (.of_forall ht)
  filter_upwards [F.nearest (fun p => (a p).re)] with x hx
  rw [ht]
  have he : ‖(↑(F.variableAt x-F.reference x):ℂ)‖ ≤ ‖F.variableAt x-a (F.parameter x)‖ := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using
      hx.trans (Complex.abs_re_le_norm (F.variableAt x-a (F.parameter x)))
  have hi := norm_sub_le ((F.variableAt x:ℂ)-a (F.parameter x)) (↑(F.variableAt x-F.reference x):ℂ)
  rw [show (F.variableAt x:ℂ)-a (F.parameter x)-↑(F.variableAt x-F.reference x) =
      (F.reference x:ℂ)-a (F.parameter x) by push_cast; ring] at hi
  exact max_le (by linarith) (by linarith [norm_nonneg ((F.variableAt x:ℂ)-a (F.parameter x))])
private theorem factor (p : Polynomial ℂ) :
    ∃ (a : ℂ) (q : Polynomial ℂ), p.natDegree ≠ 0 →
      p = (Polynomial.X-Polynomial.C a)*q ∧ q.natDegree < p.natDegree := by
  by_cases h : p.natDegree = 0
  · exact ⟨0,0,fun he => (he h).elim⟩
  have hn : p ≠ 0 := by rintro rfl; simp at h
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p (by simpa [Polynomial.degree_eq_natDegree hn] using h)
  obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  refine ⟨a,q,fun _ => ⟨hq,?_⟩⟩
  rw [hq] at hn ⊢
  rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    Polynomial.natDegree_X_sub_C]
  omega
theorem polynomial (F : Setting α X) (n : ℕ) (p : α → Polynomial ℂ)
    (hn : ∀ᶠ x in F.filter, (p (F.parameter x)).natDegree ≤ n) :
    Form F (fun x => (p (F.parameter x)).eval (F.variableAt x)) := by
  have H (q : α → Polynomial ℂ) (he : ∀ᶠ x in F.filter, (q (F.parameter x)).natDegree = 0) :
      Form F (fun x => (q (F.parameter x)).eval (F.variableAt x)) := by
    refine (parameter F (fun b _ => (q b).coeff 0)).congr ?_
    filter_upwards [he] with x hx
    conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hx,Polynomial.eval_C]
  induction n generalizing p with
  | zero => exact H _ (hn.mono fun _ h => Nat.eq_zero_of_le_zero h)
  | succ n ih =>
    by_cases he : ∀ᶠ x in F.filter, (p (F.parameter x)).natDegree = 0
    · exact H _ he
    choose a q hq using fun b => factor (p b)
    have hx := (Ultrafilter.eventually_not.mpr he).mono fun x h => hq (F.parameter x) h
    have hb := ih q ((hx.and hn).mono fun _ h => Nat.le_of_lt_succ (h.1.2.trans_le h.2))
    refine ((linear F a).mul hb).congr ?_
    filter_upwards [hx] with x hx
    rw [hx.1,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
end Form
end Hilbert16.Interior.Base
end
end -- module Hilbert16.Interior.BasePoly
section -- module Hilbert16.Interior.BaseField
noncomputable section
open Set Filter
namespace Hilbert16.Interior.Base
variable {α X : Type} (F : Setting α X)
public abbrev FieldAt := Filter.Germ (F.filter : Filter X) ℂ
public abbrev CoeffRing (α : Type) := Polynomial (α → ℂ)
public def germ : (X → ℂ) →+* FieldAt F := Filter.Germ.coeRingHom _
theorem germ_eq {z w : X → ℂ} : germ F z = germ F w ↔ ∀ᶠ x in F.filter, z x = w x :=
  Filter.Germ.coe_eq
theorem germ_onto : Function.Surjective (germ F) :=
  fun z => Filter.Germ.inductionOn z fun w => ⟨w,rfl⟩
public def sample (p : α) (x : ℝ) : CoeffRing α →+* ℂ :=
  Polynomial.eval₂RingHom (Pi.evalRingHom (fun _ : α => ℂ) p) (x:ℂ)
public def read : CoeffRing α →+* (X → ℂ) :=
  RingHom.pi (fun x => sample (F.parameter x) (F.variableAt x))
public def lift : CoeffRing α →+* FieldAt F := (germ F).comp (read F)
theorem polynomial_form (q : CoeffRing α) : Form F (read F q) := by
  refine (Form.polynomial F q.natDegree (fun p => q.map (Pi.evalRingHom (fun _ : α => ℂ) p))
    (.of_forall fun _ => Polynomial.natDegree_map_le)).congr (.of_forall fun _ => ?_)
  exact (Polynomial.eval₂_eq_eval_map _).symm
public def rational : Subfield (FieldAt F) where
  carrier := {w | ∃ a b, lift F b ≠ 0 ∧ lift F a / lift F b = w}
  zero_mem' := ⟨0,1,by simp,by simp⟩
  one_mem' := ⟨1,1,by simp,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,hb,rfl⟩ ⟨c,d,hd,rfl⟩
    refine ⟨a*d+c*b,b*d,by simp [hb,hd],?_⟩
    simp only [map_mul,map_add]
    field_simp
  mul_mem' := by
    rintro _ _ ⟨a,b,hb,rfl⟩ ⟨c,d,hd,rfl⟩
    exact ⟨a*c,b*d,by simp [hb,hd],by simp [div_mul_div_comm]⟩
  neg_mem' := by
    rintro _ ⟨a,b,hb,rfl⟩
    exact ⟨-a,b,hb,by simp [neg_div]⟩
  inv_mem' := by
    rintro _ ⟨a,b,hb,rfl⟩
    by_cases h : lift F a = 0
    · exact ⟨0,1,by simp,by simp [h]⟩
    exact ⟨b,a,h,by simp⟩
theorem lift_mem (q : CoeffRing α) : lift F q ∈ rational F := ⟨q,1,by simp,by simp⟩
theorem rational_form {z : X → ℂ} (h : germ F z ∈ rational F) : Form F z := by
  obtain ⟨a,b,_,hab⟩ := h
  refine ((polynomial_form F a).div (polynomial_form F b)).congr ((germ_eq F).mp ?_)
  exact hab
open IntermediateField
public def Algebraic {L : Type} [Field L] (K : Subfield L) (n : ℕ) (z : L) : Prop :=
  ∃ q : Polynomial K, q ≠ 0 ∧ q.natDegree ≤ n ∧ Polynomial.aeval z q = 0
theorem Algebraic.extension {L : Type} [Field L] {K : Subfield L} {n : ℕ} {z w : L}
    (hz : Algebraic K n z) (hw : w ∈ IntermediateField.adjoin K {z}) : Algebraic K n w := by
  obtain ⟨q,hq,hd,he⟩ := hz
  have hi : IsIntegral K z := (show IsAlgebraic K z from ⟨q,hq,he⟩).isIntegral
  let M := IntermediateField.adjoin K {z}
  have : Module.Finite K M := IntermediateField.adjoin.finiteDimensional hi
  let v : M := ⟨w,hw⟩
  refine ⟨minpoly K v,minpoly.ne_zero (IsIntegral.of_finite K v),?_,?_⟩
  · calc
      _ ≤ Module.finrank K M := minpoly.natDegree_le v
      _ = (minpoly K z).natDegree := IntermediateField.adjoin.finrank hi
      _ ≤ _ := (Polynomial.natDegree_le_of_dvd (minpoly.dvd K z he) hq).trans hd
  have hr := congrArg M.val (minpoly.aeval K v)
  rw [← Polynomial.aeval_algHom_apply,map_zero] at hr
  exact hr
end Hilbert16.Interior.Base
end
end -- module Hilbert16.Interior.BaseField
section -- module Hilbert16.Interior.BaseDegree
noncomputable section
open Set Filter
namespace Hilbert16.Interior.Base
variable {α X : Type} (F : Setting α X)
public abbrev K := rational F
public abbrev into := algebraMap (K F) (FieldAt F)
public abbrev point (x : X) := Pi.evalRingHom (fun _ : X => ℂ) x
public instance : CharZero (FieldAt F) where
  cast_injective := by
    intro a b h
    rw [← map_natCast (germ F) a,← map_natCast (germ F) b,germ_eq] at h
    obtain ⟨x,h⟩ := h.exists
    exact Nat.cast_injective (R := ℂ) h
variable {m : ℕ}
open Scalar
public def pack (a : X → Coeff m) : Polynomial (X → ℂ) :=
  ∑ i, Polynomial.C (fun x => a x i) * Polynomial.X^i.val
theorem pack_point (a : X → Coeff m) (x : X) :
    (pack a).map (point x) = algebraic (a x) := by
  simp [pack,algebraic,Polynomial.map_sum,point]
theorem compatible {q : Polynomial (K F)} {p : Polynomial (X → ℂ)}
    (hp : p.map (germ F) = q.map (into F)) (z : X → ℂ) :
    Polynomial.aeval (germ F z) q = 0 ↔ ∀ᶠ x in F.filter, (p.map (point x)).eval (z x) = 0 := by
  have ht (x : X) : (p.map (point x)).eval (z x) = p.eval z x := by
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply (point x) z
  simp only [ht]
  rw [Polynomial.aeval_def,← Polynomial.eval_map,← hp,Polynomial.eval_map,
    Polynomial.eval₂_at_apply,← map_zero (germ F),germ_eq]
  rfl
public structure Reading (q : Polynomial (K F)) (a : X → Coeff m) : Prop where
  coeff : ∀ i, germ F (fun x => a x i) = into F (q.coeff i.val)
  full : (pack a).map (germ F) = q.map (into F)
theorem reading (q : Polynomial (K F)) (h : q.natDegree ≤ m) : ∃ a : X → Coeff m, Reading F q a := by
  choose u hu using fun i : Fin (m+1) => germ_onto F (into F (q.coeff i.val))
  let a : X → Coeff m := fun x i => u i x
  refine ⟨a,hu,?_⟩
  conv_rhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h),← Fin.sum_univ_eq_sum_range]
  simp [pack,a,Polynomial.map_sum,hu]
variable {F} {q : Polynomial (K F)} {a : X → Coeff m}
theorem Reading.nonzero (h : Reading F q a) (hq : q ≠ 0) (hd : q.natDegree ≤ m) :
    ∀ᶠ x in F.filter, a x ≠ 0 := by
  apply Ultrafilter.eventually_not.mpr
  intro he
  let i : Fin (m+1) := ⟨q.natDegree,Nat.lt_succ_of_le hd⟩
  have h₀ : germ F (fun x => a x i) = 0 := (germ_eq F).mpr (he.mono fun _ h => congrFun h i)
  rw [h.coeff] at h₀
  have hz := (map_eq_zero (into F)).mp h₀
  exact hq (Polynomial.leadingCoeff_eq_zero.mp hz)
theorem Reading.root (h : Reading F q a) {z : X → ℂ} (hz : Polynomial.aeval (germ F z) q = 0) :
    ∀ᶠ x in F.filter, poly (a x) (z x) = 0 := by
  simpa only [pack_point,algebraic_eval] using (compatible F h.full z).mp hz
theorem derivative_nonzero (hq : q ≠ 0) {z : FieldAt F} (hz : Polynomial.aeval z q = 0) :
    q.derivative ≠ 0 := by
  intro he
  have h := Polynomial.eq_C_of_derivative_eq_zero he
  rw [h,Polynomial.aeval_C] at hz
  have h₀ := (map_eq_zero (into F)).mp hz
  exact hq (h.trans (by simp [h₀]))
theorem Reading.center (h : Reading F q a) (hd : q.natDegree ≤ m)
    (hq : q.derivative ≠ 0) {c : X → ℂ} (hc : ∀ᶠ x in F.filter, c x ∈ centers (a x)) :
    germ F c = 0 ∨ Algebraic (K F) (m-1) (germ F c) := by
  simp only [centers,Finset.mem_insert,Multiset.mem_toFinset] at hc
  rcases Ultrafilter.eventually_or.mp hc with h₀|hc
  · exact Or.inl ((germ_eq F).mpr h₀)
  refine Or.inr ⟨_,hq,(Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right hd _),?_⟩
  have hh : (pack a).derivative.map (germ F) = q.derivative.map (into F) := by
    rw [← Polynomial.derivative_map,← Polynomial.derivative_map,h.full]
  refine (compatible F hh c).mpr ?_
  filter_upwards [hc] with x hx
  rw [← Polynomial.derivative_map,pack_point]
  exact Polynomial.isRoot_of_mem_roots hx
theorem Reading.shift (h : Reading F q a) (c : X → ℂ) (i : Fin (m+1)) :
    germ F (fun x => Scalar.shift (a x) (c x) i) ∈ IntermediateField.adjoin (K F) {germ F c} := by
  let M := IntermediateField.adjoin (K F) {germ F c}
  have he : (fun x => Scalar.shift (a x) (c x) i) =
      ∑ j : Fin (m+1), (fun x => a x j)*(j.val.choose i.val:(X → ℂ))*c^(j.val-i.val) := by
    ext x
    simp [Scalar.shift,Finset.sum_apply]
  rw [he,map_sum]
  refine M.sum_mem fun j _ => ?_
  rw [map_mul,map_mul,map_natCast,map_pow,h.coeff]
  exact M.mul_mem (M.mul_mem (M.algebraMap_mem _) (M.natCast_mem _))
    (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) (j.val-i.val))
end Hilbert16.Interior.Base
end
end -- module Hilbert16.Interior.BaseDegree
section -- module Hilbert16.Interior.BaseVector
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Base
variable {α X : Type} {F : Setting α X}
theorem Germ.pi {ι : Type} [Fintype ι] {z : X → ι → ℂ} {w : ι → ℂ}
    (h : ∀ i, Germ F (fun x => z x i) (w i)) : Germ F z w := by
  unfold Germ at h
  choose κ inst t p f ht hf he hx using h
  let (i : ι) : Fintype (κ i) := inst i
  let J := Σ i, κ i
  let a : J → Term α := fun j => t j.1 j.2
  let b : J → ℂ := fun j => p j.1 j.2
  let u (i : ι) (y : J → ℂ) (k : κ i) := y ⟨i,k⟩
  have hu (i : ι) : AnalyticAt ℝ (u i) b := AnalyticAt.pi fun k =>
    (ContinuousLinearMap.proj (⟨i,k⟩ : J) : (J → ℂ) →L[ℝ] ℂ).analyticAt _
  refine ⟨J,inferInstance,a,b,fun y i => f i (u i y),?_,?_,funext he,?_⟩
  · exact tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp (ht j.1) j.2
  · exact AnalyticAt.pi fun i => (show AnalyticAt ℝ (f i) (u i b) from hf i).comp (hu i)
  exact (eventually_all.mpr hx).mono fun _ h => funext h
variable {m : ℕ}
open Scalar
theorem unit_form {z : X → Coeff m} (hz : ∀ i, Form F (fun x => z x i)) :
    ∃ w, Germ F (fun x => unit (z x)) w := by
  have hm : ∀ᶠ x in F.filter, ∃ i, ‖z x i‖ = ‖z x‖ := by
    refine .of_forall fun x => ?_
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖z x i‖) Finset.univ_nonempty
    exact ⟨i,le_antisymm (norm_le_pi_norm _ _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun j => hi j (Finset.mem_univ _))⟩
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp hm
  have hn : Form F (fun x => (‖z x‖:ℂ)) := (hz i).norm.congr (hi.mono fun _ h => congrArg _ h)
  have h (j : Fin (m+1)) : ∃ w, Germ F (fun x => unit (z x) j) w := by
    have ha : Form F (fun x => unit (z x) j) := hn.inv.mul (hz j)
    refine ha.bounded (C := 1) (.of_forall fun x => ?_)
    by_cases he : z x = 0
    · simp [he,Scalar.unit]
    exact (norm_le_pi_norm _ _).trans_eq (unit_norm he)
  choose w hw using h
  exact ⟨w,Germ.pi hw⟩
theorem scale_form {z : X → Coeff m} (hz : ∀ i, Form F (fun x => z x i)) (i j : Fin (m+1)) :
    Form F (fun x => (rootScale (z x) i j:ℂ)) := by
  simpa [power,rootScale,norm_div] using ((hz i).div (hz j)).absPower ((j.val-i.val:ℕ):ℚ)⁻¹
theorem patch_form {a : X → Coeff m} {c z : X → ℂ} (hc : Form F c)
    (ha : ∀ i, Form F (fun x => shift (a x) (c x) i)) {s : X → ℝ}
    (hs : Form F (fun x => (s x:ℂ))) {δ : ℝ}
    (R : RootPatch (fun z : Coeff m × ℂ => poly z.1 z.2) δ)
    (hg : ∀ᶠ x in F.filter, ‖z x-c x‖ ≤ ‖z x‖ ∧ 0 < s x ∧ s x ≤ (m+1:ℕ)*‖z x-c x‖ ∧
      (framed (a x) (c x) (s x),change (z x) (c x) (s x)) ∈ R.inside ∧
      z x = c x+s x*R.root (framed (a x) (c x) (s x))) : Form F z := by
  let u := fun x => framed (a x) (c x) (s x)
  obtain ⟨w,hw⟩ : ∃ w, Germ F u w :=
    unit_form (z := fun x => dilate (shift (a x) (c x)) (s x)) (fun i => (ha i).mul (hs.pow i.val))
  have he : w ∈ Metric.closedBall R.center.1 R.radius := by
    refine Metric.isClosed_closedBall.mem_of_tendsto hw.limit ?_
    filter_upwards [hg] with x hx
    have hh := hx.2.2.2.1
    rw [RootPatch.inside,Metric.mem_ball,Prod.dist_eq] at hh
    exact ((le_max_left ..).trans hh.le).trans (half_le_self R.positive.le)
  have hr := hw.comp ((R.analytic w he).restrictScalars (𝕜 := ℝ))
  refine (hc.noncancel hs hr (C := (m+1:ℕ)+2) ?_).congr (hg.mono fun _ h => h.2.2.2.2.symm)
  filter_upwards [hg] with x hx
  obtain ⟨h₁,h₂,h₃,_,h₄⟩ := hx
  rw [← h₄,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h₂]
  have ht := norm_sub_le (z x) (z x-c x)
  rw [sub_sub_cancel] at ht
  have hp : (0:ℝ) ≤ (m+1:ℕ) := by positivity
  exact max_le (by nlinarith [norm_nonneg (z x)]) (by nlinarith [norm_nonneg (z x)])
end Hilbert16.Interior.Base
end
end -- module Hilbert16.Interior.BaseVector
section -- module Hilbert16.Interior.BaseAlgebraic
noncomputable section
open Set Filter
namespace Hilbert16.Interior.Base
variable {α X : Type} (F : Setting α X)
open Scalar
private structure Nearby (m : ℕ) (δ : ℝ) where
  i : Fin (m+1)
  j : Fin (m+1)
  patch : RootPatch (fun z : Coeff m × ℂ => poly z.1 z.2) δ
private def Nearby.fits {m δ} (k : Nearby m δ) (a : Coeff m) (c z : ℂ) : Prop :=
  let s := rootScale (shift a c) k.i k.j
  ‖z-c‖ ≤ ‖z‖ ∧ 0 < s ∧ s ≤ (m+1:ℕ)*‖z-c‖ ∧
    (framed a c s,change z c s) ∈ k.patch.inside ∧ z = c+s*k.patch.root (framed a c s)
private theorem clustered {m : ℕ} {a : X → Coeff m} {z : X → ℂ}
    (hn : ∀ᶠ x in F.filter, a x ≠ 0) (hz : ∀ᶠ x in F.filter, poly (a x) (z x) = 0) :
    ∃ c : X → ℂ, (∀ᶠ x in F.filter, c x ∈ centers (a x)) ∧
      ((∀ᶠ x in F.filter, z x = c x) ∨ ∃ δ, ∃ k : Nearby m δ, ∀ᶠ x in F.filter, k.fits (a x) (c x) (z x)) := by
  classical
  obtain ⟨δ,_,S,hS⟩ := root_clusters m
  let I := Fin (m+1) × Fin (m+1) × ↥S
  let key : I → Nearby m δ := fun i => ⟨i.1,i.2.1,i.2.2⟩
  have H (x) : ∃ c, a x ≠ 0 → poly (a x) (z x) = 0 → c ∈ centers (a x) ∧
      (z x = c ∨ ∃ i, (key i).fits (a x) c (z x)) := by
    by_cases h : a x ≠ 0 ∧ poly (a x) (z x) = 0
    · obtain ⟨c,hc,he,hh⟩ := hS _ _ h.1 h.2
      refine ⟨c,fun _ _ => ⟨hc,?_⟩⟩
      rcases hh with h|⟨i,j,_,_,_,hs,_,hl,R,hR,hg,hz⟩
      · exact Or.inl h
      exact Or.inr ⟨(i,j,⟨R,hR⟩),he,hs,hl,hg,hz⟩
    exact ⟨0,fun hn he => (h ⟨hn,he⟩).elim⟩
  choose c hc using H
  have h := (hn.and hz).mono fun x h => hc x h.1 h.2
  refine ⟨c,h.mono fun _ h => h.1,?_⟩
  rcases Ultrafilter.eventually_or.mp (h.mono fun _ h => h.2) with he|he
  · exact Or.inl he
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp he
  exact Or.inr ⟨δ,key i,hi⟩
theorem algebraic_form (n : ℕ) {z : X → ℂ} (hz : Algebraic (K F) n (germ F z)) : Form F z := by
  induction n generalizing z with
  | zero =>
    obtain ⟨q,hq,hd,he⟩ := hz
    have hn := derivative_nonzero hq he
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),Polynomial.derivative_C] at hn
    exact (hn rfl).elim
  | succ n ih =>
    obtain ⟨q,hq,hd,he⟩ := hz
    obtain ⟨a,ha⟩ := reading F q hd
    obtain ⟨c,hc,hk⟩ := clustered F (ha.nonzero hq hd) (ha.root he)
    have H (u : X → ℂ) (hu : germ F u ∈ IntermediateField.adjoin (K F) {germ F c}) : Form F u := by
      rcases ha.center hd (derivative_nonzero hq he) hc with he|he
      · rw [he,IntermediateField.adjoin_zero,IntermediateField.mem_bot] at hu
        obtain ⟨v,hv⟩ := hu
        exact rational_form F (hv ▸ v.property)
      exact ih (he.extension hu)
    have h₁ := H c (IntermediateField.mem_adjoin_simple_self _ _)
    have h₂ := fun i => H _ (ha.shift c i)
    rcases hk with h|⟨δ,k,h⟩
    · exact h₁.congr (h.mono fun _ h => h.symm)
    exact patch_form h₁ h₂ (scale_form h₂ k.i k.j) k.patch h
public abbrev Relation (α : Type) := Polynomial (CoeffRing α)
public def Relation.holds (q : Relation α) (p : α) (x : ℝ) (z : ℂ) :=
  let f := q.map (sample p x)
  f ≠ 0 ∧ f.eval z = 0
theorem relation_form (q : Relation α) (z : X → ℂ)
    (h : ∀ᶠ x in F.filter, q.holds (F.parameter x) (F.variableAt x) (z x)) : Form F z := by
  let hK := (lift F).codRestrict (K F) (lift_mem F)
  let Q := q.map hK
  let p := q.map (read F)
  have he (x) : p.map (point x) = q.map (sample (F.parameter x) (F.variableAt x)) := by
    unfold p
    rw [Polynomial.map_map]
    rfl
  have hp : p.map (germ F) = Q.map (into F) := by
    unfold p Q
    rw [Polynomial.map_map,Polynomial.map_map]
    rfl
  have hn : Q ≠ 0 := by
    intro h₀
    have hh (i : Fin (q.natDegree+1)) : ∀ᶠ x in F.filter, (p.map (point x)).coeff i.val = 0 := by
      have hc := congrArg (fun a => Polynomial.coeff a i.val) hp
      simp only [h₀,Polynomial.map_zero,Polynomial.coeff_zero,Polynomial.coeff_map] at hc
      exact ((germ_eq F).mp hc).mono fun _ h => by rw [Polynomial.coeff_map]; exact h
    obtain ⟨x,hx,hc⟩ := (h.and (eventually_all.mpr hh)).exists
    refine hx.1 ?_
    rw [← he,Polynomial.ext_iff]
    intro i
    rw [Polynomial.coeff_zero]
    by_cases hi : i < q.natDegree+1
    · exact hc ⟨i,hi⟩
    rw [he]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (Polynomial.natDegree_map_le.trans_lt (by omega))
  refine algebraic_form F q.natDegree ⟨Q,hn,Polynomial.natDegree_map_le,(compatible F hp z).mpr ?_⟩
  exact h.mono fun x h => by rw [he]; exact h.2
end Hilbert16.Interior.Base
end
end -- module Hilbert16.Interior.BaseAlgebraic
section -- module Hilbert16.Interior.BaseFinite
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Hilbert16.Interior.Base
variable {α X ι : Type} [Fintype ι]
public structure Chart (α ι : Type) [Fintype ι] (ε : ℝ) where
  index : Type
  [count : Fintype index]
  input : index → Term α
  lead : ι → Term α
  shape : (index → ℂ) → ι → ℂ
  center : index → ℂ
  radius : ℝ
  pos : 0 < radius
  normalized : shape center = 1
  analytic : AnalyticOnNhd ℝ shape (closedBall center radius)
  margin : ∀ y ∈ closedBall center radius, ∀ i, ‖shape y i-1‖ < ε
public instance {α ι : Type} [Fintype ι] {ε : ℝ} (C : Chart α ι ε) : Fintype C.index := C.count
variable {ε : ℝ}
public def Chart.args (A : Chart α ι ε) (p : α) (r τ : ℝ) (j : A.index) :=
  (A.input j).eval p r τ
public def Chart.fits (A : Chart α ι ε) (p : α) (x r : ℝ) (z : ι → ℂ) :=
  let τ := |x-r|
  let y := A.args p r τ
  y ∈ ball A.center (A.radius/2) ∧ ∀ i, z i = (A.lead i).eval p r τ * A.shape y i
theorem simultaneous (F : Setting α X) (z : X → ι → ℂ) (he : 0 < ε)
    (hz : ∀ i, Form F (fun x => z x i)) :
    ∃ A : Chart α ι ε, ∀ᶠ x in F.filter, A.fits (F.parameter x) (F.variableAt x) (F.reference x) (z x) := by
  unfold Form at hz
  choose t f b hf hb hx using hz
  let v := fun x i => f i x / b i
  let s (i : ι) : Term α := ⟨fun p r => (t i).coefficient p r * b i,(t i).weight⟩
  have hv (i) : Germ F (fun x => v x i) 1 := by
    simpa [v,div_eq_mul_inv,hb i] using (hf i).mul (Germ.const F (b i)⁻¹)
  obtain ⟨κ,inst,u,q,g,ht,hg,hn,hv⟩ := Germ.pi (z := v) (w := 1) hv
  have ha : ∀ᶠ y in 𝓝 q, AnalyticAt ℝ g y ∧ ∀ i, ‖g y i-1‖ < ε := by
    refine hg.eventually_analyticAt.and (eventually_all.mpr fun i => ?_)
    have hc := ((continuous_apply i).continuousAt.comp hg.continuousAt).tendsto
    have h : ∀ᶠ a in 𝓝 (g q i), ‖a-1‖ < ε := by
      rw [hn]
      simpa only [Pi.one_apply,← dist_eq_norm] using (show ∀ᶠ a in 𝓝 (1:ℂ), dist a 1 < ε from ball_mem_nhds (1:ℂ) he)
    exact hc.eventually h
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp ha
  have hD (y) (hy : y ∈ closedBall q (δ/2)) := hδ (closedBall_subset_ball (half_lt_self hd) hy)
  let A : Chart α ι ε := ⟨κ,u,s,g,q,δ/2,half_pos hd,hn,fun y h => (hD y h).1,fun y h => (hD y h).2⟩
  refine ⟨A,?_⟩
  filter_upwards [ht.eventually (ball_mem_nhds q (half_pos (half_pos hd))),hv,eventually_all.mpr hx]
    with x hy hv hx
  refine ⟨hy,fun i => ?_⟩
  change z x i = value F (s i) x * g (profile F u x) i
  rw [← hv,hx i]
  simp only [s,v,value,Term.eval]
  field_simp [hb i]
/-- Compactness for pointwise conditions with an arbitrary index set. -/
theorem finite_tests {τ : Type*} (test : τ → X → Prop)
    (h : ∀ F : Ultrafilter X, ∃ i, ∀ᶠ x in F, test i x) :
    ∃ I : Finset τ, ∀ x, ∃ i ∈ I, test i x := by
  classical
  by_contra! hn
  choose x hx using hn
  obtain ⟨U,hU⟩ := exists_ultrafilter_le (atTop : Filter (Finset τ))
  obtain ⟨i,hi⟩ := h (U.map x)
  change ∀ᶠ s in U, test i (x s) at hi
  obtain ⟨s,hs,hi⟩ := ((eventually_ge_atTop ({i}:Finset τ)).filter_mono hU |>.and hi).exists
  exact hx s i (hs (Finset.mem_singleton_self _)) hi
public def Covered (R : α → ℝ → (ι → ℂ) → Prop) (ε : ℝ) :=
  ∃ C : Finset (α → ℝ), C.Nonempty ∧ ∃ S : Finset (Chart α ι ε),
    ∀ p x r z, R p x z → x ≠ r → (∀ c ∈ C, |x-r| ≤ |x-c p|) → ∃ A ∈ S, A.fits p x r z
theorem covered (R : α → ℝ → (ι → ℂ) → Prop) (he : 0 < ε)
    (h : ∀ {X : Type} (F : Setting α X) (z : X → ι → ℂ),
      (∀ᶠ x in F.filter, R (F.parameter x) (F.variableAt x) (z x)) → ∀ i, Form F (fun x => z x i)) :
    Covered R ε := by
  classical
  let X := {v : α × ℝ × ℝ × (ι → ℂ) // R v.1 v.2.1 v.2.2.2 ∧ v.2.1 ≠ v.2.2.1}
  let p : X → α := fun v => v.val.1
  let x : X → ℝ := fun v => v.val.2.1
  let r : X → ℝ := fun v => v.val.2.2.1
  let z : X → ι → ℂ := fun v => v.val.2.2.2
  let T := (α → ℝ) ⊕ Chart α ι ε
  let test : T → X → Prop := Sum.elim
    (fun c y => ¬ |x y-r y| ≤ |x y-c (p y)|) (fun A y => A.fits (p y) (x y) (r y) (z y))
  have H (U : Ultrafilter X) : ∃ i, ∀ᶠ y in U, test i y := by
    by_cases hn : ∀ c : α → ℝ, ∀ᶠ y in U, |x y-r y| ≤ |x y-c (p y)|
    · let F : Setting α X := ⟨p,x,r,U,.of_forall fun y => y.property.2,hn⟩
      obtain ⟨A,hA⟩ := simultaneous F z he (h F z (.of_forall fun y => y.property.1))
      exact ⟨.inr A,hA⟩
    obtain ⟨c,hc⟩ := not_forall.mp hn
    exact ⟨.inl c,Ultrafilter.eventually_not.mpr hc⟩
  obtain ⟨I,hI⟩ := finite_tests test H
  let C := insert 0 (I.biUnion (Sum.elim (fun c => {c}) (fun _ => ∅)))
  let S := I.biUnion (Sum.elim (fun _ => ∅) (fun A => {A}))
  refine ⟨C,⟨0,Finset.mem_insert_self ..⟩,S,fun a b d v hv hd hc => ?_⟩
  obtain ⟨i,hi,ht⟩ := hI ⟨(a,b,d,v),hv,hd⟩
  cases i with
  | inl c => exact (ht (hc _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨.inl c,hi,Finset.mem_singleton_self _⟩)))).elim
  | inr A => exact ⟨A,Finset.mem_biUnion.mpr ⟨.inr A,hi,Finset.mem_singleton_self _⟩,ht⟩
theorem algebraic_preparation (q : ι → Relation α) (he : 0 < ε) :
    Covered (fun p x z => ∀ i, (q i).holds p x (z i)) ε :=
  covered _ he fun F z h i => relation_form F (q i) (fun x => z x i) (h.mono fun _ h => h i)
end Hilbert16.Interior.Base
end
end -- module Hilbert16.Interior.BaseFinite
section -- module Hilbert16.Interior.BaseInterval
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Hilbert16.Interior.Base
public def side (e : Bool) (r x : ℝ) := if e then x-r else r-x
theorem side_abs {e r x} (h : 0 < side e r x) : side e r x = |x-r| := by
  cases e
  · change 0 < r-x at h
    simp [side,abs_of_neg (show x-r < 0 by linarith)]
  change 0 < x-r at h
  simp [side,abs_of_pos h]
theorem side_analytic (e r x) : AnalyticAt ℝ (side e r) x := by
  cases e
  · exact analyticAt_const.sub analyticAt_id
  exact analyticAt_id.sub analyticAt_const
theorem side_exists {r x : ℝ} (h : x ≠ r) : ∃ e, 0 < side e r x := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨false,sub_pos.mpr h⟩
  exact ⟨true,sub_pos.mpr h⟩
variable {α ι : Type} [Fintype ι] {ε : ℝ}
theorem Term.at_pos (t : Term α) (p : α) (r : ℝ) {τ : ℝ} (h : 0 < τ) :
    AnalyticAt ℝ (t.eval p r) τ :=
  analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (Euler.analytic_power _ h))
theorem Term.between (t : Term α) (p : α) (r : ℝ) {w : ℂ} {δ a b c : ℝ}
    (ha : 0 < a) (hb : b ∈ Icc a c)
    (h₁ : dist (t.eval p r a) w < δ) (h₂ : dist (t.eval p r c) w < δ) :
    dist (t.eval p r b) w < δ := by
  let L : ℝ →ₗ[ℝ] ℂ := LinearMap.id.smulRight (t.coefficient p r)
  have hu (x) : L (x^(t.weight:ℝ)) = t.eval p r x := by simp [L,Term.eval,Complex.real_smul,mul_comm]
  let s := L ⁻¹' ball w δ
  have hs : s.OrdConnected := ((convex_ball w δ).linear_preimage L).ordConnected
  have hh (x) : x^(t.weight:ℝ) ∈ s ↔ dist (t.eval p r x) w < δ := by
    simp only [s,mem_preimage,mem_ball,hu]
  apply (hh _).mp
  rcases le_total 0 (t.weight:ℝ) with h|h
  · exact hs.out ((hh _).mpr h₁) ((hh _).mpr h₂)
      ⟨Real.rpow_le_rpow ha.le hb.1 h,Real.rpow_le_rpow (ha.trans_le hb.1).le hb.2 h⟩
  exact hs.out ((hh _).mpr h₂) ((hh _).mpr h₁)
    ⟨Real.rpow_le_rpow_of_nonpos (ha.trans_le hb.1) hb.2 h,Real.rpow_le_rpow_of_nonpos ha hb.1 h⟩
namespace Chart
variable (A : Chart α ι ε) (p : α) (r : ℝ)
public def domain := {τ : ℝ | 0 < τ ∧ A.args p r τ ∈ ball A.center (A.radius/2)}
theorem connected_domain : (A.domain p r).OrdConnected := by
  refine ⟨fun a ha c hc b hb => ⟨ha.1.trans_le hb.1,?_⟩⟩
  let h := half_pos A.pos
  exact (dist_pi_lt_iff h).mpr fun i => (A.input i).between p r ha.1 hb
    ((dist_pi_lt_iff h).mp ha.2 i) ((dist_pi_lt_iff h).mp hc.2 i)
public def base (e : Bool) := side e r ⁻¹' A.domain p r
theorem connected_base (e : Bool) : (A.base p r e).OrdConnected := by
  refine ⟨fun a ha c hc b hb => ?_⟩
  cases e
  · exact (A.connected_domain p r).out hc ha ⟨sub_le_sub_left hb.2 r,sub_le_sub_left hb.1 r⟩
  exact (A.connected_domain p r).out ha hc ⟨sub_le_sub_right hb.1 r,sub_le_sub_right hb.2 r⟩
public def formula (τ : ℝ) (i : ι) := (A.lead i).eval p r τ * A.shape (A.args p r τ) i
theorem analytic_formula : AnalyticOnNhd ℝ (A.formula p r) (A.domain p r) := by
  intro τ h
  have hu : AnalyticAt ℝ (A.args p r) τ := AnalyticAt.pi fun i => (A.input i).at_pos p r h.1
  have hr := (A.analytic _ (ball_subset_closedBall (ball_subset_ball (half_le_self A.pos.le) h.2))).comp hu
  exact AnalyticAt.pi fun i => ((A.lead i).at_pos p r h.1).mul
    (((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).analyticAt _).comp hr)
public def branch (e : Bool) (x : ℝ) := A.formula p r (side e r x)
theorem analytic_branch (e : Bool) : AnalyticOnNhd ℝ (A.branch p r e) (A.base p r e) :=
  fun x hx => (A.analytic_formula p r _ hx).comp (side_analytic e r x)
theorem branch_zero (he : ε ≤ 1) (e : Bool) {x : ℝ} (hx : x ∈ A.base p r e) (i : ι) :
    A.branch p r e x i = 0 ↔ (A.lead i).coefficient p r = 0 := by
  have hu := A.margin _ (ball_subset_closedBall (ball_subset_ball (half_le_self A.pos.le) hx.2)) i
  have hp : A.shape (A.args p r (side e r x)) i ≠ 0 := by
    intro h
    rw [h,zero_sub,norm_neg,norm_one] at hu
    exact hu.not_ge he
  have hh := (Real.rpow_pos_of_pos hx.1 ((A.lead i).weight:ℝ)).ne'
  simp [branch,formula,Term.eval,hp,hh]
end Chart
end Hilbert16.Interior.Base
end
end -- module Hilbert16.Interior.BaseInterval
section -- module Hilbert16.Interior.BaseBranch
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Base
variable {α ι : Type} [Fintype ι] {ε : ℝ}
public structure Label (α ι : Type) [Fintype ι] (ε : ℝ) where
  center : α → ℝ
  direction : Bool
  chart : Chart α ι ε
public def Label.region (A : Label α ι ε) (p : α) := A.chart.base p (A.center p) A.direction
public def Label.run (A : Label α ι ε) (p : α) := A.chart.branch p (A.center p) A.direction
public def Rigid (R : α → ℝ → (ι → ℂ) → Prop) (p : α) (I : Set ℝ) :=
  ∀ f : ℝ → ι → ℂ, AnalyticOnNhd ℝ f I →
    (∀ i x, x ∈ I → ∀ y, y ∈ I → (f x i = 0 ↔ f y i = 0)) →
    ∀ x ∈ I, (∃ᶠ y in 𝓝[≠] x, R p y (f y)) → ∀ y ∈ I, R p y (f y)
public structure Library (α ι : Type) [Fintype ι] (ε : ℝ) where
  size : ℕ
  label : Fin size → Label α ι ε
  bound : ℕ
  cuts : α → Finset ℝ
  card : ∀ p, (cuts p).card ≤ bound
  splits : ∀ i p, Projection.Splits (cuts p) ((label i).region p)
variable {R : α → ℝ → (ι → ℂ) → Prop}
public def Library.covers (L : Library α ι ε) (R : α → ℝ → (ι → ℂ) → Prop) :=
  ∀ p x z, R p x z → x ∉ L.cuts p → ∃ i, x ∈ (L.label i).region p ∧ (L.label i).run p x = z
theorem Covered.library (h : Covered R ε) : ∃ L : Library α ι ε, L.covers R := by
  classical
  obtain ⟨C,hC,S,hS⟩ := h
  let T := ↥C × Bool × ↥S
  let k := Fintype.card T
  let e := Fintype.equivFin T
  let label : Fin k → Label α ι ε := fun i =>
    ⟨(e.symm i).1.val,(e.symm i).2.1,(e.symm i).2.2.val⟩
  let E (p i) := (label i).region p
  let edge (p i) : Finset ℝ := {sInf (E p i),sSup (E p i)}
  let B (p) := C.image (fun c => c p) ∪ Finset.univ.biUnion (edge p)
  have hb (p) : (B p).card ≤ C.card+k*2 := by
    refine (Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le ?_)
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ : Fin k, 2 := Finset.sum_le_sum fun _ _ => Finset.card_insert_le ..
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hs (i p) : Projection.Splits (B p) (E p i) := by
    have hh : Projection.Splits (edge p i) (E p i) := Projection.interval ((label i).chart.connected_base _ _ _)
    have he : edge p i ⊆ B p := fun _ hx =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hx⟩)
    exact fun {I} hi hI => hh.mono he hi hI
  refine ⟨⟨k,label,_,B,hb,hs⟩,fun p x z hz hx => ?_⟩
  obtain ⟨c,hc,hn⟩ := Finset.exists_min_image C (fun c => |x-c p|) hC
  have hr : x ≠ c p := fun he => hx (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c,hc,he.symm⟩))
  obtain ⟨A,hA,hu,hz⟩ := hS p x (c p) z hz hr hn
  obtain ⟨d,hd⟩ := side_exists hr
  let i := e (⟨c,hc⟩,d,⟨A,hA⟩)
  have he : label i = ⟨c,d,A⟩ := by simp [label,i]
  refine ⟨i,?_⟩
  change x ∈ (label i).region p ∧ (label i).run p x = z
  rw [he]
  change (0 < side d (c p) x ∧ A.args p (c p) (side d (c p) x) ∈ _) ∧
    A.formula p (c p) (side d (c p) x) = z
  refine ⟨⟨hd,?_⟩,?_⟩
  · rw [side_abs hd]; exact hu
  rw [side_abs hd]
  exact (funext hz).symm
variable {L : Library α ι ε} {p : α} {I : Set ℝ}
theorem Library.branch (he : ε ≤ 1) (h : L.covers R) (ho : IsOpen I) (hi : I.OrdConnected)
    (hn : I.Nonempty) (hs : ∀ x ∈ I, x ∉ L.cuts p) (hr : Rigid R p I)
    (ht : ∀ x ∈ I, ∃ z, R p x z) :
    ∃ i, I ⊆ (L.label i).region p ∧ ∀ x ∈ I, R p x ((L.label i).run p x) := by
  obtain ⟨x,hx⟩ := hn
  have hf : ∃ᶠ y in 𝓝[≠] x, ∃ i, y ∈ I ∧ y ∈ (L.label i).region p ∧ R p y ((L.label i).run p y) := by
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)] with y hy
    obtain ⟨z,hz⟩ := ht y hy
    obtain ⟨i,hi,rfl⟩ := h p y z hz (hs y hy)
    exact ⟨i,hy,hi,hz⟩
  obtain ⟨i,hi'⟩ := frequently_exists.mp hf
  obtain ⟨y,hy,hj,_⟩ := hi'.exists
  have hA : I ⊆ (L.label i).region p := fun t ht => (L.splits i p hi hs y hy t ht).mp hj
  refine ⟨i,hA,hr _ (fun _ h => (L.label i).chart.analytic_branch _ _ _ _ (hA h)) ?_ x hx
    (hi'.mono fun _ h => h.2.2)⟩
  exact fun j _ hu _ hv => ((L.label i).chart.branch_zero _ _ he _ (hA hu) j).trans
    ((L.label i).chart.branch_zero _ _ he _ (hA hv) j).symm
theorem Library.tracks (he : ε ≤ 1) (h : L.covers R) (ho : IsOpen I) (hi : I.OrdConnected)
    (hn : I.Nonempty) (hs : ∀ x ∈ I, x ∉ L.cuts p) {f : ℝ → ι → ℂ}
    (hf : AnalyticOnNhd ℝ f I) (ht : ∀ x ∈ I, R p x (f x)) :
    ∃ i, I ⊆ (L.label i).region p ∧ EqOn ((L.label i).run p) f I := by
  let R' := fun a x z => R a x z ∧ z = f x
  have hh : L.covers R' := fun _ _ _ h' => h _ _ _ h'.1
  have hr : Rigid R' p I := by
    intro g hg _ x hx h y hy
    have he := hg.eqOn_of_preconnected_of_frequently_eq hf hi.isPreconnected hx (h.mono fun _ h => h.2)
    exact ⟨(he hy).symm ▸ ht _ hy,he hy⟩
  obtain ⟨i,hi,hf⟩ := Library.branch he hh ho hi hn hs hr (fun x hx => ⟨f x,ht _ hx,rfl⟩)
  exact ⟨i,hi,fun _ h => (hf _ h).2⟩
end Hilbert16.Interior.Base
end
end -- module Hilbert16.Interior.BaseBranch
section -- module Hilbert16.Interior.BaseClosure
noncomputable section
open Set Filter
namespace Hilbert16.Interior.Base
variable {α X : Type} (F : Setting α X)
public abbrev closure := algebraicClosure (K F) (FieldAt F)
public def ring : Subring (X → ℂ) := ((closure F).toSubfield.toSubring).comap (germ F)
theorem integral_iff (u : X → ℂ) : u ∈ ring F ↔ IsIntegral (K F) (germ F u) := by
  change germ F u ∈ closure F ↔ _
  exact mem_algebraicClosure_iff.trans ⟨IsAlgebraic.isIntegral,IsIntegral.isAlgebraic⟩
theorem mem_form {u : X → ℂ} (h : u ∈ ring F) : Form F u := by
  obtain ⟨q,hq,he⟩ := ((integral_iff F u).mp h).isAlgebraic
  exact algebraic_form F q.natDegree ⟨q,hq,le_rfl,he⟩
theorem read_mem (q : CoeffRing α) : read F q ∈ ring F :=
  (closure F).algebraMap_mem ⟨lift F q,lift_mem F q⟩
theorem parameter_mem (a : α → ℂ) : (fun x => a (F.parameter x)) ∈ ring F := by
  convert read_mem F (Polynomial.C a) using 1
  ext x
  simp [read,sample]
theorem variable_mem : (fun x => (F.variableAt x:ℂ)) ∈ ring F := by
  convert read_mem F Polynomial.X using 1
  ext x
  simp [read,sample]
variable {F} {u v : X → ℂ}
theorem congr_mem (hu : u ∈ ring F) (he : ∀ᶠ x in F.filter, u x = v x) : v ∈ ring F := by
  rw [integral_iff,← (germ_eq F).mpr he,← integral_iff]
  exact hu
theorem branch_mem {ι : Type} [Finite ι] {u : ι → X → ℂ} (h : ∀ i, u i ∈ ring F)
    (he : ∀ᶠ x in F.filter, ∃ i, u i x = v x) : v ∈ ring F := by
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp he
  exact congr_mem (h i) hi
theorem inv_mem (h : u ∈ ring F) : u⁻¹ ∈ ring F := (closure F).inv_mem h
theorem div_mem (h : u ∈ ring F) (k : v ∈ ring F) : u/v ∈ ring F := (closure F).div_mem h k
theorem of_pow {n : ℕ} (hn : 0 < n) (h : u^n ∈ ring F) : u ∈ ring F := by
  apply (integral_iff F _).mpr
  apply IsIntegral.of_pow hn
  rw [← map_pow]
  exact (integral_iff F _).mp h
open Scalar
theorem roots_mem {m : ℕ} {a : X → Coeff m} (ha : ∀ i, (fun x => a x i) ∈ ring F)
    (hn : ∀ᶠ x in F.filter, a x ≠ 0) (hz : ∀ᶠ x in F.filter, poly (a x) (u x) = 0) : u ∈ ring F := by
  let M := closure F
  let c : Fin (m+1) → M := fun i => ⟨germ F (fun x => a x i),ha i⟩
  let q := ∑ i, Polynomial.C (c i)*Polynomial.X^i.val
  have hq : q ≠ 0 := by
    intro h
    have he (i : Fin (m+1)) : c i = 0 := by
      have he := congrArg (fun p : Polynomial M => p.coeff i.val) h
      simpa [q,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,Fin.val_inj] using he
    have he' (i : Fin (m+1)) : ∀ᶠ x in F.filter, a x i = 0 :=
      (germ_eq F).mp (congrArg Subtype.val (he i))
    obtain ⟨_,hn,he'⟩ := (hn.and (eventually_all.mpr he')).exists
    exact hn (funext he')
  have he : (fun x => poly (a x) (u x)) = ∑ i : Fin (m+1), (fun x => a x i)*u^i.val := by
    ext x
    simp [poly,Finset.sum_apply]
  have h₀ : germ F (fun x => poly (a x) (u x)) = 0 := (germ_eq F).mpr hz
  simp only [he,map_sum,map_mul,map_pow] at h₀
  have hi : IsAlgebraic M (germ F u) := by
    refine ⟨q,hq,?_⟩
    simp only [q,map_sum,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
    exact h₀
  exact (integral_iff F _).mpr (isIntegral_trans (germ F u) hi.isIntegral)
end Hilbert16.Interior.Base
end
end -- module Hilbert16.Interior.BaseClosure
section -- module Hilbert16.Interior.BaseReal
noncomputable section
open Set Filter
open scoped ComplexConjugate
namespace Hilbert16.Interior.Base
variable {α X : Type} (F : Setting α X)
public def conjugate : FieldAt F →+* FieldAt F where
  toFun := Filter.Germ.map (starRingEnd ℂ)
  map_one' := (germ_eq F).mpr (.of_forall fun _ => map_one (starRingEnd ℂ))
  map_zero' := (germ_eq F).mpr (.of_forall fun _ => map_zero (starRingEnd ℂ))
  map_mul' a b := Filter.Germ.inductionOn₂ a b fun _ _ =>
    (germ_eq F).mpr (.of_forall fun _ => map_mul (starRingEnd ℂ) _ _)
  map_add' a b := Filter.Germ.inductionOn₂ a b fun _ _ =>
    (germ_eq F).mpr (.of_forall fun _ => map_add (starRingEnd ℂ) _ _)
public def bar : (α → ℂ) →+* (α → ℂ) :=
  RingHom.pi fun p => (starRingEnd ℂ).comp (Pi.evalRingHom (fun _ : α => ℂ) p)
theorem conjugate_lift (q : CoeffRing α) : conjugate F (lift F q) = lift F (q.map bar) := by
  apply (germ_eq F).mpr
  refine .of_forall fun x => ?_
  let h := Pi.evalRingHom (fun _ : α => ℂ) (F.parameter x)
  change conj (q.eval₂ h (F.variableAt x)) = (q.map bar).eval₂ h (F.variableAt x)
  rw [Polynomial.hom_eval₂,Polynomial.eval₂_map,Complex.conj_ofReal]
  rfl
theorem conjugate_rational {a : FieldAt F} (ha : a ∈ K F) : conjugate F a ∈ K F := by
  obtain ⟨p,q,_,rfl⟩ := ha
  rw [map_div₀,conjugate_lift,conjugate_lift]
  exact (K F).div_mem (lift_mem F _) (lift_mem F _)
variable {F} {u : X → ℂ}
theorem conjugate_mem (h : u ∈ ring F) : (fun x => conj (u x)) ∈ ring F := by
  let φ := ((conjugate F).comp (into F)).codRestrict (K F) (fun a => conjugate_rational F a.property)
  apply (integral_iff F _).mpr
  exact IsIntegral.map_of_comp_eq φ (conjugate F) rfl ((integral_iff F _).mp h)
theorem real_mem (h : u ∈ ring F) : (fun x => ((u x).re:ℂ)) ∈ ring F := by
  obtain h := div_mem ((ring F).add_mem h (conjugate_mem h)) (parameter_mem F (fun _ => 2))
  refine congr_mem h (.of_forall fun x => ?_)
  simp [Complex.add_conj]
theorem imaginary_mem (h : u ∈ ring F) : (fun x => ((u x).im:ℂ)) ∈ ring F := by
  obtain h := real_mem ((ring F).mul_mem h (parameter_mem F (fun _ => -Complex.I)))
  exact congr_mem h (.of_forall fun x => by simp [Complex.mul_re])
theorem modulus_mem (h : u ∈ ring F) : (fun x => (‖u x‖:ℂ)) ∈ ring F := by
  refine of_pow (n := 2) (by omega) (congr_mem ((ring F).mul_mem h (conjugate_mem h)) ?_)
  exact .of_forall fun _ => by simp [Complex.mul_conj,← Complex.sq_norm]
theorem intPower_mem (h : u ∈ ring F) (n : ℤ) : (fun x => u x^n) ∈ ring F := by
  cases n with
  | ofNat n => exact (ring F).pow_mem h n
  | negSucc n => exact inv_mem ((ring F).pow_mem h (n+1))
theorem absPower_mem (h : u ∈ ring F) (q : ℚ) : (fun x => power q (u x)) ∈ ring F := by
  refine of_pow q.den_pos (congr_mem (intPower_mem (modulus_mem h) q.num) (.of_forall fun x => ?_))
  have hn : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  simp only [Pi.pow_apply,power,← Complex.ofReal_pow,← Complex.ofReal_zpow,
    ← Real.rpow_mul_natCast (norm_nonneg _),Rat.cast_def,div_mul_cancel₀ _ hn,Real.rpow_intCast]
end Hilbert16.Interior.Base
end
end -- module Hilbert16.Interior.BaseReal
section -- module Hilbert16.Interior.PoleFactor
noncomputable section
open Set
namespace Hilbert16.Interior.Poles
open Scalar
variable {m : ℕ}
private theorem roots_list (f : Polynomial ℂ) (n : ℕ) (hn : f.natDegree = n) :
    ∃ u : Fin n → ℂ, ∀ y, f.eval y = f.leadingCoeff * ∏ i, (y-u i) := by
  have h := IsAlgClosed.splits f
  let l := f.roots.toList
  have he : n = l.length := by simp [← hn,l,h.natDegree_eq_card_roots]
  rw [he]
  refine ⟨l.get,fun y => ?_⟩
  rw [h.eval_eq_prod_roots,← Multiset.coe_toList f.roots]
  change _ * (l.map (fun z => y-z)).prod = _
  have hi : l.map (fun z => y-z) = List.ofFn (fun i => y-l.get i) := by
    conv_lhs => rw [← List.ofFn_get l,List.map_ofFn]
    rfl
  rw [hi,List.prod_ofFn]
theorem coeff (a : Coeff m) (i : Fin (m+1)) : (algebraic a).coeff i.val = a i := by
  simp [algebraic,Polynomial.finsetSum_coeff,Fin.val_inj]
public def index (k : Fin (m+1)) (i : Fin k.val) := Fin.castLT i (i.isLt.trans k.isLt)
public structure ListAt (a b : Coeff m) (k : Fin (m+1)) : Prop where
  nonzero : a k ≠ 0
  factor : ∀ y, poly a y = a k * ∏ i : Fin k.val, (y-b (index k i))
  pad : ∀ i, k ≤ i → b i = 0
theorem factorization {a : Coeff m} (ha : a ≠ 0) : ∃ b k, ListAt a b k := by
  have hh : algebraic a ≠ 0 := by
    intro h
    exact ha (funext fun i => by simp [← coeff a i,h])
  let k : Fin (m+1) := ⟨(algebraic a).natDegree,Nat.lt_succ_of_le (algebraic_degree a)⟩
  obtain ⟨u,hu⟩ := roots_list (algebraic a) _ (show _ = k.val from rfl)
  let b : Coeff m := fun i => if h : i.val < k.val then u ⟨i.val,h⟩ else 0
  have hc : (algebraic a).leadingCoeff = a k := coeff a k
  have he (i) : b (index k i) = u i := by unfold b; rw [dif_pos (show (index k i).val < k.val from i.isLt)]; rfl
  refine ⟨b,k,?_,?_,?_⟩
  · rw [← hc]; exact Polynomial.leadingCoeff_ne_zero.mpr hh
  · intro y; simpa only [algebraic_eval,hc,he] using hu y
  intro i hi
  exact dif_neg (show ¬ i.val < k.val from not_lt.mpr hi)
theorem ListAt.root {a b : Coeff m} {k : Fin (m+1)} (h : ListAt a b k)
    {i : Fin (m+1)} (hi : i < k) : poly a (b i) = 0 := by
  rw [h.factor]
  let j : Fin k.val := ⟨i.val,hi⟩
  have he : ∏ t : Fin k.val, (b i-b (index k t)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  rw [he,mul_zero]
open Filter Base
theorem roots {α X : Type} {F : Setting α X} {a b : X → Coeff m}
    (ha : ∀ i, (fun x => a x i) ∈ ring F) (h : ∀ᶠ x in F.filter, ∃ k, ListAt (a x) (b x) k)
    (i : Fin (m+1)) : (fun x => b x i) ∈ ring F := by
  obtain ⟨k,hk⟩ := Ultrafilter.eventually_exists_iff.mp h
  by_cases hi : i < k
  · refine roots_mem ha (hk.mono fun _ h he => h.nonzero (congrFun he k)) (hk.mono fun _ h => h.root hi)
  exact congr_mem (ring F).zero_mem (hk.mono fun _ h => (h.pad i (le_of_not_gt hi)).symm)
end Hilbert16.Interior.Poles
end
end -- module Hilbert16.Interior.PoleFactor
section -- module Hilbert16.Interior.PoleSlots
noncomputable section
open Set Filter
namespace Hilbert16.Interior.Poles
open Scalar Base
variable {α X : Type} {F : Setting α X} {m : ℕ}
theorem shift_mem {a : X → Coeff m} {u : X → ℂ} (ha : ∀ i, (fun x => a x i) ∈ ring F)
    (hu : u ∈ ring F) (j : Fin (m+1)) : (fun x => shift (a x) (u x) j) ∈ ring F := by
  have he : (fun x => shift (a x) (u x) j) =
      ∑ i : Fin (m+1), (fun x => a x i)*(i.val.choose j.val : X → ℂ)*u^(i.val-j.val) := by
    ext x
    simp [shift,Finset.sum_apply]
  rw [he]
  exact (ring F).sum_mem fun i _ =>
    (ring F).mul_mem ((ring F).mul_mem (ha i) (natCast_mem _ _)) ((ring F).pow_mem hu _)
theorem analytic_project {ι : Type} [Fintype ι] {a : ℝ → ι → ℂ} {x : ℝ}
    (h : AnalyticAt ℝ a x) (i : ι) : AnalyticAt ℝ (fun y => a y i) x :=
  ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).analyticAt _).comp h
theorem analytic_shift {a : ℝ → Coeff m} {z : ℝ → ℂ} {x : ℝ} (ha : AnalyticAt ℝ a x)
    (hz : AnalyticAt ℝ z x) (i : Fin (m+1)) : AnalyticAt ℝ (fun t => shift (a t) (z t) i) x := by
  unfold shift
  apply Finset.analyticAt_fun_sum
  exact fun j _ => ((analytic_project ha j).mul analyticAt_const).mul (hz.pow _)
theorem analytic_poly {a : ℝ → Coeff m} {x : ℝ} (ha : AnalyticAt ℝ a x) (y : ℂ) :
    AnalyticAt ℝ (fun t => poly (a t) y) x :=
  Finset.analyticAt_fun_sum _ fun i _ => (analytic_project ha i).mul analyticAt_const
theorem analytic_product {a b : ℝ → Coeff m} {x : ℝ} (ha : AnalyticAt ℝ a x)
    (hb : AnalyticAt ℝ b x) (y : ℂ) (k : Fin (m+1)) :
    AnalyticAt ℝ (fun t => a t k * ∏ i : Fin k.val, (y-b t (index k i))) x :=
  (analytic_project ha k).mul (Finset.analyticAt_fun_prod _
    fun i _ => analyticAt_const.sub (analytic_project hb (index k i)))
public inductive Slot (m : ℕ)
  | coeff (i : Fin (m+1))
  | root (i : Fin (m+1))
  | jet (i j : Fin (m+1))
  deriving Fintype
public abbrev Tuple (m : ℕ) := Slot m → ℂ
public def slots (a b : Coeff m) : Tuple m
  | .coeff i => a i
  | .root i => b i
  | .jet i j => shift a (b i) j
public def Tuple.coeffs (t : Tuple m) (i) := t (.coeff i)
public def Tuple.roots (t : Tuple m) (i) := t (.root i)
public def Valid (a : Coeff m) (t : Tuple m) (k : Option (Fin (m+1))) :=
  t = slots a t.roots ∧ match k with
  | none => a = 0 ∧ t.roots = 0
  | some n => ListAt a t.roots n
theorem Valid.exists (a : Coeff m) : ∃ t k, Valid a t k := by
  by_cases h : a = 0
  · exact ⟨slots a 0,none,rfl,h,rfl⟩
  obtain ⟨b,k,hk⟩ := factorization h
  exact ⟨slots a b,some k,rfl,hk⟩
public def Relations (R : α → ℝ → Coeff m → Prop) (p : α) (x : ℝ) (t : Tuple m) :=
  R p x t.coeffs ∧ ∃ k, Valid t.coeffs t k
public def AlgebraicData {ι : Type} (R : α → ℝ → (ι → ℂ) → Prop) :=
  ∀ {X : Type} (F : Setting α X) (z : X → ι → ℂ),
    (∀ᶠ x in F.filter, R (F.parameter x) (F.variableAt x) (z x)) → ∀ i, (fun x => z x i) ∈ ring F
theorem AlgebraicData.cover {ι : Type} [Fintype ι] {R : α → ℝ → (ι → ℂ) → Prop}
    (h : AlgebraicData R) {ε : ℝ} (he : 0 < ε) : Covered R ε :=
  covered R he fun F z hz i => mem_form F (h F z hz i)
theorem AlgebraicData.relations {R : α → ℝ → Coeff m → Prop} (h : AlgebraicData R) :
    AlgebraicData (Relations R) := by
  intro X F t ht
  let a := fun x => Tuple.coeffs (t x)
  let b := fun x => Tuple.roots (t x)
  have ha := h F a (ht.mono fun _ h => h.1)
  obtain ⟨k,hk⟩ := Ultrafilter.eventually_exists_iff.mp (ht.mono fun _ h => h.2)
  have hb (i) : (fun x => b x i) ∈ ring F := by
    cases k with
    | none => exact congr_mem (ring F).zero_mem (hk.mono fun _ h => (congrFun h.2.2 i).symm)
    | some k => exact roots ha (hk.mono fun _ h => ⟨k,h.2⟩) i
  intro i
  cases i with
  | coeff i => exact ha i
  | root i => exact hb i
  | jet i j => exact congr_mem (shift_mem ha (hb i) j) (hk.mono fun _ h => (congrFun h.1 (.jet i j)).symm)
end Hilbert16.Interior.Poles
end
end -- module Hilbert16.Interior.PoleSlots
section -- module Hilbert16.Interior.PoleBranch
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Poles
open Scalar Base
variable {α : Type} {m : ℕ} {I : Set ℝ} {a : ℝ → Coeff m}
theorem Valid.propagate {f : ℝ → Tuple m} {k : Option (Fin (m+1))} {x : ℝ}
    (ha : AnalyticOnNhd ℝ a I) (hf : AnalyticOnNhd ℝ f I)
    (hn : ∀ i x, x ∈ I → ∀ y, y ∈ I → (f x i = 0 ↔ f y i = 0))
    (ho : IsOpen I) (hi : I.OrdConnected) (hx : x ∈ I) (hv : ∃ᶠ y in 𝓝[≠] x, Valid (a y) (f y) k) :
    ∀ y ∈ I, Valid (a y) (f y) k := by
  let b := fun y => (f y).roots
  have hb : AnalyticOnNhd ℝ b I := fun _ h => AnalyticAt.pi fun j => analytic_project (hf _ h) (.root j)
  have hs : AnalyticOnNhd ℝ (fun y => slots (a y) (b y)) I := by
    intro y hy
    refine AnalyticAt.pi fun j => ?_
    cases j with
    | coeff i => exact analytic_project (ha y hy) i
    | root i => exact analytic_project (hb y hy) i
    | jet i j => exact analytic_shift (ha y hy) (analytic_project (hb y hy) i) j
  have he := hf.eqOn_of_preconnected_of_frequently_eq hs hi.isPreconnected hx (hv.mono fun _ h => h.1)
  obtain ⟨v,hv',hv''⟩ := (hv.and_eventually (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx))).exists
  have he' (j : Fin (m+1)) (y) (hy : y ∈ I) : f y (.coeff j) = a y j := congrFun (he hy) _
  intro y hy
  refine ⟨he hy,?_⟩
  cases k with
  | none =>
    constructor
    · refine funext fun i => (he' i y hy).symm.trans ((hn (.coeff i) _ hv'' _ hy).mp ?_)
      simp [he' i v hv'',hv'.2.1]
    exact funext fun i => (hn (.root i) _ hv'' _ hy).mp (congrFun hv'.2.2 i)
  | some k =>
    have heq : (a v k = 0 ↔ a y k = 0) := by simpa [he' k v hv'',he' k y hy] using hn (.coeff k) _ hv'' _ hy
    refine ⟨heq.not.mp hv'.2.nonzero,fun z => ?_,fun i hi => (hn (.root i) _ hv'' _ hy).mp (hv'.2.pad i hi)⟩
    have h₁ : AnalyticOnNhd ℝ (fun t => poly (a t) z) I := fun _ h => analytic_poly (ha _ h) z
    have h₂ : AnalyticOnNhd ℝ (fun t => a t k*∏ i : Fin k.val, (z-b t (index k i))) I :=
      fun _ h => analytic_product (ha _ h) (hb _ h) z k
    exact h₁.eqOn_of_preconnected_of_frequently_eq h₂ hi.isPreconnected hx
      (hv.mono fun _ h => h.2.factor z) hy
variable {R : α → ℝ → Coeff m → Prop} {ε : ℝ} {L : Library α (Slot m) ε} {p : α}
theorem select (he : ε ≤ 1) (h : L.covers (Relations R)) (ho : IsOpen I) (hi : I.OrdConnected)
    (hn : I.Nonempty) (hs : ∀ x ∈ I, x ∉ L.cuts p)
    (ha : AnalyticOnNhd ℝ a I) (ht : ∀ x ∈ I, R p x (a x)) :
    ∃ i k, I ⊆ (L.label i).region p ∧ ∀ x ∈ I, Valid (a x) ((L.label i).run p x) k := by
  obtain ⟨x,hx⟩ := hn
  have hf : ∃ᶠ y in 𝓝[≠] x, ∃ i k,
      y ∈ I ∧ y ∈ (L.label i).region p ∧ Valid (a y) ((L.label i).run p y) k := by
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)] with y hy
    obtain ⟨t,k,hk⟩ := Valid.exists (a y)
    have he : t.coeffs = a y := congrArg Tuple.coeffs hk.1
    obtain ⟨i,hi,rfl⟩ := h p y t (show Relations R p y t from by rw [Relations,he]; exact ⟨ht y hy,k,hk⟩) (hs y hy)
    exact ⟨i,k,hy,hi,hk⟩
  obtain ⟨i,hi'⟩ := frequently_exists.mp hf
  obtain ⟨k,hk⟩ := frequently_exists.mp hi'
  obtain ⟨y,hy,hj,_⟩ := hk.exists
  have hA : I ⊆ (L.label i).region p := fun t ht => (L.splits i p hi hs y hy t ht).mp hj
  refine ⟨i,k,hA,Valid.propagate ha (fun _ h => (L.label i).chart.analytic_branch _ _ _ _ (hA h))
    ?_ ho hi hx (hk.mono fun _ h => h.2.2)⟩
  exact fun j _ hu _ hv => ((L.label i).chart.branch_zero _ _ he _ (hA hu) j).trans
    ((L.label i).chart.branch_zero _ _ he _ (hA hv) j).symm
public structure Motion (a b : ℝ → Coeff m) (k : Fin (m+1)) (I : Set ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ b I
  factor : ∀ x ∈ I, ListAt (a x) (b x) k
  jet : ∀ i j x, x ∈ I → ∀ y, y ∈ I → (shift (a x) (b x i) j = 0 ↔ shift (a y) (b y i) j = 0)
theorem branches (h : AlgebraicData R) :
    ∃ n, ∀ p, ∃ S : Finset ℝ, S.card ≤ n ∧
      ∀ (I : Set ℝ) (a : ℝ → Coeff m), IsOpen I → I.OrdConnected → (∀ x ∈ I, x ∉ S) →
        AnalyticOnNhd ℝ a I → (∀ x ∈ I, R p x (a x)) →
        (∀ x ∈ I, a x = 0) ∨ ∃ b k, Motion a b k I := by
  obtain ⟨L,hL⟩ := (AlgebraicData.cover (R := Relations R) (fun {_} F z => h.relations F z) zero_lt_one).library
  refine ⟨L.bound,fun p => ⟨L.cuts p,L.card p,fun I a ho hi hs ha ht => ?_⟩⟩
  by_cases hn : I.Nonempty
  swap
  · exact Or.inl fun x hx => (hn ⟨x,hx⟩).elim
  obtain ⟨i,k,hA,hk⟩ := select le_rfl hL ho hi hn hs ha ht
  cases k with
  | none => exact Or.inl fun _ h => (hk _ h).2.1
  | some k =>
    let A := L.label i
    let b := fun x => Tuple.roots (A.run p x)
    have hh : AnalyticOnNhd ℝ (A.run p) I := fun _ h => A.chart.analytic_branch _ _ _ _ (hA h)
    refine Or.inr ⟨b,k,fun _ h => AnalyticAt.pi (fun i => analytic_project (hh _ h) (.root i)),
      fun _ h => (hk _ h).2,fun i j x hx y hy => ?_⟩
    have hu (x) (hx : x ∈ I) : A.run p x (.jet i j) = shift (a x) (b x i) j :=
      congrFun (hk x hx).1 _
    rw [← hu x hx,← hu y hy]
    exact (A.chart.branch_zero _ _ le_rfl _ (hA hx) _).trans (A.chart.branch_zero _ _ le_rfl _ (hA hy) _).symm
end Hilbert16.Interior.Poles
end
end -- module Hilbert16.Interior.PoleBranch
section -- module Hilbert16.Interior.PoleSpeed
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Poles
open Scalar Base
variable {m : ℕ} {a b : ℝ → Coeff m} {k : Fin (m+1)} {I : Set ℝ}
private theorem coefficient_identity (i j : ℕ) :
    i.choose j * (i-j) = i.choose (j+1)*(j+1) := by
  cases i with
  | zero => simp
  | succ i =>
    rw [← Nat.choose_mul_succ_eq,mul_comm,Nat.add_one_mul_choose_eq]
theorem derivative_shift {x : ℝ} {da : Coeff m} {z : ℝ → ℂ} {v : ℂ}
    (ha : ∀ i, HasDerivAt (fun x => a x i) (da i) x) (hz : HasDerivAt z v x)
    (j : Fin m) :
    HasDerivAt (fun x => shift (a x) (z x) j.castSucc)
      (shift da (z x) j.castSucc + (j.succ.val:ℂ)*shift (a x) (z x) j.succ*v) x := by
  have ht (i : Fin (m+1)) := ((ha i).mul_const (i.val.choose j.val:ℂ)).mul (hz.pow (i.val-j.val))
  have he (i : Fin (m+1)) :
      (a x i*(i.val.choose j.val:ℂ))*((↑(i.val-j.val):ℂ)*z x^(i.val-j.val-1)*v) =
        (j.succ.val:ℂ)*(a x i*(i.val.choose j.succ.val:ℂ)*z x^(i.val-j.succ.val))*v := by
    have hu : (i.val.choose j.val:ℂ)*(↑(i.val-j.val):ℂ) =
        (i.val.choose j.succ.val:ℂ)*(j.succ.val:ℂ) := by
      exact_mod_cast coefficient_identity i.val j.val
    rw [show i.val-j.val-1 = i.val-j.succ.val by simp [Nat.sub_sub]]
    linear_combination a x i*z x^(i.val-j.succ.val)*v*hu
  simp only [shift,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  rw [← he]
  exact ht i
public def speed (a da : Coeff m) (z : ℂ) (j : Fin m) :=
  -shift da z j.castSucc/((j.succ.val:ℂ)*shift a z j.succ)
public def Slope (a da : Coeff m) (z v : ℂ) := v = 0 ∨ ∃ j, v = speed a da z j
private theorem preceding (a : Coeff m) (h : a ≠ 0) (he : a 0 = 0) :
    ∃ j : Fin m, a j.castSucc = 0 ∧ a j.succ ≠ 0 := by
  by_contra! hn
  apply h
  funext i
  exact Fin.induction he (fun j hj => hn _ hj) i
theorem Motion.slope (h : Motion a b k I) (ho : IsOpen I) {x : ℝ} (hx : x ∈ I)
    {da : Coeff m} (ha : ∀ i, HasDerivAt (fun x => a x i) (da i) x) (i : Fin (m+1)) :
    Slope (a x) da (b x i) (deriv (fun t => b t i) x) := by
  by_cases hi : i < k
  swap
  · have he : (fun t => b t i) =ᶠ[𝓝 x] (fun _ => 0) :=
      (ho.eventually_mem hx).mono fun t ht => (h.factor _ ht).pad _ (le_of_not_gt hi)
    exact Or.inl (he.deriv_eq.trans (deriv_const ..))
  have hk := h.factor _ hx
  have hn : a x ≠ 0 := fun h => hk.nonzero (congrFun h k)
  have hh : shift (a x) (b x i) 0 = 0 := by simpa [shift,poly] using hk.root hi
  obtain ⟨j,h₀,h₁⟩ := preceding _ (shift_nonzero hn _) hh
  have he : (fun t => shift (a t) (b t i) j.castSucc) =ᶠ[𝓝 x] (fun _ => 0) :=
    (ho.eventually_mem hx).mono fun _ ht => (h.jet i j.castSucc _ hx _ ht).mp h₀
  have hv := derivative_shift ha (analytic_project (h.analytic _ hx) i).differentiableAt.hasDerivAt j
  have heq := hv.deriv.symm.trans (he.deriv_eq.trans (deriv_const ..))
  refine Or.inr ⟨j,(eq_div_iff (mul_ne_zero ?_ h₁)).mpr ?_⟩
  · exact_mod_cast (show j.succ.val ≠ 0 by simp)
  linear_combination heq
theorem slope_mem {α X : Type} {F : Setting α X} {a da : X → Coeff m} {z v : X → ℂ}
    (ha : ∀ i, (fun x => a x i) ∈ ring F) (hd : ∀ i, (fun x => da x i) ∈ ring F)
    (hz : z ∈ ring F) (hv : ∀ᶠ x in F.filter, Slope (a x) (da x) (z x) (v x)) : v ∈ ring F := by
  rcases Ultrafilter.eventually_or.mp hv with h|h
  · exact congr_mem (ring F).zero_mem (h.mono fun _ h => h.symm)
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp h
  have hs : (fun x => speed (a x) (da x) (z x) j) ∈ ring F :=
    div_mem ((ring F).neg_mem (shift_mem hd hz j.castSucc))
      ((ring F).mul_mem (natCast_mem _ j.succ.val) (shift_mem ha hz j.succ))
  exact congr_mem hs (hj.mono fun _ h => h.symm)
end Hilbert16.Interior.Poles
end
end -- module Hilbert16.Interior.PoleSpeed
section -- module Hilbert16.Interior.PoleInput
noncomputable section
open Set Filter
namespace Hilbert16.Interior.Poles
open Scalar Base
variable {α X : Type} {m : ℕ}
public def specialize (a : Connector.Coeff m) (x : ℝ) (j : Fin (m+1)) : ℂ :=
  ∑ i : Fin (m+1), ↑(a (i,j)*x^i.val)
public def partialX (a : Connector.Coeff m) (x : ℝ) (j : Fin (m+1)) : ℂ :=
  ∑ i : Fin (m+1), ↑(a (i,j)*i.val*x^(i.val-1))
theorem specialized (a : Connector.Coeff m) (x y : ℝ) :
    poly (specialize a x) y = Connector.val a (x,y) := by
  simp only [poly,specialize,Finset.sum_mul,Connector.val,Fintype.sum_prod_type,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [Finset.sum_comm]
theorem analytic_specialize (a : Connector.Coeff m) (x : ℝ) : AnalyticAt ℝ (specialize a) x := by
  refine AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul (analyticAt_id.pow _))
theorem derivative_specialize (a : Connector.Coeff m) (x : ℝ) (j : Fin (m+1)) :
    HasDerivAt (fun t => specialize a t j) (partialX a x j) x := by
  unfold specialize partialX
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := (Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt x (((hasDerivAt_id x).pow i.val).const_mul (a (i,j)))
  simpa [Function.comp_def,mul_assoc] using h
theorem monomial_mem (F : Setting α X) (a : α → ℝ) (i : ℕ) :
    (fun x => (↑(a (F.parameter x)*F.variableAt x^i):ℂ)) ∈ ring F := by
  have h := (ring F).mul_mem (parameter_mem F (fun p => (a p:ℂ))) ((ring F).pow_mem (variable_mem F) i)
  exact congr_mem h (.of_forall fun _ => by simp)
theorem specialize_mem (F : Setting α X) (a : α → Connector.Coeff m) (j : Fin (m+1)) :
    (fun x => specialize (a (F.parameter x)) (F.variableAt x) j) ∈ ring F := by
  have h := (ring F).sum_mem (t := Finset.univ) fun (i : Fin (m+1)) _ =>
    monomial_mem F (fun p => a p (i,j)) i.val
  exact congr_mem h (.of_forall fun _ => by simp [specialize,Finset.sum_apply])
theorem partial_mem (F : Setting α X) (a : α → Connector.Coeff m) (j : Fin (m+1)) :
    (fun x => partialX (a (F.parameter x)) (F.variableAt x) j) ∈ ring F := by
  have h := (ring F).sum_mem (t := Finset.univ) fun (i : Fin (m+1)) _ =>
    monomial_mem F (fun p => a p (i,j)*i.val) (i.val-1)
  exact congr_mem h (.of_forall fun _ => by simp [partialX,Finset.sum_apply])
theorem denominator (a : α → Connector.Coeff m) :
    AlgebraicData (fun p x u => u = specialize (a p) x) :=
  fun {_} F _ h i => congr_mem (specialize_mem F a i) (h.mono fun _ h => (congrFun h i).symm)
public def Vertical (a : Connector.Coeff m) := ∀ x y, Connector.val a (x,y) = 0
theorem vertical {a : Connector.Coeff m} {I : Set ℝ} (ho : IsOpen I) (hn : I.Nonempty)
    (h : ∀ x ∈ I, specialize a x = 0) : Vertical a := by
  obtain ⟨x,hx⟩ := hn
  have ha : AnalyticOnNhd ℝ (specialize a) univ := fun x _ => analytic_specialize a x
  have he := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (mem_univ x) ((ho.eventually_mem hx).mono fun y hy => h y hy)
  intro x y
  have hh := specialized a x y
  rw [he (mem_univ x)] at hh
  simpa [poly] using hh.symm
theorem nonvertical {P : Dulac.Poly} (h : P ≠ 0) {a : Connector.Coeff m}
    (ha : ∀ z, Connector.val a z = Dulac.eval P z) : ¬ Vertical a := by
  intro hv
  apply h
  refine MvPolynomial.funext fun z => ?_
  have he : z = ![z 0,z 1] := by ext i; fin_cases i <;> rfl
  rw [he]
  simpa [Dulac.eval] using ((ha (z 0,z 1)).symm.trans (hv _ _))
end Hilbert16.Interior.Poles
end
end -- module Hilbert16.Interior.PoleInput
section -- module Hilbert16.Interior.PoleRay
noncomputable section
open Set Filter
namespace Hilbert16.Interior.Poles
open Scalar Base
public structure Ray (m : ℕ) where
  pole : Option (Fin (m+1))
  right : Bool
  deriving Fintype
variable {m : ℕ}
namespace Ray
variable (r : Ray m)
public def sign : ℝ := if r.right then 1 else -1
public def center (b : Coeff m) := r.pole.elim 0 (fun i => (b i).re)
public def offset (b : Coeff m) (y : ℝ) := r.sign*(y-r.center b)
public def poleAt (b : Coeff m) (i : Fin (m+1)) : ℂ := r.sign*(b i-r.center b)
public def translated (a b : Coeff m) := dilate (shift a (r.center b)) r.sign
public def cleared (a q b v : Coeff m) (i : Fin (m+1)) :=
  (r.sign:ℂ)*(r.translated q b i - r.center v * r.translated a b i)
theorem square : r.sign*r.sign = 1 := by unfold sign; split <;> norm_num
theorem unit : |r.sign| = 1 := by unfold sign; split <;> norm_num
theorem restore (b : Coeff m) (y : ℝ) : r.center b + r.sign*r.offset b y = y := by
  rw [offset,← mul_assoc,r.square,one_mul,add_sub_cancel]
theorem translate (a b : Coeff m) (u : ℂ) :
    poly (r.translated a b) u = poly a (r.center b + r.sign*u) := by
  rw [translated,poly_dilate,poly_shift]
theorem translate_offset (a b : Coeff m) (y : ℝ) :
    poly (r.translated a b) (r.offset b y) = poly a y := by
  rw [translate,← Complex.ofReal_mul,← Complex.ofReal_add,r.restore]
theorem clear (a q b v : Coeff m) (u : ℂ) :
    poly (r.cleared a q b v) u =
      r.sign * (poly (r.translated q b) u - r.center v * poly (r.translated a b) u) := by
  simp only [poly,cleared,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem distance (b : Coeff m) (y : ℝ) (i : Fin (m+1)) :
    ‖(r.offset b y:ℂ) - r.poleAt b i‖ = ‖(y:ℂ) - b i‖ := by
  have h : (r.offset b y:ℂ) - r.poleAt b i = r.sign*((y:ℂ)-b i) := by
    simp only [offset,poleAt,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,r.unit,one_mul]
theorem factor {a b : Coeff m} {k : Fin (m+1)} (h : ListAt a b k) (u : ℂ) :
    poly (r.translated a b) u =
      a k*(r.sign:ℂ)^k.val * ∏ j : Fin k.val, (u-r.poleAt b (index k j)) := by
  have he (i : Fin (m+1)) : (r.center b:ℂ)+r.sign*u-b i = r.sign*(u-r.poleAt b i) := by
    have hs : (r.sign:ℂ)*r.sign = 1 := by exact_mod_cast r.square
    unfold poleAt
    linear_combination (b i-r.center b)*hs
  simp [translate,h.factor,he,Finset.prod_mul_distrib,mul_assoc]
theorem center_hasDerivAt {b : ℝ → Coeff m} {v : Coeff m} {x : ℝ}
    (hv : ∀ i, HasDerivAt (fun t => b t i) (v i) x) :
    HasDerivAt (fun t => r.center (b t)) (r.center v) x := by
  unfold center
  cases r.pole with
  | none => exact hasDerivAt_const ..
  | some i => exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hv i)
theorem motion {a q : Coeff m} {b : ℝ → Coeff m} {v : Coeff m} {y : ℝ → ℝ} {x d : ℝ}
    (hv : ∀ i, HasDerivAt (fun t => b t i) (v i) x) (hy : HasDerivAt y d x)
    (he : poly q (y x) = poly a (y x)*d) :
    let u := fun t => r.offset (b t) (y t)
    HasDerivAt u (r.sign*(d-r.center v)) x ∧
      poly (r.cleared a q (b x) v) (u x) = poly (r.translated a (b x)) (u x) * deriv u x := by
  have hd : HasDerivAt (fun t => r.offset (b t) (y t)) (r.sign*(d-r.center v)) x :=
    (hy.sub (r.center_hasDerivAt hv)).const_mul _
  refine ⟨hd,?_⟩
  rw [hd.deriv,clear,translate_offset,translate_offset,he]
  push_cast
  ring
end Ray
theorem nearest (k : Fin (m+1)) (b : Coeff m) (y : ℝ) :
    ∃ r : Ray m, r.offset b y = |y-r.center b| ∧
      ∀ j : Fin k.val, r.offset b y ≤ ‖(r.offset b y:ℂ) - r.poleAt b (index k j)‖ := by
  classical
  obtain ⟨r,_,hr⟩ := Finset.exists_min_image Finset.univ (fun r : Ray m => |y-r.center b|)
    ⟨⟨none,true⟩,Finset.mem_univ _⟩
  let s : Ray m := ⟨r.pole,decide (r.center b ≤ y)⟩
  have hc : s.center b = r.center b := rfl
  have he : s.offset b y = |y-s.center b| := by
    rw [Ray.offset,hc]
    by_cases h : r.center b ≤ y
    · simp [s,Ray.sign,h,abs_of_nonneg (sub_nonneg.mpr h)]
    simp [s,Ray.sign,h,abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
  refine ⟨s,he,fun j => ?_⟩
  rw [s.distance,he,hc]
  exact (hr ⟨some (index k j),true⟩ (Finset.mem_univ _)).trans (Complex.abs_re_le_norm ((y:ℂ)-b (index k j)))
end Hilbert16.Interior.Poles
end
end -- module Hilbert16.Interior.PoleRay
section -- module Hilbert16.Interior.PoleSignals
noncomputable section
open Set Filter
namespace Hilbert16.Interior.Poles
open Base Scalar
public inductive Signal (m : ℕ)
  | center (r : Ray m)
  | velocity (r : Ray m)
  | leading (i : Fin (m+1))
  | pole (r : Ray m) (i : Fin (m+1))
  | num (r : Ray m) (i : Fin (m+1))
  | den (r : Ray m) (i : Fin (m+1))
  deriving Fintype
variable {m : ℕ}
public def records (a q b v : Coeff m) : Signal m → ℂ
  | .center r => r.center b
  | .velocity r => r.center v
  | .leading i => a i
  | .pole r i => r.poleAt b i
  | .num r i => r.cleared a q b v i
  | .den r i => r.translated a b i
theorem records_mem {α X : Type} {F : Setting α X} {a q b v : X → Coeff m}
    (ha : ∀ i, (fun x => a x i) ∈ ring F) (hq : ∀ i, (fun x => q x i) ∈ ring F)
    (hb : ∀ i, (fun x => b x i) ∈ ring F) (hv : ∀ i, (fun x => v x i) ∈ ring F)
    (i : Signal m) : (fun x => records (a x) (q x) (b x) (v x) i) ∈ ring F := by
  have hc (r : Ray m) (z : X → Coeff m) (hz : ∀ i, (fun x => z x i) ∈ ring F) :
      (fun x => (r.center (z x):ℂ)) ∈ ring F := by
    unfold Ray.center
    cases r.pole with
    | none => exact parameter_mem F (fun _ => 0)
    | some j => exact real_mem (hz j)
  have hs (r : Ray m) : (fun _ => (r.sign:ℂ)) ∈ ring F := parameter_mem F (fun _ => r.sign)
  have ht (r : Ray m) (z : X → Coeff m) (hz : ∀ i, (fun x => z x i) ∈ ring F)
      (i : Fin (m+1)) : (fun x => r.translated (z x) (b x) i) ∈ ring F :=
    (ring F).mul_mem (shift_mem hz (hc r b hb) i) ((ring F).pow_mem (hs r) i.val)
  cases i with
  | center r => exact hc r b hb
  | velocity r => exact hc r v hv
  | leading i => exact ha i
  | pole r i => exact (ring F).mul_mem (hs r) ((ring F).sub_mem (hb i) (hc r b hb))
  | den r i => exact ht r a ha i
  | num r i =>
    exact (ring F).mul_mem (hs r) ((ring F).sub_mem (ht r q hq i) ((ring F).mul_mem (hc r v hv) (ht r a ha i)))
theorem records_at {a q b v : ℝ → Coeff m} {x : ℝ} (ha : AnalyticAt ℝ a x)
    (hq : AnalyticAt ℝ q x) (hb : AnalyticAt ℝ b x) (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun t => records (a t) (q t) (b t) (v t)) x := by
  have hc (r : Ray m) (z : ℝ → Coeff m) (hz : AnalyticAt ℝ z x) :
      AnalyticAt ℝ (fun t => (r.center (z t):ℂ)) x := by
    unfold Ray.center
    cases r.pole with
    | none => change AnalyticAt ℝ (fun _ : ℝ => (0:ℂ)) x; exact analyticAt_const
    | some j =>
      exact (Complex.ofRealCLM.analyticAt _).comp ((Complex.reCLM.analyticAt _).comp (analytic_project hz j))
  have ht (r : Ray m) (z : ℝ → Coeff m) (hz : AnalyticAt ℝ z x) (i : Fin (m+1)) :
      AnalyticAt ℝ (fun t => r.translated (z t) (b t) i) x :=
    (analytic_shift hz (hc r b hb) i).mul analyticAt_const
  refine AnalyticAt.pi fun i => ?_
  cases i with
  | center r => exact hc r b hb
  | velocity r => exact hc r v hv
  | leading i => exact analytic_project ha i
  | pole r i => exact analyticAt_const.mul ((analytic_project hb i).sub (hc r b hb))
  | den r i => exact ht r a ha i
  | num r i => exact analyticAt_const.mul ((ht r q hq i).sub ((hc r v hv).mul (ht r a ha i)))
public def data (p : Connector.Data m) (x : ℝ) (w : Signal m → ℂ) :=
  ∃ b v, (∃ k, ListAt (specialize p.1 x) b k) ∧
    (∀ i, Slope (specialize p.1 x) (partialX p.1 x) (b i) (v i)) ∧
    w = records (specialize p.1 x) (specialize p.2 x) b v
theorem algebraic_data (m : ℕ) : AlgebraicData (data (m := m)) := by
  classical
  intro X F w hw
  let a := fun x => specialize (F.parameter x).1 (F.variableAt x)
  let d := fun x => partialX (F.parameter x).1 (F.variableAt x)
  let q := fun x => specialize (F.parameter x).2 (F.variableAt x)
  have H (x : X) : ∃ (b v : Coeff m), data (F.parameter x) (F.variableAt x) (w x) →
      (∃ k, ListAt (a x) b k) ∧ (∀ i, Slope (a x) (d x) (b i) (v i)) ∧ w x = records (a x) (q x) b v := by
    by_cases h : data (F.parameter x) (F.variableAt x) (w x)
    · obtain ⟨b,v,h⟩ := h
      exact ⟨b,v,fun _ => h⟩
    exact ⟨0,0,fun he => (h he).elim⟩
  choose b v hh using H
  have he := hw.mono fun x hx => hh x hx
  have ha := specialize_mem F Prod.fst
  have hd := partial_mem F Prod.fst
  have hq := specialize_mem F Prod.snd
  have hb := roots ha (he.mono fun _ h => h.1)
  have hv := fun i => slope_mem ha hd (hb i) (he.mono fun _ h => h.2.1 i)
  exact fun i => congr_mem (records_mem ha hq hb hv i) (he.mono fun _ h => (congrFun h.2.2 i).symm)
end Hilbert16.Interior.Poles
end
end -- module Hilbert16.Interior.PoleSignals
section -- module Hilbert16.Interior.PolePreparation
noncomputable section
open Set Filter
namespace Hilbert16.Interior.Poles
open Scalar Base
variable {m : ℕ} {ε : ℝ}
public abbrev Code (m : ℕ) (ε : ℝ) := Label (Connector.Data m) (Signal m) ε
public def velocity (b : ℝ → Coeff m) (x : ℝ) (i : Fin (m+1)) := deriv (fun t => b t i) x
public def values (p : Connector.Data m) (b : ℝ → Coeff m) (x : ℝ) :=
  records (specialize p.1 x) (specialize p.2 x) (b x) (velocity b x)
public structure Slice (p : Connector.Data m) (I : Set ℝ) (A : Code m ε) where
  degree : Fin (m+1)
  roots : ℝ → Coeff m
  moving : Motion (specialize p.1) roots degree I
  region : I ⊆ A.region p
  agrees : EqOn (A.run p) (values p roots) I
public structure Preparation (m : ℕ) (ε : ℝ) where
  size : ℕ
  code : Fin size → Code m ε
  bound : ℕ
  cuts : Connector.Data m → Finset ℝ
  card : ∀ p, (cuts p).card ≤ bound
  supply : ∀ p, ¬ Vertical p.1 → ∀ I : Set ℝ, IsOpen I → I.OrdConnected → I.Nonempty →
    (∀ x ∈ I, x ∉ cuts p) → ∃ i, Nonempty (Slice p I (code i))
theorem preparation (m : ℕ) (he : 0 < ε) (hu : ε ≤ 1) : Nonempty (Preparation m ε) := by
  classical
  have h : AlgebraicData (data (m := m)) := algebraic_data m
  obtain ⟨L,hL⟩ := (h.cover he).library
  have hd : AlgebraicData (fun (p : Connector.Data m) x u => u = specialize p.1 x) := denominator _
  obtain ⟨n,hn⟩ := branches (R := fun (p : Connector.Data m) x u => u = specialize p.1 x) (fun {_} F z => hd F z)
  choose S hS hM using hn
  let B := fun p => S p ∪ L.cuts p
  refine ⟨⟨L.size,L.label,n+L.bound,B,fun p =>
    (Finset.card_union_le ..).trans (Nat.add_le_add (hS p) (L.card p)),?_⟩⟩
  intro p hp I ho hi hn hs
  have h₁ (x) (hx : x ∈ I) : x ∉ S p := fun h => hs x hx (Finset.mem_union_left _ h)
  have h₂ (x) (hx : x ∈ I) : x ∉ L.cuts p := fun h => hs x hx (Finset.mem_union_right _ h)
  rcases hM p I _ ho hi h₁ (fun x _ => analytic_specialize p.1 x) (fun _ _ => rfl) with hv|⟨b,k,hb⟩
  · exact (hp (vertical ho hn hv)).elim
  have ha : AnalyticOnNhd ℝ (values p b) I := fun x hx =>
    records_at (analytic_specialize p.1 x) (analytic_specialize p.2 x) (hb.analytic x hx)
      (AnalyticAt.pi fun i => (analytic_project (hb.analytic x hx) i).deriv)
  have ht (x) (hx : x ∈ I) : data p x (values p b x) :=
    ⟨b x,velocity b x,⟨k,hb.factor x hx⟩,fun i => hb.slope ho hx (derivative_specialize p.1 x) i,rfl⟩
  obtain ⟨i,hi,hh⟩ := Library.tracks hu hL ho hi hn h₂ ha ht
  exact ⟨i,⟨⟨k,b,hb,hi,hh⟩⟩⟩
theorem polynomial_fields (m : ℕ) (he : 0 < ε) (hu : ε ≤ 1) :
    ∃ L : Preparation m ε, ∀ P Q : Dulac.Poly, P.totalDegree ≤ m → Q.totalDegree ≤ m → P ≠ 0 →
    ∃ p : Connector.Data m, (∀ z, Connector.system p z = Dulac.field P Q z) ∧
      ∀ I : Set ℝ, IsOpen I → I.OrdConnected → I.Nonempty → (∀ x ∈ I, x ∉ L.cuts p) →
        ∃ i, Nonempty (Slice p I (L.code i)) := by
  obtain ⟨L⟩ := preparation m he hu
  refine ⟨L,fun P Q hp hq hh => ?_⟩
  obtain ⟨a,ha⟩ := Connector.represent hp
  obtain ⟨b,hb⟩ := Connector.represent hq
  exact ⟨(a,b),fun z => Prod.ext (ha z) (hb z),L.supply _ (nonvertical hh ha)⟩
variable {p : Connector.Data m} {I : Set ℝ} {A : Code m ε} (B : Slice p I A)
theorem Slice.formula {x : ℝ} (hx : x ∈ I) (i : Signal m) :
    values p B.roots x i =
      (A.chart.lead i).eval p (A.center p) |x-A.center p| *
        A.chart.shape (A.chart.args p (A.center p) |x-A.center p|) i := by
  rw [← B.agrees hx]
  simp only [Label.run,Chart.branch,Chart.formula,side_abs (B.region hx).1]
theorem Slice.zero {x : ℝ} (hx : x ∈ I) (he : ε ≤ 1) (i : Signal m) :
    values p B.roots x i = 0 ↔ (A.chart.lead i).coefficient p (A.center p) = 0 := by
  rw [← B.agrees hx]
  exact A.chart.branch_zero _ _ he _ (B.region hx) _
end Hilbert16.Interior.Poles
end
end -- module Hilbert16.Interior.PolePreparation
section -- module Hilbert16.Interior.Radius
noncomputable section
open Set
namespace Hilbert16.Interior.Base
variable {α ι : Type} [Fintype ι] {ε : ℝ}
public structure Radius (α : Type) where
  scale : α → ℝ
  weight : ℚ
  nonneg : ∀ p, 0 ≤ scale p
public def Radius.eval (R : Radius α) (p : α) (τ : ℝ) := R.scale p * τ^(R.weight:ℝ)
theorem Radius.eval_pos_iff (R : Radius α) (p : α) {τ} (ht : 0 < τ) :
    0 < R.eval p τ ↔ 0 < R.scale p := mul_pos_iff_of_pos_right (Real.rpow_pos_of_pos ht _)
public def Radius.ratio (R S : Radius α) (n : ℕ) : Radius α :=
  ⟨fun p => (R.scale p / S.scale p) ^ (n:ℝ)⁻¹, (R.weight-S.weight)/(n:ℚ),
    fun p => Real.rpow_nonneg (div_nonneg (R.nonneg p) (S.nonneg p)) _⟩
theorem Radius.eval_ratio (R S : Radius α) (n : ℕ) (p : α) {τ} (ht : 0 < τ) :
    (R.ratio S n).eval p τ = (R.eval p τ / S.eval p τ)^(n:ℝ)⁻¹ := by
  unfold Radius.eval Radius.ratio
  simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_natCast]
  rw [div_eq_mul_inv ((R.weight:ℝ)-(S.weight:ℝ)),Real.rpow_mul ht.le,
    ← Real.mul_rpow (div_nonneg (R.nonneg p) (S.nonneg p)) (Real.rpow_nonneg ht.le _),
    Real.rpow_sub ht,div_mul_div_comm]
namespace Label
variable (A : Label α ι ε) (p : α)
public def clock (x : ℝ) := side A.direction (A.center p) x
public def bare (x : ℝ) (i : ι) := (A.chart.lead i).eval p (A.center p) (A.clock p x)
public def unit (x : ℝ) := A.chart.shape (A.chart.args p (A.center p) (A.clock p x))
public def radius (i : ι) : Radius α :=
  ⟨fun p => ‖(A.chart.lead i).coefficient p (A.center p)‖,(A.chart.lead i).weight,fun _ => norm_nonneg _⟩
theorem eval_radius {x} (hx : x ∈ A.region p) (i : ι) :
    (A.radius i).eval p (A.clock p x) = ‖A.bare p x i‖ := by
  have ht : 0 < A.clock p x := hx.1
  simp [radius,Radius.eval,bare,Term.eval,abs_of_pos (Real.rpow_pos_of_pos ht _)]
theorem run_eq (x) (i : ι) : A.run p x i = A.bare p x i * A.unit p x i := rfl
theorem close {x} (hx : x ∈ A.region p) (i : ι) : ‖A.unit p x i-1‖ < ε :=
  A.chart.margin _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self A.chart.pos.le) hx.2)) i
theorem bounds {x} (hx : x ∈ A.region p) (he : ε ≤ 1/2) (i : ι) :
    1/2 ≤ ‖A.unit p x i‖ ∧ ‖A.unit p x i‖ ≤ 2 := by
  have ha := (abs_norm_sub_norm_le (A.unit p x i) 1).trans_lt (A.close p hx i)
  rw [norm_one,abs_lt] at ha
  constructor <;> linarith
theorem representative {x} (hx : x ∈ A.region p) (he : ε ≤ 1/2) (i : ι) :
    let r := (A.radius i).eval p (A.clock p x)
    ‖A.run p x i‖ ≤ 2*r ∧ r ≤ 2*‖A.run p x i‖ := by
  have h := A.bounds p hx he i
  rw [eval_radius A p hx,run_eq,norm_mul]
  have := norm_nonneg (A.bare p x i)
  constructor <;> nlinarith
end Label
end Hilbert16.Interior.Base
end
end -- module Hilbert16.Interior.Radius
section -- module Hilbert16.Interior.BiTerm
noncomputable section
namespace Hilbert16.Interior.Base
public structure BiTerm (α : Type) where
  coefficient : α → ℂ
  time : ℚ
  state : ℤ
namespace BiTerm
variable {α ι : Type}
public def eval (T : BiTerm α) (p : α) (τ u : ℝ) : ℂ := T.coefficient p * ↑(τ^(T.time:ℝ)) * (u:ℂ)^T.state
public def const (c : ℂ) : BiTerm α := ⟨fun _ => c,0,0⟩
public def ofTerm (c : α → ℝ) (t : Term α) (n : ℤ := 0) : BiTerm α :=
  ⟨fun p => t.coefficient p (c p),t.weight,n⟩
public def vertical : BiTerm α := ⟨fun _ => 1,0,1⟩
public def horizontal : BiTerm α := ⟨fun _ => 1,1,0⟩
public def mul (S T : BiTerm α) : BiTerm α := ⟨fun p => S.coefficient p*T.coefficient p,S.time+T.time,S.state+T.state⟩
public def div (S T : BiTerm α) : BiTerm α := ⟨fun p => S.coefficient p/T.coefficient p,S.time-T.time,S.state-T.state⟩
public def prod (s : Finset ι) (f : ι → BiTerm α) : BiTerm α :=
  ⟨fun p => ∏ i ∈ s, (f i).coefficient p,∑ i ∈ s, (f i).time,∑ i ∈ s, (f i).state⟩
variable (p : α) {τ u : ℝ}
theorem eval_const (c : ℂ) (τ u : ℝ) : (const c).eval p τ u = c := by simp [eval,const]
theorem eval_ofTerm (c : α → ℝ) (t : Term α) (n : ℤ) (τ u : ℝ) :
    (ofTerm c t n).eval p τ u = t.eval p (c p) τ * (u:ℂ)^n := rfl
theorem eval_vertical (τ u : ℝ) : vertical.eval p τ u = u := by simp [eval,vertical]
theorem eval_horizontal (τ u : ℝ) : horizontal.eval p τ u = τ := by simp [eval,horizontal]
theorem eval_mul (ht : 0 < τ) (hu : 0 < u) (S T : BiTerm α) :
    (S.mul T).eval p τ u = S.eval p τ u * T.eval p τ u := by
  have he : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  simp only [eval,mul,Rat.cast_add,Real.rpow_add ht,Complex.ofReal_mul,zpow_add₀ he]
  ring
theorem eval_div (ht : 0 < τ) (hu : 0 < u) (S T : BiTerm α) :
    (S.div T).eval p τ u = S.eval p τ u / T.eval p τ u := by
  have he : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  simp only [eval,div,Rat.cast_sub,Real.rpow_sub ht,Complex.ofReal_div,zpow_sub₀ he,div_mul_div_comm]
theorem eval_prod (ht : 0 < τ) (hu : 0 < u) (s : Finset ι) (f : ι → BiTerm α) :
    (prod s f).eval p τ u = ∏ i ∈ s, (f i).eval p τ u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prod,eval]
  | insert i s hi ih =>
    have he : prod (insert i s) f = (f i).mul (prod s f) := by simp [prod,mul,hi]
    rw [he,eval_mul p ht hu,ih,Finset.prod_insert hi]
end BiTerm
end Hilbert16.Interior.Base
end
end -- module Hilbert16.Interior.BiTerm
section -- module Hilbert16.Interior.Encoded
noncomputable section
open Set
namespace Hilbert16.Projection
variable {α β E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem container [FiniteDimensional ℝ E] {K : Set E} (hk : IsCompact K) :
    ∃ U : Set E, K ⊆ U ∧ Basic (fun _ : α => U) := by
  let B : Domain (ℝ × E) := Domain.whole
  let f := B.tilted 0
  have hf (z) : AnalyticAt ℝ f z := B.analytic_tilted _ _ (mem_univ z)
  obtain ⟨R,hR⟩ := ((isCompact_singleton (x := (0:ℝ))).prod hk).bddAbove_image
    (show ContinuousOn f _ from (continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt).continuousOn)
  let g := fun z => R+1 - f z
  have hg (z) : AnalyticAt ℝ g z := analyticAt_const.sub (hf z)
  let V := B.restrict g (fun z _ => hg z)
  let G : Datum ℝ E ℝ := ⟨V,Prod.fst,fun _ _ => analyticAt_fst⟩
  let L := {z ∈ B.U | f z ≤ R+1}
  have hL : CompactData G Prod.snd L := by
    refine ⟨B.compact_sublevel _ _,fun _ hz => ⟨hz.1,(sub_pos.mp hz.2).le⟩,
      fun _ _ => analyticAt_fst,?_,fun _ _ => analyticAt_snd⟩
    intro i
    exact Fin.cases (fun z _ => hg z) (fun j => Fin.elim0 j) i
  refine ⟨id '' G.fibre 0,fun x hx => ?_,.of_data G (fun _ => 0) Prod.snd L hL⟩
  have hb : f (0,x) ≤ R := hR ⟨(0,x),⟨mem_singleton _,hx⟩,rfl⟩
  exact ⟨x,⟨⟨mem_univ _,sub_pos.mpr (hb.trans_lt (lt_add_one _))⟩,rfl⟩,rfl⟩
public def Encoded (s : α → Set E) : Prop :=
  ∃ t : α → Set (ℝ × E), Presented t ∧ (∀ a y, y ∈ t a → 0 < y.1) ∧
    ∀ a x, x ∈ s a ↔ ∃ r : ℝ, (r,r • x) ∈ t a
variable {s : α → Set E}
theorem Presented.encoded (h : Presented s) : Encoded s := by
  let f := fun x : E => ((1:ℝ),x)
  refine ⟨_,h.map f (fun _ => analyticAt_const.prod analyticAt_id),?_,?_⟩
  · rintro _ _ ⟨_,_,rfl⟩; exact zero_lt_one
  intro a x
  constructor
  · exact fun h => ⟨1,x,h,by simp [f]⟩
  rintro ⟨r,y,hy,he⟩
  have hr : 1 = r := congrArg Prod.fst he
  have h : y = x := by simpa [f,← hr] using congrArg Prod.snd he
  exact h ▸ hy
namespace Encoded
theorem bounded [FiniteDimensional ℝ E] (h : Encoded s) {K : Set E} (hk : IsCompact K)
    (hs : ∀ a, s a ⊆ K) : Presented s := by
  obtain ⟨U,hu,hU⟩ := container (α := α) hk
  obtain ⟨t,ht,_,he⟩ := h
  have hh : s = fun a => Prod.fst '' {z ∈ U ×ˢ t a | z.2.1 • z.1-z.2.2 = 0} := by
    ext a x
    constructor
    · intro h
      obtain ⟨r,hr⟩ := (he a x).mp h
      exact ⟨(x,r,r • x),⟨⟨hu (hs a h),hr⟩,sub_self _⟩,rfl⟩
    rintro ⟨⟨x,r,y⟩,⟨⟨_,hy⟩,he'⟩,rfl⟩
    exact (he a _).mpr ⟨r,by rw [sub_eq_zero.mp he']; exact hy⟩
  rw [hh]
  exact (((Presented.basic hU).prod ht).equation _
    (fun _ => ((analyticAt_fst.comp analyticAt_snd).smul analyticAt_fst).sub
      (analyticAt_snd.comp analyticAt_snd))).map _ (fun _ => analyticAt_fst)
theorem reparam (h : Encoded s) (f : β → α) : Encoded (fun b => s (f b)) := by
  obtain ⟨t,ht,hp,he⟩ := h
  exact ⟨_,ht.reparam f,fun b => hp (f b),fun b => he (f b)⟩
theorem union {u : α → Set E} (h : Encoded s) (g : Encoded u) : Encoded (fun a => s a ∪ u a) := by
  obtain ⟨t,ht,hp,he⟩ := h
  obtain ⟨w,hw,hq,hf⟩ := g
  exact ⟨_,ht.union hw,fun _ _ h => h.elim (hp _ _) (hq _ _),fun a x => by
    simp only [mem_union,he,hf,exists_or]⟩
theorem empty : Encoded (fun _ : α => (∅ : Set E)) := Presented.empty.encoded
theorem all {ι : Type} [Fintype ι] {s : ι → α → Set E} (hs : ∀ i, Encoded (s i)) :
    Encoded (fun a => ⋃ i, s i a) := by
  classical
  have h (k : Finset ι) : Encoded (fun a => ⋃ i ∈ k, s i a) := by
    induction k using Finset.induction_on with
    | empty => simpa using (empty (α := α) (E := E))
    | insert i k _ ih => simpa using (hs i).union ih
  simpa using h Finset.univ
private theorem shrink (x : E) : ∃ d : ℝ, 0 < d ∧ (d,d • x) ∈ Metric.closedBall (0 : ℝ × E) 1 := by
  let d := (1+‖x‖)⁻¹
  have h : 0 < 1+‖x‖ := by positivity
  have hp : 0 < d := inv_pos.mpr h
  refine ⟨d,hp,mem_closedBall_zero_iff.mpr ?_⟩
  simp only [Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_of_pos hp,max_le_iff]
  exact ⟨(inv_le_one₀ h).mpr (by linarith [norm_nonneg x]),(inv_mul_le_iff₀ h).mpr (by linarith)⟩
theorem univ [FiniteDimensional ℝ E] : Encoded (fun _ : α => (Set.univ : Set E)) := by
  obtain ⟨U,hu,hU⟩ := container (α := α) (isCompact_closedBall (0:ℝ × E) 1)
  refine ⟨_,(Presented.basic hU).positive Prod.fst (fun _ => analyticAt_fst),fun _ _ h => h.2,?_⟩
  intro a x
  obtain ⟨d,hd,hx⟩ := shrink x
  exact iff_of_true (mem_univ _) ⟨d,hu hx,hd⟩
theorem parameter [FiniteDimensional ℝ E] (p : α → E) : Encoded (fun a => {p a}) := by
  choose d hd ht using fun a => shrink (p a)
  let t := fun a => (d a,d a • p a)
  refine ⟨_,.basic (Basic.parameter (p := t) (isCompact_closedBall _ _) ht),?_,?_⟩
  · rintro a _ rfl; exact hd a
  intro a x
  constructor
  · rintro rfl; exact ⟨d a,rfl⟩
  rintro ⟨r,he⟩
  have hr : r = d a := congrArg Prod.fst he
  subst r
  exact smul_right_injective E (hd a).ne' (congrArg Prod.snd he)
end Encoded
end Hilbert16.Projection
end
end -- module Hilbert16.Interior.Encoded
section -- module Hilbert16.Interior.Encoding
noncomputable section
open Set
namespace Hilbert16.Projection.Encoded
variable {α E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s : α → Set E}
theorem prod {u : α → Set F} (h : Encoded s) (g : Encoded u) : Encoded (fun a => s a ×ˢ u a) := by
  obtain ⟨t,ht,hp,he⟩ := h
  obtain ⟨w,hw,hq,hf⟩ := g
  let M : (ℝ × E) × (ℝ × F) → ℝ × (E × F) := fun z => (z.1.1*z.2.1,z.2.1 • z.1.2,z.1.1 • z.2.2)
  have ha (z) : AnalyticAt ℝ M z :=
    ((analyticAt_fst.comp analyticAt_fst).mul (analyticAt_fst.comp analyticAt_snd)).prod
    (((analyticAt_fst.comp analyticAt_snd).smul (analyticAt_snd.comp analyticAt_fst)).prod
      ((analyticAt_fst.comp analyticAt_fst).smul (analyticAt_snd.comp analyticAt_snd)))
  refine ⟨_,(ht.prod hw).map M ha,?_,?_⟩
  · rintro _ _ ⟨z,⟨h,h'⟩,rfl⟩; exact mul_pos (hp _ _ h) (hq _ _ h')
  rintro a ⟨x,y⟩
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨d,hd⟩ := (he a x).mp h
    obtain ⟨r,hr⟩ := (hf a y).mp g
    exact ⟨d*r,((d,d • x),(r,r • y)),⟨hd,hr⟩,by simp [M,smul_smul,mul_comm]⟩
  rintro ⟨l,⟨⟨d,v⟩,⟨r,z⟩⟩,⟨h,g⟩,heq⟩
  have hl : d*r = l := congrArg Prod.fst heq
  have hv : r • v = l • x := congrArg (fun u => u.2.1) heq
  have hz : d • z = l • y := congrArg (fun u => u.2.2) heq
  rw [← hl,mul_comm,mul_smul] at hv
  rw [← hl,mul_smul] at hz
  have h₁ := smul_right_injective E (hq _ _ g).ne' hv
  have h₂ := smul_right_injective F (hp _ _ h).ne' hz
  exact ⟨(he _ _).mpr ⟨d,h₁ ▸ h⟩,(hf _ _).mpr ⟨r,h₂ ▸ g⟩⟩
theorem image (h : Encoded s) (f : E → F) (g : ℝ × E → F) (n : ℕ) (hg : ∀ z, AnalyticAt ℝ g z)
    (hh : ∀ r : ℝ, 0 < r → ∀ x, g (r,r • x) = r^n • f x) :
    Encoded (fun a => f '' s a) := by
  obtain ⟨t,ht,hp,he⟩ := h
  let M : ℝ × E → ℝ × F := fun z => (z.1^n,g z)
  refine ⟨_,ht.map M (fun z => (analyticAt_fst.pow n).prod (hg z)),?_,?_⟩
  · rintro _ _ ⟨z,hz,rfl⟩; exact pow_pos (hp _ _ hz) _
  intro a y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨d,hd⟩ := (he a x).mp hx
    exact ⟨d^n,(d,d • x),hd,Prod.ext rfl (hh _ (hp a _ hd) x)⟩
  rintro ⟨l,⟨d,v⟩,hd,heq⟩
  have hpos : 0 < d := hp _ _ hd
  let x := d⁻¹ • v
  have hv : d • x = v := smul_inv_smul₀ hpos.ne' _
  have hl : d^n = l := congrArg Prod.fst heq
  have hy : g (d,v) = l • y := congrArg Prod.snd heq
  rw [← hv,hh _ hpos,← hl] at hy
  exact ⟨x,(he _ _).mpr ⟨d,by rw [hv]; exact hd⟩,smul_right_injective F (pow_ne_zero _ hpos.ne') hy⟩
theorem map (h : Encoded s) (f : E → F) (hf : ∀ z, AnalyticAt ℝ f z)
    (hs : ∀ (r : ℝ) x, f (r • x) = r • f x) : Encoded (fun a => f '' s a) :=
  h.image f (fun z => f z.2) 1 (fun _ => (hf _).comp analyticAt_snd)
    (fun r _ x => by simpa using hs r x)
theorem test (h : Encoded s) (p : E → Prop) (q : ℝ × E → Prop)
    (hg : ∀ {t : α → Set (ℝ × E)}, Presented t → Presented (fun a => {y ∈ t a | q y}))
    (hh : ∀ r : ℝ, 0 < r → ∀ x, q (r,r • x) ↔ p x) :
    Encoded (fun a => {x ∈ s a | p x}) := by
  obtain ⟨t,ht,hp,he⟩ := h
  refine ⟨_,hg ht,fun _ _ h => hp _ _ h.1,fun a x => ?_⟩
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨r,hr⟩ := (he _ _).mp hx
    exact ⟨r,hr,(hh _ (hp _ _ hr) _).mpr hy⟩
  rintro ⟨r,hx,hy⟩
  exact ⟨(he _ _).mpr ⟨r,hx⟩,(hh _ (hp _ _ hx) _).mp hy⟩
theorem equation [FiniteDimensional ℝ F] (h : Encoded s) (f : E → F) (hf : ∀ z, AnalyticAt ℝ f z)
    (he : ∀ (r : ℝ) x, f (r • x) = r • f x) : Encoded (fun a => {x ∈ s a | f x = 0}) :=
  h.test _ (fun z => f z.2 = 0) (fun h => h.equation _ (fun _ => (hf _).comp analyticAt_snd))
    (fun _ hr x => by simp [he,hr.ne'])
theorem positive (h : Encoded s) (f : E → ℝ) (hf : ∀ z, AnalyticAt ℝ f z)
    (he : ∀ (r : ℝ) x, f (r • x) = r * f x) : Encoded (fun a => {x ∈ s a | 0 < f x}) :=
  h.test _ (fun z => 0 < f z.2) (fun h => h.positive _ (fun _ => (hf _).comp analyticAt_snd))
    (fun _ hr x => by simp [he,hr])
theorem inter [FiniteDimensional ℝ E] {u : α → Set E} (h : Encoded s) (g : Encoded u) :
    Encoded (fun a => s a ∩ u a) := by
  have he : (fun a => s a ∩ u a) =
      fun a => Prod.fst '' {z ∈ s a ×ˢ u a | z.1-z.2 = 0} := by
    ext a x
    constructor
    · exact fun h => ⟨(x,x),⟨h,sub_self _⟩,rfl⟩
    rintro ⟨z,⟨⟨h,h'⟩,he⟩,rfl⟩
    exact ⟨h,(sub_eq_zero.mp he).symm ▸ h'⟩
  rw [he]
  exact ((h.prod g).equation _ (fun _ => analyticAt_fst.sub analyticAt_snd)
    (fun _ _ => (smul_sub ..).symm)).map _ (fun _ => analyticAt_fst) (fun _ _ => rfl)
end Hilbert16.Projection.Encoded
end
end -- module Hilbert16.Interior.Encoding
section -- module Hilbert16.Interior.Known
noncomputable section
open Set
namespace Hilbert16.Projection
variable {α E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
public def Known (s : α → Set E) (f : α → E → F) := Encoded (fun a => {z : E × F | z.1 ∈ s a ∧ z.2 = f a z.1})
namespace Known
variable {s t : α → Set E} {f g : α → E → F} {v : α → E → V}
theorem domain (h : Known s f) : Encoded s := by
  have he : s = fun a => Prod.fst '' {z : E × F | z.1 ∈ s a ∧ z.2 = f a z.1} := by
    ext a x
    exact ⟨fun h => ⟨(x,f a x),⟨h,rfl⟩,rfl⟩,fun ⟨_,h,he⟩ => he ▸ h.1⟩
  rw [he]
  exact Encoded.map h _ (fun _ => analyticAt_fst) (fun _ _ => rfl)
theorem congr (h : Known s f) (he : ∀ a x, x ∈ s a → f a x = g a x) : Known s g := by
  unfold Known at *
  convert h using 1
  ext a z
  exact and_congr_right fun h => by rw [he _ _ h]
theorem restrict [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : Known s f)
    (ht : Encoded t) (he : ∀ a, t a ⊆ s a) : Known t f := by
  have hh := Encoded.inter h (ht.prod (Encoded.univ (E := F)))
  unfold Known
  convert hh using 1
  ext a z
  exact ⟨fun h => ⟨⟨he _ h.1,h.2⟩,h.1,mem_univ _⟩,fun h => ⟨h.2.1,h.1.2⟩⟩
theorem ident (hs : Encoded s) : Known s (fun _ x => x) := by
  have h := hs.map (fun x => (x,x)) (fun _ => analyticAt_id.prod analyticAt_id) (fun _ _ => rfl)
  unfold Known
  convert h using 1
  ext a z
  exact ⟨fun h => ⟨z.1,h.1,Prod.ext rfl h.2.symm⟩,fun ⟨x,h,he⟩ => he ▸ ⟨h,rfl⟩⟩
theorem parameter [FiniteDimensional ℝ F] (hs : Encoded s) (p : α → F) : Known s (fun a _ => p a) :=
  hs.prod (Encoded.parameter p)
theorem pair [FiniteDimensional ℝ E] (h : Known s f) (g : Known s v) : Known s (fun a x => (f a x,v a x)) := by
  let M := fun z : (E × F) × (E × V) => z.1.1-z.2.1
  let G := fun z : (E × F) × (E × V) => (z.1.1,z.1.2,z.2.2)
  have hM (z) : AnalyticAt ℝ M z := (analyticAt_fst.comp analyticAt_fst).sub (analyticAt_fst.comp analyticAt_snd)
  have hG (z) : AnalyticAt ℝ G z := (analyticAt_fst.comp analyticAt_fst).prod
    ((analyticAt_snd.comp analyticAt_fst).prod (analyticAt_snd.comp analyticAt_snd))
  have ht := ((Encoded.prod h g).equation M hM (fun _ _ => (smul_sub ..).symm)).map G hG (fun _ _ => rfl)
  unfold Known
  convert ht using 1
  ext a z
  constructor
  · rintro ⟨hx,he⟩
    exact ⟨((z.1,f a z.1),(z.1,v a z.1)),⟨⟨⟨hx,rfl⟩,hx,rfl⟩,sub_self _⟩,Prod.ext rfl he.symm⟩
  rintro ⟨⟨⟨x,w⟩,⟨y,t⟩⟩,⟨⟨⟨hx,hw⟩,hy,ht⟩,he⟩,rfl⟩
  change w = f a x at hw
  change t = v a y at ht
  subst w t
  have he : x = y := sub_eq_zero.mp he
  subst y
  exact ⟨hx,rfl⟩
theorem compose [FiniteDimensional ℝ F] {t : α → Set F} {v : α → F → V}
    (h : Known s f) (g : Known t v) (ht : ∀ a x, x ∈ s a → f a x ∈ t a) :
    Known s (fun a x => v a (f a x)) := by
  let M := fun z : (E × F) × (F × V) => z.1.2-z.2.1
  let G := fun z : (E × F) × (F × V) => (z.1.1,z.2.2)
  have hM (z) : AnalyticAt ℝ M z := (analyticAt_snd.comp analyticAt_fst).sub (analyticAt_fst.comp analyticAt_snd)
  have hG (z) : AnalyticAt ℝ G z := (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_snd.comp analyticAt_snd)
  have hh := ((Encoded.prod h g).equation M hM (fun _ _ => (smul_sub ..).symm)).map G hG (fun _ _ => rfl)
  unfold Known
  convert hh using 1
  ext a z
  constructor
  · rintro ⟨hx,he⟩
    exact ⟨((z.1,f a z.1),(f a z.1,z.2)),⟨⟨⟨hx,rfl⟩,ht _ _ hx,he⟩,sub_self _⟩,rfl⟩
  rintro ⟨⟨⟨x,w⟩,⟨y,t⟩⟩,⟨⟨⟨hx,hw⟩,hy,ht⟩,he⟩,rfl⟩
  change w = f a x at hw
  change t = v a y at ht
  subst w t
  exact ⟨hx,congrArg (v a) (sub_eq_zero.mp he).symm⟩
theorem hom (h : Known s f) (g : F → V) (n : ℕ) (hg : ∀ z, AnalyticAt ℝ g z)
    (hn : ∀ (r : ℝ) y, g (r • y) = r^(n+1) • g y) : Known s (fun a x => g (f a x)) := by
  let M := fun z : E × F => (z.1,g z.2)
  let G := fun z : ℝ × E × F => (z.1^n • z.2.1,g z.2.2)
  have hG (z) : AnalyticAt ℝ G z :=
    ((analyticAt_fst.pow n).smul (analyticAt_fst.comp analyticAt_snd)).prod ((hg _).comp (analyticAt_snd.comp analyticAt_snd))
  have he (r : ℝ) (_ : 0 < r) (z) : G (r,r • z) = r^(n+1) • M z :=
    Prod.ext (by simp [M,G,pow_succ,mul_smul]) (hn _ _)
  have hh := Encoded.image h M G _ hG he
  unfold Known
  convert hh using 1
  ext a z
  constructor
  · exact fun h => ⟨(z.1,f a z.1),⟨h.1,rfl⟩,Prod.ext rfl h.2.symm⟩
  rintro ⟨y,⟨hy,he⟩,rfl⟩
  exact ⟨hy,congrArg g he⟩
theorem linear (h : Known s f) (g : F → V) (hg : ∀ z, AnalyticAt ℝ g z)
    (hn : ∀ (r : ℝ) y, g (r • y) = r • g y) : Known s (fun a x => g (f a x)) :=
  h.hom g 0 hg (by simpa using hn)
theorem clm (h : Known s f) (g : F →L[ℝ] V) : Known s (fun a x => g (f a x)) :=
  h.linear g g.analyticAt g.map_smul
end Known
end Hilbert16.Projection
end
end -- module Hilbert16.Interior.Known
section -- module Hilbert16.Interior.KnownOps
noncomputable section
open Set
namespace Hilbert16.Projection.Known
variable {α E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {s : α → Set E} {f g : α → E → F} {k : α → E → F × V} {u v : α → E → ℝ}
theorem fst (h : Known s k) : Known s (fun a x => (k a x).1) :=
  h.linear _ (fun _ => analyticAt_fst) (fun _ _ => rfl)
theorem snd (h : Known s k) : Known s (fun a x => (k a x).2) :=
  h.linear _ (fun _ => analyticAt_snd) (fun _ _ => rfl)
theorem const [FiniteDimensional ℝ F] (hs : Encoded s) (c : F) : Known s (fun _ _ => c) :=
  parameter hs (fun _ => c)
theorem equation [FiniteDimensional ℝ F] (h : Known s f) : Encoded (fun a => {x ∈ s a | f a x = 0}) := by
  have he := (Encoded.equation h Prod.snd (fun _ => analyticAt_snd) (fun _ _ => rfl)).map
    Prod.fst (fun _ => analyticAt_fst) (fun _ _ => rfl)
  convert he using 1
  ext a x
  constructor
  · exact fun h => ⟨(x,f a x),⟨⟨h.1,rfl⟩,h.2⟩,rfl⟩
  rintro ⟨z,⟨⟨hx,he⟩,hv⟩,rfl⟩
  exact ⟨hx,he.symm.trans hv⟩
theorem positive (h : Known s u) : Encoded (fun a => {x ∈ s a | 0 < u a x}) := by
  have he := (Encoded.positive h Prod.snd (fun _ => analyticAt_snd) (fun _ _ => rfl)).map
    Prod.fst (fun _ => analyticAt_fst) (fun _ _ => rfl)
  convert he using 1
  ext a x
  constructor
  · exact fun h => ⟨(x,u a x),⟨⟨h.1,rfl⟩,h.2⟩,rfl⟩
  rintro ⟨z,⟨⟨hx,he⟩,hv⟩,rfl⟩
  exact ⟨hx,he ▸ hv⟩
theorem neg (h : Known s f) : Known s (fun a x => -f a x) :=
  h.linear _ (fun _ => analyticAt_id.neg) (fun _ _ => (smul_neg ..).symm)
variable [FiniteDimensional ℝ E]
theorem add (h : Known s f) (k : Known s g) : Known s (fun a x => f a x+g a x) :=
  (h.pair k).linear _ (fun _ => analyticAt_fst.add analyticAt_snd) (fun _ _ => (smul_add ..).symm)
theorem sub (h : Known s f) (k : Known s g) : Known s (fun a x => f a x-g a x) :=
  (h.pair k).linear _ (fun _ => analyticAt_fst.sub analyticAt_snd) (fun _ _ => (smul_sub ..).symm)
theorem smul (h : Known s u) (k : Known s f) : Known s (fun a x => u a x • f a x) := by
  refine (h.pair k).hom (fun w => w.1 • w.2) 1 (fun _ => analyticAt_fst.smul analyticAt_snd) ?_
  intro r x
  simp [smul_smul,pow_two,mul_right_comm]
theorem mul (h : Known s u) (k : Known s v) : Known s (fun a x => u a x*v a x) := h.smul k
theorem cmul {f g : α → E → ℂ} (h : Known s f) (k : Known s g) : Known s (fun a x => f a x*g a x) := by
  refine (h.pair k).hom (fun w => w.1*w.2) 1 (fun _ => analyticAt_fst.mul analyticAt_snd) ?_
  intro r x
  change (r • x.1)*(r • x.2) = r^2 • (x.1*x.2)
  simp only [Complex.real_smul,Complex.ofReal_pow]
  ring
theorem pow (h : Known s u) (n : ℕ) : Known s (fun a x => u a x^n) := by
  induction n with
  | zero => simpa using const h.domain (1:ℝ)
  | succ n ih => simpa [pow_succ] using ih.mul h
theorem sum [FiniteDimensional ℝ F] {ι : Type} {f : ι → α → E → F}
    (hs : Encoded s) (h : ∀ i, Known s (f i)) (S : Finset ι) : Known s (fun a x => ∑ i ∈ S, f i a x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const hs (0:F)
  | insert i S hi ih => simpa [hi] using (h i).add ih
theorem pi [FiniteDimensional ℝ F] {ι : Type} [Fintype ι] {f : α → E → ι → F}
    (hs : Encoded s) (h : ∀ i, Known s (fun a x => f a x i)) : Known s f := by
  classical
  let lift := fun (i : ι) (v : F) (j : ι) => if j = i then v else 0
  have hv (i) : Known s (fun a x => lift i (f a x i)) := by
    refine (h i).linear (lift i) (fun _ => AnalyticAt.pi fun j => ?_) ?_
    · split
      · exact analyticAt_id
      exact analyticAt_const
    intro r v
    ext j
    simp [lift,smul_ite]
  refine (sum hs hv Finset.univ).congr fun a x _ => ?_
  ext j
  simp [lift,Finset.sum_apply]
end Hilbert16.Projection.Known
end
end -- module Hilbert16.Interior.KnownOps
section -- module Hilbert16.Interior.Decisions
noncomputable section
open Set
namespace Hilbert16.Projection
variable {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def whereAt (s : α → Set E) (p : α → E → Prop) (a : α) := {x ∈ s a | p a x}
public structure Decision (s : α → Set E) (p : α → E → Prop) : Prop where
  yes : Encoded (whereAt s p)
  no : Encoded (whereAt s (fun a x => ¬ p a x))
variable {s : α → Set E} {p q : α → E → Prop}
namespace Decision
theorem congr (h : Decision s p) (he : ∀ a x, x ∈ s a → (p a x ↔ q a x)) : Decision s q := by
  constructor
  · convert h.yes using 1
    ext a x
    exact and_congr_right fun hx => (he a x hx).symm
  convert h.no using 1
  ext a x
  exact and_congr_right fun hx => (he a x hx).symm.not
theorem not (h : Decision s p) : Decision s (fun a x => ¬ p a x) :=
  ⟨h.no,by simpa using h.yes⟩
theorem parameter (h : Encoded s) (q : α → Prop) : Decision s (fun a _ => q a) := by
  classical
  have H (q : α → Prop) : Encoded (whereAt s (fun a _ => q a)) := by
    have h := (Known.parameter h (fun a => if q a then (0:ℝ) else 1)).equation
    convert h using 1
    ext a x
    simp [whereAt]
  exact ⟨H q,H (fun a => ¬ q a)⟩
variable [FiniteDimensional ℝ E]
theorem and (h : Decision s p) (k : Decision s q) : Decision s (fun a x => p a x ∧ q a x) := by
  constructor
  · convert h.yes.inter k.yes using 1
    ext a x
    simp only [whereAt,mem_inter_iff,mem_ofPred_eq]
    tauto
  convert h.no.union k.no using 1
  ext a x
  simp only [whereAt,mem_union,mem_ofPred_eq]
  tauto
theorem or (h : Decision s p) (k : Decision s q) : Decision s (fun a x => p a x ∨ q a x) :=
  (h.not.and k.not).not.congr fun _ _ _ => by tauto
theorem all {ι : Type} [Fintype ι] {q : ι → α → E → Prop} (hs : Encoded s)
    (h : ∀ i, Decision s (q i)) : Decision s (fun a x => ∀ i, q i a x) := by
  classical
  have H (t : Finset ι) : Decision s (fun a x => ∀ i ∈ t, q i a x) := by
    induction t using Finset.induction_on with
    | empty => simpa using parameter hs (fun _ => True)
    | insert i t _ ih => simpa using (h i).and ih
  simpa using H Finset.univ
theorem restrict {t : α → Set E} (h : Decision s p) (ht : Encoded t) (he : ∀ a, t a ⊆ s a) :
    Decision t p := by
  have H (q) (h : Encoded (whereAt s q)) : Encoded (whereAt t q) := by
    convert ht.inter h using 1
    ext a x
    exact ⟨fun h => ⟨h.1,he a h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  exact ⟨H _ h.yes,H _ h.no⟩
end Decision
namespace Known
variable {f g : α → E → ℝ}
theorem test (h : Known s f) : Decision s (fun a x => 0 < f a x) := by
  refine ⟨h.positive,?_⟩
  convert h.equation.union h.neg.positive using 1
  ext a x
  simp only [whereAt,mem_union,mem_ofPred_eq,not_lt,neg_pos,le_iff_eq_or_lt,and_or_left]
variable [FiniteDimensional ℝ E]
theorem lt (h : Known s f) (k : Known s g) : Decision s (fun a x => f a x < g a x) :=
  (k.sub h).test.congr fun _ _ _ => sub_pos
theorem le (h : Known s f) (k : Known s g) : Decision s (fun a x => f a x ≤ g a x) :=
  (k.lt h).not.congr fun _ _ _ => not_lt
theorem eq (h : Known s f) (k : Known s g) : Decision s (fun a x => f a x = g a x) :=
  ((h.le k).and (k.le h)).congr fun _ _ _ => le_antisymm_iff.symm
theorem nonzero (h : Known s f) : Decision s (fun a x => f a x ≠ 0) := (h.eq (const h.domain 0)).not
end Known
end Hilbert16.Projection
end
end -- module Hilbert16.Interior.Decisions
section -- module Hilbert16.Interior.KnownPowers
noncomputable section
open Set
namespace Hilbert16.Projection.Known
variable {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s : α → Set E} {f g : α → E → ℝ}
private theorem inversion : Known (fun _ : α => univ) (fun _ (t : ℝ) => t⁻¹) := by
  have h := ident (Encoded.univ (α := α) (E := ℝ × ℝ))
  have z := const h.domain (0:ℝ)
  have he := (((h.fst.mul h.snd).eq (const h.domain 1)).or ((h.fst.eq z).and (h.snd.eq z))).yes
  unfold Known
  convert he using 1
  ext a ⟨x,y⟩
  simp only [whereAt,mem_univ,true_and,mem_ofPred_eq]
  by_cases hx : x = 0
  · simp [hx]
  simp only [hx,false_and,or_false,← one_div,eq_div_iff hx,mul_comm]
omit [FiniteDimensional ℝ E] in
theorem inv (h : Known s f) : Known s (fun a x => (f a x)⁻¹) :=
  h.compose inversion (fun _ _ _ => mem_univ _)
theorem div (h : Known s f) (k : Known s g) : Known s (fun a x => f a x/g a x) := by
  simpa only [div_eq_mul_inv] using h.mul k.inv
theorem zpow (h : Known s f) (n : ℤ) : Known s (fun a x => f a x^n) := by
  cases n with
  | ofNat n => exact h.pow n
  | negSucc n => exact (h.pow (n+1)).inv
private theorem root (n : ℕ) (hn : n ≠ 0) :
    Known (fun _ : α => Ici 0) (fun _ (x : ℝ) => x^((n:ℝ)⁻¹)) := by
  have h := ident (Encoded.univ (α := α) (E := ℝ × ℝ))
  have z := const h.domain (0:ℝ)
  have he := ((z.le h.fst).and ((z.le h.snd).and ((h.snd.pow n).eq h.fst))).yes
  unfold Known
  convert he using 1
  ext a ⟨x,y⟩
  simp only [whereAt,mem_univ,true_and,mem_Ici,mem_ofPred_eq]
  refine and_congr_right fun hx => ?_
  have hp := Real.rpow_nonneg hx ((n:ℝ)⁻¹)
  have hv := Real.rpow_inv_natCast_pow hx hn
  exact ⟨fun h => h.symm ▸ ⟨hp,hv⟩,fun h => (pow_left_inj₀ h.1 hp hn).mp (h.2.trans hv.symm)⟩
theorem rpow (h : Known s f) (hf : ∀ a x, x ∈ s a → 0 ≤ f a x) (q : ℚ) :
    Known s (fun a x => f a x ^ (q:ℝ)) := by
  have he := h.compose (root q.den q.den_pos.ne') hf
  refine (he.zpow q.num).congr fun a x hx => ?_
  rw [← Real.rpow_intCast,← Real.rpow_mul (hf _ _ hx),Rat.cast_def,div_eq_inv_mul]
theorem abs (h : Known s f) : Known s (fun a x => |f a x|) := by
  have he := (h.pow 2).compose (root 2 (by norm_num)) (fun _ _ _ => mem_Ici.mpr (sq_nonneg _))
  refine he.congr fun a x _ => ?_
  simpa [Real.sqrt_eq_rpow] using Real.sqrt_sq_eq_abs (f a x)
variable {z : α → E → ℂ}
omit [FiniteDimensional ℝ E] in
theorem re (h : Known s z) : Known s (fun a x => (z a x).re) := h.clm Complex.reCLM
omit [FiniteDimensional ℝ E] in
theorem im (h : Known s z) : Known s (fun a x => (z a x).im) := h.clm Complex.imCLM
omit [FiniteDimensional ℝ E] in
theorem ofReal (h : Known s f) : Known s (fun a x => (f a x:ℂ)) := h.clm Complex.ofRealCLM
theorem norm (h : Known s z) : Known s (fun a x => ‖z a x‖) := by
  have hh : Known s (fun a x => ‖z a x‖^2) := by
    refine ((h.re.mul h.re).add (h.im.mul h.im)).congr fun a x _ => ?_
    rw [Complex.sq_norm]
    rfl
  have he := hh.compose (root 2 (by norm_num)) (fun _ _ _ => mem_Ici.mpr (sq_nonneg _))
  refine he.congr fun a x _ => ?_
  simpa [Real.sqrt_eq_rpow] using Real.sqrt_sq (norm_nonneg (z a x))
theorem ceq (h : Known s z) : Decision s (fun a x => z a x = 0) :=
  (h.norm.eq (const h.domain 0)).congr fun _ _ _ => norm_eq_zero
end Hilbert16.Projection.Known
end
end -- module Hilbert16.Interior.KnownPowers
section -- module Hilbert16.Interior.KnownAnalytic
noncomputable section
open Set Metric
namespace Hilbert16.Projection.Known
variable {α E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
theorem boundedGraph (q : ι → E → ℝ) (hq : ∀ i x, AnalyticAt ℝ (q i) x)
    {U K : Set E} (hu : ∀ x, x ∈ U ↔ ∀ i, 0 < q i x) (hk : IsCompact K) (hi : U ⊆ K)
    (f : E → F) (hf : AnalyticOnNhd ℝ f K) : Known (fun _ : α => U) (fun _ => f) := by
  let P := Fin 0 → ℝ
  let B : Domain (P × E) := Domain.whole
  let g := fun i (x : P × E) => q i x.2
  have hg (i x) : AnalyticAt ℝ (g i) x := (hq _ _).comp analyticAt_snd
  let D := fun i => B.restrict (g i) (fun x _ => hg i x)
  let V := Domain.all D
  let L := ({0}:Set P) ×ˢ K
  have hd (x) : x ∈ V.U ↔ x.2 ∈ U := by
    rw [Domain.mem_all,hu]
    exact forall_congr' fun _ => ⟨And.right,fun h => ⟨mem_univ _,h⟩⟩
  have hL (z) (hz : z ∈ V.U) : z ∈ L := ⟨Subsingleton.elim ..,hi ((hd _).mp hz)⟩
  let u := fun x : P × E => (x.2,f x.2)
  let G : Datum P E ℝ := ⟨V,fun _ => 0,fun _ _ => analyticAt_const⟩
  have hm (i j z) : AnalyticAt ℝ ((D i).g j) z := by
    exact Fin.cases (hg _ _) (fun k => Fin.elim0 k) j
  have hh : CompactData G u L :=
    ⟨isCompact_singleton.prod hk,hL,fun _ _ => analyticAt_const,fun j z _ => hm _ _ z,
      fun z hz => analyticAt_snd.prod ((hf _ hz.2).comp analyticAt_snd)⟩
  have h := (Presented.basic (Basic.of_data G (fun _ : α => 0) u L hh)).encoded
  unfold Known
  convert h using 1
  ext a z
  constructor
  · exact fun h => ⟨z.1,⟨(hd _).mpr h.1,rfl⟩,Prod.ext rfl h.2.symm⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨(hd _).mp hx.1,rfl⟩
theorem polydisc {c : ι → ℂ} {r : ℝ} (hr : 0 < r) {f : (ι → ℂ) → F}
    (hf : AnalyticOnNhd ℝ f (closedBall c r)) :
    Known (fun _ : α => ball c r) (fun _ => f) := by
  let q := fun i (z : ι → ℂ) => r^2 - Complex.normSq (z i - c i)
  have hq (i z) : AnalyticAt ℝ (q i) z := by
    have hu : AnalyticAt ℝ (fun w : ι → ℂ => w i-c i) z :=
      ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).analyticAt _).sub analyticAt_const
    have h₁ := (Complex.reCLM.analyticAt _).comp hu
    have h₂ := (Complex.imCLM.analyticAt _).comp hu
    exact analyticAt_const.sub ((h₁.mul h₁).add (h₂.mul h₂))
  refine boundedGraph q hq ?_ (isCompact_closedBall _ _) ball_subset_closedBall f hf
  intro x
  rw [mem_ball,dist_pi_lt_iff hr]
  refine forall_congr' fun i => ?_
  simp only [dist_eq_norm,q,sub_pos,← Complex.sq_norm,sq_lt_sq₀ (norm_nonneg _) hr.le]
end Hilbert16.Projection.Known
end
end -- module Hilbert16.Interior.KnownAnalytic
section -- module Hilbert16.Interior.KnownLabels
noncomputable section
open Set
namespace Hilbert16.Projection
open Interior.Base
variable {α β E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] {s : α → Set E} {x : α → E → ℝ} {ε : ℝ}
namespace Known
variable (h : Known s x) (p : α → β) (A : Label β ι ε)
include h
theorem clock : Known s (fun a y => A.clock (p a) (x a y)) := by
  have hc := parameter h.domain (fun a => A.center (p a))
  unfold Label.clock side
  cases A.direction
  · exact hc.sub h
  exact h.sub hc
theorem radius (hp : ∀ a y, y ∈ s a → 0 ≤ x a y) (T : Radius β) :
    Known s (fun a y => T.eval (p a) (x a y)) :=
  (parameter h.domain (fun a => T.scale (p a))).mul (h.rpow hp T.weight)
theorem term (hp : ∀ a y, y ∈ s a → 0 ≤ x a y) (r : α → ℝ) (T : Term β) :
    Known s (fun a y => T.eval (p a) (r a) (x a y)) :=
  (parameter h.domain (fun a => T.coefficient (p a) (r a))).cmul (h.rpow hp T.weight).ofReal
variable (hr : ∀ a y, y ∈ s a → x a y ∈ A.region (p a))
include hr
theorem bare (i : ι) : Known s (fun a y => A.bare (p a) (x a y) i) :=
  (h.clock p A).term p (fun a y h => (hr a y h).1.le) (A.center ∘ p) (A.chart.lead i)
theorem unit : Known s (fun a y => A.unit (p a) (x a y)) := by
  have ht : Known s (fun a y => A.chart.args (p a) (A.center (p a)) (A.clock (p a) (x a y))) :=
    pi h.domain fun i => (h.clock p A).term p (fun a y h => (hr a y h).1.le) (A.center ∘ p) (A.chart.input i)
  exact ht.compose (polydisc A.chart.pos A.chart.analytic) (fun a y h =>
    Metric.ball_subset_ball (half_le_self A.chart.pos.le) (hr a y h).2)
theorem run (i : ι) : Known s (fun a y => A.run (p a) (x a y) i) :=
  (h.bare p A hr i).cmul ((h.unit p A hr).clm (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ))
end Known
namespace Encoded
omit [FiniteDimensional ℝ E] in
theorem cases {s : α → Set E} (index : α → ι)
    (h : ∀ i, Encoded (fun a : {a // index a = i} => s a.val)) : Encoded s := by
  classical
  have H (i) : Encoded (fun a => if index a = i then s a else ∅) := by
    by_cases he : ∃ a, index a = i
    swap
    · push Not at he
      simpa [he] using (empty (α := α) (E := E))
    obtain ⟨b,hb⟩ := he
    let f := fun a => if h : index a = i then (⟨a,h⟩ : {a // index a = i}) else ⟨b,hb⟩
    have hv := (Decision.parameter ((h i).reparam f) (fun a => index a = i)).yes
    convert hv using 1
    ext a x
    by_cases he : index a = i <;> simp [he,f,whereAt]
  convert all H using 1
  ext a x
  simp
omit [FiniteDimensional ℝ E] in
theorem choose {t : ι → α → Set E} (h : ∀ i, Encoded (t i)) (k : α → ι) :
    Encoded (fun a => t (k a) a) := by
  refine cases k fun i => ?_
  convert (h i).reparam (fun a : {a // k a = i} => a.val) using 1
  funext a
  rw [a.property]
end Encoded
end Hilbert16.Projection
end
end -- module Hilbert16.Interior.KnownLabels
section -- module Hilbert16.Interior.DecisionList
noncomputable section
open Set Filter
namespace Hilbert16.Projection
variable {α ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {s : α → Set E} {p q : α → E → Prop}
omit [FiniteDimensional ℝ E] in
theorem Decision.nest (h : Decision s p) (g : Decision (whereAt s p) q) :
    Decision s (fun a x => p a x ∧ q a x) := by
  constructor
  · convert g.yes using 1
    ext a x
    exact and_assoc.symm
  convert h.no.union g.no using 1
  ext a x
  simp only [whereAt,mem_ofPred_eq,mem_union]
  tauto
theorem Known.interval {f : α → E → ℝ} (h : Known s f) (I : α → Set ℝ)
    (ho : ∀ a, IsOpen (I a)) (hi : ∀ a, (I a).OrdConnected) :
    Decision s (fun a x => f a x ∈ I a) := by
  have hs := h.domain
  have he := Decision.parameter hs (fun a => (I a).Nonempty)
  have h₁ := (Decision.parameter hs (fun a => ¬ BddBelow (I a))).or
    ((Known.parameter hs (fun a => sInf (I a))).lt h)
  have h₂ := (Decision.parameter hs (fun a => ¬ BddAbove (I a))).or
    (h.lt (Known.parameter hs (fun a => sSup (I a))))
  refine (he.and (h₁.and h₂)).congr fun a x _ => ?_
  constructor
  · rintro ⟨he,hl,hu⟩
    have hv : ∃ y ∈ I a, y < f a x := by
      by_contra! hn
      exact hl.elim (fun h => h ⟨_,hn⟩) (fun h => h.not_ge (le_csInf he hn))
    have hw : ∃ z ∈ I a, f a x < z := by
      by_contra! hn
      exact hu.elim (fun h => h ⟨_,hn⟩) (fun h => h.not_ge (csSup_le he hn))
    obtain ⟨y,hy,hl⟩ := hv
    obtain ⟨z,hz,hu⟩ := hw
    exact (hi a).out hy hz ⟨hl.le,hu.le⟩
  intro hv
  obtain ⟨l,u,⟨hl,hu⟩,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((ho a).mem_nhds hv)
  obtain ⟨z,hz,hz'⟩ := exists_between hl
  obtain ⟨w,hw,hw'⟩ := exists_between hu
  refine ⟨⟨_,hv⟩,?_,?_⟩
  · by_cases he : BddBelow (I a)
    · exact Or.inr ((csInf_le he (hi ⟨hz,hz'.trans hu⟩)).trans_lt hz')
    exact Or.inl he
  by_cases he : BddAbove (I a)
  · exact Or.inr (hw.trans_le (le_csSup he (hi ⟨hl.trans hw,hw'⟩)))
  exact Or.inl he
namespace Selection
variable (t : ι → α → E → Prop)
public def first (i : Option ι) (a : α) (x : E) : Prop :=
  match i with
  | none => ∀ j, ¬ t j a x
  | some i => t i a x ∧ ∀ j, Fintype.equivFin ι i ≤ Fintype.equivFin ι j ∨ ¬ t j a x
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem unique (a : α) (x : E) : ∃! i, first t i a x := by
  classical
  by_cases h : ∃ i, t i a x
  · let S := Finset.univ.filter fun i => t i a x
    have hm (i) : i ∈ S ↔ t i a x := by simp [S]
    obtain ⟨j,hj⟩ := h
    obtain ⟨i,hi,h₁⟩ := Finset.exists_min_image S (Fintype.equivFin ι) ⟨j,(hm _).mpr hj⟩
    have h₂ : first t (some i) a x := by
      refine ⟨(hm _).mp hi,fun j => ?_⟩
      by_cases h : t j a x
      · exact Or.inl (h₁ _ ((hm _).mpr h))
      exact Or.inr h
    refine ⟨some i,h₂,?_⟩
    rintro (_|k) h₃
    · exact (h₃ _ h₂.1).elim
    exact congrArg some ((Fintype.equivFin ι).injective (le_antisymm
      ((h₃.2 _).resolve_right (not_not.mpr h₂.1)) ((h₂.2 _).resolve_right (not_not.mpr h₃.1))))
  push Not at h
  refine ⟨none,h,?_⟩
  rintro (_|k) h'
  · rfl
  exact (h _ h'.1).elim
theorem decision (hs : Encoded s) (h : ∀ i, Decision s (t i)) (i : Option ι) : Decision s (first t i) := by
  cases i with
  | none => exact Decision.all hs (fun j => (h j).not)
  | some i =>
    exact (h i).and (Decision.all hs (fun j =>
      (Decision.parameter hs (fun _ => Fintype.equivFin ι i ≤ Fintype.equivFin ι j)).or (h j).not))
theorem presented (hs : Encoded s) (h : ∀ i, Decision s (t i))
    {K : Set E} (hK : IsCompact K) (hk : ∀ a, s a ⊆ K) :
    Presented (fun z : Option ι × α => whereAt s (first t z.1) z.2) := by
  have he := Encoded.choose (fun i => (decision t hs h i).yes.reparam (Prod.snd : Option ι × α → α)) Prod.fst
  exact he.bounded hK (fun a _ h => hk _ h.1)
end Selection
end Hilbert16.Projection
end
end -- module Hilbert16.Interior.DecisionList
section -- module Hilbert16.Interior.PoleSplit
noncomputable section
open Set
namespace Hilbert16.Interior.Poles
open Scalar Base
variable {m : ℕ} {ε : ℝ}
public def Comparable (H a b : ℝ) := a ≤ H*b ∧ b ≤ H*a
private theorem compare_power {x y H : ℝ} {n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 1 ≤ H) (hn : 0 < n) (he : x^n ≤ H*y^n) : x ≤ H*y := by
  refine (pow_le_pow_iff_left₀ hx (mul_nonneg (zero_le_one.trans hc) hy) hn.ne').mp ?_
  rw [mul_pow]
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hy _))
  simpa using (pow_le_pow_right₀ hc hn)
theorem comparable_terms {a : Coeff m} {u H : ℝ} (hu : 0 < u) (hc : 1 ≤ H)
    {i j : Fin (m+1)} (hij : i < j) (hi : a i ≠ 0) (hj : a j ≠ 0)
    (he : Comparable H (‖a i‖*u^i.val) (‖a j‖*u^j.val)) :
    Comparable H u (rootScale a i j) := by
  let n := j.val-i.val
  let s := rootScale a i j
  let k := ‖a j‖*u^i.val
  have hn : 0 < n := by unfold n; omega
  have h := div_pos (norm_pos_iff.mpr hi) (norm_pos_iff.mpr hj)
  have hs : 0 < s := Real.rpow_pos_of_pos h _
  have he' : s^n = ‖a i‖/‖a j‖ := Real.rpow_inv_natCast_pow h.le hn.ne'
  have hk : 0 < k := mul_pos (norm_pos_iff.mpr hj) (pow_pos hu _)
  have h₁ : ‖a i‖*u^i.val = s^n*k := by
    simp only [k,he',← mul_assoc,div_mul_cancel₀ _ (norm_pos_iff.mpr hj).ne']
  have h₂ : ‖a j‖*u^j.val = u^n*k := by
    rw [show j.val = n+i.val by unfold n; omega,pow_add]
    unfold k
    ring
  rw [Comparable,h₁,h₂,← mul_assoc H,← mul_assoc H] at he
  exact ⟨compare_power hu.le hs.le hc hn (le_of_mul_le_mul_right he.2 hk),
    compare_power hs.le hu.le hc hn (le_of_mul_le_mul_right he.1 hk)⟩
public structure Dominant (a : Coeff m) (u H : ℝ) (i : Fin (m+1)) : Prop where
  alive : a i ≠ 0
  small : ∀ j, j ≠ i → H*(‖a j‖*u^j.val) ≤ ‖a i‖*u^i.val
theorem dominates {a : Coeff m} (ha : a ≠ 0) {u H : ℝ} (hu : 0 < u) (hc : 1 ≤ H)
    (hh : ∀ i j, i < j → ¬ Comparable H u (rootScale a i j)) :
    ∃ i, Dominant a u H i := by
  let f := fun i => ‖a i‖*u^i.val
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hn : a i ≠ 0 := by
    intro h
    apply ha
    funext j
    have he := hi j (Finset.mem_univ _)
    simp only [f,h,norm_zero,zero_mul] at he
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left he (pow_pos hu _))
  refine ⟨i,hn,fun j hj => ?_⟩
  by_cases h : a j = 0
  · simp [h]; positivity
  by_contra! he
  have he' := (hi j (Finset.mem_univ _)).trans (le_mul_of_one_le_left (show 0 ≤ f i by unfold f; positivity) hc)
  rcases lt_or_gt_of_ne hj with h₁|h₁
  · exact hh j i h₁ (comparable_terms hu hc h₁ h hn ⟨he',he.le⟩)
  exact hh i j h₁ (comparable_terms hu hc h₁ hn h ⟨he.le,he'⟩)
public inductive Test (m : ℕ)
  | pole (i : Fin (m+1))
  | num (i j : Fin (m+1))
  deriving Fintype
public def Test.radius (A : Code m ε) (r : Ray m) : Test m → Radius (Connector.Data m)
  | .pole i => A.radius (.pole r i)
  | .num i j => (A.radius (.num r i)).ratio (A.radius (.num r j)) (j.val-i.val)
variable {p : Connector.Data m} {I : Set ℝ} {A : Code m ε} (B : Slice p I A)
public def rawNum (A : Code m ε) (p : Connector.Data m) (r : Ray m) (x : ℝ) (i) := A.bare p x (.num r i)
public def rawPole (A : Code m ε) (p : Connector.Data m) (r : Ray m) (x : ℝ) (i) := A.bare p x (.pole r i)
theorem Test.num_eq {x : ℝ} (hx : x ∈ A.region p) (r : Ray m) (i j : Fin (m+1)) :
    (Test.radius A r (.num i j)).eval p (A.clock p x) = rootScale (rawNum A p r x) i j := by
  have ht : 0 < A.clock p x := hx.1
  rw [radius,Radius.eval_ratio _ _ _ _ ht,Label.eval_radius _ _ hx,Label.eval_radius _ _ hx]
  rfl
public def Far (A : Code m ε) (p : Connector.Data m) (r : Ray m) (x u H : ℝ)
    (i : Fin (m+1)) (large : Fin (m+1) → Bool) :=
  Dominant (rawNum A p r x) u H i ∧ ∀ j,
    if large j then H*u ≤ ‖rawPole A p r x j‖ else H*‖rawPole A p r x j‖ ≤ u
theorem split {x u H : ℝ} (hx : x ∈ A.region p) (hu : 0 < u) (hH : 1 ≤ H) (r : Ray m) :
    rawNum A p r x = 0 ∨ (∃ t : Test m, Comparable H u ((t.radius A r).eval p (A.clock p x))) ∨
      ∃ i large, Far A p r x u H i large := by
  classical
  by_cases he : rawNum A p r x = 0
  · exact Or.inl he
  right
  by_cases hh : ∃ t : Test m, Comparable H u ((t.radius A r).eval p (A.clock p x))
  · exact Or.inl hh
  right
  push Not at hh
  obtain ⟨i,hi⟩ := dominates he hu hH (fun j k _ => by rw [← Test.num_eq hx]; exact hh (.num j k))
  refine ⟨i,fun j => decide (H*u ≤ ‖rawPole A p r x j‖),hi,fun j => ?_⟩
  by_cases h : H*u ≤ ‖rawPole A p r x j‖
  · simp [h]
  simp only [h,decide_false,Bool.false_eq_true,↓reduceIte]
  by_contra! ha
  have hc := hh (.pole j)
  rw [Test.radius,Label.eval_radius _ _ hx] at hc
  exact hc ⟨ha.le,le_of_not_ge h⟩
end Hilbert16.Interior.Poles
end
end -- module Hilbert16.Interior.PoleSplit
section -- module Hilbert16.Interior.FarShape
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Hilbert16.Interior.Poles
open Scalar Base
public structure Choice (m : ℕ) where
  ray : Ray m
  degree : Fin (m+1)
  dominant : Fin (m+1)
  large : Fin (m+1) → Bool
  deriving Fintype
namespace Choice
variable {m : ℕ} (F : Choice m)
public abbrev Input (m : ℕ) := (Signal m → ℂ) × Coeff m × Coeff m
public def defaultAt (m : ℕ) : Input m := (1,0,0)
public def top (w : Input m) :=
  ∑ j, (if j = F.dominant then 1 else w.2.1 j) * w.1 (.num F.ray j)
public def localPole (w : Input m) (j : Fin (m+1)) :=
  if F.large j then w.1 (.pole F.ray j)-w.2.2 j else 1-w.2.2 j*w.1 (.pole F.ray j)
public def bottom (w : Input m) :=
  w.1 (.leading F.degree) * ∏ j : Fin F.degree.val, F.localPole w (index F.degree j)
public def shape (w : Input m) := F.top w / F.bottom w
public def velocity (w : Input m) : Input m :=
  (0,fun j => ((j.val:ℂ)-(F.dominant.val:ℂ))*w.2.1 j,fun j => if F.large j then w.2.2 j else -w.2.2 j)
public def variation (w : Input m) := fderiv ℂ F.shape w (F.velocity w)
@[simp] theorem base_top : F.top (defaultAt m) = 1 := by simp [top,defaultAt]
@[simp] theorem base_bottom : F.bottom (defaultAt m) = 1 := by simp [bottom,localPole,defaultAt]
@[simp] theorem base_shape : F.shape (defaultAt m) = 1 := by simp [shape]
@[simp] theorem base_velocity : F.velocity (defaultAt m) = 0 := by ext <;> simp [velocity,defaultAt]
@[simp] theorem base_variation : F.variation (defaultAt m) = 0 := by simp [variation]
theorem analytic_top (p : Input m) : AnalyticAt ℂ F.top p := by
  refine Finset.analyticAt_fun_sum _ fun j _ => AnalyticAt.mul ?_ ?_
  · split
    · exact analyticAt_const
    exact (analyticAt_pi_iff.mp (analyticAt_fst.comp analyticAt_snd)) j
  exact (analyticAt_pi_iff.mp analyticAt_fst) _
theorem analytic_pole (p : Input m) (j : Fin (m+1)) :
    AnalyticAt ℂ (fun w => F.localPole w j) p := by
  have h₁ : AnalyticAt ℂ (fun w : Input m => w.1 (.pole F.ray j)) p :=
    (analyticAt_pi_iff.mp analyticAt_fst) _
  have h₂ : AnalyticAt ℂ (fun w : Input m => w.2.2 j) p :=
    (analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_snd)) j
  unfold localPole
  split
  · exact h₁.sub h₂
  exact analyticAt_const.sub (h₂.mul h₁)
theorem analytic_bottom (p : Input m) : AnalyticAt ℂ F.bottom p :=
  ((analyticAt_pi_iff.mp (show AnalyticAt ℂ Prod.fst p from analyticAt_fst)) (Signal.leading F.degree)).mul
    (Finset.analyticAt_fun_prod _ fun _ _ => F.analytic_pole p _)
theorem analytic_shape {p : Input m} (h : F.bottom p ≠ 0) : AnalyticAt ℂ F.shape p :=
  (F.analytic_top p).div (F.analytic_bottom p) h
theorem flow : Continuous F.velocity := by
  unfold velocity
  refine continuous_const.prodMk ((continuous_pi fun j => ?_).prodMk (continuous_pi fun j => ?_))
  · fun_prop
  split <;> fun_prop
theorem continuous_variation {p : Input m} (h : F.bottom p ≠ 0) : ContinuousAt F.variation p :=
  (F.analytic_shape h).fderiv.continuousAt.clm_apply F.flow.continuousAt
theorem uniform_shape (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ (F : Choice m) (p : Input m), p ∈ closedBall (defaultAt m) δ →
      F.bottom p ≠ 0 ∧ AnalyticAt ℂ F.shape p ∧ ‖F.shape p-1‖ < ε ∧ ‖F.variation p‖ < ε := by
  have h : ∀ᶠ p in 𝓝 (defaultAt m), ∀ F : Choice m,
      F.bottom p ≠ 0 ∧ AnalyticAt ℂ F.shape p ∧ ‖F.shape p-1‖ < ε ∧ ‖F.variation p‖ < ε := by
    refine eventually_all.mpr fun F => ?_
    have hn : F.bottom (defaultAt m) ≠ 0 := by simp
    have hh := (F.analytic_bottom _).continuousAt.eventually_ne hn
    have h₁ := ((F.analytic_shape hn).continuousAt.sub (continuousAt_const (y := (1:ℂ)))).norm
    have h₂ := (F.continuous_variation hn).norm
    filter_upwards [hh,h₁.eventually_lt_const (by simpa using he),h₂.eventually_lt_const (by simpa using he)]
      with p hn hu hv
    exact ⟨hn,F.analytic_shape hn,hu,hv⟩
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨r/2,half_pos hr,fun F p hp => h (closedBall_subset_ball (half_lt_self hr) hp) F⟩
end Choice
end Hilbert16.Interior.Poles
end
end -- module Hilbert16.Interior.FarShape
section -- module Hilbert16.Interior.FarCorrection
noncomputable section
open Set Metric
namespace Hilbert16.Interior.Poles.Choice
open Scalar Base
variable {m : ℕ} (F : Choice m)
public def centerTerm (n : Coeff m) (u : ℂ) := n F.dominant*u^F.dominant.val
public def relative (n : Coeff m) (u : ℂ) (j : Fin (m+1)) :=
  if j = F.dominant then 0 else (n j*u^j.val)/F.centerTerm n u
public def axis (b : Coeff m) (u : ℂ) (j : Fin (m+1)) := if F.large j then -b j else u
public def ratio (b : Coeff m) (u : ℂ) (j : Fin (m+1)) := if F.large j then u/b j else b j/u
public def packet (U : Signal m → ℂ) (n b : Coeff m) (u : ℂ) : Input m := (U,F.relative n u,F.ratio b u)
public def baseDen (a : ℂ) (b : Coeff m) (u : ℂ) :=
  a*(F.ray.sign:ℂ)^F.degree.val*∏ j : Fin F.degree.val, F.axis b u (index F.degree j)
variable {U : Signal m → ℂ} {n b : Coeff m} {u : ℂ}
theorem top_eq (h : F.centerTerm n u ≠ 0) :
    F.centerTerm n u * F.top (F.packet U n b u) = poly (fun j => n j*U (.num F.ray j)) u := by
  simp only [top,packet,poly,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases he : j = F.dominant
  · simp [he,centerTerm,mul_comm,mul_left_comm,mul_assoc]
  simp only [he,↓reduceIte,relative,← mul_assoc,mul_div_cancel₀ _ h]
  ring
theorem pole_eq (hu : u ≠ 0) (j : Fin (m+1)) (h : F.large j → b j ≠ 0) :
    F.axis b u j * F.localPole (F.packet U n b u) j = u-b j*U (.pole F.ray j) := by
  unfold axis localPole packet ratio
  by_cases he : F.large j
  · simp only [he,↓reduceIte]
    field_simp [h he]; ring
  simp only [if_neg he]
  field_simp
theorem bottom_eq (a : ℂ) (hu : u ≠ 0) (h : ∀ j, F.large j → b j ≠ 0) :
    F.baseDen a b u * F.bottom (F.packet U n b u) =
      (a*U (.leading F.degree))*(F.ray.sign:ℂ)^F.degree.val*
        ∏ j : Fin F.degree.val, (u-b (index F.degree j)*U (.pole F.ray (index F.degree j))) := by
  have he := fun j => F.pole_eq (U := U) (n := n) hu j (h j)
  simp only [← he,Finset.prod_mul_distrib,baseDen,bottom,packet]
  ring
variable {H δ : ℝ}
theorem bounds {u : ℝ} (hu : 0 < u) (hh : 0 < H)
    (hn : Dominant n u H F.dominant)
    (hb : ∀ j, if F.large j then H*u ≤ ‖b j‖ else H*‖b j‖ ≤ u) :
    F.centerTerm n u ≠ 0 ∧ (∀ j, F.large j → b j ≠ 0) ∧
      ‖F.relative n u‖ ≤ H⁻¹ ∧ ‖F.ratio b u‖ ≤ H⁻¹ := by
  have h : ‖(u:ℂ)‖ = u := by simp [abs_of_pos hu]
  have h₁ : F.centerTerm n u ≠ 0 := mul_ne_zero hn.alive (pow_ne_zero _ (by exact_mod_cast hu.ne'))
  have h₂ (j) (hj : F.large j) : b j ≠ 0 :=
    norm_pos_iff.mp ((mul_pos hh hu).trans_le (by simpa [hj] using hb j))
  have he {x y : ℂ} (hy : y ≠ 0) (he : H*‖x‖ ≤ ‖y‖) : ‖x/y‖ ≤ H⁻¹ := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hy),le_inv_mul_iff₀ hh]
    exact he
  refine ⟨h₁,h₂,(pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hh.le)).mpr fun j => ?_,
    (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hh.le)).mpr fun j => ?_⟩
  · unfold relative
    split
    · simpa using hh.le
    rename_i hj
    exact he h₁ (by simpa only [centerTerm,norm_mul,norm_pow,h] using hn.small _ hj)
  unfold ratio
  by_cases hj : F.large j
  · rw [if_pos hj]
    exact he (h₂ j hj) (by simpa [hj,abs_of_pos hu] using hb j)
  rw [if_neg hj]
  exact he (by exact_mod_cast hu.ne') (by simpa [hj,abs_of_pos hu] using hb j)
theorem inside (hU : ∀ i, ‖U i-1‖ ≤ δ) (hn : ‖F.relative n u‖ ≤ δ) (hb : ‖F.ratio b u‖ ≤ δ) :
    F.packet U n b u ∈ closedBall (defaultAt m) δ := by
  have h : 0 ≤ δ := (norm_nonneg _).trans hn
  rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq]
  refine max_le ((dist_pi_le_iff h).mpr fun i => ?_) (max_le ?_ ?_)
  · simpa [packet,defaultAt,dist_eq_norm] using hU i
  · simpa [packet,defaultAt] using hn
  simpa [packet,defaultAt] using hb
end Hilbert16.Interior.Poles.Choice
end
end -- module Hilbert16.Interior.FarCorrection
section -- module Hilbert16.Interior.FarTerms
noncomputable section
open Set
namespace Hilbert16.Interior.Poles.Choice
open Scalar Base
variable {m : ℕ} {ε : ℝ} (F : Choice m) (A : Code m ε)
public abbrev Mon (m : ℕ) := BiTerm (Connector.Data m)
public def numTerm (j : Fin (m+1)) : Mon m := .ofTerm A.center (A.chart.lead (.num F.ray j)) j.val
public def poleTerm (j : Fin (m+1)) : Mon m := .ofTerm A.center (A.chart.lead (.pole F.ray j))
public def correction (j : Fin (m+1)) : Mon m :=
  if j = F.dominant then .const 0 else (F.numTerm A j).div (F.numTerm A F.dominant)
public def poleRatio (j : Fin (m+1)) : Mon m :=
  if F.large j then BiTerm.vertical.div (F.poleTerm A j) else (F.poleTerm A j).div .vertical
public def poleAxis (j : Fin (m+1)) : Mon m :=
  if F.large j then (BiTerm.const (-1)).mul (F.poleTerm A j) else .vertical
public def leadingDen : Mon m :=
  ((BiTerm.ofTerm A.center (A.chart.lead (.leading F.degree))).mul
    (.const ((F.ray.sign:ℂ)^F.degree.val))).mul
    (.prod Finset.univ fun j => F.poleAxis A (index F.degree j))
public def leadingRatio : Mon m := (F.numTerm A F.dominant).div (F.leadingDen A)
variable (p : Connector.Data m) {x u : ℝ}
theorem eval_num (j : Fin (m+1)) :
    (F.numTerm A j).eval p (A.clock p x) u = rawNum A p F.ray x j*(u:ℂ)^j.val := by
  simp [numTerm,BiTerm.eval_ofTerm,rawNum,Label.bare]
theorem eval_pole (j : Fin (m+1)) :
    (F.poleTerm A j).eval p (A.clock p x) u = rawPole A p F.ray x j := by
  simp [poleTerm,BiTerm.eval_ofTerm,rawPole,Label.bare]
variable (hx : 0 < A.clock p x) (hu : 0 < u)
include hx hu
theorem eval_correction (j : Fin (m+1)) :
    (F.correction A j).eval p (A.clock p x) u = F.relative (rawNum A p F.ray x) u j := by
  unfold correction relative
  split <;> simp [BiTerm.eval_const,BiTerm.eval_div _ hx hu,eval_num,centerTerm]
theorem eval_ratio (j : Fin (m+1)) :
    (F.poleRatio A j).eval p (A.clock p x) u = F.ratio (rawPole A p F.ray x) u j := by
  unfold poleRatio ratio
  split <;> simp [BiTerm.eval_vertical,BiTerm.eval_div _ hx hu,eval_pole]
theorem eval_axis (j : Fin (m+1)) :
    (F.poleAxis A j).eval p (A.clock p x) u = F.axis (rawPole A p F.ray x) u j := by
  unfold poleAxis axis
  split <;> simp [BiTerm.eval_vertical,BiTerm.eval_mul _ hx hu,eval_pole,BiTerm.eval_const]
theorem eval_leading :
    (F.leadingRatio A).eval p (A.clock p x) u =
      F.centerTerm (rawNum A p F.ray x) u / F.baseDen (A.bare p x (.leading F.degree)) (rawPole A p F.ray x) u := by
  simp [leadingRatio,leadingDen,BiTerm.eval_mul _ hx hu,BiTerm.eval_div _ hx hu,BiTerm.eval_prod _ hx hu,
    BiTerm.eval_ofTerm,BiTerm.eval_const,eval_axis _ _ _ hx hu,eval_num,centerTerm,baseDen,Label.bare]
omit hx hu
public def physical (x u : ℝ) :=
  F.packet (A.unit p x) (rawNum A p F.ray x) (rawPole A p F.ray x) u
theorem physical_eq (hx : 0 < A.clock p x) (hu : 0 < u) :
    F.physical A p x u =
      (A.unit p x,fun j => (F.correction A j).eval p (A.clock p x) u,
        fun j => (F.poleRatio A j).eval p (A.clock p x) u) := by
  simp [physical,packet,eval_correction _ _ _ hx hu,eval_ratio _ _ _ hx hu]
end Hilbert16.Interior.Poles.Choice
end
end -- module Hilbert16.Interior.FarTerms
section -- module Hilbert16.Interior.FarAnnulus
noncomputable section
open Set Metric
namespace Hilbert16.Interior.Poles.Choice
open Scalar Base
variable {m : ℕ} (F : Choice m)
public def move (w : Input m) (t : ℂ) : Input m :=
  (w.1,fun j => w.2.1 j*(t^j.val / t^F.dominant.val),fun j => if F.large j then w.2.2 j*t else w.2.2 j/t)
theorem at_one (w : Input m) : F.move w 1 = w := by simp [move]
theorem move_packet (U : Signal m → ℂ) (n b : Coeff m) (u t : ℂ) :
    F.move (F.packet U n b u) t = F.packet U n b (u*t) := by
  unfold move packet
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · simp only [relative,centerTerm]
    split
    · simp
    rw [mul_pow,mul_pow,div_mul_div_comm,mul_assoc,mul_assoc]
  simp only [ratio]
  split <;> simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
theorem move_rate (w : Input m) : HasDerivAt (F.move w) (F.velocity w) 1 := by
  have ht := hasDerivAt_id (1:ℂ)
  refine (hasDerivAt_const _ w.1).prodMk ((hasDerivAt_pi.mpr fun j => ?_).prodMk (hasDerivAt_pi.mpr fun j => ?_))
  · have h := ((ht.pow j.val).div (ht.pow F.dominant.val) (by simp)).const_mul (w.2.1 j)
    simpa [mul_comm] using h
  by_cases h : F.large j
  · simpa [h] using ht.const_mul (w.2.2 j)
  simpa [h] using (hasDerivAt_const _ (w.2.2 j)).fun_div ht (by simp)
theorem derivative (U : Signal m → ℂ) (n b : Coeff m) (u : ℂ) (h : F.bottom (F.packet U n b u) ≠ 0) :
    HasDerivAt (fun t : ℂ => F.shape (F.packet U n b (u*t))) (F.variation (F.packet U n b u)) 1 := by
  let w := F.packet U n b u
  have ha : AnalyticAt ℂ F.shape (F.move w 1) := by rw [at_one]; exact F.analytic_shape h
  have he := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt _ (F.move_rate w)
  simpa only [variation,at_one,Function.comp_def,w,move_packet] using he
variable {ε : ℝ} {A : Code m ε} {p : Connector.Data m} {I : Set ℝ} (B : Slice p I A)
theorem physical_inside {x u H δ : ℝ} (hx : x ∈ A.region p) (hu : 0 < u) (hh : 0 < H)
    (hε : ε ≤ δ) (hδ : H⁻¹ ≤ δ) (hf : Far A p F.ray x u H F.dominant F.large) :
    F.physical A p x u ∈ closedBall (defaultAt m) δ := by
  obtain ⟨_,_,hn,hb⟩ := F.bounds hu hh hf.1 hf.2
  exact F.inside (fun i => (A.close _ hx i).le.trans hε) (hn.trans hδ) (hb.trans hδ)
theorem annulus {x u H : ℝ} (hx : x ∈ I) (hu : 0 < u) (hh : 0 < H) (hd : F.degree = B.degree)
    (hf : Far A p F.ray x u H F.dominant F.large) :
    let den := F.ray.translated (specialize p.1 x) (B.roots x)
    let num := F.ray.cleared (specialize p.1 x) (specialize p.2 x) (B.roots x) (Poles.velocity B.roots x)
    poly num u / poly den u = (F.leadingRatio A).eval p (A.clock p x) u * F.shape (F.physical A p x u) := by
  obtain ⟨hn,hb,_,_⟩ := F.bounds hu hh hf.1 hf.2
  let n := rawNum A p F.ray x
  let b := rawPole A p F.ray x
  let a := A.bare p x (.leading F.degree)
  let U := A.unit p x
  have he (i) : A.bare p x i*U i = values p B.roots x i := congrFun (B.agrees hx) _
  have hl : ListAt (specialize p.1 x) (B.roots x) F.degree := hd.symm ▸ B.moving.factor x hx
  have h₁ : F.centerTerm n u * F.top (F.physical A p x u) =
      poly (F.ray.cleared (specialize p.1 x) (specialize p.2 x) (B.roots x) (Poles.velocity B.roots x)) u := by
    refine (F.top_eq (U := U) (b := b) hn).trans ?_
    exact congrArg (fun c => poly c u) (funext fun j => he (.num F.ray j))
  have h₂ : F.baseDen a b u * F.bottom (F.physical A p x u) =
      poly (F.ray.translated (specialize p.1 x) (B.roots x)) u := by
    rw [F.ray.factor hl]
    refine (F.bottom_eq (n := n) (U := U) a (u := (u:ℂ)) (by exact_mod_cast hu.ne') hb).trans ?_
    have hv (i) : b i * U (.pole F.ray i) = F.ray.poleAt (B.roots x) i := he (.pole F.ray i)
    have ha : a * U (.leading F.degree) = specialize p.1 x F.degree := he (.leading F.degree)
    rw [ha]
    change _ * ∏ j : Fin F.degree.val, ((u:ℂ)-b (index F.degree j)*U (.pole F.ray (index F.degree j))) = _
    simp only [hv]
  dsimp only
  rw [eval_leading _ _ _ (B.region hx).1 hu,shape,div_mul_div_comm,← h₁,← h₂]
end Hilbert16.Interior.Poles.Choice
end
end -- module Hilbert16.Interior.FarAnnulus
section -- module Hilbert16.Interior.PoleBins
noncomputable section
open Set Metric
namespace Hilbert16.Interior.Poles
open Scalar Base
public def width (H : ℝ) := 1/(4*H)
theorem width_pos {H : ℝ} (hH : 1 ≤ H) : 0 < width H := by
  have h := zero_lt_one.trans_le hH
  unfold width
  positivity
theorem bins {H : ℝ} (hH : 1 ≤ H) :
    ∃ S : Finset ℝ, ∀ u s : ℝ, 0 < u → Comparable H u s →
      0 < s ∧ ∃ t ∈ S, |u/s-t| < width H/2 := by
  have h := zero_lt_one.trans_le hH
  have hδ := half_pos (width_pos hH)
  let U := fun t : ℝ => ball t (width H/2)
  obtain ⟨S,hS⟩ := (isCompact_Icc (a := H⁻¹) (b := H)).elim_finite_subcover U
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion_of_mem x (mem_ball_self hδ))
  refine ⟨S,fun u s hu hs => ?_⟩
  have hh : 0 < s := pos_of_mul_pos_right (hu.trans_le hs.1) h.le
  have he : u/s ∈ Icc H⁻¹ H :=
    ⟨(le_div_iff₀ hh).mpr ((inv_mul_le_iff₀ h).mpr hs.2),(div_le_iff₀ hh).mpr hs.1⟩
  obtain ⟨t,ht,hx⟩ := mem_iUnion₂.mp (hS he)
  exact ⟨hh,t,ht,hx⟩
public def state (s t w u : ℝ) := (u/s-t)/w
theorem state_restore {s t w u : ℝ} (hs : 0 < s) (hw : 0 < w) :
    s*t+s*w*state s t w u = u := by
  unfold state
  field_simp
  ring
theorem state_bound {s t w u : ℝ} (hw : 0 < w) (ht : |u/s-t| < w/2) :
    |state s t w u| < 1/2 := by
  rw [state,abs_div,abs_of_pos hw,div_lt_iff₀ hw]
  linarith
private theorem separation {s t H u : ℝ} (hs : 0 < s) (hH : 1 ≤ H) (hc : Comparable H u s)
    (ht : |u/s-t| < width H/2) {z : ℂ} (hz : u ≤ ‖(u:ℂ)-z‖) :
    2*‖(↑(s*width H):ℂ)‖ ≤ ‖(↑(s*t):ℂ)-z‖ := by
  have hw := width_pos hH
  have h := zero_lt_one.trans_le hH
  have he := norm_sub_le ((↑(s*t):ℂ)-z) (↑(s*t-u):ℂ)
  rw [show (↑(s*t):ℂ)-z-↑(s*t-u) = u-z by push_cast; ring,
    Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at he
  have ha := mul_lt_mul_of_pos_left ht hs
  rw [← abs_of_pos hs,← abs_mul,abs_of_pos hs,mul_sub,mul_div_cancel₀ _ hs.ne'] at ha
  have hb : 4*(s*width H) ≤ u := by
    rw [show 4*(s*width H) = s/H by unfold width; field_simp]
    exact (div_le_iff₀ h).mpr (by simpa [mul_comm] using hc.2)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hs hw)]
  linarith [mul_pos hs hw]
variable {m : ℕ}
theorem comparable_guard {a b : Coeff m} {k : Fin (m+1)} (hl : ListAt a b k)
    {s t H u : ℝ} (hs : 0 < s) (hH : 1 ≤ H) (hc : Comparable H u s)
    (ht : |u/s-t| < width H/2) (r : Ray m)
    (hz : ∀ j : Fin k.val, u ≤ ‖(u:ℂ)-r.poleAt b (index k j)‖) :
    poly (r.translated a b) (↑(s*t)) ≠ 0 ∧
      Guard (denominatorAt (r.translated a b) (↑(s*t)) (↑(s*width H))) := by
  have he : r.sign ≠ 0 := by intro h; have ht := r.unit; simp [h] at ht
  refine guard (Nat.le_of_lt_succ k.isLt) (mul_ne_zero hl.nonzero (pow_ne_zero _ ?_)) ?_ (r.factor hl) ?_
  · exact_mod_cast he
  · exact_mod_cast (mul_pos hs (width_pos hH)).ne'
  exact fun j => separation hs hH hc ht (hz j)
end Hilbert16.Interior.Poles
end
end -- module Hilbert16.Interior.PoleBins
section -- module Hilbert16.Interior.PoleScale
noncomputable section
open Set
namespace Hilbert16.Interior.Base
variable {α ι : Type} [Fintype ι] {ε : ℝ}
theorem side_rate (e : Bool) (r x : ℝ) : HasDerivAt (side e r) (if e then 1 else -1) x := by
  cases e
  · exact (hasDerivAt_id x).const_sub _
  exact (hasDerivAt_id x).sub_const _
theorem side_ne {e : Bool} {r x : ℝ} (h : 0 < side e r x) : x-r ≠ 0 :=
  abs_pos.mp ((side_abs h) ▸ h)
theorem Radius.rate (S : Radius α) (p : α) (e : Bool) {r x : ℝ} (h : 0 < side e r x) :
    HasDerivAt (fun t => S.eval p (side e r t)) ((S.weight:ℝ)*S.eval p (side e r x)/(x-r)) x := by
  have hh := (Real.hasDerivAt_rpow_const (p := (S.weight:ℝ)) (Or.inl h.ne')).comp x (side_rate e r x)
  have he : side e r x = (if e then 1 else -1)*(x-r) := by cases e <;> simp [side]
  have ht : (S.weight:ℝ)*S.eval p (side e r x)/(x-r) =
      S.scale p*((S.weight:ℝ)*(side e r x)^((S.weight:ℝ)-1)*(if e then 1 else -1)) := by
    unfold Radius.eval
    rw [Real.rpow_sub_one h.ne']
    field_simp [side_ne h]
    rw [he]
    ring
  rw [ht]
  exact hh.const_mul _
end Hilbert16.Interior.Base
namespace Hilbert16.Interior.Poles
open Scalar Base
variable {m : ℕ} {x t w : ℝ}
theorem state_motion {s u : ℝ → ℝ} {ds du : ℝ}
    (hs : HasDerivAt s ds x) (hu : HasDerivAt u du x) (hp : 0 < s x) :
    HasDerivAt (fun x => state (s x) t w (u x)) ((du*s x-u x*ds)/(s x)^2/w) x :=
  ((hu.div hs hp.ne').sub_const t).div_const w
theorem scaled_equation {s u : ℝ → ℝ} {γ τ du : ℝ} {a b : Coeff m}
    (hn : τ ≠ 0) (hs : HasDerivAt s (γ*s x/τ) x) (hu : HasDerivAt u du x)
    (hp : 0 < s x) (hw : 0 < w) (he : poly a (u x) = poly b (u x)*du) :
    let v := fun x => state (s x) t w (u x)
    DifferentiableAt ℝ v x ∧ poly (binNum a b τ γ (↑(s x*t)) (↑(s x*w))) (v x) =
      poly (denominatorAt b (↑(s x*t)) (↑(s x*w))) (v x) * (τ*deriv v x:ℝ) := by
  have hd := state_motion (t := t) (w := w) hs hu hp
  have hv := state_restore (u := u x) (t := t) hp hw
  have hr : τ * ((du*s x-u x*(γ*s x/τ))/(s x)^2/w) = (τ*du-γ*u x)/(s x*w) := by
    field_simp
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,hr]
  simp only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul]
  exact bin_equation (by exact_mod_cast hv.symm) he
end Hilbert16.Interior.Poles
end
end -- module Hilbert16.Interior.PoleScale
section -- module Hilbert16.Interior.PoleInitial
noncomputable section
open Set
namespace Hilbert16.Interior.Poles
open Scalar Base
variable {m : ℕ} {ε : ℝ}
public structure Initial (m : ℕ) (accuracy : ℝ) where
  small : ℝ
  positive : 0 < small
  limit : small ≤ 1/2
  book : Preparation m small
  H : ℝ
  one : 1 ≤ H
  inverse : H⁻¹ ≤ small
  centers : Finset ℝ
  near : ∀ u s, 0 < u → Comparable H u s → 0 < s ∧ ∃ t ∈ centers, |u/s-t| < width H/2
  far : ∀ (F : Choice m) (v : Choice.Input m), v ∈ Metric.closedBall (Choice.defaultAt m) (2*small) →
    F.bottom v ≠ 0 ∧ AnalyticAt ℂ F.shape v ∧ ‖F.shape v-1‖ < accuracy ∧ ‖F.variation v‖ < accuracy
theorem initial (m : ℕ) (he : 0 < ε) : Nonempty (Initial m ε) := by
  obtain ⟨δ,hd,h⟩ := Choice.uniform_shape m he
  let a := min (1/2) (δ/2)
  have ha : 0 < a := lt_min (by norm_num) (half_pos hd)
  have hu : a ≤ 1/2 := min_le_left ..
  have hv : 2*a ≤ δ := by linarith [show a ≤ δ/2 from min_le_right ..]
  obtain ⟨L⟩ := preparation m ha (show a ≤ 1 by linarith)
  have hb : 1 ≤ a⁻¹ := (one_le_inv₀ ha).mpr (by linarith)
  obtain ⟨S,hS⟩ := bins hb
  exact ⟨⟨a,ha,hu,L,a⁻¹,hb,by simp,S,hS,fun F v hv' => h F v (Metric.closedBall_subset_closedBall hv hv')⟩⟩
variable {p : Connector.Data m} {I : Set ℝ} {A : Code m ε}
public def Slice.num (B : Slice p I A) (r : Ray m) (x : ℝ) :=
  r.cleared (specialize p.1 x) (specialize p.2 x) (B.roots x) (velocity B.roots x)
public def Slice.den (B : Slice p I A) (r : Ray m) (x : ℝ) := r.translated (specialize p.1 x) (B.roots x)
public def Slice.isNearest (B : Slice p I A) (r : Ray m) (x u : ℝ) :=
  ∀ j : Fin B.degree.val, u ≤ ‖(u:ℂ)-r.poleAt (B.roots x) (index B.degree j)‖
public def Slice.scale (_B : Slice p I A) (r : Ray m) (j : Test m) (x : ℝ) :=
  (j.radius A r).eval p (A.clock p x)
theorem Slice.zero_num (B : Slice p I A) (r : Ray m) {x : ℝ} (hx : x ∈ I)
    (he : ε ≤ 1) (hz : rawNum A p r x = 0) : ∀ y ∈ I, B.num r y = 0 := by
  intro y hy
  funext i
  apply (B.zero hy he (.num r i)).mpr
  apply (B.zero hx he (.num r i)).mp
  rw [← B.agrees hx,Label.run_eq,show A.bare p x (.num r i) = 0 from congrFun hz i,zero_mul]
namespace Initial
variable (W : Initial m ε) {A : Code m W.small} (B : Slice p I A)
public inductive Mode (m : ℕ) (S : Finset ℝ)
  | center
  | constant
  | box (test : Test m) (bin : ↥S)
  | annulus (i : Fin (m+1)) (large : Fin (m+1) → Bool)
  deriving Fintype
public def fits (r : Ray m) (x u : ℝ) : Mode m W.centers → Prop
  | .center => u = 0
  | .constant => 0 < u ∧ rawNum A p r x = 0
  | .box j t => 0 < u ∧ Comparable W.H u (B.scale r j x) ∧ |u/B.scale r j x-t.val| < width W.H/2
  | .annulus i l => 0 < u ∧ Far A p r x u W.H i l
theorem classify {x y : ℝ} (hx : x ∈ I) :
    ∃ (r : Ray m) (l : Mode m W.centers),
      let u := r.offset (B.roots x) y
      B.isNearest r x u ∧ W.fits B r x u l := by
  obtain ⟨r,hr,h⟩ := nearest B.degree (B.roots x) y
  let u := r.offset (B.roots x) y
  have hu : 0 ≤ u := by rw [show u = _ from hr]; exact abs_nonneg _
  rcases hu.eq_or_lt with hu|hu
  · exact ⟨r,.center,h,hu.symm⟩
  rcases split (B.region hx) hu W.one r with h₀|⟨j,hj⟩|⟨i,l,hi⟩
  · exact ⟨r,.constant,h,hu,h₀⟩
  · obtain ⟨_,t,ht,hv⟩ := W.near _ _ hu hj
    exact ⟨r,.box j ⟨t,ht⟩,h,hu,hj,hv⟩
  exact ⟨r,.annulus i l,h,hu,hi⟩
theorem box {r : Ray m} {x u : ℝ} (hx : x ∈ I) (hn : B.isNearest r x u) {j : Test m} {t : ↥W.centers}
    (h : W.fits B r x u (.box j t)) :
    let s := B.scale r j x
    0 < s ∧ |state s t.val (width W.H) u| < 1/2 ∧ poly (B.den r x) (↑(s*t.val)) ≠ 0 ∧
      Guard (denominatorAt (B.den r x) (↑(s*t.val)) (↑(s*width W.H))) := by
  have hs := (W.near _ _ h.1 h.2.1).1
  exact ⟨hs,state_bound (width_pos W.one) h.2.2,comparable_guard (B.moving.factor x hx)
    hs W.one h.2.1 h.2.2 r hn⟩
theorem annulus {r : Ray m} {x u : ℝ} (hx : x ∈ I) {i l}
    (h : W.fits B r x u (.annulus i l)) :
    let F := Choice.mk r B.degree i l
    let v := F.physical A p x u
    poly (B.num r x) u / poly (B.den r x) u = (F.leadingRatio A).eval p (A.clock p x) u * F.shape v ∧
      v ∈ Metric.closedBall (Choice.defaultAt m) W.small ∧
      F.bottom v ≠ 0 ∧ AnalyticAt ℂ F.shape v ∧ ‖F.shape v-1‖ < ε ∧ ‖F.variation v‖ < ε := by
  let F := Choice.mk r B.degree i l
  have hv := F.physical_inside (B.region hx) h.1 (zero_lt_one.trans_le W.one) le_rfl W.inverse h.2
  exact ⟨F.annulus B hx h.1 (zero_lt_one.trans_le W.one) rfl h.2,hv,
    W.far _ _ (Metric.closedBall_subset_closedBall (by linarith [W.positive]) hv)⟩
end Initial
end Hilbert16.Interior.Poles
end
end -- module Hilbert16.Interior.PoleInitial
section -- module Hilbert16.Interior.PoleDecisions
noncomputable section
open Set
namespace Hilbert16.Interior.Poles.Initial
open Base Scalar Projection Dulac
variable {m : ℕ} {ε : ℝ} (W : Initial m ε) (A : Code m W.small) (r : Ray m)
public def test (l : Mode m W.centers) (p : Connector.Data m) (x u : ℝ) : Prop :=
  match l with
  | .center => u = 0
  | .constant => 0 < u ∧ rawNum A p r x = 0
  | .box j b =>
    let s := (j.radius A r).eval p (A.clock p x)
    0 < u ∧ Comparable W.H u s ∧ |u/s-b.val| < width W.H/2
  | .annulus i f => 0 < u ∧ Far A p r x u W.H i f
theorem test_iff {p : Connector.Data m} {I : Set ℝ} (B : Slice p I A) (l : Mode m W.centers) (x u : ℝ) :
    W.test A r l p x u ↔ W.fits B r x u l := by cases l <;> rfl
public def physicalOffset (p : Connector.Data m) (z : Plane) := r.sign*(z.2-(A.run p z.1 (.center r)).re)
public def candidate (k : Fin (m+1)) (l : Mode m W.centers) (p : Connector.Data m) (z : Plane) :=
  let u := W.physicalOffset A r p z
  (∀ j : Fin k.val, u ≤ ‖(u:ℂ)-A.run p z.1 (.pole r (index k j))‖) ∧ W.test A r l p z.1 u
theorem candidate_iff {p : Connector.Data m} {I : Set ℝ} (B : Slice p I A)
    (l : Mode m W.centers) (z : Plane) (hz : z.1 ∈ I) :
    W.candidate A r B.degree l p z ↔
      let u := r.offset (B.roots z.1) z.2
      B.isNearest r z.1 u ∧ W.fits B r z.1 u l := by
  unfold candidate physicalOffset
  rw [B.agrees hz]
  exact and_congr_right fun _ => test_iff _ _ _ B ..
variable {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s : α → Set E} (p : α → Connector.Data m) {x u : α → E → ℝ}
theorem decide_far (hx : Known s x) (hu : Known s u) (hr : ∀ a z, z ∈ s a → x a z ∈ A.region (p a))
    (i : Fin (m+1)) (l : Fin (m+1) → Bool) :
    Decision s (fun a z => Far A (p a) r (x a z) (u a z) W.H i l) := by
  have h := hx.domain
  have H := Known.const h W.H
  have N (j) := hx.bare p A hr (.num r j)
  have P (j) := (hx.bare p A hr (.pole r j)).norm
  have v := fun j => (N j).norm.mul (hu.pow j.val)
  have ht (j) : Decision s (fun a z => j ≠ i →
      W.H*(‖rawNum A (p a) r (x a z) j‖ * u a z^j.val) ≤ ‖rawNum A (p a) r (x a z) i‖ * u a z^i.val) := by
    by_cases he : j = i
    · simpa [he] using Decision.parameter h (fun _ => True)
    exact ((H.mul (v j)).le (v i)).congr fun _ _ _ => ⟨fun h _ => h,fun h => h he⟩
  have he (j) : Decision s (fun a z =>
      if l j then W.H*u a z ≤ ‖rawPole A (p a) r (x a z) j‖ else W.H*‖rawPole A (p a) r (x a z) j‖ ≤ u a z) := by
    split
    · exact (H.mul hu).le (P j)
    exact (H.mul (P j)).le hu
  refine (((N i).ceq.not.and (Decision.all h ht)).and (Decision.all h he)).congr fun _ _ _ => ?_
  exact ⟨fun h => ⟨⟨h.1.1,h.1.2⟩,h.2⟩,fun h => ⟨⟨h.1.alive,h.1.small⟩,h.2⟩⟩
theorem decide_test (hx : Known s x) (hu : Known s u) (hr : ∀ a z, z ∈ s a → x a z ∈ A.region (p a))
    (l : Mode m W.centers) : Decision s (fun a z => W.test A r l (p a) (x a z) (u a z)) := by
  have h := hu.domain
  cases l with
  | center => exact hu.eq (Known.const h 0)
  | constant =>
    have he := Decision.all h fun j => (hx.bare p A hr (.num r j)).ceq
    exact hu.test.and (he.congr fun _ _ _ => ⟨fun h => funext h,fun h j => congrFun h j⟩)
  | box j b =>
    have H := Known.const h W.H
    have hs := (hx.clock p A).radius p (fun a z h => (hr _ _ h).1.le) (j.radius A r)
    have hc := (hu.le (H.mul hs)).and (hs.le (H.mul hu))
    have hb := ((hu.div hs).sub (Known.const h b.val)).abs.lt (Known.const h (width W.H/2))
    exact hu.test.and (hc.and hb)
  | annulus i f => exact hu.test.and (W.decide_far A r p hx hu hr i f)
theorem decide_candidate {s : α → Set Plane} (hs : Encoded s)
    (hr : ∀ a z, z ∈ s a → z.1 ∈ A.region (p a)) (k : Fin (m+1)) (l : Mode m W.centers) :
    Decision s (fun a z => W.candidate A r k l (p a) z) := by
  have h := Known.ident hs
  have hu : Known s (fun a z => W.physicalOffset A r (p a) z) :=
    (Known.const hs r.sign).mul (h.snd.sub (h.fst.run p A hr (.center r)).re)
  have hn := Decision.all hs (fun j : Fin k.val => hu.le (hu.ofReal.sub (h.fst.run p A hr (.pole r (index k j)))).norm)
  exact hn.and (W.decide_test A r p h.fst hu hr l)
end Hilbert16.Interior.Poles.Initial
end
end -- module Hilbert16.Interior.PoleDecisions
section -- module Hilbert16.Interior.PoleRows
noncomputable section
open Set Metric
namespace Hilbert16.Interior.Poles.Initial
open Base Scalar Projection _root_.Hilbert16.Geometry Dulac
variable {m : ℕ} {ε : ℝ} (W : Initial m ε)
public structure Row (W : Initial m ε) where
  gap : Fin (W.book.bound+1)
  index : Fin W.book.size
  degree : Fin (m+1)
  ray : Ray m
  mode : Mode m W.centers
  deriving Fintype
public def interval (j : Row W) (p : Connector.Data m) := Cuts.gap (W.book.cuts p) j.gap
public def ready (j : Row W) (p : Connector.Data m) :=
  ∃ B : Slice p (W.interval j p) (W.book.code j.index), B.degree = j.degree
public def row (j : Row W) (p : Connector.Data m) (z : Plane) :=
  (W.ready j p ∧ z.1 ∈ W.interval j p) ∧ W.candidate (W.book.code j.index) j.ray j.degree j.mode p z
public def square (_ : Connector.Data m) : Set Plane := ball 0 1
theorem encoded_square : Encoded (square (m := m)) := by
  have h := Known.ident (Encoded.univ (α := Connector.Data m) (E := Plane))
  have c := Known.const h.domain (1:ℝ)
  have he := ((h.fst.abs.lt c).and (h.snd.abs.lt c)).yes
  convert he using 1
  ext a x
  simp [square,whereAt,Prod.norm_def]
theorem decision (j : Row W) : Decision square (W.row j) := by
  have h := encoded_square (m := m)
  have hI := (Known.ident h).fst.interval (W.interval j) (fun _ => Cuts.open_gap _ _) (fun _ => Cuts.connected_gap _ _)
  have hg := (Decision.parameter h (W.ready j)).and hI
  refine hg.nest (W.decide_candidate (W.book.code j.index) j.ray id hg.yes ?_ j.degree j.mode)
  rintro a z ⟨_,⟨B,_⟩,hz⟩
  exact B.region hz
public def cell (j : Option (Row W)) := whereAt square (Selection.first W.row j)
theorem presented : Presented (fun z : Option (Row W) × Connector.Data m => W.cell z.1 z.2) :=
  Selection.presented W.row encoded_square W.decision (isCompact_closedBall (0:Plane) 1)
    (fun _ => ball_subset_closedBall)
theorem partition (p : Connector.Data m) {z : Plane} (hz : z ∈ square p) :
    ∃! j, z ∈ W.cell j p := by
  obtain ⟨i,hi,hu⟩ := Selection.unique W.row p z
  exact ⟨i,⟨hz,hi⟩,fun k h => hu k h.2⟩
theorem disjoint (p : Connector.Data m) {i j : Option (Row W)} (h : i ≠ j) :
    Disjoint (W.cell i p) (W.cell j p) := by
  refine Set.disjoint_left.mpr fun z hi hj => ?_
  exact h ((W.partition p hi.1).unique hi hj)
variable {p : Connector.Data m} {z : Plane}
theorem exists_row (hp : ¬ Vertical p.1) (hz : z.1 ∉ W.book.cuts p) : ∃ j, W.row j p z := by
  obtain ⟨j,hj⟩ := Cuts.find _ (W.book.card p) hz
  obtain ⟨i,⟨B⟩⟩ := W.book.supply p hp _ (Cuts.open_gap _ _) (Cuts.connected_gap _ _) ⟨_,hj⟩
    (fun _ h => h.1)
  obtain ⟨r,l,h⟩ := W.classify B (y := z.2) hj
  exact ⟨⟨j,i,B.degree,r,l⟩,⟨⟨B,rfl⟩,hj⟩,(W.candidate_iff _ _ B l _ hj).mpr h⟩
theorem missing (hp : ¬ Vertical p.1) (hz : z ∈ W.cell none p) : z.1 ∈ W.book.cuts p := by
  by_contra h
  obtain ⟨j,hj⟩ := W.exists_row hp h
  exact hz.2 j hj
theorem row_slice (j : Row W) (hp : (W.cell (some j) p).Nonempty) :
    ∃ B : Slice p (W.interval j p) (W.book.code j.index), B.degree = j.degree ∧
      ∀ z ∈ W.cell (some j) p, z.1 ∈ W.interval j p ∧
        let u := j.ray.offset (B.roots z.1) z.2
        B.isNearest j.ray z.1 u ∧ W.fits B j.ray z.1 u j.mode := by
  obtain ⟨_,hz⟩ := hp
  obtain ⟨B,hB⟩ := hz.2.1.1.1
  refine ⟨B,hB,fun x hx => ?_⟩
  have h := hx.2.1.1.2
  refine ⟨h,(W.candidate_iff _ _ B _ _ h).mp ?_⟩
  rw [hB]
  exact hx.2.1.2
end Hilbert16.Interior.Poles.Initial
end
end -- module Hilbert16.Interior.PoleRows
section -- module Hilbert16.Interior.PoleSubdivision
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Hilbert16.Interior.Poles.Initial
open Base Scalar Projection _root_.Hilbert16.Geometry Dulac
variable {m : ℕ} {ε : ℝ} (W : Initial m ε) {p : Connector.Data m} {z : Plane}
private theorem infinite_local {x : ℝ} {s : Set ℝ} (h : s ∈ 𝓝 x) : s.Infinite := by
  obtain ⟨l,u,⟨hl,hu⟩,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  exact (Ioo_infinite (hl.trans hu)).mono hi
theorem no_missing (hp : ¬ Vertical p.1) : interior (W.cell none p) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have ht : ContinuousAt (fun x : ℝ => (x,z.2)) z.1 := continuousAt_id.prodMk continuousAt_const
  have he := ht.tendsto.eventually (show ∀ᶠ y in 𝓝 (z.1,z.2), y ∈ W.cell none p from mem_interior_iff_mem_nhds.mp hz)
  exact infinite_local (he.mono fun _ h => W.missing hp h) (W.book.cuts p).finite_toSet
theorem no_center {j : Row W} (hj : j.mode = .center) : interior (W.cell (some j) p) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨B,_,h⟩ := W.row_slice j ⟨z,interior_subset hz⟩
  have ht : ContinuousAt (fun y : ℝ => (z.1,y)) z.2 := continuousAt_const.prodMk continuousAt_id
  have he := ht.tendsto.eventually (show ∀ᶠ y in 𝓝 (z.1,z.2), y ∈ W.cell (some j) p from mem_interior_iff_mem_nhds.mp hz)
  have hv : {j.ray.center (B.roots z.1)} ∈ 𝓝 z.2 := by
    filter_upwards [he] with y hy
    have hv := (h _ hy).2.2
    rw [hj] at hv
    have hw := j.ray.restore (B.roots z.1) y
    change j.ray.offset (B.roots z.1) y = 0 at hv
    simpa [hv] using hw.symm
  exact infinite_local hv (finite_singleton _)
theorem state_pos {A : Code m W.small} {I} {B : Slice p I A} {u x r l} (hn : l ≠ .center)
    (hf : W.fits B r x u l) : 0 < u := by
  cases l with
  | center => exact (hn rfl).elim
  | constant => exact hf.1
  | box _ _ => exact hf.1
  | annulus _ _ => exact hf.1
theorem pole_free {i : Option (Row W)} (hp : ¬ Vertical p.1) (hz : z ∈ interior (W.cell i p)) :
    Connector.val p.1 z ≠ 0 := by
  cases i with
  | none => simp [W.no_missing hp] at hz
  | some j =>
    have hn : j.mode ≠ .center := by intro h; simp [W.no_center h] at hz
    obtain ⟨B,_,h⟩ := W.row_slice j ⟨z,interior_subset hz⟩
    obtain ⟨hx,hb,hu⟩ := h z (interior_subset hz)
    have he := W.state_pos hn hu
    have hl := B.moving.factor _ hx
    have hh : poly (specialize p.1 z.1) z.2 ≠ 0 := by
      rw [hl.factor]
      refine mul_ne_zero hl.nonzero (Finset.prod_ne_zero_iff.mpr fun i _ => norm_pos_iff.mp ?_)
      rw [← j.ray.distance]
      exact he.trans_le (hb i)
    rw [specialized] at hh
    exact_mod_cast hh
public def count := Fintype.card (Option (Row W))
public def key (i : Fin W.count) := (Fintype.equivFin (Option (Row W))).symm i
theorem subdivision :
    ∃ n : ℕ, ∀ P Q : Poly, P.totalDegree ≤ m → Q.totalDegree ≤ m → P ≠ 0 →
      ∃ p : Connector.Data m, (∀ z, Connector.system p z = field P Q z) ∧ ¬ Vertical p.1 ∧
      ∃ D : Subdivision (ball 0 1) (Fin W.count) n n (field P Q),
        D.cell = fun i => interior (W.cell (W.key i) p) := by
  let f := fun z : Fin W.count × Connector.Data m => (W.key z.1,z.2)
  obtain ⟨n,hn⟩ := presented_subdivision (K := ball 0 1) (W.presented.reparam f) m
  refine ⟨n,fun P Q hP hQ h => ?_⟩
  obtain ⟨a,ha⟩ := Connector.represent hP
  obtain ⟨b,hb⟩ := Connector.represent hQ
  let p : Connector.Data m := (a,b)
  have hp := nonvertical h ha
  refine ⟨p,fun z => Prod.ext (ha z) (hb z),hp,hn p P Q hP hQ ?_ ?_ ?_⟩
  · intro i j hij
    exact (W.disjoint p ((Fintype.equivFin _).symm.injective.ne hij)).mono interior_subset interior_subset
  · intro z _ hv hi
    obtain ⟨i,hi⟩ := mem_iUnion.mp hi
    exact W.pole_free hp hi ((ha z).trans hv)
  intro z hz
  obtain ⟨i,hi,_⟩ := W.partition p hz
  refine Or.inr ⟨Fintype.equivFin _ i,?_⟩
  simpa [f,key] using hi
end Hilbert16.Interior.Poles.Initial
end
end -- module Hilbert16.Interior.PoleSubdivision
section -- module Hilbert16.Interior.Scene
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Hilbert16.Interior.Scene
open Projection Dulac
variable {α : Type}
public abbrev Point (α : Type) := α × Plane
public abbrev Test (α : Type) := α → Plane → Prop
public def square (_ : α) : Set Plane := ball 0 1
theorem encoded : Encoded (square (α := α)) :=
  (Poles.Initial.encoded_square (m := 0)).reparam (fun _ : α => 0)
public def region (t : Test α) := whereAt square t
public def thin (t : Test α) := ∀ p, interior (region t p) = ∅
public structure Generic (α : Type) where
  filter : Ultrafilter (Point α)
  inside : ∀ᶠ (z : Point α) in filter, z.2 ∈ square z.1
  avoids : ∀ t : Test α, Decision square t → thin t → ∀ᶠ (z : Point α) in filter, ¬ t z.1 z.2
public def Supports (U : Generic α) (t : Test α) := ∀ᶠ (z : Point α) in U.filter, t z.1 z.2
theorem finite {good : Test α → Prop}
    (h : ∀ U : Generic α, ∃ t : Test α, Decision square t ∧ Supports U t ∧ good t) :
    ∃ n, ∃ t : Fin n → Test α, (∀ i, Decision square (t i) ∧ (thin (t i) ∨ good (t i))) ∧
      ∀ p x, x ∈ square p → ∃ i, t i p x := by
  classical
  let A := {t : Test α // Decision square t ∧ (thin t ∨ good t)}
  let X := {z : Point α // z.2 ∈ square z.1}
  let f := fun (t : A) (z : X) => t.val z.val.1 z.val.2
  have H (L : Ultrafilter X) : ∃ i, ∀ᶠ x in L, f i x := by
    let U := L.map (Subtype.val : X → Point α)
    have hv : ∀ᶠ (z : Point α) in U, z.2 ∈ square z.1 := show ∀ᶠ (z : X) in L, z.val.2 ∈ square z.val.1 from .of_forall fun z => z.property
    by_cases hn : ∀ t : Test α, Decision square t → thin t → ∀ᶠ (z : Point α) in U, ¬ t z.1 z.2
    · obtain ⟨t,hd,ht,hg⟩ := h ⟨U,hv,hn⟩
      exact ⟨⟨t,hd,Or.inr hg⟩,ht⟩
    obtain ⟨t,hn⟩ := not_forall.mp hn
    obtain ⟨hd,hn⟩ := _root_.not_imp.mp hn
    obtain ⟨hh,hn⟩ := _root_.not_imp.mp hn
    have he : ∀ᶠ (z : Point α) in U, t z.1 z.2 := (Ultrafilter.eventually_not.mpr hn).mono fun _ h => not_not.mp h
    exact ⟨⟨t,hd,Or.inl hh⟩,he⟩
  obtain ⟨S,hS⟩ := Base.finite_tests f H
  let e := Fintype.equivFin ↥S
  refine ⟨_,fun i => (e.symm i).val.val,fun i => (e.symm i).val.property,fun p x hx => ?_⟩
  obtain ⟨i,hi,h⟩ := hS ⟨(p,x),hx⟩
  exact ⟨e ⟨i,hi⟩,by simpa [f] using h⟩
private theorem graph_thin {t : Test α} (f : α → ℝ → ℝ)
    (h : ∀ p z, t p z → z.2 = f p z.1) : thin t := by
  intro p
  refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
  have ht : ContinuousAt (fun y : ℝ => (z.1,y)) z.2 := continuousAt_const.prodMk continuousAt_id
  have he := ht.tendsto.eventually (show ∀ᶠ y in 𝓝 (z.1,z.2), y ∈ region t p from mem_interior_iff_mem_nhds.mp hz)
  have hh : {f p z.1} ∈ 𝓝 z.2 := he.mono fun _ hx => h _ _ hx.2
  obtain ⟨l,u,⟨hl,hu⟩,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  exact (Ioo_infinite (hl.trans hu)).mono hi (finite_singleton _)
namespace Generic
variable (U : Generic α)
theorem graph {t : Test α} (ht : Decision square t) (f : α → ℝ → ℝ)
    (h : ∀ p z, t p z → z.2 = f p z.1) : ∀ᶠ (z : Point α) in U.filter, ¬ t z.1 z.2 :=
  U.avoids t ht (graph_thin f h)
theorem coordinate (c : α → ℝ) : ∀ᶠ (z : Point α) in U.filter, z.2.1 ≠ c z.1 := by
  let t := fun a (z : Plane) => z.1 = c a
  refine U.avoids t ((Known.ident encoded).fst.eq (Known.parameter encoded c)) ?_
  intro p
  refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
  have ht : ContinuousAt (fun x : ℝ => (x,z.2)) z.1 := continuousAt_id.prodMk continuousAt_const
  have he := ht.tendsto.eventually (show ∀ᶠ y in 𝓝 (z.1,z.2), y ∈ region t p from mem_interior_iff_mem_nhds.mp hz)
  have hh : {c p} ∈ 𝓝 z.1 := he.mono fun _ hx => hx.2
  obtain ⟨l,u,⟨hl,hu⟩,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  exact (Ioo_infinite (hl.trans hu)).mono hi (finite_singleton _)
theorem cuts {n : ℕ} (S : α → Finset ℝ) (hc : ∀ p, (S p).card ≤ n) :
    ∀ᶠ (z : Point α) in U.filter, z.2.1 ∉ S z.1 := by
  choose f hf using fun p => Geometry.Cuts.enumerate (S p) (hc p)
  have h := eventually_all.mpr fun i => U.coordinate (fun p => f p i)
  filter_upwards [h] with z h hz
  obtain ⟨i,hi⟩ := hf _ _ hz
  exact h i hi.symm
end Generic
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.Scene
section -- module Hilbert16.Interior.Ribbon
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
variable {α : Type}
public abbrev Line (α : Type) := α × ℝ
public def project (z : Point α) : Line α := (z.1,z.2.1)
public def Generic.line (U : Generic α) := U.filter.map project
public structure Ribbon (U : Generic α) where
  area : α → Set ℝ
  open' : ∀ p, IsOpen (area p)
  connected : ∀ p, (area p).OrdConnected
  physical : ∀ᶠ (z : Line α) in U.line, z.2 ∈ area z.1
namespace Ribbon
variable {U : Generic α}
public def set (I : Ribbon U) := {z : Line α | z.2 ∈ I.area z.1}
public def inter (I J : Ribbon U) : Ribbon U :=
  ⟨fun p => I.area p ∩ J.area p,fun p => (I.open' p).inter (J.open' p),
    fun p => (I.connected p).inter (J.connected p),I.physical.and J.physical⟩
public def univ (U : Generic α) : Ribbon U :=
  ⟨fun _ => Set.univ,fun _ => isOpen_univ,fun _ => ordConnected_univ,.of_forall fun _ => mem_univ _⟩
public def restrict (I : Ribbon U) (q : α → Prop) (hq : ∀ᶠ (z : Line α) in U.line, q z.1) : Ribbon U := by
  classical
  refine ⟨fun p => if q p then I.area p else ∅,?_,?_,?_⟩
  · intro p; split
    · exact I.open' p
    exact isOpen_empty
  · intro p; split
    · exact I.connected p
    exact ordConnected_empty
  filter_upwards [I.physical,hq] with z hz h
  simpa [h] using hz
theorem of_restrict {I : Ribbon U} {q : α → Prop} {hq p x} (h : x ∈ (I.restrict q hq).area p) :
    x ∈ I.area p ∧ q p := by
  classical
  by_cases he : q p
  · exact ⟨by simpa [restrict,he] using h,he⟩
  simp [restrict,he] at h
theorem gap (U : Generic α) {n : ℕ} (S : α → Finset ℝ) (hS : ∀ p, (S p).card ≤ n) :
    ∃ J : Ribbon U, ∀ p x, x ∈ J.area p → x ∉ S p := by
  have hh : ∀ᶠ (z : Line α) in U.line, z.2 ∉ S z.1 := U.cuts S hS
  have he := hh.mono fun z h => Geometry.Cuts.find _ (hS z.1) h
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp he
  refine ⟨⟨fun p => Geometry.Cuts.gap (S p) j.val,fun _ => Geometry.Cuts.open_gap _ _,
    fun _ => Geometry.Cuts.connected_gap _ _,hj⟩,fun _ _ h => h.1⟩
end Ribbon
namespace Generic
variable (U : Generic α)
public def base : Filter (Line α) where
  sets := {s | ∃ I : Ribbon U, I.set ⊆ s}
  univ_sets := ⟨Ribbon.univ U,subset_univ _⟩
  sets_of_superset := by rintro _ _ ⟨I,hi⟩ h; exact ⟨I,hi.trans h⟩
  inter_sets := by rintro _ _ ⟨I,hi⟩ ⟨J,hj⟩; exact ⟨I.inter J,fun _ h => ⟨hi h.1,hj h.2⟩⟩
theorem line_le : ↑U.line ≤ U.base := fun _ ⟨I,h⟩ => I.physical.mono h
theorem ribbon {q : Line α → Prop} (h : ∀ᶠ z in U.base, q z) :
    ∃ I : Ribbon U, ∀ p x, x ∈ I.area p → q (p,x) := by
  obtain ⟨I,hi⟩ := h
  exact ⟨I,fun _ _ hx => hi hx⟩
theorem base_of {q : Line α → Prop} (I : Ribbon U) (h : ∀ p x, x ∈ I.area p → q (p,x)) :
    ∀ᶠ z in U.base, q z := ⟨I,fun z hz => h z.1 z.2 hz⟩
theorem near {q : Line α → Prop} (h : ∀ᶠ z in U.base, q z) :
    ∀ᶠ z in U.base, ∀ᶠ x in 𝓝 z.2, q (z.1,x) := by
  obtain ⟨I,hi⟩ := U.ribbon h
  exact U.base_of I fun p x hx => ((I.open' p).eventually_mem hx).mono (hi p)
theorem parameter {q : α → Prop} (h : ∀ᶠ (z : Line α) in U.line, q z.1) :
    ∀ᶠ z in U.base, q z.1 :=
  U.base_of ((Ribbon.univ U).restrict q h) (fun _ _ hx => (Ribbon.of_restrict hx).2)
theorem avoiding {n : ℕ} (S : α → Finset ℝ) (hS : ∀ p, (S p).card ≤ n) :
    ∀ᶠ z in U.base, z.2 ∉ S z.1 := by
  obtain ⟨J,hJ⟩ := Ribbon.gap U S hS
  exact U.base_of J hJ
end Generic
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.Ribbon
section -- module Hilbert16.Interior.RibbonLaw
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base
variable {α X : Type} (U : Generic α)
public abbrev ScalarAt (α : Type) := Line α → ℂ
public def source (F : Setting α X) (x : X) : Line α := (F.parameter x,F.variableAt x)
public def law (s : Set (Line α)) (f : ScalarAt α) :=
  ∀ {X : Type} (F : Setting α X), (∀ᶠ x in F.filter, source F x ∈ s) → f ∘ source F ∈ ring F
public structure Controlled (f : ScalarAt α) : Prop where
  analytic : ∀ᶠ z in U.base, AnalyticAt ℝ (fun t => f (z.1,t)) z.2
  algebraic : ∃ s ∈ U.base, law s f
namespace Controlled
variable {U} {f g : ScalarAt α}
theorem congr (h : Controlled U f) (he : f =ᶠ[U.base] g) : Controlled U g := by
  constructor
  · filter_upwards [h.analytic,U.near he] with z h he
    exact h.congr he
  obtain ⟨s,hs,hh⟩ := h.algebraic
  refine ⟨_,inter_mem hs he,fun {_} F h => congr_mem (hh F (h.mono fun _ h => h.1)) ?_⟩
  exact h.mono fun _ h => h.2
theorem parameter (U : Generic α) (c : α → ℂ) : Controlled U (fun z => c z.1) :=
  ⟨.of_forall fun z => show AnalyticAt ℝ (fun _ : ℝ => c z.1) z.2 from analyticAt_const,univ,univ_mem,fun {_} F _ => parameter_mem F c⟩
theorem const (U : Generic α) (c : ℂ) : Controlled U (fun _ => c) := parameter U (fun _ => c)
theorem basepoint (U : Generic α) : Controlled U (fun z => (z.2:ℂ)) :=
  ⟨.of_forall fun _ => Complex.ofRealCLM.analyticAt _,univ,univ_mem,fun {_} F _ => variable_mem F⟩
theorem add (h : Controlled U f) (k : Controlled U g) : Controlled U (f+g) := by
  obtain ⟨s,hs,hh⟩ := h.algebraic
  obtain ⟨t,ht,kk⟩ := k.algebraic
  exact ⟨(h.analytic.and k.analytic).mono fun _ h => h.1.add h.2,s ∩ t,inter_mem hs ht,
    fun {_} F he => (ring F).add_mem (hh F (he.mono fun _ h => h.1)) (kk F (he.mono fun _ h => h.2))⟩
theorem neg (h : Controlled U f) : Controlled U (-f) := by
  obtain ⟨s,hs,hh⟩ := h.algebraic
  exact ⟨h.analytic.mono fun _ h => h.neg,s,hs,fun {_} F he => (ring F).neg_mem (hh F he)⟩
theorem sub (h : Controlled U f) (k : Controlled U g) : Controlled U (f-g) := by
  simpa only [sub_eq_add_neg] using h.add k.neg
theorem mul (h : Controlled U f) (k : Controlled U g) : Controlled U (f*g) := by
  obtain ⟨s,hs,hh⟩ := h.algebraic
  obtain ⟨t,ht,kk⟩ := k.algebraic
  exact ⟨(h.analytic.and k.analytic).mono fun _ h => h.1.mul h.2,s ∩ t,inter_mem hs ht,
    fun {_} F he => (ring F).mul_mem (hh F (he.mono fun _ h => h.1)) (kk F (he.mono fun _ h => h.2))⟩
theorem pow (h : Controlled U f) (n : ℕ) : Controlled U (f^n) := by
  obtain ⟨s,hs,hh⟩ := h.algebraic
  exact ⟨h.analytic.mono fun _ h => h.pow n,s,hs,fun {_} F he => (ring F).pow_mem (hh F he) n⟩
theorem sum {ι : Type} {f : ι → ScalarAt α} (s : Finset ι) (h : ∀ i, Controlled U (f i)) :
    Controlled U (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (show Controlled U 0 from const U 0)
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih
theorem real (h : Controlled U f) : Controlled U (fun z => ((f z).re:ℂ)) := by
  obtain ⟨s,hs,hh⟩ := h.algebraic
  exact ⟨h.analytic.mono fun _ h => (Complex.ofRealCLM.analyticAt _).comp ((Complex.reCLM.analyticAt _).comp h),
    s,hs,fun {_} F he => real_mem (hh F he)⟩
variable {ι : Type} [Fintype ι]
theorem common {f : ι → ScalarAt α} (h : ∀ i, Controlled U (f i)) :
    ∃ s ∈ U.base, ∀ i, law s (f i) := by
  choose s hs hf using fun i => (h i).algebraic
  refine ⟨{z | ∀ i, z ∈ s i},eventually_all.mpr hs,fun i {_} F he => hf i F ?_⟩
  exact he.mono fun _ h => h i
theorem relations {f : ι → ScalarAt α} (h : ∀ i, Controlled U (f i)) :
    ∃ I : Ribbon U, (∀ p, AnalyticOnNhd ℝ (fun x i => f i (p,x)) (I.area p)) ∧
      Poles.AlgebraicData (fun p x y => x ∈ I.area p ∧ ∀ i, y i = f i (p,x)) := by
  obtain ⟨s,hs,hf⟩ := common h
  have ha := eventually_all.mpr fun i => (h i).analytic
  obtain ⟨I,hI⟩ := U.ribbon (ha.and hs)
  refine ⟨I,fun p x hx => AnalyticAt.pi (hI p x hx).1,fun {_} F _ he i => ?_⟩
  have hg := hf i F (he.mono fun _ h => (hI _ _ h.1).2)
  exact congr_mem hg (he.mono fun _ h => (h.2 i).symm)
end Controlled
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.RibbonLaw
section -- module Hilbert16.Interior.ControlBranch
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base
variable {α ι : Type} [Fintype ι] {U : Generic α} {ε : ℝ}
theorem track {R : α → ℝ → (ι → ℂ) → Prop} {L : Library α ι ε} {z : Line α → ι → ℂ}
    (h : L.covers R) (he : ε ≤ 1)
    (ha : ∀ᶠ p in U.base, AnalyticAt ℝ (fun t => z (p.1,t)) p.2)
    (hr : ∀ᶠ p in U.base, R p.1 p.2 (z p)) :
    ∃ i, ∀ᶠ p in U.base, p.2 ∈ (L.label i).region p.1 ∧ (L.label i).run p.1 p.2 = z p := by
  obtain ⟨I,hI⟩ := U.ribbon ((U.avoiding L.cuts L.card).and (ha.and hr))
  let fits := fun i a => ∀ x ∈ I.area a, x ∈ (L.label i).region a ∧ (L.label i).run a x = z (a,x)
  have hh : ∀ᶠ (p : Line α) in U.line, ∃ i, fits i p.1 := by
    filter_upwards [I.physical] with p hp
    obtain ⟨i,hi,hz⟩ := Library.tracks he h (I.open' p.1) (I.connected p.1) ⟨_,hp⟩
      (fun _ h => (hI _ _ h).1) (fun _ h => (hI _ _ h).2.1) (fun _ h => (hI _ _ h).2.2)
    exact ⟨i,fun _ h => ⟨hi h,hz h⟩⟩
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp hh
  exact ⟨i,U.base_of (I.restrict _ hi) fun p x hx =>
    (Ribbon.of_restrict hx).2 x (Ribbon.of_restrict hx).1⟩
namespace Controlled
theorem prepare {f : ι → ScalarAt α} (h : ∀ i, Controlled U (f i)) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ A : Label α ι ε, ∀ᶠ p in U.base, p.2 ∈ A.region p.1 ∧ ∀ i, A.run p.1 p.2 i = f i p := by
  obtain ⟨I,ha,hR⟩ := relations h
  obtain ⟨L,hL⟩ := (hR.cover he).library
  let z := fun p i => f i p
  obtain ⟨i,hi⟩ := track (U := U) (z := z) hL he' (U.base_of I (fun _ _ h => ha _ _ h))
    (U.base_of I (fun _ _ h => ⟨h,fun _ => rfl⟩))
  exact ⟨L.label i,hi.mono fun _ h => ⟨h.1,congrFun h.2⟩⟩
variable {f g : ScalarAt α}
theorem zero_or (h : Controlled U f) :
    (∀ᶠ z in U.base, f z = 0) ∨ ∀ᶠ z in U.base, f z ≠ 0 := by
  obtain ⟨A,ha⟩ := prepare (fun _ : Unit => h) zero_lt_one le_rfl
  let b := fun p => (A.chart.lead ()).coefficient p (A.center p)
  have he : ∀ᶠ z in U.base, f z = 0 ↔ b z.1 = 0 := by
    filter_upwards [ha] with p hp
    rw [← hp.2 ()]
    exact A.chart.branch_zero _ _ le_rfl _ hp.1 ()
  by_cases hh : ∀ᶠ (z : Line α) in U.line, b z.1 = 0
  · exact Or.inl ((he.and (U.parameter (q := fun a => b a = 0) hh)).mono fun _ h => h.1.mpr h.2)
  exact Or.inr ((he.and (U.parameter (q := fun a => b a ≠ 0) (Ultrafilter.eventually_not.mpr hh))).mono
    fun _ h => h.1.not.mpr h.2)
theorem lift_zero (h : Controlled U f) (he : ∀ᶠ z in U.line, f z = 0) : ∀ᶠ z in U.base, f z = 0 := by
  rcases h.zero_or with h|h
  · exact h
  obtain ⟨_,he,h⟩ := (he.and (h.filter_mono U.line_le)).exists
  exact (h he).elim
theorem lift_ne (h : Controlled U f) (he : ∀ᶠ z in U.line, f z ≠ 0) : ∀ᶠ z in U.base, f z ≠ 0 := by
  rcases h.zero_or with h|h
  · obtain ⟨_,he,h⟩ := (he.and (h.filter_mono U.line_le)).exists
    exact (he h).elim
  exact h
theorem inv (h : Controlled U f) : Controlled U f⁻¹ := by
  rcases h.zero_or with h₀|h₀
  · exact (const U 0).congr (h₀.mono fun _ h => by simp [h])
  obtain ⟨s,hs,hh⟩ := h.algebraic
  exact ⟨(h.analytic.and h₀).mono fun _ h => h.1.inv h.2,s,hs,fun {_} F he => inv_mem (hh F he)⟩
theorem div (h : Controlled U f) (k : Controlled U g) : Controlled U (f/g) := by
  simpa only [div_eq_mul_inv] using h.mul k.inv
theorem absPower (h : Controlled U f) (q : ℚ) : Controlled U (fun z => power q (f z)) := by
  rcases h.zero_or with h₀|h₀
  · exact (const U (power q 0)).congr (h₀.mono fun _ h => congrArg (power q) h.symm)
  obtain ⟨s,hs,hh⟩ := h.algebraic
  exact ⟨(h.analytic.and h₀).mono fun _ h => (analytic_power q h.2).comp_of_eq h.1 rfl,
    s,hs,fun {_} F he => absPower_mem (hh F he) q⟩
end Controlled
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.ControlBranch
section -- module Hilbert16.Interior.ControlRoots
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Controlled
open Base Scalar Poles
variable {α : Type} {U : Generic α} {m : ℕ} {a : Line α → Coeff m}
  (ha : ∀ i, Controlled U (fun z => a z i))
include ha
theorem root {f : ScalarAt α}
    (hf : ∀ᶠ z in U.base, AnalyticAt ℝ (fun t => f (z.1,t)) z.2)
    (hn : ∀ᶠ z in U.base, a z ≠ 0) (he : ∀ᶠ z in U.base, poly (a z) (f z) = 0) : Controlled U f := by
  obtain ⟨s,hs,h⟩ := common ha
  refine ⟨hf,_,inter_mem hs (hn.and he),fun {_} F hF => ?_⟩
  exact roots_mem (a := a ∘ source F) (fun i => h i F (hF.mono fun _ h => h.1))
    (hF.mono fun _ h => h.2.1) (hF.mono fun _ h => h.2.2)
theorem lift_active (hn : ∀ᶠ z in U.line, a z ≠ 0) : ∀ᶠ z in U.base, a z ≠ 0 := by
  have h : ∀ᶠ z in U.line, ∃ i, a z i ≠ 0 := hn.mono fun _ h => by
    by_contra! he
    exact h (funext he)
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp h
  exact ((ha i).lift_ne hi).mono fun _ h he => h (congrFun he i)
theorem motion (hn : ∀ᶠ z in U.base, a z ≠ 0) :
    ∃ (I : Ribbon U) (b : Line α → Coeff m) (k : Fin (m+1)),
      ∀ p, Motion (fun x => a (p,x)) (fun x => b (p,x)) k (I.area p) := by
  classical
  obtain ⟨I,hI,hR⟩ := relations ha
  let R := fun p x (y : Coeff m) => x ∈ I.area p ∧ ∀ i, y i = a (p,x) i
  obtain ⟨n,h⟩ := branches (R := R) (fun {_} F z => hR F z)
  choose S hS hM using h
  obtain ⟨J,hJ⟩ := U.ribbon ((U.base_of (q := fun z => z ∈ I.set) I fun _ _ h => h).and ((U.avoiding S hS).and hn))
  have H (p) : ∃ b k, Motion (fun x => a (p,x)) b k (J.area p) := by
    rcases hM p (J.area p) (fun x => a (p,x)) (J.open' p) (J.connected p)
      (fun x hx => (hJ _ _ hx).2.1) (fun x hx => hI _ _ (hJ _ _ hx).1)
      (fun x hx => ⟨(hJ _ _ hx).1,fun _ => rfl⟩) with hv|hb
    · have he : J.area p = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => (hJ _ _ hx).2.2 (hv _ hx)
      rw [he]
      exact ⟨0,0,fun _ h => h.elim,fun _ h => h.elim,fun _ _ _ h => h.elim⟩
    exact hb
  choose b k hb using H
  have he : ∀ᶠ (z : Line α) in U.line, ∃ i, k z.1 = i := .of_forall fun _ => ⟨_,rfl⟩
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp he
  let K := J.restrict (fun p => k p = i) hi
  refine ⟨K,fun z => b z.1 z.2,i,fun p => ?_⟩
  by_cases he : k p = i
  · simpa [K,Ribbon.restrict,he] using hb p
  have hE : K.area p = ∅ := by simp [K,Ribbon.restrict,he]
  rw [hE]
  exact ⟨fun _ h => h.elim,fun _ h => h.elim,fun _ _ _ h => h.elim⟩
theorem select_root {z : Point α → ℂ} (hn : ∀ᶠ x in U.line, a x ≠ 0)
    (hz : ∀ᶠ x in U.filter, poly (a (project x)) (z x) = 0) :
    ∃ f : ScalarAt α, Controlled U f ∧ (∀ᶠ x in U.base, poly (a x) (f x) = 0) ∧
      ∀ᶠ x in U.filter, f (project x) = z x := by
  obtain ⟨I,b,k,hb⟩ := motion ha (lift_active ha hn)
  have he : ∀ᶠ x in U.filter, ∃ j : Fin k.val, b (project x) (index k j) = z x := by
    filter_upwards [show ∀ᶠ (x : Point α) in U.filter, x.2.1 ∈ I.area x.1 from I.physical,hz] with x hx hz
    have hh : ListAt (a (project x)) (b (project x)) k := (hb x.1).factor _ hx
    rw [hh.factor,mul_eq_zero] at hz
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp (hz.resolve_left hh.nonzero)
    exact ⟨i,(sub_eq_zero.mp hi).symm⟩
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp he
  let f := fun x => b x (index k j)
  have hf : ∀ᶠ x in U.base, poly (a x) (f x) = 0 :=
    U.base_of I fun p x hx => ((hb p).factor _ hx).root j.isLt
  refine ⟨f,root ha ?_ (lift_active ha hn) hf,hf,hj⟩
  exact U.base_of I fun p x hx => analytic_project ((hb p).analytic _ hx) _
end Hilbert16.Interior.Scene.Controlled
end
end -- module Hilbert16.Interior.ControlRoots
section -- module Hilbert16.Interior.ScalarExpr
noncomputable section
open Set Filter
namespace Hilbert16.Interior.Scene
open Scalar
variable {α : Type} (U : Generic α)
public def Dx (f : ScalarAt α) (z : Line α) := deriv (fun x => f (z.1,x)) z.2
public inductive Expr : ScalarAt α → Prop where
  | parameter (c : α → ℂ) : Expr (fun z => c z.1)
  | variableAt : Expr (fun z => (z.2:ℂ))
  | add {f g} : Expr f → Expr g → Expr (f+g)
  | neg {f} : Expr f → Expr (-f)
  | mul {f g} : Expr f → Expr g → Expr (f*g)
  | inv {f} : Expr f → Expr f⁻¹
  | real {f} : Expr f → Expr (fun z => ((f z).re:ℂ))
  | root {f} {m : ℕ} {a : Line α → Coeff m} :
      (∀ i, Expr (fun z => a z i)) → Controlled U f →
      (∀ᶠ z in U.base, a z ≠ 0) → (∀ᶠ z in U.base, poly (a z) (f z) = 0) → Expr f
  | congr {f g} : Expr f → f =ᶠ[U.base] g → Expr g
namespace Expr
variable {U} {f g : ScalarAt α}
theorem control (h : Expr U f) : Controlled U f := by
  induction h with
  | parameter c => exact Controlled.parameter U c
  | variableAt => exact Controlled.basepoint U
  | add _ _ h k => exact h.add k
  | neg _ h => exact h.neg
  | mul _ _ h k => exact h.mul k
  | inv _ h => exact h.inv
  | real _ h => exact h.real
  | root _ h _ _ _ => exact h
  | congr _ he h => exact h.congr he
theorem const (U : Generic α) (c : ℂ) : Expr U (fun _ => c) := parameter (fun _ => c)
theorem sub (h : Expr U f) (k : Expr U g) : Expr U (f-g) := by
  simpa only [sub_eq_add_neg] using h.add k.neg
theorem div (h : Expr U f) (k : Expr U g) : Expr U (f/g) := by
  simpa only [div_eq_mul_inv] using h.mul k.inv
theorem pow (h : Expr U f) (n : ℕ) : Expr U (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact const U 1
  | succ n ih => rw [pow_succ]; exact ih.mul h
theorem sum {ι : Type} {f : ι → ScalarAt α} (s : Finset ι) (h : ∀ i, Expr U (f i)) :
    Expr U (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact const U 0
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih
theorem fun_sum {ι : Type} {f : ι → ScalarAt α} (s : Finset ι) (h : ∀ i, Expr U (f i)) :
    Expr U (fun z => ∑ i ∈ s, f i z) :=
  (sum s h).congr (.of_forall fun _ => Finset.sum_apply ..)
variable {m : ℕ} {a : Line α → Coeff m} (ha : ∀ i, Expr U (fun z => a z i))
include ha
theorem eval (h : Expr U f) : Expr U (fun z => poly (a z) (f z)) :=
  fun_sum _ fun i => (ha i).mul (h.pow i.val)
theorem shift (h : Expr U f) (j : Fin (m+1)) : Expr U (fun z => Scalar.shift (a z) (f z) j) :=
  fun_sum _ fun i => ((ha i).mul (const U (i.val.choose j.val))).mul (h.pow (i.val-j.val))
theorem select_root {z : Point α → ℂ} (hn : ∀ᶠ x in U.line, a x ≠ 0)
    (hz : ∀ᶠ x in U.filter, poly (a (project x)) (z x) = 0) :
    ∃ f : ScalarAt α, Expr U f ∧ (∀ᶠ x in U.base, poly (a x) (f x) = 0) ∧
      ∀ᶠ x in U.filter, f (project x) = z x := by
  have hh := fun i => (ha i).control
  obtain ⟨f,hf,he,hh'⟩ := Controlled.select_root hh hn hz
  exact ⟨f,root ha hf (Controlled.lift_active hh hn) he,he,hh'⟩
end Expr
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.ScalarExpr
section -- module Hilbert16.Interior.ExprDerivative
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Expr
open Scalar
variable {α : Type} {U : Generic α} {f g : ScalarAt α} {m : ℕ} {a : Line α → Coeff m}
theorem hasDeriv (h : Expr U f) :
    ∀ᶠ z in U.base, HasDerivAt (fun x => f (z.1,x)) (Dx f z) z.2 :=
  h.control.analytic.mono fun _ h => h.differentiableAt.hasDerivAt
theorem dx_congr (h : f =ᶠ[U.base] g) : Dx f =ᶠ[U.base] Dx g :=
  (U.near h).mono fun _ he => Filter.EventuallyEq.deriv_eq he
private theorem order (ha : ∀ i, Expr U (fun z => a z i)) (hf : Expr U f)
    (hn : ∀ᶠ z in U.base, a z ≠ 0) (he : ∀ᶠ z in U.base, poly (a z) (f z) = 0) :
    ∃ j : Fin m, ∀ᶠ z in U.base, Scalar.shift (a z) (f z) j.castSucc = 0 ∧
      Scalar.shift (a z) (f z) j.succ ≠ 0 := by
  have hh : ∀ᶠ z in U.line, ∃ j : Fin m, Scalar.shift (a z) (f z) j.castSucc = 0 ∧
      Scalar.shift (a z) (f z) j.succ ≠ 0 := by
    filter_upwards [hn.filter_mono U.line_le,he.filter_mono U.line_le] with z hn he
    by_contra! h
    have h₀ : Scalar.shift (a z) (f z) 0 = 0 := by simpa [Scalar.shift,poly] using he
    apply shift_nonzero hn (f z)
    funext i
    exact Fin.induction h₀ (fun j hj => h j hj) i
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp hh
  exact ⟨j,((shift ha hf j.castSucc).control.lift_zero (hj.mono fun _ h => h.1)).and
    ((shift ha hf j.succ).control.lift_ne (hj.mono fun _ h => h.2))⟩
theorem root_derivative (ha : ∀ i, Expr U (fun z => a z i)) (hf : Expr U f)
    (hn : ∀ᶠ z in U.base, a z ≠ 0) (he : ∀ᶠ z in U.base, poly (a z) (f z) = 0)
    (hd : ∀ i, Expr U (Dx (fun z => a z i))) : Expr U (Dx f) := by
  obtain ⟨j,hj⟩ := order ha hf hn he
  let d := fun z i => Dx (fun z => a z i) z
  have hk : Expr U (fun z => Poles.speed (a z) (d z) (f z) j) :=
    (shift (a := d) hd hf j.castSucc).neg.div ((const U (j.succ.val:ℂ)).mul (shift ha hf j.succ))
  refine hk.congr ?_
  have hv := eventually_all.mpr fun i => (ha i).hasDeriv
  filter_upwards [U.near (hj.mono fun _ h => h.1),hj,hv,hf.hasDeriv] with z h₀ h hd hv
  have hh := Poles.derivative_shift (a := fun x => a (z.1,x)) (da := d z) hd hv j
  have h₁ := hh.deriv.symm.trans ((Filter.EventuallyEq.deriv_eq h₀).trans (deriv_const ..))
  have hp : (j.succ.val:ℂ) ≠ 0 := by exact_mod_cast (show j.succ.val ≠ 0 by simp)
  apply Eq.symm
  refine (eq_div_iff (mul_ne_zero hp h.2)).mpr ?_
  linear_combination h₁
theorem derivative (h : Expr U f) : Expr U (Dx f) := by
  induction h with
  | parameter c =>
    exact (const U 0).congr (.of_forall fun z => (deriv_const z.2 (c z.1)).symm)
  | variableAt =>
    exact (const U 1).congr (.of_forall fun _ => (Complex.ofRealCLM.hasDerivAt.deriv).symm)
  | add h g ih ig =>
    refine (ih.add ig).congr ?_
    exact (h.hasDeriv.and g.hasDeriv).mono fun _ he => (he.1.add he.2).deriv.symm
  | neg h ih => exact ih.neg.congr (h.hasDeriv.mono fun _ h => h.neg.deriv.symm)
  | mul h g ih ig =>
    refine ((ih.mul g).add (h.mul ig)).congr ?_
    exact (h.hasDeriv.and g.hasDeriv).mono fun _ he => (he.1.mul he.2).deriv.symm
  | @inv f h ih =>
    rcases h.control.zero_or with he|he
    · have h₀ : f⁻¹ =ᶠ[U.base] (fun _ => 0) := he.mono fun _ h => by simp [h]
      exact (const U 0).congr ((dx_congr h₀).mono fun _ h => by simpa [Dx] using h.symm)
    refine (ih.neg.div (h.pow 2)).congr ?_
    exact (h.hasDeriv.and he).mono fun _ h => (h.1.inv h.2).deriv.symm
  | real h ih =>
    refine ih.real.congr ?_
    exact h.hasDeriv.mono fun _ h => ((Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp_hasDerivAt _ h).deriv.symm
  | root ha hf hn he hd => exact root_derivative ha (root ha hf hn he) hn he hd
  | congr _ he ih => exact ih.congr (dx_congr he)
end Hilbert16.Interior.Scene.Expr
end
end -- module Hilbert16.Interior.ExprDerivative
section -- module Hilbert16.Interior.ExprPower
noncomputable section
open Set Filter
namespace Hilbert16.Interior.Scene.Expr
open Scalar Base
variable {α : Type} {U : Generic α} {f g : ScalarAt α}
theorem lift_eq (h : Expr U f) (k : Expr U g) (he : f =ᶠ[U.line] g) : f =ᶠ[U.base] g :=
  ((h.sub k).control.lift_zero (he.mono fun _ h => sub_eq_zero.mpr h)).mono fun _ h => sub_eq_zero.mp h
theorem zpow (h : Expr U f) (n : ℤ) : Expr U (fun z => f z^n) := by
  cases n with
  | ofNat n => exact h.pow n
  | negSucc n => exact (h.pow (n+1)).inv
theorem of_pow (h : Controlled U f) {n : ℕ} (hn : 0 < n) (g : Expr U (fun z => f z^n)) :
    Expr U f := by
  have h₀ : Fin.last n ≠ 0 := by intro h; have := congrArg Fin.val h; simpa using hn.ne' this
  let a : Line α → Coeff n := fun z j => (if j = Fin.last n then 1 else 0)-(if j = 0 then f z^n else 0)
  refine root (a := a) (fun i => ?_) h (.of_forall fun z => ?_) (.of_forall fun z => ?_)
  · have he : Expr U (fun z => if i = 0 then f z^n else 0) := by split; exact g; exact const U 0
    exact (const U (if i = Fin.last n then 1 else 0)).sub he
  · intro he
    have := congrFun he (Fin.last n)
    simp [a,h₀] at this
  simp [poly,a,sub_mul,Finset.sum_sub_distrib,ite_mul]
theorem norm (h : Expr U f) : Expr U (fun z => (‖f z‖:ℂ)) := by
  have hc : Controlled U (fun z => (‖f z‖:ℂ)) := by simpa [power] using h.control.absPower 1
  have hi : Expr U (fun z => ((f z).im:ℂ)) :=
    (h.mul (const U (-Complex.I))).real.congr (.of_forall fun _ => by simp [Complex.mul_re])
  refine of_pow hc (n := 2) (by norm_num) (((h.real.mul h.real).add (hi.mul hi)).congr (.of_forall fun z => ?_))
  simp only [Pi.add_apply,Pi.mul_apply,← Complex.ofReal_mul,← Complex.ofReal_add,← Complex.ofReal_pow,Complex.sq_norm]
  rfl
theorem absPower (h : Expr U f) (q : ℚ) : Expr U (fun z => power q (f z)) := by
  refine of_pow (h.control.absPower q) q.den_pos ((h.norm.zpow q.num).congr (.of_forall fun z => ?_))
  have hn : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  simp only [power,← Complex.ofReal_pow,← Complex.ofReal_zpow,
    ← Real.rpow_mul_natCast (norm_nonneg _),Rat.cast_def,div_mul_cancel₀ _ hn,Real.rpow_intCast]
theorem offset (U : Generic α) (c : α → ℝ) : Expr U (fun z => (↑(z.2-c z.1):ℂ)) :=
  (variableAt.sub (parameter (fun p => (c p:ℂ)))).congr (.of_forall fun _ => by simp)
theorem term (U : Generic α) (c : α → ℝ) (t : Term α) :
    Expr U (fun z => t.eval z.1 (c z.1) |z.2-c z.1|) := by
  have he := (offset U c).absPower t.weight
  refine ((parameter (fun p => t.coefficient p (c p))).mul he).congr (.of_forall fun _ => ?_)
  simp only [Pi.mul_apply,power,Complex.norm_real,Real.norm_eq_abs,Term.eval]
end Hilbert16.Interior.Scene.Expr
end
end -- module Hilbert16.Interior.ExprPower
section -- module Hilbert16.Interior.RibbonTrace
noncomputable section
open Set Filter
namespace Hilbert16.Interior.Scene
open Projection
variable {α F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {U : Generic α}
theorem Ribbon.encoded (I : Ribbon U) : Encoded I.area := by
  have hh := ((Known.ident (Encoded.univ (α := α) (E := ℝ))).interval I.area I.open' I.connected).yes
  convert hh using 1
  ext a x
  simp [whereAt]
theorem Generic.strip (U : Generic α) : ∀ᶠ (z : Line α) in U.line, z.2 ∈ Ioo (-1) 1 := by
  change ∀ᶠ (z : Point α) in U.filter, z.2.1 ∈ Ioo (-1) 1
  filter_upwards [U.inside] with z hz
  have h := mem_ball_zero_iff.mp hz
  exact abs_lt.mp ((le_max_left _ _).trans_lt h)
theorem Generic.promote (U : Generic α) {s : α → Set ℝ} (hs : Encoded s)
    (he : ∀ᶠ (z : Line α) in U.line, z.2 ∈ s z.1) : ∀ᶠ z in U.base, z.2 ∈ s z.1 := by
  let I : Ribbon U := ⟨fun _ => Ioo (-1) 1,fun _ => isOpen_Ioo,fun _ => ordConnected_Ioo,U.strip⟩
  have h := (hs.inter I.encoded).bounded (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    (fun _ _ h => Ioo_subset_Icc_self h.2)
  obtain ⟨n,hn⟩ := h.uniform
  choose T ht ht' using hn
  obtain ⟨J,hJ⟩ := Ribbon.gap U T ht
  have hg : ∀ᶠ (z : Line α) in U.line, J.area z.1 ⊆ s z.1 := by
    filter_upwards [J.physical,I.physical,he] with z hj hi hs
    exact fun y hy => ((ht' _ (J.connected _) (hJ _) _ hj _ hy).mp ⟨hs,hi⟩).1
  exact U.base_of (J.restrict (fun p => J.area p ⊆ s p) hg)
    (fun _ _ h => (Ribbon.of_restrict h).2 (Ribbon.of_restrict h).1)
public def Trace (U : Generic α) (f : Line α → F) :=
  ∃ I : Ribbon U, Known I.area (fun p x => f (p,x))
namespace Trace
variable {f g : Line α → F}
theorem congr (h : Trace U f) (he : f =ᶠ[U.base] g) : Trace U g := by
  obtain ⟨I,hI⟩ := h
  obtain ⟨J,hJ⟩ := U.ribbon he
  exact ⟨I.inter J,(hI.restrict (I.inter J).encoded (fun _ _ h => h.1)).congr (fun p x h => hJ p x h.2)⟩
theorem pair {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {v : Line α → G} (h : Trace U f) (k : Trace U v) : Trace U (fun z => (f z,v z)) := by
  obtain ⟨I,hI⟩ := h
  obtain ⟨J,hJ⟩ := k
  exact ⟨I.inter J,(hI.restrict (I.inter J).encoded (fun _ _ h => h.1)).pair
    (hJ.restrict (I.inter J).encoded (fun _ _ h => h.2))⟩
theorem lift_eq (h : Trace U f) (k : Trace U g) (he : f =ᶠ[U.line] g) : f =ᶠ[U.base] g := by
  obtain ⟨I,hI⟩ := h.pair k
  have ht := (hI.fst.sub hI.snd).equation
  have hv := U.promote ht ((I.physical.and he).mono fun _ h => ⟨h.1,sub_eq_zero.mpr h.2⟩)
  exact hv.mono fun _ h => sub_eq_zero.mp h.2
theorem lift_pos {f : Line α → ℝ} (h : Trace U f) (he : ∀ᶠ z in U.line, 0 < f z) :
    ∀ᶠ z in U.base, 0 < f z := by
  obtain ⟨I,hI⟩ := h
  exact (U.promote hI.positive (I.physical.and he)).mono fun _ h => h.2
end Trace
theorem Controlled.trace {f : ScalarAt α} (h : Controlled U f) : Trace U f := by
  obtain ⟨A,hA⟩ := Controlled.prepare (fun _ : Unit => h) zero_lt_one le_rfl
  obtain ⟨I,hI⟩ := U.ribbon hA
  refine ⟨I,?_⟩
  exact ((Known.ident I.encoded).run id A (fun _ _ h => (hI _ _ h).1) ()).congr fun _ _ h => (hI _ _ h).2 ()
theorem Expr.real_trace {f : Line α → ℝ} (h : Expr U (fun z => (f z:ℂ))) : Trace U f := by
  obtain ⟨I,hI⟩ := h.control.trace
  exact ⟨I,hI.re⟩
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.RibbonTrace
section -- module Hilbert16.Interior.ClockSelect
noncomputable section
open Set Filter
namespace Hilbert16.Interior.Scene
open Base Projection
variable {α ι : Type} [Fintype ι] {U : Generic α} {ε : ℝ}
theorem Generic.interval (U : Generic α) (I : α → Set ℝ) (h : ∀ p, (I p).OrdConnected)
    (hi : ∀ᶠ (z : Line α) in U.line, z.2 ∈ I z.1) : ∀ᶠ z in U.base, z.2 ∈ I z.1 := by
  let S := fun p => ({sInf (I p),sSup (I p)} : Finset ℝ)
  have hS (p) : (S p).card ≤ 2 := Finset.card_insert_le ..
  obtain ⟨J,hJ⟩ := Ribbon.gap U S hS
  have hp : ∀ᶠ (z : Line α) in U.line, J.area z.1 ⊆ I z.1 := by
    filter_upwards [J.physical,hi] with z hj hi
    exact fun x hx => (Projection.interval (h _) (J.connected _) (hJ _) _ hj _ hx).mp hi
  exact U.base_of (J.restrict (fun p => J.area p ⊆ I p) hp)
    (fun _ _ h => (Ribbon.of_restrict h).2 (Ribbon.of_restrict h).1)
theorem Generic.nearer (U : Generic α) (a b : α → ℝ)
    (h : ∀ᶠ (z : Line α) in U.line, |z.2-a z.1| ≤ |z.2-b z.1|) :
    ∀ᶠ z in U.base, |z.2-a z.1| ≤ |z.2-b z.1| := by
  let hs := Encoded.univ (α := α) (E := ℝ)
  have he := fun c : α → ℝ => ((Known.ident hs).sub (Known.parameter hs c)).abs
  have hv := U.promote ((he a).le (he b)).yes (h.mono fun _ h => ⟨mem_univ _,h⟩)
  exact hv.mono fun _ h => h.2
theorem Controlled.compatible {f : ι → ScalarAt α} (h : ∀ i, Controlled U (f i)) (old : α → ℝ)
    (he : 0 < ε) : ∃ A : Label α ι ε, ∀ᶠ z in U.base,
      z.2 ∈ A.region z.1 ∧ |z.2-A.center z.1| ≤ |z.2-old z.1| ∧ ∀ i, A.run z.1 z.2 i = f i z := by
  classical
  obtain ⟨I,_,hR⟩ := relations h
  obtain ⟨C,_,S,hS⟩ := hR.cover he
  let D := insert old C
  let T := ↥D × Bool × ↥S
  let key : T → Label α ι ε := fun t => ⟨t.1.val,t.2.1,t.2.2.val⟩
  have hn : ∀ᶠ (z : Line α) in U.line, ∀ c ∈ D, z.2 ≠ c z.1 :=
    (eventually_all_finset D).mpr fun c _ => U.coordinate c
  have ht : ∀ᶠ (z : Line α) in U.line, ∃ t, z.2 ∈ (key t).region z.1 ∧
      |z.2-(key t).center z.1| ≤ |z.2-old z.1| ∧ ∀ i, (key t).run z.1 z.2 i = f i z := by
    filter_upwards [hn,I.physical] with z hz hi
    obtain ⟨c,hc,hh⟩ := Finset.exists_min_image D (fun c => |z.2-c z.1|) ⟨old,Finset.mem_insert_self ..⟩
    obtain ⟨B,hB,hb,hz'⟩ := hS z.1 z.2 (c z.1) (fun i => f i z) ⟨hi,fun _ => rfl⟩ (hz _ hc)
      (fun _ h => hh _ (Finset.mem_insert_of_mem h))
    obtain ⟨d,hd⟩ := side_exists (hz _ hc)
    refine ⟨(⟨c,hc⟩,d,⟨B,hB⟩),⟨hd,?_⟩,hh _ (Finset.mem_insert_self ..),fun i => ?_⟩
    · change B.args z.1 (c z.1) (Base.side d (c z.1) z.2) ∈ _
      rw [side_abs hd]; exact hb
    change B.formula z.1 (c z.1) (Base.side d (c z.1) z.2) i = _
    rw [side_abs hd]
    exact (hz' i).symm
  obtain ⟨t,ht⟩ := Ultrafilter.eventually_exists_iff.mp ht
  let A := key t
  have hr := U.interval A.region (fun p => A.chart.connected_base _ _ _) (ht.mono fun _ h => h.1)
  have hc := U.nearer A.center old (ht.mono fun _ h => h.2.1)
  obtain ⟨J,hJ⟩ := U.ribbon hr
  have hb (i) : Trace U (fun z => A.run z.1 z.2 i) := ⟨J,(Known.ident J.encoded).run id A hJ i⟩
  exact ⟨A,hr.and (hc.and (eventually_all.mpr fun i => (hb i).lift_eq (h i).trace (ht.mono fun _ h => h.2.2 i)))⟩
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.ClockSelect
section -- module Hilbert16.Interior.ClockAnchor
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base
variable {α : Type} {U : Generic α}
public def sign (e : Bool) : ℝ := if e then 1 else -1
theorem side_mul (e : Bool) (a x : ℝ) : Base.side e a x = sign e*(x-a) := by
  cases e <;> simp [sign,Base.side]
theorem sign_inv (e : Bool) : sign e*sign e = 1 := by cases e <;> norm_num [sign]
theorem Generic.direction (U : Generic α) (c : α → ℝ) :
    ∃ d, ∀ᶠ z in U.base, 0 < Base.side d (c z.1) z.2 := by
  have hc : ∀ᶠ (z : Line α) in U.line, z.2 ≠ c z.1 := U.coordinate c
  obtain ⟨d,hd⟩ := Ultrafilter.eventually_exists_iff.mp (hc.mono fun _ h => side_exists h)
  cases d
  · have ht := U.interval (fun a => Iio (c a)) (fun _ => ordConnected_Iio) (hd.mono fun _ h => sub_pos.mp h)
    exact ⟨false,ht.mono fun _ h => sub_pos.mpr h⟩
  have ht := U.interval (fun a => Ioi (c a)) (fun _ => ordConnected_Ioi) (hd.mono fun _ h => sub_pos.mp h)
  exact ⟨true,ht.mono fun _ h => sub_pos.mpr h⟩
public structure Clock (U : Generic α) where
  center : α → ℝ
  direction : Bool
  positive : ∀ᶠ z in U.base, 0 < Base.side direction (center z.1) z.2
namespace Clock
variable (C : Clock U)
public def τ (z : Line α) := Base.side C.direction (C.center z.1) z.2
public def value (t : Term α) (z : Line α) := t.eval z.1 (C.center z.1) (C.τ z)
public def nearer (c : α → ℝ) := ∀ᶠ z in U.base, |z.2-C.center z.1| ≤ |z.2-c z.1|
theorem abs_eq : ∀ᶠ z in U.base, C.τ z = |z.2-C.center z.1| := C.positive.mono fun _ h => side_abs h
theorem expr (t : Term α) : Expr U (C.value t) :=
  (Expr.term U C.center t).congr (C.abs_eq.mono fun _ h => congrArg _ h.symm)
private theorem anchor_eq {t c b q : ℝ} (ht : 0 < t) (hc : 0 < c) (hb : 0 < b) (hq : q ≠ 0) :
    (b*t^q/c)^q⁻¹ = t/(c/b)^q⁻¹ := by
  rw [Real.div_rpow (by positivity) hc.le,Real.mul_rpow hb.le (by positivity),← Real.rpow_mul ht.le,
    mul_inv_cancel₀ hq,Real.rpow_one,Real.div_rpow hc.le hb.le]
  field_simp
theorem baseline {T : Term α} (hw : T.weight ≠ 0) {l : ℂ} (hl : l ≠ 0)
    (h : Tendsto (C.value T) U.line (𝓝 l)) :
    ∃ b : α → ℝ, (∀ᶠ z in U.base, 0 < b z.1) ∧ Tendsto (fun z => C.τ z/b z.1) U.line (𝓝 1) := by
  let q : ℝ := T.weight
  let c := fun p => ‖T.coefficient p (C.center p)‖
  let b := fun p => (‖l‖/c p)^q⁻¹
  have hp := norm_pos_iff.mpr hl
  have hh : ∀ᶠ (z : Line α) in U.line, 0 < c z.1 := by
    filter_upwards [h.eventually_ne hl] with z hz
    exact norm_pos_iff.mpr (left_ne_zero_of_mul hz)
  have hk : ∀ᶠ z in U.base, 0 < b z.1 := (U.parameter (q := fun p => 0 < c p) hh).mono
    fun _ h => Real.rpow_pos_of_pos (div_pos hp h) _
  refine ⟨b,hk,?_⟩
  have he : Tendsto (fun z => ‖C.value T z‖/‖l‖) U.line (𝓝 1) := by simpa [hp.ne'] using h.norm.div_const ‖l‖
  have hr := (Euler.analytic_power q⁻¹ zero_lt_one).continuousAt.tendsto.comp he
  simp only [Real.one_rpow] at hr
  refine hr.congr' ?_
  filter_upwards [hh,C.positive.filter_mono U.line_le] with z hc ht
  have ht : 0 < C.τ z := ht
  change (‖C.value T z‖/‖l‖)^q⁻¹ = _
  simp only [value,Term.eval,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos ht _)]
  exact anchor_eq ht hp hc (by exact_mod_cast hw)
public def atBaseline (b : α → ℝ) (p : α) := C.center p+sign C.direction*b p
theorem anchor {b : α → ℝ} (hb : ∀ᶠ z in U.base, 0 < b z.1)
    (h : Tendsto (fun z => C.τ z/b z.1) U.line (𝓝 1)) :
    ∃ D : Clock U, D.center = C.atBaseline b ∧ D.nearer C.center := by
  obtain ⟨d,hd⟩ := U.direction (C.atBaseline b)
  refine ⟨⟨_,d,hd⟩,rfl,U.nearer _ _ ?_⟩
  have he := h.eventually (eventually_gt_nhds (show (1/2:ℝ) < 1 by norm_num))
  filter_upwards [hb.filter_mono U.line_le,C.abs_eq.filter_mono U.line_le,he] with z hb ht he
  have he' := (lt_div_iff₀ hb).mp he
  change |z.2-C.atBaseline b z.1| ≤ |z.2-C.center z.1|
  rw [← ht,abs_le]
  unfold atBaseline τ Base.side sign at *
  cases e : C.direction <;> simp [e] at he' ⊢ <;> constructor <;> linarith
end Clock
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.ClockAnchor
section -- module Hilbert16.Interior.ClockBin
noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base
variable {α ι : Type} {U : Generic α} (C : Clock U)
public structure Bin where
  base : α → ℝ
  positive : ∀ᶠ z in U.base, 0 < base z.1
  approx : Tendsto (fun z => C.τ z/base z.1) U.line (𝓝 1)
  clock : Clock U
  equation : clock.center = C.atBaseline base
  nearer : clock.nearer C.center
theorem Clock.bin {T : Term α} (hw : T.weight ≠ 0) {l : ℂ} (hl : l ≠ 0)
    (h : Tendsto (C.value T) U.line (𝓝 l)) : Nonempty (Bin C) := by
  obtain ⟨a,ha,he⟩ := C.baseline hw hl h
  obtain ⟨D,hD,hn⟩ := C.anchor ha he
  exact ⟨⟨a,ha,he,D,hD,hn⟩⟩
namespace Bin
variable {C} (b : Bin C)
public def variableAt : Term α :=
  ⟨fun p _ => ↑(sign C.direction * sign b.clock.direction / b.base p),1⟩
public def freeze (T : Term α) : Term α :=
  ⟨fun p _ => T.eval p (C.center p) (b.base p),0⟩
theorem variable_eq : ∀ᶠ z in U.base, b.clock.value b.variableAt z = ↑(C.τ z/b.base z.1-1) := by
  filter_upwards [b.positive] with z h
  have he : sign C.direction*sign b.clock.direction/b.base z.1 * b.clock.τ z = C.τ z/b.base z.1-1 := by
    simp only [Clock.τ,side_mul,b.equation,Clock.atBaseline]
    field_simp
    cases C.direction <;> cases b.clock.direction <;> simp [sign] <;> ring
  simp only [Clock.value,variableAt,Term.eval,Rat.cast_one,Real.rpow_one,← Complex.ofReal_mul,he]
theorem variable_limit : Tendsto (b.clock.value b.variableAt) U.line (𝓝 0) := by
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (b.approx.sub_const 1)
  simp only [sub_self,Complex.ofReal_zero] at h
  exact h.congr' ((b.variable_eq.filter_mono U.line_le).mono fun _ h => h.symm)
public def factor (q : ℚ) (z : ℂ) := (↑((1+z.re)^(q:ℝ)):ℂ)
@[simp] theorem factor_zero (q : ℚ) : factor q 0 = 1 := by simp [factor]
theorem analytic_factor (q : ℚ) : AnalyticAt ℝ (factor q) 0 := by
  have h : AnalyticAt ℝ (fun z : ℂ => 1+z.re) 0 := analyticAt_const.add (Complex.reCLM.analyticAt _)
  exact (Complex.ofRealCLM.analyticAt _).comp ((Euler.analytic_power _ zero_lt_one).comp_of_eq h (by simp))
theorem recover (T : Term α) :
    ∀ᶠ z in U.base, C.value T z = b.clock.value (b.freeze T) z * factor T.weight (b.clock.value b.variableAt z) := by
  filter_upwards [b.positive,b.variable_eq,C.positive] with z hb he ht
  have h : 0 < C.τ z := ht
  rw [he]
  simp only [Clock.value,freeze,Term.eval,Rat.cast_zero,Real.rpow_zero,Complex.ofReal_one,mul_one,factor,
    Complex.ofReal_re,add_sub_cancel,mul_assoc,← Complex.ofReal_mul,← Real.mul_rpow hb.le (div_nonneg h.le hb.le),
    mul_div_cancel₀ _ hb.ne']
theorem freeze_limit {T : Term α} {l : ℂ} (h : Tendsto (C.value T) U.line (𝓝 l)) :
    Tendsto (b.clock.value (b.freeze T)) U.line (𝓝 l) := by
  have he := (analytic_factor T.weight).continuousAt.tendsto.comp b.variable_limit
  rw [factor_zero] at he
  have hd := h.div he one_ne_zero
  rw [div_one] at hd
  refine hd.congr' ?_
  filter_upwards [(b.recover T).filter_mono U.line_le,he.eventually_ne one_ne_zero] with z hh hn
  exact (div_eq_iff hn).mpr hh
end Bin
end Hilbert16.Interior.Scene
end
end -- module Hilbert16.Interior.ClockBin
end
namespace H16_SM
open scoped Classical Topology
public def m20 : Prop := type_of% @Hilbert16.Interior.Scene.Bin.freeze_limit
end H16_SM
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := H16CutA → H16_SM.m20
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → H16_SM.m5 → H16_SM.m6 → H16_SM.m7 → H16_SM.m8 → H16_SM.m9 → H16_SM.m10 → H16_SM.m11 → H16_SM.m12 → H16_SM.m13 → H16_SM.m14 → H16_SM.m15 → H16_SM.m16 → H16_SM.m17 → H16_SM.m18 → H16_SM.m19 → H16_SM.m20 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 (h1 hc)
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
