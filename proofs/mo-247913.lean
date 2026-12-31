import OMAStatements.S_mo_247913

/-!
MathOverflow 247913, https://mathoverflow.net/questions/247913.
There were no answers or comments. For necessity, pull back a curve
evaluated at the product of two real parameters. Both axes lift with
constant first projection. Differentiate across one lifted axis along
the tangent of the other, in a chart of the pullback.
-/
open OMA.S_mo_247913 Filter Function
open scoped Topology ContDiff
noncomputable section
namespace BaseChange

variable {M N Z : Obj} {f : M → N} {g : Z → N}

lemma coord {S : Space} {x : S} (A : Chart S x) {D : Vec} {p : D → S} {a : D}
    (hp : S.plot D p a) (he : p a = x) : ContDiffAt ℝ ∞ (A.c ∘ p) a :=
  A.forward.self_of_nhds D p a he hp

lemma recover {S : Space} {x : S} (A : Chart S x) {D : Vec} {p : D → S} {a : D}
    (hp : ContinuousAt p a) (he : p a = x)
    (hd : ContDiffAt ℝ ∞ (A.c ∘ p) a) : S.plot D p a := by
  have hi : S.plot A.E A.i ((A.c ∘ p) a) := by
    rw [comp_apply, he]
    exact A.back.self_of_nhds
  apply S.localEq (S.chain hi hd)
  have ht := hp.tendsto
  rw [he] at ht
  exact (ht.eventually A.left).mono fun _ h => h.symm

lemma smooth_iff (M N : Obj) (f : M → N) : Smooth M N f ↔ Continuous f ∧
    ∀ (x : M) (A : Chart M.s x) (B : Chart N.s (f x)),
      ContDiffAt ℝ ∞ (B.c ∘ f ∘ A.i) (A.c x) := by
  constructor
  · intro h
    constructor
    · apply continuous_iff_continuousAt.mpr
      intro x
      obtain ⟨A, _⟩ := M.atlas x
      exact ((N.s.cont (h A.back.self_of_nhds)).comp A.cont).congr
        (A.left.mono fun _ e => congrArg f e)
    · intro x A B
      exact coord B (h A.back.self_of_nhds) (congrArg f A.left.self_of_nhds)
  · rintro ⟨hc, hd⟩ D p a hp
    obtain ⟨A, _⟩ := M.atlas (p a)
    obtain ⟨B, _⟩ := N.atlas (f (p a))
    apply recover B (hc.continuousAt.comp (M.s.cont hp)) rfl
    apply ((hd (p a) A B).comp a (coord A hp rfl)).congr_of_eventuallyEq
    exact ((M.s.cont hp).eventually A.left).mono fun _ e => congrArg (B.c ∘ f) e.symm

lemma chartSmooth (hf : Smooth M N f) {x : M} (A : Chart M.s x)
    {y : N} (B : Chart N.s y) (e : f x = y) :
    ∀ᶠ t in 𝓝 (A.c x), ContDiffAt ℝ ∞ (B.c ∘ f ∘ A.i) t := by
  have h := N.s.cont (hf A.back.self_of_nhds)
  have eq : (f ∘ A.i) (A.c x) = y := (congrArg f A.left.self_of_nhds).trans e
  have ht := h.tendsto
  rw [eq] at ht
  filter_upwards [A.back, ht.eventually B.forward] with t ht hu
  exact hu _ _ _ rfl (hf ht)

lemma inverseNear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {h : E → F} {a : E} {L : E ≃L[ℝ] F}
    (hd : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ h x) (hl : HasFDerivAt h (L : E →L[ℝ] F) a) :
    ∃ r : F → E, (∀ᶠ y in 𝓝 (h a), ContDiffAt ℝ ∞ r y) ∧
      (∀ᶠ x in 𝓝 a, r (h x) = x) ∧ (∀ᶠ y in 𝓝 (h a), h (r y) = y) := by
  let := FiniteDimensional.complete ℝ E
  have hs := hd.self_of_nhds.hasStrictFDerivAt' hl (by simp)
  let U := hs.toOpenPartialHomeomorph h
  have ha : a ∈ U.source := hs.mem_toOpenPartialHomeomorph_source
  have hb : h a ∈ U.target := U.map_source ha
  refine ⟨U.symm, ?_, U.open_source.eventually_mem ha |>.mono (fun _ h => U.left_inv h),
    U.open_target.eventually_mem hb |>.mono (fun _ h => U.right_inv h)⟩
  have hc : Tendsto U.symm (𝓝 (h a)) (𝓝 a) := by
    have := (U.continuousAt_symm hb).tendsto
    rwa [show U.symm (h a) = a from U.left_inv ha] at this
  have hr := hd.self_of_nhds.continuousAt_fderiv (by simp)
  have hv := L.nhds
  rw [← hl.fderiv] at hv
  filter_upwards [U.open_target.eventually_mem hb, hc.eventually hd,
    hc.eventually (hr.preimage_mem_nhds hv)] with y hy hdy hvy
  obtain ⟨l, he⟩ := hvy
  apply U.contDiffAt_symm hy (f₀' := l) _ hdy
  rw [he]
  exact (hdy.differentiableAt (by simp)).hasFDerivAt

structure Split (M N : Obj) (f : M → N) (x : M) (B : Chart N.s (f x)) where
  K : Vec
  dim : N.dim + Module.finrank ℝ K = M.dim
  d : M → K
  r : B.E × K → M
  cont : ContinuousAt d x
  forward : ∀ᶠ y in 𝓝 x, ∀ (D : Vec) (p : D → M) (a : D),
    p a = y → M.s.plot D p a → ContDiffAt ℝ ∞ (d ∘ p) a
  back : ∀ᶠ t in 𝓝 (B.c (f x), d x), M.s.plot {V := B.E × K} r t
  left : ∀ᶠ y in 𝓝 x, r (B.c (f y), d y) = y
  right : ∀ᶠ t in 𝓝 (B.c (f x), d x), (B.c (f (r t)), d (r t)) = t

lemma normal (hf : Submersion M N f) (x : M) (B : Chart N.s (f x))
    (hb : Module.finrank ℝ B.E = N.dim) : Nonempty (Split M N f x B) := by
  obtain ⟨A, ha⟩ := M.atlas x
  let F := B.c ∘ f ∘ A.i
  let L := fderiv ℝ F (A.c x)
  let K := LinearMap.ker L.toLinearMap
  obtain ⟨Q, hQ⟩ := K.exists_isCompl
  let d := (K.projectionOnto Q hQ).toContinuousLinearMap
  let T := L.prod d
  have hr : LinearMap.range L.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (hf.2 x A B)
  have hd : Module.finrank ℝ B.E + Module.finrank ℝ K = Module.finrank ℝ A.E := by
    have he := L.toLinearMap.finrank_range_add_finrank_ker
    rw [hr, finrank_top] at he
    exact he
  have hinj : Injective T.toLinearMap := by
    intro u v e
    have hu : u - v ∈ K := by
      change L (u - v) = 0
      rw [map_sub, sub_eq_zero]
      exact congrArg Prod.fst e
    have hv : d (u - v) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Prod.snd e
    have hz : d (u - v) = (⟨u - v, hu⟩ : K) :=
      Submodule.projectionOnto_apply_left hQ (⟨u - v, hu⟩ : K)
    exact sub_eq_zero.mp (congrArg Subtype.val (hz.symm.trans hv))
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ A.E = Module.finrank ℝ (B.E × K) by
      rw [Module.finrank_prod, hd])).mp hinj
  let e := (LinearEquiv.ofBijective T.toLinearMap ⟨hinj, hsur⟩).toContinuousLinearEquiv
  let H := fun t => (F t, d t)
  have hs : ∀ᶠ t in 𝓝 (A.c x), ContDiffAt ℝ ∞ F t := chartSmooth hf.1 A B rfl
  have hH : ∀ᶠ t in 𝓝 (A.c x), ContDiffAt ℝ ∞ H t :=
    hs.mono fun _ h => h.prodMk d.contDiff.contDiffAt
  have he : HasFDerivAt H (e : A.E →L[ℝ] B.E × K) (A.c x) :=
    (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.prodMk d.hasFDerivAt
  obtain ⟨r, hrd, hrl, hrr⟩ := inverseNear hH he
  have hc : H (A.c x) = (B.c (f x), d (A.c x)) :=
    Prod.ext (congrArg (B.c ∘ f) A.left.self_of_nhds) rfl
  have ht := hrd.self_of_nhds.continuousAt.tendsto
  rw [hrl.self_of_nhds] at ht
  refine ⟨⟨{V := K}, ?_, d ∘ A.c, A.i ∘ r, d.continuous.continuousAt.comp A.cont,
    ?_, ?_, ?_, ?_⟩⟩
  · exact hb ▸ ha ▸ hd
  · filter_upwards [A.forward] with y hy
    intro D p a e hp
    exact d.contDiff.contDiffAt.comp a (hy D p a e hp)
  · change ∀ᶠ t in 𝓝 (B.c (f x), d (A.c x)), _
    rw [← hc]
    filter_upwards [hrd, ht.eventually A.back] with t h1 h2
    exact M.s.chain h2 h1
  · filter_upwards [A.left, A.cont.eventually hrl] with y hy h
    change A.i (r (B.c (f y), d (A.c y))) = y
    change r (B.c (f (A.i (A.c y))), d (A.c y)) = A.c y at h
    rw [hy] at h
    rw [h, hy]
  · change ∀ᶠ t in 𝓝 (B.c (f x), d (A.c x)), _
    rw [← hc]
    filter_upwards [hrr, ht.eventually A.right] with t ht he
    change (B.c (f (A.i (r t))), d (A.c (A.i (r t)))) = t
    rw [he]
    exact ht


def Lifts (M N : Obj) (f : M → N) : Prop :=
  ∀ (x : M) (D : Vec) (p : D → N) (a : D), N.s.plot D p a → p a = f x →
    ∃ q : D → M, M.s.plot D q a ∧ q a = x ∧ f ∘ q =ᶠ[𝓝 a] p

lemma Split.equal {x : M} {B : Chart N.s (f x)} (S : Split M N f x B)
    (hf : Smooth M N f) :
    ∀ᶠ t in 𝓝 (B.c (f x), S.d x), f (S.r t) = B.i t.1 := by
  have ht := (N.s.cont (hf S.back.self_of_nhds)).tendsto
  simp only [comp_apply, S.left.self_of_nhds] at ht
  filter_upwards [ht.eventually B.left, S.right] with t h e
  exact h.symm.trans (congrArg B.i (congrArg Prod.fst e))

lemma lifts_iff (hf : Smooth M N f) : Lifts M N f ↔ Submersion M N f := by
  constructor
  · intro h
    refine ⟨hf, ?_⟩
    intro x A B
    obtain ⟨q, hq, eq, he⟩ := h x _ _ _ B.back.self_of_nhds B.left.self_of_nhds
    have hd := (coord A hq eq).differentiableAt (by simp)
    have hc := ((smooth_iff M N f).mp hf).2 x A B
    have e : (A.c ∘ q) (B.c (f x)) = A.c x := congrArg A.c eq
    have ha : ContDiffAt ℝ ∞ (B.c ∘ f ∘ A.i) ((A.c ∘ q) (B.c (f x))) := e.symm ▸ hc
    have ht := (M.s.cont hq).tendsto
    rw [eq] at ht
    have hy : (B.c ∘ f ∘ A.i) ∘ (A.c ∘ q) =ᶠ[𝓝 (B.c (f x))] id := by
      filter_upwards [ht.eventually A.left, he, B.right] with t h1 h2 h3
      exact (congrArg (B.c ∘ f) h1).trans ((congrArg B.c h2).trans h3)
    have hh := ((ha.differentiableAt (by simp)).hasFDerivAt.comp _
      hd.hasFDerivAt).congr_of_eventuallyEq hy.symm
    have hu := hh.unique (hasFDerivAt_id _)
    rw [e] at hu
    intro v
    exact ⟨_, DFunLike.congr_fun hu v⟩
  · intro h x D p a hp e
    obtain ⟨B, hb⟩ := N.atlas (f x)
    obtain ⟨S⟩ := normal h x B hb
    let w := fun t => (B.c (p t), S.d x)
    have hw : ContDiffAt ℝ ∞ w a := (coord B hp e).prodMk contDiffAt_const
    have he : w a = (B.c (f x), S.d x) := Prod.ext (congrArg B.c e) rfl
    have ht := hw.continuousAt.tendsto
    rw [he] at ht
    have hu := (N.s.cont hp).tendsto
    rw [e] at hu
    refine ⟨S.r ∘ w, M.s.chain (D := {V := B.E × S.K}) (p := S.r) (q := w) ?_ hw, (congrArg S.r he).trans S.left.self_of_nhds, ?_⟩
    · rw [he]
      exact S.back.self_of_nhds
    · filter_upwards [ht.eventually (S.equal hf), hu.eventually B.left] with t h1 h2
      exact h1.trans h2


abbrev Fiber (M N Z : Obj) (f : M → N) (g : Z → N) :=
  ↥{w : M × Z | f w.1 = g w.2}


def fiberSpace (M N Z : Obj) (f : M → N) (g : Z → N) : Space where
  X := Fiber M N Z f g
  plot D p a := M.s.plot D (fun t => (p t).1.1) a ∧ Z.s.plot D (fun t => (p t).1.2) a
  cont := by
    intro D p a hp
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      ((M.s.cont hp.1).prodMk (Z.s.cont hp.2))
  const D a x := ⟨M.s.const D a _, Z.s.const D a _⟩
  localEq := by
    intro D p q a h e
    exact ⟨M.s.localEq h.1 (e.mono fun _ h => congrArg (fun t => t.val.1) h),
      Z.s.localEq h.2 (e.mono fun _ h => congrArg (fun t => t.val.2) h)⟩
  chain := by
    intro D E p q a h k
    exact ⟨M.s.chain h.1 k, Z.s.chain h.2 k⟩

lemma joinFiber {D : Vec} (w : Fiber M N Z f g) (u : D → M) (v : D → Z) (a : D)
    (h : ∀ᶠ t in 𝓝 a, f (u t) = g (v t)) :
    ∃ p : D → Fiber M N Z f g, ∀ᶠ t in 𝓝 a, (p t).val = (u t, v t) := by
  classical
  refine ⟨fun t => if e : f (u t) = g (v t) then ⟨(u t, v t), e⟩ else w, ?_⟩
  filter_upwards [h] with t ht
  simp only [dif_pos ht]

lemma fiberAtlas (hf : Submersion M N f) (hg : Smooth Z N g) (w : Fiber M N Z f g) :
    ∃ C : Chart (fiberSpace M N Z f g) w,
      Module.finrank ℝ C.E = Z.dim + (M.dim - N.dim) := by
  let x := w.val.1
  let z := w.val.2
  obtain ⟨A, ha⟩ := Z.atlas z
  obtain ⟨B, hb⟩ := N.atlas (f x)
  obtain ⟨S⟩ := normal hf x B hb
  let D : Vec := {V := A.E × S.K}
  let c := fun y : Fiber M N Z f g => (A.c y.val.2, S.d y.val.1)
  let v := fun t : D => A.i t.1
  let b := fun t : D => (B.c (g (v t)), t.2)
  let u := S.r ∘ b
  have ev : v (c w) = z := A.left.self_of_nhds
  have eg : g (v (c w)) = f x := (congrArg g ev).trans w.property.symm
  have eb : b (c w) = (B.c (f x), S.d x) := Prod.ext (congrArg B.c eg) rfl
  have hv : ∀ᶠ t in 𝓝 (c w), Z.s.plot D v t := by
    have ht : Tendsto (@Prod.fst A.E S.K) (𝓝 (c w)) (𝓝 (A.c z)) := continuousAt_fst
    filter_upwards [ht.eventually A.back] with t h
    exact Z.s.chain h contDiffAt_fst
  have ht := (N.s.cont (hg hv.self_of_nhds)).tendsto
  change Tendsto (g ∘ v) (𝓝 (c w)) (𝓝 (g (v (c w)))) at ht
  rw [eg] at ht
  have hd : ∀ᶠ t in 𝓝 (c w), ContDiffAt ℝ ∞ b t := by
    filter_upwards [hv, ht.eventually B.forward] with t h h'
    exact (h' _ _ _ rfl (hg h)).prodMk contDiffAt_snd
  have ht' := hd.self_of_nhds.continuousAt.tendsto
  rw [eb] at ht'
  have hu : ∀ᶠ t in 𝓝 (c w), M.s.plot D u t := by
    filter_upwards [hd, ht'.eventually S.back] with t h h'
    exact M.s.chain h' h
  have hjoin : ∀ᶠ t in 𝓝 (c w), f (u t) = g (v t) := by
    filter_upwards [ht'.eventually (S.equal hf.1), ht.eventually B.left] with t h h'
    exact h.trans h'
  obtain ⟨p, hp⟩ := joinFiber (D := D) w u v (c w) hjoin
  have h1 : ContinuousAt (fun y : Fiber M N Z f g => y.val.1) w :=
    continuousAt_subtype_val.fst
  have h2 : ContinuousAt (fun y : Fiber M N Z f g => y.val.2) w :=
    continuousAt_subtype_val.snd
  have hc : ContinuousAt c w := (A.cont.comp h2).prodMk (S.cont.comp h1)
  refine ⟨⟨D, c, p, hc, ?_, ?_, ?_, ?_⟩, ?_⟩
  · filter_upwards [hc.eventually hp, h1.eventually S.left, h2.eventually A.left]
      with y h hy hz
    apply Subtype.ext
    rw [h]
    change (S.r (B.c (g (A.i (A.c y.val.2))), S.d y.val.1), A.i (A.c y.val.2)) = _
    rw [hz, ← y.property, hy]
  · have hs : Tendsto (@Prod.fst A.E S.K) (𝓝 (c w)) (𝓝 (A.c z)) := continuousAt_fst
    filter_upwards [hp, ht'.eventually S.right, hs.eventually A.right] with t h h' h''
    change (A.c (p t).val.2, S.d (p t).val.1) = t
    rw [h]
    have hh : S.d (S.r (b t)) = (b t).2 := congrArg Prod.snd h'
    exact Prod.ext h'' hh
  · filter_upwards [h1.eventually S.forward, h2.eventually A.forward] with y hy hz
    intro L q a e hq
    subst y
    exact (hz _ _ _ rfl hq.2).prodMk (hy _ _ _ rfl hq.1)
  · filter_upwards [hp.eventually_nhds, hu, hv] with t h h' h''
    exact ⟨M.s.localEq h' (h.mono fun _ e => congrArg Prod.fst e),
      Z.s.localEq h'' (h.mono fun _ e => congrArg Prod.snd e)⟩
  · change Module.finrank ℝ (A.E × S.K) = _
    rw [Module.finrank_prod, ha, ← S.dim, Nat.add_sub_cancel_left]


lemma baseChange (hf : SS M N f) (hg : Smooth Z N g) :
    ∃ (P : Obj) (u : P → M) (v : P → Z), PB M N Z P f g u v ∧ SS P Z v := by
  let P : Obj := ⟨fiberSpace M N Z f g, _, fiberAtlas hf.2 hg⟩
  let u := fun w : Fiber M N Z f g => w.val.1
  let v := fun w : Fiber M N Z f g => w.val.2
  have hu : Smooth P M u := fun _ _ _ h => h.1
  have hv : Smooth P Z v := fun _ _ _ h => h.2
  refine ⟨P, u, v, ⟨hf.2.1, hg, hu, hv, funext (fun w => w.property), ?_⟩,
    ?_, (lifts_iff hv).mp ?_⟩
  · intro W a b ha hb e
    refine ⟨fun t => ⟨(a t, b t), congrFun e t⟩,
      ⟨fun _ _ _ h => ⟨ha h, hb h⟩, rfl, rfl⟩, ?_⟩
    rintro l ⟨_, e1, e2⟩
    exact funext fun t => Subtype.ext (Prod.ext (congrFun e1 t) (congrFun e2 t))
  · intro z
    obtain ⟨x, e⟩ := hf.1 (g z)
    exact ⟨⟨(x, z), e⟩, rfl⟩
  · intro w D p a hp e
    obtain ⟨q, hq, eq, h⟩ := (lifts_iff hf.2.1).mpr hf.2 (u w) D _ a (hg hp)
      ((congrArg g e).trans w.property.symm)
    obtain ⟨l, hl⟩ := joinFiber (D := D) w q p a h
    refine ⟨l, ⟨M.s.localEq hq (hl.mono fun _ h => congrArg Prod.fst h),
      Z.s.localEq hp (hl.mono fun _ h => congrArg Prod.snd h)⟩, ?_,
      hl.mono fun _ h => congrArg Prod.snd h⟩
    exact Subtype.ext (hl.self_of_nhds.trans (Prod.ext eq e))

lemma constant (M N : Obj) (x : N) : Smooth M N (fun _ => x) :=
  fun D _ a _ => N.s.const D a x

lemma regular (hf : SS M N f) : Regular M N f := by
  obtain ⟨P, a, b, ⟨_, _, ha, hb, e, h⟩, _⟩ := baseChange hf hf.2.1
  refine ⟨hf.2.1, P, a, b, ha, hb, e, ?_⟩
  intro W u hu he
  choose s hs using hf.1
  have eq : (u ∘ s) ∘ f = u := by
    funext x
    obtain ⟨l, ⟨_, hl, hl'⟩, _⟩ := h M _ _ (constant M M (s (f x))) (constant M M x)
      (funext fun _ => hs (f x))
    exact (congrArg u (congrFun hl x).symm).trans
      ((congrFun he (l x)).trans (congrArg u (congrFun hl' x)))
  refine ⟨u ∘ s, ⟨?_, eq⟩, ?_⟩
  · intro D p t hp
    obtain ⟨q, hq, _, hq'⟩ := (lifts_iff hf.2.1).mpr hf.2 (s (p t)) D p t hp (hs _).symm
    apply W.s.localEq (hu hq)
    filter_upwards [hq'] with z hz
    exact (congrArg (u ∘ s) hz.symm).trans (congrFun eq (q z))
  · rintro k ⟨_, hk⟩
    funext y
    exact (congrArg k (hs y).symm).trans (congrFun hk (s y))


/-- Differentiate a product test along a lifted axis. The base derivative
is constant there. The transverse derivative of the second coordinate
is nonzero near the crossing because the other axis lifts too. -/
lemma crossTest {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : E → F) (u : H → E) (r s : H → ℝ) (a b : ℝ → H) (x : E) (y v : F)
    (hl : ContDiffAt ℝ ∞ L x) (ha : ContinuousAt a 0) (hb : ContDiffAt ℝ ∞ b 0)
    (e : b 0 = a 0) (hu : ContDiffAt ℝ ∞ u (a 0)) (hr : ContDiffAt ℝ ∞ r (a 0))
    (hs : ContDiffAt ℝ ∞ s (a 0)) (hx : ∀ᶠ t in 𝓝 0, u (a t) = x)
    (h1 : ∀ᶠ t in 𝓝 0, r (a t) = t) (h2 : ∀ᶠ t in 𝓝 0, s (a t) = 0)
    (h3 : s ∘ b =ᶠ[𝓝 0] id)
    (he : L ∘ u =ᶠ[𝓝 (a 0)] fun z => y + (r z * s z) • v) :
    ∃ w, fderiv ℝ L x w = v := by
  have hs' : ContDiffAt ℝ ∞ s (b 0) := by rw [e]; exact hs
  have hd := ((hs'.differentiableAt (by simp)).hasFDerivAt.comp _
    (hb.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq h3.symm
  have heq := hd.unique (hasFDerivAt_id _)
  rw [e] at heq
  let w := fderiv ℝ b 0 1
  have hw : fderiv ℝ s (a 0) w = 1 := DFunLike.congr_fun heq 1
  have hc : ContinuousAt (fun z => fderiv ℝ s z w) (a 0) :=
    (hs.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hn := hc.eventually_ne (show fderiv ℝ s (a 0) w ≠ 0 by rw [hw]; exact one_ne_zero)
  have all : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → ∃ z, fderiv ℝ L x z = v := by
    filter_upwards [hx, h1, h2, ha.eventually hn, ha.eventually he.eventually_nhds,
      ha.eventually ((hu.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)),
      ha.eventually ((hr.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)),
      ha.eventually ((hs.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))]
        with t hxt hrt hst hn' ht hut hrt' hst' hne
    have hlt : ContDiffAt ℝ ∞ L (u (a t)) := by rw [hxt]; exact hl
    have lhs := (hlt.differentiableAt (by simp)).hasFDerivAt.comp _
      (hut.differentiableAt (by simp)).hasFDerivAt
    have rhs := (hasFDerivAt_const (𝕜 := ℝ) y (a t)).add
      (((hrt'.differentiableAt (by simp)).hasFDerivAt.mul
        (hst'.differentiableAt (by simp)).hasFDerivAt).smul (hasFDerivAt_const (𝕜 := ℝ) v (a t)))
    have h := DFunLike.congr_fun ((lhs.congr_of_eventuallyEq
      (show (fun z => y + (r z * s z) • v) =ᶠ[𝓝 (a t)] L ∘ u from Filter.EventuallyEq.symm ht)).unique rhs) w
    simp [hxt, hrt, hst] at h
    refine ⟨(t * fderiv ℝ s (a t) w)⁻¹ • fderiv ℝ u (a t) w, ?_⟩
    rw [map_smul, h, inv_smul_smul₀ (mul_ne_zero hne hn')]
  obtain ⟨t, ht, ht'⟩ := ((all.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ ({0} : Set ℝ)ᶜ)).exists
  exact ht ht'


def flat (D : Vec) : Space where
  X := D
  plot _ p a := ContDiffAt ℝ ∞ p a
  cont h := h.continuousAt
  const _ _ _ := contDiffAt_const
  localEq h e := h.congr_of_eventuallyEq e
  chain h k := h.comp _ k

def euclid (D : Vec) : Obj where
  s := flat D
  dim := Module.finrank ℝ D
  atlas x := by
    refine ⟨⟨D, id, id, continuousAt_id, Eventually.of_forall fun _ => rfl,
      Eventually.of_forall fun _ => rfl, ?_, ?_⟩, rfl⟩
    · exact Eventually.of_forall fun _ _ _ _ _ h => h
    · exact Eventually.of_forall fun t => (show ContDiffAt ℝ ∞ (@id D) t from contDiffAt_id)

abbrev line : Obj := euclid {V := ℝ}
abbrev plane : Obj := euclid {V := ℝ × ℝ}

lemma onto {K} (hk : Universal K) (h : K M N f) : Surjective f := by
  intro y
  obtain ⟨⟨P, u, v, H⟩, hstable⟩ := (hk M N f h).2 line _ (constant line N y)
  have hv := hstable P u v H
  by_contra hn
  have empty : ∀ p : P, False := fun p => hn ⟨u p, congrFun H.2.2.2.2.1 p⟩
  obtain ⟨_, R, a, b, _, _, _, hr⟩ := (hk P line v hv).1
  obtain ⟨k, _, hu⟩ := hr line _ (constant P line (0 : ℝ)) rfl
  have eq (c : ℝ) : (fun _ : ℝ => c) = k :=
    hu _ ⟨constant line line c, funext fun p => (empty p).elim⟩
  exact zero_ne_one (congrFun ((eq 0).trans (eq 1).symm) (0 : ℝ))

lemma euclidMap {D E : Vec} {p : D → E} (hp : ContDiff ℝ ∞ p) :
    Smooth (euclid D) (euclid E) p :=
  fun _ _ a h => hp.contDiffAt.comp a h


lemma testMap {y : N} (B : Chart N.s y) (v : B.E) :
    ∃ g : ℝ × ℝ → N, Smooth plane N g ∧ (∀ t, g (t, 0) = y) ∧
      (∀ t, g (0, t) = y) ∧
      ∀ᶠ t in 𝓝 ((0, 0) : ℝ × ℝ), B.c (g t) = B.c y + (t.1 * t.2) • v := by
  let l : ℝ → B.E := fun t => B.c y + t • v
  have hl : ContDiff ℝ ∞ l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have h0 : l 0 = B.c y := by simp [l]
  have ht := (hl.continuous.continuousAt (x := 0)).tendsto
  rw [h0] at ht
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp (ht.eventually (B.back.and B.right))
  let β : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let σ := fun t : ℝ => β t * t
  have hs : ContDiff ℝ ∞ σ := β.contDiff.mul contDiff_id
  have hm (t : ℝ) : σ t ∈ Metric.ball (0 : ℝ) δ := by
    by_cases e : δ ≤ dist t 0
    · simp [σ, β.zero_of_le_dist (show β.rOut ≤ dist t 0 from e), hδ]
    · rw [Metric.mem_ball, dist_zero_right, show σ t = β t * t from rfl, norm_mul,
        Real.norm_of_nonneg (β.nonneg)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg t) β.le_one)
        (by simpa using lt_of_not_ge e)
  let m : ℝ × ℝ → ℝ := fun t => t.1 * t.2
  have hd : ContDiff ℝ ∞ m := contDiff_fst.mul contDiff_snd
  have hz : B.i (l (σ 0)) = y := by
    rw [show σ 0 = 0 by simp [σ], h0]
    exact B.left.self_of_nhds
  refine ⟨B.i ∘ l ∘ σ ∘ m, ?_, ?_, ?_, ?_⟩
  · intro D p a hp
    change D → ℝ × ℝ at p
    have hdp : ContDiffAt ℝ ∞ p a := hp
    exact N.s.chain (h (hm (m (p a)))).1
      ((hl.comp (hs.comp hd)).contDiffAt.comp a hdp)
  · intro t
    simpa [m] using hz
  · intro t
    simpa [m] using hz
  · have hmt := (hd.continuous.continuousAt (x := (0, 0))).tendsto
    rw [show m (0, 0) = 0 by simp [m]] at hmt
    filter_upwards [hmt.eventually β.eventuallyEq_one] with t he
    have e : σ (m t) = m t := by change β (m t) = 1 at he; simp [σ, he]
    exact (h (hm (m t))).2.trans (congrArg l e)


lemma axes {P : Obj} {g : plane → N} {u : P → M} {v : P → plane}
    (h : PB M N plane P f g u v) (x : M)
    (h1 : ∀ t : ℝ, g (t, 0) = f x) (h2 : ∀ t : ℝ, g (0, t) = f x) :
    ∃ a b : ℝ → P, Smooth line P a ∧ Smooth line P b ∧ b 0 = a 0 ∧
      (∀ t, u (a t) = x) ∧ (∀ t, v (a t) = (t, 0)) ∧ (∀ t, v (b t) = (0, t)) := by
  have H := h.2.2.2.2.2
  have hA : Smooth line plane (fun t : ℝ => (t, (0 : ℝ))) :=
    euclidMap (D := {V := ℝ}) (E := {V := ℝ × ℝ}) (contDiff_id.prodMk contDiff_const)
  have hB : Smooth line plane (fun t : ℝ => ((0 : ℝ), t)) :=
    euclidMap (D := {V := ℝ}) (E := {V := ℝ × ℝ}) (contDiff_const.prodMk contDiff_id)
  obtain ⟨a, ⟨ha, ua, va⟩, _⟩ := H line _ _ (constant line M x) hA (funext fun t => (h1 t).symm)
  obtain ⟨b, ⟨hb, ub, vb⟩, _⟩ := H line _ _ (constant line M x) hB (funext fun t => (h2 t).symm)
  obtain ⟨l, _, hl⟩ := H line _ _ (constant line M x) (constant line plane ((0, 0) : ℝ × ℝ))
    (funext fun _ => (h1 0).symm)
  have ea := hl _ ⟨constant line P (a (0 : ℝ)), funext fun _ => congrFun ua (0 : ℝ),
    funext fun _ => congrFun va (0 : ℝ)⟩
  have eb := hl _ ⟨constant line P (b (0 : ℝ)), funext fun _ => congrFun ub (0 : ℝ),
    funext fun _ => congrFun vb (0 : ℝ)⟩
  exact ⟨a, b, ha, hb, congrFun (eb.trans ea.symm) (0 : ℝ), congrFun ua, congrFun va, congrFun vb⟩

lemma necessary {K} (hk : Universal K) (h : K M N f) : SS M N f := by
  obtain ⟨hf, hp⟩ := hk M N f h
  refine ⟨onto hk h, hf.1, ?_⟩
  intro x A B w
  obtain ⟨g, hg, h1, h2, he⟩ := testMap B w
  obtain ⟨⟨P, u, v, H⟩, _⟩ := hp plane g hg
  obtain ⟨a, b, ha, hb, e, ua, va, vb⟩ := axes H x h1 h2
  obtain ⟨C, _⟩ := P.atlas (a 0)
  have hid : line.s.plot {V := ℝ} id 0 := show ContDiffAt ℝ ∞ (@id ℝ) 0 from contDiffAt_id
  have hda := coord C (ha hid) rfl
  have hdb := coord C (hb hid) e
  have hu := H.2.2.1
  have hv := H.2.2.2.1
  have hcu := coord A (hu C.back.self_of_nhds)
    ((congrArg u C.left.self_of_nhds).trans (ua 0))
  change P → ℝ × ℝ at v
  have hcv : ContDiffAt ℝ ∞ (v ∘ C.i) (C.c (a 0)) := hv C.back.self_of_nhds
  have hat : Tendsto a (𝓝 0) (𝓝 (a 0)) := P.s.cont (ha hid)
  have hbt : Tendsto b (𝓝 0) (𝓝 (a 0)) := by
    rw [← e]
    exact P.s.cont (hb hid)
  apply crossTest (B.c ∘ f ∘ A.i) (A.c ∘ u ∘ C.i)
    (fun z => (v (C.i z)).1) (fun z => (v (C.i z)).2)
    (C.c ∘ a) (C.c ∘ b) (A.c x) (B.c (f x)) w
    (((smooth_iff M N f).mp hf.1).2 x A B) hda.continuousAt hdb
    (congrArg C.c e) hcu hcv.fst hcv.snd
  · filter_upwards [hat.eventually C.left] with t ht
    exact congrArg A.c ((congrArg u ht).trans (ua t))
  · filter_upwards [hat.eventually C.left] with t ht
    exact congrArg Prod.fst ((congrArg v ht).trans (va t))
  · filter_upwards [hat.eventually C.left] with t ht
    exact congrArg Prod.snd ((congrArg v ht).trans (va t))
  · filter_upwards [hbt.eventually C.left] with t ht
    exact congrArg Prod.snd ((congrArg v ht).trans (vb t))
  · have ht := (M.s.cont (hu C.back.self_of_nhds)).tendsto
    simp only [comp_apply, C.left.self_of_nhds, ua] at ht
    have ht' := hcv.continuousAt.tendsto
    simp only [comp_apply, C.left.self_of_nhds, va] at ht'
    filter_upwards [ht.eventually A.left, ht'.eventually he] with t h h'
    exact (congrArg (B.c ∘ f) h).trans
      ((congrArg B.c (congrFun H.2.2.2.2.1 (C.i t))).trans h')

/-- Transfer local lifts across the comparison map to an arbitrary pullback. -/
lemma stable (hf : SS M N f) (hg : Smooth Z N g) (P : Obj) (u : P → M) (v : P → Z)
    (h : PB M N Z P f g u v) : SS P Z v := by
  obtain ⟨Q, a, b, ⟨_, _, ha, hb, e, H⟩, hs⟩ := baseChange hf hg
  obtain ⟨_, _, hu, hv, eu, U⟩ := h
  obtain ⟨i, ⟨hi, ia, ib⟩, _⟩ := U Q a b ha hb e
  obtain ⟨j, ⟨hj, ju, jv⟩, _⟩ := H P u v hu hv eu
  obtain ⟨l, _, hl⟩ := U P u v hu hv eu
  have h1 : i ∘ j = l := hl _ ⟨fun _ _ _ ht => hi (hj ht),
    funext fun p => (congrFun ia (j p)).trans (congrFun ju p),
    funext fun p => (congrFun ib (j p)).trans (congrFun jv p)⟩
  have h2 : id = l := hl _ ⟨fun _ _ _ ht => ht, rfl, rfl⟩
  refine ⟨?_, (lifts_iff hv).mp ?_⟩
  · intro z
    obtain ⟨q, hq⟩ := hs.1 z
    exact ⟨i q, (congrFun ib q).trans hq⟩
  · intro p D r t hr he
    obtain ⟨q, hq, eq, heq⟩ := (lifts_iff hb).mpr hs.2 (j p) D r t hr
      (he.trans (congrFun jv p).symm)
    exact ⟨i ∘ q, hi hq, (congrArg i eq).trans (congrFun (h1.trans h2.symm) p),
      heq.mono fun z hz => (congrFun ib (q z)).trans hz⟩

end BaseChange

open BaseChange

theorem OMA.solution : type_of% @OMA.S_mo_247913.main := by
  constructor
  · intro M N f h
    refine ⟨regular h, ?_⟩
    intro Z g hg
    obtain ⟨P, u, v, H, _⟩ := baseChange h hg
    exact ⟨⟨P, u, v, H⟩, stable h hg⟩
  · intro K hk M N f h
    exact necessary hk h

