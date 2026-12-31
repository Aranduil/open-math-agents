import OMAStatements.S_mo_428734
import Mathlib

-- Problem: mo-428734
-- Upstream: https://mathoverflow.net/questions/428734
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

section
open OMA.S_mo_428734 Filter Topology
namespace OMA.Aux_mo_428734

variable {T A Q B : Type} [LinearOrder T] [TopologicalSpace T] [OrderTopology T] [NoMinOrder T]
  [NoMaxOrder T] [DenselyOrdered T] {x t : T} {f g : T → A} {a b : A} {q : Q}
  {d : Q → A → A → A → Q → Q → Prop}

lemma lg : SameStrictLeftGerm f g x ↔ f =ᶠ[𝓝[<] x] g := by
  simp [SameStrictLeftGerm,EventuallyEq,(nhdsLT_basis x).eventually_iff]

lemma rg : SameStrictRightGerm f g x ↔ f =ᶠ[𝓝[>] x] g := by
  simp [SameStrictRightGerm,EventuallyEq,(nhdsGT_basis x).eventually_iff]

lemma leftEq (h : HasLeftGerm f x a) (k : HasLeftGerm f x b) : a = b :=
  eventually_const.1 ((lg.1 h).symm.trans (lg.1 k))

lemma rightEq (h : HasRightGerm f x a) (k : HasRightGerm f x b) : a = b :=
  eventually_const.1 ((rg.1 h).symm.trans (rg.1 k))

lemma const (h : d q a a a q q) : IsGermRun d (fun _ : T => a) (fun _ => q) :=
  fun _ => ⟨q,q,a,a,lg.2 .rfl,rg.2 .rfl,lg.2 .rfl,rg.2 .rfl,h⟩

lemma loc {r s : T → Q} (h : IsGermRun d g s) (e : f =ᶠ[𝓝 t] g) (e' : r =ᶠ[𝓝 t] s) :
    ∃ p q a b, HasLeftGerm r t p ∧ HasRightGerm r t q ∧ HasLeftGerm f t a ∧ HasRightGerm f t b ∧
      d p a (f t) b (r t) q := by
  obtain ⟨p,q,a,b,L,R,M,N,D⟩ := h t
  have l : 𝓝[<] t ≤ 𝓝 t := nhdsWithin_le_nhds
  have u : 𝓝[>] t ≤ 𝓝 t := nhdsWithin_le_nhds
  refine ⟨p,q,a,b,lg.2 ((e'.filter_mono l).trans (lg.1 L)),rg.2 ((e'.filter_mono u).trans (rg.1 R)),
    lg.2 ((e.filter_mono l).trans (lg.1 M)),rg.2 ((e.filter_mono u).trans (rg.1 N)),?_⟩
  rwa [e.eq_of_nhds,e'.eq_of_nhds]

lemma map {P : Type} {e : P → A → A → A → P → P → Prop} {r : T → Q} (φ : Q → P)
    (h : IsGermRun d f r) (H : ∀ {p a v c q s}, d p a v c q s → e (φ p) a v c (φ q) (φ s)) :
    IsGermRun e f (φ ∘ r) := fun t =>
  let ⟨p,q,a,b,L,R,M,N,D⟩ := h t
  ⟨φ p,φ q,a,b,lg.2 ((lg.1 L).fun_comp φ),rg.2 ((rg.1 R).fun_comp φ),M,N,H D⟩

lemma reparam {f : ℝ → A} {r : ℝ → Q} (e : ℝ ≃o ℝ) (h : IsGermRun d f r) :
    IsGermRun d (f ∘ e) (r ∘ e) := by
  intro t
  obtain ⟨p,q,c,z,L,U,M,V,D⟩ := h (e t)
  have k {s u} : Set.MapsTo e s u → Tendsto e (𝓝[s] t) (𝓝[u] e t) :=
    e.continuous.continuousWithinAt.tendsto_nhdsWithin
  exact ⟨p,q,c,z,lg.2 ((lg.1 L).comp_tendsto (k fun _ => e.strictMono.imp)),
    rg.2 ((rg.1 U).comp_tendsto (k fun _ => e.strictMono.imp)),
    lg.2 ((lg.1 M).comp_tendsto (k fun _ => e.strictMono.imp)),
    rg.2 ((rg.1 V).comp_tendsto (k fun _ => e.strictMono.imp)),D⟩

lemma propagate (P : ℝ → Prop) (b : ℝ) (start : ∀ᶠ t in atBot, P t)
    (advance : ∀ x, (∀ t < x, P t) → ∀ᶠ t in 𝓝[≥] x, P t) : P b := by
  by_contra hb
  obtain ⟨m,H⟩ := eventually_atBot.1 start
  have bound : BddBelow {t | ¬ P t} := ⟨m, fun t ht => le_of_not_ge fun h => ht (H t h)⟩
  obtain ⟨u,hu,U⟩ := (nhdsGE_basis _).eventually_iff.1 (advance (sInf {t | ¬ P t})
    fun t ht => not_not.1 fun h => (csInf_le bound h).not_gt ht)
  obtain ⟨t,ht,tu⟩ := exists_lt_of_csInf_lt ⟨b,hb⟩ hu
  exact ht (U ⟨csInf_le bound ht,tu⟩)

lemma unique {step : Q → A → Q} {f : ℝ → A} {r s : ℝ → Q}
    (h : IsGermRun (dfaGermDelta step) f r) (k : IsGermRun (dfaGermDelta step) f s)
    (start : ∀ᶠ t in atBot, r t = s t) (t : ℝ) : r t = s t := by
  apply propagate _ t start
  intro y prev
  obtain ⟨p,q,c,d,L,U,M,N,D⟩ := h y
  obtain ⟨p',q',c',d',L',V,M',N',D'⟩ := k y
  have e : r =ᶠ[𝓝[<] y] s := eventually_mem_nhdsWithin.mono prev
  obtain rfl := leftEq (lg.2 (e.symm.trans (lg.1 L))) L'
  obtain rfl := leftEq M M'
  obtain rfl := rightEq N N'
  obtain ⟨eq,rfl⟩ : r y = s y ∧ q = q' := by
    unfold dfaGermDelta at D D'
    grind
  rw [← Set.Ioi_insert,nhdsWithin_insert]
  exact eventually_sup.2 ⟨eq,(rg.1 U).trans (rg.1 V).symm⟩

lemma before (a : A) (w : List A) (ts : List ℝ) (t : ℝ)
    (h : ∀ u ∈ ts, t < u) : piecewiseStep a w ts t = a := by
  cases w <;> cases ts <;> simp [piecewiseStep, h]

lemma canonical (step : Q → A → Q) (q : Q) (a : A) (w : List A) (ts : List ℝ)
    (len : ts.length = w.length) (inc : StrictlyInc ts) (sf : StutterFree a w) :
    IsGermRun (dfaGermDelta step) (piecewiseStep a w ts) (dfaStepRun step q w ts) ∧
    ∀ t : ℝ, (∀ u ∈ ts, u ≤ t) → dfaStepRun step q w ts t = dfaRun step q w := by
  induction w generalizing q a ts with
  | nil => exact ⟨const (.inl ⟨rfl,rfl,rfl,rfl⟩),fun _ _ => rfl⟩
  | cons c w ih =>
    obtain - | ⟨y,ys⟩ := ts
    · simp at len
    have tail : StrictlyInc ys := by
      cases ys
      exacts [trivial,inc.2]
    obtain ⟨run,last⟩ := ih (step q c) c ys (by simpa using len) tail sf.2
    refine ⟨fun t => ?_,fun t ht => ?_⟩
    · rcases lt_trichotomy t y with lt | rfl | gt
      · have k := eventually_lt_nhds lt
        exact loc (const (.inl ⟨rfl,rfl,rfl,rfl⟩)) (k.mono fun _ h => if_pos h) (k.mono fun _ h => if_pos h)
      · have k : ∀ᶠ s in 𝓝 t, ∀ (B : Type) (b : B) v, piecewiseStep b v ys s = b := by
          cases ys with
          | nil => exact .of_forall fun s B b v => by cases v <;> rfl
          | cons z zs =>
            exact (eventually_lt_nhds inc.1).mono fun s hs B b v => by
              cases v <;> simp [piecewiseStep,hs]
        have E (B : Type) (b d : B) (v) : piecewiseStep b (d::v) (t::ys) t = d :=
          (if_neg (lt_irrefl t)).trans (k.self_of_nhds ..)
        have F (B : Type) (b d : B) (v) : piecewiseStep b (d::v) (t::ys) =ᶠ[𝓝[>] t] fun _ => d :=
          (k.filter_mono nhdsWithin_le_nhds).mp (eventually_mem_nhdsWithin.mono
            fun s (h : t < s) e => (if_neg h.not_gt).trans (e ..))
        have G (B : Type) (b d : B) (v) : piecewiseStep b (d::v) (t::ys) =ᶠ[𝓝[<] t] fun _ => b :=
          eventually_mem_nhdsWithin.mono fun _ h => if_pos h
        exact ⟨q,step q c,a,c,lg.2 (G ..),rg.2 (F ..),lg.2 (G ..),rg.2 (F ..),
          .inr ⟨E ..,sf.1,E ..,(E ..).symm⟩⟩
      · have k := eventually_gt_nhds gt
        exact loc run (k.mono fun _ h => if_neg h.not_gt) (k.mono fun _ h => if_neg h.not_gt)
    · rw [List.forall_mem_cons] at ht
      exact (if_neg ht.1.not_gt).trans (last t ht.2)

end OMA.Aux_mo_428734

open OMA.Aux_mo_428734

theorem OMA.solution : type_of% @OMA.S_mo_428734.main := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro S x
    have sg {f g : ℝ → S} : SameRightGerm f g x ↔ f =ᶠ[𝓝[≥] x] g := by
      simp [SameRightGerm,EventuallyEq,(nhdsGE_basis x).eventually_iff]
    simp only [sg,lg]
    exact ⟨fun _ => .rfl,fun _ _ => .symm,fun _ _ _ => .trans,fun _ => .rfl,fun _ _ => .symm,
      fun _ _ _ => .trans,fun _ _ _ => leftEq,fun _ _ _ => rightEq⟩
  · intro A Q d i r φ h bij
    obtain ⟨e,rfl⟩ : ∃ e : ℝ ≃o ℝ,⇑e = φ :=
      ⟨StrictMono.orderIsoOfSurjective φ (fun _ _ => h _ _) bij.2,rfl⟩
    exact ⟨reparam e,fun H => by simpa [Function.comp_def] using reparam e.symm H⟩
  · intro A P Q d e i r s
    refine ⟨⟨fun H => ⟨map Prod.fst H And.left,map Prod.snd H And.right⟩,?_⟩,
      (map Sum.inl · id),(map Sum.inr · id)⟩
    rintro ⟨H,K⟩ t
    obtain ⟨p,q,a,b,L,R,M,N,D⟩ := H t
    obtain ⟨p',q',a',b',L',R',M',N',D'⟩ := K t
    obtain rfl := leftEq M M'
    obtain rfl := rightEq N N'
    exact ⟨(p,p'),(q,q'),a,b,lg.2 ((lg.1 L).prodMk (lg.1 L')),rg.2 ((rg.1 R).prodMk (rg.1 R')),
      M,N,D,D'⟩
  · intro Q r a b h H x ax xb
    let : TopologicalSpace Q := ⊥
    have : DiscreteTopology Q := ⟨rfl⟩
    refine isPreconnected_Icc.constant (fun y hy =>
      (continuousAt_iff_punctured_nhds.2 ?_).continuousWithinAt) ⟨ax,xb⟩ ⟨le_rfl,h⟩
    rw [nhds_discrete,tendsto_pure,← nhdsLT_sup_nhdsGT,eventually_sup]
    exact (H y hy.1 hy.2).imp lg.1 rg.1
  · intro A Q step q base w ts len inc sf
    obtain ⟨H,K⟩ := canonical step q base w ts len inc sf
    refine ⟨H,fun t ht => before q _ ts t ht,K,fun s hs ⟨m,M⟩ => unique hs H ?_⟩
    filter_upwards [eventually_lt_atBot m,
      ts.finite_toSet.eventually_all.2 fun u _ => eventually_lt_atBot u] with t h k
    exact (M t h).trans (before q _ ts t k).symm
  · have c : IsClopen {t : ℚ | √2 < t} := by
      refine ⟨?_,isOpen_lt continuous_const Rat.continuous_coe_real⟩
      simp only [← (irrational_sqrt_two.ne_rat _).le_iff_lt]
      exact isClosed_le continuous_const Rat.continuous_coe_real
    have k := ((IsLocallyConstant.iff_continuous _).2
      ((continuous_boolIndicator_iff_isClopen _).2 c)).eventually_eq
    refine ⟨fun _ => false,_,const ⟨rfl,rfl⟩,fun t => loc (const ⟨rfl,rfl⟩) .rfl (k t),
      fun q hq => ⟨rfl,?_⟩,?_⟩
    · exact (Set.notMem_iff_boolIndicator _ _).1
        (not_lt.2 ((Rat.cast_nonpos.2 hq).trans (Real.sqrt_nonneg _)))
    · have : √2 < (2:ℚ) := by norm_num [Real.sqrt_lt']
      exact (Set.mem_iff_boolIndicator _ _).1 this ▸ Bool.false_ne_true

end
