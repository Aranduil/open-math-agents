import OMAStatements.S_mo_118224
import Mathlib

/-!
# Plane domination and simple monodromy
Source: aglearner, MathOverflow 118224 (CC BY-SA), including F. Voloch's
comment of January 6, 2013. See also Bogomolov and Tschinkel,
Unramified correspondences, introduction.
Credit: @kumagi

We isolate the geometric correspondence and the problem of killing a
representation of the fundamental group of a smooth plane curve with
finite simple target by a map from another smooth plane curve.
-/

namespace OMA.R_mo_118224_R1
open OMA.S_mo_118224 Filter Set
open scoped Manifold ContDiff Topology
universe u

/-- Nonconstant maps between compact Riemann surfaces are open,
surjective, and have finite fibers. Proved below. -/
def H1 : Prop := ∀ A B : CompactComplexCurve.{0},
  letI := A.topology
  letI := A.charts
  letI := B.topology
  letI := B.charts
  ∀ f : A.carrier → B.carrier,
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f → (∃ x y, f x ≠ f y) →
      IsOpenMap f ∧ Function.Surjective f ∧ ∀ b, (f ⁻¹' {b}).Finite

/-- Unramified correspondence with a double cover of a line. The local
inverse condition gives the analytic structure on the covering space. -/
def H2 : Prop := ∀ C : CompactComplexCurve.{0},
  ∃ E B L : CompactComplexCurve.{0},
  letI := C.topology
  letI := C.charts
  letI := E.topology
  letI := E.charts
  letI := B.topology
  letI := B.charts
  letI := L.topology
  letI := L.charts
  (∃ e : L.carrier → Projectivization ℂ (Fin 3 → ℂ),
    IsSmoothPlaneEmbedding L e ∧
    ∀ z, ∃ (v : Fin 3 → ℂ) (hv : v ≠ 0), e z = Projectivization.mk ℂ v hv ∧ v 2 = 0) ∧
  (∃ h : B.carrier → L.carrier, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h ∧
    (∃ x y, h x ≠ h y) ∧ ∀ l, (h ⁻¹' {l}).ncard ≤ 2) ∧
  (∃ p : E.carrier → B.carrier, IsCoveringMap p ∧
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω p ∧ (∃ x y, p x ≠ p y) ∧
    ∀ x, ∃ j : B.carrier → E.carrier, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω j (p x) ∧
      ∀ᶠ y in 𝓝 x, j (p y) = y) ∧
  ∃ r : E.carrier → C.carrier, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω r ∧ ∃ x y, r x ≠ r y

/-- The hyperelliptic case, including the degree-one boundary case. -/
def H3 : Prop := ∀ B L : CompactComplexCurve.{0},
  letI := B.topology
  letI := B.charts
  letI := L.topology
  letI := L.charts
  (∃ e : L.carrier → Projectivization ℂ (Fin 3 → ℂ),
    IsSmoothPlaneEmbedding L e ∧
    ∀ z, ∃ (v : Fin 3 → ℂ) (hv : v ≠ 0), e z = Projectivization.mk ℂ v hv ∧ v 2 = 0) →
  (∃ h : B.carrier → L.carrier, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h ∧
    (∃ x y, h x ≠ h y) ∧ ∀ l, (h ⁻¹' {l}).ncard ≤ 2) →
  ∃ D : CompactComplexCurve.{0},
    letI := D.topology
    letI := D.charts
    (∃ e, IsSmoothPlaneEmbedding D e) ∧
    ∃ g : D.carrier → B.carrier, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g ∧ ∃ x y, g x ≠ g y

/-- Trivialize a finite simple group representation of a plane curve
by pulling it back along a nonconstant map from a smooth plane curve. -/
def H4 : Prop := ∀ D : CompactComplexCurve.{0},
  letI := D.topology
  letI := D.charts
  (∃ e, IsSmoothPlaneEmbedding D e) → ∀ (x : D.carrier)
    (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (ρ : FundamentalGroup D.carrier x →* G),
    Function.Surjective ρ → ∃ A : CompactComplexCurve.{0},
      letI := A.topology
      letI := A.charts
      (∃ e, IsSmoothPlaneEmbedding A e) ∧
      ∃ (f : C(A.carrier, D.carrier)) (a : A.carrier) (ha : f a = x),
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f ∧ (∃ s t, f s ≠ f t) ∧
        ∀ γ, ρ (FundamentalGroup.mapOfEq f ha γ) = 1

section Analytic

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace ℂ M]
  [TopologicalSpace N] [ChartedSpace ℂ N] {f : M → N}

private lemma chart_back (x : M) :
    map (extChartAt 𝓘(ℂ, ℂ) x).symm (𝓝 (extChartAt 𝓘(ℂ, ℂ) x x)) = 𝓝 x := by
  have t := map_extChartAt_symm_nhdsWithin_range (I := 𝓘(ℂ, ℂ)) x
  rwa [ModelWithCorners.Boundaryless.range_eq_univ,nhdsWithin_univ] at t

/-- The isolated zeros theorem and open mapping theorem in charts. -/
private lemma local_alternative (x : M) (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f x) :
    (∀ᶠ y in 𝓝 x, f y = f x) ∨
    ((∀ᶠ y in 𝓝 x, y ≠ x → f y ≠ f x) ∧ 𝓝 (f x) ≤ map f (𝓝 x)) := by
  let e := extChartAt 𝓘(ℂ, ℂ) x
  let d := extChartAt 𝓘(ℂ, ℂ) (f x)
  let g : ℂ → ℂ := d ∘ f ∘ e.symm
  have ha : AnalyticAt ℂ g (e x) := by
    have t := (contMDiffAt_iff.mp hf).2
    rw [ModelWithCorners.Boundaryless.range_eq_univ,contDiffWithinAt_univ] at t
    exact t.analyticAt
  have c : g (e x) = d (f x) := by
    simp only [g,Function.comp_apply,e,extChartAt_to_inv]
  have eq : map e.symm (𝓝 (e x)) = 𝓝 x := chart_back x
  have back : d.symm ∘ g =ᶠ[𝓝 (e x)] f ∘ e.symm := by
    have t : ∀ᶠ y in 𝓝 x, f y ∈ d.source :=
      hf.continuousAt.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℂ, ℂ)) (f x))
    rw [← eq, eventually_map] at t
    exact t.mono fun z hz => d.left_inv hz
  by_cases lc : ∀ᶠ z in 𝓝 (e x), g z = g (e x)
  · left
    rw [← eq, eventually_map]
    filter_upwards [lc,back] with z hz hb
    change d.symm (g z) = f (e.symm z) at hb
    rw [← hb,hz,c]
    exact extChartAt_to_inv (I := 𝓘(ℂ, ℂ)) (f x)
  right
  constructor
  · have t := (ha.eventually_eq_or_eventually_ne (analyticAt_const (v := g (e x)))).resolve_left lc
    rw [← eq, eventually_map]
    filter_upwards [eventually_nhdsWithin_iff.mp t] with z hz
    intro ne h
    have u : z ≠ e x := fun w => ne (w.symm ▸ (show e.symm (e x) = x from
      extChartAt_to_inv (I := 𝓘(ℂ, ℂ)) x))
    exact hz u ((congrArg d h).trans c.symm)
  · have t := map_mono (m := d.symm) (ha.eventually_constant_or_nhds_le_map_nhds.resolve_left lc)
    rw [c,map_map,map_congr back,← map_map,eq] at t
    exact (chart_back (f x)).symm.le.trans t

private lemma nowhere_constant [PreconnectedSpace M] [T1Space N]
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) (nc : ∃ x y, f x ≠ f y) (x : M) :
    ¬ (∀ᶠ y in 𝓝 x, f y = f x) := by
  intro lc
  let S := interior (f ⁻¹' {f x})
  have sub : S ⊆ f ⁻¹' {f x} := interior_subset
  have mem : x ∈ S := mem_interior_iff_mem_nhds.mpr lc
  have closed : IsClosed S := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro y hy
    change y ∉ S at hy
    by_cases eq : f y = f x
    · have hn : ¬ (∀ᶠ z in 𝓝 y, f z = f y) := by
        rw [eq]
        exact fun t => hy (mem_interior_iff_mem_nhds.mpr t)
      filter_upwards [((local_alternative y (hf y)).resolve_left hn).1] with z hz
      intro m
      have h : f z = f x := sub m
      exact hz (by rintro rfl; contradiction) (h.trans eq.symm)
    · filter_upwards [(hf y).continuousAt.eventually_ne eq] with z hz
      exact fun m => hz (sub m)
  have all : S = univ := IsClopen.eq_univ ⟨closed,isOpen_interior⟩ ⟨x,mem⟩
  have val (y : M) : f y = f x := sub (show y ∈ S by rw [all];trivial)
  obtain ⟨a,b,h⟩ := nc
  exact h ((val a).trans (val b).symm)

end Analytic

theorem H1_holds : H1 := by
  intro A B
  let _ := A.topology
  let _ := A.charts
  let _ := A.connected
  let _ := A.compact
  let _ := B.topology
  let _ := B.charts
  let _ := B.connected
  let _ := B.hausdorff
  intro f hf nc
  have alt (x : A.carrier) := (local_alternative x (hf x)).resolve_left (nowhere_constant hf nc x)
  have op : IsOpenMap f := isOpenMap_iff_nhds_le.mpr fun x => (alt x).2
  refine ⟨op,?_,?_⟩
  · have c : IsClopen (range f) := ⟨(isCompact_range hf.continuous).isClosed,op.isOpen_range⟩
    exact range_eq_univ.mp (c.eq_univ (range_nonempty f))
  · intro b
    refine (isClosed_singleton.preimage hf.continuous).isCompact.finite ?_
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro y hy
    change f y = b at hy
    obtain ⟨U,hu,ho,hU⟩ := mem_nhds_iff.mp (alt y).1
    refine ⟨U,ho,?_⟩
    ext z
    constructor
    · rintro ⟨m,e⟩
      change f z = b at e
      exact mem_singleton_iff.mpr (Classical.byContradiction fun t => hu m t (e.trans hy.symm))
    · rintro rfl
      exact ⟨hU,hy⟩

private lemma map_comp_eq {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x : X} {y : Y} {z : Z} (f : C(X,Y)) (g : C(Y,Z))
    (h : f x = y) (k : g y = z) (γ : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq (g.comp f) (show (g.comp f) x = z from (congrArg g h).trans k) γ =
      FundamentalGroup.mapOfEq g k (FundamentalGroup.mapOfEq f h γ) := by
  subst y z
  simp only [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl,
    Path.Homotopic.Quotient.map_comp]

private lemma card_two (G : Type u) [Finite G] [Nontrivial G] : 2 ≤ Nat.card G := by
  have pos : 0 < Nat.card G := Nat.card_pos
  have h : Nat.card G ≠ 1 := fun e => not_subsingleton G (Nat.card_eq_one_iff_unique.mp e).1
  omega

private lemma other_point {M : Type u} [TopologicalSpace M] [ChartedSpace ℂ M]
    (x : M) : ∃ y : M, x ≠ y := by
  let e := extChartAt 𝓘(ℂ, ℂ) x
  have t : ∀ᶠ z in 𝓝[≠] e x, z ∈ e.target :=
    (show ∀ᶠ z in 𝓝 (e x), z ∈ e.target from
      extChartAt_target_mem_nhds (I := 𝓘(ℂ, ℂ)) x).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,hz,ne⟩ := (t.and self_mem_nhdsWithin).exists
  exact ⟨e.symm z,fun eq => ne ((e.right_inv hz).symm.trans (congrArg e eq.symm))⟩

private lemma proper_card {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) (ne : H ≠ ⊤) : Nat.card H < Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨x,hx⟩ : ∃ x : G, x ∉ H := by
    by_contra! h
    exact ne (top_unique (fun x _ => h x))
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (p := fun x => x ∈ H) hx

/-- It suffices to deal with epimorphisms onto finite simple groups.
For a proper normal subgroup, first annihilate the quotient, then
annihilate the resulting representation with values in the subgroup. -/
theorem kill_finite (h1 : H1) (h4 : H4) (n : ℕ) :
  ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ n →
  ∀ D : CompactComplexCurve.{0},
  letI := D.topology
  letI := D.charts
  (∃ e, IsSmoothPlaneEmbedding D e) → ∀ (x : D.carrier)
    (ρ : FundamentalGroup D.carrier x →* G),
    ∃ A : CompactComplexCurve.{0},
      letI := A.topology
      letI := A.charts
      (∃ e, IsSmoothPlaneEmbedding A e) ∧
      ∃ (f : C(A.carrier, D.carrier)) (a : A.carrier) (ha : f a = x),
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f ∧ (∃ s t, f s ≠ f t) ∧
        ∀ γ, ρ (FundamentalGroup.mapOfEq f ha γ) = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G gG fG hn D emb x ρ
    let _ := D.topology
    let _ := D.charts
    by_cases onto : Function.Surjective ρ
    case neg =>
      have lt := proper_card ρ.range (mt MonoidHom.range_eq_top.mp onto)
      obtain ⟨A,e,f,a,ha,hf,nc,k⟩ :=
        ih _ (lt.trans_le hn) ρ.range le_rfl D emb x ρ.rangeRestrict
      exact ⟨A,e,f,a,ha,hf,nc,fun γ => congrArg Subtype.val (k γ)⟩
    rcases subsingleton_or_nontrivial G with sub|nt
    · obtain ⟨y,ne⟩ := other_point x
      exact ⟨D,emb,ContinuousMap.id _,x,rfl,contMDiff_id,⟨x,y,ne⟩,fun _ => sub.elim _ _⟩
    by_cases s : IsSimpleGroup G
    · exact h4 D emb x G ρ onto
    have ex : ∃ H : Subgroup G, H.Normal ∧ H ≠ ⊥ ∧ H ≠ ⊤ := by
      by_contra! h
      exact s ((isSimpleGroup_iff G).mpr ⟨nt,fun K hk => or_iff_not_imp_left.mpr (h K hk)⟩)
    obtain ⟨H,hN,lo,hi⟩ := ex
    let _ := hN
    have ns : Nontrivial H := H.nontrivial_iff_ne_bot.mpr lo
    have lt : Nat.card (G ⧸ H) < Nat.card G := by
      rw [H.card_eq_card_quotient_mul_card_subgroup]
      have t := Nat.card_pos (α := G ⧸ H)
      nlinarith [card_two H]
    obtain ⟨B,eb,f,b,hb,hf,ncf,kf⟩ :=
      ih _ (lt.trans_le hn) (G ⧸ H) le_rfl D emb x ((QuotientGroup.mk' H).comp ρ)
    let _ := B.topology
    let _ := B.charts
    let σ := ρ.comp (FundamentalGroup.mapOfEq f hb)
    have mem (γ : FundamentalGroup B.carrier b) : σ γ ∈ H :=
      (QuotientGroup.eq_one_iff _).mp (kf γ)
    obtain ⟨A,ea,g,a,ha,hg,ncg,kg⟩ :=
      ih _ ((proper_card H hi).trans_le hn) H le_rfl B eb b (σ.codRestrict H mem)
    let _ := A.topology
    let _ := A.charts
    have sur := (h1 A B g hg ncg).2.1
    refine ⟨A,ea,f.comp g,a,(congrArg f ha).trans hb,hf.comp hg,?_,?_⟩
    · obtain ⟨r,s,ne⟩ := ncf
      obtain ⟨r',rfl⟩ := sur r
      obtain ⟨s',rfl⟩ := sur s
      exact ⟨r',s',ne⟩
    · intro γ
      rw [map_comp_eq g f ha hb]
      exact congrArg Subtype.val (kg γ)

section Lift
variable {A B E : Type u} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace E] {p : E → B}

/-- A loop acting trivially on the chosen sheet comes from the
fundamental group upstairs. The base point equalities matter here. -/
private lemma lift_loop (cov : IsCoveringMap p) (e : E) {b : B} (hb : p e = b)
    (γ : FundamentalGroup B b)
    (closed : cov.monodromy γ ⟨e,hb⟩ = ⟨e,hb⟩) :
    γ ∈ (FundamentalGroup.mapOfEq ⟨p,cov.continuous⟩ hb).range := by
  let x : p ⁻¹' {b} := ⟨e,hb⟩
  have eq : e = (cov.monodromy γ x).1 := (congrArg Subtype.val closed).symm
  let δ := cov.liftPathQuotient γ x
  refine ⟨FundamentalGroup.fromPath (δ.cast rfl eq),?_⟩
  rw [FundamentalGroup.mapOfEq_apply]
  change ((δ.cast rfl eq).map (⟨p,cov.continuous⟩ : C(E,B))).cast hb.symm hb.symm = γ
  rw [Path.Homotopic.Quotient.map_cast,Path.Homotopic.Quotient.cast_cast]
  unfold δ
  erw [cov.map_liftPathQuotient,Path.Homotopic.Quotient.cast_cast,
    Path.Homotopic.Quotient.cast_rfl_rfl]

private lemma lift_killed [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    (cov : IsCoveringMap p) (e : E) (f : C(A,B)) (a : A) (ha : f a = p e)
    (h : ∀ γ, cov.monodromy (FundamentalGroup.mapOfEq f ha γ) ⟨e,rfl⟩ = ⟨e,rfl⟩) :
    ∃ F : C(A,E), F a = e ∧ p ∘ F = f := by
  apply ExistsUnique.exists
  apply cov.existsUnique_continuousMap_lifts_of_range_le ha.symm
  rintro _ ⟨γ,rfl⟩
  obtain ⟨δ,hδ⟩ := lift_loop cov e rfl _ (h γ)
  refine ⟨δ,?_⟩
  rw [FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply,
    Path.Homotopic.Quotient.cast_rfl_rfl] at hδ
  rw [FundamentalGroup.mapOfEq_apply,hδ,Path.Homotopic.Quotient.cast_cast,
    Path.Homotopic.Quotient.cast_rfl_rfl,FundamentalGroup.map_apply]

variable [ChartedSpace ℂ A] [ChartedSpace ℂ B] [ChartedSpace ℂ E]

private lemma analytic_lift {f : A → B} (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f)
    (local_inv : ∀ x, ∃ j : B → E, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω j (p x) ∧
      ∀ᶠ y in 𝓝 x, j (p y) = y)
    (F : C(A,E)) (eq : p ∘ F = f) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F := by
  subst f
  intro x
  obtain ⟨j,hj,inv⟩ := local_inv (F x)
  apply (hj.comp x (hf x)).congr_of_eventuallyEq
  exact (F.continuous.continuousAt.eventually inv).mono fun z hz => hz.symm

end Lift

/-- Plane domination ascends along an unramified cover if simple
monodromy can be killed on plane curves. No pullback surface needs
to be constructed. The lift passes through any chosen point. -/
theorem ascend (h1 : H1) (h4 : H4) (E B D : CompactComplexCurve.{0}) :
    letI := E.topology
    letI := E.charts
    letI := B.topology
    letI := B.charts
    letI := D.topology
    letI := D.charts
    ∀ p : E.carrier → B.carrier, IsCoveringMap p →
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω p → (∃ x y, p x ≠ p y) →
    (∀ x, ∃ j : B.carrier → E.carrier, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω j (p x) ∧
      ∀ᶠ y in 𝓝 x, j (p y) = y) →
    (∃ e, IsSmoothPlaneEmbedding D e) →
    ∀ g : D.carrier → B.carrier, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g → (∃ x y, g x ≠ g y) →
    ∀ e : E.carrier, ∃ A : CompactComplexCurve.{0},
      letI := A.topology
      letI := A.charts
      (∃ v, IsSmoothPlaneEmbedding A v) ∧
      ∃ (F : A.carrier → E.carrier) (a : A.carrier), F a = e ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F ∧ Function.Surjective F := by
  let _ := E.topology
  let _ := E.charts
  let _ := B.topology
  let _ := B.charts
  let _ := D.topology
  let _ := D.charts
  intro p cov hp ncp inv emb g hg ncg e
  let _ : Finite (p ⁻¹' {p e}) := ((h1 E B p hp ncp).2.2 (p e)).to_subtype
  obtain ⟨b,hb⟩ := (h1 D B g hg ncg).2.1 (p e)
  let u : C(D.carrier,B.carrier) := ⟨g,hg.continuous⟩
  let ρ := (cov.monodromyPerm (p e)).comp (FundamentalGroup.mapOfEq u (x := b) hb)
  obtain ⟨A,ea,f,a,ha,hf,ncf,kill⟩ := kill_finite h1 h4 _ _ le_rfl D emb b ρ
  let _ := A.topology
  let _ := A.charts
  let _ := A.connected
  let _ := ChartedSpace.locallyPathConnectedSpace ℂ A.carrier
  let _ : PathConnectedSpace A.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  have hbase : (u.comp f) a = p e := (congrArg u ha).trans hb
  have triv (γ : FundamentalGroup A.carrier a) :
      cov.monodromyPerm (p e) (FundamentalGroup.mapOfEq (u.comp f) hbase γ) = 1 := by
    rw [map_comp_eq f u ha hb]
    exact kill γ
  obtain ⟨F,hF,eq⟩ := lift_killed cov e (u.comp f) a hbase
    (fun γ => DFunLike.congr_fun (triv γ) _)
  have an := analytic_lift (hg.comp hf) inv F eq
  have nc : ∃ x y, F x ≠ F y := by
    obtain ⟨x,y,h⟩ := ncg
    have sur := (h1 A D f hf ncf).2.1
    obtain ⟨r,rfl⟩ := sur x
    obtain ⟨s,rfl⟩ := sur y
    refine ⟨r,s,fun w => h ?_⟩
    exact (congrFun eq r).symm.trans ((congrArg p w).trans (congrFun eq s))
  exact ⟨A,ea,F,a,hF,an,(h1 A E F an nc).2.1⟩

theorem small_case : H1 → H2 → H3 → H4 → ∀ C : CompactComplexCurve.{0},
    ∃ (A : CompactComplexCurve.{0}) (v : A.carrier → Projectivization ℂ (Fin 3 → ℂ)),
      IsSmoothPlaneEmbedding A v ∧
      ∃ f : A.carrier → C.carrier,
        letI := C.topology
        letI := C.charts
        letI := A.topology
        letI := A.charts
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f ∧
        ∃ x y : A.carrier, f x ≠ f y := by
  intro h1 h2 h3 h4 C
  obtain ⟨E,B,L,line,dbl,⟨p,cov,hp,ncp,inv⟩,r,hr,x,y,hxy⟩ := h2 C
  obtain ⟨D,emb,g,hg,ncg⟩ := h3 B L line dbl
  obtain ⟨A,⟨v,ev⟩,F,a,ha,an,sur⟩ := ascend h1 h4 E B D p cov hp ncp inv emb g hg ncg x
  obtain ⟨b,hb⟩ := sur y
  let _ := E.topology
  let _ := E.charts
  let _ := C.topology
  let _ := C.charts
  let _ := A.topology
  let _ := A.charts
  refine ⟨A,v,ev,r ∘ F,hr.comp an,a,b,?_⟩
  simpa only [Function.comp_apply,ha,hb] using hxy

/-- Exact obstruction for one unramified cover. Plane domination
upstairs is equivalent to finding a plane map downstairs whose
induced loop action fixes a single specified sheet. This equivalence
does not need the correspondence or the simple group hypothesis. -/
theorem fixed_sheet_iff (E B : CompactComplexCurve.{0}) :
    letI := E.topology
    letI := E.charts
    letI := B.topology
    letI := B.charts
    ∀ (p : E.carrier → B.carrier) (cov : IsCoveringMap p),
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω p → (∃ x y, p x ≠ p y) →
    (∀ x, ∃ j : B.carrier → E.carrier, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω j (p x) ∧
      ∀ᶠ y in 𝓝 x, j (p y) = y) →
    ∀ e : E.carrier,
    (∃ A : CompactComplexCurve.{0},
      letI := A.topology
      letI := A.charts
      (∃ v, IsSmoothPlaneEmbedding A v) ∧
      ∃ F : A.carrier → E.carrier, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F ∧ ∃ x y, F x ≠ F y) ↔
    (∃ A : CompactComplexCurve.{0},
      letI := A.topology
      letI := A.charts
      (∃ v, IsSmoothPlaneEmbedding A v) ∧
      ∃ (f : C(A.carrier, B.carrier)) (a : A.carrier) (h : f a = p e),
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f ∧ (∃ x y, f x ≠ f y) ∧
        ∀ γ, cov.monodromy (FundamentalGroup.mapOfEq f h γ) ⟨e,rfl⟩ = ⟨e,rfl⟩) := by
  let _ := E.topology
  let _ := E.charts
  let _ := B.topology
  let _ := B.charts
  intro p cov hp ncp inv e
  constructor
  · rintro ⟨A,v,F,an,nc⟩
    let _ := A.topology
    let _ := A.charts
    have sur := (H1_holds A E F an nc).2.1
    obtain ⟨a,rfl⟩ := sur e
    let f : C(A.carrier,E.carrier) := ⟨F,an.continuous⟩
    let q : C(E.carrier,B.carrier) := ⟨p,cov.continuous⟩
    refine ⟨A,v,q.comp f,a,rfl,hp.comp an,?_,?_⟩
    · obtain ⟨x,y,h⟩ := ncp
      obtain ⟨r,rfl⟩ := sur x
      obtain ⟨s,rfl⟩ := sur y
      exact ⟨r,s,h⟩
    · intro γ
      rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl,
        Path.Homotopic.Quotient.map_comp]
      exact cov.monodromy_map (Path.Homotopic.Quotient.map γ f)
  · rintro ⟨A,v,f,a,h,hf,⟨x,y,ne⟩,fix⟩
    let _ := A.topology
    let _ := A.charts
    let _ := A.connected
    let _ := ChartedSpace.locallyPathConnectedSpace ℂ A.carrier
    let _ : PathConnectedSpace A.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
    obtain ⟨F,_,eq⟩ := lift_killed cov e f a h fix
    refine ⟨A,v,F,analytic_lift hf inv F eq,x,y,fun w => ne ?_⟩
    exact (congrFun eq x).symm.trans ((congrArg p w).trans (congrFun eq y))

section Resize

universe v

private lemma curve_small (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] : Small.{0} M := by
  obtain ⟨b,hb,_,basis⟩ := TopologicalSpace.exists_countable_basis M
  let _ : Countable b := hb.to_subtype
  let _ := Encodable.ofCountable b
  let code : M → Set ℕ := fun x => {n | ∃ U : b, Encodable.encode U = n ∧ x ∈ U.val}
  apply small_of_injective (f := code)
  intro x y eq
  by_contra ne
  obtain ⟨U,m,u,sub⟩ := basis.exists_subset_of_mem_open
    (show x ∈ ({y}ᶜ : Set M) from ne) isClosed_singleton.isOpen_compl
  let a : b := ⟨U,m⟩
  have h : Encodable.encode a ∈ code x := ⟨a,rfl,u⟩
  rw [eq] at h
  obtain ⟨d,hd,hy⟩ := h
  have := Encodable.encode_injective hd
  subst d
  exact sub hy rfl

/-- Transport the preferred charts across a change of carrier. -/
private lemma reindex_curve (C : CompactComplexCurve.{u}) {N : Type v}
    (a : N ≃ C.carrier) :
    ∃ B : CompactComplexCurve.{v},
      letI := B.topology
      letI := B.charts
      letI := C.topology
      letI := C.charts
      ∃ e : B.carrier ≃ₜ C.carrier,
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e ∧ ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm := by
  let _ := C.topology
  let _ := C.hausdorff
  let _ := C.connected
  let _ := C.secondCountable
  let _ := C.compact
  let _ := C.charts
  let _ := C.analytic
  let _ := a.topologicalSpace
  let e : N ≃ₜ C.carrier := a.homeomorph
  let c (y : N) := e.toOpenPartialHomeomorph.trans (chartAt ℂ (e y))
  let ch : ChartedSpace ℂ N := {
    atlas := range c
    chartAt := c
    mem_chart_source := fun y => ⟨mem_univ _,mem_chart_source ℂ (e y)⟩
    chart_mem_atlas := fun y => ⟨y,rfl⟩ }
  let G := contDiffGroupoid ω 𝓘(ℂ, ℂ)
  have hG : HasGroupoid N G := by
    constructor
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    apply G.mem_of_eqOnSource (G.compatible (chart_mem_atlas ℂ (e x)) (chart_mem_atlas ℂ (e y)))
    constructor
    · ext z
      change ((z ∈ (chartAt ℂ (e x)).target ∧ (chartAt ℂ (e x)).symm z ∈ (univ : Set C.carrier)) ∧
        (e.symm ((chartAt ℂ (e x)).symm z) ∈ (univ : Set N) ∧ e (e.symm ((chartAt ℂ (e x)).symm z)) ∈ (chartAt ℂ (e y)).source)) ↔
        z ∈ (chartAt ℂ (e x)).target ∧ (chartAt ℂ (e x)).symm z ∈ (chartAt ℂ (e y)).source
      simp
    · intro z _
      change chartAt ℂ (e y) (e (e.symm ((chartAt ℂ (e x)).symm z))) = _
      rw [e.apply_symm_apply]
      rfl
  let B : CompactComplexCurve.{v} := {
    carrier := N
    topology := a.topologicalSpace
    hausdorff := e.symm.t2Space
    connected := e.symm.surjective.connectedSpace e.symm.continuous
    secondCountable := e.secondCountableTopology
    compact := e.symm.compactSpace
    charts := ch
    analytic := IsManifold.mk' _ _ _ }
  refine ⟨B,e,?_,?_⟩
  · change ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e
    intro x
    refine contMDiffAt_iff.mpr ⟨e.continuous.continuousAt,?_⟩
    have t := (contMDiffAt_iff.mp (show ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω id (e x)
      from contMDiff_id _)).2
    have eq : e ∘ (extChartAt 𝓘(ℂ, ℂ) x).symm = id ∘ (extChartAt 𝓘(ℂ, ℂ) (e x)).symm := by
      funext z
      exact e.apply_symm_apply _
    rw [eq]
    exact t
  · change ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm
    intro x
    refine contMDiffAt_iff.mpr ⟨e.symm.continuous.continuousAt,?_⟩
    have t := (contMDiffAt_iff.mp (show ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω id x
      from contMDiff_id _)).2
    have eq : (extChartAt 𝓘(ℂ, ℂ) (e.symm x)) ∘ e.symm = (extChartAt 𝓘(ℂ, ℂ) x) ∘ id := by
      funext z
      change chartAt ℂ (e (e.symm x)) (e (e.symm z)) = chartAt ℂ x z
      simp
    rw [← Function.comp_assoc,eq,Function.comp_assoc]
    exact t

private lemma reindex_plane (B : CompactComplexCurve.{v}) (A : CompactComplexCurve.{u}) :
    letI := B.topology
    letI := B.charts
    letI := A.topology
    letI := A.charts
    ∀ e : B.carrier ≃ₜ A.carrier,
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e → ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm →
    ∀ p, IsSmoothPlaneEmbedding A p → IsSmoothPlaneEmbedding B (p ∘ e) := by
  let _ := B.topology
  let _ := B.charts
  let _ := A.topology
  let _ := A.charts
  intro e he hi p hp
  refine ⟨hp.1.comp e.injective,?_⟩
  intro x
  obtain ⟨i,g,hg,ne,hn⟩ := hp.2 (e x)
  refine ⟨i,g ∘ e,hg.comp x (he x),?_,e.continuous.continuousAt.eventually hn⟩
  intro zero
  have h : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω (g ∘ e) (e.symm (e x)) := by
    rw [e.symm_apply_apply]
    exact hg.comp x (he x)
  have t := mfderiv_comp (e x) (h.mdifferentiableAt (by simp))
    ((hi (e x)).mdifferentiableAt (by simp))
  have eq : (g ∘ e) ∘ e.symm = g := by funext z; simp
  apply ne
  rw [eq] at t
  rw [t]
  have z : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) (g ∘ e) (e.symm (e x)) = 0 := by
    rw [e.symm_apply_apply]
    exact zero
  rw [z]
  rfl

end Resize

/-- The hypotheses can be stated in the bottom universe: a countable
basis separates points, and the resulting equivalence of carriers
transports both the atlas and the plane immersion. -/
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_118224.main := by
  intro h1 h2 h3 h4 C
  let _ := C.topology
  let _ := C.charts
  let _ := C.hausdorff
  let _ := C.secondCountable
  let _ := curve_small C.carrier
  obtain ⟨D,j,hj,_⟩ := reindex_curve C (equivShrink.{0} C.carrier).symm
  obtain ⟨A,p,hp,f,hf,x,y,ne⟩ := small_case h1 h2 h3 h4 D
  let _ := D.topology
  let _ := D.charts
  let _ := A.topology
  let _ := A.charts
  obtain ⟨B,e,he,hi⟩ := reindex_curve A (Equiv.ulift (α := A.carrier))
  let _ := B.topology
  let _ := B.charts
  refine ⟨B,p ∘ e,reindex_plane B A e he hi p hp,j ∘ f ∘ e,hj.comp (hf.comp he),
    e.symm x,e.symm y,?_⟩
  simp only [Function.comp_apply,e.apply_symm_apply]
  exact j.injective.ne ne

end OMA.R_mo_118224_R1
