import OMAReductions.R_mo_332387_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_332387_R1_H3_R1_H1

open MeasureTheory Filter Set OMA.S_mo_332387
open scoped Topology

private abbrev Germ0 (n : ℕ) := Filter.Germ (𝓝 (0 : Vec n)) ℝ

private lemma countable_of_functional {α β : Type*} {S : Set α} (hS : S.Countable)
    {R : α → β → Prop} (hR : ∀ a ∈ S, ∀ b₁ b₂, R a b₁ → R a b₂ → b₁ = b₂) :
    { b : β | ∃ a ∈ S, R a b }.Countable := by
  classical
  let T := { b : β | ∃ a ∈ S, R a b }
  haveI : Countable S := Set.countable_coe_iff.mpr hS
  let φ : T → S := fun b => ⟨Classical.choose b.2, (Classical.choose_spec b.2).1⟩
  have hφ : Function.Injective φ := by
    intro b₁ b₂ h
    have ha : (φ b₁).1 = (φ b₂).1 := congrArg Subtype.val h
    have h1 : R (φ b₁).1 b₁.1 := (Classical.choose_spec b₁.2).2
    have h2 : R (φ b₁).1 b₂.1 := ha ▸ (Classical.choose_spec b₂.2).2
    exact Subtype.ext (hR (φ b₁).1 (φ b₁).2 b₁.1 b₂.1 h1 h2)
  haveI : Countable T := hφ.countable
  exact Set.countable_coe_iff.mp ‹Countable T›

private lemma countable_finset {α : Type*} [Countable α] [DecidableEq α] :
    Countable (Finset α) :=
  Function.Surjective.countable (f := List.toFinset) (fun s => ⟨s.toList, s.toList_toFinset⟩)

private lemma countable_finsupp {σ β : Type*} [Zero β] [Countable σ] [Countable β] :
    Countable (σ →₀ β) := by
  classical
  have _ : Countable (Finset (σ × β)) := countable_finset
  let f : (σ →₀ β) → Finset (σ × β) :=
    fun d => d.support.image (fun i => (i, d i))
  refine Function.Injective.countable (f := f) ?_
  intro d₁ d₂ h
  ext i
  by_cases h1 : d₁ i = 0
  · by_cases h2 : d₂ i = 0
    · rw [h1, h2]
    · have hm : (i, d₂ i) ∈ f d₁ := by
        rw [h]
        exact Finset.mem_image.mpr ⟨i, Finsupp.mem_support_iff.mpr h2, rfl⟩
      rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
      rcases Prod.mk.inj hj with ⟨rfl, hval⟩
      exact hval
  · have hm : (i, d₁ i) ∈ f d₂ := by
      rw [← h]
      exact Finset.mem_image.mpr ⟨i, Finsupp.mem_support_iff.mpr h1, rfl⟩
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
    rcases Prod.mk.inj hj with ⟨rfl, hval⟩
    exact hval.symm

private lemma countable_mvPolynomial {σ R : Type*} [CommSemiring R] [Countable σ] [Countable R] :
    Countable (MvPolynomial σ R) := by
  classical
  have _ : Countable (σ →₀ ℕ) := countable_finsupp
  have _ : Countable (Finset ((σ →₀ ℕ) × R)) := countable_finset
  let f : MvPolynomial σ R → Finset ((σ →₀ ℕ) × R) :=
    fun p => p.support.image (fun d => (d, MvPolynomial.coeff d p))
  refine Function.Injective.countable (f := f) ?_
  intro p₁ p₂ h
  ext d
  by_cases h1 : MvPolynomial.coeff d p₁ = 0
  · by_cases h2 : MvPolynomial.coeff d p₂ = 0
    · rw [h1, h2]
    · have hm : (d, MvPolynomial.coeff d p₂) ∈ f p₁ := by
        rw [h]
        exact Finset.mem_image.mpr ⟨d, MvPolynomial.mem_support_iff.mpr h2, rfl⟩
      rcases Finset.mem_image.mp hm with ⟨e, _, he⟩
      rcases Prod.mk.inj he with ⟨rfl, hval⟩
      exact hval
  · have hm : (d, MvPolynomial.coeff d p₁) ∈ f p₂ := by
      rw [← h]
      exact Finset.mem_image.mpr ⟨d, MvPolynomial.mem_support_iff.mpr h1, rfl⟩
    rcases Finset.mem_image.mp hm with ⟨e, _, he⟩
    rcases Prod.mk.inj he with ⟨rfl, hval⟩
    exact hval.symm

private lemma countable_fin_fun : ∀ (l : ℕ) {α : Type*} [Countable α], Countable (Fin l → α)
  | 0, _, _ => inferInstance
  | l + 1, α, _ => by
    have _ : Countable (Fin l → α) := countable_fin_fun l
    exact (Fin.consEquiv (fun _ : Fin (l + 1) => α)).symm.injective.countable

-- Part 1: Integral domain of analytic germs at 0

private def AGermSubring (n : ℕ) : Subring (Germ0 n) where
  carrier := { γ | ∃ f : Vec n → ℝ, AnalyticAt ℝ f 0 ∧ (↑f : Germ0 n) = γ }
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

private instance (n : ℕ) : Nontrivial (AGermSubring n) := by
  refine ⟨⟨0, 1, ?_⟩⟩
  intro h
  have h' : ((fun _ : Vec n => (0 : ℝ)) : Germ0 n) = (fun _ : Vec n => (1 : ℝ)) :=
    congrArg Subtype.val h
  have hev : (fun _ : Vec n => (0 : ℝ)) =ᶠ[𝓝 0] (fun _ : Vec n => (1 : ℝ)) :=
    Filter.Germ.coe_eq.mp h'
  exact zero_ne_one hev.eq_of_nhds

private instance (n : ℕ) : NoZeroDivisors (AGermSubring n) := by
  refine ⟨fun {a b} hab => ?_⟩
  rcases a with ⟨_, f, hf, rfl⟩
  rcases b with ⟨_, g, hg, rfl⟩
  by_cases ha : (⟨(↑f : Germ0 n), f, hf, rfl⟩ : AGermSubring n) = 0
  · exact Or.inl ha
  · right
    have hfg : f * g =ᶠ[𝓝 (0 : Vec n)] 0 :=
      Filter.Germ.coe_eq.mp (congrArg Subtype.val hab)
    have h_ev : ∀ᶠ x in 𝓝 (0 : Vec n),
        AnalyticAt ℝ f x ∧ AnalyticAt ℝ g x ∧ f x * g x = 0 :=
      hf.eventually_analyticAt.and (hg.eventually_analyticAt.and hfg)
    rcases Metric.eventually_nhds_iff_ball.mp h_ev with ⟨ε, hε, hball⟩
    let U := Metric.ball (0 : Vec n) ε
    have hfU : AnalyticOnNhd ℝ f U := fun x hx => (hball x hx).1
    have hgU : AnalyticOnNhd ℝ g U := fun x hx => (hball x hx).2.1
    have hmulU : ∀ x ∈ U, f x * g x = 0 := fun x hx => (hball x hx).2.2
    have hnot : ¬ ∀ x ∈ U, f x = 0 := by
      intro hall
      apply ha
      apply Subtype.ext
      exact Filter.Germ.coe_eq.mpr
        (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hε) hall)
    push_neg at hnot
    rcases hnot with ⟨x₀, hx₀, hfx₀⟩
    have hcont : ContinuousAt f x₀ := (hfU x₀ hx₀).continuousAt
    have hne_nhds : ∀ᶠ x in 𝓝 x₀, f x ≠ 0 := hcont.eventually_ne hfx₀
    have hU_nhds : U ∈ 𝓝 x₀ := Metric.isOpen_ball.mem_nhds hx₀
    have hgx₀ : g =ᶠ[𝓝 x₀] 0 := by
      filter_upwards [hU_nhds, hne_nhds] with x hxU hfx
      exact (mul_eq_zero.mp (hmulU x hxU)).resolve_left hfx
    have hzeroU : Set.EqOn g 0 U :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hgU (convex_ball (0 : Vec n) ε).isPreconnected hx₀ hgx₀
    apply Subtype.ext
    exact Filter.Germ.coe_eq.mpr
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hε) hzeroU)

private instance (n : ℕ) : IsDomain (AGermSubring n) :=
  NoZeroDivisors.to_isDomain (AGermSubring n)

private def coordAGerm (n : ℕ) (i : Fin n) : AGermSubring n :=
  ⟨↑(fun x : Vec n => x i), fun x => x i,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).analyticAt 0, rfl⟩

private def ratToAGerm (n : ℕ) : ℚ →+* AGermSubring n where
  toFun r := ⟨↑(fun _ : Vec n => (r : ℝ)), fun _ => (r : ℝ), analyticAt_const, rfl⟩
  map_one' := Subtype.ext (Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by simp))
  map_mul' a b :=
    Subtype.ext (Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by simp))
  map_zero' := Subtype.ext (Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by simp))
  map_add' a b :=
    Subtype.ext (Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by simp))

private def ratToGerm0 (n : ℕ) : ℚ →+* Germ0 n :=
  (AGermSubring n).subtype.comp (ratToAGerm n)

private noncomputable def polyToAGerm (n : ℕ) : MvPolynomial (Fin n) ℚ →+* AGermSubring n :=
  MvPolynomial.eval₂Hom (ratToAGerm n) (coordAGerm n)

private lemma coe_polyToAGerm (n : ℕ) (q : MvPolynomial (Fin n) ℚ) :
    ((polyToAGerm n q : AGermSubring n) : Germ0 n) =
      ↑(fun x : Vec n => MvPolynomial.aeval x q) := by
  let φ : MvPolynomial (Fin n) ℚ →+* Germ0 n :=
    (AGermSubring n).subtype.comp (polyToAGerm n)
  let ψ : MvPolynomial (Fin n) ℚ →+* Germ0 n :=
    MvPolynomial.eval₂Hom (ratToGerm0 n)
      (fun i => (↑(fun x : Vec n => x i) : Germ0 n))
  have hφψ : φ = ψ := by
    apply MvPolynomial.ringHom_ext'
    · ext r
      simp [φ, ψ, polyToAGerm, ratToGerm0]
    · intro i
      simp [φ, ψ, polyToAGerm, coordAGerm]
  have hψ : ψ q = ↑(fun x : Vec n => MvPolynomial.aeval x q) := by
    induction q using MvPolynomial.induction_on with
    | C r =>
      simp only [ψ, MvPolynomial.eval₂Hom_C]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by simp)
    | add q₁ q₂ h₁ h₂ =>
      rw [map_add, h₁, h₂]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => (map_add _ q₁ q₂).symm)
    | mul_X q₁ i h₁ =>
      rw [map_mul, h₁]
      simp only [ψ, MvPolynomial.eval₂Hom_X']
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp [map_mul])
  exact (DFunLike.congr_fun hφψ q).trans hψ

private lemma analyticOnNhd_aeval (n : ℕ) (q : MvPolynomial (Fin n) ℚ) :
    AnalyticOnNhd ℝ (fun x : Vec n => MvPolynomial.aeval x q) Set.univ := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    have hfn : (fun x : Vec n => MvPolynomial.aeval x (MvPolynomial.C r)) = fun _ => (r : ℝ) := by
      funext x; simp
    rw [hfn]
    exact fun _ _ => analyticAt_const
  | add q₁ q₂ h₁ h₂ =>
    have hfn : (fun x : Vec n => MvPolynomial.aeval x (q₁ + q₂)) =
        (fun x => MvPolynomial.aeval x q₁) + (fun x => MvPolynomial.aeval x q₂) := by
      funext x; exact map_add _ q₁ q₂
    rw [hfn]
    exact fun x hx => (h₁ x hx).add (h₂ x hx)
  | mul_X q₁ i h₁ =>
    have hfn : (fun x : Vec n => MvPolynomial.aeval x (q₁ * MvPolynomial.X i)) =
        (fun x => MvPolynomial.aeval x q₁) * (fun x => x i) := by
      funext x; simp [map_mul]
    rw [hfn]
    exact fun x hx => (h₁ x hx).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).analyticAt x)

private lemma aeval_rat_vec (n : ℕ) (v : Fin n → ℚ) (q : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.aeval (fun i => (v i : ℝ)) q = ((MvPolynomial.eval v q : ℚ) : ℝ) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X q₁ i h₁ => simp [map_mul, h₁]

private lemma polyToAGerm_injective (n : ℕ) : Function.Injective (polyToAGerm n) := by
  intro q₁ q₂ hq12
  suffices hzero : q₁ - q₂ = 0 from sub_eq_zero.mp hzero
  have hq : polyToAGerm n (q₁ - q₂) = 0 := by rw [map_sub, hq12, sub_self]
  let q := q₁ - q₂
  have h1 : ((polyToAGerm n q : AGermSubring n) : Germ0 n) = 0 := congrArg Subtype.val hq
  rw [coe_polyToAGerm] at h1
  have hev : (fun x : Vec n => MvPolynomial.aeval x q) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) :=
    Filter.Germ.coe_eq.mp h1
  have hall : (fun x : Vec n => MvPolynomial.aeval x q) = (fun _ => (0 : ℝ)) :=
    AnalyticOnNhd.eq_of_eventuallyEq (analyticOnNhd_aeval n q) (fun _ _ => analyticAt_const) hev
  rw [MvPolynomial.funext_iff]
  intro v
  have hv : MvPolynomial.aeval (fun i => (v i : ℝ)) q = 0 := congrFun hall (fun i => (v i : ℝ))
  rw [aeval_rat_vec] at hv
  rw [map_zero]
  exact Rat.cast_eq_zero.mp hv

private lemma eval_optionEquiv_polyToAGerm (n : ℕ) {f : Vec n → ℝ} (hf : AnalyticAt ℝ f 0)
    (p : MvPolynomial (Option (Fin n)) ℚ) :
    ((Polynomial.eval (⟨↑f, f, hf, rfl⟩ : AGermSubring n)
      ((MvPolynomial.optionEquivLeft ℚ (Fin n) p).map (polyToAGerm n)) : AGermSubring n) : Germ0 n) =
      ↑(fun x : Vec n => MvPolynomial.aeval (fun i => Option.elim i (f x) x) p) := by
  let γ : AGermSubring n := ⟨↑f, f, hf, rfl⟩
  let φ : MvPolynomial (Option (Fin n)) ℚ →+* Germ0 n :=
    (AGermSubring n).subtype.comp
      ((Polynomial.evalRingHom γ).comp
        ((Polynomial.mapRingHom (polyToAGerm n)).comp
          (MvPolynomial.optionEquivLeft ℚ (Fin n)).toRingHom))
  let ψ : MvPolynomial (Option (Fin n)) ℚ →+* Germ0 n :=
    MvPolynomial.eval₂Hom (ratToGerm0 n)
      (fun j => Option.elim j (↑f : Germ0 n) (fun i => (↑(fun x : Vec n => x i) : Germ0 n)))
  have hφψ : φ = ψ := by
    apply MvPolynomial.ringHom_ext'
    · ext r
      simp [φ, ψ, polyToAGerm, ratToGerm0]
    · intro j
      cases j with
      | none =>
        simp [φ, ψ, γ]
      | some i =>
        simp [φ, ψ, polyToAGerm, coordAGerm]
  have hψ : ψ p = ↑(fun x : Vec n => MvPolynomial.aeval (fun i => Option.elim i (f x) x) p) := by
    induction p using MvPolynomial.induction_on with
    | C r =>
      simp only [ψ, MvPolynomial.eval₂Hom_C]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by simp)
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, h₁, h₂]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => (map_add _ p₁ p₂).symm)
    | mul_X p₁ j h₁ =>
      rw [map_mul, h₁]
      simp only [ψ, MvPolynomial.eval₂Hom_X']
      cases j with
      | none =>
        exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp [map_mul])
      | some i =>
        exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x => by simp [map_mul])
  exact (DFunLike.congr_fun hφψ p).trans hψ

private lemma algebraicGerms_countable (n : ℕ) :
    { γ : Germ0 n | ∃ (f : Vec n → ℝ) (p : MvPolynomial (Option (Fin n)) ℚ),
      AnalyticAt ℝ f 0 ∧ p ≠ 0 ∧
      (∀ᶠ x in 𝓝 (0 : Vec n),
        MvPolynomial.aeval (fun i => Option.elim i (f x) x) p = 0) ∧
      (↑f : Germ0 n) = γ }.Countable := by
  classical
  have _ : Countable (MvPolynomial (Option (Fin n)) ℚ) := countable_mvPolynomial
  have _ : Countable { p : MvPolynomial (Option (Fin n)) ℚ // p ≠ 0 } := Subtype.countable
  let S : { p : MvPolynomial (Option (Fin n)) ℚ // p ≠ 0 } → Set (Germ0 n) := fun p =>
    Subtype.val '' { γ : AGermSubring n |
      γ ∈ ((MvPolynomial.optionEquivLeft ℚ (Fin n) p.1).map (polyToAGerm n)).roots }
  have hsub : { γ : Germ0 n | ∃ (f : Vec n → ℝ) (p : MvPolynomial (Option (Fin n)) ℚ),
      AnalyticAt ℝ f 0 ∧ p ≠ 0 ∧
      (∀ᶠ x in 𝓝 (0 : Vec n),
        MvPolynomial.aeval (fun i => Option.elim i (f x) x) p = 0) ∧
      (↑f : Germ0 n) = γ } ⊆ ⋃ p, S p := by
    rintro _ ⟨f, p, hf, hp, heqn, rfl⟩
    rw [Set.mem_iUnion]
    refine ⟨⟨p, hp⟩, ⟨⟨↑f, f, hf, rfl⟩, ?_, rfl⟩⟩
    let P := MvPolynomial.optionEquivLeft ℚ (Fin n) p
    have hP : P ≠ 0 := fun h => hp ((MvPolynomial.optionEquivLeft ℚ (Fin n)).injective
      (h.trans (map_zero _).symm))
    let Q := P.map (polyToAGerm n)
    have hQ : Q ≠ 0 := by
      intro h0
      apply Polynomial.leadingCoeff_ne_zero.mpr hP
      apply polyToAGerm_injective n
      rw [map_zero, ← Polynomial.coeff_natDegree, ← Polynomial.coeff_map]
      change Q.coeff P.natDegree = 0
      rw [h0, Polynomial.coeff_zero]
    rw [Set.mem_ofPred_eq, Polynomial.mem_roots hQ, Polynomial.IsRoot.def]
    apply Subtype.ext
    rw [eval_optionEquiv_polyToAGerm n hf p]
    exact Filter.Germ.coe_eq.mpr heqn
  refine Set.Countable.mono hsub (Set.countable_iUnion fun p => ?_)
  refine (Set.Finite.countable ?_).image Subtype.val
  exact ((MvPolynomial.optionEquivLeft ℚ (Fin n) p.1).map (polyToAGerm n)).roots.toFinset.finite_toSet.subset
    (fun γ hγ => Multiset.mem_toFinset.mpr hγ)

-- Part 2: Uniqueness of multivariate power series and Recenter

private lemma powerSeries_1d_zero {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ {A : ℕ → ℝ}, (∀ t : ℝ, |t| < ρ → HasSum (fun k => A k * t ^ k) 0) → ∀ k, A k = 0 := by
  have hzero : ∀ {A : ℕ → ℝ}, (∀ t : ℝ, |t| < ρ → HasSum (fun k => A k * t ^ k) 0) → A 0 = 0 := by
    intro A hA
    have h1 := hA 0 (by simpa using hρ)
    have h2 : HasSum (fun k : ℕ => A k * (0 : ℝ) ^ k) (A 0 * (0 : ℝ) ^ 0) :=
      hasSum_single 0 (fun k hk => by
        cases k with
        | zero => exact absurd rfl hk
        | succ k => simp)
    simpa using h2.unique h1
  have hshift : ∀ {A : ℕ → ℝ}, (∀ t : ℝ, |t| < ρ → HasSum (fun k => A k * t ^ k) 0) →
      ∀ t : ℝ, |t| < ρ → HasSum (fun k => A (k + 1) * t ^ k) 0 := by
    intro A hA
    have ha0 : A 0 = 0 := hzero hA
    have hnz : ∀ t : ℝ, t ≠ 0 → |t| < ρ → HasSum (fun k => A (k + 1) * t ^ k) 0 := by
      intro t ht0 ht
      have h1 := (hasSum_nat_add_iff' 1).mpr (hA t ht)
      simp only [Finset.sum_range_one, pow_zero, mul_one, ha0, sub_zero] at h1
      have h2 := h1.mul_right t⁻¹
      simpa [pow_succ, mul_assoc, mul_inv_cancel₀ ht0] using h2
    have ha1 : A 1 = 0 := by
      let r : ℝ := ρ / 2
      have hr0 : 0 < r := half_pos hρ
      have hrρ : |r| < ρ := by rw [abs_of_pos hr0]; exact half_lt_self hρ
      have hsum_r : Summable (fun k : ℕ => ‖A (k + 1) * r ^ k‖) :=
        (hnz r hr0.ne' hrρ).summable.norm
      let u : ℕ → ℝ := fun m => r / ((m : ℝ) + 1)
      have hu_pos : ∀ m, 0 < u m := fun m => div_pos hr0 (by positivity)
      have hu_le : ∀ m, u m ≤ r := fun m =>
        div_le_self hr0.le (by exact_mod_cast Nat.succ_pos m)
      have h_lim : Tendsto (fun m => ∑' k : ℕ, A (k + 1) * (u m) ^ k) atTop
          (𝓝 (∑' k : ℕ, A (k + 1) * (0 : ℝ) ^ k)) := by
        apply tendsto_tsum_of_dominated_convergence hsum_r
        · intro k
          have hu0 : Tendsto u atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          exact ((hu0.pow k).const_mul (A (k + 1)))
        · refine Filter.Eventually.of_forall (fun m k => ?_)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_pow, abs_pow, abs_of_pos (hu_pos m), abs_of_pos hr0]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hu_pos m).le (hu_le m) k) (abs_nonneg _)
      have h_const0 : (fun m => ∑' k : ℕ, A (k + 1) * (u m) ^ k) = fun _ => 0 := by
        funext m
        refine (hnz (u m) (hu_pos m).ne' ?_).tsum_eq
        rw [abs_of_pos (hu_pos m)]
        exact (hu_le m).trans_lt (half_lt_self hρ)
      rw [h_const0] at h_lim
      have h_tsum0 : (∑' k : ℕ, A (k + 1) * (0 : ℝ) ^ k) = A 1 := by
        have hs0 : HasSum (fun k : ℕ => A (k + 1) * (0 : ℝ) ^ k) (A (0 + 1) * (0 : ℝ) ^ 0) :=
          hasSum_single 0 (fun k hk => by
            cases k with
            | zero => exact absurd rfl hk
            | succ k => simp)
        simpa using hs0.tsum_eq
      rw [h_tsum0] at h_lim
      exact tendsto_nhds_unique h_lim tendsto_const_nhds
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      have hfn : (fun k : ℕ => A (k + 1) * (0 : ℝ) ^ k) = fun _ => 0 := by
        funext k
        cases k with
        | zero => simp [ha1]
        | succ k => simp
      rw [hfn]
      exact hasSum_zero
    · exact hnz t ht0 ht
  intro A hA k
  induction k generalizing A with
  | zero => exact hzero hA
  | succ k ih => exact ih (hshift hA)

private lemma powerSeries_nd_zero :
    ∀ (n : ℕ) {ρ : ℝ} (_ : 0 < ρ) {b : (Fin n → ℕ) → ℝ},
      (∀ x : Vec n, (∀ i, |x i| < ρ) → HasSum (fun d => b d * ∏ i, x i ^ d i) 0) →
      ∀ d, b d = 0
  | 0, _, _, b, hb, d => by
    have h1 := hb 0 (fun i => Fin.elim0 i)
    have h2 : HasSum (fun d' : Fin 0 → ℕ => b d' * ∏ i : Fin 0, (0 : Vec 0) i ^ d' i)
        (b d * ∏ i : Fin 0, (0 : Vec 0) i ^ d i) :=
      hasSum_single d (fun d' hd' => absurd (Subsingleton.elim d' d) hd')
    simpa using h2.unique h1
  | n + 1, ρ, hρ, b, hb, d => by
    let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, Fin.tail f)
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := fun f => Fin.cons_self_tail f }
    have hpair : ∀ (x' : Vec n), (∀ j, |x' j| < ρ) → ∀ (t : ℝ), |t| < ρ →
        HasSum (fun p : ℕ × (Fin n → ℕ) =>
          (b (Fin.cons p.1 p.2) * ∏ j, x' j ^ p.2 j) * t ^ p.1) 0 := by
      intro x' hx' t ht
      let x : Vec (n + 1) := Fin.cons t x'
      have hx : ∀ i : Fin (n + 1), |x i| < ρ := Fin.cases ht hx'
      have h1 := e.hasSum_iff.mpr (hb x hx)
      refine h1.congr_fun (fun p => ?_)
      dsimp [e, x]
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    have hfiber_zero : ∀ (k : ℕ) (x' : Vec n), (∀ j, |x' j| < ρ) →
        HasSum (fun d' : Fin n → ℕ => b (Fin.cons k d') * ∏ j, x' j ^ d' j) 0 := by
      intro k₀ x' hx'
      have hfib_sum : ∀ k : ℕ,
          Summable (fun d' : Fin n → ℕ => b (Fin.cons k d') * ∏ j, x' j ^ d' j) := by
        intro k
        let r := ρ / 2
        have hr0 : 0 < r := half_pos hρ
        have hrρ : |r| < ρ := by rw [abs_of_pos hr0]; exact half_lt_self hρ
        have htot : Summable (fun p : ℕ × (Fin n → ℕ) =>
            (b (Fin.cons p.1 p.2) * ∏ j, x' j ^ p.2 j) * r ^ p.1) :=
          (hpair x' hx' r hrρ).summable
        have hinj : Function.Injective (fun d' : Fin n → ℕ => (k, d')) :=
          fun _ _ h => (Prod.mk.inj h).2
        have hcomp := htot.comp_injective hinj
        have hmul := hcomp.mul_right (r ^ k)⁻¹
        simpa [mul_assoc, pow_ne_zero k hr0.ne'] using hmul
      let A : ℕ → ℝ := fun k => ∑' d' : Fin n → ℕ, b (Fin.cons k d') * ∏ j, x' j ^ d' j
      have hA : ∀ t : ℝ, |t| < ρ → HasSum (fun k => A k * t ^ k) 0 := by
        intro t ht
        refine (hpair x' hx' t ht).prod_fiberwise (fun k => ?_)
        exact (hfib_sum k).hasSum.mul_right (t ^ k)
      have hAk₀ : A k₀ = 0 := powerSeries_1d_zero hρ hA k₀
      rw [← hAk₀]
      exact (hfib_sum k₀).hasSum
    have hcoeff : b (Fin.cons (d 0) (Fin.tail d)) = 0 :=
      powerSeries_nd_zero n hρ (hfiber_zero (d 0)) (Fin.tail d)
    simpa only [Fin.cons_self_tail] using hcoeff

private lemma recenter_germ_unique {n : ℕ} {f₁ f₂ g₁ g₂ : Vec n → ℝ} {a : Vec n}
    (hf : f₁ =ᶠ[𝓝 0] f₂) (hr₁ : Recenter f₁ a g₁) (hr₂ : Recenter f₂ a g₂) :
    g₁ =ᶠ[𝓝 0] g₂ := by
  rcases hr₁ with ⟨c₁, r₁, s₁, ha₁, hs₁, hfs₁, hgs₁⟩
  rcases hr₂ with ⟨c₂, r₂, s₂, ha₂, hs₂, hfs₂, hgs₂⟩
  have hs12 : s₁ =ᶠ[𝓝 (0 : Vec n)] s₂ := hfs₁.symm.trans (hf.trans hfs₂)
  rcases Metric.eventually_nhds_iff_ball.mp hs12 with ⟨δ, hδ, hball⟩
  have hr1_pos : ∀ i, 0 < r₁ i := fun i => (abs_nonneg (a i)).trans_lt (ha₁ i)
  have hr2_pos : ∀ i, 0 < r₂ i := fun i => (abs_nonneg (a i)).trans_lt (ha₂ i)
  let ρ : ℝ := Finset.univ.inf'
      (Finset.univ_nonempty (α := Option (Fin n)))
      (fun j => Option.elim j δ (fun i => min (r₁ i) (r₂ i)))
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]
    rw [Finset.lt_inf'_iff]
    intro j _
    cases j with
    | none => exact hδ
    | some i => exact lt_min (hr1_pos i) (hr2_pos i)
  have hρ_le_δ : ρ ≤ δ := Finset.inf'_le _ (Finset.mem_univ none)
  have hρ_le_r : ∀ i, ρ ≤ min (r₁ i) (r₂ i) :=
    fun i => Finset.inf'_le _ (Finset.mem_univ (some i))
  have hc_diff : ∀ d, c₁ d - c₂ d = 0 := by
    apply powerSeries_nd_zero n hρ_pos
    intro x hx
    have hx₁ : ∀ i, |x i| < r₁ i :=
      fun i => (hx i).trans_le ((hρ_le_r i).trans (min_le_left _ _))
    have hx₂ : ∀ i, |x i| < r₂ i :=
      fun i => (hx i).trans_le ((hρ_le_r i).trans (min_le_right _ _))
    have hnorm : x ∈ Metric.ball (0 : Vec n) δ := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ]
      intro i
      rw [Real.norm_eq_abs]
      exact (hx i).trans_le hρ_le_δ
    have heq_s : s₁ x = s₂ x := hball x hnorm
    have hsub := (hs₁ x hx₁).sub (hs₂ x hx₂)
    rw [heq_s, sub_self] at hsub
    refine hsub.congr_fun (fun d => ?_)
    ring
  have hc_eq : c₁ = c₂ := funext (fun d => sub_eq_zero.mp (hc_diff d))
  subst hc_eq
  let W : Set (Vec n) := { y | ∀ i, |y i| < min (r₁ i) (r₂ i) }
  have hW_open : IsOpen W := by
    have hW_eq : W = ⋂ i : Fin n, (fun y : Vec n => |y i|) ⁻¹' Set.Iio (min (r₁ i) (r₂ i)) := by
      ext y
      simp [W]
    rw [hW_eq]
    exact isOpen_iInter_of_finite (fun i => isOpen_Iio.preimage (continuous_apply i).abs)
  have haW : a ∈ W := fun i => lt_min (ha₁ i) (ha₂ i)
  have hadd_ev : ∀ᶠ x in 𝓝 (0 : Vec n), x + a ∈ W := by
    have hcont : ContinuousAt (fun x : Vec n => x + a) 0 :=
      continuousAt_id.add continuousAt_const
    have haW_nhds : W ∈ 𝓝 ((0 : Vec n) + a) := by
      simpa only [zero_add] using hW_open.mem_nhds haW
    exact hcont.preimage_mem_nhds haW_nhds
  have hshift_eq : (fun x : Vec n => s₁ (x + a)) =ᶠ[𝓝 0] (fun x : Vec n => s₂ (x + a)) := by
    filter_upwards [hadd_ev] with x hxW
    have h1 := hs₁ (x + a) (fun i => (hxW i).trans_le (min_le_left _ _))
    have h2 := hs₂ (x + a) (fun i => (hxW i).trans_le (min_le_right _ _))
    exact h1.unique h2
  exact hgs₁.trans (hshift_eq.trans hgs₂.symm)

-- Part 3: Germ invariance of inv, subst, primitive, and depth induction

private lemma inv_germ_congr {n : ℕ} {f₁ f₂ : Vec n → ℝ} (h : f₁ =ᶠ[𝓝 0] f₂) :
    (fun x => (f₁ x)⁻¹) =ᶠ[𝓝 0] (fun x => (f₂ x)⁻¹) :=
  h.mono (fun _ hx => congrArg Inv.inv hx)

private lemma subst_germ_congr {m n : ℕ} (p : Fin n → MvPolynomial (Fin m) ℚ)
    (hp : ∀ i, MvPolynomial.aeval (0 : Vec m) (p i) = 0)
    {f₁ f₂ : Vec n → ℝ} (hf : f₁ =ᶠ[𝓝 0] f₂) :
    (fun x : Vec m => f₁ (fun i => MvPolynomial.aeval x (p i))) =ᶠ[𝓝 0]
      (fun x : Vec m => f₂ (fun i => MvPolynomial.aeval x (p i))) := by
  let Φ : Vec m → Vec n := fun x i => MvPolynomial.aeval x (p i)
  have hΦ_cont : Continuous Φ :=
    continuous_pi (fun i => continuousOn_univ.mp (analyticOnNhd_aeval m (p i)).continuousOn)
  have hΦ0 : Φ 0 = 0 := funext hp
  have htend : Tendsto Φ (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto Φ (𝓝 0) (𝓝 (Φ 0)) := hΦ_cont.continuousAt
    rwa [hΦ0] at h1
  exact htend.eventually hf

private lemma primitive_germ_congr {n : ℕ} (i : Fin n) {f₁ f₂ : Vec n → ℝ}
    (hf : f₁ =ᶠ[𝓝 0] f₂) :
    (fun x : Vec n => ∫ t in (0 : ℝ)..x i, f₁ (Function.update x i t)) =ᶠ[𝓝 0]
      (fun x : Vec n => ∫ t in (0 : ℝ)..x i, f₂ (Function.update x i t)) := by
  rcases Metric.eventually_nhds_iff_ball.mp hf with ⟨ε, hε, hball⟩
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hε) (fun x hx => ?_)
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε] at hx
  apply intervalIntegral.integral_congr
  intro t ht
  apply hball
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
  intro j
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self, Real.norm_eq_abs]
    rcases Set.mem_uIcc.mp ht with ⟨h0t, htx⟩ | ⟨hxt, ht0⟩
    · rw [abs_of_nonneg h0t]
      exact (htx.trans (le_abs_self _)).trans_lt (by simpa [Real.norm_eq_abs] using hx j)
    · rw [abs_of_nonpos ht0]
      have hneg : -t ≤ |x j| := by
        rw [← abs_neg]
        exact (neg_le_neg hxt).trans (le_abs_self (-x j))
      exact hneg.trans_lt (by simpa [Real.norm_eq_abs] using hx j)
  · simp only [Function.update_of_ne hji]
    exact hx j

private def IADepth : ℕ → ∀ (n : ℕ), Set (Germ0 n)
  | 0, n =>
    { γ | ∃ (f : Vec n → ℝ) (p : MvPolynomial (Option (Fin n)) ℚ),
      AnalyticAt ℝ f 0 ∧ p ≠ 0 ∧
      (∀ᶠ x in 𝓝 (0 : Vec n),
        MvPolynomial.aeval (fun i => Option.elim i (f x) x) p = 0) ∧
      (↑f : Germ0 n) = γ }
  | k + 1, n =>
    IADepth k n
    ∪ { γ | ∃ p : Germ0 n × Germ0 n, p.1 ∈ IADepth k n ∧ p.2 ∈ IADepth k n ∧ γ = p.1 + p.2 }
    ∪ { γ | ∃ p : Germ0 n × Germ0 n, p.1 ∈ IADepth k n ∧ p.2 ∈ IADepth k n ∧ γ = p.1 * p.2 }
    ∪ { γ | ∃ α ∈ IADepth k n, ∃ f : Vec n → ℝ,
        (↑f : Germ0 n) = α ∧ f 0 ≠ 0 ∧ γ = ↑(fun x : Vec n => (f x)⁻¹) }
    ∪ (⋃ (l : ℕ), ⋃ (p : Fin l → MvPolynomial (Fin n) ℚ),
        { γ | (∀ i, MvPolynomial.aeval (0 : Vec n) (p i) = 0) ∧
          ∃ α ∈ IADepth k l, ∃ f : Vec l → ℝ,
          (↑f : Germ0 l) = α ∧
          γ = ↑(fun x : Vec n => f (fun i => MvPolynomial.aeval x (p i))) })
    ∪ (⋃ (a : Fin n → ℚ),
        { γ | ∃ α ∈ IADepth k n, ∃ (f g : Vec n → ℝ),
          (↑f : Germ0 n) = α ∧ Recenter f (fun i => (a i : ℝ)) g ∧ γ = ↑g })
    ∪ (⋃ (i : Fin n),
        { γ | ∃ α ∈ IADepth k n, ∃ f : Vec n → ℝ,
          (↑f : Germ0 n) = α ∧
          γ = ↑(fun x : Vec n => ∫ t in (0 : ℝ)..x i, f (Function.update x i t)) })

private lemma iaDepth_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {n : ℕ} :
    IADepth k₁ n ⊆ IADepth k₂ n := by
  induction h with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    intro γ hγ
    have hsub : IADepth m n ⊆ IADepth (m + 1) n := by
      intro x hx
      dsimp [IADepth]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
    exact hsub (ih hγ)

private lemma iaDepth_countable (k : ℕ) : ∀ n : ℕ, (IADepth k n).Countable := by
  classical
  induction k with
  | zero => exact algebraicGerms_countable
  | succ k ih =>
    intro n
    dsimp only [IADepth]
    refine ((((((ih n).union ?_).union ?_).union ?_).union ?_).union ?_).union ?_
    · refine Set.Countable.mono ?_ (((ih n).prod (ih n)).image (fun p => p.1 + p.2))
      rintro _ ⟨p, hp1, hp2, rfl⟩
      exact ⟨p, ⟨hp1, hp2⟩, rfl⟩
    · refine Set.Countable.mono ?_ (((ih n).prod (ih n)).image (fun p => p.1 * p.2))
      rintro _ ⟨p, hp1, hp2, rfl⟩
      exact ⟨p, ⟨hp1, hp2⟩, rfl⟩
    · apply countable_of_functional (ih n)
      rintro α _ _ _ ⟨f₁, rfl, _, rfl⟩ ⟨f₂, hf₂, _, rfl⟩
      exact Filter.Germ.coe_eq.mpr (inv_germ_congr (Filter.Germ.coe_eq.mp hf₂.symm))
    · refine Set.countable_iUnion (fun l => ?_)
      have _ : Countable (MvPolynomial (Fin n) ℚ) := countable_mvPolynomial
      have _ : Countable (Fin l → MvPolynomial (Fin n) ℚ) := countable_fin_fun l
      refine Set.countable_iUnion (fun p => ?_)
      by_cases hp0 : ∀ i, MvPolynomial.aeval (0 : Vec n) (p i) = 0
      · refine Set.Countable.mono (fun γ hγ => hγ.2) ?_
        apply countable_of_functional (ih l)
        rintro α _ _ _ ⟨f₁, rfl, rfl⟩ ⟨f₂, hf₂, rfl⟩
        exact Filter.Germ.coe_eq.mpr (subst_germ_congr p hp0 (Filter.Germ.coe_eq.mp hf₂.symm))
      · refine Set.Countable.mono (s₂ := ∅) (fun _ (hγ : (∀ i, MvPolynomial.aeval (0 : Vec n) (p i) = 0) ∧ _) => absurd hγ.1 hp0) Set.countable_empty
    · have _ : Countable (Fin n → ℚ) := countable_fin_fun n
      refine Set.countable_iUnion (fun a => ?_)
      apply countable_of_functional (ih n)
      rintro α _ _ _ ⟨f₁, g₁, rfl, hr₁, rfl⟩ ⟨f₂, g₂, hf₂, hr₂, rfl⟩
      exact Filter.Germ.coe_eq.mpr
        (recenter_germ_unique (Filter.Germ.coe_eq.mp hf₂.symm) hr₁ hr₂)
    · refine Set.countable_iUnion (fun i => ?_)
      apply countable_of_functional (ih n)
      rintro α _ _ _ ⟨f₁, rfl, rfl⟩ ⟨f₂, hf₂, rfl⟩
      exact Filter.Germ.coe_eq.mpr (primitive_germ_congr i (Filter.Germ.coe_eq.mp hf₂.symm))

private lemma ia_mem_iaDepth {n : ℕ} {f : Vec n → ℝ} (h : IA f) :
    ∃ k : ℕ, (↑f : Germ0 n) ∈ IADepth k n := by
  induction h with
  | @algebraic n f hf p hp eqn =>
    exact ⟨0, f, p, hf, hp, eqn, rfl⟩
  | @germ n f g _ hfg ih =>
    rcases ih with ⟨k, hk⟩
    exact ⟨k, (Filter.Germ.coe_eq.mpr hfg) ▸ hk⟩
  | @add n f g _ _ ihf ihg =>
    rcases ihf with ⟨k₁, hk₁⟩
    rcases ihg with ⟨k₂, hk₂⟩
    refine ⟨max k₁ k₂ + 1, ?_⟩
    dsimp only [IADepth]
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))
    exact ⟨(↑f, ↑g), iaDepth_mono (le_max_left _ _) hk₁,
      iaDepth_mono (le_max_right _ _) hk₂, rfl⟩
  | @mul n f g _ _ ihf ihg =>
    rcases ihf with ⟨k₁, hk₁⟩
    rcases ihg with ⟨k₂, hk₂⟩
    refine ⟨max k₁ k₂ + 1, ?_⟩
    dsimp only [IADepth]
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))
    exact ⟨(↑f, ↑g), iaDepth_mono (le_max_left _ _) hk₁,
      iaDepth_mono (le_max_right _ _) hk₂, rfl⟩
  | @inv n f _ hf0 ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    dsimp only [IADepth]
    refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
    exact ⟨↑f, hk, f, rfl, hf0, rfl⟩
  | @subst m n f p hp _ ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    dsimp only [IADepth]
    refine Or.inl (Or.inl (Or.inr ?_))
    rw [Set.mem_iUnion]; refine ⟨n, ?_⟩
    rw [Set.mem_iUnion]; refine ⟨p, hp, ?_⟩
    exact ⟨↑f, hk, f, rfl, rfl⟩
  | @translate n f g a _ hr ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    dsimp only [IADepth]
    refine Or.inl (Or.inr ?_)
    rw [Set.mem_iUnion]; refine ⟨a, ?_⟩
    exact ⟨↑f, hk, f, g, rfl, hr, rfl⟩
  | @primitive n f i _ ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    dsimp only [IADepth]
    refine Or.inr ?_
    rw [Set.mem_iUnion]; refine ⟨i, ?_⟩
    exact ⟨↑f, hk, f, rfl, rfl⟩

lemma integratedNumbers_countable : integratedNumbers.Countable := by
  let U : Set (Germ0 0) := ⋃ k : ℕ, IADepth k 0
  have hU : U.Countable := Set.countable_iUnion (fun k => iaDepth_countable k 0)
  let ι : ℝ → Germ0 0 := fun a => ↑(fun _ : Vec 0 => a)
  have hι : Function.Injective ι := by
    intro a b hab
    exact (Filter.Germ.coe_eq.mp hab).eq_of_nhds
  have hsub : integratedNumbers ⊆ ι ⁻¹' U := by
    intro a ha
    rcases ia_mem_iaDepth ha with ⟨k, hk⟩
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  exact Set.Countable.mono hsub (hU.preimage hι)

end OMA.P_mo_332387_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_332387_R1_H3_R1.H1 :=
  OMA.P_mo_332387_R1_H3_R1_H1.integratedNumbers_countable
