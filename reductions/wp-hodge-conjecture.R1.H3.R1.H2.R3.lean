import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

-- Credit: @William7743
/-!
# The upper half follows from middle dimension and a Segre projection

A cycle of dimension k on X enters X times the projective line by a
constant section. Pullback along the section preserves the type test
by a split map of plot domains. Partial trace splits the section on
all chains, including bounding chains with no smoothness assumption.
The gap 2*k-d decreases by one. The geometric input H2 contains no
periods, cycles, or Hodge condition. H1 remains the middle case.
The upper-half step comes from @jimmyvosika's #187266. Further sources are recorded at the lemmas.
-/
namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3
open OMA.S_wp_hodge_conjecture
open scoped BigOperators

def H1 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (2*k) X → 2 ≤ k →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) (2*k), OffDiagonalTest X (2*k) k ω → period ω c = 0) →
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2*k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2*k+1) (HSpace n), ChainIn X b ∧ boundary (2*k) b = c - a

def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∃ (N : ℕ) (e : Fin (n+1) × Fin (1+1) ≃ Fin (N+1))
      (Y : Set (HSpace N)), SmoothProj N (d+1) Y ∧
      (∀ y, y ∈ Y ↔ ∃ x ∈ X, ∃ v : Fin (1+1) → ℂ, v ≠ 0 ∧
        ∀ i j a b, y (e (i,j),e (a,b)) = x (i,a) * projPt v (j,b)) ∧
      ∀ (k : ℕ) (Z : Set (HSpace N)), Z ⊆ Y → SmallSupport N k Z →
        SmallSupport n k ((fun y : HSpace N =>
          fun u : Fin (n+1) × Fin (n+1) => ∑ j : Fin (1+1), y (e (u.1,j),e (u.2,j))) '' Z)

-- Adapted from @malexbrunken (#396540).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/49e5023382852b3ef89b72a03bce801bf41e32c6/proofs/wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R1.H1.R1.H2.lean
lemma normSum_ne_zero' {m : ℕ} {z : Fin (m + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (m + 1), z j * star (z j)) ≠ 0 := by
  have hne : ∃ j₀, z j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  rcases hne with ⟨j₀, hj₀⟩
  intro hsum
  have hre : (∑ j : Fin (m + 1), z j * star (z j)).re = 0 := by
    rw [hsum]; simp
  rw [Complex.re_sum] at hre
  have hterm : ∀ j, (z j * star (z j)).re = Complex.normSq (z j) := fun j => by
    simp [Complex.mul_conj, Complex.ofReal_re]
  simp_rw [hterm] at hre
  have hpos : 0 < ∑ j : Fin (m + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨j₀, Finset.mem_univ j₀, Complex.normSq_pos.mpr hj₀⟩
  linarith


-- Adapted from @William7743 (#395618), with the section now split on chains.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/49e5023382852b3ef89b72a03bce801bf41e32c6/reductions/wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R1.H1.R1.lean
section
open OMA.S_wp_hodge_conjecture
open Set Filter
open scoped BigOperators Topology ContDiff ComplexConjugate

section Coordinates
variable {n N r : ℕ}

lemma coord_ne {α : Type} {v : α → ℂ} (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra! h
  exact hv (funext h)

lemma proj_tr {u : Fin (n+1) → ℂ} (hu : u ≠ 0) :
    ∑ i, projPt u (i,i) = 1 := by
  simp only [projPt, ← Finset.sum_div, div_self (normSum_ne_zero' hu)]

variable (e : Fin (n+1) × Fin (r+1) ≃ Fin (N+1))

lemma segre_entry (u : Fin (n+1) → ℂ) (v : Fin (r+1) → ℂ)
    (i : Fin (n+1)) (j : Fin (r+1)) (k : Fin (n+1)) (l : Fin (r+1)) :
    projPt (fun a => u (e.symm a).1 * v (e.symm a).2) (e (i,j),e (k,l)) =
      projPt u (i,k) * projPt v (j,l) := by
  let w := fun a => u (e.symm a).1 * v (e.symm a).2
  have sm : ∑ a, w a * star (w a) =
      (∑ a, u a * star (u a)) * (∑ b, v b * star (v b)) := by
    rw [← Equiv.sum_comp e (fun a => w a * star (w a)),Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [w,e.symm_apply_apply,star_mul']
    ring
  change w (e (i,j)) * star (w (e (k,l))) / (∑ a, w a * star (w a)) = _
  rw [sm]
  simp only [w,e.symm_apply_apply,projPt,star_mul',div_eq_mul_inv,mul_inv_rev]
  ring

end Coordinates
end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function
open scoped BigOperators Topology ContDiff

section Tangents

variable {n d : ℕ} {X : Set (HSpace n)}

lemma lift_differentiable {U : Set (HChartSpace d)} {g : HChartSpace d → Fin (n+1) → ℂ}
    (h : HolLiftInto X U g) {u} (hu : u ∈ U) :
    DifferentiableAt ℝ (fun v => projPt (g v)) u := by
  have d : DifferentiableAt ℝ g u :=
    (h.2.1.differentiableAt (h.1.mem_nhds hu)).restrictScalars ℝ
  have coord := differentiableAt_pi.mp d
  have bar (i : Fin (n+1)) : DifferentiableAt ℝ (fun v => star (g v i)) u :=
    Complex.conjCLE.differentiableAt.comp u (coord i)
  apply differentiableAt_pi.mpr
  intro p
  simp only [projPt, div_eq_mul_inv]
  exact ((coord p.1).mul (bar p.2)).mul
    ((DifferentiableAt.fun_sum (𝕜:=ℝ) (u:=Finset.univ)
      (A:=fun i v => g v i * star (g v i)) (fun i _ => (coord i).mul (bar i))).inv
      (normSum_ne_zero' (h.2.2 u hu).1))

end Tangents
end

section
open OMA.S_wp_hodge_conjecture
open Set Filter Function
open scoped BigOperators Topology ContDiff

section Pullback
variable {n N d m j k : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}

lemma smooth_pull (P : HSpace N →L[ℝ] HSpace n) {β : AmbientForm (HSpace n) j}
    (sm : ∀ a : ℕ, ContDiff ℝ a β) (a : ℕ) :
    ContDiff ℝ a (fun x => (β (P x)).compContinuousLinearMap P) := by
  let U : (HSpace n [⋀^Fin j]→L[ℝ] ℂ) →L[ℝ] (HSpace N [⋀^Fin j]→L[ℝ] ℂ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM P
  exact U.contDiff.comp ((sm a).comp P.contDiff)

lemma pull_exterior (P : HSpace N →L[ℝ] HSpace n) {β : AmbientForm (HSpace n) j}
    (sm : ∀ a : ℕ, ContDiff ℝ a β) (x : HSpace N) :
    extDeriv (fun z => (β (P z)).compContinuousLinearMap P) x =
      (extDeriv β (P x)).compContinuousLinearMap P := by
  have hp : ContDiffAt ℝ ∞ P x := P.contDiff.contDiffAt
  simpa only [ContinuousLinearMap.fderiv] using
    extDeriv_pullback ((sm 1).differentiable one_ne_zero (P x)) hp (by simp; decide)

/-- Pull back both the closedness and the type character along the
constant section. A split projection enlarges the test domain, keeping
the original complex scalar action on all tangent arguments. -/
lemma section_type {r : ℕ} (e : Fin (n+1) × Fin (r+1) ≃ Fin (N+1))
    (J : HSpace n →L[ℝ] HSpace N) (jm : MapsTo J X Y)
    (hj : ∀ u : Fin (n+1) → ℂ,
      J (projPt u) = projPt (fun b => u (e.symm b).1))
    (p : HChartSpace m →L[ℂ] HChartSpace d) (a : HChartSpace d →L[ℂ] HChartSpace m)
    (inv : LeftInverse p a) {α : AmbientForm (HSpace N) (2*k)}
    (hw : OffDiagonalTest Y m k α) :
    OffDiagonalTest X d k (fun z => (α (J z)).compContinuousLinearMap J) := by
  obtain ⟨sm,b,c,deg,ne,tests⟩ := hw
  refine ⟨smooth_pull J sm,b,c,deg,ne,?_⟩
  intro U g hg u hu
  let G := fun t i => g (p t) (e.symm i).1
  let A := fun t => projPt (g t)
  let B := fun t => projPt (G t)
  have full : B = J ∘ A ∘ p := funext fun t => (hj (g (p t))).symm
  have hG : HolLiftInto Y (p ⁻¹' U) G := by
    refine ⟨hg.1.preimage p.continuous,?_,?_⟩
    · have diff : DifferentiableOn ℂ (g ∘ p) (p ⁻¹' U) :=
        hg.2.1.comp p.differentiable.differentiableOn (fun _ h => h)
      apply differentiableOn_pi.mpr
      intro i
      exact differentiableOn_pi.mp diff (e.symm i).1
    · intro t ht
      obtain ⟨nz,mz⟩ := hg.2.2 _ ht
      constructor
      · obtain ⟨i,hi⟩ := coord_ne nz
        intro z
        have h := congrFun z (e (i,0))
        simp only [G,e.symm_apply_apply,Pi.zero_apply] at h
        exact hi h
      · exact (hj _ ▸ jm mz)
  have ma : a u ∈ p ⁻¹' U := by change p (a u) ∈ U; rwa [inv u]
  have same : B (a u) = J (A u) := by rw [full,comp_apply,comp_apply,inv u]
  have da : DifferentiableAt ℝ A u := lift_differentiable hg hu
  have de : HasFDerivAt A (fderiv ℝ A u) (p (a u)) := by rw [inv u]; exact da.hasFDerivAt
  have formula (v : HChartSpace d) :
      fderiv ℝ B (a u) (a v) = J (fderiv ℝ A u v) := by
    have dp : HasFDerivAt p (p.restrictScalars ℝ) (a u) :=
      (p.hasFDerivAt (x:=a u)).restrictScalars ℝ
    rw [full,(J.hasFDerivAt.comp (a u) (de.comp (a u) dp)).fderiv]
    change J (fderiv ℝ A u (p (a v))) = _
    rw [inv v]
  obtain ⟨closed,rot⟩ := tests _ _ hG (a u) ma
  constructor
  · intro v
    have h : extDeriv α (B (a u)) (fun i => fderiv ℝ B (a u) (a (v i))) = 0 :=
      closed (fun i => a (v i))
    simp only [same,formula] at h
    rw [pull_exterior J sm]
    exact h
  · intro z hz v
    have h : α (B (a u)) (fun i => fderiv ℝ B (a u) (z • a (v i))) =
        (z ^ b * star z ^ c) * α (B (a u)) (fun i => fderiv ℝ B (a u) (a (v i))) :=
      rot z hz (fun i => a (v i))
    simp only [same,← map_smul a,formula] at h
    exact h

end Pullback
end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function MeasureTheory
open scoped BigOperators Topology ContDiff

/-! The simplex coordinate and null-frontier arguments adapt the cited
Apache 2.0 proofs of @William7743 and @tharunekam. The boundary argument
adapts @jangsa's subdivision file. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76e85e0e2cfe8179e7a271b1e6e649757e341417/proofs/wp-hodge-conjecture.R1.H2.R1.H2.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76e85e0e2cfe8179e7a271b1e6e649757e341417/proofs/wp-hodge-conjecture.R1.H3.R3.H1.lean
section ChainMaps
variable {n N j : ℕ}

lemma interior_ae (j : ℕ) :
    ∀ᵐ t ∂volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex j),
      t ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
  let T := OMA.S_wp_hodge_conjecture.stdSimplex j
  have cl : IsClosed T := by
    have h : T = (⋂ i : Fin j, {x : Param j | 0 ≤ x i}) ∩
        {x : Param j | ∑ i, x i ≤ 1} := by
      ext x
      simp [T,OMA.S_wp_hodge_conjecture.stdSimplex]
    rw [h]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const)
  have cv : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    constructor
    · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
        (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)
  rw [ae_restrict_iff' cl.measurableSet]
  have hf : ∀ᵐ x : Param j, x ∉ frontier T := by
    rw [ae_iff]
    simpa using cv.addHaar_frontier volume
  exact hf.mono fun _ h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩

lemma extension_value {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s)
    (u : Param j) (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) :
    ∃ t : BarySimplex j, (fun i => t.val i.succ) = u ∧ simplexExtension s u = s t := by
  let t : BarySimplex j :=
    ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
      (fun i => hu.1 i) i, by
        simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
        exact sub_add_cancel _ _⟩
  have eq : (fun i => t.val i.succ) = u := by
    funext i
    exact Fin.cons_succ (α:=fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i
  refine ⟨t,eq,?_⟩
  rw [simplexExtension,dif_pos hs,← eq]
  exact hs.choose_spec.2 t

variable (J : HSpace n →L[ℝ] HSpace N)

lemma image_smooth {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s) :
    IsSmoothSimplex ((⟨J,J.continuous⟩ : C(HSpace n,HSpace N)).comp s) := by
  obtain ⟨g,sg,hg⟩ := hs
  exact ⟨J ∘ g,fun k => J.contDiff.comp (sg k),fun t => congrArg J (hg t)⟩

lemma natural_simplex {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s)
    (α : AmbientForm (HSpace N) j) :
    simplexPeriod α ((⟨J,J.continuous⟩ : C(HSpace n,HSpace N)).comp s) =
      simplexPeriod (fun z => (α (J z)).compContinuousLinearMap J) s := by
  let K : C(HSpace n,HSpace N) := ⟨J,J.continuous⟩
  have ds : Differentiable ℝ (simplexExtension s) := by
    rw [simplexExtension,dif_pos hs]
    exact (hs.choose_spec.1 1).differentiable one_ne_zero
  unfold simplexPeriod
  apply integral_congr_ae
  filter_upwards [interior_ae j] with u hu
  have germ : simplexExtension (K.comp s) =ᶠ[𝓝 u] J ∘ simplexExtension s := by
    filter_upwards [isOpen_interior.mem_nhds hu] with v hv
    obtain ⟨t,eq,val⟩ := extension_value hs v (interior_subset hv)
    have it : IsSmoothSimplex (K.comp s) := image_smooth J hs
    have im : simplexExtension (K.comp s) v = (K.comp s) t := by
      rw [simplexExtension,dif_pos it,← eq]
      exact it.choose_spec.2 t
    rw [im,comp_apply,val]
    rfl
  change α (simplexExtension (K.comp s) u)
    (fun i => fderiv ℝ (simplexExtension (K.comp s)) u (Pi.single i (1:ℝ))) = _
  rw [germ.eq_of_nhds,germ.fderiv_eq,fderiv_comp u J.differentiableAt (ds u),J.fderiv]
  rfl

lemma push_boundary (m : ℕ) (w : Chain (m+1) (HSpace n)) :
    let K : C(HSpace n,HSpace N) := ⟨J,J.continuous⟩
    let push (a : ℕ) := Finsupp.lmapDomain ℚ ℚ (fun s : Simplex a (HSpace n) => K.comp s)
    boundary m (push (m+1) w) = push m (boundary m w) := by
  intro K push
  have single (m : ℕ) (s : Simplex m (HSpace n)) (q : ℚ) :
      push m (Finsupp.single s q) = Finsupp.single (K.comp s) q := Finsupp.mapDomain_single
  have face {a : ℕ} (m : ℕ) (s : Simplex (m+1) (HSpace a)) (q : ℚ) :
      boundary m (Finsupp.single s q) =
        q • ∑ i : Fin (m+2), Finsupp.single (simplexFace s i) ((-1:ℚ)^i.val) := by
    simp [boundary]
  have eq (m : ℕ) (b : Chain (m+1) (HSpace n)) :
      boundary m (push _ b) = push m (boundary m b) := by
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx,hy]
    | single s q =>
      rw [single,face,face,map_smul,map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [single]
      rfl
  exact eq m w

lemma push_in {X : Set (HSpace n)} {Y : Set (HSpace N)} (maps : MapsTo J X Y)
    {c : Chain j (HSpace n)} (hc : ChainIn X c) :
    ChainIn Y (Finsupp.mapDomain
      (fun s => (⟨J,J.continuous⟩ : C(HSpace n,HSpace N)).comp s) c) := by
  classical
  intro s hs y
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  exact maps (hc t (Finsupp.mem_support_iff.mp ht) y)

lemma push_left (P : HSpace N →L[ℝ] HSpace n) (inv : LeftInverse P J)
    (c : Chain j (HSpace n)) :
    let f : C(HSpace n,HSpace N) := ⟨J,J.continuous⟩
    let g : C(HSpace N,HSpace n) := ⟨P,P.continuous⟩
    let a := Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j (HSpace n) => f.comp s)
    let b := Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j (HSpace N) => g.comp s)
    b (a c) = c := by
  intro f g a b
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single s q =>
    have h : g.comp (f.comp s) = s := ContinuousMap.ext fun t => inv (s t)
    change Finsupp.mapDomain (fun u => g.comp u) (Finsupp.mapDomain (fun v => f.comp v)
      (Finsupp.single s q)) = _
    rw [Finsupp.mapDomain_single,Finsupp.mapDomain_single,h]

lemma push_cycle (c : Chain j (HSpace n)) (hc : IsCycle c) :
    IsCycle (Finsupp.mapDomain
      (fun s => (⟨J,J.continuous⟩ : C(HSpace n,HSpace N)).comp s) c) := by
  cases j with
  | zero => trivial
  | succ m =>
    change boundary m c = 0 at hc
    let K : C(HSpace n,HSpace N) := ⟨J,J.continuous⟩
    let push (a : ℕ) := Finsupp.lmapDomain ℚ ℚ (fun s : Simplex a (HSpace n) => K.comp s)
    change boundary m (push _ c) = 0
    have eq : boundary m (push _ c) = push m (boundary m c) := push_boundary J m c
    rw [eq,hc,map_zero]

lemma image_cycle {X : Set (HSpace n)} {Y : Set (HSpace N)} (jm : MapsTo J X Y)
    {c : Chain j (HSpace n)} (hc : ChainIn X c) (sc : IsSmoothChain c) (zc : IsCycle c) :
    ∃ b : Chain j (HSpace N), ChainIn Y b ∧ IsSmoothChain b ∧ IsCycle b ∧
      b = Finsupp.mapDomain (fun s =>
        (⟨J,J.continuous⟩ : C(HSpace n,HSpace N)).comp s) c ∧
      ∀ α : AmbientForm (HSpace N) j,
        period α b = period (fun z => (α (J z)).compContinuousLinearMap J) c := by
  classical
  let K : C(HSpace n,HSpace N) := ⟨J,J.continuous⟩
  let T := fun s : Simplex j (HSpace n) => K.comp s
  let b := Finsupp.mapDomain T c
  have source (s) (hs : b s ≠ 0) : ∃ t, c t ≠ 0 ∧ T t = s := by
    have mem : s ∈ (Finsupp.mapDomain T c).support := Finsupp.mem_support_iff.mpr hs
    obtain ⟨t,mt,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support mem)
    exact ⟨t,Finsupp.mem_support_iff.mp mt,rfl⟩
  refine ⟨b,?_,?_,push_cycle J c zc,rfl,?_⟩
  · intro s hs y
    obtain ⟨t,ht,rfl⟩ := source s hs
    exact jm (hc t ht y)
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := source s hs
    exact image_smooth J (sc t ht)
  · intro α
    unfold period b
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
    apply Finsupp.sum_congr
    intro s hs
    exact congrArg (fun v => (c s : ℂ) * v)
      (natural_simplex J (sc _ (Finsupp.mem_support_iff.mp hs)) α)

end ChainMaps
end

section
open OMA.S_wp_hodge_conjecture
open Set Filter Function
open scoped BigOperators Topology ContDiff

section Product
variable {n d N r k : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}

lemma split_coordinates (d r : ℕ) :
    ∃ (p : HChartSpace (d+r) →L[ℂ] HChartSpace d)
      (a : HChartSpace d →L[ℂ] HChartSpace (d+r)), LeftInverse p a := by
  let A : HChartSpace (d+r) ≃L[ℂ] HChartSpace d × HChartSpace r :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [HChartSpace])).toContinuousLinearEquiv
  let p := (ContinuousLinearMap.fst ℂ (HChartSpace d) (HChartSpace r)).comp A.toContinuousLinearMap
  let a := A.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ (HChartSpace d) (HChartSpace r))
  refine ⟨p,a,fun x => ?_⟩
  change (A (A.symm (x,0))).1 = x
  rw [A.apply_symm_apply]

variable (e : Fin (n+1) × Fin (r+1) ≃ Fin (N+1))
    (hY : ∀ y, y ∈ Y ↔ ∃ x ∈ X, ∃ v : Fin (r+1) → ℂ, v ≠ 0 ∧
      ∀ i j k l, y (e (i,j),e (k,l)) = x (i,k) * projPt v (j,l))

include hY in
lemma product_maps :
    ∃ (P : HSpace N →L[ℝ] HSpace n) (J : HSpace n →L[ℝ] HSpace N),
      (∀ y i k, P y (i,k) = ∑ j, y (e (i,j),e (k,j))) ∧
      (∀ u : Fin (n+1) → ℂ, J (projPt u) = projPt (fun b => u (e.symm b).1)) ∧
      LeftInverse P J ∧ MapsTo P Y X ∧ MapsTo J X Y := by
  let v : Fin (r+1) → ℂ := fun _ => 1
  have nv : v ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  let J : HSpace n →L[ℝ] HSpace N :=
    ContinuousLinearMap.pi fun p => projPt v ((e.symm p.1).2,(e.symm p.2).2) •
      ContinuousLinearMap.proj (R:=ℝ) ((e.symm p.1).1,(e.symm p.2).1)
  let P : HSpace N →L[ℝ] HSpace n :=
    ContinuousLinearMap.pi fun a => ∑ j,
      ContinuousLinearMap.proj (R:=ℝ) (e (a.1,j),e (a.2,j))
  have pj (x : HSpace n) (i j k l) :
      J x (e (i,j),e (k,l)) = x (i,k) * projPt v (j,l) := by
    simp only [J,ContinuousLinearMap.pi_apply,smul_apply,ContinuousLinearMap.proj_apply,
      e.symm_apply_apply,smul_eq_mul]
    exact mul_comm _ _
  have pp (y : HSpace N) (i k) : P y (i,k) = ∑ j, y (e (i,j),e (k,j)) := by
    simp only [P,ContinuousLinearMap.pi_apply,sum_apply,ContinuousLinearMap.proj_apply]
  refine ⟨P,J,pp,?_,?_,?_,?_⟩
  · intro u
    funext p
    rcases p with ⟨a,b⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective a
    obtain ⟨⟨k,l⟩,rfl⟩ := e.surjective b
    rw [pj]
    simpa only [v,mul_one] using (segre_entry e u v i j k l).symm
  · intro x
    funext p
    rcases p with ⟨i,k⟩
    rw [pp]
    simp only [pj,← Finset.mul_sum,proj_tr nv,mul_one]
  · intro y my
    obtain ⟨x,mx,w,nw,rep⟩ := (hY _).mp my
    suffices P y = x from this.symm ▸ mx
    funext p
    rcases p with ⟨i,k⟩
    rw [pp]
    simp only [rep,← Finset.mul_sum,proj_tr nw,mul_one]
  · intro x mx
    exact (hY _).mpr ⟨x,mx,v,nv,pj x⟩

end Product
end

open Set Function

lemma climb (middle : H1) (productLine : H2) (k : ℕ) (hk : 2 ≤ k) (gap : ℕ) :
    ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → d+gap = 2*k →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) (2*k), OffDiagonalTest X d k ω → period ω c = 0) →
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2*k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2*k+1) (HSpace n), ChainIn X b ∧ boundary (2*k) b = c - a := by
  induction gap with
  | zero =>
    intro n d X hX hd
    rw [Nat.add_zero] at hd
    subst d
    exact middle n k X hX hk
  | succ gap ih =>
    intro n d X hX hd c hc sc zc per
    obtain ⟨N,e,Y,hY,seg,small⟩ := productLine n d X hX
    obtain ⟨P,J,trace,hj,inv,pm,jm⟩ := product_maps e seg
    obtain ⟨p,a,left⟩ := split_coordinates d 1
    obtain ⟨w,hw,sw,zw,ew,nat⟩ := image_cycle J jm hc sc zc
    have diag : ∀ α, OffDiagonalTest Y (d+1) k α → period α w = 0 := by
      intro α test
      rw [nat]
      exact per _ (section_type e J jm hj p a left test)
    obtain ⟨Z,zy,sz,u,hu,zu,b,hb,eq⟩ := ih N (d+1) Y hY (by omega) w hw sw zw diag
    let f : C(HSpace N,HSpace n) := ⟨P,P.continuous⟩
    let π (m : ℕ) := Finsupp.lmapDomain ℚ ℚ (fun s : Simplex m (HSpace N) => f.comp s)
    have act : π (2*k) w = c := by
      rw [ew]
      exact push_left J P inv c
    refine ⟨P '' Z,?_,?_,π _ u,?_,push_cycle P u zu,π _ b,push_in P pm hb,?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact pm (zy hz)
    · have pe : (P : HSpace N → HSpace n) =
          (fun y => fun t => ∑ j : Fin (1+1), y (e (t.1,j),e (t.2,j))) := by
        funext y t
        exact trace y t.1 t.2
      rw [pe]
      exact small k Z zy sz
    · exact push_in P (X := Z) (Y := P '' Z) (fun x hx => Set.mem_image_of_mem P hx) hu
    · have step : boundary (2*k) (π _ b) = π _ (boundary (2*k) b) := push_boundary P _ b
      rw [step,eq,map_sub,act]

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1.H2 := by
  intro middle productLine n d X hX k le low
  exact climb middle productLine k (by omega) (2*k-d) n d X hX (by omega)

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3
