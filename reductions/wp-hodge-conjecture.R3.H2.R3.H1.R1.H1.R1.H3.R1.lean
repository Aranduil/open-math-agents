import OMAReductions.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R3.H2.R3.H1.R1.H1.R1.H3.R1 of step wp-hodge-conjecture.R3.H2.R3.H1.R1.H1.R1.H3
-- Credit: @Zihanbubu

/-!
From a finite obstruction to a supported period.
Original problem #36594. H3 and the coarse/fine comparison idea from #405135.

H1 is the neighborhood retract property for projective algebraic sets.
H2 is the usual singular prism lemma for a homotopy on a subset
(compare A. Hatcher, Algebraic Topology, Section 2.1).
Both are assumptions here. Neither involves period detection.

Separate the inconsistent system linearly and use its witness to build
one singular cycle in a product. Its first component comes from fine
samples retracted to Z. Its second consists of the coarse interpolations
before applying R. Each pair stays in a common ball where R takes values
in X. The homotopy thus compares the two projected cycles. Repeated
vertices and coincidences of simplices are allowed.

Compactness argument adapted from #327251. Coordinates from #399891
and #110080. The finite obstruction calculation is my earlier local
proof for H3 in #405021. The same target appears in #407780.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H3_R1

open OMA.S_wp_hodge_conjecture
open Set Filter Topology Metric

-- Neighborhood retract property, with an ambient continuous extension.
def H1 : Prop :=
  ∀ n Z, ProjAlg n Z → ∃ p : C(HSpace n,HSpace n),
    ∀ z ∈ Z, p z = z ∧ ∀ᶠ y in 𝓝 z, p y ∈ Z

-- The singular prism lemma. No algebraicity, finiteness of a cover,
-- differential forms, or constraints on diameters are involved.
def H2 : Prop :=
  ∀ (E F : Type) [TopologicalSpace E] [TopologicalSpace F]
    (S : Set E) (T : Set F) (k : ℕ) (c : Chain k E),
    ChainIn S c → IsCycle c →
    ∀ (f g : C(E,F)) (H : C(ℝ × E,F)),
    (∀ z ∈ S, H (0,z) = f z ∧ H (1,z) = g z ∧ ∀ t ∈ Icc (0:ℝ) 1, H (t,z) ∈ T) →
    ∃ b : Chain (k+1) F, ChainIn T b ∧ boundary k b =
      (Finsupp.linearCombination ℚ (fun s : Simplex k E => Finsupp.single (f.comp s) (1:ℚ))) c -
      (Finsupp.linearCombination ℚ (fun s : Simplex k E => Finsupp.single (g.comp s) (1:ℚ))) c

variable {n k : ℕ}
noncomputable section

private def bary {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Fin (k+1) → E) : Simplex k E :=
  ⟨fun t => ∑ i, t.val i • x i, by exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).smul continuous_const⟩

private lemma bary_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Fin (k+1) → E} {a : E} {r : ℝ} (h : ∀ i, dist (x i) a < r)
    (t : BarySimplex k) : dist (bary x t) a < r := by
  apply (convex_ball a r).sum_mem (fun i _ => t.property.1 i) t.property.2
  exact fun i _ => h i

private lemma bary_smooth (R : C(HSpace n,HSpace n)) (dr : ∀ m : ℕ, ContDiff ℝ m R)
    (x : Fin (k+1) → HSpace n) : IsSmoothSimplex (R.comp (bary x)) := by
  let g := fun a : Param k => (1 - ∑ i, a i) • x 0 + ∑ i, a i • x i.succ
  refine ⟨R ∘ g,fun m => (dr m).comp (by unfold g; fun_prop),?_⟩
  intro t
  have hs := t.property.2
  rw [Fin.sum_univ_succ] at hs
  change R (g _) = R (∑ i, t.val i • x i)
  rw [Fin.sum_univ_succ]
  simp only [g,show 1 - ∑ i : Fin k, t.val i.succ = t.val 0 by exact sub_eq_iff_eq_add.mpr hs.symm]


private lemma faceMiss (i : Fin (k+2)) (x : BarySimplex k) :
    (stdSimplex.map i.succAbove x).val i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove x.val i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro j hj
  exact (Fin.succAbove_ne _ _ (Finset.mem_filter.mp hj).2).elim

private lemma faceKeep (i : Fin (k+2)) (x : BarySimplex k) (j : Fin (k+1)) :
    (stdSimplex.map i.succAbove x).val (i.succAbove j) = x.val j := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove x.val (i.succAbove j) = _
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Finset.sum_filter]


private lemma bary_face {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Fin (k+2) → E) (i : Fin (k+2)) :
    simplexFace (bary x) i = bary (x ∘ i.succAbove) := by
  ext t
  change (∑ j, (stdSimplex.map i.succAbove t).val j • x j) =
    ∑ j, t.val j • x (i.succAbove j)
  rw [Fin.sum_univ_succAbove _ i]
  simp only [faceMiss,zero_smul,zero_add,faceKeep]

variable {S T E : Type} [TopologicalSpace E]

private def weighted (A : S →₀ ℚ) (s : S → Simplex k E) : Chain k E :=
  ∑ v ∈ A.support, Finsupp.single (s v) (A v)

private lemma occurs {A : S →₀ ℚ} {s : S → Simplex k E}
    {t : Simplex k E} (ht : weighted A s t ≠ 0) : ∃ v ∈ A.support, s v = t := by
  by_contra! h
  apply ht
  rw [weighted,Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => Finsupp.single_eq_of_ne (h i hi).symm

private lemma weightedCycle (A : S →₀ ℚ) (s : S → Simplex (k+1) E)
    (f : S → Fin (k+2) → T) (t : T → Simplex k E)
    (fac : ∀ v i, simplexFace (s v) i = t (f v i))
    (rel : (∑ v ∈ A.support, ∑ i, Finsupp.single (f v i) ((-1:ℚ)^i.val * A v)) = 0) :
    IsCycle (weighted A s) := by
  let P := Finsupp.linearCombination ℚ (fun w => Finsupp.single (t w) (1:ℚ))
  change boundary k _ = 0
  rw [← P.map_zero,← rel,weighted,map_sum,map_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  simp only [P,boundary,Finsupp.linearCombination_single,map_sum,Finset.smul_sum,
    Finsupp.smul_single,smul_eq_mul,one_mul,fac,mul_comm]


set_option maxHeartbeats 1200000 in
private lemma witness :
  ∀ (S F : Type) (m : ℕ) (face : S → Fin m → F) (E : Finset S)
    (u : S → ℚ),
    (¬ ∃ φ : F → ℚ, ∀ s ∈ E,
      (∑ h, (-1 : ℚ)^h.val * φ (face s h)) = u s) →
    ∃ A : S →₀ ℚ, A.support ⊆ E ∧
      (∑ s ∈ A.support, ∑ h, Finsupp.single (face s h)
        ((-1 : ℚ)^h.val * A s)) = 0 ∧
      (∑ s ∈ A.support, A s * u s) ≠ 0 := by
  classical
  intro S F m face E u hn
  let L : (F → ℚ) →ₗ[ℚ] (↥E → ℚ) :=
    { toFun := fun φ s => ∑ h, (-1 : ℚ)^h.val * φ (face s.val h)
      map_add' := by intro φ ψ; ext s; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a φ
        ext s
        simp [Finset.mul_sum, mul_left_comm] }
  have bad : (fun s : ↥E => u s.val) ∉ L.range := by
    rintro ⟨φ,hφ⟩
    exact hn ⟨φ,fun s hs => congrFun hφ ⟨s,hs⟩⟩
  obtain ⟨g,gh,gzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem bad inferInstance
  let e : S → ↥E → ℚ := fun s t => if s = t.val then 1 else 0
  have nz (s) (hs : g (e s) ≠ 0) : s ∈ E := by
    by_contra h
    have hz : e s = 0 := by
      funext t
      have ht : s ≠ t.val := by rintro rfl; exact h t.property
      simp [e,ht]
    exact hs (by rw [hz,map_zero])
  let A : S →₀ ℚ := Finsupp.onFinset E (fun s => g (e s)) nz
  have sub : A.support ⊆ E := fun s hs => nz s (Finsupp.mem_support_iff.mp hs)
  have repr (v : S → ℚ) :
      (∑ s ∈ A.support, A s * v s) = g (fun s : ↥E => v s.val) := by
    rw [Finset.sum_subset sub (fun s _ h => by rw [Finsupp.notMem_support_iff.mp h,zero_mul])]
    have decomp : (fun s : ↥E => v s.val) = ∑ s ∈ E, v s • e s := by
      funext t
      simp [Finset.sum_apply,e,t.property]
    rw [decomp,map_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  refine ⟨A,sub,?_,by rw [repr]; exact gh⟩
  ext x
  let δ : F → ℚ := fun y => if y = x then 1 else 0
  have hk : g (L δ) = 0 := by
    have h : g (L δ) ∈ L.range.map g := ⟨L δ, ⟨δ,rfl⟩,rfl⟩
    rw [gzero] at h
    exact h
  have he := repr (fun s => ∑ h, (-1 : ℚ)^h.val * δ (face s h))
  rw [show (fun s : ↥E => ∑ h, (-1 : ℚ)^h.val * δ (face s.val h)) = L δ from rfl, hk] at he
  rw [Finsupp.finsetSum_apply, Finsupp.zero_apply]
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro s _
  rw [Finsupp.finsetSum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hx : face s h = x
  · simp [δ,hx,mul_comm]
  · simp [δ,hx,Ne.symm hx]

private lemma pushWeighted {D : Type} [TopologicalSpace D] (p : C(E,D))
    (A : S →₀ ℚ) (s : S → Simplex k E) :
    (Finsupp.linearCombination ℚ (fun t : Simplex k E =>
      Finsupp.single (p.comp t) (1:ℚ))) (weighted A s) =
    weighted A (fun v => p.comp (s v)) := by
  simp [weighted,map_sum,Finsupp.linearCombination_single,Finsupp.smul_single]

private lemma real_weighted (A : S →₀ ℚ) (s : S → Simplex k (HSpace n))
    (η : AmbientForm (HSpace n) k) (L : ℝ →ₗ[ℚ] ℚ) :
    L (period η (weighted A s)).re = ∑ v ∈ A.support, A v * L (simplexPeriod η (s v)).re := by
  let U := Finsupp.linearCombination ℚ (fun t : Simplex k (HSpace n) => simplexPeriod η t)
  have eq (c : Chain k (HSpace n)) : period η c = U c := by
    simp only [period,U,Finsupp.linearCombination_apply]
    simp [Finsupp.sum, Rat.smul_def]
  rw [eq,weighted,map_sum,Complex.re_sum,map_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp only [U,Finsupp.linearCombination_single]
  rw [show (A v • simplexPeriod η (s v)).re = A v • (simplexPeriod η (s v)).re by
    simp [Rat.smul_def,Complex.mul_re],map_smul,smul_eq_mul]

private lemma pairedCycle (k l : ℕ) (A : (Fin (k+2) → Fin l) →₀ ℚ)
    (rel : (∑ v ∈ A.support, ∑ i : Fin (k+2),
      Finsupp.single (v ∘ i.succAbove) ((-1:ℚ)^i.val * A v)) = 0)
    (x y : Fin l → HSpace n) (p : C(HSpace n,HSpace n)) :
    IsCycle (weighted A (fun v =>
      (p.comp (bary (x ∘ v))).prodMk (bary (y ∘ v)))) := by
  apply weightedCycle A _ (fun v i => v ∘ i.succAbove)
    (fun v => (p.comp (bary (x ∘ v))).prodMk (bary (y ∘ v))) _ rel
  intro v i
  have hf := bary_face (x ∘ v) i
  have hg := bary_face (y ∘ v) i
  apply ContinuousMap.ext
  intro t
  exact Prod.ext (congrArg p (DFunLike.congr_fun hf t)) (DFunLike.congr_fun hg t)

private lemma imageCycle {D : Type} [TopologicalSpace D] (p : C(E,D))
    (c : Chain (k+1) E) (hc : IsCycle c) :
    IsCycle ((Finsupp.linearCombination ℚ (fun s : Simplex (k+1) E =>
      Finsupp.single (p.comp s) (1:ℚ))) c) := by
  let P := fun j => Finsupp.linearCombination ℚ (fun s : Simplex j E =>
    Finsupp.single (p.comp s) (1:ℚ))
  have eq : (boundary k).comp (P (k+1)) = (P k).comp (boundary k) := by
    apply Finsupp.lhom_ext'
    intro s
    ext a
    simp [P,boundary,Finsupp.linearCombination_single,map_sum,
      Finsupp.smul_single,simplexFace,ContinuousMap.comp_assoc]
  change boundary k (P (k+1) c) = 0
  change boundary k c = 0 at hc
  rw [← LinearMap.comp_apply,eq,LinearMap.comp_apply,hc,map_zero]


-- Use one cycle in the product, not a choice of homology between
-- unrelated fine and coarse triangulations.
set_option maxHeartbeats 490000 in
private lemma realize (prism : H2) {X Z : Set (HSpace n)} (sub : Z ⊆ X)
    {r : ℝ} (R : C(HSpace n,HSpace n)) (sm : ∀ m : ℕ, ContDiff ℝ m R)
    (fix : ∀ x ∈ X, R x = x)
    (near : ∀ x ∈ X, ∀ y, dist y x < 4*r → R y ∈ X)
    (p : C(HSpace n,HSpace n)) {l : ℕ} (x y : Fin l → HSpace n)
    (η : AmbientForm (HSpace n) (k+1)) (L : ℝ →ₗ[ℚ] ℚ)
    (A : (Fin (k+2) → Fin l) →₀ ℚ)
    (rel : (∑ v ∈ A.support, ∑ i : Fin (k+2),
      Finsupp.single (v ∘ i.succAbove) ((-1:ℚ)^i.val * A v)) = 0)
    (nz : (∑ v ∈ A.support, A v * L (simplexPeriod η (R.comp (bary (y ∘ v)))).re) ≠ 0)
    (close : ∀ v ∈ A.support, ∀ t : BarySimplex (k+1),
      p (bary (x ∘ v) t) ∈ Z ∧ ∃ a ∈ X,
        dist (p (bary (x ∘ v) t)) a < 4*r ∧ dist (bary (y ∘ v) t) a < 4*r) :
    ∃ c' : Chain (k+1) (HSpace n), ChainIn Z c' ∧ IsCycle c' ∧
      ∃ c : Chain (k+1) (HSpace n), ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
        (period η c).re ≠ 0 ∧ ∃ b, ChainIn X b ∧ boundary (k+1) b = c' - c := by
  let V := HSpace n
  let S : Set (V × V) := {z | z.1 ∈ Z ∧ ∃ a ∈ X, dist z.1 a < 4*r ∧ dist z.2 a < 4*r}
  let f : C(V × V,V) := ⟨Prod.fst,continuous_fst⟩
  let g : C(V × V,V) := ⟨fun z => R z.2,R.continuous.comp continuous_snd⟩
  let H : C(ℝ × (V × V),V) :=
    ⟨fun z => R ((1-z.1) • z.2.1 + z.1 • z.2.2),by fun_prop⟩
  let s := fun v : Fin (k+2) → Fin l =>
    (p.comp (bary (x ∘ v))).prodMk (bary (y ∘ v))
  have sc : ChainIn S (weighted A s) := by
    intro t ht u
    obtain ⟨v,hv,rfl⟩ := occurs ht
    exact close v hv u
  have ok : ∀ z ∈ S, H (0,z) = f z ∧ H (1,z) = g z ∧
      ∀ t ∈ Icc (0:ℝ) 1, H (t,z) ∈ X := by
    rintro z ⟨hz,a,ha,hf,hg⟩
    refine ⟨by simp [H,f,fix _ (sub hz)],by simp [H,g],?_⟩
    intro t ht
    apply near a ha
    exact convex_ball a (4*r) (show z.1 ∈ ball a (4*r) from hf)
      (show z.2 ∈ ball a (4*r) from hg) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have cyc : IsCycle (weighted A s) := pairedCycle k l A rel x y p
  obtain ⟨b,hb,eq⟩ := prism _ _ S X (k+1) _ sc cyc f g H ok
  have c1 := imageCycle f _ cyc
  have c2 := imageCycle g _ cyc
  rw [pushWeighted,pushWeighted] at eq
  rw [pushWeighted] at c1 c2
  refine ⟨_,?_,c1,_,?_,?_,c2,?_,b,hb,eq⟩
  · intro t ht u
    obtain ⟨v,hv,rfl⟩ := occurs ht
    exact (close v hv u).1
  · intro t ht u
    obtain ⟨v,hv,rfl⟩ := occurs ht
    obtain ⟨a,ha,_,hy⟩ := (close v hv u).2
    exact near _ ha _ hy
  · intro t ht
    obtain ⟨v,_,rfl⟩ := occurs ht
    exact bary_smooth R sm (y ∘ v)
  · intro hz
    have h0 := congrArg L hz
    rw [real_weighted,map_zero] at h0
    exact nz h0


private lemma normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

private lemma eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

private lemma cont_proj {n : ℕ} {z : Fin (n+1) → ℂ} (nz : z ≠ 0) : ContinuousAt projPt z := by
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

private lemma projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']



-- Compactness argument from the R2.H3.R1.H2.R1 reduction.
private lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  exact (cont_proj nz).continuousWithinAt


set_option maxHeartbeats 1100000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1.H3 := by
  classical
  intro retract prism n X Z sub alg k hk η R r hr sm fix near m u _ _ D Dfront L _
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨p,hp⟩ := retract _ _ alg
    let W := {y | p y ∈ Z ∧ dist (p y) y < r}
    have zw : Z ⊆ interior W := by
      intro z hz
      apply mem_interior_iff_mem_nhds.mpr
      have d := (p.continuous.dist continuous_id).continuousAt (x := z)
      exact (hp z hz).2.and (d.eventually (gt_mem_nhds
        (show dist (p z) (id z) < r by simpa [(hp z hz).1] using hr)))
    obtain ⟨d,hd,ws⟩ := (projective_compact alg).exists_thickening_subset_open
      isOpen_interior zw
    refine ⟨thickening (d/2) Z,min r (d/2),isOpen_thickening,
      self_subset_thickening (by positivity) _,by positivity,?_⟩
    rintro ε _ hε l x h hx ⟨hy,fail⟩
    let Y := u ∘ h
    let good := Finset.univ.filter (fun v : Fin (k+2) → Fin l =>
      ∀ i j, dist (x (v i)) (x (v j)) < ε)
    let w := fun v : Fin (k+2) → Fin l =>
      L (simplexPeriod η (R.comp (bary (Y ∘ v)))).re
    obtain ⟨A,ac,rel,nz⟩ := witness _ _ (k+2) (fun v i => v ∘ i.succAbove) good w (by
      rintro ⟨φ,e⟩
      apply fail
      refine ⟨φ,?_⟩
      intro v hv
      have eq : D (h ∘ v) = R.comp (bary (Y ∘ v)) :=
        ContinuousMap.ext (fun t => Dfront _ t)
      rw [eq]
      exact e _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩))
    refine realize prism sub R sm fix near p x Y η L A rel nz ?_
    intro v hv t
    have fine := (Finset.mem_filter.mp (ac hv)).2
    let a := x (v 0)
    let b := bary (x ∘ v) t
    have ba : dist b a < ε := bary_near (fun i => fine i 0) t
    obtain ⟨z,hz,az⟩ := mem_thickening_iff.mp (hx (v 0)).2
    have he := lt_min_iff.mp hε
    have bz : dist b z < d :=
      (dist_triangle b a z).trans_lt (by change dist a z < d/2 at az; linarith [he.2])
    have hit : b ∈ W := interior_subset (ws (mem_thickening_iff.mpr ⟨z,hz,bz⟩))
    refine ⟨hit.1,a,(hx (v 0)).1,?_,?_⟩
    · exact (dist_triangle (p b) b a).trans_lt (by linarith [hit.2,he.1])
    · refine bary_near (x := Y ∘ v) (a := a) (r := 4*r) (fun i => ?_) t
      exact (dist_triangle (Y (v i)) (x (v i)) a).trans_lt
        (by have h1 : dist (Y (v i)) (x (v i)) < r := hy (v i)
            have h2 : dist (x (v i)) a < ε := fine i 0
            linarith [he.1])


end
end OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H3_R1
