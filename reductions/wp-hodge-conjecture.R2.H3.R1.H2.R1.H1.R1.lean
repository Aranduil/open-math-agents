import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R1

/-!
# Sample matrices and retracted simplices

Credit: @William7743. For the Hodge conjecture as formalized by
@Hennyrick, using the chart criterion in PR 327251. The input is H1
of the reduction R2.H3.R1.H2.R1.

A common bound on the cost of interpolation is fixed before the
tolerance. Tables are tested by scalar linear combinations. The
monomial columns may have unbounded degrees. The factor of one half
per letter gives a Lipschitz bound independent of these degrees.
The table supplies values at finitely many points. A finite list
of arbitrary monomial columns tests their consistency. The bounds
also control approximate overlaps at the sphere.

The chains in H1 are finite weighted lists of ordered tuples. They
must cancel under formal face deletion. The cochain is evaluated
on the retraction of each affine simplex. No bound on coefficients
or total volume is used. Tuples whose first vertex misses the
table are charged the power 2k of their radius. The volume estimate
below works simultaneously for every distance projection.

H1, existence of the geometric data, is open. H2 is finite
interpolation with error, by extending functionals on the graph of
the moment map. H3 concerns metric control of tubular retraction.
The latter two are independent of Hodge classes.
-/

noncomputable section
open OMA.S_wp_hodge_conjecture Set Metric MeasureTheory
open scoped BigOperators Classical ENNReal
namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R1_H1_R1

/-- Finite moment tests and approximate concentration for a nonzero pairing. -/
def H1 : Prop :=
  ∀ n d X, SmoothProj n d X →
  ∀ k j : ℕ, 3 ≤ k → k+2 ≤ j → j+1 ≤ d → j+1 ≤ 2*k → j+1 ≤ n →
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y, Y ⊆ X ∧ SmallSupport n (j+1) Y ∧
    ∃ a : Chain (2*k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b, ChainIn X b ∧ boundary (2*k) b = c - a) →
  ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, L c ≠ 0 →
    (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) →
    ∀ (R : C(HSpace n,HSpace n)) (C τ : ℝ), 0 < C → 0 < τ →
    (∀ x ∈ X, R x = x) →
    (∀ x ∈ X, ∀ y, dist y x < τ → R y ∈ X ∧ dist (R y) x ≤ C * dist y x) →
    ∃ (N : ℕ) (B : ℝ), 0 < B ∧
    ∀ δ : ℝ, 0 < δ → ∀ D : Finset (Fin j → ℂ), (∀ x ∈ D, ‖x‖ ≤ 1) →
    ∃ (m : ℕ) (x : Fin m → Fin j → ℂ) (v : Fin N → Fin m → Fin (n+1) → ℂ)
      (W : Finset (List (Fin j))),
      (∀ t, ‖x t‖ ≤ 1) ∧ (∀ y ∈ D, ∃ t, x t = y) ∧
      (∀ i t, 5/4 ≤ ‖v i t‖ ∧ ‖v i t‖ ≤ 7/4) ∧
      (∀ i t, ‖x t‖ = 1 → ∃ l s, ∃ b : ℂ,
        ‖x s‖ ≤ 1/2 ∧ ‖b‖ ≤ 2 ∧ dist (v i t) (b • v l s) < δ) ∧
      (∀ i q, ∀ a : Fin m → ℂ, ‖∑ t, a t * v i t q‖ ≤ B *
        ‖((fun w : ↥W => ∑ t, a t * (w.val.map (fun r => x t r / 2)).prod),
          (δ : ℂ) • a)‖) ∧
      ∃ (l : ℕ) (P : Fin l → HSpace n)
        (A : (Fin (2*k+1) → Fin l) →₀ ℚ)
        (r : (Fin (2*k+1) → Fin l) → ℝ),
        (∀ i, P i ∈ X) ∧
        (∑ s ∈ A.support, ∑ h : Fin (2*k+1),
          Finsupp.single (s ∘ h.succAbove) ((-1 : ℚ)^h.val * A s)) = 0 ∧
        (∑ s ∈ A.support, A s * L (Finsupp.single
          (R.comp ⟨fun t : BarySimplex (2*k) => ∑ h, t.val h • P (s h),
            continuous_finsetSum _ fun h _ =>
            ((continuous_apply h).comp continuous_subtype_val).smul continuous_const⟩) 1)) ≠ 0 ∧
        (∀ s ∈ A.support, 0 < r s ∧ r s < δ ∧
          ∀ h, dist (P (s h)) (P (s 0)) ≤ r s) ∧
        (∑ s ∈ A.support, if ∃ i t, dist (P (s 0)) (projPt (v i t)) < δ
          then 0 else (r s)^(2*k)) < δ

/-- Interpolation from a finite family of moments, with a cost
independent of the sample count, the dictionary and its degrees. -/
def H2 : Prop :=
  ∀ (j m : ℕ) (W : Finset (List (Fin j))) (x : Fin m → Fin j → ℂ)
    (v : Fin m → ℂ) (B δ : ℝ), 0 < B → 0 < δ →
    (∀ a : Fin m → ℂ, ‖∑ t, a t * v t‖ ≤ B *
      ‖((fun w : ↥W => ∑ t, a t * (w.val.map (fun i => x t i / 2)).prod),
        (δ : ℂ) • a)‖) →
    ∃ g : (Fin j → ℂ) → ℂ, (∀ x, AnalyticAt ℂ g x) ∧
      (∀ y z, ‖y‖ ≤ 1 → ‖z‖ ≤ 1 → dist (g y) (g z) ≤ B * dist y z) ∧
      ∀ t, dist (g (x t)) (v t) ≤ B * δ

/-- Uniform metric control on an ambient retraction near the variety. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∃ (R : C(HSpace n,HSpace n)) (C τ : ℝ), 0 < C ∧ 0 < τ ∧
    (∀ x ∈ X, R x = x) ∧
    ∀ x ∈ X, ∀ y, dist y x < τ → R y ∈ X ∧ dist (R y) x ≤ C * dist y x

lemma fitCharts (fit : H2) {j m N n : ℕ} (W : Finset (List (Fin j)))
    (x : Fin m → Fin j → ℂ) (v : Fin N → Fin m → Fin (n+1) → ℂ)
    {B δ : ℝ} (hb : 0 < B) (hd : 0 < δ)
    (test : ∀ i q, ∀ a : Fin m → ℂ, ‖∑ t, a t * v i t q‖ ≤ B *
      ‖((fun w : ↥W => ∑ t, a t * (w.val.map (fun r => x t r / 2)).prod),
        (δ : ℂ) • a)‖) :
    ∃ g : Fin N → (Fin j → ℂ) → Fin (n+1) → ℂ,
      (∀ i y q, AnalyticAt ℂ (fun z => g i z q) y) ∧
      (∀ i y z, ‖y‖ ≤ 1 → ‖z‖ ≤ 1 → dist (g i y) (g i z) ≤ B * dist y z) ∧
      ∀ i t, dist (g i (x t)) (v i t) ≤ B * δ := by
  choose f ha hl hs using fun i q =>
    fit j m W x (fun t => v i t q) B δ hb hd (test i q)
  refine ⟨fun i y q => f i q y,fun i y q => ha i q y,?_,?_⟩
  · intro i y z hy hz
    exact (dist_pi_le_iff (by positivity)).mpr (fun q => hl i q y z hy hz)
  · intro i t
    exact (dist_pi_le_iff (by positivity)).mpr (fun q => hs i q t)

lemma ballAndSphere (j : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ D : Finset (Fin j → ℂ), (∀ x ∈ D, ‖x‖ ≤ 1) ∧
      (∀ y, ‖y‖ ≤ 1 → ∃ x ∈ D, dist y x < δ) ∧
      (∀ y, ‖y‖ = 1 → ∃ x ∈ D, ‖x‖ = 1 ∧ dist y x < δ) := by
  classical
  obtain ⟨S,hS,fS,cS⟩ := (isCompact_closedBall (0 : Fin j → ℂ) 1).finite_cover_balls hd
  obtain ⟨T,hT,fT,cT⟩ := (isCompact_sphere (0 : Fin j → ℂ) 1).finite_cover_balls hd
  have normT (x) (hx : x ∈ T) : ‖x‖ = 1 := by
    simpa only [mem_sphere,dist_zero_right] using hT hx
  refine ⟨fS.toFinset ∪ fT.toFinset,?_,?_,?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with a|a
    · simpa only [mem_closedBall,dist_zero_right] using hS (fS.mem_toFinset.mp a)
    · exact (normT x (fT.mem_toFinset.mp a)).le
  · intro y hy
    obtain ⟨x,hx,r⟩ := Set.mem_iUnion₂.mp
      (cS (show y ∈ closedBall 0 1 by simpa only [mem_closedBall,dist_zero_right] using hy))
    exact ⟨x,Finset.mem_union_left _ (fS.mem_toFinset.mpr hx),r⟩
  · intro y hy
    obtain ⟨x,hx,r⟩ := Set.mem_iUnion₂.mp
      (cT (show y ∈ sphere 0 1 by simpa only [mem_sphere,dist_zero_right] using hy))
    exact ⟨x,Finset.mem_union_right _ (fT.mem_toFinset.mpr hx),normT x hx,r⟩

lemma coverage {j m N n : ℕ} (x : Fin m → Fin j → ℂ)
    (v : Fin N → Fin m → Fin (n+1) → ℂ)
    (g : Fin N → (Fin j → ℂ) → Fin (n+1) → ℂ)
    {B δ ε : ℝ} (hb : 0 < B) (hsmall : 2*(B*δ) ≤ 1/4)
    (hglue : (4*B+1)*δ ≤ ε) (hx : ∀ t, ‖x t‖ ≤ 1)
    (ballnet : ∀ y, ‖y‖ ≤ 1 → ∃ t, dist y (x t) < δ)
    (sphnet : ∀ y, ‖y‖ = 1 → ∃ t, ‖x t‖ = 1 ∧ dist y (x t) < δ)
    (hv : ∀ i t, 5/4 ≤ ‖v i t‖ ∧ ‖v i t‖ ≤ 7/4)
    (links : ∀ i t, ‖x t‖ = 1 → ∃ l s, ∃ b : ℂ,
      ‖x s‖ ≤ 1/2 ∧ ‖b‖ ≤ 2 ∧ dist (v i t) (b • v l s) < δ)
    (lip : ∀ i y z, ‖y‖ ≤ 1 → ‖z‖ ≤ 1 → dist (g i y) (g i z) ≤ B * dist y z)
    (fit : ∀ i t, dist (g i (x t)) (v i t) ≤ B * δ) :
    (∀ i y, ‖y‖ ≤ 1 → 1 ≤ ‖g i y‖ ∧ ‖g i y‖ ≤ 2) ∧
    (∀ i y, ‖y‖ = 1 → ∃ l z, ∃ b : ℂ,
      ‖z‖ ≤ 1/2 ∧ ‖b‖ ≤ 2 ∧ dist (g i y) (b • g l z) < ε) := by
  have near (i t y) (hy : ‖y‖ ≤ 1) (hit : dist y (x t) < δ) :
      dist (g i y) (v i t) ≤ 2*(B*δ) := by
    apply (dist_triangle _ (g i (x t)) _).trans
    rw [two_mul]
    exact add_le_add ((lip i y _ hy (hx t)).trans (mul_le_mul_of_nonneg_left hit.le hb.le))
      (fit i t)
  constructor
  · intro i y hy
    obtain ⟨t,hit⟩ := ballnet y hy
    have hn := (near i t y hy hit).trans hsmall
    rw [dist_eq_norm] at hn
    obtain ⟨h1,h2⟩ := abs_le.mp ((abs_norm_sub_norm_le (g i y) (v i t)).trans hn)
    obtain ⟨lo,hi⟩ := hv i t
    constructor <;> linarith
  · intro i y hy
    obtain ⟨t,ht,hit⟩ := sphnet y hy
    obtain ⟨l,s,b,hs,hb',hle⟩ := links i t ht
    refine ⟨l,x s,b,hs,hb',?_⟩
    have last : dist (b • v l s) (b • g l (x s)) ≤ 2 * (B*δ) := by
      rw [dist_smul₀,dist_comm (v l s)]
      exact mul_le_mul hb' (fit l s) dist_nonneg (by norm_num)
    apply (dist_triangle4 _ (v i t) (b • v l s) _).trans_lt
    linarith [near i t y hy.le hit]

lemma projectDist (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ > (0:ℝ), ∀ u v : Fin (n+1) → ℂ,
      1 ≤ ‖u‖ → ‖u‖ ≤ 2 → 1 ≤ ‖v‖ → ‖v‖ ≤ 2 →
      dist u v < ρ → dist (projPt u) (projPt v) < ε := by
  let S : Set (Fin (n+1) → ℂ) := closedBall 0 2 ∩ {z | 1 ≤ ‖z‖}
  have hs : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have h : ContinuousOn projPt S := by
    intro z hz
    have nz : z ≠ 0 := by
      have h1 : 1 ≤ ‖z‖ := hz.2
      intro e
      norm_num [e] at h1
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro a
    exact ((continuous_apply a.1).mul (continuous_apply a.2).star).continuousAt.div
      (continuous_finsetSum _ (fun i _ =>
        (continuous_apply i).mul (continuous_apply i).star)).continuousAt
      (OMA.R_wp_hodge_conjecture_R2.normSum_ne_zero' nz)
  obtain ⟨ρ,hρ,ho⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous h) ε he
  refine ⟨ρ,hρ,fun u v hu lu hv lv => ho u ⟨?_,hu⟩ v ⟨?_,hv⟩⟩
  · simpa only [mem_closedBall,dist_zero_right] using lu
  · simpa only [mem_closedBall,dist_zero_right] using lv

lemma weightedFace {n l p : ℕ} (P : Fin l → HSpace n)
    (s : Fin (p+2) → Fin l) (a : Fin (p+2)) (z : BarySimplex p) :
    (∑ h, (_root_.stdSimplex.map a.succAbove z).val h • P (s h)) =
     ∑ t, z.val t • P (s (a.succAbove t)) := by
  classical
  change (∑ h, FunOnFinite.linearMap ℝ ℝ a.succAbove z.val h • P (s h)) = _
  simp only [ FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  rw [← Finset.sum_fiberwise Finset.univ a.succAbove
    (fun t => z.val t • P (s (a.succAbove t)))]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun t ht => ?_
  rw [(Finset.mem_filter.mp ht).2]

lemma baryBound {n l p : ℕ} (P : Fin l → HSpace n) (s : Fin (p+1) → Fin l)
    (r : ℝ) (hr : ∀ h, dist (P (s h)) (P (s 0)) ≤ r) (z : BarySimplex p) :
    dist (∑ h, z.val h • P (s h)) (P (s 0)) ≤ r := by
  have eq : (∑ h, z.val h • P (s h)) - P (s 0) =
      ∑ h, z.val h • (P (s h) - P (s 0)) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,z.property.2,one_smul]
  rw [dist_eq_norm,eq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ h, z.val h * r := by
      refine Finset.sum_le_sum fun h _ => ?_
      rw [norm_smul, Real.norm_of_nonneg (z.property.1 h), ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hr h) (z.property.1 h)
    _ = r := by rw [← Finset.sum_mul,z.property.2,one_mul]

lemma realizeCycles {n l : ℕ}
    (S : ∀ p : ℕ, (Fin (p+1) → Fin l) → Simplex p (HSpace n))
    (hf : ∀ (p : ℕ) (s : Fin (p+2) → Fin l) (i : Fin (p+2)),
      simplexFace (S (p+1) s) i = S p (s ∘ i.succAbove))
    (p : ℕ) (A : (Fin (p+1) → Fin l) →₀ ℚ)
    (ha : (∑ s ∈ A.support, ∑ i : Fin (p+1),
      Finsupp.single (s ∘ i.succAbove) ((-1 : ℚ)^i.val * A s)) = 0) :
    IsCycle (∑ s ∈ A.support, Finsupp.single (S p s) (A s)) := by
  cases p with
  | zero => trivial
  | succ p =>
    have h := congrArg
      (Finsupp.linearCombination ℚ (fun t => Finsupp.single (S p t) (1:ℚ))) ha
    simp only [map_sum,map_zero,Finsupp.linearCombination_single,
      Finsupp.smul_single,smul_eq_mul,mul_one] at h
    change boundary p _ = 0
    simp only [boundary,map_sum,Finsupp.linearCombination_single,
      Finset.smul_sum,Finsupp.smul_single,hf,smul_eq_mul]
    simpa only [mul_comm] using h

lemma wordWitness {n l p : ℕ} (A : (Fin (p+1) → Fin l) →₀ ℚ)
    (S : (Fin (p+1) → Fin l) → Simplex p (HSpace n)) (σ : Simplex p (HSpace n))
    (hs : σ ∈ (∑ s ∈ A.support, Finsupp.single (S s) (A s)).support) :
    ∃ s ∈ A.support, S s = σ := by
  classical
  by_contra! h
  apply (Finsupp.mem_support_iff.mp hs)
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun s os => Finsupp.single_eq_of_ne (h s os).symm

lemma wordValue {n l p : ℕ} (A : (Fin (p+1) → Fin l) →₀ ℚ)
    (S : (Fin (p+1) → Fin l) → Simplex p (HSpace n))
    (L : Chain p (HSpace n) →ₗ[ℚ] ℚ) :
    L (∑ s ∈ A.support, Finsupp.single (S s) (A s)) =
    ∑ s ∈ A.support, A s * L (Finsupp.single (S s) 1) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← smul_eq_mul,← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one]

lemma imageEstimate {m n : ℕ} {ι : Type} (S : Finset ι)
    (c : ι → HSpace n) (r : ι → ℝ) (hr : ∀ i ∈ S, 0 ≤ r i)
    {E : Set (HSpace n)} {C : ℝ} (hc : 0 < C)
    (cover : ∀ y ∈ E, ∃ i ∈ S, dist y (c i) ≤ C * r i)
    (u : Fin (m+1) → HSpace n) :
    volume ((fun z (i : Fin m) => dist (u i.succ) z - dist (u 0) z) '' E) ≤
      ENNReal.ofReal ((4*C)^m * ∑ i ∈ S, (r i)^m) := by
  let π := fun z (i : Fin m) => dist (u i.succ) z - dist (u 0) z
  let V := fun i => closedBall (π (c i)) (2 * (C*r i))
  have h : π '' E ⊆ ⋃ i ∈ S, V i := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨i,hi,di⟩ := cover y hy
    have nn := hr i hi
    refine mem_iUnion₂.mpr ⟨i,hi,mem_closedBall.mpr ((dist_pi_le_iff (by positivity)).mpr ?_)⟩
    intro t
    refine (dist_sub_sub_le (dist (u t.succ) y) (dist (u 0) y)
      (dist (u t.succ) (c i)) (dist (u 0) (c i))).trans ?_
    rw [two_mul]
    exact add_le_add ((dist_dist_dist_le_right (u t.succ) y (c i)).trans di)
      ((dist_dist_dist_le_right (u 0) y (c i)).trans di)
  refine (measure_mono h).trans ((measure_biUnion_finset_le S V).trans ?_)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i hi => by
    have h0 := hr i hi
    positivity)]
  refine Finset.sum_le_sum fun i hi => le_of_eq ?_
  have h0 := hr i hi
  dsimp [V]
  rw [volume_pi_closedBall _ (by positivity)]
  simp only [Real.volume_closedBall, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity),← mul_pow,
    show 2 * (2 * (C*r i)) = 4*C*r i by ring]

lemma tolerances (p : ℕ) {B C τ ε ρ : ℝ} (hb : 0 < B) (hc : 0 < C)
    (ht : 0 < τ) (he : 0 < ε) (hu : 0 < ρ) :
    ∃ δ > (0 : ℝ), δ < τ ∧ 2*(B*δ) ≤ 1/4 ∧ (4*B+1)*δ ≤ ε ∧
      B*δ < ρ ∧ C*δ + δ + ε/2 ≤ ε ∧ (4*C)^p*δ ≤ ε := by
  obtain ⟨δ,hd,h⟩ := exists_between (show (0:ℝ) <
    min τ (min ((1/4)/(2*B)) (min (ε/(4*B+1))
      (min (ρ/B) (min ((ε/2)/(C+1)) (ε/(4*C)^p))))) by positivity)
  simp only [lt_min_iff] at h
  obtain ⟨t,a,b,u,c,g⟩ := h
  refine ⟨δ,hd,t,?_,((lt_div_iff₀' (by positivity)).mp b).le,(lt_div_iff₀' hb).mp u,
    ?_,((lt_div_iff₀' (by positivity)).mp g).le⟩
  · rw [← mul_assoc]
    exact ((lt_div_iff₀' (by positivity)).mp a).le
  · linarith [(lt_div_iff₀' (by positivity)).mp c]

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R1.H1 := by
  classical
  intro data fit tube n d X hX k j hk hj hd hk' hn c ic sc cc off ys L nz closed
  obtain ⟨R,C,τ,hc,ht,fix,near⟩ := tube n d X hX
  obtain ⟨N,B,hb,sample⟩ :=
    data n d X hX k j hk hj hd hk' hn c ic sc cc off ys L nz closed R C τ hc ht fix near
  obtain ⟨d₀,dense⟩ := TopologicalSpace.exists_dense_seq (HSpace n)
  refine ⟨d₀,N,dense,fun ε he K => ?_⟩
  obtain ⟨ρ,hρ,control⟩ := projectDist n (half_pos he)
  obtain ⟨δ,hδ,dt,small,glue,tiny,moved,cost⟩ := tolerances (2*k) hb hc ht he hρ
  obtain ⟨D,hD,inside,shell⟩ := ballAndSphere j hδ
  obtain ⟨m,x,v,W,hx,Dx,hv,links,test,l,P,A,r,hP,faces,evalA,radius,total⟩ :=
    sample δ hδ D hD
  obtain ⟨g,analytic,lip,table⟩ := fitCharts fit W x v hb hδ test
  have ballnet (y : Fin j → ℂ) (hy : ‖y‖ ≤ 1) : ∃ t, dist y (x t) < δ := by
    obtain ⟨z,hz,h⟩ := inside y hy
    obtain ⟨t,rfl⟩ := Dx z hz
    exact ⟨t,h⟩
  have sphnet (y : Fin j → ℂ) (hy : ‖y‖ = 1) :
      ∃ t, ‖x t‖ = 1 ∧ dist y (x t) < δ := by
    obtain ⟨z,hz,heq,h⟩ := shell y hy
    obtain ⟨t,rfl⟩ := Dx z hz
    exact ⟨t,heq,h⟩
  obtain ⟨bounds,jump⟩ := coverage x v g hb small glue hx ballnet sphnet hv links lip table
  refine ⟨g,fun i y _ q => analytic i y q,bounds,jump,?_⟩
  let S : ∀ p : ℕ, (Fin (p+1) → Fin l) → Simplex p (HSpace n) :=
    fun p s => R.comp ⟨fun z : BarySimplex p => ∑ h, z.val h • P (s h),
      continuous_finsetSum _ fun h _ =>
        ((continuous_apply h).comp continuous_subtype_val).smul continuous_const⟩
  have compat (p : ℕ) (s : Fin (p+2) → Fin l) (i : Fin (p+2)) :
      simplexFace (S (p+1) s) i = S p (s ∘ i.succAbove) := by
    apply ContinuousMap.ext
    intro z
    exact congrArg R (weightedFace P s i z)
  let a := ∑ s ∈ A.support, Finsupp.single (S (2*k) s) (A s)
  have lands (s) (hs : s ∈ A.support) (z : BarySimplex (2*k)) :
      S (2*k) s z ∈ X ∧ dist (S (2*k) s z) (P (s 0)) ≤ C * r s := by
    obtain ⟨_,rd,rh⟩ := radius s hs
    have ha := baryBound P s (r s) rh z
    obtain ⟨hit,bnd⟩ := near _ (hP (s 0)) _ (ha.trans_lt (rd.trans dt))
    exact ⟨hit,bnd.trans (mul_le_mul_of_nonneg_left ha hc.le)⟩
  refine ⟨a,?_,realizeCycles S compat (2*k) A faces,?_,?_⟩
  · intro σ hσ z
    obtain ⟨s,hs,rfl⟩ := wordWitness A (S (2*k)) σ (Finsupp.mem_support_iff.mpr hσ)
    exact (lands s hs z).1
  · dsimp only [a]
    rw [wordValue A (S (2*k)) L]
    exact evalA
  dsimp only
  intro f _
  let bad := A.support.filter fun s => ¬ ∃ i t, dist (P (s 0)) (projPt (v i t)) < δ
  have tot : (∑ s ∈ bad, (r s)^(2*k)) < δ := by
    simpa only [bad,Finset.sum_filter,ite_not] using total
  have low : (4*C)^(2*k) * (∑ s ∈ bad, (r s)^(2*k)) < ε :=
    (mul_lt_mul_of_pos_left tot (by positivity : 0 < (4*C)^(2*k))).trans_le cost
  refine lt_of_le_of_lt
    (imageEstimate bad (fun s => P (s 0)) r
      (fun s hs => (radius s (Finset.mem_filter.mp hs).1).1.le) hc ?_
      (fun t => d₀ (f t))) ((ENNReal.ofReal_lt_ofReal_iff he).mpr low)
  rintro y ⟨hy,away⟩
  obtain ⟨σ,isig,z,rfl⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨s,hs,rfl⟩ := wordWitness A (S (2*k)) σ isig
  obtain ⟨positive,rd,_⟩ := radius s hs
  have distP := (lands s hs z).2
  refine ⟨s,Finset.mem_filter.mpr ⟨hs,?_⟩,distP⟩
  rintro ⟨i,t,close⟩
  apply away
  refine ⟨i,x t,hx t,?_⟩
  obtain ⟨lo,hi⟩ := bounds i _ (hx t)
  obtain ⟨ll,ul⟩ := hv i t
  have proj := control (v i t) (g i (x t)) (by linarith) (by linarith) lo hi
    ((dist_comm _ _).trans_lt ((table i t).trans_lt tiny))
  apply (dist_triangle4 _ (P (s 0)) (projPt (v i t)) _).trans_lt
  exact (add_lt_add (add_lt_add (distP.trans_lt (mul_lt_mul_of_pos_left rd hc)) close)
    proj).trans_le moved

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R1_H1_R1
