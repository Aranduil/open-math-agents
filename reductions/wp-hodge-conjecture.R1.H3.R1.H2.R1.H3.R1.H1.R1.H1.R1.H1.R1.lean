import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-!
# One weighted singular cycle per accuracy

Instead of playing an adaptive game or testing weak convergence against
products, look for ordinary homologous cycles with small incidence cost.
Only simplices whose first vertex fails an incidence threshold pay
anything. Their cost is the absolute coefficient times the product of
the 2k successive edge lengths. This can be much smaller than diameter
to the power 2k. The cycle and the normalized detector may change with
the accuracy. No bound on the total mass and no regularity of the
cycles are assumed.

H1 is the remaining geometric problem. H2 turns a possibly large
homology into a filling at precisely the scale of its boundary. H3
normalizes the vertex image at controlled cost. Coning recursively at
the first vertex keeps the incidence weight fixed, kills every positive
face and gives the discrete differential along consecutive edges.
Compactness freezes the detector. The surviving normalized simplices
retain their bases, so the parent weak tests hold with no exceptional
atoms. All deletion error has gone into the approximation tolerance.

Credit: @Hennyrick (statement), @AnilAlapati and @jimmyvosika (upper
range), @William7743 (finite mesh), @drdedge (weak approximation).
-/

open OMA.S_wp_hodge_conjecture Filter
open scoped Topology

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, d ≤ 2*k → k+2 ≤ d →
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
  let E := HSpace n
  let j := 2*k
  let U := Fin (k+1) → Fin (n+1) → ℂ
  ∃ (m s : ℕ) (P : Fin s → Fin m → Fin (k+1) × Fin (n+1))
  (v : U) (B : ℝ),
  let Q := fun (w : Fin s → ℂ) (A : U) =>
  ∑ i, w i * ∏ l, A (P i l).1 (P i l).2
  let test := fun (x : E) (A : U) =>
  fun row col => A row col - ∑ h, A row h * x (h,col)
  let z := fun (σ : Simplex j E) (i : Fin (j+1)) => σ (_root_.stdSimplex.vertex i)
  ∀ F : Finset U, ∀ τ > (0:ℝ),
  ∃ (w : Fin s → ℂ) (r : Chain j E), ‖w‖ ≤ B ∧ Q w v = 1 ∧
    ChainIn X r ∧ IsCycle r ∧ (∃ e, ChainIn X e ∧ boundary j e = c - r) ∧
    (∀ σ, r σ ≠ 0 → ∀ x y, dist (σ x) (σ y) < τ) ∧
    (∑ σ ∈ r.support with τ ≤ ∑ A ∈ F, ‖Q w (test (z σ 0) A)‖,
      |(r σ : ℝ)| * ∏ i : Fin j, dist (z σ i.succ) (z σ i.castSucc)) < τ

def H2 : Prop :=
  ∀ (E : Type) [MetricSpace E] (X : Set E) (j : ℕ), 0 < j →
  ∀ ε > (0:ℝ), ∀ c : Chain j E, ChainIn X c → IsCycle c →
  (∀ σ, c σ ≠ 0 → ∀ x y, dist (σ x) (σ y) < ε) →
  (∃ e, ChainIn X e ∧ boundary j e = c) →
  ∃ b, ChainIn X b ∧ boundary j b = c ∧
    ∀ σ, b σ ≠ 0 → ∀ x y, dist (σ x) (σ y) < ε

def H3 : Prop :=
  ∀ (E : Type) [MetricSpace E] (X : Set E) (j : ℕ), 0 < j →
  ∀ ε > (0:ℝ), ∀ u r : Chain j E,
  ChainIn X r → IsCycle r →
  (∀ σ, r σ ≠ 0 → ∀ x y, dist (σ x) (σ y) < ε) →
  (∃ e, ChainIn X e ∧ boundary j e = u - r ∧
    ∀ σ, e σ ≠ 0 → ∀ x y, dist (σ x) (σ y) < ε) →
  ∀ p : E → ℝ, (∀ x, 0 ≤ p x) →
  ∀ η > (0:ℝ),
  let z := fun (σ : Simplex j E) (i : Fin (j+1)) => σ (_root_.stdSimplex.vertex i)
  let v := Finsupp.linearCombination ℚ (fun σ => Finsupp.single (z σ) (1 : ℚ)) u
  ∃ (N : ℕ) (a : Fin N → ℝ) (x : Fin N → Fin (j+1) → E)
    (M : ℕ) (b : Fin M → ℝ) (t : Fin M → Fin (j+2) → E),
    (∀ h, (∀ i, x h i ∈ X) ∧ p (x h 0) < η) ∧
    (∀ h, (∀ i, t h i ∈ X) ∧ ∀ i l, dist (t h i) (t h l) < ε) ∧
    ∀ L > (0:ℝ), ∀ f : Fin (j+1) → E → ℝ,
      (∀ i, (∀ y ∈ X, |f i y| ≤ 1) ∧
        ∀ y ∈ X, ∀ z ∈ X, |f i y - f i z| ≤ L * dist y z) →
      |(∑ z ∈ v.support, (v z : ℝ) * ∏ i, f i (z i)) -
       (∑ h, b h * ∑ i : Fin (j+2), (-1 : ℝ)^i.val *
          ∏ l, f l (t h (i.succAbove l))) -
       (∑ h, a h * f 0 (x h 0) * ∏ i : Fin j,
          (f i.succ (x h i.succ) - f i.succ (x h 0)))| * η ≤
      L^j * ∑ σ ∈ r.support, |(r σ : ℝ)| *
        (∏ i : Fin j, dist (z σ i.succ) (z σ i.castSucc)) * p (z σ 0)

lemma fixedDetector {E W : Type} [MetricSpace E] [MetricSpace W]
    {X : Set E} {K : Set W} (cx : IsCompact X) (ck : IsCompact K)
    (p : W → E → ℝ) (cp : Continuous fun z : W × E => p z.1 z.2)
    (run : W → ℝ → Prop) (avail : ∀ t > (0:ℝ), ∃ w ∈ K, run w t)
    {η : ℝ} (hp : 0 < η) :
    ∃ w ∈ K, ∃ a > (0:ℝ), ∀ t > (0:ℝ), ∃ r > (0:ℝ), r < t ∧
      ∃ z, run z r ∧ ∀ x ∈ X, p z x < η/2 → ∀ y ∈ X, dist y x < a → p w y < η := by
  let u := fun n : ℕ => (1 : ℝ)/(n+1)
  have up (n) : 0 < u n := by unfold u; positivity
  choose v hv rv using fun n => avail (u n) (up n)
  obtain ⟨w,hw,φ,mono,lim⟩ := ck.tendsto_subseq hv
  obtain ⟨a,ha,test⟩ := Metric.uniformContinuousOn_iff.mp
    ((ck.prod cx).uniformContinuousOn_of_continuous cp.continuousOn) _ (half_pos hp)
  refine ⟨w,hw,a,ha,?_⟩
  intro t ht
  have small : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,hn,eq⟩ := (((small.comp mono.tendsto_atTop).eventually_lt_const ht).and
    (Metric.tendsto_nhds.mp lim a ha)).exists
  refine ⟨u (φ n),up _,hn,v (φ n),rv _,?_⟩
  intro x hx low y hy near
  have h := test (w,y) ⟨hw,hy⟩ (v (φ n),x) ⟨hv _,hx⟩
    (by rw [Prod.dist_eq]; exact max_lt (by rw [dist_comm]; exact eq) near)
  change dist (p w y) (p (v (φ n)) x) < η/2 at h
  rw [Real.dist_eq] at h
  linarith [(abs_lt.mp h).2]

lemma difference {E : Type} [MetricSpace E] {j : ℕ} {X : Set E}
    {u r c : Chain j E} {ε : ℝ} (hu : ChainIn X u) (cu : IsCycle u)
    (eu : ∃ b, ChainIn X b ∧ boundary j b = c - u)
    (su : ∀ σ, u σ ≠ 0 → ∀ x y, dist (σ x) (σ y) < ε)
    (hr : ChainIn X r) (cr : IsCycle r) (er : ∃ b, ChainIn X b ∧ boundary j b = c - r)
    (sr : ∀ σ, r σ ≠ 0 → ∀ x y, dist (σ x) (σ y) < ε) :
    ChainIn X (u-r) ∧ IsCycle (u-r) ∧
    (∀ σ, (u-r) σ ≠ 0 → ∀ x y, dist (σ x) (σ y) < ε) ∧
    (∃ b, ChainIn X b ∧ boundary j b = u - r) := by
  have support {I : Type} {x y : I →₀ ℚ} {i} (h : (x-y) i ≠ 0) :
      x i ≠ 0 ∨ y i ≠ 0 := by
    by_contra! e
    exact h (by rw [Finsupp.sub_apply,e.1,e.2,sub_zero])
  refine ⟨fun σ h => (support h).elim (hu σ) (hr σ),?_,
    fun σ h => (support h).elim (su σ) (sr σ),?_⟩
  · cases j with
    | zero => trivial
    | succ k =>
      change boundary k u = 0 at cu
      change boundary k r = 0 at cr
      change boundary k (u-r) = 0
      rw [map_sub,cu,cr,sub_zero]
  · obtain ⟨e,he,de⟩ := eu
    obtain ⟨b,hb,db⟩ := er
    exact ⟨b-e,fun σ h => (support h).elim (hb σ) (he σ),by rw [map_sub,de,db]; abel⟩


theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  classical
  intro geom fill normalize n d X hx k dk kd c hc hs cy ho E j U V
  obtain ⟨m,s,P,v,B,solve⟩ := geom n d X hx k dk kd c hc hs cy ho
  refine ⟨m,s,P,v,B,?_⟩
  intro Q test ε hε F η hη
  let K := Metric.closedBall (0 : Fin s → ℂ) B ∩ {w | Q w v = 1}
  have ck : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_eq (by unfold Q; fun_prop) continuous_const)
  have cx := OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1.projective_compact hx.1
  let p := fun w x => ∑ A ∈ F, ‖Q w (test x A)‖
  have cp : Continuous (fun z : (Fin s → ℂ) × E => p z.1 z.2) := by
    unfold p Q test
    fun_prop
  let y := fun (σ : Simplex j E) (i : Fin (j+1)) => σ (_root_.stdSimplex.vertex i)
  let run := fun w τ => ∃ r : Chain j E, ChainIn X r ∧ IsCycle r ∧
    (∃ e, ChainIn X e ∧ boundary j e = c - r) ∧
    (∀ σ, r σ ≠ 0 → ∀ x y, dist (σ x) (σ y) < τ) ∧
    (∑ σ ∈ r.support with τ ≤ p w (y σ 0),
      |(r σ : ℝ)| * ∏ i : Fin j, dist (y σ i.succ) (y σ i.castSucc)) < τ
  have avail : ∀ τ > (0:ℝ), ∃ w ∈ K, run w τ := by
    intro τ ht
    obtain ⟨w,r,b,q,h⟩ := solve F τ ht
    exact ⟨w,⟨by simpa [Metric.mem_closedBall] using b,q⟩,r,h⟩
  obtain ⟨w,hw,a,ha,go⟩ := fixedDetector cx ck p cp run avail hη
  let δ := min (ε/8) (a/2)
  have le : δ ≤ ε/8 := min_le_left _ _
  refine ⟨δ,by unfold δ; positivity,le,?_⟩
  intro u hu cu eu mesh
  let W := fun T : Finset (Fin s → ℂ) => ∀ r ∈ T, ‖∑ i, w i * r i‖ < η
  refine ⟨W,by simp [W],?_⟩
  intro T yes
  refine ⟨⟨w,by simpa [Metric.mem_closedBall] using hw.1,hw.2,yes⟩,?_⟩
  intro _ good L hl _ ζ hζ
  let C : ℝ := L^j
  have pc : 0 < C := by unfold C; positivity
  obtain ⟨τ,_,ht,z,⟨r,hr,cr,er,sr,cost⟩,near⟩ :=
    go (min (ε/2) (min (η/2) (ζ/C))) (by positivity)
  obtain ⟨t1,t2⟩ := lt_min_iff.mp ht
  obtain ⟨t3,t4⟩ := lt_min_iff.mp t2
  have sm : ∀ σ, r σ ≠ 0 → ∀ x y, dist (σ x) (σ y) < ε/2 :=
    fun σ h x y => (sr σ h x y).trans t1
  obtain ⟨h,cc,dd,ee⟩ := difference hu cu eu
    (fun σ h x y => (mesh σ h x y).trans_le (show δ ≤ ε/2 by linarith)) hr cr er sm
  have hj : 0 < j := by unfold j; omega
  have b := fill E X j hj _ (half_pos hε) _ h cc dd ee
  let charge := fun q => if τ ≤ p z q then (1 : ℝ) else 0
  have nn : ∀ x, 0 ≤ charge x := by intro x; unfold charge; split <;> norm_num
  have low (q) (hq : charge q < 1) : p z q < η/2 := by
    apply lt_trans _ t3
    exact lt_of_not_ge (fun h => by simp [charge,h] at hq)
  obtain ⟨N,α,x,M,β,t,xs,small,read⟩ :=
    normalize E X j hj _ (half_pos hε) u r hr cr sm b _ nn _ one_pos
  refine ⟨N,α,x,∅,M,β,t,fun i => (xs i).1,?_,by simpa using hζ,small,?_⟩
  · intro i _ q hq close A hA row hrow
    rcases Finset.mem_insert.mp hrow with rfl|old
    · have d0 : δ ≤ a/2 := min_le_right _ _
      exact lt_of_le_of_lt (Finset.single_le_sum
        (f := fun D => ‖Q w (test q D)‖) (fun _ _ => norm_nonneg _) hA)
        (near _ ((xs i).1 0) (low _ (xs i).2) q hq (by linarith))
    · exact yes row old
  · intro f _ hf
    have bound := read L hl f hf
    rw [mul_one] at bound
    apply lt_of_le_of_lt bound
    rw [mul_comm (L^j)]
    rw [Finset.sum_filter] at cost
    simp only [charge,mul_ite,mul_one,mul_zero]
    exact (lt_div_iff₀ pc).mp (cost.trans t4)

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
