import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
-- Credit: @drdedge

/-!
A one-scale, finite test for the approximate complex rotation step.

H1 tests one annulus of increments on an arbitrary finite list of points.
The cloud and every response may depend on that list. Each constraint uses
only the values at the listed points, so extending the labelling off the
list is immaterial. The mesh and annulus use the same scale.

H2 is a uniform interpolation theorem independent of cycles and geometry.
It chooses a finite panel and a rounding rule before seeing any response.
Second differences along a ray accumulate quadratically. Two compactness
steps remove the dependence on the panel and on the scale respectively.
-/
namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture Metric
def H1 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (2*k) X → 2 ≤ k →
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ α, OffDiagonalTest X (2*k) k α → period α c = 0) →
  ∃ C : ℝ, 1 ≤ C ∧
  ∀ F : Finset (AmbientForm (HSpace n) (2*k)), (∀ β ∈ F,
    (∀ z ∈ X, ‖β z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r β) ∧
    (∀ (U : Set (HChartSpace (2*k))) (g : HChartSpace (2*k) → (Fin (n+1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let Q := fun v => projPt (g v)
          let D := fderiv ℝ Q u
          ∀ v : Fin (2*k+1) → HChartSpace (2*k),
            extDeriv β (Q u) (fun i => D (v i)) = 0) ∧ period β c ≠ 0) →
  let E := Fin (n+1) → ℂ
  let D := Fin k → ℂ
  ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ p : Finset D,
    ∃ (N : ℕ) (x : Fin N → Fin N → ℝ) (z : Fin N → E) (w : Fin N → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ j, w j) ≤ C ∧
    (∀ i r, t ≤ r → r ≤ 1 → r^(2*k) ≤ ∑ j, if dist (x i) (x j) < r then w j else 0) ∧
    (∀ i, (∑ j, z i j * star (z i j)) = 1 ∧ projPt (z i) ∈ X) ∧
    (∀ β ∈ F, ∃ i, η ≤ ‖β (projPt (z i))‖) ∧
    (∀ i j, ‖z i - z j‖ ≤ dist (x i) (x j) + t) ∧
    ∀ i, ∃ φ : D → Fin N, φ 0 = i ∧
      let b := fun u => ∑ j, star (z i j) * z (φ u) j
      let g := fun u => (b u)⁻¹ • z (φ u)
      (∀ u ∈ p, u ∈ ball 0 6 → 1 ≤ C * ‖b u‖) ∧
      (∀ u ∈ p, u ∈ ball 0 6 → ∀ v ∈ p, v ∈ ball 0 6 →
        ‖u-v‖ ≤ C * dist (x (φ u)) (x (φ v)) + t) ∧
      ∀ u ∈ p, u ∈ ball 0 5 → ∀ h : D, u+h ∈ p → u+Complex.I • h ∈ p →
        t/2 ≤ ‖h‖ → ‖h‖ ≤ t →
        ‖g (u + Complex.I • h) - g u - Complex.I • (g (u+h)-g u)‖ ≤ C*t^2

def H2 : Prop :=
  ∀ (n k : ℕ) (C δ : ℝ), 1 ≤ C → 0 < δ →
  let E := Fin (n+1) → ℂ
  let D := Fin k → ℂ
  ∃ (t : ℝ) (p : Finset D) (a : D → D), 0 < t ∧ t ≤ 1 ∧ t ≤ δ ∧ a 0 = 0 ∧
    (∀ x ∈ ball 0 5, a x ∈ p ∧ a x ∈ ball 0 6) ∧
    (∀ x ∈ ball 0 5, ∀ y ∈ ball 0 5, ‖x-y‖ + 2*t ≤ 2*‖a x - a y‖ + δ) ∧
    ∀ g : D → E,
      ((∀ x ∈ p, x ∈ ball 0 6 → ‖g x‖ ≤ C) ∧
        ∀ x ∈ p, x ∈ ball 0 5 → ∀ v : D, x+v ∈ p → x+Complex.I • v ∈ p →
          t/2 ≤ ‖v‖ → ‖v‖ ≤ t →
          ‖g (x+Complex.I • v) - g x - Complex.I • (g (x+v)-g x)‖ ≤ C*t^2) →
      ∀ x ∈ ball 0 4, ∀ h : D, ‖h‖ ≤ 1 →
        ‖g (a (x+Complex.I • h)) - g (a x) -
          Complex.I • (g (a (x+h))-g (a x))‖ ≤ 2*C*‖h‖^2 + δ

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro samples interpolate n k X smooth pk c inside sc cyc diagonal
  let E := Fin (n+1) → ℂ
  let D := Fin k → ℂ
  obtain ⟨C,pc,geometry⟩ := samples n k X smooth pk c inside sc cyc diagonal
  have c0 : 0 ≤ C := by linarith
  refine ⟨2*C,by linarith,?_⟩
  intro F tests
  obtain ⟨η,pη,maps⟩ := geometry F tests
  refine ⟨η,pη,?_⟩
  intro δ pd
  obtain ⟨t,p,a,pt,st,td,az,ha,apart,transfer⟩ := interpolate n k C δ pc pd
  obtain ⟨N,x,z,w,nonneg,total,mass,unit,detect,lift,responses⟩ := maps t pt st p
  refine ⟨N,x,z,w,nonneg,by linarith,fun i r h => mass i r (td.trans h),unit,detect,
    fun i j => (lift i j).trans (add_le_add_right td _),?_⟩
  intro i
  obtain ⟨φ,hφ,strong,sep,cr⟩ := responses i
  let b := fun u => ∑ j, star (z i j) * z (φ u) j
  let g : D → E := fun u => (b u)⁻¹ • z (φ u)
  have bound (u : D) (hu : u ∈ p) (bu : u ∈ ball 0 6) : ‖g u‖ ≤ C := by
    unfold g
    rw [norm_smul,norm_inv]
    have pos : 0 < ‖b u‖ := pos_of_mul_pos_right
      (lt_of_lt_of_le zero_lt_one (strong u hu bu)) c0
    have normz := OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.unit_lift (unit (φ u)).1
    exact (mul_le_of_le_one_right (by positivity) normz).trans
      ((inv_le_iff_one_le_mul₀ pos).mpr (strong u hu bu))
  refine ⟨φ ∘ a,by simp [az,hφ],?_,?_,transfer g ⟨bound,cr⟩⟩
  · intro u hu
    exact (strong _ (ha u hu).1 (ha u hu).2).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · intro u hu v hv
    have r := sep _ (ha u hu).1 (ha u hu).2 _ (ha v hv).1 (ha v hv).2
    simp only [Function.comp_apply]
    linarith only [r,apart u hu v hv]
end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
