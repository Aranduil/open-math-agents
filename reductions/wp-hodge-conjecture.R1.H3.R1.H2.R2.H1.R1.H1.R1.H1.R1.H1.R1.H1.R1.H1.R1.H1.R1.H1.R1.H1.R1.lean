import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge. Root problem by @Hennyrick.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/413572
/-!
The cloud now needs one cover at the current resolution, regardless of how
many auxiliary labels the rotation tests use. Require only a radial upper
bound on the chart distances, with the same additive mesh error as for the
inverse bound. No forward estimate between noncentral points is needed.

H2 turns the one cover into all variable-radius packing inequalities at
once. Enlarge the finite challenge before receiving the cloud. Chart points
near zero then force enough cover centres inside each half-radius ball.
These allocations are disjoint even when the radii differ.
-/
namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
    ∃ (N : ℕ) (x : Fin N → Fin N → ℝ) (z : Fin N → E),
    (∃ T : Finset (Fin N), T.card * t^(2*k) ≤ C ∧
      ∀ i, ∃ j ∈ T, dist (x i) (x j) ≤ t/8) ∧
    (∀ i, (∑ j, z i j * star (z i j)) = 1 ∧ projPt (z i) ∈ X) ∧
    (∀ β ∈ F, ∃ i, η ≤ ‖β (projPt (z i))‖) ∧
    (∀ i j, ‖z i - z j‖ ≤ dist (x i) (x j) + t) ∧
    ∀ i, ∃ φ : D → Fin N, φ 0 = i ∧
      let b := fun u => ∑ j, star (z i j) * z (φ u) j
      let g := fun u => (b u)⁻¹ • z (φ u)
      (∀ u ∈ p, u ∈ ball 0 6 → dist (x i) (x (φ u)) ≤ C * ‖u‖ + t) ∧
      (∀ u ∈ p, u ∈ ball 0 6 → 1 ≤ C * ‖b u‖) ∧
      (∀ u ∈ p, u ∈ ball 0 6 → ∀ v ∈ p, v ∈ ball 0 6 →
        ‖u-v‖ ≤ C * dist (x (φ u)) (x (φ v)) + t) ∧
      ∀ u ∈ p, u ∈ ball 0 5 → ∀ h : D, u+h ∈ p → u+Complex.I • h ∈ p →
        t/2 ≤ ‖h‖ → ‖h‖ ≤ t →
        ‖g (u + Complex.I • h) - g u - Complex.I • (g (u+h)-g u)‖ ≤ C*t^2

def H2 : Prop :=
  ∀ (k : ℕ) (t C : ℝ), 0 < t → 1 ≤ C →
  let D := Fin k → ℂ
  ∃ q : Finset D, (∀ u ∈ q, u ∈ ball 0 6) ∧
    ∀ (N : ℕ) (x : Fin N → Fin N → ℝ) (T : Finset (Fin N)),
      (∀ i, ∃ j ∈ T, dist (x i) (x j) ≤ t/8) →
      (∀ i, ∃ φ : D → Fin N, φ 0 = i ∧
        (∀ u ∈ q, dist (x i) (x (φ u)) ≤ C * ‖u‖ + t) ∧
        ∀ u ∈ q, ∀ v ∈ q, ‖u-v‖ ≤ C * dist (x (φ u)) (x (φ v)) + t) →
      ∀ (S : Finset (Fin N)) (r : Fin N → ℝ),
        (∀ i ∈ S, t ≤ r i ∧ r i ≤ 1) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i ≤ dist (x i) (x j)) →
        ∑ i ∈ S, r i ^ (2*k) ≤ (24*C^2)^(2*k) * (T.card * t^(2*k))

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro geom count n k X hx hk c hc sm cy off
  obtain ⟨C,hC,h⟩ := geom n k X hx hk c hc sm cy off
  let K := (24*C^2)^(2*k) * C
  have hCK : C ≤ K := le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (by nlinarith))
  refine ⟨K,hC.trans hCK,fun F hF => ?_⟩
  obtain ⟨η,hη,g⟩ := h F hF
  refine ⟨η,hη,fun t ht le p => ?_⟩
  obtain ⟨q,hq,pack⟩ := count k t C ht hC
  obtain ⟨N,x,z,⟨T,bT,cov⟩,hz,hFz,lift,chart⟩ := g t ht le (p ∪ q)
  refine ⟨N,x,z,?_,hz,hFz,lift,?_⟩
  · have H := pack N x T cov (fun i => by
      obtain ⟨φ,e,up,_,lo,_⟩ := chart i
      exact ⟨φ,e,fun u hu => up u (Finset.mem_union_right _ hu) (hq u hu),
        fun u hu v hv => lo u (Finset.mem_union_right _ hu) (hq u hu) v
          (Finset.mem_union_right _ hv) (hq v hv)⟩)
    exact fun S r a b => (H S r a b).trans (mul_le_mul_of_nonneg_left bT (by positivity))
  · intro i
    obtain ⟨φ,e,_,b,lo,rot⟩ := chart i
    refine ⟨φ,e,?_,?_,?_⟩
    · exact fun u hu bu => (b u (Finset.mem_union_left _ hu) bu).trans
        (mul_le_mul_of_nonneg_right hCK (norm_nonneg _))
    · exact fun u hu bu v hv bv => (lo u (Finset.mem_union_left _ hu) bu v
        (Finset.mem_union_left _ hv) bv).trans (by gcongr)
    · exact fun u hu bu v hv hw a d => (rot u (Finset.mem_union_left _ hu) bu v
        (Finset.mem_union_left _ hv) (Finset.mem_union_left _ hw) a d).trans (by gcongr)

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
