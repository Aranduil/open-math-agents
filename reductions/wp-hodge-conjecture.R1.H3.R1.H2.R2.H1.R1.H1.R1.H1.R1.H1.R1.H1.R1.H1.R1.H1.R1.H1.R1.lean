import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge. Root problem by @Hennyrick.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405628
/-!
Remove the measure from the finite rotation problem. A test chooses
centres and possibly different radii. From every centre, its own open
ball must exclude the other chosen centres. Bound the sum of powers.
No price functions or simultaneous choice of weights occur in H1.

For H2, process ball demands from small to large. Add any deficit at
the centre. On every subset the mass so far is bounded by the value
of a separated family centred there. When adding a new centre, keep
an old certificate outside the new ball and insert the centre. This
gives the same constant, even if labels coincide. Fixed-radius bounds
alone do not control this argument across many scales.
-/
namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
    (∀ (S : Finset (Fin N)) (r : Fin N → ℝ),
      (∀ i ∈ S, t ≤ r i ∧ r i ≤ 1) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i ≤ dist (x i) (x j)) →
      ∑ i ∈ S, r i ^ (2*k) ≤ C) ∧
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
  ∀ (N k : ℕ) (x : Fin N → Fin N → ℝ) (t C : ℝ), 0 < t → t ≤ 1 →
    (∀ (S : Finset (Fin N)) (r : Fin N → ℝ),
      (∀ i ∈ S, t ≤ r i ∧ r i ≤ 1) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i ≤ dist (x i) (x j)) →
      ∑ i ∈ S, r i ^ (2*k) ≤ C) →
    ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ j, w j) ≤ C ∧
      ∀ i r, t ≤ r → r ≤ 1 → r^(2*k) ≤ ∑ j, if dist (x i) (x j) < r then w j else 0

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro geom mass n k X hx hk c hc sm cy off
  obtain ⟨C,hC,h⟩ := geom n k X hx hk c hc sm cy off
  refine ⟨C,hC,fun F hF => ?_⟩
  obtain ⟨η,hη,g⟩ := h F hF
  refine ⟨η,hη,fun t ht le p => ?_⟩
  obtain ⟨N,x,z,sep,hz⟩ := g t ht le p
  obtain ⟨w,nn,bd,lb⟩ := mass N k x t C ht le sep
  exact ⟨N,x,z,w,nn,bd,lb,hz⟩

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
