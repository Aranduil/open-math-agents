import OMAReductions.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R3.H2.R3.H1.R1.H1.R1.H1.R1.H2.R1 of step wp-hodge-conjecture.R3.H2.R3.H1.R1.H1.R1.H1.R1.H2
-- Credit: @Zihanbubu

namespace OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1

/-!
# Average volume and deletion-resistant obstructions

The pointwise determinant test of #419971 must hold on every ordered
tuple in the sample. Here only the mean absolute determinant for iid
uniform draws has to be small. A detection hypothesis with slack is
needed: a fixed positive proportion of the sample may be discarded at
the spatial scale in question. The proportion may deteriorate as the
mesh changes. It is independent of the volume tolerance.

H1 is a finite-dimensional pruning theorem. An approach is to dominate
all linear forms on the rows by their empirical L1 norm times a common
weight of bounded total mass. Discard the large weights and average the
determinant one row at a time. This avoids a union bound over tuples,
whose number grows with the sample size.
-/

open OMA.S_wp_hodge_conjecture
open MvPolynomial (eval)
open scoped BigOperators Matrix Classical

def H1 : Prop :=
  ∀ (a : ℕ) (ρ δ : ℝ), 0 < ρ → 0 < δ →
    ∃ γ : ℝ, 0 < γ ∧ ∀ (l : ℕ) (u : Fin l → Fin a → ℂ), 0 < l →
      (∑ f : Fin a → Fin l, ‖(Matrix.of fun i j => u (f i) j).det‖) < γ * (l:ℝ)^a →
      ∃ S : Finset (Fin l), (((Sᶜ).card : ℕ) : ℝ) ≤ ρ * l ∧
        ∀ f : Fin a → Fin l, (∀ i, f i ∈ S) →
          ‖(Matrix.of fun i j => u (f i) j).det‖ < δ

def H2 : Prop :=
  ∀ n s k X, let V := HSpace n; 1 ≤ k → k ≤ s → SmoothProj n (s+1) X →
  ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω, OffDiagonalTest X (s+1) k ω → period ω c = 0) →
  let W := HChartSpace (s+1)
  ∀ η : AmbientForm V (2*k),
  ((∀ r : ℕ, ContDiff ℝ r η) ∧
    ∀ (U : Set W) g,
      HolLiftInto X U g → ∀ u ∈ U,
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f u
        (∀ v : Fin (2*k+1) → W,
          extDeriv η (f u) (D ∘ v) = 0) ∧
        ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → W,
          η (f u) (fun j => D (z • v j)) =
            (z^k * (star z)^k) * η (f u) (D ∘ v)) →
  (∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → ∃ q : ℚ, (q : ℝ) = (period η v).re) →
  0 < (period η c).re →
  (∀ Y ⊆ X, SmoothProj n s Y →
    ∀ v, ChainIn Y v → IsSmoothChain v → IsCycle v → (period η v).re = 0) →
  ∀ (R : C(V,V)) r, 0 < r →
    (∀ m : ℕ, ContDiff ℝ m R) → (∀ x ∈ X, R x = x) →
    (∀ x ∈ X, ∀ y, dist y x < 4*r → R y ∈ X) →
  ∀ (m : ℕ) (u : Fin m → V), (∀ i, u i ∈ X) →
    (∀ x ∈ X, ∃ i, dist (u i) x < r) →
  ∀ D : (Fin (2*k+1) → Fin m) → Simplex (2*k) V,
    (∀ v t, D v t = R (∑ i, t.val i • u (v i))) →
  ∀ L : ℝ →ₗ[ℚ] ℚ, L 1 = 1 →
  ∃ C : ℕ, ∀ e a : ℕ, C * (e+1)^s < a →
  ∀ P : Fin a → MvPolynomial (Fin (n+1)) ℂ, (∀ j, (P j).IsHomogeneous e) →
  ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ γ : ℝ, 0 < γ →
    ∃ (l : ℕ) (z : Fin l → (Fin (n+1) → ℂ)) (h : Fin l → Fin m),
      0 < l ∧ (∀ i, ‖z i‖ = 1 ∧ projPt (z i) ∈ X) ∧
      (∑ f : Fin a → Fin l, ‖(Matrix.of fun i j => eval (z (f i)) (P j)).det‖) <
        γ * (l:ℝ)^a ∧
      (∀ i, dist (u (h i)) (projPt (z i)) < r) ∧
      ∀ S : Finset (Fin l), (((Sᶜ).card : ℕ) : ℝ) ≤ ρ * l →
      ¬ ∃ A : (Fin (2*k) → ↥S) → ℚ,
        ∀ v : Fin (2*k+1) → ↥S,
        (∀ i j, dist (projPt (z (v i))) (projPt (z (v j))) < ε) →
          (∑ i : Fin (2*k+1), (-1:ℚ)^i.val * A (v ∘ i.succAbove)) =
            L (simplexPeriod η (D (fun i => h (v i)))).re

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H1_R1.H2 := by
  intro prune robust n s k X hk hks sm c hc hsm hcy hoff η hη hq hpos hy
    R r hr hR hrx hball m u hu hcover D hD L hL
  obtain ⟨C,hC⟩ := robust n s k X hk hks sm c hc hsm hcy hoff η hη hq hpos hy
    R r hr hR hrx hball m u hu hcover D hD L hL
  refine ⟨C,?_⟩
  intro e a large P homog ε δ hε hδ
  obtain ⟨ρ,hρ,cert⟩ := hC e a large P homog ε hε
  obtain ⟨γ,hγ,select⟩ := prune a ρ δ hρ hδ
  obtain ⟨l,z,h,hl,hz,avg,near,fail⟩ := cert γ hγ
  obtain ⟨S,loss,all⟩ := select l (fun i j => eval (z i) (P j)) hl avg
  let E := Fintype.equivFin ↥S
  refine ⟨_,fun i => z (E.symm i),fun i => h (E.symm i),
    fun _ => hz _,fun f => all (fun i => E.symm (f i)) (fun i => (E.symm (f i)).property),
    fun _ => near _,?_⟩
  rintro ⟨A,ok⟩
  apply fail S loss
  refine ⟨fun w => A (E ∘ w),fun v hv => ?_⟩
  have near' : ∀ i j, dist (projPt (z (E.symm (E (v i)))))
      (projPt (z (E.symm (E (v j))))) < ε := by simpa only [Equiv.symm_apply_apply] using hv
  have eq := ok (E ∘ v) near'
  simpa only [Function.comp_def,Equiv.symm_apply_apply] using eq

end OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1
