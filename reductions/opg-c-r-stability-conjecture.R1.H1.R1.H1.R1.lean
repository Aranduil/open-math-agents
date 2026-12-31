import OMAReductions.R_opg_c_r_stability_conjecture_R1_H1_R1

/-!
Bisect H1 at d = 150.
-/

namespace OMA.R_opg_c_r_stability_conjecture_R1_H1_R1_H1_R1

open OMA.S_opg_c_r_stability_conjecture Manifold
open scoped ContDiff Manifold

def H1 : Prop :=
  ∀ d e : ℕ, d ≤ 150 → 1 ≤ d → d + 1 ≤ e →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [Nonempty M] [ChartedSpace (Space d) M] [IsManifold (Model d) ∞ M],
      ∀ (A : AmbientModel d e M) (f : Diffeomorphism d M 1),
        IsStructurallyStable A f →
        closure (periodic f.equiv) = nonwandering f.equiv ∧
        UniformlyHyperbolic A f (nonwandering f.equiv)

def H2 : Prop :=
  ∀ d e : ℕ, 150 < d → d ≤ 300 → 1 ≤ d → d + 1 ≤ e →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [Nonempty M] [ChartedSpace (Space d) M] [IsManifold (Model d) ∞ M],
      ∀ (A : AmbientModel d e M) (f : Diffeomorphism d M 1),
        IsStructurallyStable A f →
        closure (periodic f.equiv) = nonwandering f.equiv ∧
        UniformlyHyperbolic A f (nonwandering f.equiv)

theorem main : H1 → H2 → OMA.R_opg_c_r_stability_conjecture_R1_H1_R1.H1 := by
  intro h1 h2 d e hhi
  by_cases h : d ≤ 150
  · exact h1 d e h
  · exact h2 d e (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_c_r_stability_conjecture_R1_H1_R1_H1_R1
