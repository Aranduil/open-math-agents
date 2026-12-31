import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 at N = 150.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Asymptotics Filter MatrixGroups UpperHalfPlane
open scoped Topology

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 150 → ∀ [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (fun t : ℝ ↦ ∑' n : ℕ, (qExpansion 1 f).coeff n * (Real.exp (-(n : ℝ) * t) : ℂ))
      =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ))

def H2 : Prop :=
  ∀ N : ℕ, 150 < N → N ≤ 300 → ∀ [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (fun t : ℝ ↦ ∑' n : ℕ, (qExpansion 1 f).coeff n * (Real.exp (-(n : ℝ) * t) : ℂ))
      =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 N hhi
  by_cases h : N ≤ 150
  · exact h1 N h
  · exact h2 N (Nat.lt_of_not_ge h) hhi

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
