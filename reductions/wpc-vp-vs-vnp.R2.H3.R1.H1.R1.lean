import OMAReductions.R_wpc_vp_vs_vnp_R2_H3_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_wpc_vp_vs_vnp_R2_H3_R1_H1_R1

open OMA.S_wpc_vp_vs_vnp
open scoped Classical

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → ∀ [Fact p.Prime], p ≠ 2 →
    ¬ IsVP (σ := fun n => Fin n × Fin n)
      (fun n => (Matrix.mvPolynomialX (Fin n) (Fin n) (AlgebraicClosure (ZMod p))).permanent)

def H2 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → ∀ [Fact p.Prime], p ≠ 2 →
    ¬ IsVP (σ := fun n => Fin n × Fin n)
      (fun n => (Matrix.mvPolynomialX (Fin n) (Fin n) (AlgebraicClosure (ZMod p))).permanent)

theorem main : H1 → H2 → OMA.R_wpc_vp_vs_vnp_R2_H3_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 150
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_wpc_vp_vs_vnp_R2_H3_R1_H1_R1
