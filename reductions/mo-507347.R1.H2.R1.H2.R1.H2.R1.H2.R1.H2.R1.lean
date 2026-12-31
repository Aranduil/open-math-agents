import OMAReductions.R_mo_507347_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_mo_507347_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Set Filter Topology

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → ∀ F:ℝ→ℝ, AnalyticOnNhd ℝ F (Ici 0) →
    (∀ t:ℝ, 0≤t → Summable (fun n => OMA.S_mo_507347.term k n t) →
      F t=1+2*(k:ℝ)*∑' n, OMA.S_mo_507347.term k n t) →
    ∀ S:Finset ℝ, (∀ t:ℝ, t∈S ↔ 0<t ∧ t*deriv F t=F t) → ∀ t∈S, 0≤F t

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → ∀ F:ℝ→ℝ, AnalyticOnNhd ℝ F (Ici 0) →
    (∀ t:ℝ, 0≤t → Summable (fun n => OMA.S_mo_507347.term k n t) →
      F t=1+2*(k:ℝ)*∑' n, OMA.S_mo_507347.term k n t) →
    ∀ S:Finset ℝ, (∀ t:ℝ, t∈S ↔ 0<t ∧ t*deriv F t=F t) → ∀ t∈S, 0≤F t

theorem main : H1 → H2 → OMA.R_mo_507347_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_mo_507347_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
