import OMAReductions.R_Erdos323_erdos_323_variants_k_gt_2_R1

/-!
Split tail 6 ≤ k at k = 306.
-/

namespace OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → k ≤ 306 → Asymptotics.IsLittleO Filter.atTop (fun x : ℕ => (Erdos323.f k k x : ℝ))
      (fun x : ℕ => (x : ℝ))

def H2 : Prop :=
  ∀ k : ℕ, 306 < k → Asymptotics.IsLittleO Filter.atTop (fun x : ℕ => (Erdos323.f k k x : ℝ))
      (fun x : ℕ => (x : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 306
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1_H2_R1
