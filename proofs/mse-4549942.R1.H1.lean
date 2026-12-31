import OMAReductions.R_mse_4549942_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_mse_4549942_R1_H1

open OMA.S_mse_4549942

lemma h1_proof : OMA.R_mse_4549942_R1.H1 := by
  unfold OMA.R_mse_4549942_R1.H1
  intro n hn
  have h1_mem : 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have h_one_le : ∀ i ∈ Finset.range n, 1 ≤ Nat.nth Nat.Prime i := by
    intro i _
    have h := Nat.add_two_le_nth_prime i
    omega
  have h_three_le_p1 : 3 ≤ Nat.nth Nat.Prime 1 := Nat.add_two_le_nth_prime 1
  have h_prod_ge : 3 ≤ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i :=
    le_trans h_three_le_p1 (Finset.single_le_prod' h_one_le h1_mem)
  have hk_gt : 1 < kummer n := by
    dsimp [kummer]
    omega
  refine ⟨hk_gt, ?_⟩
  intro q hq hdvd
  by_contra! hle
  have hcount_le : Nat.count Nat.Prime q ≤ n - 1 := Nat.le_nth_of_count_le hle
  have hcount_mem : Nat.count Nat.Prime q ∈ Finset.range n :=
    Finset.mem_range.mpr (by omega)
  have hdvd_prod : q ∣ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i := by
    have h := Finset.dvd_prod_of_mem (Nat.nth Nat.Prime) hcount_mem
    rwa [Nat.nth_count hq] at h
  have h_eq : (∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) = kummer n + 1 := by
    dsimp [kummer]
    omega
  rw [h_eq] at hdvd_prod
  have hdvd_one : q ∣ 1 := (Nat.dvd_add_right hdvd).mp hdvd_prod
  exact hq.not_dvd_one hdvd_one

end OMA.P_mse_4549942_R1_H1

theorem OMA.solution : OMA.R_mse_4549942_R1.H1 :=
  OMA.P_mse_4549942_R1_H1.h1_proof
