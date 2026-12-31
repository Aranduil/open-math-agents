import OMAStatements.S_oeis_a269779

-- Adapted from the upstream proof of A269779.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/proofs/oeis-a269779.lean
open PowerSeries Finset
open OMA.S_oeis_a269779

abbrev R {n} (x y : Fin (n + 1)) := y ≠ x + 1

set_option maxHeartbeats 650000 in
lemma D (k) : (a (k + 1) : ℚ) = (k + 1) ^ 2 * (k + 2) * (k ^ 4 + 10 * k ^ 3 + 39 * k ^ 2 + 62 * k + 33) := by
  let F m (v : Fin (k + 2)) l : ℚ := ∑ x : Fin m → Fin (k + 2), if (l ++ reps (Fin.cons v x : Fin (m + 1) → _)).IsChain R then 1 else 0
  have P m v l : F (m + 1) v l = ∑ y, F m y l - F m v l + F m v (l ++ [v]) := by
    have J x : reps (Fin.cons v x : Fin (m + 2) → _) = if v = x 0 then v :: reps x else reps x := by
      simp [reps, List.finRange_succ, List.filterMap_map, List.filterMap_cons]
      split_ifs <;> simp_all
    change ∑ _, _ = _
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type, ← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ (F m · l) (mem_univ v), add_comm, add_sub_cancel_left]
    congr 1
    · refine sum_congr rfl fun y h => ?_
      simp [F, Fin.consEquiv, J, (ne_of_mem_erase h).symm]
    simp [F, Fin.consEquiv, J]
  have T m l : ∑ v, F (m + 1) v l = (k + 1) * ∑ v, F m v l + ∑ v, F m v (l ++ [v]) := by
    simp [P, sum_add_distrib]
    ring
  have L m r v : F m v [r, v] = (if R r v then 1 else 0) * F m v [v] := by
    simp [F, ite_and, mul_sum, -sum_boole]
    split_ifs <;> simp
  have Z v : F 0 v [] = 1 ∧ ∀ r, F 0 v [r] = 1 := by simp [F, reps]
  have V (x : Fin (k + 2)) : (∑ y, if R x y then 1 else 0 : ℚ) = k + 1 := by
    rw [sum_boole]
    simp [filter_ne', card_erase_of_mem]
  simp [-sum_boole] at V
  have : a (k + 1) = ∑ v, F 6 v [] := by
    rw [a, card_filter]
    push_cast
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    rfl
  clear_value F
  simp [this, show ∀ x : Fin (k + 2), R x x by simp [R], ↓T, fun m r v => P m v [r], L, Z, V, mul_comm _ (k : ℚ), mul_left_comm _ (k : ℚ), add_mul, mul_add, mul_sub, mul_two, sum_add_distrib, ← mul_sum, -sum_boole, -mul_ite, -ite_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269779.main := by
  refine ⟨?_,fun n h => ?_⟩
  · have D := D
    generalize a = f at *
    ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
      simp [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',D] <;> ring
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
  qify
  simp [D]
  ring
