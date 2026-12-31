import OMAStatements.S_oeis_a269642

-- Adapted from the upstream proof of A269642.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/proofs/oeis-a269642.lean
open PowerSeries Finset
open OMA.S_oeis_a269642

abbrev R (x y : ℕ) := y = x + 2 ∨ x = y + 1

lemma V (k : ℕ) : (∑ x ∈ range (k+2), ∑ y ∈ range (k+2), if R x y then 1 else 0 : ℚ) = 2 * k + 1 := by
  induction k with
  | zero => norm_num [sum_range_succ,R,-sum_boole]
  | succ k ih =>
    simp only [sum_range_succ _ (k+2),sum_add_distrib,ih]
    rw [sum_range_succ _ (k+1),sum_range_succ _ (k+1),sum_range_succ _ k,sum_range_succ _ k]
    rw [sum_eq_zero,sum_eq_zero] <;> simp [R] <;> grind

lemma D (k) : (a (k + 1) : ℚ) = k ^ 5 + 10 * k ^ 4 + 34 * k ^ 3 + 58 * k ^ 2 + 44 * k + 12 := by
  let F m (v : Fin (k + 2)) l : ℚ := ∑ x : Fin m → Fin (k + 2), if (l ++ reps (Fin.cons v x : Fin (m + 1) → _)).IsChain fun p c : Fin (k+2) => R p c then 1 else 0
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
  have V := V k
  simp only [sum_range] at V
  have : a (k + 1) = ∑ v, F 4 v [] := by
    rw [a, card_filter]
    push_cast
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    rfl
  clear_value F
  simp [this, show ∀ x, ¬R x x by simp [R], ↓T, fun m r v => P m v [r], L, Z, V, mul_comm _ (k : ℚ), mul_left_comm _ (k : ℚ), add_mul, mul_add, mul_sub, mul_two, sum_add_distrib, ← mul_sum, -sum_boole, -mul_ite, -ite_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269642.main := by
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
