import OMAStatements.S_oeis_a269413

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dfc91c14495a3b0eb3560ca247df43c827244542/proofs/oeis-a269413.lean
-- Adapted from the upstream proof of A269413.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/proofs/oeis-a269413.lean
open PowerSeries Finset
open OMA.S_oeis_a269413

lemma V (N : ℕ) : (∑ x ∈ range N, ∑ y ∈ range N, if x > y then 1 else 0 : ℚ) = N * (N - 1) / 2 ∧ (∑ x ∈ range N, ∑ y ∈ range N, (if x > y then 1 else 0) * ∑ z ∈ range N, if y > z then 1 else 0 : ℚ) = N * (N - 1) * (N - 2) / 6 := by
  have h (f : ℕ → ℚ) x (p : x ∈ range N) : ∑ y ∈ range N, (if x > y then 1 else 0) * f y = ∑ y ∈ range x, f y := by
    simp [← sum_filter]
    congr! 1
    grind
  have g x (p : x ∈ range N) : (∑ y ∈ range N, if x > y then 1 else 0 : ℚ) = x := by simpa using h 1 x p
  have s (m : ℕ) : ∑ x ∈ range m, (x : ℚ) = m * (m - 1) / 2 := by
    induction m <;> simp_all [sum_range_succ]
    ring
  rw [sum_congr rfl g, s]
  refine ⟨rfl, ?_⟩
  rw [sum_congr (rfl : range N = _) (fun x p =>
    (h _ x p).trans ((sum_congr rfl (fun y q => g y (by grind))).trans (s x)))]
  clear h g
  induction N <;> simp_all [sum_range_succ]
  ring

lemma D (n) : (a n : ℚ) = n * (n + 1) * (6 * n ^ 5 + 36 * n ^ 4 + 30 * n ^ 3 - 14 * n ^ 2 + 3 * n - 1)/6 := by
  let B {m} (x : Fin m → Fin (n+1)) := repsL (List.ofFn fun i => (x i : ℕ))
  let F m (v : Fin (n + 1)) (l : List ℕ) : ℚ := ∑ x : Fin m → Fin (n + 1), if (l ++ B (Fin.cons v x : Fin (m + 1) → _)).IsChain (· > ·) then 1 else 0
  have P m v l : F (m + 1) v l = ∑ y, F m y l - F m v l + F m v (l ++ [(v : ℕ)]) := by
    have J x : B (Fin.cons v x : Fin (m + 2) → _) = if v = x 0 then (v : ℕ) :: B x else B x := by
      simp [B,List.ofFn_succ, repsL, Fin.ext_iff]
      split_ifs <;> simp_all
    change ∑ _, _ = _
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type, ← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ (F m · l) (mem_univ v), add_comm, add_sub_cancel_left]
    congr 1
    · refine sum_congr rfl fun y h => ?_
      simp [F,Fin.consEquiv,J,(ne_of_mem_erase h).symm]
    simp [F,Fin.consEquiv,J]
  have T m l : ∑ v, F (m + 1) v l = n * ∑ v, F m v l + ∑ v, F m v (l ++ [(v : ℕ)]) := by
    simp [P, sum_add_distrib]
    ring
  have L m r v : F m v [r, ↑v] = (if r > v then 1 else 0) * F m v [↑v] := by
    simp [F, ite_and, mul_sum, -sum_boole]
    split_ifs <;> simp
  have Z v : F 0 v [] = 1 ∧ ∀ r, F 0 v [r] = 1 := by simp [F,B,repsL]
  have V := V (n + 1)
  simp [sum_range, -sum_boole, -mul_ite, -ite_mul] at V
  have : a n = ∑ v, F 6 v [] := by
    rw [a, card_filter]
    push_cast
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    rfl
  clear_value F
  simp [this, ↓T, fun m r v => P m v [r], L, Z, V, mul_assoc, mul_comm _ (n : ℚ), mul_left_comm _ (n : ℚ), add_mul, mul_add, mul_sub, mul_two, sum_add_distrib, ← mul_sum, -sum_boole, -mul_ite, -ite_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269413.main := by
  have D := D
  generalize a = f at *
  constructor
  · intro n h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    qify; simp [D]; ring
  ring_nf
  ext (_|_|_|_|_|_|_|_|_|n) <;>
    simp [-eq_intCast,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',coeff_X_pow_mul'] <;>
    try qify; simp [D]; ring
