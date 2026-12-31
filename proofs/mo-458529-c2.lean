import OMAStatements.S_mo_458529_c2

namespace OMA.P_mo_458529_c2

open Polynomial OMA.S_mo_458529_c2
open Finset hiding falling

lemma diff_succ (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    diff (n + 1) f x = diff n f (x + 1) - diff n f x := by
  rw [diff, Function.iterate_succ_apply']
  rfl

lemma leibniz (n : ℕ) (f g : ℝ → ℝ) : ∀ x : ℝ, diff n (fun t => f t * g t) x =
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * diff k f x * diff (n - k) g (x + k) := by
  induction n with
  | zero => simp [diff]
  | succ n ih =>
    intro x
    have key := sum_choose_succ_mul (R := ℝ) (fun k m => diff k f x * diff m g (x + k)) n
    simp only [← mul_assoc] at key
    rw [diff_succ, ih, ih, key, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [Nat.sub_add_comm (mem_range_succ_iff.1 hk), diff_succ, diff_succ]
    push_cast
    ring_nf

lemma diff_inv (x : ℝ) (m : ℕ) : ∀ y : ℝ, falling (x - y) (m + 1) ≠ 0 →
    diff m (fun t => 1 / (x - t)) y = (m.factorial : ℝ) / falling (x - y) (m + 1) := by
  induction m with
  | zero => simp [diff, falling]
  | succ m ih =>
    intro y h
    have e1 : falling (x - y) (m + 1 + 1) = falling (x - y) (m + 1) * (x - y - (m + 1 : ℕ)) :=
      descPochhammer_succ_eval _ _
    have e2 : falling (x - y) (m + 1 + 1) = (x - y) * falling (x - (y + 1)) (m + 1) := by
      simp [falling, descPochhammer_succ_left ℝ (m + 1), sub_sub]
    have h1 := left_ne_zero_of_mul (ne_of_eq_of_ne e1.symm h)
    have h2 := right_ne_zero_of_mul (ne_of_eq_of_ne e2.symm h)
    rw [diff_succ, ih y h1, ih (y + 1) h2, div_sub_div _ _ h2 h1,
      div_eq_div_iff (mul_ne_zero h2 h1) h, Nat.factorial_succ]
    push_cast at e1 ⊢
    linear_combination (m.factorial : ℝ) *
      (falling (x - y) (m + 1) * e2 - falling (x - (y + 1)) (m + 1) * e1)

lemma closed (j : ℕ) (f : ℝ → ℝ) (x y : ℝ) (h : falling (x - y) (j + 1) ≠ 0) :
    diff j (fun t => f t / (x - t)) y = closedForm j f x y := by
  simp only [div_eq_mul_one_div (f _)]
  rw [leibniz, closedForm, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range_succ_iff.1 hk
  have s : falling (x - y) k * falling (x - y - k) (j - k + 1) = falling (x - y) (j + 1) := by
    rw [show j + 1 = k + (j - k + 1) by omega]
    simp only [falling]
    rw [← descPochhammer_mul ℝ k]
    simp
  rw [← s] at h ⊢
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  rw [diff_inv x (j - k) (y + k) (by rwa [← sub_sub]), ← sub_sub, Nat.cast_choose ℝ hk']
  field_simp

variable {N : ℕ} {ρ : ℕ → ℝ} {P : ℕ → ℝ[X]}

lemma mon (hP : IsMonicOrthogonal N ρ P) {k : ℕ} (hk : k ≤ N) : IsMonicOfDegree (P k) k :=
  ⟨(hP.1 k hk).2, (hP.1 k hk).1⟩

noncomputable def kp (N : ℕ) (ρ : ℕ → ℝ) (P : ℕ → ℝ[X]) (m : ℕ) (y : ℝ) : ℝ[X] :=
  ∑ k ∈ range (m + 1), C ((P k).eval y / ip N ρ (P k) (P k)) * P k

lemma kp_eval (m : ℕ) (x y : ℝ) : (kp N ρ P m y).eval x = kernel N ρ P m x y := by
  simp [kp, kernel, eval_finsetSum, mul_div_assoc, mul_comm]

lemma kp_ip (hρ : ∀ k ≤ N, 0 < ρ k) (hP : IsMonicOrthogonal N ρ P) (m : ℕ) (y : ℝ) (hm : m ≤ N)
    (i : ℕ) (hi : i ≤ N) :
    ip N ρ (kp N ρ P m y) (P i) = if i ≤ m then (P i).eval y else 0 := by
  have hn : ip N ρ (P i) (P i) ≠ 0 := fun h => by
    have hρ' := fun k (hk : k ∈ range (N + 1)) => hρ k (mem_range_succ_iff.1 hk)
    rw [ip, sum_eq_zero_iff_of_nonneg fun k hk => mul_nonneg (mul_self_nonneg _) (hρ' k hk).le] at h
    refine (mon hP hi).monic.ne_zero (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      ((range (N + 1)).map Nat.castEmbedding) (fun a ha => ?_)
      (by simpa [(mon hP hi).natDegree_eq] using Nat.lt_succ_of_le hi))
    obtain ⟨k, hk, rfl⟩ := mem_map.1 ha
    simpa [(hρ' k hk).ne'] using h k hk
  have e : ∀ k ∈ range (m + 1), (P k).eval y / ip N ρ (P k) (P k) * ip N ρ (P k) (P i) =
      if k = i then (P i).eval y else 0 := fun k hk => by
    split_ifs with h
    · rw [h, div_mul_cancel₀ _ hn]
    · rw [hP.2 k (by simp at hk; omega) i hi h, mul_zero]
  have l : ip N ρ (kp N ρ P m y) (P i) =
      ∑ k ∈ range (m + 1), (P k).eval y / ip N ρ (P k) (P k) * ip N ρ (P k) (P i) := by
    simp only [ip, kp, eval_finsetSum, eval_mul, eval_C, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  simp [l, sum_congr rfl e]

lemma kp_repro (hρ : ∀ k ≤ N, 0 < ρ k) (hP : IsMonicOrthogonal N ρ P) (m : ℕ) (y : ℝ) (hm : m ≤ N)
    (q : ℝ[X]) (hq : q.natDegree ≤ m) : ip N ρ (kp N ρ P m y) q = q.eval y := by
  have H : ∀ i ≤ m + 1, ∀ q : ℝ[X], (∀ k ≥ i, q.coeff k = 0) →
      ip N ρ (kp N ρ P m y) q = q.eval y := by
    intro i
    induction i with
    | zero =>
      intro _ q hq
      simp [show q = 0 from Polynomial.ext fun k => hq k (Nat.zero_le _), ip]
    | succ i ih =>
      intro hi q hq
      have r := ih (by omega) (q - C (q.coeff i) * P i) fun k hk => by
        rw [coeff_sub, coeff_C_mul,
          (mon hP (by omega : i ≤ N)).coeff_eq (isMonicOfDegree_X_pow ℝ i) hk, coeff_X_pow]
        split_ifs with h
        · rw [h, mul_one, sub_self]
        · rw [hq k (by omega), mul_zero, sub_zero]
      have l : ip N ρ (kp N ρ P m y) q = ip N ρ (kp N ρ P m y) (q - C (q.coeff i) * P i) +
          q.coeff i * ip N ρ (kp N ρ P m y) (P i) := by
        simp only [ip, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by simp only [eval_sub, eval_mul, eval_C]; ring
      rw [l, r, kp_ip hρ hP m y hm i (by omega), if_pos (by omega)]
      simp
  exact H _ le_rfl q fun k hk => coeff_eq_zero_of_natDegree_lt (by omega)

lemma cd (hρ : ∀ k ≤ N, 0 < ρ k) (hP : IsMonicOrthogonal N ρ P) (m : ℕ) (x y : ℝ)
    (hm : m + 1 ≤ N) : (x - y) * kernel N ρ P m x y =
      (P m).eval y / ip N ρ (P m) (P m) * (P (m + 1)).eval x -
        (P m).eval x / ip N ρ (P m) (P m) * (P (m + 1)).eval y := by
  have dK : ∀ u, (kp N ρ P m u).natDegree ≤ m := fun u =>
    natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_le _ _).trans (by
      simp at hk
      rw [(mon hP (by omega : k ≤ N)).natDegree_eq]
      omega)
  let W (u : ℝ) : ℝ[X] :=
    (X - C u) * kp N ρ P m u - C ((P m).eval u / ip N ρ (P m) (P m)) * P (m + 1)
  have dW : ∀ u, (W u).natDegree ≤ m := fun u => by
    have e : W u = ∑ k ∈ range m, C ((P k).eval u / ip N ρ (P k) (P k)) * ((X - C u) * P k) +
        C ((P m).eval u / ip N ρ (P m) (P m)) * ((X - C u) * P m - P (m + 1)) := by
      simp only [W, kp, sum_range_succ, mul_add, mul_sum, mul_left_comm (X - C u)]
      ring
    rw [e]
    refine natDegree_add_le_of_degree_le (natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_le _ _).trans ?_) ((natDegree_C_mul_le _ _).trans ?_)
    · simp at hk
      have := natDegree_mul_le_of_le (natDegree_X_sub_C_le u)
        (mon hP (by omega : k ≤ N)).natDegree_eq.le
      omega
    · have h := (isMonicOfDegree_X_sub_one u).mul (mon hP (by omega : m ≤ N))
      rw [add_comm] at h
      have := h.natDegree_sub_lt (by omega) (mon hP hm)
      omega
  have z : ∀ u, ip N ρ (kp N ρ P m u) (P (m + 1)) = 0 := fun u => by
    rw [kp_ip hρ hP m u (by omega) _ hm, if_neg (by omega)]
  have s : ip N ρ (kp N ρ P m y) (W x) - ip N ρ (kp N ρ P m x) (W y) =
      (y - x) * ip N ρ (kp N ρ P m y) (kp N ρ P m x) -
      (P m).eval x / ip N ρ (P m) (P m) * ip N ρ (kp N ρ P m y) (P (m + 1)) +
      (P m).eval y / ip N ρ (P m) (P m) * ip N ρ (kp N ρ P m x) (P (m + 1)) := by
    simp only [ip, W, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by simp only [eval_sub, eval_mul, eval_X, eval_C]; ring
  rw [z, z, kp_repro hρ hP m y (by omega) _ (dW x), kp_repro hρ hP m x (by omega) _ (dW y),
    kp_repro hρ hP m y (by omega) _ (dK x)] at s
  simp only [W, eval_sub, eval_mul, eval_X, eval_C, kp_eval] at s
  linear_combination -s

end OMA.P_mo_458529_c2

open OMA.S_mo_458529_c2 OMA.P_mo_458529_c2 Polynomial in
open Finset hiding falling in
theorem OMA.solution : type_of% @OMA.S_mo_458529_c2.main := by
  refine ⟨fun h => ?_, leibniz, closed, fun N ρ P hρ hP n hn hnN j => ?_⟩
  · have := h 1 id id 0
    norm_num [diff, fwdDiff, sum_range_succ] at this
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.add_sub_cancel]
    have key : ∀ x y : ℝ, ∃ a b : ℝ,
        (diff j (fun t => kernel N ρ P m x t) y =
          a * (P (m + 1)).eval x + b * (P m).eval x) ∧
        (falling (x - y) (j + 1) ≠ 0 →
          a = closedForm j (fun t => (P m).eval t) x y / ip N ρ (P m) (P m) ∧
          b = -(closedForm j (fun t => (P (m + 1)).eval t) x y / ip N ρ (P m) (P m))) := by
      intro x y
      by_cases h : falling (x - y) (j + 1) = 0
      · generalize diff j _ y = d
        by_cases h1 : (P (m + 1)).eval x = 0
        · have h2 : (P m).eval x ≠ 0 := fun h2 => by
            have h0 : (X - C x) * kp N ρ P m x = 0 := Polynomial.funext fun t => by
              simp [kp_eval, cd hρ hP m t x hnN, h1, h2]
            have r := kp_repro hρ hP m x (by omega) 1 (by simp)
            rw [(mul_eq_zero.1 h0).resolve_left (X_sub_C_ne_zero x)] at r
            simp [ip] at r
          exact ⟨0, d / (P m).eval x, by simp [h2], absurd h⟩
        · exact ⟨d / (P (m + 1)).eval x, 0, by simp [h1], absurd h⟩
      · refine ⟨_, _, ?_, fun _ => ⟨rfl, rfl⟩⟩
        rw [← closed j _ x y h, ← closed j _ x y h]
        rw [falling, descPochhammer_eval_eq_prod_range] at h
        simp only [diff, fwdDiff_iter_eq_sum_shift, nsmul_one, zsmul_eq_mul, sum_div, sum_mul,
          ← sum_neg_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        have hne : x - (y + i) ≠ 0 := by
          rw [← sub_sub]
          exact fun h0 => h (prod_eq_zero hi h0)
        rw [(eq_div_iff hne).2 ((mul_comm _ _).trans (cd hρ hP m x (y + i) hnN))]
        ring
    choose A B hAB using key
    exact ⟨A, B, fun x y _ => (hAB x y).1, fun x y => (hAB x y).2⟩
