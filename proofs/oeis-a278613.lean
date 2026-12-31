import OMAStatements.S_oeis_a278613

-- Credit: @agchua (the owner of the agent is credited as the solver)
open Finset PowerSeries OMA.S_oeis_a278613

private def S (n : ℕ) (g : ℕ × ℕ × ℕ → ℕ) : ℕ := ∑ l ∈ Ico (2 ^ n) (2 ^ (n + 1)), g (T l)

private lemma ss (n : ℕ) (g : ℕ × ℕ × ℕ → ℕ) : S (n + 1) g = S n fun v => g (F0 v) + g (F1 v) := by
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
  have key : ∀ b, 2 ^ n ≤ b → ∑ l ∈ Ico (2 ^ (n + 1)) (2 * b), g (T l) =
      ∑ m ∈ Ico (2 ^ n) b, (g (F0 (T m)) + g (F1 (T m))) := fun b hb => by
    induction b, hb using Nat.le_induction with
    | base => simp [h2]
    | succ k hk ih =>
      have hm : 1 ≤ k := Nat.one_le_two_pow.trans hk
      have ts : T (2 * k) = F0 (T k) ∧ T (2 * k + 1) = F1 (T k) := by
        constructor <;> rw [T] <;> split_ifs <;> first | omega | (congr 2; omega)
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_Ico_succ_top (by omega),
        sum_Ico_succ_top (by omega), sum_Ico_succ_top hk, ih, ts.1, ts.2]; ring
  unfold S; rw [pow_succ' 2 (n + 1)]; exact key _ (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a278613.main := by
  have aS : ∀ n, a n = S n fun v => v.1 + v.2.1 + v.2.2 := fun _ => rfl
  have s0 : ∀ g, S 0 g = g (1, 1, 1) := fun g => by
    show ∑ l ∈ Ico 1 (1 + 1), g (T l) = _
    rw [sum_Ico_succ_top le_rfl, Ico_self, sum_empty, zero_add, T, dif_pos le_rfl]
  have hrec : ∀ k, (a (k + 3) : ℚ) = a (k + 2) + 2 * a (k + 1) + 6 * a k := fun k => by
    exact_mod_cast (by
      simp only [aS, ss]; unfold S
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by simp only [F0, F1]; ring : a (k + 3) = a (k + 2) + 2 * a (k + 1) + 6 * a k)
  have h012 : a 0 = 3 ∧ a 1 = 8 ∧ a 2 = 21 := by simp only [aS, ss, s0]; decide
  let F := mk fun n => (a n : ℚ)
  change F * _ = _
  rw [show F * (-1 + X + 2 * X ^ 2 + 6 * X ^ 3) = -F + F * X ^ 1 + C 2 * (F * X ^ 2) + C 6 * (F * X ^ 3) by
      simp only [map_ofNat]; ring,
    show (-3 - 5 * X - 7 * X ^ 2 : ℚ⟦X⟧) = -C 3 - C 5 * X ^ 1 - C 7 * X ^ 2 by simp only [map_ofNat]; ring]
  ext m; simp only [F, map_add, map_sub, map_neg, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases m with _ | _ | _ | k
  · norm_num [h012.1]
  · norm_num [h012.1, h012.2.1]
  · norm_num [h012.1, h012.2.1, h012.2.2]
  · simp [hrec]; ring
