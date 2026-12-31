import OMAStatements.S_mo_49878_c2

section
open Polynomial hiding bernoulli smul_pow
open OMA.S_mo_49878_c2

noncomputable def E : ℚ[X] →ₗ[ℚ] ℚ := lsum fun m => bernoulli m • .id

theorem E_X (m : ℕ) : E (X ^ m) = bernoulli m := by
  simp [E, ← monomial_one_right_eq_X_pow, lsum_apply]

theorem E_one_add (m : ℕ) : E ((1 + X) ^ m) = bernoulli m + if m = 1 then 1 else 0 := by
  simp only [add_comm 1 X, add_pow, map_sum, one_pow, mul_one, ← nsmul_eq_mul', map_nsmul, E_X]
  simp [Finset.sum_range_succ, _root_.sum_bernoulli, add_comm]

theorem bern_odd {m : ℕ} (h : Odd m) (h1 : m ≠ 1) : bernoulli m = 0 :=
  bernoulli_eq_zero_of_odd h (lt_of_le_of_ne h.pos h1.symm)

theorem E_refl (f : ℚ[X]) : E (f.comp (-1 - X)) = E f := by
  refine Polynomial.induction_on' f (fun p q hp hq => by simp [hp, hq]) fun m a => ?_
  rw [← smul_X_eq_monomial, smul_comp, map_smul, map_smul, X_pow_comp, E_X,
    show (-1 - X : ℚ[X]) = (-1 : ℚ) • (1 + X) by module, smul_pow, map_smul, E_one_add]
  congr 1
  by_cases h1 : m = 1
  · norm_num [h1]
  obtain h | h := Nat.even_or_odd m
  · simp [h.neg_one_pow, h1]
  · simp [bern_odd h h1, h1]

noncomputable def S (m : ℕ) : ℚ[X] :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, p.2.choose p.1 • (X * (1 + X)) ^ p.1

theorem S_binet (m : ℕ) : (1 + 2 * X) * S m = (1 + X) ^ (m + 1) - (-X) ^ (m + 1) := by
  induction m using Nat.twoStepInduction with
  | more m h1 h2 =>
    have : S (m + 2) = S (m + 1) + X * (1 + X) * S m := by
      unfold S
      rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ',
        Finset.Nat.sum_antidiagonal_succ]
      simp only [Nat.choose_succ_succ', add_smul, Finset.sum_add_distrib, pow_succ', Finset.mul_sum,
        mul_smul_comm, Nat.choose_zero_right, Nat.choose_zero_succ, zero_smul, zero_add]
      abel
    rw [this]
    linear_combination h2 + X * (1 + X) * h1
  | _ => simp [S, Finset.Nat.sum_antidiagonal_succ]; ring

theorem c_eq (n : ℕ) : (-1) ^ n * cSeq n = E (derivative (X * (X * (1 + X)) ^ n)) := by
  have h : X * (X * (1 + X)) ^ n = ∑ k ∈ Finset.range (n + 1), n.choose k • (X : ℚ[X]) ^ (n + k + 1) := by
    rw [mul_pow, add_comm 1 X, add_pow, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  simp only [h, map_sum, map_nsmul, derivative_X_pow, C_mul', map_smul, E_X, cSeq, ← mul_assoc, ← mul_pow]
  norm_num [mul_assoc]

theorem gen (m r : ℕ) (hr : m / 2 + 1 ≤ r) :
    ∑ k ∈ Finset.range r, (-1) ^ k * cSeq k * (m - k).choose k =
    (if m = 1 then (1 : ℚ) else 0) + (if Even m then (m + 1 : ℕ) * bernoulli m else 0) := by
  refine (?_ : _ = E (derivative (X * S m))).trans ?_
  · simp only [S, Finset.mul_sum, map_sum, mul_smul_comm, map_nsmul, ← c_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr_of_eq_on_inter (fun k _ h => ?_) (fun k _ h => ?_) fun _ _ _ => by
      rw [nsmul_eq_mul, mul_comm]
    all_goals
      rw [Nat.choose_eq_zero_of_lt (by simp at h; omega)]
      simp
  have h := congrArg derivative (S_binet m)
  have h1 : 2 • derivative (X * S m) + derivative (S m) = (m + 1) • ((1 + X) ^ m + (-1 : ℚ) ^ m • X ^ m) := by
    rw [← smul_pow, neg_one_smul]
    simp [derivative_pow] at h ⊢
    linear_combination h
  have h2 : E (derivative (S m)) = 0 := by
    have := congrArg (E ∘ derivative) (show (S m).comp (-1 - X) = S m by
      simp [S, show (-1 - X : ℚ[X]) * (1 + (-1 - X)) = X * (1 + X) by ring])
    simp [derivative_comp, E_refl] at this
    linarith
  have h3 := congrArg E h1
  simp only [map_add, map_nsmul, map_smul, h2, E_X, E_one_add, add_zero] at h3
  by_cases h4 : m = 1
  · subst h4; norm_num at h3 ⊢; linarith
  obtain he | ho := Nat.even_or_odd m
  · simp [he.neg_one_pow, h4, he] at h3 ⊢; linarith
  · simp [ho.neg_one_pow, h4, Nat.not_even_iff_odd.2 ho, bern_odd ho h4] at h3 ⊢; linarith

theorem Bm_apply {N : ℕ} (i j : Fin N) : Bm N i j = (-1) ^ j.val * (2 * i.val + 1 - j.val).choose j.val := by
  simp only [Bm, Matrix.of_apply, ite_eq_left_iff]
  intro h
  rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem part1 (N : ℕ) : (Bm (N + 1)).mulVec (fun i : Fin (N + 1) => cSeq i.val) = Pi.single 0 1 := by
  ext n
  have h := gen (2 * n.val + 1) (N + 1) (by omega)
  rw [Finset.sum_range] at h
  refine (Finset.sum_congr rfl fun k _ => by simp only [Bm_apply]; ring).trans (h.trans (by simp [Pi.single_apply]))

theorem part2 (N : ℕ) (x : Fin (N + 1) → ℚ) (hx : (Bm (N + 1)).mulVec x = Pi.single 0 1)
    (i : Fin (N + 1)) : x i = cSeq i.val := by
  have hd : (Bm (N + 1)).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular, Finset.prod_ne_zero_iff]
    · intro i _
      simp [Bm_apply, Nat.choose_eq_zero_iff]; omega
    · intro i j (h : i.val < j.val)
      rw [Bm_apply, Nat.choose_eq_zero_of_lt (by omega)]; simp
  exact congrFun (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hd.isUnit)
    (hx.trans (part1 N).symm)) i

theorem even_sum (f : ℕ → ℚ) (n : ℕ) (h : ∀ k, f (2 * k + 1) = 0) :
    ∑ k ∈ Finset.range (2 * n + 1), f k = ∑ j ∈ Finset.range (n + 1), f (2 * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n + 1), ← ih, Nat.mul_succ, Finset.sum_range_succ _ (2 * n + 2),
      Finset.sum_range_succ _ (2 * n + 1), h, add_zero]

theorem part7 (i : Fin 8) :
    cSeq i.val = ![(1 : ℚ), 1/2, 1/3, 1/3, 8/15, 4/3, 512/105, 368/15] i := by
  refine (part2 7 _ ?_ i).symm
  ext j
  fin_cases j <;> simp [Bm, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Nat.choose] <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_49878_c2.main := by
  refine ⟨part1, part2, fun m => gen m _ le_rfl, fun n => ?_, fun n => ?_, ?_, part7, fun i => ?_⟩
  · rw [cSeq, (even_two_mul n).neg_one_pow, one_mul]
    refine even_sum _ n fun j => ?_
    obtain _ | n := n
    · simp
    · rw [bern_odd ⟨n + j + 1, by ring⟩ (by omega), mul_zero]
  · rw [cSeq, (odd_two_mul_add_one n).neg_one_pow, Finset.sum_range_succ', even_sum]
    · rcases n with _ | n
      · norm_num [Finset.sum_range_succ]
      · simp [bern_odd (odd_two_mul_add_one (n + 1))]
        congr 1; ext; ring_nf
    · exact fun j => by rw [bern_odd ⟨n + j + 1, by ring⟩ (by omega), mul_zero]
  · ext j
    fin_cases j <;> simp [Am, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Nat.choose] <;> norm_num
  · rw [part7]
    fin_cases i <;> simp [Nat.factorial] <;> norm_num

end
