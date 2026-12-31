import OMAStatements.S_mo_49878_c2

open Polynomial OMA.S_mo_49878_c2

namespace Q49878

noncomputable def E : ℚ[X] →ₗ[ℚ] ℚ := Polynomial.lsum fun m => LinearMap.lsmul ℚ ℚ (_root_.bernoulli m)

theorem E_X (m : ℕ) : E (X ^ m) = _root_.bernoulli m := by
  rw [← monomial_one_right_eq_X_pow]
  simp [E, Polynomial.lsum_apply]

theorem E_one_add (m : ℕ) : E ((1 + X) ^ m) = _root_.bernoulli m + if m = 1 then 1 else 0 := by
  have h : ((1 + X : ℚ[X])) ^ m = ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) • X ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, smul_eq_C_mul, mul_comm]; simp
  rw [h, map_sum]
  simp only [map_smul, E_X, smul_eq_mul]
  rw [Finset.sum_range_succ, _root_.sum_bernoulli]
  simp [add_comm]

theorem bern_odd {m : ℕ} (h : Odd m) (h1 : m ≠ 1) : _root_.bernoulli m = 0 := by
  have : 1 < m := by rcases h with ⟨k, rfl⟩; omega
  exact bernoulli_eq_zero_of_odd h this

theorem E_refl (f : ℚ[X]) : E (f.comp (-1 - X)) = E f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, map_add, map_add, hp, hq]
  | monomial m a =>
    rw [← smul_X_eq_monomial, smul_comp, map_smul, map_smul, X_pow_comp, E_X]
    congr 1
    have : (-1 - X : ℚ[X]) ^ m = ((-1 : ℚ) ^ m) • (1 + X) ^ m := by
      rw [smul_eq_C_mul, C_pow, ← mul_pow]; congr 1; simp; ring
    rw [this, map_smul, E_one_add, smul_eq_mul]
    rcases Nat.even_or_odd m with h | h
    · have : m ≠ 1 := by rintro rfl; exact absurd h (by decide)
      simp [h.neg_one_pow, this]
    · by_cases h1 : m = 1
      · subst h1; norm_num
      · simp [bern_odd h h1, h1]

theorem E_der (Q : ℚ[X]) (hQ : Q.comp (-1 - X) = Q) : E (derivative Q) = 0 := by
  have h := congrArg derivative hQ
  rw [derivative_comp] at h
  have h2 := E_refl (derivative Q)
  have h3 : derivative (-1 - X : ℚ[X]) = -1 := by simp
  rw [h3] at h
  rw [show (derivative Q).comp (-1 - X) = - derivative Q by linear_combination -h, map_neg] at h2
  linarith

noncomputable def S (m : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (m + 1), ((m - k).choose k : ℚ) • (X * (1 + X)) ^ k

theorem S_rec (m : ℕ) : S (m + 2) = S (m + 1) + X * (1 + X) * S m := by
  unfold S
  rw [Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range_succ' _ (m + 1), Finset.mul_sum]
  have : ∀ k ∈ Finset.range (m + 1),
      (((m + 2 - (k + 1)).choose (k + 1) : ℕ) : ℚ) • (X * (1 + X) : ℚ[X]) ^ (k + 1) =
      (((m + 1 - (k + 1)).choose (k + 1) : ℕ) : ℚ) • (X * (1 + X) : ℚ[X]) ^ (k + 1) +
      X * (1 + X) * (((m - k).choose k : ℚ) • (X * (1 + X)) ^ k) := by
    intro k hk
    have hk := Finset.mem_range.1 hk
    rw [show m + 2 - (k + 1) = (m - k) + 1 by omega, show m + 1 - (k + 1) = m - k by omega,
      Nat.choose_succ_succ]
    simp only [smul_eq_C_mul]
    push_cast
    rw [C_add]
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
  have h0 : (m + 2 - (m + 1 + 1)).choose (m + 1 + 1) = 0 := by simp
  rw [h0]
  simp
  ring

theorem S_binet (m : ℕ) : (1 + 2 * X) * S m = (1 + X) ^ (m + 1) - (-X) ^ (m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [S]; ring
  | one => simp [S, Finset.sum_range_succ]; ring
  | more m h1 h2 =>
    rw [S_rec]
    linear_combination h2 + X * (1 + X) * h1

theorem S_symm (m : ℕ) : (S m).comp (-1 - X) = S m := by
  unfold S
  rw [show ∀ (t : Finset ℕ) (f : ℕ → ℚ[X]) (q : ℚ[X]), (∑ i ∈ t, f i).comp q = ∑ i ∈ t, (f i).comp q from
    fun t f q => by induction t using Finset.induction_on <;> simp_all]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comp, pow_comp]
  congr 2
  simp; ring

theorem L_S (m : ℕ) : E (derivative (X * S m)) =
    (if m = 1 then (1 : ℚ) else 0) + (if Even m then ((m + 1 : ℕ) : ℚ) * _root_.bernoulli m else 0) := by
  have h := congrArg derivative (S_binet m)
  have h1 : (2 : ℚ) • derivative (X * S m) + derivative (S m) =
      ((m + 1 : ℕ) : ℚ) • ((1 + X) ^ m + ((-1 : ℚ) ^ m) • X ^ m) := by
    have e : ((-1 : ℚ) ^ m) • (X : ℚ[X]) ^ m = (-X) ^ m := by
      rw [smul_eq_C_mul, C_pow, ← mul_pow]; simp
    rw [e]
    simp only [smul_eq_C_mul]
    simp only [derivative_mul, derivative_sub, derivative_pow, derivative_add, derivative_X, derivative_one,
      derivative_neg, derivative_ofNat, Nat.add_sub_cancel] at h ⊢
    have c2 : (C (2:ℚ) : ℚ[X]) = 2 := rfl
    rw [c2]
    simp only [map_natCast]  at h ⊢
    linear_combination h
  have h2 := congrArg E h1
  rw [map_add, map_smul, E_der _ (S_symm m), map_smul, map_add, map_smul, E_X, E_one_add] at h2
  simp only [smul_eq_mul] at h2
  rcases Nat.even_or_odd m with he | ho
  · have : m ≠ 1 := by rintro rfl; exact absurd he (by decide)
    simp only [he.neg_one_pow, this, if_false, he, if_true] at h2 ⊢
    linarith
  · have hne : ¬ Even m := Nat.not_even_iff_odd.2 ho
    simp only [ho.neg_one_pow, hne, if_false] at h2 ⊢
    by_cases h1 : m = 1
    · subst h1; norm_num at h2 ⊢; linarith
    · simp only [h1, if_false] at h2 ⊢; linarith

theorem c_eq (n : ℕ) : (-1 : ℚ) ^ n * cSeq n = E (derivative (X * (X * (1 + X)) ^ n)) := by
  have h : X * (X * (1 + X)) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) • (X : ℚ[X]) ^ (n + k + 1) := by
    rw [mul_pow, add_comm 1 X, add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, smul_eq_C_mul, map_natCast]; ring
  rw [h, derivative_sum, map_sum, cSeq, ← mul_assoc, ← mul_pow]
  norm_num
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show ((n : ℚ[X]) + (k : ℚ[X]) + 1) * X ^ (n + k) = ((n:ℚ) + k + 1) • X ^ (n + k) by rw [smul_eq_C_mul]; simp]
  rw [map_smul, E_X, smul_eq_mul]; ring

theorem gen (m : ℕ) : ∑ k ∈ Finset.range (m + 1), (-1 : ℚ) ^ k * cSeq k * ((m - k).choose k : ℚ) =
    (if m = 1 then (1 : ℚ) else 0) + (if Even m then ((m + 1 : ℕ) : ℚ) * _root_.bernoulli m else 0) := by
  rw [← L_S, S, Finset.mul_sum, derivative_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [c_eq, mul_smul_comm, derivative_smul, map_smul, smul_eq_mul, mul_comm]

theorem gen' (m r : ℕ) (h1 : m / 2 + 1 ≤ r) (h2 : r ≤ m + 1) :
    ∑ k ∈ Finset.range r, (-1 : ℚ) ^ k * cSeq k * ((m - k).choose k : ℚ) =
    (if m = 1 then (1 : ℚ) else 0) + (if Even m then ((m + 1 : ℕ) : ℚ) * _root_.bernoulli m else 0) := by
  rw [← gen]
  refine Finset.sum_subset (Finset.range_mono h2) fun k _ hk => ?_
  have : r ≤ k := by simpa using hk
  rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem part1 (N : ℕ) : (Bm (N + 1)).mulVec (fun i : Fin (N + 1) => cSeq i.val) = Pi.single 0 1 := by
  ext n
  have h := gen' (2 * n.val + 1) (n.val + 1) (by omega) (by omega)
  have hE : ¬ Even (2 * n.val + 1) := by simp
  rw [if_neg hE, add_zero] at h
  have h3 : (Bm (N + 1)).mulVec (fun i : Fin (N + 1) => cSeq i.val) n =
      ∑ k ∈ Finset.range (N + 1), (if k ≤ n.val then (-1 : ℚ) ^ k * (Nat.choose (2 * n.val + 1 - k) k : ℚ) else 0) * cSeq k := by
    rw [Finset.sum_range]; rfl
  rw [h3]
  have h4 : ∑ k ∈ Finset.range (N + 1), (if k ≤ n.val then (-1 : ℚ) ^ k * (Nat.choose (2 * n.val + 1 - k) k : ℚ) else 0) * cSeq k
      = ∑ k ∈ Finset.range (n.val + 1), (-1 : ℚ) ^ k * cSeq k * ((2 * n.val + 1 - k).choose k : ℚ) := by
    symm
    rw [← Finset.sum_subset (Finset.range_mono (show n.val + 1 ≤ N + 1 from by omega))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [if_pos (by have := Finset.mem_range.1 hk; omega)]; ring
    · intro k _ hk
      have : ¬ k ≤ n.val := by intro h; exact hk (Finset.mem_range.2 (by omega))
      rw [if_neg this, zero_mul]
  rw [h4, h]
  by_cases hn : n = 0
  · subst hn; simp
  · have : n.val ≠ 0 := fun h => hn (Fin.ext h)
    rw [if_neg (by omega), Pi.single_eq_of_ne hn]

theorem inj (N : ℕ) : Function.Injective (Bm N).mulVec := by
  have hT : (Bm N).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have : i < j := hij
    simp only [Bm, Matrix.of_apply]
    rw [if_neg (by have : i.val < j.val := this; omega)]
  have hd : (Bm N).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ hT, Finset.prod_ne_zero_iff]
    intro i _
    simp only [Bm, Matrix.of_apply, le_refl, if_true]
    have : 0 < (2 * i.val + 1 - i.val).choose i.val := Nat.choose_pos (by omega)
    have : (((2 * i.val + 1 - i.val).choose i.val : ℕ) : ℚ) ≠ 0 := by exact_mod_cast this.ne'
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) this
  exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))

theorem part2 (N : ℕ) (x : Fin (N + 1) → ℚ) (hx : (Bm (N + 1)).mulVec x = Pi.single 0 1)
    (i : Fin (N + 1)) : x i = cSeq i.val :=
  congrFun (inj _ (hx.trans (part1 N).symm)) i

theorem split_even (f : ℕ → ℚ) (n : ℕ) : ∑ k ∈ Finset.range (2 * n + 2), f k =
    ∑ j ∈ Finset.range (n + 1), f (2 * j) + ∑ j ∈ Finset.range (n + 1), f (2 * j + 1) := by
  induction n with
  | zero => simp [Finset.sum_range_succ]
  | succ n ih =>
    rw [show 2 * (n + 1) + 2 = 2 * n + 2 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1)]
    rw [show 2 * n + 2 = 2 * (n + 1) by ring]; ring

theorem part4 (n : ℕ) : cSeq (2 * n) = ∑ j ∈ Finset.range (n + 1),
      (Nat.choose (2 * n) (2 * j) : ℚ) * ((2 * n + 2 * j + 1 : ℕ) : ℚ) *
        _root_.bernoulli (2 * n + 2 * j) := by
  have h := split_even (fun k => (Nat.choose (2 * n) k : ℚ) * ((2 * n + k + 1 : ℕ) : ℚ) * _root_.bernoulli (2 * n + k)) n
  rw [Finset.sum_range_succ] at h
  have h0 : ∑ j ∈ Finset.range (n + 1), (Nat.choose (2 * n) (2 * j + 1) : ℚ) * ((2 * n + (2 * j + 1) + 1 : ℕ) : ℚ) *
      _root_.bernoulli (2 * n + (2 * j + 1)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hz : 2 * n + (2 * j + 1) = 1
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · rw [bern_odd ⟨n + j, by ring⟩ hz, mul_zero]
  rw [h0, Nat.choose_eq_zero_of_lt (by omega : 2 * n < 2 * n + 1)] at h
  rw [cSeq, (even_two_mul n).neg_one_pow, one_mul]
  simpa using h

theorem part5 (n : ℕ) : cSeq (2 * n + 1) = (if n = 0 then (1 : ℚ) else 0) -
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose (2 * n + 1) (2 * j + 1) : ℚ) * ((2 * n + 2 * j + 3 : ℕ) : ℚ) *
          _root_.bernoulli (2 * n + 2 * j + 2) := by
  have h := split_even (fun k => (Nat.choose (2 * n + 1) k : ℚ) * ((2 * n + 1 + k + 1 : ℕ) : ℚ) * _root_.bernoulli (2 * n + 1 + k)) n
  have h0 : ∑ j ∈ Finset.range (n + 1), (Nat.choose (2 * n + 1) (2 * j) : ℚ) * ((2 * n + 1 + 2 * j + 1 : ℕ) : ℚ) *
      _root_.bernoulli (2 * n + 1 + 2 * j) = if n = 0 then (-1 : ℚ) else 0 := by
    by_cases hn : n = 0
    · subst hn; simp; norm_num
    · rw [if_neg hn]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [bern_odd ⟨n + j, by ring⟩ (by omega), mul_zero]
  have h2 : ∀ j, 2 * n + 1 + (2 * j + 1) + 1 = 2 * n + 2 * j + 3 := fun j => by ring
  have h1 : ∀ j, 2 * n + 1 + (2 * j + 1) = 2 * n + 2 * j + 2 := fun j => by ring
  simp only [h2, h1] at h
  rw [h0] at h
  rw [cSeq, show 2 * n + 1 + 1 = 2 * n + 2 by ring, h, (odd_two_mul_add_one n).neg_one_pow]
  split_ifs <;> ring

theorem part7 (i : Fin 8) :
    cSeq i.val = ![(1 : ℚ), 1/2, 1/3, 1/3, 8/15, 4/3, 512/105, 368/15] i := by
  symm
  refine part2 7 _ ?_ i
  ext j
  fin_cases j <;> simp [Bm, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Nat.choose] <;> norm_num

end Q49878

open Q49878 in
theorem OMA.solution : type_of% @OMA.S_mo_49878_c2.main := by
  refine ⟨part1, part2, fun m => gen' m _ le_rfl (by omega), part4, part5, ?_, part7, ?_⟩
  · ext j
    fin_cases j <;> simp [Am, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Nat.choose] <;> norm_num
  · intro i
    rw [part7]
    fin_cases i <;> simp [Nat.factorial] <;> norm_num
