import OMAStatements.S_mo_271217_c2

open OMA.S_mo_271217_c2 Polynomial

private lemma ent {K : Type*} [Field K] (x : K) (hx : x ≠ 0) (n k : ℕ) (hk : k ≤ 2 * n) :
    (falling x k - falling (-x) k) / x =
      ∑ l : Fin n, (x ^ 2) ^ (l : ℕ) * ((2 * (descPochhammer ℤ k).coeff (2 * (l : ℕ) + 1) : ℤ) : K) := by
  have so : ∀ (c : ℕ → K) m, ∑ i ∈ Finset.range (2 * m + 1), c i * x ^ i - ∑ i ∈ Finset.range (2 * m + 1), c i * (-x) ^ i =
      x * ∑ l ∈ Finset.range m, (x ^ 2) ^ l * (2 * c (2 * l + 1)) := fun c m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ (fun i => c i * (-x) ^ i), Finset.sum_range_succ (fun i => c i * (-x) ^ i),
        Finset.sum_range_succ _ m, mul_add, ← ih, Odd.neg_pow ⟨m, rfl⟩ x, Even.neg_pow ⟨m + 1, by ring⟩ x, ← pow_mul]; ring
  have hd : (descPochhammer K k).natDegree < 2 * n + 1 := by
    rw [← descPochhammer_map (Int.castRingHom K) k]
    have := natDegree_map_le (f := Int.castRingHom K) (p := descPochhammer ℤ k); rw [descPochhammer_natDegree] at this; omega
  unfold falling; rw [eval_eq_sum_range' hd, eval_eq_sum_range' hd, so, mul_div_cancel_left₀ _ hx, Finset.sum_range]
  exact Finset.sum_congr rfl fun l _ => by rw [← descPochhammer_map (Int.castRingHom K) k, coeff_map]; simp

theorem OMA.solution : type_of% @OMA.S_mo_271217_c2.main := by
  have ct : ∀ k, (descPochhammer ℤ k).coeff k = 1 := fun k => by
    have h := monic_descPochhammer ℤ k; rwa [Monic, leadingCoeff, descPochhammer_natDegree] at h
  have cn : ∀ m, 2 * (descPochhammer ℤ (m + 1)).coeff m = -(((m : ℤ) + 1) * m) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, mul_sub, coeff_sub, coeff_mul_X,
        show ((m + 1 : ℕ) : ℤ[X]) = C ((m + 1 : ℕ) : ℤ) by simp, coeff_mul_C, ct, mul_sub, ih]
      push_cast; ring
  intro n
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun l j => 2 * (descPochhammer ℤ (2 * (j : ℕ) + 1)).coeff (2 * (l : ℕ) + 1)
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun l j => 2 * (descPochhammer ℤ (2 * (j : ℕ) + 2)).coeff (2 * (l : ℕ) + 1)
  have hA : ∀ l j : Fin n, j < l → A l j = 0 := fun l j h => by
    have : (j : ℕ) < l := h; simp only [A, Matrix.of_apply]; rw [coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; omega), mul_zero]
  have hB : ∀ l j : Fin n, j < l → B l j = 0 := fun l j h => by
    have : (j : ℕ) < l := h; simp only [B, Matrix.of_apply]; rw [coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; omega), mul_zero]
  have dA : ∀ j : Fin n, A j j = 2 := fun j => by simp only [A, Matrix.of_apply]; rw [ct, mul_one]
  have dB : ∀ j : Fin n, B j j = -((2 * ((j : ℕ) : ℤ) + 2) * (2 * ((j : ℕ) : ℤ) + 1)) := fun j => by
    simp only [B, Matrix.of_apply]; rw [cn]; push_cast; ring
  refine ⟨A, B, fun l j h => ⟨hA l j h, hB l j h⟩, fun j => ⟨dA j, dB j⟩, fun K _ x hx => ?_⟩
  have da : ∀ (T : Matrix (Fin n) (Fin n) ℤ), (∀ l j : Fin n, j < l → T l j = 0) →
      (Matrix.vandermonde (fun i => x i ^ 2) * T.map (Int.cast : ℤ → K)).det =
        (∏ j, (T j j : K)) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j ^ 2 - x i ^ 2) := fun T hT => by
    rw [Matrix.det_mul, Matrix.det_vandermonde, mul_comm, Matrix.det_of_isUpperTriangular]
    · simp
    · intro l j h; simp [hT l j h]
  have e1 : oddMatrix x = Matrix.vandermonde (fun i => x i ^ 2) * A.map (Int.cast : ℤ → K) := by
    ext i j; rw [Matrix.mul_apply]; exact ent (x i) (hx i) n _ (by omega)
  have e2 : evenMatrix x = Matrix.vandermonde (fun i => x i ^ 2) * B.map (Int.cast : ℤ → K) := by
    ext i j; rw [Matrix.mul_apply]; exact ent (x i) (hx i) n _ (by omega)
  refine ⟨e1, e2, by rw [e1, da A hA]; simp [dA], ?_⟩
  rw [e2, da B hB]; simp only [dB]; congr 1
  clear e1 e2 da A B hA hB dA dB x hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
