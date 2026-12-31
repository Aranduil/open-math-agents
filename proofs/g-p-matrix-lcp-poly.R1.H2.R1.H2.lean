import OMAReductions.R_g_p_matrix_lcp_poly_R1_H2_R1

-- Step g-p-matrix-lcp-poly.R1.H2.R1.H2
-- Credit: @iKzN
-- A common denominator for the whole instance is charged only once.
-- Every basic vector and its slack then have denominator dividing D det(DB).

namespace PMatrixHeight

open Matrix OMA.S_g_p_matrix_lcp_poly

private lemma flat_min {α β : Type} (f : α → List β) (l : List α)
    (h : ∀ a, 1 ≤ (f a).length) : l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := h a
    omega

private lemma bit_size (n : ℕ) : (n : ℚ) ≤ 2 ^ (encodeNat n).length := by
  have b := flat_min (fun b : Bool => [true,b]) n.bits (by intro a; simp)
  have size : n.size ≤ (encodeNat n).length := by
    rw [← Nat.size_eq_bits_len]
    unfold encodeNat
    rw [List.length_append]
    exact b.trans (Nat.le_add_right _ _)
  exact_mod_cast (Nat.lt_size_self n).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) size)

private lemma entry (a : ℚ) :
    (a.den : ℚ) ≤ 2 ^ (encodeRat a).length ∧
    |(a.num : ℚ)| ≤ 2 ^ (encodeRat a).length := by
  constructor
  · apply (bit_size a.den).trans
    apply pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2)
    simp [encodeRat]
  · have eq : |(a.num : ℚ)| = (a.num.natAbs : ℚ) := by simp
    rw [eq]
    apply (bit_size a.num.natAbs).trans
    apply pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2)
    simp [encodeRat, encodeInt]
    omega

private lemma common (l : List ℚ) :
    2*l.length ≤ (l.flatMap encodeRat).length ∧
    ∃ D : ℚ, D ∈ (⊥ : Subring ℚ) ∧ 1 ≤ D ∧ D ≤ 2 ^ (l.flatMap encodeRat).length ∧
      ∀ a ∈ l, D*a ∈ (⊥ : Subring ℚ) ∧ |D*a| ≤ 2 ^ (l.flatMap encodeRat).length := by
  induction l with
  | nil => exact ⟨by simp,1,one_mem _,le_rfl,by simp,by simp⟩
  | cons a l ih =>
    obtain ⟨len,D,mem,hd,hu,rest⟩ := ih
    simp only [List.flatMap_cons, List.length_append, List.length_cons, pow_add]
    have big : 2 ≤ (encodeRat a).length := by
      simp [encodeRat,encodeInt,encodeNat]
      omega
    have d : 1 ≤ (a.den : ℚ) := by exact_mod_cast a.den_pos
    have dm : (a.den : ℚ) ∈ (⊥ : Subring ℚ) := Subring.mem_bot.mpr ⟨a.den, by simp⟩
    refine ⟨by omega, a.den * D, mul_mem dm mem, one_le_mul_of_one_le_of_one_le d hd,
      mul_le_mul (entry a).1 hu (by linarith) (by positivity), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [mul_right_comm, Rat.den_mul_eq_num]
      refine ⟨mul_mem (Subring.mem_bot.mpr ⟨x.num,rfl⟩) mem, ?_⟩
      rw [abs_mul, abs_of_pos (by linarith : 0 < D)]
      exact mul_le_mul (entry x).2 hu (by linarith) (by positivity)
    · rw [mul_assoc]
      refine ⟨mul_mem dm (rest x hx).1, ?_⟩
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (a.den : ℚ))]
      exact mul_le_mul (entry a).1 (rest x hx).2 (abs_nonneg _) (by positivity)

variable {n : ℕ}

private lemma budget (n L : ℕ) (size : 2*n ≤ L) :
    2^(n:ℕ) * (2:ℚ)^L * (n.factorial * ((2:ℚ)^L)^n) ≤ 2^((L+2)^2) := by
  have hn : n ≤ 2^n := Nat.lt_two_pow_self.le
  have f : (n.factorial : ℚ) ≤ 2^(n*n) := by
    rw [pow_mul]
    exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left hn n)
  calc
    _ ≤ 2^n * (2:ℚ)^L * (2^(n*n) * ((2:ℚ)^L)^n) := by
      gcongr
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      apply pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2)
      nlinarith [Nat.mul_le_mul_right L size, Nat.mul_le_mul_right n size]

private lemma det_integral (A : Matrix (Fin n) (Fin n) ℚ)
    (h : ∀ i j, A i j ∈ (⊥ : Subring ℚ)) : A.det ∈ (⊥ : Subring ℚ) := by
  rw [Matrix.det_apply']
  apply Subring.sum_mem
  intro σ _
  exact mul_mem (Subring.mem_bot.mpr ⟨_,rfl⟩) (Subring.prod_mem _ fun i _ => h _ i)

private lemma det_le (A : Matrix (Fin n) (Fin n) ℚ) (U : ℚ) (g : Fin n → ℚ)
    (h : ∀ i j, |A i j| ≤ U * g j) :
    |A.det| ≤ (n.factorial : ℚ) * U ^ n * ∏ j, g j := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ j, U * g j := by
      apply Finset.sum_le_sum
      intro σ _
      have hu : |((↑(Equiv.Perm.sign σ) : ℤ) : ℚ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with z | z <;> simp [z]
      rw [abs_mul, hu, one_mul, Finset.abs_prod]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => h _ i)
    _ = _ := by
      simp [Finset.prod_mul_distrib, Fintype.card_perm, mul_assoc]

private lemma nonzero (x : ℚ) (hx : x ∈ (⊥ : Subring ℚ)) (h : x ≠ 0) : 1 ≤ |x| := by
  obtain ⟨z,rfl⟩ := Subring.mem_bot.mp hx
  have hz : z ≠ 0 := by exact_mod_cast h
  have e : 1 ≤ |z| := Int.one_le_abs hz
  exact_mod_cast e

private lemma cramer_bound (A : Matrix (Fin n) (Fin n) ℚ) (U r : ℚ)
    (ha : ∀ i j, |A i j| ≤ U)
    (x : Fin n → ℚ) (hb : ∀ i, |A.mulVec x i| ≤ U*r)
    (hd : 1 ≤ A.det) (j : Fin n) : |x j| ≤ (n.factorial : ℚ)*U^n*r := by
  have co : A.cramer (A.mulVec x) = A.det • x := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h := det_le (A.updateCol j (A.mulVec x)) U (fun k => if k = j then r else 1)
    (by
      intro i k
      by_cases e : k = j
      · simpa only [updateCol_apply, if_pos e] using hb i
      · simpa only [updateCol_apply, if_neg e, mul_one] using ha i k)
  rw [← Matrix.cramer_apply, co, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (by linarith : 0 < A.det), Finset.prod_ite_eq'] at h
  simp only [Finset.mem_univ, if_true] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) hd).trans h

private lemma instance_scale (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ) :
    let L := (encodeInstance n M q).length
    2*n ≤ L ∧ ∃ D : ℚ, 1 ≤ D ∧ D ≤ 2^L ∧ D ∈ (⊥ : Subring ℚ) ∧
      (∀ i, D*q i ∈ (⊥ : Subring ℚ) ∧ |D*q i| ≤ 2^L) ∧
      (∀ i j, D*M i j ∈ (⊥ : Subring ℚ) ∧ |D*M i j| ≤ 2^L) := by
  intro L
  let v := List.finRange n
  let vals := v.flatMap (fun i => v.map (M i)) ++ v.map q
  have eq : encodeInstance n M q = encodeNat n ++ vals.flatMap encodeRat := by
    simp [encodeInstance, vals, v, List.flatMap_assoc, List.flatMap_map, encodeVec]
  have low : (vals.flatMap encodeRat).length ≤ L := by
    unfold L
    rw [eq, List.length_append]
    omega
  obtain ⟨len, D, hm, hd, du, ok⟩ := common vals
  have upper := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) low
  have vn : n ≤ vals.length := by simp [vals, v]
  have inc (i : Fin n) : i ∈ v := List.mem_finRange i
  refine ⟨by omega,D,hd,du.trans upper,hm,?_,?_⟩
  · intro i
    have e := ok _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i,inc i,rfl⟩)))
    exact ⟨e.1,e.2.trans upper⟩
  · intro i j
    have a : M i j ∈ vals := List.mem_append.mpr (Or.inl
      (List.mem_flatMap.mpr ⟨i,inc i,List.mem_map.mpr ⟨j,inc j,rfl⟩⟩))
    exact ⟨(ok _ a).1,(ok _ a).2.trans upper⟩

private lemma size_gap {x K d : ℚ} (hk : 0 < K) (hd : 0 < d) (le : d ≤ K)
    (int : d*x ∈ (⊥ : Subring ℚ)) (ne : x ≠ 0) : 1/K ≤ |x| := by
  have h := nonzero _ int (mul_ne_zero hd.ne' ne)
  rw [abs_mul, abs_of_pos hd] at h
  rw [div_le_iff₀ hk, mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right le (abs_nonneg _))

private lemma scaled_int (A : Matrix (Fin n) (Fin n) ℚ) (z : Fin n → ℚ)
    (ha : ∀ i j, A i j ∈ (⊥ : Subring ℚ))
    (hb : ∀ i, A.mulVec z i ∈ (⊥ : Subring ℚ)) (i : Fin n) :
    A.det * z i ∈ (⊥ : Subring ℚ) := by
  have co : A.cramer (A.mulVec z) = A.det • z := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  change (A.det • z) i ∈ (⊥ : Subring ℚ)
  rw [← co, Matrix.cramer_apply]
  apply det_integral
  intro j k
  rw [Matrix.updateCol_apply]
  split
  · exact hb j
  · exact ha j k

private lemma matrix_bound (M : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ) (U V : ℚ)
    (hm : ∀ i j, |M i j| ≤ U) (hv : ∀ i, |x i| ≤ V) (hu : 0 ≤ U)
    (i : Fin n) : |M.mulVec x i| ≤ (n:ℚ)*U*V := by
  change |∑ j, M i j * x j| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, U * V := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hm i j) (hv j) (abs_nonneg _) hu
    _ = _ := by simp [mul_assoc]

private lemma forget {D x U : ℚ} (hd : 1 ≤ D) (h : |D*x| ≤ U) : |x| ≤ U := by
  rw [abs_mul, abs_of_pos (by linarith : 0 < D)] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) hd).trans h

end PMatrixHeight

open PMatrixHeight Matrix OMA.S_g_p_matrix_lcp_poly

theorem OMA.solution : OMA.R_g_p_matrix_lcp_poly_R1_H2_R1.H2 := by
  intro n M q K
  let L := (encodeInstance n M q).length
  let U := (2:ℚ)^L
  let T := (n.factorial:ℚ) * U^n
  obtain ⟨len, D, hd, du, dm, bq, bm⟩ := instance_scale M q
  have up : 1 ≤ U := one_le_pow₀ (by norm_num)
  have dp : 0 < D := by linarith
  have kp : 0 < K := by unfold K; positivity
  have tl : 1 ≤ T := by
    apply one_le_mul_of_one_le_of_one_le
    · exact_mod_cast Nat.factorial_pos n
    · exact one_le_pow₀ up
  have key : 2^n * U * T ≤ K := budget n L len
  have ut : U * T ≤ K := by
    rw [mul_assoc] at key
    exact (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))).trans key
  have tk : T ≤ K := (le_mul_of_one_le_left (by linarith) up).trans ut
  have uk : U ≤ K := (le_mul_of_one_le_right (by linarith) tl).trans ut
  refine ⟨fun i => (forget hd (bq i).2).trans uk, ?_⟩
  intro B rows detB
  let A := D • B
  have at_entry (i j) : A i j ∈ (⊥ : Subring ℚ) ∧ |A i j| ≤ U := by
    change D * B i j ∈ (⊥ : Subring ℚ) ∧ |D * B i j| ≤ U
    rcases rows i with h | h
    · rw [h, Matrix.one_apply]
      split
      · rw [mul_one, abs_of_pos dp]
        exact ⟨dm,du⟩
      · rw [mul_zero, abs_zero]
        exact ⟨zero_mem _, by linarith⟩
    · rw [h]
      exact bm i j
  have ha (i j) := (at_entry i j).1
  have mag (i j) := (at_entry i j).2
  have dmem := det_integral A ha
  have pos : 0 < A.det := by
    unfold A
    rw [Matrix.det_smul]
    exact mul_pos (pow_pos dp _) detB
  have dl : 1 ≤ A.det := by simpa [abs_of_pos pos] using nonzero _ dmem pos.ne'
  have bound : A.det ≤ T := by
    have est := det_le A U (fun _ => 1) (fun i j => by simpa using mag i j)
    simpa [abs_of_pos pos, T] using est
  constructor
  · intro u r hr hu i
    have rhs (j) : |A.mulVec u j| ≤ U*r := by
      unfold A
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos dp]
      exact mul_le_mul du (hu j) (abs_nonneg _) (by linarith)
    have small (j) : |u j| ≤ T*r := cramer_bound A U r mag u rhs dl j
    refine ⟨(small i).trans (mul_le_mul_of_nonneg_right tk hr), ?_⟩
    have hn : (n:ℚ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    apply (matrix_bound M u U (T*r) (fun j k => forget hd (bm j k).2) small
      (by linarith) i).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ U))
        (by linarith : 0 ≤ T)).trans key) hr
  · intro z hz i
    have rhs (j) : A.mulVec z j ∈ (⊥ : Subring ℚ) := by
      unfold A
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      rcases hz j with h | h
      · rw [h, mul_zero]
        exact zero_mem _
      · rw [h, mul_neg]
        exact neg_mem (bq j).1
    have iz := scaled_int A z ha rhs
    refine ⟨size_gap kp pos (bound.trans tk) (iz i), ?_⟩
    have weight : D * A.det ≤ K :=
      (mul_le_mul du bound pos.le (by linarith)).trans ut
    apply size_gap kp (mul_pos dp pos) weight
    rw [mul_add]
    apply add_mem
    · change D * A.det * (∑ j, M i j * z j) ∈ (⊥ : Subring ℚ)
      rw [Finset.mul_sum]
      apply Subring.sum_mem
      intro j _
      rw [mul_mul_mul_comm]
      exact mul_mem (bm i j).1 (iz j)
    · rw [mul_right_comm]
      exact mul_mem (bq i).1 dmem
