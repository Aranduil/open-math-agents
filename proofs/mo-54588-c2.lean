import OMAStatements.S_mo_54588_c2

open scoped BigOperators Matrix
open OMA.S_mo_54588_c2

theorem OMA.solution : type_of% @OMA.S_mo_54588_c2.main := by
  classical
  intro n P hn hr hs reach
  obtain ⟨s, hss, _⟩ := hs
  have hz (j : Fin n) (hj : j ≠ s) : P s j = 0 := by
    have h := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) (P s) (Finset.mem_univ s)
    rw [hr, hss] at h
    have hle := Finset.single_le_sum (f := P s) (fun i _ => hn s i)
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    linarith [hn s j]
  have hp (k : ℕ) : ∀ i j, 0 ≤ (P ^ k) i j := by
    induction k with
    | zero => intro i j; simp [Matrix.one_apply]; split <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (ih i a) (hn a j)
  have hsum (k : ℕ) (i : Fin n) : ∑ j, (P ^ k) i j = 1 := by
    induction k with
    | zero => simp [Matrix.one_apply]
    | succ k ih =>
      simp only [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simpa [← Finset.mul_sum, hr] using ih
  let S (k : ℕ) := Finset.univ.filter fun i => 0 < (P ^ k) i s
  have hmem (k : ℕ) (i : Fin n) : i ∈ S (k + 1) ↔ ∃ j ∈ S k, 0 < P i j := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, pow_succ', Matrix.mul_apply]
    constructor
    · intro h
      by_contra! h'
      have : ∑ j, P i j * (P ^ k) j s ≤ 0 := by
        apply Finset.sum_nonpos
        intro j _
        by_cases hj : 0 < (P ^ k) j s
        · exact mul_nonpos_of_nonpos_of_nonneg (h' j hj) (hp k j s)
        · exact mul_nonpos_of_nonneg_of_nonpos (hn i j) (le_of_not_gt hj)
      linarith
    · rintro ⟨j, hj, hij⟩
      exact (mul_pos hij hj).trans_le
        (Finset.single_le_sum (fun a _ => mul_nonneg (hn i a) (hp k a s))
          (Finset.mem_univ j))
  have hsub (k : ℕ) : S k ⊆ S (k + 1) := by
    intro i hi
    have hi' : 0 < (P ^ k) i s := (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    have h := Finset.single_le_sum (f := fun a => (P ^ k) i a * P a s)
      (fun a _ => mul_nonneg (hp k i a) (hn a s)) (Finset.mem_univ s)
    rw [hss, mul_one] at h
    exact hi'.trans_le h
  have hfull : S n = Finset.univ := by
    by_contra hbad
    have hinc (k : ℕ) (hk : k < n) : S k ⊂ S (k + 1) := by
      apply Finset.ssubset_iff_subset_ne.mpr ⟨hsub k, ?_⟩
      intro heq
      have hstable (m : ℕ) : S (k + m) = S k := by
        induction m with
        | zero => simp
        | succ m ih =>
          ext i
          rw [Nat.add_succ, hmem, ih, ← hmem, ← heq]
      have hall : S k = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro i
        obtain ⟨m, hm⟩ := reach s hss i
        have hm' : i ∈ S m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
        have hmono : Monotone S := monotone_nat_of_le_succ hsub
        rw [← hstable m]
        exact hmono (by omega : m ≤ k + m) hm'
      exact hbad (Finset.eq_univ_of_forall fun i =>
        (monotone_nat_of_le_succ hsub) hk.le (by rw [hall]; exact Finset.mem_univ i))
    have hcard (k : ℕ) (hk : k ≤ n) : k + 1 ≤ (S k).card := by
      induction k with
      | zero =>
        have : s ∈ S 0 := by simp [S]
        simpa using Finset.card_pos.mpr ⟨s, this⟩
      | succ k ih =>
        have := Finset.card_lt_card (hinc k (by omega))
        have := ih (by omega)
        omega
    have hb := Finset.card_le_univ (S n)
    simp at hb
    have := hcard n le_rfl
    omega
  refine ⟨s, hss, ?_⟩
  let δ := Finset.univ.inf' ⟨s, Finset.mem_univ s⟩ (fun i => (P ^ n) i s)
  have hdpos : 0 < δ := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf'
      (s := Finset.univ) ⟨s, Finset.mem_univ s⟩ (fun i => (P ^ n) i s)
    change δ = (P ^ n) i s at he
    rw [he]
    exact (Finset.mem_filter.mp (by rwa [hfull] : i ∈ S n)).2
  have hdle (i : Fin n) : δ ≤ (P ^ n) i s :=
    Finset.inf'_le (fun j => (P ^ n) j s) (Finset.mem_univ i)
  have hd1 : δ ≤ 1 := by
    exact (hdle s).trans ((Finset.single_le_sum (fun j _ => hp n s j)
      (Finset.mem_univ s)).trans_eq (hsum n s))
  have hnpos : 0 < n := Fin.pos s
  change 0 < δ ∧ (1 - δ) ^ (1 / (n : ℝ)) < 1 ∧ _
  refine ⟨hdpos, Real.rpow_lt_one (by linarith) (by linarith) (by positivity), ?_⟩
  intro z hzroot
  let T : Matrix {i : Fin n // i ≠ s} {i : Fin n // i ≠ s} ℂ :=
    fun i j => Complex.ofReal (P i j)
  have hT (k : ℕ) (i j : {i : Fin n // i ≠ s}) :
      (T ^ k) i j = Complex.ofReal ((P ^ k) i j) := by
    induction k generalizing i j with
    | zero =>
      simp only [pow_zero, Matrix.one_apply, Subtype.ext_iff]
      split <;> simp
    | succ k ih =>
      simp only [pow_succ, Matrix.mul_apply, ih, Complex.ofReal_sum, Complex.ofReal_mul]
      change (∑ a : {i : Fin n // i ≠ s}, Complex.ofReal ((P ^ k) i a) *
        Complex.ofReal (P a j)) = _
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s), hz j j.property, Complex.ofReal_zero,
        mul_zero, add_zero]
      exact (Finset.sum_subtype (p := fun a => a ≠ s) (Finset.univ.erase s) (by simp)
        (fun a : Fin n => Complex.ofReal ((P ^ k) i a) * Complex.ofReal (P a j))).symm
  have hchar : (P.map Complex.ofReal).charpoly = (Polynomial.X - 1) * T.charpoly := by
    let es : {i : Fin n // i = s} ≃ Unit :=
      ⟨fun _ => (), fun _ => ⟨s, rfl⟩,
        fun i => Subtype.ext i.property.symm, fun u => by cases u; rfl⟩
    let e : Fin n ≃ Unit ⊕ {i : Fin n // i ≠ s} :=
      (Equiv.sumCompl (fun i : Fin n => i = s)).symm.trans
        (Equiv.sumCongr es (Equiv.refl _))
    rw [← Matrix.charpoly_reindex e]
    rw [show Matrix.reindex e e (P.map Complex.ofReal) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0
        (Matrix.of fun (i : {i : Fin n // i ≠ s}) (_ : Unit) => Complex.ofReal (P i s)) T by
      ext (i | i) (j | j)
      · cases i; cases j; simp [e, es, hss, Matrix.fromBlocks_apply₁₁]
      · simp [e, es, hz _ j.property, Matrix.fromBlocks_apply₁₂]
      · simp [e, es, Matrix.fromBlocks_apply₂₁]
      · simp [e, Matrix.fromBlocks_apply₂₂]
        rfl]
    erw [Matrix.charpoly_fromBlocks_zero₁₂]
    rw [Matrix.charpoly_one]
    simp
  rw [hchar, ← Polynomial.C_1, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) T.charpoly_monic.ne_zero),
    Polynomial.roots_X_sub_C] at hzroot
  have hroot : z ∈ T.charpoly.roots := by simpa using hzroot
  have heig : Module.End.HasEigenvalue T.toLin' z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact Polynomial.isRoot_of_mem_roots hroot
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hpow := hv.pow_apply n
  rw [← Matrix.toLin'_pow] at hpow
  have hnz : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv.2 (funext h)
  obtain ⟨j, hj⟩ := hnz
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun a => ‖v a‖) ⟨j, Finset.mem_univ j⟩
  have hi0 : 0 < ‖v i‖ := (norm_pos_iff.mpr hj).trans_le (hi j (Finset.mem_univ j))
  have hrow : ∑ j : {i : Fin n // i ≠ s}, (P ^ n) i j ≤ 1 - δ := by
    rw [← Finset.sum_subtype (p := fun a => a ≠ s) (Finset.univ.erase s) (by simp)]
    have h := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
      (fun j => (P ^ n) i j) (Finset.mem_univ s)
    rw [hsum] at h
    linarith [hdle i]
  have hb : ‖z‖ ^ n ≤ 1 - δ := by
    apply le_of_mul_le_mul_right _ hi0
    calc
      ‖z‖ ^ n * ‖v i‖ = ‖(T ^ n).mulVec v i‖ := by
        rw [← norm_pow, ← norm_mul]
        congr 1
        exact (congrFun hpow i).symm
      _ ≤ ∑ j, ‖(T ^ n) i j * v j‖ := by
        rw [Matrix.mulVec, dotProduct]
        exact norm_sum_le _ _
      _ ≤ ∑ j : {a : Fin n // a ≠ s}, (P ^ n) i j * ‖v i‖ := by
        apply Finset.sum_le_sum
        intro a ha
        rw [norm_mul, hT, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp n i a)]
        exact mul_le_mul_of_nonneg_left (hi a ha) (hp n i a)
      _ ≤ (1 - δ) * ‖v i‖ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hrow hi0.le
  calc
    ‖z‖ = (‖z‖ ^ n : ℝ) ^ (1 / (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]
      rw [mul_one_div_cancel (by positivity : (n : ℝ) ≠ 0), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hb (by positivity)
