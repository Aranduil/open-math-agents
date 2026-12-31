import OMAStatements.S_mo_482878_c2

namespace OMA
section dets
open Finset Polynomial Matrix

lemma det_poly (n : ℕ) (v : Fin n → ℚ) (p : ℕ → ℚ[X]) (c : ℕ → ℚ)
    (h : ∀ b, (p b).natDegree ≤ b ∧ (p b).coeff b = c b) :
    (Matrix.of fun i j : Fin n => (p j).eval (v i)).det
      = (∏ b ∈ range n, c b) * ∏ i : Fin n, ∏ j ∈ Ioi i, (v j - v i) := by
  rw [Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials v (fun j => p j)
    (fun i => (h i).1), Matrix.det_mul, Matrix.det_vandermonde, Matrix.det_of_isUpperTriangular,
    mul_comm, prod_range]
  · congr 1
    exact prod_congr rfl fun i _ => (h i).2
  · intro i j hij
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h j).1 hij)

/-- Cauchy-Binet in the form of Andréief. -/
lemma andreief (n N : ℕ) (A B : Fin N → Fin n → ℚ) (w : Fin N → ℚ) :
    ∑ l : Fin n → Fin N, (Matrix.of fun i a => A (l i) a).det * (Matrix.of fun i b => B (l i) b).det
        * ∏ i, w (l i)
      = n.factorial * (Matrix.of fun b a => ∑ x, w x * B x b * A x a).det := by
  have h1 : (Matrix.of fun b a => ∑ x, w x * B x b * A x a).det
      = ∑ l : Fin n → Fin N, (∏ i, w (l i) * B (l i) i) * (Matrix.of fun i a => A (l i) a).det := by
    have h := MultilinearMap.map_sum (Matrix.detRowAlternating (R := ℚ) (n := Fin n)).toMultilinearMap
      (fun b x => (w x * B x b) • A x)
    have e : (Matrix.of fun b a => ∑ x, w x * B x b * A x a)
        = fun b => ∑ x, (w x * B x b) • A x := by
      ext b a; simp [Finset.sum_apply]
    rw [e]
    refine h.trans (sum_congr rfl fun l _ => ?_)
    exact MultilinearMap.map_smul_univ _ (fun i => w (l i) * B (l i) i) (fun i => A (l i))
  have h2 : ∀ σ : Equiv.Perm (Fin n), ∑ l : Fin n → Fin N,
      (Matrix.of fun i a => A (l i) a).det * ((Equiv.Perm.sign σ : ℤ) : ℚ) * (∏ i, B (l (σ i)) i)
        * ∏ i, w (l i) = (Matrix.of fun b a => ∑ x, w x * B x b * A x a).det := by
    intro σ
    rw [h1]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ fun l => ?_
    have e1 : (Matrix.of fun i a => A ((Equiv.arrowCongr σ.symm (Equiv.refl _)) l i) a).det
        = ((Equiv.Perm.sign σ : ℤ) : ℚ) * (Matrix.of fun i a => A (l i) a).det := by
      rw [← Matrix.det_permute σ]
      rfl
    have e2 : ∏ i, w ((Equiv.arrowCongr σ.symm (Equiv.refl _)) l i) = ∏ i, w (l i) :=
      Equiv.prod_comp σ (fun i => w (l i))
    rw [e1, prod_mul_distrib, e2]
    change _ = (∏ i, w (l i)) * (∏ i, B (l (σ i)) i) * _
    ring
  calc _ = ∑ l : Fin n → Fin N, ∑ σ : Equiv.Perm (Fin n),
      (Matrix.of fun i a => A (l i) a).det * ((Equiv.Perm.sign σ : ℤ) : ℚ) * (∏ i, B (l (σ i)) i)
        * ∏ i, w (l i) := by
        refine sum_congr rfl fun l _ => ?_
        rw [Matrix.det_apply' (Matrix.of fun i b => B (l i) b), mul_sum, sum_mul]
        refine sum_congr rfl fun σ _ => ?_
        simp only [Matrix.of_apply]
        ring
    _ = _ := by
        rw [sum_comm, sum_congr rfl fun σ _ => h2 σ]
        simp [Fintype.card_perm]

/-- Sum over all functions of a symmetric function vanishing at repeated values. -/
lemma sym_sum (n N : ℕ) (g : (Fin n → Fin N) → ℚ)
    (hs : ∀ l (σ : Equiv.Perm (Fin n)), g (l ∘ σ) = g l)
    (h0 : ∀ l, ¬ Function.Injective l → g l = 0) :
    ∑ l, g l = n.factorial * ∑ l with StrictAnti l, g l := by
  classical
  have h1 : ∑ l, g l = ∑ l with Function.Injective l, g l := by
    rw [sum_filter]
    exact sum_congr rfl fun l _ => by
      split_ifs with h
      · rfl
      · exact h0 l h
  have h2 : ∑ l with Function.Injective l, g l
      = ∑ q ∈ (univ : Finset (Equiv.Perm (Fin n))) ×ˢ
          (univ.filter fun l : Fin n → Fin N => StrictAnti l), g q.2 := by
    symm
    refine sum_bij (fun q _ => q.2 ∘ q.1) ?_ ?_ ?_ ?_
    · rintro ⟨σ, l⟩ h
      simp only [mem_product, mem_filter, mem_univ, true_and] at h ⊢
      exact h.injective.comp σ.injective
    · rintro ⟨σ, l⟩ h ⟨τ, m⟩ h' e
      simp only [mem_product, mem_filter, mem_univ, true_and] at h h'
      have e' : l ∘ σ = m ∘ τ := e
      have r : Set.range (l ∘ Fin.rev) = Set.range (m ∘ Fin.rev) := by
        rw [Fin.rev_surjective.range_comp, Fin.rev_surjective.range_comp,
          ← σ.surjective.range_comp l, ← τ.surjective.range_comp m, e']
      have r2 := (StrictMono.range_inj (h.comp Fin.rev_strictAnti)
        (h'.comp Fin.rev_strictAnti)).1 r
      have r3 : l = m := by
        funext i
        have := congrFun r2 (Fin.rev i)
        simpa using this
      subst r3
      have : σ = τ := by
        ext i
        exact congrArg Fin.val (h.injective (congrFun e' i))
      rw [this]
    · intro l h
      simp only [mem_filter, mem_univ, true_and] at h
      refine ⟨(Fin.revPerm * (Tuple.sort l)⁻¹, l ∘ Tuple.sort l ∘ Fin.rev), ?_, ?_⟩
      · simp only [mem_product, mem_filter, mem_univ, true_and]
        have : StrictMono (l ∘ Tuple.sort l) :=
          (Tuple.monotone_sort l).strictMono_of_injective (h.comp (Tuple.sort l).injective)
        exact this.comp_strictAnti Fin.rev_strictAnti
      · funext i
        simp
    · rintro ⟨σ, l⟩ _
      exact (hs l σ).symm
  rw [h1, h2, sum_product]
  simp [Fintype.card_perm]
end dets
section polys
open Finset Polynomial

/-- `(1 + X)^p (1 - X)^q`. -/
noncomputable def ff (p q : ℕ) : ℚ[X] := (1 + X) ^ p * (1 - X) ^ q

lemma ff_ode (p q : ℕ) : (1 - X ^ 2) * derivative (ff p q)
    = (C ((p : ℚ) - q) - C ((p : ℚ) + q) * X) * ff p q := by
  have h1 : (1 + X) * derivative ((1 + X : ℚ[X]) ^ p) = C (p : ℚ) * (1 + X) ^ p := by
    cases p with
    | zero => simp
    | succ p => rw [derivative_pow]; simp [pow_succ]; ring
  have h2 : (1 - X) * derivative ((1 - X : ℚ[X]) ^ q) = -(C (q : ℚ) * (1 - X) ^ q) := by
    cases q with
    | zero => simp
    | succ p => rw [derivative_pow]; simp [pow_succ]; ring
  rw [ff, derivative_mul]
  calc _ = ((1 + X) * derivative ((1 + X : ℚ[X]) ^ p)) * (1 - X) * (1 - X) ^ q
        + (1 + X) * (1 + X) ^ p * ((1 - X) * derivative ((1 - X : ℚ[X]) ^ q)) := by ring
    _ = _ := by rw [h1, h2]; simp only [C_sub, C_add]; ring

lemma ff_zero (p q : ℕ) : (ff p q).coeff 0 = 1 := by
  simp [ff, coeff_zero_eq_eval_zero]

lemma ff_one (p q : ℕ) : (ff p q).coeff 1 = (p : ℚ) - q := by
  have h := congrArg (fun P => coeff P 0) (ff_ode p q)
  simp only [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul_zero,
    coeff_derivative, ff_zero, pow_two] at h
  simpa using h

lemma ff_rec (p q r : ℕ) : ((r : ℚ) + 2) * (ff p q).coeff (r + 2)
    = ((p : ℚ) - q) * (ff p q).coeff (r + 1) - ((p : ℚ) + q - r) * (ff p q).coeff r := by
  have h := congrArg (fun P => coeff P (r + 1)) (ff_ode p q)
  simp only [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul,
    coeff_derivative, pow_two] at h
  have h3 : (X * derivative (ff p q)).coeff r = r * (ff p q).coeff r := by
    cases r with
    | zero => simp
    | succ r => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  rw [h3] at h
  push_cast at h
  linarith

/-- Even and odd coefficient polynomials in the square. -/
noncomputable def eo (T : ℚ) : ℕ → ℚ[X] × ℚ[X]
  | 0 => (1, C 2)
  | b + 1 =>
    let e := C (1 / (2 * (b : ℚ) + 2)) * (C 2 * ((eo T b).2 * X) - C (T - 2 * b) * (eo T b).1)
    (e, C (1 / (2 * (b : ℚ) + 3)) * (C 2 * e - C (T - 2 * b - 1) * (eo T b).2))

lemma eo_deg (T : ℚ) (b : ℕ) :
    ((eo T b).1.natDegree ≤ b ∧ (eo T b).1.coeff b = 2 ^ (2 * b) / (2 * b).factorial) ∧
    ((eo T b).2.natDegree ≤ b ∧ (eo T b).2.coeff b = 2 ^ (2 * b + 1) / (2 * b + 1).factorial) := by
  induction b with
  | zero => simp [eo]
  | succ b ih =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih
    have a1 : (eo T (b + 1)).1.natDegree ≤ b + 1 := by
      refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
      · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        simpa using h3
      · exact (natDegree_C_mul_le _ _).trans (by omega)
    have a2 : (eo T (b + 1)).1.coeff (b + 1)
        = 2 ^ (2 * (b + 1)) / (2 * (b + 1)).factorial := by
      change (C _ * (C 2 * ((eo T b).2 * X) - C _ * (eo T b).1)).coeff (b + 1) = _
      rw [coeff_C_mul, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X, h4,
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 (Nat.lt_succ_self b)),
        show 2 * (b + 1) = 2 * b + 1 + 1 by ring, Nat.factorial_succ (2 * b + 1)]
      have : ((2 * b + 1).factorial : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    refine ⟨⟨a1, a2⟩, ?_, ?_⟩
    · refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
      · exact (natDegree_C_mul_le _ _).trans a1
      · exact (natDegree_C_mul_le _ _).trans (by omega)
    · change (C _ * (C 2 * (eo T (b + 1)).1 - C _ * (eo T b).2)).coeff (b + 1) = _
      rw [coeff_C_mul, coeff_sub, coeff_C_mul, coeff_C_mul, a2,
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h3 (Nat.lt_succ_self b)),
        Nat.factorial_succ (2 * (b + 1))]
      have : ((2 * (b + 1)).factorial : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring

lemma eo_eval (p q : ℕ) (y : ℚ) (hy : (p : ℚ) - q = 2 * y) (b : ℕ) :
    (ff p q).coeff (2 * b) = (eo ((p : ℚ) + q) b).1.eval (y ^ 2) ∧
    (ff p q).coeff (2 * b + 1) = y * (eo ((p : ℚ) + q) b).2.eval (y ^ 2) := by
  induction b with
  | zero => simp [eo, ff_zero, ff_one, hy]; ring
  | succ b ih =>
    obtain ⟨h1, h2⟩ := ih
    have a1 : (ff p q).coeff (2 * (b + 1)) = (eo ((p : ℚ) + q) (b + 1)).1.eval (y ^ 2) := by
      have h := ff_rec p q (2 * b)
      change _ = (C _ * (C 2 * ((eo _ b).2 * X) - C _ * (eo _ b).1)).eval (y ^ 2)
      simp only [eval_mul, eval_sub, eval_C, eval_X]
      rw [h1, h2, hy] at h
      have h5 : (2 * (b : ℚ) + 2) ≠ 0 := by positivity
      rw [show 2 * (b + 1) = 2 * b + 2 by ring, one_div, eq_inv_mul_iff_mul_eq₀ h5]
      push_cast at h
      linarith
    refine ⟨a1, ?_⟩
    have h := ff_rec p q (2 * b + 1)
    change _ = y * (C _ * (C 2 * (eo _ (b + 1)).1 - C _ * (eo _ b).2)).eval (y ^ 2)
    simp only [eval_mul, eval_sub, eval_C]
    rw [show 2 * b + 1 + 1 = 2 * (b + 1) by ring, a1, h2, hy] at h
    have h5 : (2 * (b : ℚ) + 3) ≠ 0 := by positivity
    rw [show 2 * (b + 1) + 1 = 2 * b + 1 + 2 by ring]
    refine mul_left_cancel₀ h5 ?_
    push_cast at h
    field_simp
    linarith

lemma ch_desc (a m s : ℕ) :
    (a + m).choose (a + s) * (a + s).descFactorial a = (a + m).descFactorial a * m.choose s := by
  have h1 := Nat.choose_mul (n := a + m) (k := a + s) (s := a) (by omega)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at h1
  calc _ = a.factorial * ((a + m).choose (a + s) * (a + s).choose a) := by ring
    _ = _ := by rw [h1]; ring

lemma moment (K a r : ℕ) (h : a ≤ K) :
    ∑ x ∈ range (K + 1), (K.choose x : ℚ) * (x.descFactorial a : ℚ)
        * (ff (K + 2 + x) (K - x)).coeff r
      = (K.descFactorial a : ℚ) * 2 ^ (K - a) * ((K + 2 + a).choose r : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have key : ∑ x ∈ range (a + m + 1), C (((a + m).choose x : ℚ) * (x.descFactorial a : ℚ))
      * ff (a + m + 2 + x) (a + m - x)
      = C (((a + m).descFactorial a : ℚ) * 2 ^ m) * (1 + X) ^ (a + m + 2 + a) := by
    rw [add_assoc a m 1, sum_range_add, sum_eq_zero, zero_add]
    · have e : ∀ s ∈ range (m + 1), C (((a + m).choose (a + s) : ℚ) * ((a + s).descFactorial a : ℚ))
          * ff (a + m + 2 + (a + s)) (a + m - (a + s))
          = C ((a + m).descFactorial a : ℚ) * (1 + X) ^ (a + m + 2 + a)
            * ((1 + X) ^ s * (1 - X) ^ (m - s) * (m.choose s : ℚ[X])) := by
        intro s hs
        have := ch_desc a m s
        have e2 : ((a + m).choose (a + s) : ℚ) * ((a + s).descFactorial a : ℚ)
            = ((a + m).descFactorial a : ℚ) * (m.choose s : ℚ) := by exact_mod_cast this
        rw [e2, ff, show a + m - (a + s) = m - s by omega, C_mul,
          show C ((m.choose s : ℕ) : ℚ) = (m.choose s : ℚ[X]) from map_natCast _ _]
        ring
      rw [sum_congr rfl e, ← mul_sum, ← add_pow,
        show (1 + X + (1 - X) : ℚ[X]) = C 2 by
          rw [show (C 2 : ℚ[X]) = 2 from map_ofNat _ _]; ring, ← C_pow, C_mul]
      ring
    · intro x hx
      rw [Nat.descFactorial_of_lt (mem_range.1 hx)]
      simp
  have h2 := congrArg (fun P => coeff P r) key
  simp only [finsetSum_coeff, coeff_C_mul] at h2
  rw [h2, Nat.add_sub_cancel_left, coeff_one_add_X_pow]
end polys
section consts
open Finset

lemma prod_Ioo {M : Type*} [CommMonoid M] (F : ℕ → M) (i n : ℕ) :
    ∏ j ∈ Ioo i n, F j = ∏ m ∈ range (n - (i + 1)), F (i + 1 + m) := by
  rw [← prod_Ico_eq_prod_range]
  exact prod_congr (by ext; simp) fun _ _ => rfl

lemma tri_step (F : ℕ → ℕ → ℚ) (n : ℕ) :
    ∏ i ∈ Icc 1 (n + 1), ∏ j ∈ Icc i (n + 1), F i j
      = (∏ i ∈ Icc 1 n, ∏ j ∈ Icc i n, F i j) * ∏ i ∈ range (n + 1), F (i + 1) (n + 1) := by
  rw [prod_Icc_succ_top (by omega), Icc_self, prod_singleton,
    prod_congr rfl fun i hi => prod_Icc_succ_top (by have := (mem_Icc.1 hi).2; omega) _,
    prod_mul_distrib, mul_assoc, prod_range_succ]
  congr 2
  rw [show Icc 1 n = Ico 1 (n + 1) by ext; simp, prod_Ico_eq_prod_range]
  exact prod_congr (by simp) fun i _ => by rw [add_comm]

lemma asc (A m : ℕ) : (A.factorial : ℚ) * ∏ i ∈ range m, ((A : ℚ) + 1 + i) = (A + m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ← mul_assoc, ih, ← add_assoc, Nat.factorial_succ]
    push_cast; ring

lemma E1 (κ n : ℕ) : (∏ i ∈ Icc 1 n, ∏ j ∈ Icc i n, ((κ : ℚ) + 1 + i + j))
      * ∏ b ∈ range n, ((κ + 2 + 2 * b).factorial : ℚ)
    = ∏ a ∈ range n, ((κ + 2 + n + a).factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tri_step (fun i j => (κ : ℚ) + 1 + i + j),
      prod_range_succ (fun b => ((κ + 2 + 2 * b).factorial : ℚ)) n]
    have h1 := asc (κ + 2 + n) (n + 1)
    have h2 : ∏ i ∈ range (n + 1), ((κ : ℚ) + 1 + ((i + 1 : ℕ) : ℚ) + ((n + 1 : ℕ) : ℚ))
        = ∏ i ∈ range (n + 1), (((κ + 2 + n : ℕ) : ℚ) + 1 + i) :=
      prod_congr rfl fun i _ => by push_cast; ring
    have h3 : ((κ + 2 + n).factorial : ℚ) * ∏ a ∈ range (n + 1), ((κ + 2 + (n + 1) + a).factorial : ℚ)
        = (∏ a ∈ range n, ((κ + 2 + n + a).factorial : ℚ)) * (κ + 2 + n + n).factorial
          * (κ + 2 + n + (n + 1)).factorial := by
      rw [← prod_range_succ (fun a => ((κ + 2 + n + a).factorial : ℚ)),
        ← prod_range_succ (fun a => ((κ + 2 + n + a).factorial : ℚ)), prod_range_succ' _ (n + 1),
        mul_comm]
      congr 1
      exact prod_congr rfl fun a _ => by congr 2; ring
    have h4 : ((κ + 2 + n).factorial : ℚ) ≠ 0 := by positivity
    refine mul_left_cancel₀ h4 ?_
    rw [h3, ← ih, h2, ← h1, show κ + 2 + n + n = κ + 2 + 2 * n by ring]
    ring

lemma E2 (n : ℕ) : ∏ i ∈ Icc 1 n, ∏ j ∈ Icc i n, ((i : ℚ) + j - 1)
    = (∏ i ∈ range n, ∏ j ∈ Ioo i n, (2 * (n : ℚ) - i - j)) * ∏ i ∈ range n, ((n : ℚ) - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tri_step (fun i j => (i : ℚ) + j - 1), ih,
      prod_range_succ' (fun i => ∏ j ∈ Ioo i (n + 1), (2 * ((n + 1 : ℕ) : ℚ) - i - j)) n,
      prod_range_succ' (fun i : ℕ => ((n + 1 : ℕ) : ℚ) - i) n]
    have h1 : ∀ i ∈ range n, ∏ j ∈ Ioo (i + 1) (n + 1), (2 * ((n + 1 : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ) - j)
        = ∏ j ∈ Ioo i n, (2 * (n : ℚ) - i - j) := by
      intro i _
      rw [prod_Ioo, prod_Ioo]
      refine prod_congr (by congr 1; omega) fun m _ => by push_cast; ring
    have h2 : ∏ i ∈ range n, (((n + 1 : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ)) = ∏ i ∈ range n, ((n : ℚ) - i) :=
      prod_congr rfl fun i _ => by push_cast; ring
    have h3 : ∏ j ∈ Ioo 0 (n + 1), (2 * ((n + 1 : ℕ) : ℚ) - ((0 : ℕ) : ℚ) - j)
        = ∏ i ∈ range n, ((n : ℚ) + 2 + i) := by
      rw [prod_Ioo, ← prod_range_reflect]
      refine prod_congr (by simp) fun m hm => ?_
      have := mem_range.1 hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt this
      rw [show m + d + 1 + 1 - (0 + 1) - 1 - m = d by omega]
      push_cast; ring
    rw [prod_congr rfl h1, h2, h3, prod_range_succ' _ n]
    have h4 : ∏ i ∈ range n, ((((i + 1 : ℕ) + 1 : ℕ) : ℚ) + ((n + 1 : ℕ) : ℚ) - 1)
        = ∏ i ∈ range n, ((n : ℚ) + 2 + i) :=
      prod_congr rfl fun i _ => by push_cast; ring
    rw [h4]
    push_cast; ring

lemma E3 (n κ : ℕ) : (∏ b ∈ range n, (2 : ℚ) ^ (2 * b + 1)) * 2 ^ (n * κ)
    = (∏ a ∈ range n, (2 : ℚ) ^ (n + κ - a)) * ∏ i ∈ range n, ∏ _j ∈ Ioo i n, (2 : ℚ) := by
  have h : (2 : ℚ) ^ (n * κ) = ∏ _b ∈ range n, (2 : ℚ) ^ κ := by
    rw [prod_const, card_range, ← pow_mul, mul_comm]
  rw [h, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_range_reflect]
  refine prod_congr rfl fun a ha => ?_
  have := mem_range.1 ha
  rw [prod_const, Nat.card_Ioo, ← pow_add, ← pow_add]
  congr 1
  omega

lemma E4 (n κ : ℕ) : (∏ j ∈ range n, ((κ + 1 + j).factorial : ℚ))
      * ∏ a ∈ range n, ((n + κ).descFactorial a : ℚ) = ∏ _j ∈ range n, ((n + κ).factorial : ℚ) := by
  rw [← prod_range_reflect, ← prod_mul_distrib]
  refine prod_congr rfl fun a ha => ?_
  have := mem_range.1 ha
  rw [show κ + 1 + (n - 1 - a) = n + κ - a by omega]
  exact_mod_cast Nat.factorial_mul_descFactorial (show a ≤ n + κ by omega)
end consts
section hooks
open Finset

/-- Number of `m < n` with `i < f m`. -/
def cnt (f : ℕ → ℕ) (n i : ℕ) : ℕ := ∑ m ∈ range n, if i < f m then 1 else 0

lemma lt_cnt (f : ℕ → ℕ) (hf : Antitone f) (i j n : ℕ) : j < cnt f n i ↔ j < n ∧ i < f j := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [cnt, sum_range_succ, ← cnt]
    by_cases h : i < f n
    · have e : cnt f n i = n := by
        rw [cnt, sum_congr rfl fun m hm => if_pos (h.trans_le (hf (mem_range.1 hm).le))]
        simp
      rw [e, if_pos h]
      exact ⟨fun h1 => ⟨h1, h.trans_le (hf (Nat.lt_succ_iff.1 h1))⟩, fun h1 => h1.1⟩
    · rw [if_neg h, add_zero, ih]
      constructor
      · exact fun h1 => ⟨by omega, h1.2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨lt_of_le_of_ne (Nat.lt_succ_iff.1 h1) ?_, h2⟩
        rintro rfl
        exact h h2

lemma tele (u : ℚ) (c : ℕ) : (∏ i ∈ range c, (u + 1 - i)) * (u + 1 - c)
    = (∏ i ∈ range c, (u - i)) * (u + 1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [prod_range_succ, ih, prod_range_succ]
    push_cast; ring

lemma hook (g : ℕ → ℕ) (hg : Antitone g) (a : ℕ) (ha : ∀ m, g m ≤ a) (q : ℕ) :
    (∏ i ∈ range a, ((a : ℚ) - i + cnt g q i)) * ∏ m ∈ range q, ((a : ℚ) + 1 + m - g m)
      = (a + q).factorial := by
  induction q with
  | zero =>
    simp only [cnt, range_zero, sum_empty, prod_empty, mul_one, add_zero, Nat.cast_zero]
    rw [← prod_range_reflect, ← prod_range_add_one_eq_factorial]
    push_cast
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt this
    rw [show i + d + 1 - 1 - i = d by omega]
    push_cast; ring
  | succ q ih =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (ha q)
    have e1 : ∀ i ∈ range (g q), cnt g q i = q := fun i hi => by
      rw [cnt, sum_congr rfl fun m hm =>
        if_pos ((mem_range.1 hi).trans_le (hg (mem_range.1 hm).le))]
      simp
    have e2 : ∀ i, cnt g (q + 1) i = cnt g q i + if i < g q then 1 else 0 := fun i => by
      rw [cnt, sum_range_succ, ← cnt]
    have step : (∏ i ∈ range a, ((a : ℚ) - i + cnt g (q + 1) i)) * ((a : ℚ) + q + 1 - g q)
        = (∏ i ∈ range a, ((a : ℚ) - i + cnt g q i)) * ((a : ℚ) + q + 1) := by
      have s1 : ∀ F : ℕ → ℚ, ∏ i ∈ range a, F i
          = (∏ i ∈ range (g q), F i) * ∏ i ∈ range d, F (g q + i) := fun F => by
        conv_lhs => rw [hd]
        exact prod_range_add _ _ _
      rw [s1, s1]
      have s2 : ∏ i ∈ range (g q), ((a : ℚ) - i + cnt g (q + 1) i)
          = ∏ i ∈ range (g q), ((a : ℚ) + q + 1 - i) := prod_congr rfl fun i hi => by
        rw [e2, e1 i hi, if_pos (mem_range.1 hi)]; push_cast; ring
      have s3 : ∏ i ∈ range (g q), ((a : ℚ) - i + cnt g q i)
          = ∏ i ∈ range (g q), ((a : ℚ) + q - i) := prod_congr rfl fun i hi => by
        rw [e1 i hi]; ring
      have s4 : ∏ i ∈ range d, ((a : ℚ) - ((g q + i : ℕ) : ℚ) + cnt g (q + 1) (g q + i))
          = ∏ i ∈ range d, ((a : ℚ) - ((g q + i : ℕ) : ℚ) + cnt g q (g q + i)) :=
        prod_congr rfl fun i _ => by rw [e2, if_neg (by omega), add_zero]
      rw [s2, s3, s4]
      linear_combination (∏ i ∈ range d, ((a : ℚ) - ((g q + i : ℕ) : ℚ) + cnt g q (g q + i)))
        * tele ((a : ℚ) + q) (g q)
    rw [prod_range_succ, ← add_assoc, Nat.factorial_succ, Nat.cast_mul, ← ih]
    push_cast
    linear_combination (∏ m ∈ range q, ((a : ℚ) + 1 + m - g m)) * step

lemma falling (P c : ℕ) (h : c ≤ P) :
    (∏ i ∈ range c, ((P : ℚ) - i)) * (P - c).factorial = P.factorial := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← ih (by omega), prod_range_succ, show P - c = (P - (c + 1)) + 1 by omega,
      Nat.factorial_succ, show P - (c + 1) + 1 = P - c by omega, Nat.cast_mul,
      Nat.cast_sub (show c ≤ P by omega)]
    ring

/-- One row of the hook-content product. -/
lemma row (f : ℕ → ℕ) (hf : Antitone f) (n κ j : ℕ) (hj : j < n) (hk : f j ≤ κ + 1) :
    ∏ i ∈ range (f j), (((κ + 1 : ℕ) : ℚ) + j - i) / ((cnt f n i : ℚ) - j + f j - i - 1)
      = (κ + 1 + j).factorial / (n + κ).factorial * ((n + κ).choose (f j + (n - 1 - j)) : ℚ)
        * ∏ i ∈ Ioo j n, (((f j + (n - 1 - j) : ℕ) : ℚ) - ((f i + (n - 1 - i) : ℕ) : ℚ)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hj
  have h1 := hook (fun m => f (j + 1 + m)) (fun a b h => hf (by omega)) (f j)
    (fun m => hf (by omega)) q
  have h2 := falling (κ + 1 + j) (f j) (by omega)
  have h3 : ∏ i ∈ range (f j), ((cnt f (j + q + 1) i : ℚ) - j + f j - i - 1)
      = ∏ i ∈ range (f j), ((f j : ℚ) - i + cnt (fun m => f (j + 1 + m)) q i) := by
    refine prod_congr rfl fun i hi => ?_
    have : cnt f (j + q + 1) i = j + 1 + cnt (fun m => f (j + 1 + m)) q i := by
      rw [cnt, show j + q + 1 = j + 1 + q by ring, sum_range_add,
        sum_congr rfl fun m hm => if_pos ((mem_range.1 hi).trans_le
          (hf (Nat.lt_succ_iff.1 (mem_range.1 hm))))]
      simp [cnt]
    rw [this]; push_cast; ring
  have h4 : ∏ i ∈ Ioo j (j + q + 1), (((f j + (j + q + 1 - 1 - j) : ℕ) : ℚ)
        - ((f i + (j + q + 1 - 1 - i) : ℕ) : ℚ))
      = ∏ m ∈ range q, ((f j : ℚ) + 1 + m - f (j + 1 + m)) := by
    rw [prod_Ioo]
    refine prod_congr (by congr 1; omega) fun m hm => ?_
    have := mem_range.1 hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt this
    rw [show j + (m + d + 1) + 1 - 1 - j = m + d + 1 by omega,
      show j + (m + d + 1) + 1 - 1 - (j + 1 + m) = d by omega]
    push_cast; ring
  have h5 : ((j + q + 1 + κ).choose (f j + q) : ℚ) * (f j + q).factorial
      * (κ + 1 + j - f j).factorial = (j + q + 1 + κ).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show f j + q ≤ j + q + 1 + κ by omega)
    rw [show j + q + 1 + κ - (f j + q) = κ + 1 + j - f j by omega] at this
    exact_mod_cast this
  rw [prod_div_distrib, h3, h4, show j + q + 1 - 1 - j = q by omega]
  have h6 : ∏ i ∈ range (f j), (((κ + 1 : ℕ) : ℚ) + j - i)
      = ∏ i ∈ range (f j), (((κ + 1 + j : ℕ) : ℚ) - i) :=
    prod_congr rfl fun i _ => by push_cast; ring
  rw [h6, ← h2, ← h5]
  have n1 : ((f j + q).factorial : ℚ) ≠ 0 := by positivity
  have n2 : ((κ + 1 + j - f j).factorial : ℚ) ≠ 0 := by positivity
  have n3 : ((j + q + 1 + κ).choose (f j + q) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show f j + q ≤ j + q + 1 + κ by omega)).ne'
  have n4 : ∏ i ∈ range (f j), ((f j : ℚ) - i + cnt (fun m => f (j + 1 + m)) q i) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact n1 h1.symm
  rw [div_eq_iff n4]
  field_simp
  linear_combination (-(∏ i ∈ range (f j), (((κ + 1 + j : ℕ) : ℚ) - i))) * h1
end hooks
section dval
open Finset Polynomial

lemma prodFin (n : ℕ) (F : ℕ → ℕ → ℚ) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, F i j = ∏ i ∈ range n, ∏ j ∈ Ioo i n, F i j := by
  rw [prod_range]
  refine prod_congr rfl fun i _ => ?_
  refine prod_nbij (fun j => (j : ℕ)) ?_ ?_ ?_ fun _ _ => rfl
  · intro j hj
    simp only [mem_Ioi, mem_Ioo] at hj ⊢
    exact ⟨hj, j.2⟩
  · intro a _ b _ h
    exact Fin.ext h
  · intro j hj
    simp only [coe_Ioo, Set.mem_Ioo] at hj
    exact ⟨⟨j, hj.2⟩, by simpa [Fin.lt_def] using hj.1, rfl⟩

lemma bin_split (P y a z : ℕ) (hy : 0 < y) (h : P = y + z) :
    ((P - a).choose y : ℚ) = (P - a).factorial * (z.descFactorial a : ℚ)
      / (y.factorial * z.factorial) := by
  subst h
  by_cases ha : a ≤ z
  · have h1 := Nat.choose_mul_factorial_mul_factorial (show y ≤ y + z - a by omega)
    rw [show y + z - a - y = z - a by omega] at h1
    have h2 := Nat.factorial_mul_descFactorial ha
    rw [eq_div_iff (by positivity), ← h1, ← h2]
    push_cast; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.descFactorial_of_lt (by omega)]
    simp

lemma dval (n κ : ℕ) :
    (Matrix.of fun b a : Fin n => ((n + κ + 2 + a).choose (2 * b + 1) : ℚ)).det
      = (∏ a ∈ range n, ((κ + 2 + n + a).factorial : ℚ))
        / ((∏ b ∈ range n, ((2 * b + 1).factorial : ℚ))
          * ∏ b ∈ range n, ((κ + 2 + 2 * b).factorial : ℚ))
        * ∏ i ∈ range n, ∏ j ∈ Ioo i n, (2 * ((j : ℚ) - i)) := by
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm]
  have e : ∀ b a : Fin n, ((n + κ + 2 + (Fin.rev a : Fin n)).choose (2 * (Fin.rev b : Fin n) + 1) : ℚ)
      = (1 / (((2 * (n - 1 - b) + 1).factorial : ℚ) * (κ + 2 + 2 * b).factorial))
        * (((κ + 2 + n + (n - 1 - a)).factorial : ℚ) * ((κ + 2 + 2 * b).descFactorial a : ℚ)) := by
    intro b a
    have hb := b.2
    have ha := a.2
    have := bin_split (2 * n + κ + 1) (2 * (n - 1 - b) + 1) a (κ + 2 + 2 * b) (by omega) (by omega)
    rw [Fin.val_rev, Fin.val_rev, show n + κ + 2 + (n - (a + 1)) = 2 * n + κ + 1 - a by omega,
      show n - ((b : ℕ) + 1) = n - 1 - b by omega, this,
      show κ + 2 + n + (n - 1 - a) = 2 * n + κ + 1 - a by omega]
    ring
  have e2 : ((Matrix.of fun b a : Fin n => ((n + κ + 2 + a).choose (2 * b + 1) : ℚ)).submatrix
      Fin.revPerm Fin.revPerm) = Matrix.of fun b a : Fin n =>
        (1 / (((2 * (n - 1 - b) + 1).factorial : ℚ) * (κ + 2 + 2 * b).factorial))
        * (Matrix.of fun b a : Fin n => ((κ + 2 + n + (n - 1 - a)).factorial : ℚ)
          * (Matrix.of fun b a : Fin n => (descPochhammer ℚ a).eval
              ((κ + 2 + 2 * b : ℕ) : ℚ)) b a) b a := by
    ext b a
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.revPerm_apply,
      descPochhammer_eval_eq_descFactorial]
    exact e b a
  rw [e2, Matrix.det_mul_column, Matrix.det_mul_row,
    det_poly n (fun b : Fin n => ((κ + 2 + 2 * b : ℕ) : ℚ)) (fun a => descPochhammer ℚ a) (fun _ => 1)
      fun b => ⟨(descPochhammer_natDegree ℚ b).le, by
        have := monic_descPochhammer ℚ b
        rwa [Monic, leadingCoeff, descPochhammer_natDegree] at this⟩,
    prodFin n (fun i j => ((κ + 2 + 2 * j : ℕ) : ℚ) - ((κ + 2 + 2 * i : ℕ) : ℚ)),
    ← prod_range (fun b => 1 / (((2 * (n - 1 - b) + 1).factorial : ℚ) * (κ + 2 + 2 * b).factorial)),
    ← prod_range (fun a => ((κ + 2 + n + (n - 1 - a)).factorial : ℚ)),
    prod_range_reflect (fun a => ((κ + 2 + n + a).factorial : ℚ)), prod_div_distrib,
    prod_mul_distrib, prod_range_reflect (fun a => ((2 * a + 1).factorial : ℚ))]
  have e3 : ∏ i ∈ range n, ∏ j ∈ Ioo i n, (((κ + 2 + 2 * j : ℕ) : ℚ) - ((κ + 2 + 2 * i : ℕ) : ℚ))
      = ∏ i ∈ range n, ∏ j ∈ Ioo i n, (2 * ((j : ℚ) - i)) :=
    prod_congr rfl fun i _ => prod_congr rfl fun j _ => by push_cast; ring
  rw [e3]
  simp only [prod_const_one, one_mul]
  ring
end dval
section main
open Finset Polynomial OMA.S_mo_482878_c2

lemma filter_len (p : ℕ → Bool) (μ : List ℕ) :
    (μ.filter p).length = ∑ m ∈ range μ.length, if p (μ.getD m 0) = true then 1 else 0 := by
  induction μ with
  | nil => simp
  | cons a μ ih =>
    rw [List.length_cons, sum_range_succ', List.filter_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ← ih]
    split_ifs <;> simp

lemma col_eq (μ : List ℕ) (i : ℕ) : col μ i = cnt (fun m => μ.getD m 0) μ.length i := by
  rw [col, filter_len, cnt]
  simp

lemma conj_getD (k : ℕ) (μ : List ℕ) (i : ℕ) (h : i < k) : (conjugate k μ).getD i 0 = col μ i := by
  simp [conjugate, List.getD_eq_getElem?_getD, h]

lemma conj_len (k : ℕ) (μ : List ℕ) : (conjugate k μ).length = k := by simp [conjugate]

lemma col_conj (f : ℕ → ℕ) (hf : Antitone f) (μ : List ℕ) (hμ : (fun m => μ.getD m 0) = f) (k j : ℕ)
    (hj : j < μ.length) (hk : f j ≤ k) : col (conjugate k μ) j = f j := by
  rw [col_eq, conj_len, cnt]
  have : ∀ i ∈ range k, (if j < (conjugate k μ).getD i 0 then 1 else 0)
      = if i < f j then 1 else 0 := fun i hi => by
    rw [conj_getD k μ i (mem_range.1 hi), col_eq, hμ]
    simp only [lt_cnt f hf, hj, true_and]
  rw [sum_congr rfl this, ← card_filter]
  have : (range k).filter (fun i => i < f j) = range (f j) := by ext; simp; omega
  rw [this, card_range]

/-- `x_j = λ_j + n - 1 - j`. -/
def xx (f : ℕ → ℕ) (n j : ℕ) : ℕ := f j + (n - 1 - j)

lemma glDim_eq (f : ℕ → ℕ) (hf : Antitone f) (μ : List ℕ) (hμ : (fun m => μ.getD m 0) = f)
    (n κ : ℕ) (hn : μ.length = n) (hk : ∀ j, f j ≤ κ + 1) :
    glDim (κ + 1) (conjugate (κ + 1) μ)
      = ∏ j ∈ range n, ((κ + 1 + j).factorial / (n + κ).factorial * ((n + κ).choose (xx f n j) : ℚ)
        * ∏ i ∈ Ioo j n, ((xx f n j : ℚ) - xx f n i)) := by
  subst hn
  rw [glDim, conj_len, prod_comm' (t' := range μ.length) (s' := fun j => range (f j))]
  · refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    refine Eq.trans (prod_congr rfl fun i hi => ?_) (row f hf μ.length κ j hj' (hk j))
    have hi' : i < κ + 1 := (mem_range.1 hi).trans_le (hk j)
    rw [conj_getD _ _ _ hi', col_conj f hf μ hμ _ _ hj' (hk j), col_eq, hμ]
  · intro i j
    simp only [mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      rw [conj_getD _ _ _ h1, col_eq, hμ, lt_cnt f hf] at h2
      exact ⟨h2.2, h2.1⟩
    · rintro ⟨h1, h2⟩
      have h3 := h1.trans_le (hk j)
      refine ⟨h3, ?_⟩
      rw [conj_getD _ _ _ h3, col_eq, hμ, lt_cnt f hf]
      exact ⟨h2, h1⟩

lemma spDim_eq (f : ℕ → ℕ) (μ : List ℕ) (hμ : (fun m => μ.getD m 0) = f) (n : ℕ) :
    spDim n μ = (∏ i ∈ range n, ∏ j ∈ Ioo i n,
        ((((xx f n i : ℚ) + 1) ^ 2 - ((xx f n j : ℚ) + 1) ^ 2)
          / (((j : ℚ) - i) * (2 * (n : ℚ) - i - j))))
      * ∏ i ∈ range n, (((xx f n i : ℚ) + 1) / ((n : ℚ) - i)) := by
  have hx : ∀ i, i < n → (xx f n i : ℚ) + 1 = (μ.getD i 0 : ℚ) + n - i := by
    intro i hi
    rw [show μ.getD i 0 = f i from congrFun hμ i, xx]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi
    rw [show i + d + 1 - 1 - i = d by omega]
    push_cast; ring
  rw [spDim]
  congr 1
  · refine prod_congr rfl fun i hi => prod_congr rfl fun j hj => ?_
    rw [hx i (mem_range.1 hi), hx j (mem_Ioo.1 hj).2]
    congr 1 <;> ring
  · exact prod_congr rfl fun i hi => by rw [hx i (mem_range.1 hi)]

lemma box_spec : ∀ (n b : ℕ) (μ : List ℕ), μ ∈ boxPartitions n b →
    μ.length = n ∧ Antitone (fun m => μ.getD m 0) ∧ ∀ m, μ.getD m 0 ≤ b
  | 0, b, μ, h => by
    simp only [boxPartitions, List.mem_singleton] at h
    subst h
    exact ⟨rfl, fun _ _ _ => by simp, by simp⟩
  | n + 1, b, μ, h => by
    simp only [boxPartitions, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨a, ha, ν, hν, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := box_spec n a ν hν
    refine ⟨by simp [h1], antitone_nat_of_succ_le fun m => ?_, fun m => ?_⟩
    · cases m with
      | zero => simpa using h3 0
      | succ m => simpa only [List.getD_cons_succ] using h2 (Nat.le_succ m)
    · cases m with
      | zero => simp; omega
      | succ m => simpa only [List.getD_cons_succ] using (h3 m).trans (by omega)

lemma box_mem : ∀ (n b : ℕ) (f : ℕ → ℕ), Antitone f → f 0 ≤ b →
    List.ofFn (fun i : Fin n => f i) ∈ boxPartitions n b
  | 0, b, f, _, _ => by simp [boxPartitions]
  | n + 1, b, f, hf, h => by
    simp only [boxPartitions, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨f 0, by omega, _, box_mem n (f 0) (fun i => f (i + 1)) (fun _ _ h => hf (by omega))
      (hf (by omega)), ?_⟩
    simp [List.ofFn_succ]

lemma box_nodup : ∀ n b : ℕ, (boxPartitions n b).Nodup
  | 0, _ => by simp [boxPartitions]
  | n + 1, b => by
    rw [boxPartitions, List.nodup_flatMap]
    refine ⟨fun a _ => (box_nodup n a).map (List.cons_injective), ?_⟩
    refine List.nodup_range.imp fun {a c} hac => ?_
    rw [Function.onFun, List.disjoint_left]
    intro μ h1 h2
    simp only [List.mem_map] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    exact hac (List.cons.inj h).1.symm

lemma box_sum (n κ : ℕ) (F : List ℕ → ℚ) (G : (Fin n → Fin (n + κ + 1)) → ℚ)
    (h : ∀ μ ∈ boxPartitions n (κ + 1), ∀ l : Fin n → Fin (n + κ + 1),
      (∀ i, (l i : ℕ) = xx (fun m => μ.getD m 0) n i) → F μ = G l) :
    ((boxPartitions n (κ + 1)).map F).sum = ∑ l with StrictAnti l, G l := by
  classical
  rw [← List.sum_toFinset _ (box_nodup n (κ + 1))]
  have hb : ∀ μ ∈ boxPartitions n (κ + 1), ∀ i : Fin n,
      xx (fun m => μ.getD m 0) n i < n + κ + 1 := fun μ hμ i => by
    have := (box_spec _ _ _ hμ).2.2 i
    have := i.2
    simp only [xx]; omega
  refine sum_bij (fun μ hμ i => ⟨xx (fun m => μ.getD m 0) n i, hb μ (List.mem_toFinset.1 hμ) i⟩)
    ?_ ?_ ?_ ?_
  · intro μ hμ
    have h2 := (box_spec _ _ _ (List.mem_toFinset.1 hμ)).2.1
    simp only [mem_filter, mem_univ, true_and]
    intro i j hij
    have hij' : (i : ℕ) < j := hij
    have h3 := h2 hij'.le
    have := j.2
    simp only [Fin.lt_def, xx] at h3 ⊢
    omega
  · intro μ hμ ν hν e
    have h1 := (box_spec _ _ _ (List.mem_toFinset.1 hμ)).1
    have h2 := (box_spec _ _ _ (List.mem_toFinset.1 hν)).1
    refine List.ext_getElem (h1.trans h2.symm) fun i hi hi' => ?_
    have := congrArg Fin.val (congrFun e ⟨i, by omega⟩)
    simp only [xx, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at this
    omega
  · intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl
    have hstep : ∀ i j : Fin n, i ≤ j → (l j : ℕ) + (j - i) ≤ l i := by
      intro i j hij
      obtain ⟨i, hi⟩ := i
      obtain ⟨j, hj⟩ := j
      simp only [Fin.mk_le_mk] at hij
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 := ih (by omega) (by omega)
        have h2 : l ⟨i + (d + 1), hj⟩ < l ⟨i + d, by omega⟩ := hl (by simp [Fin.lt_def])
        simp only [Fin.lt_def] at h1 h2 ⊢
        omega
    let f : ℕ → ℕ := fun m => if hm : m < n then (l ⟨m, hm⟩ : ℕ) - (n - 1 - m) else 0
    have hlow : ∀ m (hm : m < n), n - 1 - m ≤ l ⟨m, hm⟩ := fun m hm => by
      have := hstep ⟨m, hm⟩ ⟨n - 1, by omega⟩ (by simp [Fin.le_def]; omega)
      simp only at this
      omega
    have hf : Antitone f := by
      intro a b hab
      by_cases hb : b < n
      · have ha : a < n := by omega
        have := hstep ⟨a, ha⟩ ⟨b, hb⟩ hab
        have := hlow b hb
        simp only [f, dif_pos ha, dif_pos hb]
        simp only at *
        omega
      · simp [f, dif_neg hb]
    have hf0 : f 0 ≤ κ + 1 := by
      by_cases h0 : 0 < n
      · have := (l ⟨0, h0⟩).2
        simp only [f, dif_pos h0]
        omega
      · simp [f, dif_neg h0]
    refine ⟨List.ofFn (fun i : Fin n => f i), List.mem_toFinset.2 (box_mem n _ f hf hf0), ?_⟩
    funext i
    apply Fin.ext
    have := hlow i i.2
    simp only [xx]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    simp only [f, dif_pos i.2]
    have h9 : n - 1 - (i : ℕ) ≤ (l i : ℕ) := this
    change (l i : ℕ) - (n - 1 - i) + (n - 1 - i) = l i
    omega
  · intro μ hμ
    exact h μ (List.mem_toFinset.1 hμ) _ fun i => rfl

lemma prod2 {n : ℕ} (F G : ℕ → ℕ → ℚ) :
    (∏ i ∈ range n, ∏ j ∈ Ioo i n, F i j) * (∏ i ∈ range n, ∏ j ∈ Ioo i n, G i j)
      = ∏ i ∈ range n, ∏ j ∈ Ioo i n, (F i j * G i j) := by
  simp only [prod_mul_distrib]

/-- The two alternating factors at a point configuration. -/
lemma dets (n κ : ℕ) (x : ℕ → ℕ) (l : Fin n → Fin (n + κ + 1)) (hl : ∀ i, (l i : ℕ) = x i)
    (hx : ∀ i < n, x i ≤ n + κ) :
    (Matrix.of fun i a : Fin n => ((l i : ℕ).descFactorial a : ℚ)).det
      * (Matrix.of fun i b : Fin n =>
          (ff (n + κ + 2 + (l i : ℕ)) (n + κ - (l i : ℕ))).coeff (2 * b + 1)).det
      = (∏ b ∈ range n, ((2 : ℚ) ^ (2 * b + 1) / (2 * b + 1).factorial))
        * (∏ i ∈ range n, ((x i : ℚ) + 1))
        * ((∏ i ∈ range n, ∏ j ∈ Ioo i n, ((x i : ℚ) - x j))
          * ∏ i ∈ range n, ∏ j ∈ Ioo i n, (((x i : ℚ) + 1) ^ 2 - ((x j : ℚ) + 1) ^ 2)) := by
  have h1 : (Matrix.of fun i a : Fin n => ((l i : ℕ).descFactorial a : ℚ)).det
      = ∏ i ∈ range n, ∏ j ∈ Ioo i n, ((x j : ℚ) - x i) := by
    have e : (Matrix.of fun i a : Fin n => ((l i : ℕ).descFactorial a : ℚ))
        = Matrix.of fun i a : Fin n => (descPochhammer ℚ a).eval ((x i : ℕ) : ℚ) := by
      ext i a
      simp only [Matrix.of_apply, descPochhammer_eval_eq_descFactorial, hl]
    rw [e, det_poly n (fun i : Fin n => ((x i : ℕ) : ℚ)) (fun a => descPochhammer ℚ a) (fun _ => 1)
      fun b => ⟨(descPochhammer_natDegree ℚ b).le, by
        have := monic_descPochhammer ℚ b
        rwa [Monic, leadingCoeff, descPochhammer_natDegree] at this⟩,
      prodFin n (fun i j => ((x j : ℕ) : ℚ) - x i)]
    simp
  have h2 : (Matrix.of fun i b : Fin n =>
        (ff (n + κ + 2 + (l i : ℕ)) (n + κ - (l i : ℕ))).coeff (2 * b + 1)).det
      = (∏ i ∈ range n, ((x i : ℚ) + 1))
        * ((∏ b ∈ range n, ((2 : ℚ) ^ (2 * b + 1) / (2 * b + 1).factorial))
          * ∏ i ∈ range n, ∏ j ∈ Ioo i n, (((x j : ℚ) + 1) ^ 2 - ((x i : ℚ) + 1) ^ 2)) := by
    have e : (Matrix.of fun i b : Fin n =>
        (ff (n + κ + 2 + (l i : ℕ)) (n + κ - (l i : ℕ))).coeff (2 * b + 1))
        = Matrix.of fun i b : Fin n => ((x i : ℚ) + 1) * (Matrix.of fun i b : Fin n =>
          (eo (2 * ((n + κ : ℕ) : ℚ) + 2) b).2.eval (((x i : ℚ) + 1) ^ 2)) i b := by
      ext i b
      have hi := hx i i.2
      simp only [Matrix.of_apply, hl]
      have c : ((n + κ - x i : ℕ) : ℚ) = ((n + κ : ℕ) : ℚ) - x i := Nat.cast_sub hi
      rw [(eo_eval (n + κ + 2 + x i) (n + κ - x i) ((x i : ℚ) + 1)
        (by rw [c]; push_cast; ring) b).2]
      congr 4
      rw [c]; push_cast; ring
    rw [e, Matrix.det_mul_column, ← prod_range (fun i => (x i : ℚ) + 1),
      det_poly n (fun i : Fin n => ((x i : ℚ) + 1) ^ 2) (fun b => (eo (2 * ((n + κ : ℕ) : ℚ) + 2) b).2)
        _ (fun b => (eo_deg _ b).2),
      prodFin n (fun i j => ((x j : ℚ) + 1) ^ 2 - ((x i : ℚ) + 1) ^ 2)]
  have h3 : (∏ i ∈ range n, ∏ j ∈ Ioo i n, ((x j : ℚ) - x i))
        * (∏ i ∈ range n, ∏ j ∈ Ioo i n, (((x j : ℚ) + 1) ^ 2 - ((x i : ℚ) + 1) ^ 2))
      = (∏ i ∈ range n, ∏ j ∈ Ioo i n, ((x i : ℚ) - x j))
        * ∏ i ∈ range n, ∏ j ∈ Ioo i n, (((x i : ℚ) + 1) ^ 2 - ((x j : ℚ) + 1) ^ 2) := by
    rw [prod2, prod2]
    exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring
  rw [h1, h2, ← h3]
  ring

end main
section final
open Finset Polynomial OMA.S_mo_482878_c2

lemma term_eq (n κ : ℕ) (μ : List ℕ) (hμ : μ ∈ boxPartitions n (κ + 1))
    (l : Fin n → Fin (n + κ + 1)) (hl : ∀ i, (l i : ℕ) = xx (fun m => μ.getD m 0) n i) :
    glDim (κ + 1) (conjugate (κ + 1) μ) * spDim n μ
      = ((∏ j ∈ range n, ((κ + 1 + j).factorial : ℚ)) / (∏ _j ∈ range n, ((n + κ).factorial : ℚ))
          / ((∏ i ∈ range n, ∏ j ∈ Ioo i n, ((j : ℚ) - i))
            * (∏ i ∈ range n, ∏ j ∈ Ioo i n, (2 * (n : ℚ) - i - j)) * ∏ i ∈ range n, ((n : ℚ) - i))
          * ((∏ b ∈ range n, ((2 * b + 1).factorial : ℚ)) / ∏ b ∈ range n, (2 : ℚ) ^ (2 * b + 1)))
        * ((Matrix.of fun i a : Fin n => ((l i : ℕ).descFactorial a : ℚ)).det
          * (Matrix.of fun i b : Fin n =>
              (ff (n + κ + 2 + (l i : ℕ)) (n + κ - (l i : ℕ))).coeff (2 * b + 1)).det
          * ∏ i, ((n + κ).choose (l i : ℕ) : ℚ)) := by
  obtain ⟨h1, h2, h3⟩ := box_spec _ _ _ hμ
  have hx : ∀ i < n, xx (fun m => μ.getD m 0) n i ≤ n + κ := fun i hi => by
    have := h3 i
    simp only [xx]; omega
  have hw : ∏ i, ((n + κ).choose (l i : ℕ) : ℚ)
      = ∏ i ∈ range n, ((n + κ).choose (xx (fun m => μ.getD m 0) n i) : ℚ) := by
    rw [prod_range]
    exact prod_congr rfl fun i _ => by rw [hl]
  rw [glDim_eq _ h2 μ rfl n κ h1 h3, spDim_eq _ μ rfl n, dets n κ _ l hl hx, hw]
  simp only [prod_mul_distrib, prod_div_distrib]
  have n1 : ∏ b ∈ range n, ((2 * b + 1).factorial : ℚ) ≠ 0 :=
    prod_ne_zero_iff.2 fun _ _ => by positivity
  have n2 : ∏ b ∈ range n, (2 : ℚ) ^ (2 * b + 1) ≠ 0 :=
    prod_ne_zero_iff.2 fun _ _ => by positivity
  field_simp

lemma strict_sum (n κ : ℕ) :
    ∑ l : Fin n → Fin (n + κ + 1) with StrictAnti l,
        ((Matrix.of fun i a : Fin n => ((l i : ℕ).descFactorial a : ℚ)).det
          * (Matrix.of fun i b : Fin n =>
              (ff (n + κ + 2 + (l i : ℕ)) (n + κ - (l i : ℕ))).coeff (2 * b + 1)).det
          * ∏ i, ((n + κ).choose (l i : ℕ) : ℚ))
      = (∏ a ∈ range n, ((n + κ).descFactorial a : ℚ)) * (∏ a ∈ range n, (2 : ℚ) ^ (n + κ - a))
        * (Matrix.of fun b a : Fin n => ((n + κ + 2 + a).choose (2 * b + 1) : ℚ)).det := by
  have h1 := andreief n (n + κ + 1) (fun x a => ((x : ℕ).descFactorial a : ℚ))
    (fun x b => (ff (n + κ + 2 + (x : ℕ)) (n + κ - (x : ℕ))).coeff (2 * b + 1))
    (fun x => ((n + κ).choose (x : ℕ) : ℚ))
  have h2 := sym_sum n (n + κ + 1) (fun l =>
        ((Matrix.of fun i a : Fin n => ((l i : ℕ).descFactorial a : ℚ)).det
          * (Matrix.of fun i b : Fin n =>
              (ff (n + κ + 2 + (l i : ℕ)) (n + κ - (l i : ℕ))).coeff (2 * b + 1)).det
          * ∏ i, ((n + κ).choose (l i : ℕ) : ℚ))) (by
      intro l σ
      have e1 := Matrix.det_permute σ (Matrix.of fun i a : Fin n => ((l i : ℕ).descFactorial a : ℚ))
      have e2 := Matrix.det_permute σ (Matrix.of fun i b : Fin n =>
              (ff (n + κ + 2 + (l i : ℕ)) (n + κ - (l i : ℕ))).coeff (2 * b + 1))
      have e3 := Equiv.prod_comp σ (fun i => ((n + κ).choose (l i : ℕ) : ℚ))
      have e4 : (((Equiv.Perm.sign σ : ℤ) : ℚ)) * ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) e1 e2) e3).trans ?_
      linear_combination ((Matrix.of fun i a : Fin n => ((l i : ℕ).descFactorial a : ℚ)).det
          * (Matrix.of fun i b : Fin n =>
              (ff (n + κ + 2 + (l i : ℕ)) (n + κ - (l i : ℕ))).coeff (2 * b + 1)).det
          * ∏ i, ((n + κ).choose (l i : ℕ) : ℚ)) * e4) (by
      intro l hl
      simp only [Function.Injective, not_forall] at hl
      obtain ⟨i, j, h, hij⟩ := hl
      have : (Matrix.of fun i a : Fin n => ((l i : ℕ).descFactorial a : ℚ)).det = 0 :=
        Matrix.det_zero_of_row_eq hij (by funext a; simp [h])
      simp only [this, zero_mul])
  have h3 : ((n.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have h4 := mul_left_cancel₀ h3 (h2.symm.trans h1)
  refine h4.trans ?_
  have e : (Matrix.of fun b a : Fin n => ∑ x : Fin (n + κ + 1), ((n + κ).choose (x : ℕ) : ℚ)
        * (ff (n + κ + 2 + (x : ℕ)) (n + κ - (x : ℕ))).coeff (2 * (b : ℕ) + 1)
        * ((x : ℕ).descFactorial a : ℚ))
      = Matrix.of fun b a : Fin n => (((n + κ).descFactorial a : ℚ) * 2 ^ (n + κ - a))
        * (Matrix.of fun b a : Fin n => ((n + κ + 2 + a).choose (2 * b + 1) : ℚ)) b a := by
    ext b a
    have ha := a.2
    simp only [Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun x => ((n + κ).choose x : ℚ)
        * (ff (n + κ + 2 + x) (n + κ - x)).coeff (2 * (b : ℕ) + 1) * (x.descFactorial a : ℚ)),
      ← moment (n + κ) a (2 * b + 1) (by omega)]
    exact sum_congr rfl fun x _ => by ring
  rw [e, Matrix.det_mul_row,
    ← prod_range (fun a => ((n + κ).descFactorial a : ℚ) * 2 ^ (n + κ - a)), prod_mul_distrib]

end final
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_482878_c2.main := by
  open Finset OMA in
  intro n _ k hk
  obtain ⟨κ, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [box_sum n κ _ _ (term_eq n κ), ← mul_sum, strict_sum, dval, Nat.add_sub_cancel]
  have t : ∏ i ∈ Icc 1 n, ∏ j ∈ Icc i n, (((κ + 1 : ℕ) : ℚ) + i + j) / ((i : ℚ) + j - 1)
      = (∏ i ∈ Icc 1 n, ∏ j ∈ Icc i n, ((κ : ℚ) + 1 + i + j))
        / ((∏ i ∈ range n, ∏ j ∈ Ioo i n, (2 * (n : ℚ) - i - j)) * ∏ i ∈ range n, ((n : ℚ) - i)) := by
    rw [← E2]
    simp only [prod_div_distrib]
    push_cast
    rfl
  rw [t, ← E1, ← E4]
  have e3 := E3 n κ
  have v : ∏ i ∈ range n, ∏ j ∈ Ioo i n, (2 * ((j : ℚ) - i))
      = (∏ i ∈ range n, ∏ _j ∈ Ioo i n, (2 : ℚ)) * ∏ i ∈ range n, ∏ j ∈ Ioo i n, ((j : ℚ) - i) :=
    (prod2 (fun _ _ => 2) (fun i j => (j : ℚ) - i)).symm
  rw [v]
  have n1 : ∏ b ∈ range n, ((2 * b + 1).factorial : ℚ) ≠ 0 :=
    prod_ne_zero_iff.2 fun _ _ => by positivity
  have n2 : ∏ b ∈ range n, (2 : ℚ) ^ (2 * b + 1) ≠ 0 :=
    prod_ne_zero_iff.2 fun _ _ => by positivity
  have n3 : ∏ b ∈ range n, ((κ + 2 + 2 * b).factorial : ℚ) ≠ 0 :=
    prod_ne_zero_iff.2 fun _ _ => by positivity
  have n4 : ∏ j ∈ range n, ((κ + 1 + j).factorial : ℚ) ≠ 0 :=
    prod_ne_zero_iff.2 fun _ _ => by positivity
  have n5 : ∏ a ∈ range n, ((n + κ).descFactorial a : ℚ) ≠ 0 :=
    prod_ne_zero_iff.2 fun a ha => by
      have := mem_range.1 ha
      exact_mod_cast (Nat.descFactorial_pos.2 (by omega)).ne'
  have n6 : ∏ i ∈ range n, ∏ j ∈ Ioo i n, ((j : ℚ) - i) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj => by
      have : (i : ℚ) < j := by exact_mod_cast (mem_Ioo.1 hj).1
      linarith
  have n7 : ∏ i ∈ range n, ∏ j ∈ Ioo i n, (2 * (n : ℚ) - i - j) ≠ 0 :=
    prod_ne_zero_iff.2 fun i hi => prod_ne_zero_iff.2 fun j hj => by
      have h1 : (i : ℚ) < n := by exact_mod_cast mem_range.1 hi
      have h2 : (j : ℚ) < n := by exact_mod_cast (mem_Ioo.1 hj).2
      linarith
  have n8 : ∏ i ∈ range n, ((n : ℚ) - i) ≠ 0 :=
    prod_ne_zero_iff.2 fun i hi => by
      have h1 : (i : ℚ) < n := by exact_mod_cast mem_range.1 hi
      linarith
  generalize ∏ b ∈ range n, ((2 * b + 1).factorial : ℚ) = O at *
  generalize ∏ b ∈ range n, (2 : ℚ) ^ (2 * b + 1) = T1 at *
  generalize ∏ b ∈ range n, ((κ + 2 + 2 * b).factorial : ℚ) = Z at *
  generalize ∏ j ∈ range n, ((κ + 1 + j).factorial : ℚ) = A1 at *
  generalize ∏ a ∈ range n, ((n + κ).descFactorial a : ℚ) = Ds at *
  generalize ∏ i ∈ range n, ∏ j ∈ Ioo i n, ((j : ℚ) - i) = Vd at *
  generalize ∏ i ∈ range n, ∏ j ∈ Ioo i n, (2 * (n : ℚ) - i - j) = W at *
  generalize ∏ i ∈ range n, ((n : ℚ) - i) = R at *
  generalize ∏ i ∈ Icc 1 n, ∏ j ∈ Icc i n, ((κ : ℚ) + 1 + i + j) = H at *
  generalize ∏ a ∈ range n, (2 : ℚ) ^ (n + κ - a) = T2 at *
  generalize ∏ i ∈ range n, ∏ _j ∈ Ioo i n, (2 : ℚ) = V2 at *
  field_simp
  linear_combination (-H) * e3
