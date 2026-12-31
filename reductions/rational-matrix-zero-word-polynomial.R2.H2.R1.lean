import OMAReductions.R_rational_matrix_zero_word_polynomial_R2

-- Reduction rational-matrix-zero-word-polynomial.R2.H2.R1
-- Target: OMA.R_rational_matrix_zero_word_polynomial_R2.H2
/-!
Reduction `rational-matrix-zero-word-polynomial.R2.H2.R1`: Minimal Hankel realization,
invariant integer lattice, dimension `≤ 2`, and structural split

Target: `OMA.R_rational_matrix_zero_word_polynomial_R2.H2` — polynomial-length zero rows of
cyclic finite-valued rational series with finite Hankel rank.

We prove unconditionally:
1. **Minimal Hankel realization**: any cyclic finite-valued series `f : List (Fin m) → ℚ`
   whose Hankel matrix factors through `ι` and contains a zero row yields a finite mortal
   matrix monoid `A : Fin m → Matrix (Fin r) (Fin r) ℚ` with `r ≤ Fintype.card ι` whose
   zero words give zero rows of `f` (with `r = 0` yielding `w = []`).
2. **Block-triangular reduction to irreducible monoids**: if a finite mortal rational matrix
   monoid preserves a proper nonzero subspace `U` of dimension `k` (`1 ≤ k < d`), it decomposes
   into finite mortal monoids of dimensions `k` and `d - k`; concatenating their zero words gives
   length at most `c * k ^ e + c * (d - k) ^ e ≤ c * d ^ e` for `e ≥ 1`.
3. **Invariant integer lattice conjugacy**: every finite rational matrix monoid is conjugate
   over `ℚ` to a finite integer matrix monoid `Matrix (Fin d) (Fin d) ℤ`, preserving mortality,
   word lengths, and irreducibility over `ℚ`.
4. **Complete solution for `d ≤ 2`**: `d = 0` uses `[]`, `d = 1` uses a zero letter of length `1`,
   and every irreducible finite mortal `2 × 2` integer matrix monoid has either a zero word of
   length at most `3` or cardinality at most `3 * 5 * 9 * 7 = 945` (via a rank-1 normal form
   and the eigenvalue trace bound `|tr M| ≤ 2`), yielding a zero word of length at most `945`.
5. **Nilpotent and rank-1 generator reductions**: any zero or nilpotent generator yields a zero
   word of length at most `d`, identity generators can be dropped, and a non-nilpotent rank-1
   generator `± x yᵀ` (`yᵀ x = 1`) reduces mortality to annihilating the `{-1, 0, 1}`-valued
   scalar bilinear form `yᵀ M(w) x`.

We then partition the remaining irreducible integer matrix monoids (`d ≥ 3`) into:
* `H1`: rank-1 generator regime (scalar `{-1, 0, 1}` bilinear-form annihilation).
* `H2`: mixed invertible-and-singular regime (every generator has rank `≥ 2`, some invertible,
  some singular).
* `H3`: purely singular regime (every generator has rank `≥ 2` and determinant `0`).
-/

namespace OMA.R_rational_matrix_zero_word_polynomial_R2_H2_R1

open scoped BigOperators Matrix

-- ============================================================================
-- Section 1: Public subgoals H1, H2, H3
-- ============================================================================

/-- Rank-1 generator regime (`d ≥ 3`): finite mortal irreducible `d × d` integer matrix monoid
with no zero, identity, or nilpotent generators, containing a rank-1 generator `± x yᵀ` with
`yᵀ x = 1` and `yᵀ M x ⊆ {-1, 0, 1}`. Shortening a zero word reduces to hitting `yᵀ w x = 0`. -/
def H1 : Prop :=
  ∃ c e : ℕ, ∀ (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℤ),
    3 ≤ d →
    (Set.range fun w : List (Fin m) => (w.map A).prod).Finite →
    (∃ w : List (Fin m), (w.map A).prod = 0) →
    (∀ U : Submodule ℚ (Fin d → ℚ),
      (∀ a : Fin m, U.map (Matrix.toLin' ((A a).map (Int.cast : ℤ → ℚ))) ≤ U) →
      U = ⊥ ∨ U = ⊤) →
    (∀ a : Fin m, A a ≠ 0 ∧ A a ≠ 1 ∧ (A a) ^ d ≠ 0) →
    ∀ (x y : Fin d → ℚ),
      dotProduct y x = 1 →
      (∃ a : Fin m,
        (A a).map (Int.cast : ℤ → ℚ) = Matrix.vecMulVec x y ∨
        (A a).map (Int.cast : ℤ → ℚ) = -Matrix.vecMulVec x y) →
      (∀ w : List (Fin m),
        dotProduct y (((w.map A).prod.map (Int.cast : ℤ → ℚ)).mulVec x) = -1 ∨
        dotProduct y (((w.map A).prod.map (Int.cast : ℤ → ℚ)).mulVec x) = 0 ∨
        dotProduct y (((w.map A).prod.map (Int.cast : ℤ → ℚ)).mulVec x) = 1) →
      ∃ w : List (Fin m), w.length ≤ c * d ^ e ∧
        dotProduct y (((w.map A).prod.map (Int.cast : ℤ → ℚ)).mulVec x) = 0

/-- Mixed invertible-and-singular regime (`d ≥ 3`): finite mortal irreducible `d × d` integer
matrix monoid where every generator has rank at least `2`, no generator is identity or nilpotent,
at least one generator is invertible (`det = ±1`), and at least one is singular (`det = 0`). -/
def H2 : Prop :=
  ∃ c e : ℕ, ∀ (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℤ),
    3 ≤ d →
    (Set.range fun w : List (Fin m) => (w.map A).prod).Finite →
    (∃ w : List (Fin m), (w.map A).prod = 0) →
    (∀ U : Submodule ℚ (Fin d → ℚ),
      (∀ a : Fin m, U.map (Matrix.toLin' ((A a).map (Int.cast : ℤ → ℚ))) ≤ U) →
      U = ⊥ ∨ U = ⊤) →
    (∀ a : Fin m, A a ≠ 1 ∧ (A a) ^ d ≠ 0) →
    (∀ a : Fin m, 2 ≤ ((A a).map (Int.cast : ℤ → ℚ)).rank) →
    (∃ a : Fin m, (A a).det = -1 ∨ (A a).det = 1) →
    (∃ a : Fin m, (A a).det = 0) →
    ∃ w : List (Fin m), w.length ≤ c * d ^ e ∧ (w.map A).prod = 0

/-- Purely singular regime (`d ≥ 3`): finite mortal irreducible `d × d` integer matrix monoid
where every generator is singular (`det = 0`), has rank at least `2`, and is non-nilpotent. -/
def H3 : Prop :=
  ∃ c e : ℕ, ∀ (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℤ),
    3 ≤ d →
    (Set.range fun w : List (Fin m) => (w.map A).prod).Finite →
    (∃ w : List (Fin m), (w.map A).prod = 0) →
    (∀ U : Submodule ℚ (Fin d → ℚ),
      (∀ a : Fin m, U.map (Matrix.toLin' ((A a).map (Int.cast : ℤ → ℚ))) ≤ U) →
      U = ⊥ ∨ U = ⊤) →
    (∀ a : Fin m, (A a) ^ d ≠ 0) →
    (∀ a : Fin m, 2 ≤ ((A a).map (Int.cast : ℤ → ℚ)).rank) →
    (∀ a : Fin m, (A a).det = 0) →
    ∃ w : List (Fin m), w.length ≤ c * d ^ e ∧ (w.map A).prod = 0

section Helpers

-- ============================================================================
-- Section 2: Elementary scalar, power, and list-product lemmas
-- ============================================================================

private lemma pow_add_le_add_pow {a b e : ℕ} (he : 1 ≤ e) :
    a ^ e + b ^ e ≤ (a + b) ^ e := by
  induction e with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      have h1 := ih hk
      have h2 : a ^ (k + 2) + b ^ (k + 2) ≤ (a + b) * (a ^ (k + 1) + b ^ (k + 1)) := by
        have : (a + b) * (a ^ (k + 1) + b ^ (k + 1)) =
            a ^ (k + 2) + b ^ (k + 2) + (a * b ^ (k + 1) + b * a ^ (k + 1)) := by ring
        rw [this]
        exact Nat.le_add_right _ _
      calc a ^ (k + 2) + b ^ (k + 2)
          ≤ (a + b) * (a ^ (k + 1) + b ^ (k + 1)) := h2
        _ ≤ (a + b) * (a + b) ^ (k + 1) := Nat.mul_le_mul_left _ h1
        _ = (a + b) ^ (k + 2) := by ring

private lemma finite_pow_rat_mem {q : ℚ}
    (hfin : (Set.range fun k : ℕ => q ^ k).Finite) :
    q = -1 ∨ q = 0 ∨ q = 1 := by
  have : Finite (Set.range fun k : ℕ => q ^ k) := hfin.to_subtype
  obtain ⟨x, y, hxy, hEq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (Set.rangeFactorization fun k : ℕ => q ^ k)
  have hpow : q ^ x = q ^ y := congrArg Subtype.val hEq
  have ⟨i, j, hij, hijEq⟩ : ∃ i j : ℕ, i < j ∧ q ^ i = q ^ j :=
    lt_or_gt_of_ne hxy |>.elim (fun h => ⟨x, y, h, hpow⟩) (fun h => ⟨y, x, h, hpow.symm⟩)
  by_cases hq : q = 0
  · exact Or.inr (Or.inl hq)
  · have hqne : q ^ i ≠ 0 := pow_ne_zero i hq
    have hdiff : q ^ (j - i) = 1 := by
      have : q ^ i * q ^ (j - i) = q ^ i * 1 := by
        rw [← pow_add, show i + (j - i) = j by omega, mul_one, hijEq]
      exact mul_left_cancel₀ hqne this
    have habs : |q| ^ (j - i) = 1 := by
      rw [← abs_pow, hdiff, abs_one]
    have habs1 : |q| = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := pow_lt_one₀ (abs_nonneg q) hlt (show j - i ≠ 0 by omega)
        linarith
      · have := one_lt_pow₀ hgt (show j - i ≠ 0 by omega)
        linarith
    rcases eq_or_eq_neg_of_abs_eq habs1 with rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl

private lemma finite_pow_int_mem {z : ℤ}
    (hfin : (Set.range fun k : ℕ => z ^ k).Finite) :
    z = -1 ∨ z = 0 ∨ z = 1 := by
  have hfinQ : (Set.range fun k : ℕ => ((z : ℚ) ^ k)).Finite := by
    refine (hfin.image (Int.cast : ℤ → ℚ)).subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨z ^ k, ⟨k, rfl⟩, by push_cast; rfl⟩
  rcases finite_pow_rat_mem hfinQ with h | h | h
  · left; exact_mod_cast h
  · right; left; exact_mod_cast h
  · right; right; exact_mod_cast h

private lemma finite_pows_of_finite_range {d m : ℕ} {R : Type*} [Semiring R]
    (A : Fin m → Matrix (Fin d) (Fin d) R)
    (hfin : (Set.range fun w : List (Fin m) => (w.map A).prod).Finite)
    (w : List (Fin m)) :
    (Set.range fun k : ℕ => ((w.map A).prod) ^ k).Finite := by
  refine hfin.subset ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨(List.replicate k w).flatten, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    dsimp only at ih ⊢
    rw [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append, ih, pow_succ']

private lemma finite_range_conj {d m : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (P : Matrix (Fin d) (Fin d) ℚ) (hP : IsUnit P)
    (hfin : (Set.range fun w : List (Fin m) => (w.map A).prod).Finite) :
    (Set.range fun w : List (Fin m) => (w.map fun a => P⁻¹ * A a * P).prod).Finite := by
  have hprod : ∀ w : List (Fin m),
      (w.map fun a => P⁻¹ * A a * P).prod = P⁻¹ * (w.map A).prod * P := by
    intro w
    induction w with
    | nil =>
      simp [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det P).mp hP)]
    | cons a w ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      have hPP : P * P⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).mp hP)
      calc (P⁻¹ * A a * P) * (P⁻¹ * (w.map A).prod * P)
          = P⁻¹ * A a * (P * P⁻¹) * (w.map A).prod * P := by simp only [Matrix.mul_assoc]
        _ = P⁻¹ * (A a * (w.map A).prod) * P := by rw [hPP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  refine (hfin.image fun Q => P⁻¹ * Q * P).subset ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨(w.map A).prod, ⟨w, rfl⟩, (hprod w).symm⟩

private lemma prod_conj {d m : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (P : Matrix (Fin d) (Fin d) ℚ) (hP : IsUnit P) (w : List (Fin m)) :
    (w.map fun a => P⁻¹ * A a * P).prod = P⁻¹ * (w.map A).prod * P := by
  induction w with
  | nil =>
    simp [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det P).mp hP)]
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    have hPP : P * P⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).mp hP)
    calc (P⁻¹ * A a * P) * (P⁻¹ * (w.map A).prod * P)
        = P⁻¹ * A a * (P * P⁻¹) * (w.map A).prod * P := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (A a * (w.map A).prod) * P := by rw [hPP, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma map_int_prod {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℤ) (w : List (Fin m)) :
    ((w.map B).prod).map (Int.cast : ℤ → ℚ) =
      (w.map fun a => (B a).map (Int.cast : ℤ → ℚ)).prod := by
  let φ : Matrix (Fin d) (Fin d) ℤ →+* Matrix (Fin d) (Fin d) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  have hφ : ∀ M : Matrix (Fin d) (Fin d) ℤ, φ M = M.map (Int.cast : ℤ → ℚ) := fun _ => rfl
  rw [← hφ, map_list_prod, List.map_map]
  rfl

private lemma map_int_pow {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (k : ℕ) :
    (M ^ k).map (Int.cast : ℤ → ℚ) = (M.map (Int.cast : ℤ → ℚ)) ^ k := by
  let φ : Matrix (Fin d) (Fin d) ℤ →+* Matrix (Fin d) (Fin d) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  exact map_pow φ M k

private lemma prod_replicate_flatten {d m : ℕ} {R : Type*} [Semiring R]
    (A : Fin m → Matrix (Fin d) (Fin d) R) (w : List (Fin m)) (k : ℕ) :
    ((List.replicate k w).flatten.map A).prod = ((w.map A).prod) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append, ih, pow_succ']

private lemma exists_singular_letter {d m : ℕ} (hd : 1 ≤ d)
    (A : Fin m → Matrix (Fin d) (Fin d) ℤ)
    (w : List (Fin m)) (hw : (w.map A).prod = 0) :
    ∃ a : Fin m, (A a).det = 0 := by
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hdet : ((w.map A).prod).det = 0 := by rw [hw, Matrix.det_zero]
  clear hw
  induction w with
  | nil => simp at hdet
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, Matrix.det_mul] at hdet
    rcases mul_eq_zero.mp hdet with ha | hrest
    · exact ⟨a, ha⟩
    · exact ih hrest

private lemma shortest_zero_word_le_card {d m : ℕ} {R : Type*} [Semiring R]
    (A : Fin m → Matrix (Fin d) (Fin d) R)
    (hfin : (Set.range fun w : List (Fin m) => (w.map A).prod).Finite)
    (hz : ∃ w : List (Fin m), (w.map A).prod = 0) :
    ∃ w : List (Fin m), w.length ≤ hfin.toFinset.card ∧ (w.map A).prod = 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ w : List (Fin m), w.length = n ∧ (w.map A).prod = 0 := by
    obtain ⟨w, hw⟩ := hz
    exact ⟨w.length, w, rfl, hw⟩
  let n := Nat.find hex
  obtain ⟨w, hwlen, hw0⟩ := Nat.find_spec hex
  have hmin : ∀ u : List (Fin m), (u.map A).prod = 0 → n ≤ u.length := fun u hu =>
    Nat.find_min' hex ⟨u, rfl, hu⟩
  let f : Fin (n + 1) → hfin.toFinset := fun k =>
    ⟨((w.take k.1).map A).prod, hfin.mem_toFinset.mpr ⟨w.take k.1, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hlt_case : ∀ a b : Fin (n + 1), a.1 < b.1 →
        ((w.take a.1).map A).prod = ((w.take b.1).map A).prod → False := by
      intro a b hab heq
      let u := w.take a.1 ++ w.drop b.1
      have hprod : (u.map A).prod = 0 := by
        calc (u.map A).prod
            = ((w.take a.1).map A).prod * ((w.drop b.1).map A).prod := by
              simp [u]
          _ = ((w.take b.1).map A).prod * ((w.drop b.1).map A).prod := by rw [heq]
          _ = ((w.take b.1 ++ w.drop b.1).map A).prod := by
              simp [List.map_append, List.prod_append]
          _ = (w.map A).prod := by rw [List.take_append_drop]
          _ = 0 := hw0
      have hulen : u.length < n := by
        have hb : b.1 ≤ w.length := by omega
        simp only [u, List.length_append, List.length_take, List.length_drop,
          Nat.min_eq_left (show a.1 ≤ w.length by omega)]
        omega
      exact not_lt_of_ge (hmin u hprod) hulen
    have hval : ((w.take i.1).map A).prod = ((w.take j.1).map A).prod :=
      congrArg Subtype.val hij
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact hlt_case i j h hval
    · exact hlt_case j i h hval.symm
  have hcard : n + 1 ≤ hfin.toFinset.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  exact ⟨w, by omega, hw0⟩

-- ============================================================================
-- Section 3: Rank-1 outer product factorization and scalar bound
-- ============================================================================

private lemma rank_one_factor {d : ℕ} (P : Matrix (Fin d) (Fin d) ℚ) (hr : P.rank = 1) :
    ∃ x y : Fin d → ℚ, x ≠ 0 ∧ y ≠ 0 ∧ P = Matrix.vecMulVec x y := by
  have hfin : Module.finrank ℚ (LinearMap.range P.mulVecLin) = 1 := hr
  obtain ⟨v, hv⟩ := finrank_eq_one_iff'.mp hfin
  have hxne : v.1 ≠ 0 := by
    intro h0
    apply hv.1
    exact Subtype.ext h0
  have hcol : ∀ j : Fin d, ∃ s : ℚ, ∀ i : Fin d, P i j = v.1 i * s := by
    intro j
    have hmem : P.mulVecLin (Pi.single j 1) ∈ LinearMap.range P.mulVecLin :=
      ⟨Pi.single j 1, rfl⟩
    obtain ⟨s, hs⟩ := hv.2 ⟨P.mulVecLin (Pi.single j 1), hmem⟩
    refine ⟨s, fun i => ?_⟩
    have hi := congrFun (congrArg Subtype.val hs) i
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, op_smul_eq_smul,
      Matrix.mulVecLin_apply, Matrix.mulVec_single, Matrix.col_apply] at hi
    rw [one_mul] at hi
    rw [mul_comm]
    exact hi.symm
  choose y hy using hcol
  have hPeq : P = Matrix.vecMulVec v.1 y := by
    ext i j
    simp [Matrix.vecMulVec_apply, hy j i]
  have hyne : y ≠ 0 := by
    intro hy0
    apply hv.1
    have hP0 : P = 0 := by
      rw [hPeq, hy0]
      ext i j
      simp [Matrix.vecMulVec_apply]
    have : (v : LinearMap.range P.mulVecLin) = 0 := by
      obtain ⟨u, hu⟩ := v.2
      apply Subtype.ext
      rw [← hu, hP0]
      simp
    exact this
  exact ⟨v.1, y, hxne, hyne, hPeq⟩

private lemma vecMulVec_mul_mul_vecMulVec {d : ℕ} (x y : Fin d → ℚ)
    (W : Matrix (Fin d) (Fin d) ℚ) :
    Matrix.vecMulVec x y * W * Matrix.vecMulVec x y =
      dotProduct y (W.mulVec x) • Matrix.vecMulVec x y := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec]
  calc ∑ k : Fin d, (∑ l : Fin d, x i * y l * W l k) * (x k * y j)
      = ∑ k : Fin d, ∑ l : Fin d, x i * y j * (y l * (W l k * x k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ l : Fin d, ∑ k : Fin d, x i * y j * (y l * (W l k * x k)) := Finset.sum_comm
    _ = (∑ l : Fin d, y l * ∑ k : Fin d, W l k * x k) * (x i * y j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring

private lemma vecMulVec_mul_vecMulVec {d : ℕ} (x y : Fin d → ℚ) :
    Matrix.vecMulVec x y * Matrix.vecMulVec x y =
      dotProduct y x • Matrix.vecMulVec x y := by
  have h := vecMulVec_mul_mul_vecMulVec x y (1 : Matrix (Fin d) (Fin d) ℚ)
  simpa only [Matrix.mul_one, Matrix.one_mulVec] using h

private lemma rank_one_pairing_mem {d : ℕ} (x y : Fin d → ℚ)
    (P W : Matrix (Fin d) (Fin d) ℚ)
    (hxy : dotProduct y x = 1)
    (hP : P = Matrix.vecMulVec x y ∨ P = -Matrix.vecMulVec x y)
    (hfin : (Set.range fun k : ℕ => (P * W * P) ^ k).Finite) :
    dotProduct y (W.mulVec x) = -1 ∨ dotProduct y (W.mulVec x) = 0 ∨
      dotProduct y (W.mulVec x) = 1 := by
  let E := Matrix.vecMulVec x y
  let α := dotProduct y (W.mulVec x)
  have hE2 : E * E = E := by
    rw [vecMulVec_mul_vecMulVec, hxy, one_smul]
  have hPWP : P * W * P = α • E := by
    rcases hP with rfl | rfl
    · exact vecMulVec_mul_mul_vecMulVec x y W
    · simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      exact vecMulVec_mul_mul_vecMulVec x y W
  have hpow : ∀ k : ℕ, (P * W * P) ^ (k + 1) = α ^ (k + 1) • E := by
    intro k
    induction k with
    | zero => simp [hPWP]
    | succ k ih =>
      rw [pow_succ, ih, hPWP, smul_mul_smul_comm, hE2, ← pow_succ]
  have hEne : E ≠ 0 := by
    intro h0
    have htr : E.trace = 0 := by rw [h0, Matrix.trace_zero]
    have htr1 : E.trace = 1 := by
      rw [show E.trace = dotProduct y x by
        simp [E, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, mul_comm]]
      exact hxy
    exact zero_ne_one (htr.symm.trans htr1)
  have ⟨i, j, hij⟩ : ∃ i j : Fin d, E i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hEne
    ext i j
    exact h i j
  have hfin_α : (Set.range fun k : ℕ => α ^ k).Finite := by
    have hfin_succ : (Set.range fun k : ℕ => α ^ (k + 1)).Finite := by
      refine (hfin.image fun Q => Q i j / E i j).subset ?_
      rintro _ ⟨k, rfl⟩
      refine ⟨(P * W * P) ^ (k + 1), ⟨k + 1, rfl⟩, ?_⟩
      dsimp only
      rw [hpow k, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hij]
    refine (hfin_succ.insert 1).subset ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    cases k with
    | zero => exact Set.mem_insert_iff.mpr (Or.inl (pow_zero α))
    | succ k => exact Set.mem_insert_of_mem _ ⟨k, rfl⟩
  exact finite_pow_rat_mem hfin_α

-- ============================================================================
-- Section 4: Minimal Hankel realization of a cyclic finite-valued series
-- ============================================================================

private lemma exists_fin_basis_from_span {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] {α : Type*} (g : α → V)
    (hspan : Submodule.span ℚ (Set.range g) = ⊤) :
    ∃ (u : Fin (Module.finrank ℚ V) → α) (b : Module.Basis (Fin (Module.finrank ℚ V)) ℚ V),
      ∀ i, b i = g (u i) := by
  classical
  obtain ⟨s, hs_sub, hspan_s, hli_s⟩ := exists_linearIndependent ℚ (Set.range g)
  have hs_top : Submodule.span ℚ s = ⊤ := hspan_s.trans hspan
  let b0 : Module.Basis s ℚ V :=
    Module.Basis.mk hli_s (by rw [Subtype.range_coe_subtype]; exact le_of_eq hs_top.symm)
  have : Finite s := Module.Finite.finite_basis b0
  let : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = Module.finrank ℚ V :=
    (Module.finrank_eq_card_basis b0).symm
  let e : Fin (Module.finrank ℚ V) ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let b : Module.Basis (Fin (Module.finrank ℚ V)) ℚ V := b0.reindex e.symm
  have hmem : ∀ i : Fin (Module.finrank ℚ V), ∃ a : α, g a = (e i).1 := fun i =>
    hs_sub (e i).2
  choose u hu using hmem
  refine ⟨u, b, fun i => ?_⟩
  simp only [b, Module.Basis.reindex_apply, Equiv.symm_symm, b0, Module.Basis.mk_apply]
  exact (hu i).symm

private lemma minimal_hankel_realization {m : ℕ} {ι : Type} [Fintype ι]
    (f : List (Fin m) → ℚ)
    (hfin : (Set.range f).Finite)
    (hcyc : ∀ u v, f (u ++ v) = f (v ++ u))
    (hfact : ∃ L R : List (Fin m) → ι → ℚ, ∀ u v, f (u ++ v) = ∑ i, L u i * R v i)
    (hz : ∃ z, ∀ v, f (z ++ v) = 0) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧
      (r = 0 → ∀ v, f ([] ++ v) = 0) ∧
      (1 ≤ r → ∃ A : Fin m → Matrix (Fin r) (Fin r) ℚ,
        (Set.range fun w : List (Fin m) => (w.map A).prod).Finite ∧
        (∃ w : List (Fin m), (w.map A).prod = 0) ∧
        (∀ w : List (Fin m), (w.map A).prod = 0 → ∀ v, f (w ++ v) = 0)) := by
  classical
  obtain ⟨L, R, hLR⟩ := hfact
  obtain ⟨z, hz0⟩ := hz
  let row : List (Fin m) → (List (Fin m) → ℚ) := fun u v => f (u ++ v)
  let W : Submodule ℚ (List (Fin m) → ℚ) := Submodule.span ℚ (Set.range row)
  let Rspan : Submodule ℚ (List (Fin m) → ℚ) :=
    Submodule.span ℚ (Set.range fun i : ι => fun v => R v i)
  have hW_le : W ≤ Rspan := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    have hrow_eq : row u = ∑ i : ι, L u i • (fun v => R v i) := by
      ext v
      simp [row, hLR u v, smul_eq_mul]
    rw [hrow_eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite ℚ Rspan := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have : Module.Finite ℚ W := Submodule.finiteDimensional_of_le hW_le
  let r := Module.finrank ℚ W
  have hr_le : r ≤ Fintype.card ι := by
    calc r ≤ Module.finrank ℚ Rspan := Submodule.finrank_mono hW_le
      _ ≤ Fintype.card ι := by
        have h1 : Module.finrank ℚ Rspan ≤ (Set.range fun i : ι => fun v => R v i).toFinset.card := by
          simpa [Rspan] using finrank_span_le_card (R := ℚ) (s := Set.range fun i : ι => fun v => R v i)
        refine h1.trans ?_
        have h2 : (Set.range fun i : ι => fun v => R v i).toFinset =
            Finset.univ.image (fun i : ι => fun v => R v i) := by
          ext x; simp
        rw [h2]
        exact Finset.card_image_le.trans (by simp)
  refine ⟨r, hr_le, ?_, ?_⟩
  · intro hr0 v
    have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hr0
    have hmem : row [] ∈ W := Submodule.subset_span ⟨[], rfl⟩
    rw [hWbot, Submodule.mem_bot] at hmem
    exact congrFun hmem v
  · intro _
    let rowW : List (Fin m) → W := fun u => ⟨row u, Submodule.subset_span ⟨u, rfl⟩⟩
    have hrow_span : Submodule.span ℚ (Set.range rowW) = ⊤ := by
      apply top_unique
      rintro ⟨g, hg⟩ _
      have hmap : Submodule.map W.subtype (Submodule.span ℚ (Set.range rowW)) = W := by
        rw [Submodule.map_span]
        congr 1
        ext x
        simp [rowW]
      have hx : g ∈ Submodule.map W.subtype (Submodule.span ℚ (Set.range rowW)) := by
        rw [hmap]; exact hg
      obtain ⟨y, hy, hyx⟩ := hx
      have : y = ⟨g, hg⟩ := Subtype.ext hyx
      rwa [← this]
    obtain ⟨u, b, hb⟩ := exists_fin_basis_from_span rowW hrow_span
    let ev : List (Fin m) → Module.Dual ℚ W := fun v =>
      { toFun := fun g => g.1 v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hev_span : Submodule.span ℚ (Set.range ev) = ⊤ := by
      by_contra hne
      let S := Submodule.span ℚ (Set.range ev)
      have : Module.Finite ℚ (Module.Dual ℚ W) := inferInstance
      have hdim_dual : Module.finrank ℚ (Module.Dual ℚ W) = r :=
        Subspace.dual_finrank_eq
      have hlt : Module.finrank ℚ S < r := by
        rw [← hdim_dual, ← finrank_top ℚ (Module.Dual ℚ W)]
        exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
      let bS := Module.finBasis ℚ S
      let Φ : W →ₗ[ℚ] (Fin (Module.finrank ℚ S) → ℚ) :=
        { toFun := fun g k => (bS k).1 g
          map_add' := fun g₁ g₂ => by ext k; simp
          map_smul' := fun c g => by ext k; simp }
      have hnotinj : ¬ Function.Injective Φ := by
        intro hinj
        have := LinearMap.finrank_le_finrank_of_injective hinj
        rw [Module.finrank_fin_fun] at this
        omega
      obtain ⟨g₁, g₂, hΦeq, hgne⟩ := Function.not_injective_iff.mp hnotinj
      have hg0 : g₁ - g₂ ≠ 0 := sub_ne_zero.mpr hgne
      have hker : ∀ φ ∈ S, φ (g₁ - g₂) = 0 := by
        intro φ hφ
        have hrepr := bS.sum_repr ⟨φ, hφ⟩
        have hφeq : φ = ∑ k, bS.repr ⟨φ, hφ⟩ k • (bS k).1 := by
          have := congrArg Subtype.val hrepr
          rw [Submodule.coe_sum] at this
          simpa only [SetLike.val_smul] using this.symm
        rw [hφeq]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sub]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hk := congrFun hΦeq k
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at hk
        rw [hk, sub_self]
      apply hg0
      apply Subtype.ext
      ext v
      have := hker (ev v) (Submodule.subset_span ⟨v, rfl⟩)
      simpa [ev] using this
    let r' := Module.finrank ℚ (Module.Dual ℚ W)
    have hr'_eq : r' = r := Subspace.dual_finrank_eq
    obtain ⟨v0, bD0, hbD0⟩ := exists_fin_basis_from_span ev hev_span
    let v : Fin r → List (Fin m) := fun j => v0 (finCongr hr'_eq.symm j)
    let bD : Module.Basis (Fin r) ℚ (Module.Dual ℚ W) := bD0.reindex (finCongr hr'_eq)
    have hbD : ∀ j : Fin r, bD j = ev (v j) := fun j => by
      simp [bD, v, hbD0]
    let M : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i j => f (u i ++ v j)
    have hM_unit : IsUnit M := by
      have hMT_inj : Function.Injective Mᵀ.mulVecLin := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        let g : W := ∑ i : Fin r, c i • b i
        have hg_ev : ∀ j : Fin r, ev (v j) g = 0 := by
          intro j
          have hj := congrFun hc j
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
            Matrix.transpose_apply, M, Matrix.of_apply, Pi.zero_apply] at hj
          have : ev (v j) g = ∑ i : Fin r, M i j * c i := by
            simp only [g, map_sum, map_smul, smul_eq_mul, ev, LinearMap.coe_mk,
              AddHom.coe_mk, hb, rowW, row, M, Matrix.of_apply]
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
          simp only [M, Matrix.of_apply] at this
          rw [this, hj]
        have hg_all : ∀ φ : Module.Dual ℚ W, φ g = 0 := by
          intro φ
          have hrepr := bD.sum_repr φ
          rw [← hrepr]
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hbD]
          refine Finset.sum_eq_zero fun j _ => by rw [hg_ev j, mul_zero]
        ext i
        have hi := hg_all (b.coord i)
        simp only [g, map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
        exact hi
      have hMT_det : Mᵀ.det ≠ 0 := by
        intro hdet0
        obtain ⟨c, hcne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
        exact hcne (hMT_inj (by rw [Matrix.mulVecLin_apply, map_zero]; exact hc0))
      rw [Matrix.det_transpose] at hMT_det
      exact (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hMT_det)
    let H : List (Fin m) → Matrix (Fin r) (Fin r) ℚ :=
      fun w => Matrix.of fun i j => f (u i ++ w ++ v j)
    let ρ : List (Fin m) → Matrix (Fin r) (Fin r) ℚ := fun w => H w * M⁻¹
    have hbasis_act : ∀ (w : List (Fin m)) (i : Fin r) (x : List (Fin m)),
        f (u i ++ w ++ x) = ∑ k : Fin r, ρ w i k * f (u k ++ x) := by
      intro w i x
      let α : Fin r → ℚ := fun k => b.repr (rowW (u i ++ w)) k
      have hα_eval : ∀ y : List (Fin m),
          f (u i ++ w ++ y) = ∑ k : Fin r, α k * f (u k ++ y) := by
        intro y
        have hrep := b.sum_repr (rowW (u i ++ w))
        have hy := congrFun (congrArg Subtype.val hrep) y
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, hb, rowW, row] at hy
        exact hy.symm
      have hrow_eq : (fun j : Fin r => H w i j) = (Matrix.vecMul α M) := by
        ext j
        simp only [H, Matrix.of_apply, Matrix.vecMul, dotProduct, M]
        exact hα_eval (v j)
      have hα_eq : α = fun k => ρ w i k := by
        have hMM : M * M⁻¹ = 1 :=
          Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit)
        have : Matrix.vecMul (fun j => H w i j) M⁻¹ = α := by
          rw [hrow_eq, Matrix.vecMul_vecMul, hMM, Matrix.vecMul_one]
        ext k
        have hk := congrFun this k
        simp only [ρ, Matrix.mul_apply, Matrix.vecMul, dotProduct] at hk ⊢
        exact hk.symm
      have hα_k : ∀ k : Fin r, α k = ρ w i k := congrFun hα_eq
      rw [hα_eval x]
      exact Finset.sum_congr rfl fun k _ => by rw [hα_k k]
    have hρ_nil : ρ [] = 1 := by
      have hHnil : H [] = M := by
        ext i j; simp [H, M]
      simp [ρ, hHnil, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit)]
    have hρ_app : ∀ w₁ w₂ : List (Fin m), ρ (w₁ ++ w₂) = ρ w₁ * ρ w₂ := by
      intro w₁ w₂
      have hHapp : H (w₁ ++ w₂) = ρ w₁ * H w₂ := by
        ext i j
        simp only [H, Matrix.of_apply, Matrix.mul_apply]
        have := hbasis_act w₁ i (w₂ ++ v j)
        simpa only [List.append_assoc] using this
      simp only [ρ, hHapp, Matrix.mul_assoc]
    let A : Fin m → Matrix (Fin r) (Fin r) ℚ := fun a => ρ [a]
    have hprod_eq : ∀ w : List (Fin m), (w.map A).prod = ρ w := by
      intro w
      induction w with
      | nil => exact hρ_nil.symm
      | cons a w ih =>
        simp only [List.map_cons, List.prod_cons, ih, A]
        exact (hρ_app [a] w).symm
    refine ⟨A, ?_, ?_, ?_⟩
    · let Smat : Set (Matrix (Fin r) (Fin r) ℚ) :=
        {K | ∀ i j : Fin r, K i j ∈ Set.range f}
      have hSmat_fin : Smat.Finite := by
        have hpi : Set.pi Set.univ (fun _ : Fin r × Fin r => Set.range f) |>.Finite :=
          Set.Finite.pi fun _ => hfin
        refine (hpi.image fun g => Matrix.of fun i j => g (i, j)).subset ?_
        intro K hK
        refine ⟨fun p => K p.1 p.2, ?_, by ext i j; rfl⟩
        intro p _
        exact hK p.1 p.2
      refine (hSmat_fin.image fun K => K * M⁻¹).subset ?_
      rintro _ ⟨w, rfl⟩
      refine ⟨H w, ?_, ?_⟩
      · intro i j
        exact ⟨u i ++ w ++ v j, rfl⟩
      · dsimp only; rw [hprod_eq w]
    · refine ⟨z, ?_⟩
      rw [hprod_eq z]
      have hHz : H z = 0 := by
        ext i j
        simp only [H, Matrix.of_apply, Matrix.zero_apply]
        calc f (u i ++ z ++ v j)
            = f (v j ++ (u i ++ z)) := hcyc (u i ++ z) (v j)
          _ = f ((v j ++ u i) ++ z) := by rw [List.append_assoc]
          _ = f (z ++ (v j ++ u i)) := hcyc (v j ++ u i) z
          _ = 0 := hz0 (v j ++ u i)
      simp [ρ, hHz]
    · intro w hw0 x
      rw [hprod_eq w] at hw0
      have hkill : ∀ i : Fin r, f (u i ++ w ++ x) = 0 := by
        intro i
        rw [hbasis_act w i x, hw0]
        simp
      have hrep := b.sum_repr (rowW [])
      have hx := congrFun (congrArg Subtype.val hrep) (w ++ x)
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, hb, rowW, row, List.nil_append] at hx
      rw [← hx]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi := hkill i
      rw [List.append_assoc] at hi
      rw [hi, mul_zero]

-- ============================================================================
-- Section 5: Reducible block-triangular splitting
-- ============================================================================

private lemma fromBlocks_upper_prod {k l m : ℕ}
    (M : Fin m → Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℚ)
    (hlow : ∀ a, (M a).toBlocks₂₁ = 0)
    (w : List (Fin m)) :
    ((w.map M).prod).toBlocks₂₁ = 0 ∧
    ((w.map M).prod).toBlocks₁₁ = (w.map fun a => (M a).toBlocks₁₁).prod ∧
    ((w.map M).prod).toBlocks₂₂ = (w.map fun a => (M a).toBlocks₂₂).prod := by
  induction w with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · ext i j; simp [Matrix.toBlocks₂₁]
    · ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
    · ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  | cons a w ih =>
    obtain ⟨ih21, ih11, ih22⟩ := ih
    let Ma := M a
    let Pw := (w.map M).prod
    have hMa : Ma = Matrix.fromBlocks Ma.toBlocks₁₁ Ma.toBlocks₁₂ 0 Ma.toBlocks₂₂ := by
      rw [← hlow a, Matrix.fromBlocks_toBlocks]
    have hPw : Pw = Matrix.fromBlocks Pw.toBlocks₁₁ Pw.toBlocks₁₂ 0 Pw.toBlocks₂₂ := by
      rw [← ih21, Matrix.fromBlocks_toBlocks]
    have hmul : Ma * Pw =
        Matrix.fromBlocks (Ma.toBlocks₁₁ * Pw.toBlocks₁₁)
          (Ma.toBlocks₁₁ * Pw.toBlocks₁₂ + Ma.toBlocks₁₂ * Pw.toBlocks₂₂)
          0 (Ma.toBlocks₂₂ * Pw.toBlocks₂₂) := by
      conv_lhs => rw [hMa, hPw]
      rw [Matrix.fromBlocks_multiply]
      ext (i | i) (j | j) <;> simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    simp only [List.map_cons, List.prod_cons]
    change (Ma * Pw).toBlocks₂₁ = 0 ∧ (Ma * Pw).toBlocks₁₁ = _ ∧ (Ma * Pw).toBlocks₂₂ = _
    rw [hmul]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Matrix.toBlocks_fromBlocks₂₁]
    · simp only [Matrix.toBlocks_fromBlocks₁₁, ih11, Ma, Pw]
    · simp only [Matrix.toBlocks_fromBlocks₂₂, ih22, Ma, Pw]

private lemma reducible_split {d m c e : ℕ} (he : 1 ≤ e)
    (A : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (hfin : (Set.range fun w : List (Fin m) => (w.map A).prod).Finite)
    (hz : ∃ w : List (Fin m), (w.map A).prod = 0)
    (U : Submodule ℚ (Fin d → ℚ)) (hbot : U ≠ ⊥) (htop : U ≠ ⊤)
    (hinv : ∀ a : Fin m, U.map (Matrix.toLin' (A a)) ≤ U)
    (hIH : ∀ d' : ℕ, d' < d → ∀ (m' : ℕ) (B : Fin m' → Matrix (Fin d') (Fin d') ℚ),
      (Set.range fun w : List (Fin m') => (w.map B).prod).Finite →
      (∃ w : List (Fin m'), (w.map B).prod = 0) →
      ∃ w : List (Fin m'), w.length ≤ c * d' ^ e ∧ (w.map B).prod = 0) :
    ∃ w : List (Fin m), w.length ≤ c * d ^ e ∧ (w.map A).prod = 0 := by
  let k := Module.finrank ℚ U
  let l := Module.finrank ℚ ((Fin d → ℚ) ⧸ U)
  have hkl : k + l = d := by
    have := Submodule.finrank_quotient_add_finrank U
    rw [Module.finrank_fin_fun] at this
    omega
  have hk_pos : 0 < k := by
    by_contra h
    have hk0 : Module.finrank ℚ U = 0 := by change k = 0; omega
    exact hbot (Submodule.finrank_eq_zero.mp hk0)
  have hl_pos : 0 < l := by
    by_contra h
    have hl0 : Module.finrank ℚ ((Fin d → ℚ) ⧸ U) = 0 := by change l = 0; omega
    have hsub : Subsingleton ((Fin d → ℚ) ⧸ U) := Module.finrank_zero_iff.mp hl0
    exact htop (Submodule.Quotient.subsingleton_iff.mp hsub)
  have hk_lt : k < d := by omega
  have hl_lt : l < d := by omega
  let bU : Module.Basis (Fin k) ℚ U := Module.finBasis ℚ U
  let bQ : Module.Basis (Fin l) ℚ ((Fin d → ℚ) ⧸ U) := Module.finBasis ℚ ((Fin d → ℚ) ⧸ U)
  have hlift : ∀ j : Fin l, ∃ q : Fin d → ℚ, U.mkQ q = bQ j := fun j =>
    Submodule.Quotient.mk_surjective U (bQ j)
  choose q hq using hlift
  let v : Fin k ⊕ Fin l → (Fin d → ℚ) := Sum.elim (fun i => (bU i).1) q
  have hv_li : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgQ : ∑ j : Fin l, g (Sum.inr j) • bQ j = 0 := by
      have hmap := congrArg U.mkQ hg
      simp only [Fintype.sum_sum_type, map_add, map_sum, map_smul, map_zero, v,
        Sum.elim_inl, Sum.elim_inr, hq] at hmap
      have hzero : ∑ i : Fin k, g (Sum.inl i) • U.mkQ (bU i).1 = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have : U.mkQ (bU i).1 = 0 := (Submodule.Quotient.mk_eq_zero U).mpr (bU i).2
          rw [this, smul_zero]
      rw [hzero, zero_add] at hmap
      exact hmap
    have hginr : ∀ j : Fin l, g (Sum.inr j) = 0 :=
      Fintype.linearIndependent_iff.mp bQ.linearIndependent _ hgQ
    have hgU : ∑ i : Fin k, g (Sum.inl i) • bU i = 0 := by
      apply Subtype.ext
      simp only [Fintype.sum_sum_type, v, Sum.elim_inl, Sum.elim_inr] at hg
      have hzero : ∑ j : Fin l, g (Sum.inr j) • q j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hginr j, zero_smul]
      rw [hzero, add_zero] at hg
      simpa [Submodule.coe_sum, SetLike.val_smul] using hg
    have hginl : ∀ i : Fin k, g (Sum.inl i) = 0 :=
      Fintype.linearIndependent_iff.mp bU.linearIndependent _ hgU
    rintro (i | j)
    · exact hginl i
    · exact hginr j
  have hcard_eq : Fintype.card (Fin k ⊕ Fin l) = Module.finrank ℚ (Fin d → ℚ) := by
    simp [hkl]
  let : Nonempty (Fin k ⊕ Fin l) := ⟨Sum.inl ⟨0, hk_pos⟩⟩
  let b : Module.Basis (Fin k ⊕ Fin l) ℚ (Fin d → ℚ) :=
    basisOfLinearIndependentOfCardEqFinrank hv_li hcard_eq
  let φ := LinearMap.toMatrixAlgEquiv b
  let M : Fin m → Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℚ := fun a => φ (Matrix.toLin' (A a))
  have hprodM : ∀ w : List (Fin m), (w.map M).prod = φ (Matrix.toLin' (w.map A).prod) := by
    intro w
    induction w with
    | nil =>
      simp only [List.map_nil, List.prod_nil, Matrix.toLin'_one]
      exact (map_one φ).symm
    | cons a w ih =>
      simp only [List.map_cons, List.prod_cons, ih, M]
      rw [← map_mul φ]
      congr 1
      ext x
      simp [Module.End.mul_apply]
  have hlow : ∀ a : Fin m, (M a).toBlocks₂₁ = 0 := by
    intro a
    ext i j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply, M, φ,
      LinearMap.toMatrixAlgEquiv_apply, Matrix.toLin'_apply]
    have hbj : b (Sum.inl j) ∈ U := by
      have : b (Sum.inl j) = (bU j).1 := by
        simp [b, v, coe_basisOfLinearIndependentOfCardEqFinrank]
      rw [this]; exact (bU j).2
    have hmem : A a *ᵥ b (Sum.inl j) ∈ U := by
      apply hinv a
      exact ⟨b (Sum.inl j), hbj, rfl⟩
    let u : U := ⟨A a *ᵥ b (Sum.inl j), hmem⟩
    have hrep := bU.sum_repr u
    have hsum : A a *ᵥ b (Sum.inl j) = ∑ r : Fin k, bU.repr u r • b (Sum.inl r) := by
      have := congrArg Subtype.val hrep
      rw [Submodule.coe_sum] at this
      have hb_inl : ∀ r : Fin k, b (Sum.inl r) = (bU r).1 := fun r => by
        simp [b, v, coe_basisOfLinearIndependentOfCardEqFinrank]
      simpa only [u, SetLike.val_smul, hb_inl] using this.symm
    rw [hsum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [map_smul, Module.Basis.repr_self]
  let B : Fin m → Matrix (Fin k) (Fin k) ℚ := fun a => (M a).toBlocks₁₁
  let D : Fin m → Matrix (Fin l) (Fin l) ℚ := fun a => (M a).toBlocks₂₂
  have hfinM : (Set.range fun w : List (Fin m) => (w.map M).prod).Finite := by
    refine (hfin.image fun Q => φ (Matrix.toLin' Q)).subset ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨(w.map A).prod, ⟨w, rfl⟩, (hprodM w).symm⟩
  have hfinB : (Set.range fun w : List (Fin m) => (w.map B).prod).Finite := by
    refine (hfinM.image Matrix.toBlocks₁₁).subset ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨(w.map M).prod, ⟨w, rfl⟩, (fromBlocks_upper_prod M hlow w).2.1⟩
  have hfinD : (Set.range fun w : List (Fin m) => (w.map D).prod).Finite := by
    refine (hfinM.image Matrix.toBlocks₂₂).subset ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨(w.map M).prod, ⟨w, rfl⟩, (fromBlocks_upper_prod M hlow w).2.2⟩
  obtain ⟨z, hz0⟩ := hz
  have hzM : (z.map M).prod = 0 := by rw [hprodM z, hz0, map_zero, map_zero]
  have hzB : (z.map B).prod = 0 := by
    rw [← (fromBlocks_upper_prod M hlow z).2.1, hzM]; ext i j; rfl
  have hzD : (z.map D).prod = 0 := by
    rw [← (fromBlocks_upper_prod M hlow z).2.2, hzM]; ext i j; rfl
  obtain ⟨w₁, hw₁len, hw₁0⟩ := hIH k hk_lt m B hfinB ⟨z, hzB⟩
  obtain ⟨w₂, hw₂len, hw₂0⟩ := hIH l hl_lt m D hfinD ⟨z, hzD⟩
  refine ⟨w₁ ++ w₂, ?_, ?_⟩
  · calc (w₁ ++ w₂).length = w₁.length + w₂.length := List.length_append
      _ ≤ c * k ^ e + c * l ^ e := Nat.add_le_add hw₁len hw₂len
      _ = c * (k ^ e + l ^ e) := (Nat.mul_add c _ _).symm
      _ ≤ c * (k + l) ^ e := Nat.mul_le_mul_left c (pow_add_le_add_pow he)
      _ = c * d ^ e := by rw [hkl]
  · have hMprod : ((w₁ ++ w₂).map M).prod = 0 := by
      rw [List.map_append, List.prod_append]
      obtain ⟨p21, p11, _⟩ := fromBlocks_upper_prod M hlow w₁
      obtain ⟨q21, _, q22⟩ := fromBlocks_upper_prod M hlow w₂
      rw [← Matrix.fromBlocks_toBlocks ((w₁.map M).prod),
          ← Matrix.fromBlocks_toBlocks ((w₂.map M).prod),
          p21, p11, hw₁0, q21, q22, hw₂0, Matrix.fromBlocks_multiply]
      simp
    have : φ (Matrix.toLin' ((w₁ ++ w₂).map A).prod) = φ 0 := by
      rw [← hprodM (w₁ ++ w₂), hMprod, map_zero]
    exact Matrix.toLin'.injective (φ.injective this |>.trans (map_zero _).symm)

-- ============================================================================
-- Section 6: Invariant integer lattice conjugacy
-- ============================================================================

private lemma int_lattice_conjugate {d m : ℕ} (_hd : 1 ≤ d)
    (A : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (hfin : (Set.range fun w : List (Fin m) => (w.map A).prod).Finite) :
    ∃ (B : Fin m → Matrix (Fin d) (Fin d) ℤ) (P : Matrix (Fin d) (Fin d) ℚ),
      IsUnit P ∧ ∀ a : Fin m, (B a).map (Int.cast : ℤ → ℚ) = P⁻¹ * A a * P := by
  classical
  let S := hfin.toFinset
  let D : ℕ := ∏ Q ∈ S, ∏ i : Fin d, ∏ j : Fin d, (Q i j).den
  have hDpos : 0 < D := by
    refine Finset.prod_pos fun Q _ => Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
    exact (Q i j).pos
  have hDneQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  have hden_dvd : ∀ Q ∈ S, ∀ i j : Fin d, (Q i j).den ∣ D := fun Q hQ i j => by
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hQ)
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hint_entry : ∀ Q ∈ S, ∀ i j : Fin d, (((D : ℚ) * Q i j).num : ℚ) = (D : ℚ) * Q i j := by
    intro Q hQ i j
    obtain ⟨t, ht⟩ := hden_dvd Q hQ i j
    have heq : (D : ℚ) * Q i j = ((t : ℤ) * (Q i j).num : ℤ) := by
      rw [ht, Nat.cast_mul]
      have hdenne : ((Q i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Q i j).pos.ne'
      calc ((Q i j).den : ℚ) * (t : ℚ) * Q i j
          = (t : ℚ) * (Q i j * ((Q i j).den : ℚ)) := by ring
        _ = (t : ℚ) * ((Q i j).num : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = (((t : ℤ) * (Q i j).num : ℤ) : ℚ) := by push_cast; ring
    rw [heq, Rat.num_intCast]
  let colZ : Matrix (Fin d) (Fin d) ℚ → Fin d → (Fin d → ℤ) :=
    fun Q j i => ((D : ℚ) * Q i j).num
  let L : Submodule ℤ (Fin d → ℤ) :=
    Submodule.span ℤ {v | ∃ Q ∈ S, ∃ j : Fin d, v = colZ Q j}
  have h1S : (1 : Matrix (Fin d) (Fin d) ℚ) ∈ S :=
    hfin.mem_toFinset.mpr ⟨[], rfl⟩
  have hDsingle : ∀ j : Fin d, (D : ℤ) • Pi.single j (1 : ℤ) ∈ L := by
    intro j
    have heq : (D : ℤ) • Pi.single j (1 : ℤ) = colZ 1 j := by
      ext i
      by_cases hij : i = j
      · subst hij
        simp [colZ, Rat.num_natCast]
      · simp [colZ, hij]
    rw [heq]
    exact Submodule.subset_span ⟨1, h1S, j, rfl⟩
  have hrank_le : Module.finrank ℤ L ≤ d := by
    calc Module.finrank ℤ L ≤ Module.finrank ℤ (Fin d → ℤ) := Submodule.finrank_le L
      _ = d := Module.finrank_fin_fun ℤ
  have hrank_ge : d ≤ Module.finrank ℤ L := by
    let gen : Fin d → L := fun j => ⟨(D : ℤ) • Pi.single j (1 : ℤ), hDsingle j⟩
    have hli : LinearIndependent ℤ gen := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hi := congrFun (congrArg Subtype.val hc) i
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, gen, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ZeroMemClass.coe_zero,
        Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_right (Int.natCast_ne_zero.mpr hDpos.ne')
    simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank
  have hrank : Module.finrank ℤ L = d := le_antisymm hrank_le hrank_ge
  let b : Module.Basis (Fin d) ℤ L := Module.finBasisOfFinrankEq ℤ L hrank
  let P : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => ((b j).1 i : ℚ)
  have hP_unit : IsUnit P := by
    let C : Matrix (Fin d) (Fin d) ℚ :=
      Matrix.of fun k j => (D : ℚ)⁻¹ * (b.repr ⟨(D : ℤ) • Pi.single j 1, hDsingle j⟩ k : ℚ)
    have hPC : P * C = 1 := by
      ext i j
      have hrep := b.sum_repr ⟨(D : ℤ) • Pi.single j 1, hDsingle j⟩
      have hi := congrFun (congrArg Subtype.val hrep) i
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hi
      have hiQ : ∑ k : Fin d, (b.repr ⟨(D : ℤ) • Pi.single j 1, hDsingle j⟩ k : ℚ) *
          ((b k).1 i : ℚ) = (D : ℚ) * (if i = j then 1 else 0) := by
        have := congrArg (Int.cast : ℤ → ℚ) hi
        push_cast at this
        simpa [Pi.single_apply] using this
      simp only [Matrix.mul_apply, P, C, Matrix.of_apply, Matrix.one_apply]
      calc ∑ k : Fin d, ((b k).1 i : ℚ) *
            ((D : ℚ)⁻¹ * (b.repr ⟨(D : ℤ) • Pi.single j 1, hDsingle j⟩ k : ℚ))
          = (D : ℚ)⁻¹ * ∑ k : Fin d,
            (b.repr ⟨(D : ℤ) • Pi.single j 1, hDsingle j⟩ k : ℚ) * ((b k).1 i : ℚ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = (D : ℚ)⁻¹ * ((D : ℚ) * if i = j then 1 else 0) := by rw [hiQ]
        _ = if i = j then 1 else 0 := by rw [← mul_assoc, inv_mul_cancel₀ hDneQ, one_mul]
    have hdet : P.det ≠ 0 := by
      intro hd0
      have h := congrArg Matrix.det hPC
      rw [Matrix.det_mul, hd0, zero_mul, Matrix.det_one] at h
      exact zero_ne_one h
    exact (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinv_L : ∀ (a : Fin m) (v : Fin d → ℤ), v ∈ L →
      ∃ v' : Fin d → ℤ, v' ∈ L ∧ ∀ i : Fin d,
        (v' i : ℚ) = (A a).mulVec (fun k => (v k : ℚ)) i := by
    intro a v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨Q, hQ, j, rfl⟩
      have hAQ : A a * Q ∈ S := by
        obtain ⟨w, rfl⟩ := hfin.mem_toFinset.mp hQ
        exact hfin.mem_toFinset.mpr ⟨a :: w, by simp⟩
      refine ⟨colZ (A a * Q) j, Submodule.subset_span ⟨A a * Q, hAQ, j, rfl⟩, fun i => ?_⟩
      dsimp only [colZ]
      rw [hint_entry (A a * Q) hAQ i j]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hint_entry Q hQ k j]
      ring
    · exact ⟨0, L.zero_mem, fun i => by simp [Matrix.mulVec, dotProduct]⟩
    · rintro x y _ _ ⟨x', hx', hxeq⟩ ⟨y', hy', hyeq⟩
      refine ⟨x' + y', L.add_mem hx' hy', fun i => ?_⟩
      simp only [Pi.add_apply, Int.cast_add, hxeq i, hyeq i, Matrix.mulVec, dotProduct]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    · rintro r x _ ⟨x', hx', hxeq⟩
      refine ⟨r • x', L.smul_mem r hx', fun i => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, hxeq i, Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
  have hcol_map : ∀ (a : Fin m) (j : Fin d), ∃ w : L, ∀ i : Fin d,
      (w.1 i : ℚ) = (A a * P) i j := by
    intro a j
    obtain ⟨v', hv', heq⟩ := hinv_L a (b j).1 (b j).2
    refine ⟨⟨v', hv'⟩, fun i => ?_⟩
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, P] using heq i
  choose img himg using hcol_map
  let B : Fin m → Matrix (Fin d) (Fin d) ℤ := fun a =>
    Matrix.of fun k j => b.repr (img a j) k
  refine ⟨B, P, hP_unit, fun a => ?_⟩
  have hAP : A a * P = P * (B a).map (Int.cast : ℤ → ℚ) := by
    ext i j
    rw [← himg a j]
    have hrep := b.sum_repr (img a j)
    have hi := congrFun (congrArg Subtype.val hrep) i
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hi
    have hiQ := congrArg (Int.cast : ℤ → ℚ) hi
    push_cast at hiQ
    rw [← hiQ]
    simp only [Matrix.mul_apply, P, B, Matrix.map_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hPP : P⁻¹ * P = 1 :=
    Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP_unit)
  calc (B a).map (Int.cast : ℤ → ℚ)
      = (P⁻¹ * P) * (B a).map (Int.cast : ℤ → ℚ) := by rw [hPP, Matrix.one_mul]
    _ = P⁻¹ * (P * (B a).map (Int.cast : ℤ → ℚ)) := Matrix.mul_assoc _ _ _
    _ = P⁻¹ * (A a * P) := by rw [← hAP]
    _ = P⁻¹ * A a * P := (Matrix.mul_assoc _ _ _).symm

-- ============================================================================
-- Section 7: Complete bound for dimension d = 2 (≤ 945)
-- ============================================================================

private lemma int_mat2_trace_bound (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hfin : (Set.range fun k : ℕ => M ^ k).Finite) :
    -2 ≤ M.trace ∧ M.trace ≤ 2 := by
  have hfin_det : (Set.range fun k : ℕ => M.det ^ k).Finite := by
    refine (hfin.image Matrix.det).subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨M ^ k, ⟨k, rfl⟩, Matrix.det_pow M k⟩
  have hq : M.det = -1 ∨ M.det = 0 ∨ M.det = 1 := finite_pow_int_mem hfin_det
  have : Finite (Set.range fun k : ℕ => M ^ k) := hfin.to_subtype
  obtain ⟨x, y, hxy, hEq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (Set.rangeFactorization fun k : ℕ => M ^ k)
  have hpow : M ^ x = M ^ y := congrArg Subtype.val hEq
  have ⟨i, j, hij, hijEq⟩ : ∃ i j : ℕ, i < j ∧ M ^ i = M ^ j :=
    lt_or_gt_of_ne hxy |>.elim (fun h => ⟨x, y, h, hpow⟩) (fun h => ⟨y, x, h, hpow.symm⟩)
  have hcontra : ∀ (lam : ℝ),
      lam ^ 2 - (M.trace : ℝ) * lam + (M.det : ℝ) = 0 → 1 < |lam| → False := by
    intro lam hroot habs
    let MR : Matrix (Fin 2) (Fin 2) ℝ := M.map (Int.cast : ℤ → ℝ)
    let N : Matrix (Fin 2) (Fin 2) ℝ := MR - lam • 1
    have hNdet : N.det = 0 := by
      simp only [N, MR, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Matrix.map_apply, Matrix.trace_fin_two,
        Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        mul_one, mul_zero, sub_zero, Int.cast_add, Int.cast_sub, Int.cast_mul] at hroot ⊢
      linarith
    have hnotinj : ¬ Function.Injective N.mulVecLin := by
      intro hinj
      obtain ⟨v, hv0, hvker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hNdet
      exact hv0 (hinj (by rw [Matrix.mulVecLin_apply, map_zero]; exact hvker))
    obtain ⟨v, hv0, hvker⟩ : ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ N.mulVec v = 0 := by
      obtain ⟨v₁, v₂, hEqv, hnev⟩ := Function.not_injective_iff.mp hnotinj
      refine ⟨v₁ - v₂, sub_ne_zero.mpr hnev, ?_⟩
      change N.mulVecLin (v₁ - v₂) = 0
      rw [map_sub, hEqv, sub_self]
    have hMv : MR.mulVec v = lam • v := by
      have : MR.mulVec v - lam • v = 0 := by
        simpa [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hvker
      exact sub_eq_zero.mp this
    have hMpow : ∀ k : ℕ, (MR ^ k).mulVec v = lam ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv, smul_smul,
          ← pow_succ]
    have hMR_eq : MR ^ i = MR ^ j := by
      let φ : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℝ :=
        (Int.castRingHom ℝ).mapMatrix
      change φ M ^ i = φ M ^ j
      rw [← map_pow φ, ← map_pow φ, hijEq]
    have hlam_eq : lam ^ i • v = lam ^ j • v := by
      rw [← hMpow i, ← hMpow j, hMR_eq]
    have hsc : lam ^ i = lam ^ j := by
      have ⟨t, ht⟩ : ∃ t : Fin 2, v t ≠ 0 := by
        by_contra h
        push Not at h
        exact hv0 (funext h)
      have hti := congrFun hlam_eq t
      simp only [Pi.smul_apply, smul_eq_mul] at hti
      exact mul_right_cancel₀ ht hti
    have habs_eq : |lam| ^ i = |lam| ^ j := by
      rw [← abs_pow, ← abs_pow, hsc]
    have hlt : |lam| ^ i < |lam| ^ j :=
      pow_lt_pow_right₀ habs hij
    linarith
  have hqR : (M.det : ℝ) = -1 ∨ (M.det : ℝ) = 0 ∨ (M.det : ℝ) = 1 := by
    rcases hq with h | h | h <;> simp [h]
  constructor
  · by_contra hlt
    push Not at hlt
    have ht : (M.trace : ℝ) ≤ -3 := by exact_mod_cast (show M.trace ≤ -3 by omega)
    let Δ : ℝ := (M.trace : ℝ) ^ 2 - 4 * (M.det : ℝ)
    have hΔ : 0 ≤ Δ := by
      rcases hqR with h | h | h <;> simp [Δ, h] <;> nlinarith
    let lam : ℝ := ((M.trace : ℝ) - Real.sqrt Δ) / 2
    apply hcontra lam
    · have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
      dsimp only [lam, Δ] at hsq ⊢
      nlinarith
    · have hsq_nn : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
      have hlam_lt : lam < -1 := by dsimp only [lam]; linarith
      rw [abs_of_neg (by linarith)]
      linarith
  · by_contra hgt
    push Not at hgt
    have ht : (3 : ℝ) ≤ (M.trace : ℝ) := by exact_mod_cast (show 3 ≤ M.trace by omega)
    let Δ : ℝ := (M.trace : ℝ) ^ 2 - 4 * (M.det : ℝ)
    have hΔ : 0 ≤ Δ := by
      rcases hqR with h | h | h <;> simp [Δ, h] <;> nlinarith
    let lam : ℝ := ((M.trace : ℝ) + Real.sqrt Δ) / 2
    apply hcontra lam
    · have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
      dsimp only [lam, Δ] at hsq ⊢
      nlinarith
    · have hsq_nn : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
      have hlam_gt : 1 < lam := by dsimp only [lam]; linarith
      rw [abs_of_pos (by linarith)]
      linarith

private lemma dim_two_normal_form_card {m : ℕ}
    (C : Fin m → Matrix (Fin 2) (Fin 2) ℚ)
    (hfinC : (Set.range fun w : List (Fin m) => (w.map C).prod).Finite)
    (a₁ a₂ : Fin m)
    (hCa1_10 : C a₁ 1 0 = 1)
    (hCa2_01_ne : C a₂ 0 1 ≠ 0)
    (hC_00_mem : ∀ w : List (Fin m),
      (w.map C).prod 0 0 = -1 ∨ (w.map C).prod 0 0 = 0 ∨ (w.map C).prod 0 0 = 1)
    (hC_tr : ∀ w : List (Fin m), ∃ t : ℤ, -2 ≤ t ∧ t ≤ 2 ∧ (w.map C).prod.trace = (t : ℚ)) :
    hfinC.toFinset.card ≤ 945 := by
  have hC_00_int : ∀ w : List (Fin m),
      ∃ z : ℤ, -1 ≤ z ∧ z ≤ 1 ∧ (w.map C).prod 0 0 = z := by
    intro w
    rcases hC_00_mem w with h | h | h
    · exact ⟨-1, by omega, by omega, by simpa using h⟩
    · exact ⟨0, by omega, by omega, by simpa using h⟩
    · exact ⟨1, by omega, by omega, by simpa using h⟩
  have hC_01_int : ∀ w : List (Fin m), ∃ z : ℤ, -2 ≤ z ∧ z ≤ 2 ∧ (w.map C).prod 0 1 = z := by
    intro w
    obtain ⟨z3, hz3a, hz3b, hz3⟩ := hC_00_int (w ++ [a₁])
    obtain ⟨z1, hz1a, hz1b, hz1⟩ := hC_00_int w
    obtain ⟨z2, hz2a, hz2b, hz2⟩ := hC_00_int [a₁]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hz2
    have heq : ((w ++ [a₁]).map C).prod 0 0 =
        (w.map C).prod 0 0 * C a₁ 0 0 + (w.map C).prod 0 1 := by
      simp [List.map_append, List.prod_append, Matrix.mul_apply, Fin.sum_univ_two, hCa1_10]
    rw [hz3, hz1, hz2] at heq
    refine ⟨z3 - z1 * z2, by nlinarith, by nlinarith, ?_⟩
    push_cast
    linarith
  have hCa2_01_vals : C a₂ 0 1 = -2 ∨ C a₂ 0 1 = -1 ∨ C a₂ 0 1 = 1 ∨ C a₂ 0 1 = 2 := by
    obtain ⟨z, hz1, hz2, hzeq⟩ := hC_01_int [a₂]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hzeq
    have hzne : z ≠ 0 := by intro h0; rw [h0, Int.cast_zero] at hzeq; exact hCa2_01_ne hzeq
    have hcases : z = -2 ∨ z = -1 ∨ z = 1 ∨ z = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> simp [hzeq]
  have hC_210_int : ∀ w : List (Fin m), ∃ z : ℤ, -4 ≤ z ∧ z ≤ 4 ∧ 2 * (w.map C).prod 1 0 = z := by
    intro w
    obtain ⟨z3, hz3a, hz3b, hz3⟩ := hC_00_int (a₂ :: w)
    obtain ⟨z1, hz1a, hz1b, hz1⟩ := hC_00_int [a₂]
    obtain ⟨z2, hz2a, hz2b, hz2⟩ := hC_00_int w
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hz1
    have heq : ((a₂ :: w).map C).prod 0 0 =
        C a₂ 0 0 * (w.map C).prod 0 0 + C a₂ 0 1 * (w.map C).prod 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hz3, hz1, hz2] at heq
    let p : ℤ := z3 - z1 * z2
    have hpa : -2 ≤ p := by dsimp only [p]; nlinarith
    have hpb : p ≤ 2 := by dsimp only [p]; nlinarith
    have hp_eq : C a₂ 0 1 * (w.map C).prod 1 0 = (p : ℚ) := by
      dsimp only [p]; push_cast; linarith
    rcases hCa2_01_vals with hc | hc | hc | hc <;> rw [hc] at hp_eq
    · exact ⟨-p, by omega, by omega, by push_cast; linarith⟩
    · exact ⟨-2 * p, by omega, by omega, by push_cast; linarith⟩
    · exact ⟨2 * p, by omega, by omega, by push_cast; linarith⟩
    · exact ⟨p, by omega, by omega, by push_cast; linarith⟩
  have hC_11_int : ∀ w : List (Fin m), ∃ z : ℤ, -3 ≤ z ∧ z ≤ 3 ∧ (w.map C).prod 1 1 = z := by
    intro w
    obtain ⟨t, ht1, ht2, htr⟩ := hC_tr w
    obtain ⟨z00, hz00a, hz00b, hz00⟩ := hC_00_int w
    refine ⟨t - z00, by omega, by omega, ?_⟩
    have h11 : (w.map C).prod 1 1 = (w.map C).prod.trace - (w.map C).prod 0 0 := by
      rw [Matrix.trace_fin_two]; ring
    rw [h11, htr, hz00]; push_cast; ring
  let box : Finset (ℤ × ℤ × ℤ × ℤ) :=
    (Finset.Icc (-1 : ℤ) 1) ×ˢ
      ((Finset.Icc (-2 : ℤ) 2) ×ˢ ((Finset.Icc (-4 : ℤ) 4) ×ˢ (Finset.Icc (-3 : ℤ) 3)))
  have hbox_card : box.card = 945 := by
    have h1 : (Finset.Icc (-1 : ℤ) 1).card = 3 := by decide
    have h2 : (Finset.Icc (-2 : ℤ) 2).card = 5 := by decide
    have h3 : (Finset.Icc (-4 : ℤ) 4).card = 9 := by decide
    have h4 : (Finset.Icc (-3 : ℤ) 3).card = 7 := by decide
    simp only [box, Finset.card_product, h1, h2, h3, h4]
  let enc : hfinC.toFinset → box := fun M =>
    let Q := M.1
    ⟨((Q 0 0).num, (Q 0 1).num, (2 * Q 1 0).num, (Q 1 1).num), by
      obtain ⟨w, hw⟩ := hfinC.mem_toFinset.mp M.2
      dsimp only at hw
      obtain ⟨z00, hz00a, hz00b, hz00⟩ := hC_00_int w
      obtain ⟨z01, hz01a, hz01b, hz01⟩ := hC_01_int w
      obtain ⟨z10, hz10a, hz10b, hz10⟩ := hC_210_int w
      obtain ⟨z11, hz11a, hz11b, hz11⟩ := hC_11_int w
      rw [hw] at hz00 hz01 hz10 hz11
      simp only [Q, box, Finset.mem_product, Finset.mem_Icc, hz00, hz01, hz10, hz11, Rat.num_intCast]
      exact ⟨⟨hz00a, hz00b⟩, ⟨hz01a, hz01b⟩, ⟨hz10a, hz10b⟩, ⟨hz11a, hz11b⟩⟩⟩
  have henc_inj : Function.Injective enc := by
    intro M₁ M₂ hEq
    obtain ⟨w₁, hw₁⟩ := hfinC.mem_toFinset.mp M₁.2
    obtain ⟨w₂, hw₂⟩ := hfinC.mem_toFinset.mp M₂.2
    dsimp only at hw₁ hw₂
    have hnum_eq : ∀ (a b : ℚ), (∃ z : ℤ, a = z) → (∃ z : ℤ, b = z) → a.num = b.num → a = b := by
      rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩ h
      simp only [Rat.num_intCast] at h
      rw [h]
    have ht := congrArg Subtype.val hEq
    simp only [enc, Prod.mk.injEq] at ht
    obtain ⟨t00, t01, t10, t11⟩ := ht
    apply Subtype.ext
    ext i j
    obtain ⟨z00_1, _, _, h00_1⟩ := hC_00_int w₁
    obtain ⟨z00_2, _, _, h00_2⟩ := hC_00_int w₂
    obtain ⟨z01_1, _, _, h01_1⟩ := hC_01_int w₁
    obtain ⟨z01_2, _, _, h01_2⟩ := hC_01_int w₂
    obtain ⟨z10_1, _, _, h10_1⟩ := hC_210_int w₁
    obtain ⟨z10_2, _, _, h10_2⟩ := hC_210_int w₂
    obtain ⟨z11_1, _, _, h11_1⟩ := hC_11_int w₁
    obtain ⟨z11_2, _, _, h11_2⟩ := hC_11_int w₂
    rw [hw₁] at h00_1 h01_1 h10_1 h11_1
    rw [hw₂] at h00_2 h01_2 h10_2 h11_2
    fin_cases i <;> fin_cases j
    · exact hnum_eq _ _ ⟨z00_1, h00_1⟩ ⟨z00_2, h00_2⟩ t00
    · exact hnum_eq _ _ ⟨z01_1, h01_1⟩ ⟨z01_2, h01_2⟩ t01
    · exact mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0)
        (hnum_eq _ _ ⟨z10_1, h10_1⟩ ⟨z10_2, h10_2⟩ t10)
    · exact hnum_eq _ _ ⟨z11_1, h11_1⟩ ⟨z11_2, h11_2⟩ t11
  rw [← hbox_card]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective enc henc_inj

private lemma dim_two_diag_scale_card {m : ℕ}
    (B : Fin m → Matrix (Fin 2) (Fin 2) ℚ)
    (hfinB : (Set.range fun w : List (Fin m) => (w.map B).prod).Finite)
    (a₁ a₂ : Fin m)
    (ha₁_10 : B a₁ 1 0 ≠ 0)
    (ha₂_01 : B a₂ 0 1 ≠ 0)
    (hB_00_mem : ∀ w : List (Fin m),
      (w.map B).prod 0 0 = -1 ∨ (w.map B).prod 0 0 = 0 ∨ (w.map B).prod 0 0 = 1)
    (hB_tr : ∀ w : List (Fin m), ∃ t : ℤ, -2 ≤ t ∧ t ≤ 2 ∧ (w.map B).prod.trace = (t : ℚ)) :
    hfinB.toFinset.card ≤ 945 := by
  let sc : ℚ := B a₁ 1 0
  let D : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then sc else 0
  have hD_unit : IsUnit D := by
    have hdet : D.det = sc := by simp [D, Matrix.det_fin_two]
    exact (Matrix.isUnit_iff_isUnit_det D).mpr (by rw [hdet]; exact isUnit_iff_ne_zero.mpr ha₁_10)
  have hD_inv : D⁻¹ = Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then sc⁻¹ else 0 := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, and_self, and_false, false_and,
        mul_one, mul_zero, zero_mul, add_zero, zero_add, Matrix.one_apply]
    exact mul_inv_cancel₀ ha₁_10
  let C : Fin m → Matrix (Fin 2) (Fin 2) ℚ := fun a => D⁻¹ * B a * D
  have hC_prod : ∀ w : List (Fin m), (w.map C).prod = D⁻¹ * (w.map B).prod * D :=
    prod_conj B D hD_unit
  have hC_00 : ∀ w : List (Fin m), (w.map C).prod 0 0 = (w.map B).prod 0 0 := by
    intro w
    rw [hC_prod w, hD_inv]
    simp only [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, and_self, and_false, false_and,
      mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]
  have hC_01 : ∀ w : List (Fin m), (w.map C).prod 0 1 = (w.map B).prod 0 1 * sc := by
    intro w
    rw [hC_prod w, hD_inv]
    simp [D, Matrix.mul_apply]
  have hC_10 : ∀ w : List (Fin m), (w.map C).prod 1 0 = sc⁻¹ * (w.map B).prod 1 0 := by
    intro w
    rw [hC_prod w, hD_inv]
    simp [D, Matrix.mul_apply]
  have hCa1_10 : C a₁ 1 0 = 1 := by
    have := hC_10 [a₁]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
    rw [this, inv_mul_cancel₀ ha₁_10]
  have hCa2_01_ne : C a₂ 0 1 ≠ 0 := by
    have := hC_01 [a₂]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
    rw [this]
    exact mul_ne_zero ha₂_01 ha₁_10
  have hC_00_mem : ∀ w : List (Fin m),
      (w.map C).prod 0 0 = -1 ∨ (w.map C).prod 0 0 = 0 ∨ (w.map C).prod 0 0 = 1 := by
    intro w; rw [hC_00 w]; exact hB_00_mem w
  have hC_tr : ∀ w : List (Fin m), ∃ t : ℤ, -2 ≤ t ∧ t ≤ 2 ∧ (w.map C).prod.trace = (t : ℚ) := by
    intro w
    obtain ⟨t, ht1, ht2, ht⟩ := hB_tr w
    refine ⟨t, ht1, ht2, ?_⟩
    rw [hC_prod w, Matrix.trace_mul_cycle,
      Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD_unit), Matrix.one_mul, ht]
  have hfinC : (Set.range fun w : List (Fin m) => (w.map C).prod).Finite :=
    finite_range_conj B D hD_unit hfinB
  have hcardC : hfinC.toFinset.card ≤ 945 :=
    dim_two_normal_form_card C hfinC a₁ a₂ hCa1_10 hCa2_01_ne hC_00_mem hC_tr
  have hinj : Function.Injective (fun M : hfinB.toFinset =>
      (⟨D⁻¹ * M.1 * D, by
        obtain ⟨w, hw⟩ := hfinB.mem_toFinset.mp M.2
        dsimp only at hw
        exact hfinC.mem_toFinset.mpr ⟨w, by dsimp only; rw [hC_prod w, hw]⟩⟩ : hfinC.toFinset)) := by
    intro M₁ M₂ hEq
    have hval := congrArg Subtype.val hEq
    dsimp only at hval
    have h1 := Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD_unit)
    apply Subtype.ext
    calc M₁.1 = D * (D⁻¹ * M₁.1 * D) * D⁻¹ := by
          simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
          rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      _ = D * (D⁻¹ * M₂.1 * D) * D⁻¹ := by rw [hval]
      _ = M₂.1 := by
          simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
          rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hle : hfinB.toFinset.card ≤ hfinC.toFinset.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
  exact hle.trans hcardC

private lemma dim_two_rank1_conj {m : ℕ} (AQ : Fin m → Matrix (Fin 2) (Fin 2) ℚ)
    (a₀ : Fin m) (x y' : Fin 2 → ℚ) (ε : ℚ)
    (hyx1 : dotProduct y' x = 1)
    (ha0ε : AQ a₀ = ε • Matrix.vecMulVec x y') :
    ∃ (B : Fin m → Matrix (Fin 2) (Fin 2) ℚ) (P0 : Matrix (Fin 2) (Fin 2) ℚ),
      IsUnit P0 ∧ (∀ a, B a = P0⁻¹ * AQ a * P0) ∧
      B a₀ = Matrix.of fun i j => if i = 0 ∧ j = 0 then ε else 0 := by
  let e2 : Fin 2 → ℚ := fun i => if i = 0 then -y' 1 else y' 0
  have he2_dot : dotProduct y' e2 = 0 := by
    simp only [dotProduct, Fin.sum_univ_two, e2, Fin.isValue, ↓reduceIte, one_ne_zero]
    ring
  let P0 : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j => if j = 0 then x i else e2 i
  have hP0_unit : IsUnit P0 := by
    have hdet : P0.det ≠ 0 := by
      intro hd0
      have h1 : y' 0 * x 0 + y' 1 * x 1 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two] using hyx1
      have h2 : x 0 * e2 1 - e2 0 * x 1 = 0 := by
        simpa [P0, Matrix.det_fin_two] using hd0
      simp only [e2, Fin.isValue, ↓reduceIte, one_ne_zero] at h2
      linarith
    exact (Matrix.isUnit_iff_isUnit_det P0).mpr (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨fun a => P0⁻¹ * AQ a * P0, P0, hP0_unit, fun _ => rfl, ?_⟩
  have hmul : AQ a₀ * P0 = P0 * (Matrix.of fun i j => if i = 0 ∧ j = 0 then ε else 0) := by
    rw [ha0ε]
    ext i j
    fin_cases j
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, P0, Matrix.of_apply, Fin.zero_eta, Fin.isValue,
        ↓reduceIte, one_ne_zero, and_true, mul_zero, add_zero]
      have h1 : y' 0 * x 0 + y' 1 * x 1 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two] using hyx1
      calc ε * (x i * y' 0) * x 0 + ε * (x i * y' 1) * x 1
          = x i * ε * (y' 0 * x 0 + y' 1 * x 1) := by ring
        _ = x i * ε := by rw [h1, mul_one]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, P0, Matrix.of_apply, Fin.mk_one, Fin.isValue,
        ↓reduceIte, one_ne_zero, and_false, mul_zero, add_zero]
      have h2 : y' 0 * e2 0 + y' 1 * e2 1 = 0 := by
        simpa [dotProduct, Fin.sum_univ_two] using he2_dot
      calc ε * (x i * y' 0) * e2 0 + ε * (x i * y' 1) * e2 1
          = x i * ε * (y' 0 * e2 0 + y' 1 * e2 1) := by ring
        _ = 0 := by rw [h2, mul_zero]
  have hPP := Matrix.nonsing_inv_mul P0 ((Matrix.isUnit_iff_isUnit_det P0).mp hP0_unit)
  calc P0⁻¹ * AQ a₀ * P0 = P0⁻¹ * (AQ a₀ * P0) := Matrix.mul_assoc _ _ _
    _ = P0⁻¹ * (P0 * Matrix.of fun i j => if i = 0 ∧ j = 0 then ε else 0) := by rw [hmul]
    _ = (P0⁻¹ * P0) * Matrix.of fun i j => if i = 0 ∧ j = 0 then ε else 0 :=
        (Matrix.mul_assoc _ _ _).symm
    _ = Matrix.of fun i j => if i = 0 ∧ j = 0 then ε else 0 := by rw [hPP, Matrix.one_mul]

private lemma dim_two_entry00_mem {m : ℕ}
    (B : Fin m → Matrix (Fin 2) (Fin 2) ℚ)
    (hfinB : (Set.range fun w : List (Fin m) => (w.map B).prod).Finite)
    (a₀ : Fin m) (ε : ℚ) (hε_sq : ε * ε = 1)
    (hBa0 : B a₀ = Matrix.of fun i j => if i = 0 ∧ j = 0 then ε else 0)
    (w : List (Fin m)) :
    (w.map B).prod 0 0 = -1 ∨ (w.map B).prod 0 0 = 0 ∨ (w.map B).prod 0 0 = 1 := by
  have h := finite_pows_of_finite_range B hfinB ([a₀] ++ w ++ [a₀])
  have hM : (([a₀] ++ w ++ [a₀]).map B).prod =
      Matrix.of fun i j => if i = 0 ∧ j = 0 then (w.map B).prod 0 0 else 0 := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    rw [hBa0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, ↓reduceIte, one_ne_zero, and_self, and_false, false_and,
        true_and, mul_zero, zero_mul, add_zero]
    calc ε * (w.map B).prod 0 0 * ε = (ε * ε) * (w.map B).prod 0 0 := by ring
      _ = (w.map B).prod 0 0 := by rw [hε_sq, one_mul]
  have hpow : ∀ k : ℕ, ((([a₀] ++ w ++ [a₀]).map B).prod) ^ (k + 1) =
      Matrix.of fun i j => if i = 0 ∧ j = 0 then ((w.map B).prod 0 0) ^ (k + 1) else 0 := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one, pow_one]; exact hM
    | succ k ih =>
      rw [pow_succ, ih, hM]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
          Fin.isValue, ↓reduceIte, one_ne_zero, and_self, and_false, false_and,
          true_and, mul_zero, zero_mul, add_zero]
      · rw [← pow_succ]
  apply finite_pow_rat_mem
  have hfin_s : (Set.range fun k : ℕ => ((w.map B).prod 0 0) ^ (k + 1)).Finite := by
    refine (h.image fun Q => Q 0 0).subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨_, ⟨k + 1, rfl⟩, by dsimp only; rw [hpow k]; simp⟩
  refine (hfin_s.insert (1 : ℚ)).subset ?_
  rintro _ ⟨k, rfl⟩
  dsimp only
  cases k with
  | zero => exact Set.mem_insert_iff.mpr (Or.inl (pow_zero _))
  | succ k => exact Set.mem_insert_of_mem _ ⟨k, rfl⟩

private lemma dim_two_exists_offdiag {m : ℕ}
    (AQ B : Fin m → Matrix (Fin 2) (Fin 2) ℚ)
    (P0 : Matrix (Fin 2) (Fin 2) ℚ) (hP0_unit : IsUnit P0)
    (hB_eq : ∀ a : Fin m, B a = P0⁻¹ * AQ a * P0)
    (hirr : ∀ U : Submodule ℚ (Fin 2 → ℚ),
      (∀ a : Fin m, U.map (Matrix.toLin' (AQ a)) ≤ U) → U = ⊥ ∨ U = ⊤) :
    (∃ a₁ : Fin m, B a₁ 1 0 ≠ 0) ∧ (∃ a₂ : Fin m, B a₂ 0 1 ≠ 0) := by
  have hB_inv_irr : ∀ U : Submodule ℚ (Fin 2 → ℚ),
      (∀ a : Fin m, U.map (Matrix.toLin' (B a)) ≤ U) → U = ⊥ ∨ U = ⊤ := by
    intro U hU
    let U' : Submodule ℚ (Fin 2 → ℚ) := U.map P0.mulVecLin
    have hU' : ∀ a : Fin m, U'.map (Matrix.toLin' (AQ a)) ≤ U' := by
      intro a
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨B a *ᵥ u, hU a ⟨u, hu, rfl⟩, ?_⟩
      change P0 *ᵥ (B a *ᵥ u) = AQ a *ᵥ (P0 *ᵥ u)
      rw [hB_eq a]
      have hPP := Matrix.mul_nonsing_inv P0 ((Matrix.isUnit_iff_isUnit_det P0).mp hP0_unit)
      have hmat : P0 * (P0⁻¹ * AQ a * P0) = AQ a * P0 := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P0 P0⁻¹, hPP, Matrix.one_mul]
      rw [Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec]
    rcases hirr U' hU' with hbot | htop
    · left
      rw [eq_bot_iff]
      intro u hu
      have : P0 *ᵥ u ∈ U' := ⟨u, hu, rfl⟩
      rw [hbot, Submodule.mem_bot] at this
      have hPP' := Matrix.nonsing_inv_mul P0 ((Matrix.isUnit_iff_isUnit_det P0).mp hP0_unit)
      have : P0⁻¹ *ᵥ (P0 *ᵥ u) = 0 := by rw [this, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, hPP', Matrix.one_mulVec] at this
      exact this
    · right
      rw [eq_top_iff]
      intro u _
      have : P0 *ᵥ u ∈ U' := htop ▸ Submodule.mem_top
      obtain ⟨v, hv, hvu⟩ := this
      have hPP' := Matrix.nonsing_inv_mul P0 ((Matrix.isUnit_iff_isUnit_det P0).mp hP0_unit)
      have : v = u := by
        rw [Matrix.mulVecLin_apply] at hvu
        have := congrArg (fun z => P0⁻¹ *ᵥ z) hvu
        simp only [Matrix.mulVec_mulVec, hPP', Matrix.one_mulVec] at this
        exact this
      rwa [← this]
  constructor
  · by_contra h
    push Not at h
    let U0 : Submodule ℚ (Fin 2 → ℚ) :=
      { carrier := {v | v 1 = 0}
        add_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢; rw [ha, hb, add_zero]
        zero_mem' := rfl
        smul_mem' := fun c _ ha => by simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at ha ⊢; rw [ha, mul_zero] }
    have hU0 : ∀ a : Fin m, U0.map (Matrix.toLin' (B a)) ≤ U0 := by
      intro a
      rintro _ ⟨u, hu, rfl⟩
      have hu1 : u 1 = 0 := hu
      change (B a *ᵥ u) 1 = 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h a, hu1, zero_mul, mul_zero, add_zero]
    rcases hB_inv_irr U0 hU0 with hbot | htop
    · have hmem : (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0) ∈ U0 := by
        change (if (1 : Fin 2) = 0 then (1 : ℚ) else 0) = 0; simp
      rw [hbot, Submodule.mem_bot] at hmem
      have h0 : (if (0 : Fin 2) = 0 then (1 : ℚ) else 0) = 0 := congrFun hmem 0
      simp at h0
    · have hmem : (fun i : Fin 2 => if i = 1 then (1 : ℚ) else 0) ∈ U0 := htop ▸ Submodule.mem_top
      simp [U0] at hmem
  · by_contra h
    push Not at h
    let U1 : Submodule ℚ (Fin 2 → ℚ) :=
      { carrier := {v | v 0 = 0}
        add_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢; rw [ha, hb, add_zero]
        zero_mem' := rfl
        smul_mem' := fun c _ ha => by simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at ha ⊢; rw [ha, mul_zero] }
    have hU1 : ∀ a : Fin m, U1.map (Matrix.toLin' (B a)) ≤ U1 := by
      intro a
      rintro _ ⟨u, hu, rfl⟩
      have hu0 : u 0 = 0 := hu
      change (B a *ᵥ u) 0 = 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h a, hu0, zero_mul, mul_zero, add_zero]
    rcases hB_inv_irr U1 hU1 with hbot | htop
    · have hmem : (fun i : Fin 2 => if i = 1 then (1 : ℚ) else 0) ∈ U1 := by
        change (if (0 : Fin 2) = 1 then (1 : ℚ) else 0) = 0; simp
      rw [hbot, Submodule.mem_bot] at hmem
      have h1 : (if (1 : Fin 2) = 1 then (1 : ℚ) else 0) = 0 := congrFun hmem 1
      simp at h1
    · have hmem : (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0) ∈ U1 := htop ▸ Submodule.mem_top
      simp [U1] at hmem

private lemma dim_two_irred_bound {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) ℤ)
    (hfin : (Set.range fun w : List (Fin m) => (w.map A).prod).Finite)
    (hz : ∃ w : List (Fin m), (w.map A).prod = 0)
    (hirr : ∀ U : Submodule ℚ (Fin 2 → ℚ),
      (∀ a : Fin m, U.map (Matrix.toLin' ((A a).map (Int.cast : ℤ → ℚ))) ≤ U) →
      U = ⊥ ∨ U = ⊤) :
    ∃ w : List (Fin m), w.length ≤ 945 ∧ (w.map A).prod = 0 := by
  classical
  by_cases hzero_let : ∃ a : Fin m, A a = 0
  · obtain ⟨a, ha⟩ := hzero_let
    exact ⟨[a], by simp, by simp [ha]⟩
  push Not at hzero_let
  obtain ⟨z, hz0⟩ := hz
  obtain ⟨a₀, ha₀_det⟩ := exists_singular_letter (by decide : 1 ≤ 2) A z hz0
  let AQ : Fin m → Matrix (Fin 2) (Fin 2) ℚ := fun a => (A a).map (Int.cast : ℤ → ℚ)
  have hAQ_prod : ∀ w : List (Fin m), (w.map AQ).prod = ((w.map A).prod).map (Int.cast : ℤ → ℚ) :=
    fun w => (map_int_prod A w).symm
  have hfinQ : (Set.range fun w : List (Fin m) => (w.map AQ).prod).Finite := by
    refine (hfin.image fun Q => Q.map (Int.cast : ℤ → ℚ)).subset ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨(w.map A).prod, ⟨w, rfl⟩, (hAQ_prod w).symm⟩
  have ha₀_neQ : AQ a₀ ≠ 0 := by
    intro h0
    apply hzero_let a₀
    ext i j
    have hij := congrFun (congrFun h0 i) j
    simp only [AQ, Matrix.map_apply, Matrix.zero_apply, Int.cast_eq_zero] at hij
    exact hij
  have ha₀_detQ : (AQ a₀).det = 0 := by
    have : (AQ a₀).det = ((A a₀).det : ℚ) := by
      simp [AQ, Matrix.det_fin_two]
    rw [this, ha₀_det, Int.cast_zero]
  have ha₀_rank : (AQ a₀).rank = 1 := by
    have hle2 : (AQ a₀).rank ≤ 2 :=
      le_trans (Submodule.finrank_le (LinearMap.range (AQ a₀).mulVecLin))
        (by rw [Module.finrank_fin_fun])
    have hlt2 : (AQ a₀).rank ≠ 2 := by
      intro hr2
      have hfull : LinearMap.range (AQ a₀).mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hr2)
      have hsurj : Function.Surjective (AQ a₀).mulVecLin := LinearMap.range_eq_top.mp hfull
      have hinj : Function.Injective (AQ a₀).mulVecLin :=
        LinearMap.injective_iff_surjective.mpr hsurj
      have hdetu : ¬ Function.Injective (AQ a₀).mulVecLin := by
        intro hinj
        obtain ⟨v, hv0, hvker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ha₀_detQ
        exact hv0 (hinj (by rw [Matrix.mulVecLin_apply, map_zero]; exact hvker))
      exact hdetu hinj
    have hne0 : (AQ a₀).rank ≠ 0 := by
      intro hr0
      have hbot : LinearMap.range (AQ a₀).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
      apply ha₀_neQ
      ext i j
      have hmem : (AQ a₀).mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ)) := by
        rw [← hbot]; exact ⟨Pi.single j 1, rfl⟩
      rw [Submodule.mem_bot] at hmem
      have hi := congrFun hmem i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hi
    omega
  obtain ⟨x, y, hxne, hyne, hfac⟩ := rank_one_factor (AQ a₀) ha₀_rank
  by_cases hdot0 : dotProduct y x = 0
  · refine ⟨[a₀, a₀], by simp, ?_⟩
    have hQ0 : AQ a₀ * AQ a₀ = 0 := by
      rw [hfac, vecMulVec_mul_vecMulVec, hdot0, zero_smul]
    ext i j
    have hij := congrFun (congrFun hQ0 i) j
    have hcast := congrFun (congrFun (hAQ_prod [a₀, a₀]) i) j
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Matrix.map_apply, Matrix.zero_apply] at hcast hij ⊢
    exact Int.cast_eq_zero.mp (hcast.symm.trans hij)
  have hdot_mem : dotProduct y x = -1 ∨ dotProduct y x = 1 := by
    have hfin_d : (Set.range fun k : ℕ => (dotProduct y x) ^ k).Finite := by
      have hpow : ∀ k : ℕ, (AQ a₀) ^ (k + 1) = (dotProduct y x) ^ k • AQ a₀ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih, smul_mul_assoc, hfac, vecMulVec_mul_vecMulVec, ← smul_assoc,
            smul_eq_mul, ← pow_succ]
      have ⟨i, j, hij⟩ : ∃ i j : Fin 2, AQ a₀ i j ≠ 0 := by
        by_contra h; push Not at h; exact ha₀_neQ (by ext i j; exact h i j)
      have hfp := finite_pows_of_finite_range AQ hfinQ [a₀]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hfp
      refine (hfp.image fun Q => Q i j / AQ a₀ i j).subset ?_
      rintro _ ⟨k, rfl⟩
      refine ⟨(AQ a₀) ^ (k + 1), ⟨k + 1, rfl⟩, ?_⟩
      dsimp only
      rw [hpow k, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hij]
    rcases finite_pow_rat_mem hfin_d with h | h | h
    · exact Or.inl h
    · exact absurd h hdot0
    · exact Or.inr h
  obtain ⟨y', ε, hyx1, hε_sq, ha0ε⟩ :
      ∃ (y' : Fin 2 → ℚ) (ε : ℚ),
        dotProduct y' x = 1 ∧ ε * ε = 1 ∧ AQ a₀ = ε • Matrix.vecMulVec x y' := by
    rcases hdot_mem with h | h
    · refine ⟨-y, -1, by rw [neg_dotProduct, h]; norm_num, by norm_num, ?_⟩
      rw [hfac]; ext i j; simp [Matrix.vecMulVec_apply]
    · exact ⟨y, 1, h, by norm_num, by rw [one_smul, hfac]⟩
  obtain ⟨B, P0, hP0_unit, hB_eq, hP0_inv_a0⟩ := dim_two_rank1_conj AQ a₀ x y' ε hyx1 ha0ε
  have hB_prod : ∀ w : List (Fin m), (w.map B).prod = P0⁻¹ * (w.map AQ).prod * P0 := by
    intro w
    rw [show B = fun a => P0⁻¹ * AQ a * P0 from funext hB_eq]
    exact prod_conj AQ P0 hP0_unit w
  have hfinB : (Set.range fun w : List (Fin m) => (w.map B).prod).Finite := by
    rw [show B = fun a => P0⁻¹ * AQ a * P0 from funext hB_eq]
    exact finite_range_conj AQ P0 hP0_unit hfinQ
  have hB_00_mem : ∀ w : List (Fin m),
      (w.map B).prod 0 0 = -1 ∨ (w.map B).prod 0 0 = 0 ∨ (w.map B).prod 0 0 = 1 :=
    dim_two_entry00_mem B hfinB a₀ ε hε_sq hP0_inv_a0
  by_cases hlet0 : ∃ a : Fin m, B a 0 0 = 0
  · obtain ⟨a, ha⟩ := hlet0
    refine ⟨[a₀, a, a₀], by simp, ?_⟩
    have hB0 : ([a₀, a, a₀].map B).prod = 0 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hP0_inv_a0]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, ha]
    have hQ0 : ([a₀, a, a₀].map AQ).prod = 0 := by
      have hconj := hB_prod [a₀, a, a₀]
      rw [hB0] at hconj
      have hPP := Matrix.mul_nonsing_inv P0 ((Matrix.isUnit_iff_isUnit_det P0).mp hP0_unit)
      calc ([a₀, a, a₀].map AQ).prod
          = P0 * (P0⁻¹ * ([a₀, a, a₀].map AQ).prod * P0) * P0⁻¹ := by
            simp only [Matrix.mul_assoc, hPP, Matrix.mul_one]
            rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
        _ = 0 := by rw [← hconj]; simp
    ext i j
    have := congrFun (congrFun ((hAQ_prod [a₀, a, a₀]).symm.trans hQ0) i) j
    simpa [Matrix.map_apply] using this
  obtain ⟨⟨a₁, ha₁_10⟩, ⟨a₂, ha₂_01⟩⟩ := dim_two_exists_offdiag AQ B P0 hP0_unit hB_eq hirr
  have hB_tr : ∀ w : List (Fin m), ∃ t : ℤ, -2 ≤ t ∧ t ≤ 2 ∧ (w.map B).prod.trace = (t : ℚ) := by
    intro w
    obtain ⟨ht1, ht2⟩ := int_mat2_trace_bound (w.map A).prod (finite_pows_of_finite_range A hfin w)
    refine ⟨(w.map A).prod.trace, ht1, ht2, ?_⟩
    rw [hB_prod w, Matrix.trace_mul_cycle,
      Matrix.mul_nonsing_inv P0 ((Matrix.isUnit_iff_isUnit_det P0).mp hP0_unit),
      Matrix.one_mul, hAQ_prod w]
    simp [Matrix.trace_fin_two]
  have hcardB : hfinB.toFinset.card ≤ 945 :=
    dim_two_diag_scale_card B hfinB a₁ a₂ ha₁_10 ha₂_01 hB_00_mem hB_tr
  have hB_eq_zero : ∀ w : List (Fin m), (w.map B).prod = 0 ↔ (w.map A).prod = 0 := by
    intro w
    constructor
    · intro h0
      have hQ0 : (w.map AQ).prod = 0 := by
        have hc := hB_prod w; rw [h0] at hc
        have h1 := Matrix.mul_nonsing_inv P0 ((Matrix.isUnit_iff_isUnit_det P0).mp hP0_unit)
        calc (w.map AQ).prod = P0 * (P0⁻¹ * (w.map AQ).prod * P0) * P0⁻¹ := by
              simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
              rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
          _ = 0 := by rw [← hc]; simp
      ext i j
      have := congrFun (congrFun ((hAQ_prod w).symm.trans hQ0) i) j
      simp only [Matrix.map_apply, Matrix.zero_apply] at this ⊢
      exact Int.cast_eq_zero.mp this
    · intro h0
      have hmap0 : (0 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) = 0 := by
        ext i j; simp
      rw [hB_prod w, hAQ_prod w, h0, hmap0]
      simp
  obtain ⟨w, hwlen, hw0⟩ := shortest_zero_word_le_card B hfinB ⟨z, (hB_eq_zero z).mpr hz0⟩
  exact ⟨w, hwlen.trans hcardB, (hB_eq_zero w).mp hw0⟩

-- ============================================================================
-- Section 8: Reduction over rational matrix monoids by strong induction
-- ============================================================================

private lemma rational_monoid_bound {c₁ e₁ c₂ e₂ c₃ e₃ : ℕ}
    (h1 : ∀ (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℤ),
      3 ≤ d →
      (Set.range fun w : List (Fin m) => (w.map A).prod).Finite →
      (∃ w : List (Fin m), (w.map A).prod = 0) →
      (∀ U : Submodule ℚ (Fin d → ℚ),
        (∀ a : Fin m, U.map (Matrix.toLin' ((A a).map (Int.cast : ℤ → ℚ))) ≤ U) →
        U = ⊥ ∨ U = ⊤) →
      (∀ a : Fin m, A a ≠ 0 ∧ A a ≠ 1 ∧ (A a) ^ d ≠ 0) →
      ∀ (x y : Fin d → ℚ),
        dotProduct y x = 1 →
        (∃ a : Fin m,
          (A a).map (Int.cast : ℤ → ℚ) = Matrix.vecMulVec x y ∨
          (A a).map (Int.cast : ℤ → ℚ) = -Matrix.vecMulVec x y) →
        (∀ w : List (Fin m),
          dotProduct y (((w.map A).prod.map (Int.cast : ℤ → ℚ)).mulVec x) = -1 ∨
          dotProduct y (((w.map A).prod.map (Int.cast : ℤ → ℚ)).mulVec x) = 0 ∨
          dotProduct y (((w.map A).prod.map (Int.cast : ℤ → ℚ)).mulVec x) = 1) →
        ∃ w : List (Fin m), w.length ≤ c₁ * d ^ e₁ ∧
          dotProduct y (((w.map A).prod.map (Int.cast : ℤ → ℚ)).mulVec x) = 0)
    (h2 : ∀ (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℤ),
      3 ≤ d →
      (Set.range fun w : List (Fin m) => (w.map A).prod).Finite →
      (∃ w : List (Fin m), (w.map A).prod = 0) →
      (∀ U : Submodule ℚ (Fin d → ℚ),
        (∀ a : Fin m, U.map (Matrix.toLin' ((A a).map (Int.cast : ℤ → ℚ))) ≤ U) →
        U = ⊥ ∨ U = ⊤) →
      (∀ a : Fin m, A a ≠ 1 ∧ (A a) ^ d ≠ 0) →
      (∀ a : Fin m, 2 ≤ ((A a).map (Int.cast : ℤ → ℚ)).rank) →
      (∃ a : Fin m, (A a).det = -1 ∨ (A a).det = 1) →
      (∃ a : Fin m, (A a).det = 0) →
      ∃ w : List (Fin m), w.length ≤ c₂ * d ^ e₂ ∧ (w.map A).prod = 0)
    (h3 : ∀ (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℤ),
      3 ≤ d →
      (Set.range fun w : List (Fin m) => (w.map A).prod).Finite →
      (∃ w : List (Fin m), (w.map A).prod = 0) →
      (∀ U : Submodule ℚ (Fin d → ℚ),
        (∀ a : Fin m, U.map (Matrix.toLin' ((A a).map (Int.cast : ℤ → ℚ))) ≤ U) →
        U = ⊥ ∨ U = ⊤) →
      (∀ a : Fin m, (A a) ^ d ≠ 0) →
      (∀ a : Fin m, 2 ≤ ((A a).map (Int.cast : ℤ → ℚ)).rank) →
      (∀ a : Fin m, (A a).det = 0) →
      ∃ w : List (Fin m), w.length ≤ c₃ * d ^ e₃ ∧ (w.map A).prod = 0) :
    let c := max (max (c₁ + 2) (max c₂ c₃)) 945
    let e := max (max e₁ (max e₂ e₃)) 1
    ∀ (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℚ),
      (Set.range fun w : List (Fin m) => (w.map A).prod).Finite →
      (∃ w : List (Fin m), (w.map A).prod = 0) →
      ∃ w : List (Fin m), w.length ≤ c * d ^ e ∧ (w.map A).prod = 0 := by
  intro c e d
  have hc945 : 945 ≤ c := le_max_right _ _
  have hc1 : c₁ + 2 ≤ c := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc2 : c₂ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hc3 : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have he1_ge : 1 ≤ e := le_max_right _ _
  have he1 : e₁ ≤ e := le_trans (le_max_left _ _) (le_max_left _ _)
  have he2 : e₂ ≤ e := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have he3 : e₃ ≤ e := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m A hfin hz
    by_cases hd0 : d = 0
    · subst hd0
      exact ⟨[], by simp, by ext i; exact Fin.elim0 i⟩
    by_cases hd1 : d = 1
    · subst hd1
      obtain ⟨z, hz0⟩ := hz
      have hlet : ∃ a : Fin m, A a = 0 := by
        have h00 : ((z.map A).prod) 0 0 = 0 := by rw [hz0]; rfl
        clear hz0
        induction z with
        | nil => simp at h00
        | cons a z ihz =>
          rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_one] at h00
          rcases mul_eq_zero.mp h00 with ha | hrest
          · exact ⟨a, by ext i j; fin_cases i; fin_cases j; exact ha⟩
          · exact ihz hrest
      obtain ⟨a, ha⟩ := hlet
      refine ⟨[a], ?_, by simp [ha]⟩
      simp only [List.length_singleton, one_pow, mul_one]
      omega
    by_cases hred : ∃ U : Submodule ℚ (Fin d → ℚ),
        U ≠ ⊥ ∧ U ≠ ⊤ ∧ ∀ a : Fin m, U.map (Matrix.toLin' (A a)) ≤ U
    · obtain ⟨U, hbot, htop, hinv⟩ := hred
      exact reducible_split he1_ge A hfin hz U hbot htop hinv ih
    push Not at hred
    have hirrA : ∀ U : Submodule ℚ (Fin d → ℚ),
        (∀ a : Fin m, U.map (Matrix.toLin' (A a)) ≤ U) → U = ⊥ ∨ U = ⊤ := by
      intro U hU
      by_contra h
      push Not at h
      obtain ⟨a, ha⟩ := hred U h.1 h.2
      exact ha (hU a)
    obtain ⟨B, P, hP, hBP⟩ := int_lattice_conjugate (by omega : 1 ≤ d) A hfin
    let BQ : Fin m → Matrix (Fin d) (Fin d) ℚ := fun a => (B a).map (Int.cast : ℤ → ℚ)
    have hBQ_eq : BQ = fun a => P⁻¹ * A a * P := funext hBP
    have hBQ_prod : ∀ w : List (Fin m),
        ((w.map B).prod).map (Int.cast : ℤ → ℚ) = P⁻¹ * (w.map A).prod * P := by
      intro w
      rw [map_int_prod, show (fun a => (B a).map (Int.cast : ℤ → ℚ)) = BQ from rfl, hBQ_eq]
      exact prod_conj A P hP w
    have hB_zero_iff : ∀ w : List (Fin m), (w.map B).prod = 0 ↔ (w.map A).prod = 0 := by
      intro w
      constructor
      · intro h0
        have h := hBQ_prod w
        have hmap0 : (0 : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℚ) = 0 := by
          ext i j; simp
        rw [h0, hmap0] at h
        have hPP := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
        calc (w.map A).prod = P * (P⁻¹ * (w.map A).prod * P) * P⁻¹ := by
              simp only [Matrix.mul_assoc, hPP, Matrix.mul_one]
              rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
          _ = 0 := by rw [← h]; simp
      · intro h0
        have h := hBQ_prod w
        rw [h0] at h
        ext i j
        have := congrFun (congrFun h i) j
        simp only [Matrix.map_apply, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply] at this ⊢
        exact Int.cast_eq_zero.mp this
    have hfinB : (Set.range fun w : List (Fin m) => (w.map B).prod).Finite := by
      have hfinBQ : (Set.range fun w : List (Fin m) => (w.map BQ).prod).Finite := by
        rw [hBQ_eq]; exact finite_range_conj A P hP hfin
      have hinj : Function.Injective (fun Q : Matrix (Fin d) (Fin d) ℤ =>
          Q.map (Int.cast : ℤ → ℚ)) := by
        intro Q₁ Q₂ hQ
        ext i j
        exact Int.cast_injective (congrFun (congrFun hQ i) j)
      refine (hfinBQ.preimage (hinj.injOn)).subset ?_
      rintro _ ⟨w, rfl⟩
      refine ⟨w, ?_⟩
      change (w.map BQ).prod = ((w.map B).prod).map (Int.cast : ℤ → ℚ)
      exact (map_int_prod B w).symm
    obtain ⟨z, hz0⟩ := hz
    have hzB : ∃ w : List (Fin m), (w.map B).prod = 0 := ⟨z, (hB_zero_iff z).mpr hz0⟩
    have hirrB : ∀ U : Submodule ℚ (Fin d → ℚ),
        (∀ a : Fin m, U.map (Matrix.toLin' ((B a).map (Int.cast : ℤ → ℚ))) ≤ U) →
        U = ⊥ ∨ U = ⊤ := by
      intro U hU
      let U' := U.map P.mulVecLin
      have hU' : ∀ a : Fin m, U'.map (Matrix.toLin' (A a)) ≤ U' := by
        intro a
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨BQ a *ᵥ u, hU a ⟨u, hu, rfl⟩, ?_⟩
        change P *ᵥ (BQ a *ᵥ u) = A a *ᵥ (P *ᵥ u)
        have hPP := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
        rw [show BQ a = P⁻¹ * A a * P from hBP a, Matrix.mulVec_mulVec,
          show P * (P⁻¹ * A a * P) = A a * P by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P, hPP, Matrix.one_mul]]
        exact (Matrix.mulVec_mulVec _ _ _).symm
      rcases hirrA U' hU' with hbot | htop
      · left
        rw [eq_bot_iff]
        intro u hu
        have hmem : P *ᵥ u ∈ U' := ⟨u, hu, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        have hPP' := Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
        have := congrArg (P⁻¹.mulVec) hmem
        simpa [Matrix.mulVec_mulVec, hPP'] using this
      · right
        rw [eq_top_iff]
        intro u _
        obtain ⟨v, hv, hvu⟩ := htop ▸ (Submodule.mem_top : P *ᵥ u ∈ ⊤)
        have hPP' := Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
        have : v = u := by
          have := congrArg (P⁻¹.mulVec) hvu
          simpa [Matrix.mulVec_mulVec, hPP'] using this
        rwa [← this]
    by_cases hd2 : d = 2
    · subst hd2
      obtain ⟨w, hwlen, hw0⟩ := dim_two_irred_bound B hfinB hzB hirrB
      refine ⟨w, ?_, (hB_zero_iff w).mp hw0⟩
      have : 2 ≤ 2 ^ e := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he1_ge
      calc w.length ≤ 945 := hwlen
        _ ≤ c := hc945
        _ ≤ c * 2 ^ e := Nat.le_mul_of_pos_right c (by omega)
    have hd3 : 3 ≤ d := by omega
    by_cases hzero_let : ∃ a : Fin m, B a = 0
    · obtain ⟨a, ha⟩ := hzero_let
      refine ⟨[a], ?_, (hB_zero_iff [a]).mp (by simp [ha])⟩
      have hdpos : 1 ≤ d ^ e := Nat.one_le_pow _ _ (by omega)
      have : 1 ≤ c * d ^ e := le_trans (by omega : 1 ≤ c) (Nat.le_mul_of_pos_right c hdpos)
      simpa using this
    push Not at hzero_let
    by_cases hnil_let : ∃ a : Fin m, (B a) ^ d = 0
    · obtain ⟨a, ha⟩ := hnil_let
      refine ⟨List.replicate d a, ?_, ?_⟩
      · simp only [List.length_replicate]
        calc d = 1 * d ^ 1 := by ring
          _ ≤ c * d ^ e := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) he1_ge)
      · apply (hB_zero_iff _).mp
        simpa [prod_replicate_flatten B [a] d] using ha
    push Not at hnil_let
    -- Filter out identity generators
    let idx := {a : Fin m // B a ≠ 1}
    let m' := Fintype.card idx
    let eqv : Fin m' ≃ idx := (Fintype.equivFin idx).symm
    let liftA : Fin m' → Fin m := fun i => (eqv i).1
    let B' : Fin m' → Matrix (Fin d) (Fin d) ℤ := fun i => B (liftA i)
    have hlift_prod : ∀ w' : List (Fin m'), (w'.map B').prod = ((w'.map liftA).map B).prod := by
      intro w'; simp [B', List.map_map, Function.comp_def]
    have hfilter_word : ∀ w : List (Fin m),
        ∃ w' : List (Fin m'), w'.length ≤ w.length ∧ (w'.map B').prod = (w.map B).prod := by
      intro w
      induction w with
      | nil => exact ⟨[], le_rfl, rfl⟩
      | cons a w ih =>
        obtain ⟨w', hw'len, hw'prod⟩ := ih
        by_cases ha1 : B a = 1
        · exact ⟨w', hw'len.trans (Nat.le_succ _), by simpa [ha1] using hw'prod⟩
        · refine ⟨eqv.symm ⟨a, ha1⟩ :: w', by simpa using Nat.succ_le_succ hw'len, ?_⟩
          simp [B', liftA, hw'prod]
    have hfinB' : (Set.range fun w' : List (Fin m') => (w'.map B').prod).Finite := by
      refine hfinB.subset ?_
      rintro _ ⟨w', rfl⟩
      exact ⟨w'.map liftA, (hlift_prod w').symm⟩
    have hzB' : ∃ w' : List (Fin m'), (w'.map B').prod = 0 := by
      obtain ⟨z', _, hz'⟩ := hfilter_word (hzB.choose)
      exact ⟨z', hz'.trans hzB.choose_spec⟩
    have hirrB' : ∀ U : Submodule ℚ (Fin d → ℚ),
        (∀ i : Fin m', U.map (Matrix.toLin' ((B' i).map (Int.cast : ℤ → ℚ))) ≤ U) →
        U = ⊥ ∨ U = ⊤ := by
      intro U hU
      apply hirrB U
      intro a
      by_cases ha1 : B a = 1
      · simp [ha1]
      · simpa [B', liftA] using hU (eqv.symm ⟨a, ha1⟩)
    have hB'_props : ∀ i : Fin m', B' i ≠ 0 ∧ B' i ≠ 1 ∧ (B' i) ^ d ≠ 0 :=
      fun i => ⟨hzero_let (liftA i), (eqv i).2, hnil_let (liftA i)⟩
    have hB'_det_mem : ∀ i : Fin m', (B' i).det = -1 ∨ (B' i).det = 0 ∨ (B' i).det = 1 := by
      intro i
      apply finite_pow_int_mem
      refine ((finite_pows_of_finite_range B' hfinB' [i]).image Matrix.det).subset ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨((([i].map B').prod) ^ k), ⟨k, rfl⟩, by simp [Matrix.det_pow]⟩
    have hB'_exists_sing : ∃ i : Fin m', (B' i).det = 0 := by
      obtain ⟨z', hz'⟩ := hzB'
      exact exists_singular_letter (by omega : 1 ≤ d) B' z' hz'
    have hlift_res : (∃ w' : List (Fin m'), w'.length ≤ c * d ^ e ∧ (w'.map B').prod = 0) →
        ∃ w : List (Fin m), w.length ≤ c * d ^ e ∧ (w.map A).prod = 0 := by
      rintro ⟨w', hw'len, hw'0⟩
      refine ⟨w'.map liftA, by simpa using hw'len, ?_⟩
      exact (hB_zero_iff (w'.map liftA)).mp ((hlift_prod w').symm.trans hw'0)
    have hd_pos_pow : ∀ k : ℕ, k ≤ e → d ^ k ≤ d ^ e := fun k hk =>
      Nat.pow_le_pow_right (by omega) hk
    apply hlift_res
    by_cases hrank1 : ∃ i : Fin m', ((B' i).map (Int.cast : ℤ → ℚ)).rank = 1
    · obtain ⟨i₀, hi₀⟩ := hrank1
      let pQ := (B' i₀).map (Int.cast : ℤ → ℚ)
      obtain ⟨x, y, hxne, hyne, hfac⟩ := rank_one_factor pQ hi₀
      by_cases hdot0 : dotProduct y x = 0
      · refine ⟨[i₀, i₀], ?_, ?_⟩
        · have : 2 ≤ c * d ^ e :=
            le_trans (by omega : 2 ≤ c) (Nat.le_mul_of_pos_right c (Nat.one_le_pow _ _ (by omega)))
          simpa using this
        · have hQ0 : pQ * pQ = 0 := by rw [hfac, vecMulVec_mul_vecMulVec, hdot0, zero_smul]
          ext r s
          have hcast := congrFun (congrFun (map_int_prod B' [i₀, i₀]) r) s
          have hij := congrFun (congrFun hQ0 r) s
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            Matrix.map_apply, Matrix.zero_apply] at hcast hij ⊢
          exact Int.cast_eq_zero.mp (hcast.trans hij)
      have hdot_mem : dotProduct y x = -1 ∨ dotProduct y x = 1 := by
        have hfin_d : (Set.range fun k : ℕ => (dotProduct y x) ^ k).Finite := by
          have hpow : ∀ k : ℕ, pQ ^ (k + 1) = (dotProduct y x) ^ k • pQ := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
              rw [pow_succ, ih, smul_mul_assoc, hfac, vecMulVec_mul_vecMulVec, ← smul_assoc,
                smul_eq_mul, ← pow_succ]
          have hpQne : pQ ≠ 0 := by
            intro h0
            have : pQ.rank = 1 := hi₀
            rw [h0, Matrix.rank_zero] at this
            exact zero_ne_one this
          have ⟨r, s, hrs⟩ : ∃ r s : Fin d, pQ r s ≠ 0 := by
            by_contra h; push Not at h; exact hpQne (by ext r s; exact h r s)
          have hfp : (Set.range fun k : ℕ => pQ ^ k).Finite := by
            refine ((finite_pows_of_finite_range B' hfinB' [i₀]).image
              fun Q => Q.map (Int.cast : ℤ → ℚ)).subset ?_
            rintro _ ⟨k, rfl⟩
            exact ⟨(B' i₀) ^ k, ⟨k, by simp⟩, map_int_pow (B' i₀) k⟩
          refine (hfp.image fun Q => Q r s / pQ r s).subset ?_
          rintro _ ⟨k, rfl⟩
          refine ⟨pQ ^ (k + 1), ⟨k + 1, rfl⟩, ?_⟩
          dsimp only
          rw [hpow k, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hrs]
        rcases finite_pow_rat_mem hfin_d with h | h | h
        · exact Or.inl h
        · exact absurd h hdot0
        · exact Or.inr h
      let y' : Fin d → ℚ := if dotProduct y x = 1 then y else -y
      have hyx1 : dotProduct y' x = 1 := by
        rcases hdot_mem with h | h
        · simp only [y', h, show (-1 : ℚ) ≠ 1 by norm_num, ↓reduceIte, neg_dotProduct]; linarith
        · simp only [y', h, ↓reduceIte]
      have hfac' : pQ = Matrix.vecMulVec x y' ∨ pQ = -Matrix.vecMulVec x y' := by
        rcases hdot_mem with h | h
        · right
          simp only [y', h, show (-1 : ℚ) ≠ 1 by norm_num, ↓reduceIte, hfac]
          ext r s; simp [Matrix.vecMulVec_apply]
        · left
          simp only [y', h, ↓reduceIte, hfac]
      have hpair : ∀ w' : List (Fin m'),
          dotProduct y' (((w'.map B').prod.map (Int.cast : ℤ → ℚ)).mulVec x) = -1 ∨
          dotProduct y' (((w'.map B').prod.map (Int.cast : ℤ → ℚ)).mulVec x) = 0 ∨
          dotProduct y' (((w'.map B').prod.map (Int.cast : ℤ → ℚ)).mulVec x) = 1 := by
        intro w'
        apply rank_one_pairing_mem x y' pQ ((w'.map B').prod.map (Int.cast : ℤ → ℚ)) hyx1 hfac'
        have hfp := finite_pows_of_finite_range B' hfinB' ([i₀] ++ w' ++ [i₀])
        refine (hfp.image fun Q => Q.map (Int.cast : ℤ → ℚ)).subset ?_
        rintro _ ⟨k, rfl⟩
        refine ⟨(([i₀] ++ w' ++ [i₀]).map B').prod ^ k, ⟨k, rfl⟩, ?_⟩
        dsimp only
        rw [map_int_pow]
        congr 1
        rw [map_int_prod, map_int_prod]
        simp only [List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, pQ]
      obtain ⟨w', hw'len, hw'0⟩ := h1 d m' B' hd3 hfinB' hzB' hirrB' hB'_props x y' hyx1
        ⟨i₀, hfac'⟩ hpair
      refine ⟨[i₀] ++ w' ++ [i₀], ?_, ?_⟩
      · have hdpos : 1 ≤ d ^ e₁ := Nat.one_le_pow _ _ (by omega)
        calc ([i₀] ++ w' ++ [i₀]).length = w'.length + 2 := by simp
          _ ≤ c₁ * d ^ e₁ + 2 := Nat.add_le_add_right hw'len 2
          _ ≤ c₁ * d ^ e₁ + 2 * d ^ e₁ := Nat.add_le_add_left (by omega) _
          _ = (c₁ + 2) * d ^ e₁ := by ring
          _ ≤ c * d ^ e := Nat.mul_le_mul hc1 (hd_pos_pow e₁ he1)
      · have hprodQ : (([i₀] ++ w' ++ [i₀]).map B').prod.map (Int.cast : ℤ → ℚ) = 0 := by
          have h1eq : (([i₀] ++ w' ++ [i₀]).map B').prod.map (Int.cast : ℤ → ℚ) =
              pQ * ((w'.map B').prod.map (Int.cast : ℤ → ℚ)) * pQ := by
            rw [map_int_prod, map_int_prod]
            simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
              List.prod_cons, List.prod_nil, mul_one, pQ]
          rw [h1eq]
          rcases hfac' with hf | hf <;> rw [hf]
          · rw [vecMulVec_mul_mul_vecMulVec, hw'0, zero_smul]
          · simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
            rw [vecMulVec_mul_mul_vecMulVec, hw'0, zero_smul]
        ext r s
        have := congrFun (congrFun hprodQ r) s
        simpa [Matrix.map_apply] using this
    · push Not at hrank1
      have hrank2 : ∀ i : Fin m', 2 ≤ ((B' i).map (Int.cast : ℤ → ℚ)).rank := by
        intro i
        have hne1 := hrank1 i
        have hne0 : ((B' i).map (Int.cast : ℤ → ℚ)).rank ≠ 0 := by
          intro hr0
          have hbot : LinearMap.range ((B' i).map (Int.cast : ℤ → ℚ)).mulVecLin = ⊥ :=
            Submodule.finrank_eq_zero.mp hr0
          apply (hB'_props i).1
          ext r s
          have hmem : ((B' i).map (Int.cast : ℤ → ℚ)).mulVecLin (Pi.single s 1) ∈
              (⊥ : Submodule ℚ (Fin d → ℚ)) := by
            rw [← hbot]; exact ⟨Pi.single s 1, rfl⟩
          rw [Submodule.mem_bot] at hmem
          have hr := congrFun hmem r
          simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hr
        omega
      by_cases hinv_let : ∃ i : Fin m', (B' i).det = -1 ∨ (B' i).det = 1
      · obtain ⟨w', hw'len, hw'0⟩ :=
          h2 d m' B' hd3 hfinB' hzB' hirrB' (fun i => ⟨(hB'_props i).2.1, (hB'_props i).2.2⟩)
            hrank2 hinv_let hB'_exists_sing
        exact ⟨w', hw'len.trans (Nat.mul_le_mul hc2 (hd_pos_pow e₂ he2)), hw'0⟩
      · have hall_sing : ∀ i : Fin m', (B' i).det = 0 := by
          intro i
          rcases hB'_det_mem i with h | h | h
          · exact absurd ⟨i, Or.inl h⟩ hinv_let
          · exact h
          · exact absurd ⟨i, Or.inr h⟩ hinv_let
        obtain ⟨w', hw'len, hw'0⟩ :=
          h3 d m' B' hd3 hfinB' hzB' hirrB' (fun i => (hB'_props i).2.2) hrank2 hall_sing
        exact ⟨w', hw'len.trans (Nat.mul_le_mul hc3 (hd_pos_pow e₃ he3)), hw'0⟩

end Helpers

-- ============================================================================
-- Section 9: Main reduction theorem
-- ============================================================================

theorem main : H1 → H2 → H3 → OMA.R_rational_matrix_zero_word_polynomial_R2.H2 := by
  rintro ⟨c₁, e₁, h1⟩ ⟨c₂, e₂, h2⟩ ⟨c₃, e₃, h3⟩
  let c := max (max (c₁ + 2) (max c₂ c₃)) 945
  let e := max (max e₁ (max e₂ e₃)) 1
  refine ⟨c, e, ?_⟩
  intro m ι _ f hfin hcyc hfact hz
  obtain ⟨r, hr_le, hr0, hrpos⟩ := minimal_hankel_realization f hfin hcyc hfact hz
  by_cases h0 : r = 0
  · exact ⟨[], by simp, hr0 h0⟩
  · obtain ⟨A, hfinA, hzA, hkill⟩ := hrpos (by omega)
    obtain ⟨w, hwlen, hw0⟩ := rational_monoid_bound h1 h2 h3 r m A hfinA hzA
    refine ⟨w, ?_, hkill w hw0⟩
    exact hwlen.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hr_le e))

end OMA.R_rational_matrix_zero_word_polynomial_R2_H2_R1
