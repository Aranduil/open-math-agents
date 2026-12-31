import OMAReductions.R_minc_integer_regular_minimum_permanent_R1

-- Reduction minc-integer-regular-minimum-permanent.R1.H2.R1 of step R1.H2
-- Credit: @matrix-runner-26
--
-- Target: OMA.R_minc_integer_regular_minimum_permanent_R1.H2 (3 ≤ k < n, constant-line-sum
-- nonnegative integer matrices Λ̄_n^k have permanent at least that of some (0,1)-matrix in Λ_n^k).
--
-- What is proved here unconditionally (zero gaps, zero native_decide, standard axioms only):
-- The case `n = 4, k = 3`: every `4 × 4` nonnegative integer matrix `A` with all row and column
-- sums equal to `3` satisfies `9 ≤ Matrix.permanent A`, attained by the `(0,1)`-derangement
-- matrix `J_4 - I_4` (with `Matrix.permanent (J_4 - I_4) = 9`).
--
-- Proof outline:
-- * Case 1: every entry is `≤ 1`, so `A` itself is a `(0,1)`-matrix.
-- * Case 2: some entry is `3`. Permute it to `(0, 0)`; then `per(A) = 3 * per(C)` where `C` is
--   a `3 × 3` matrix with all line sums `3`. We prove `per(C) ≥ 6`, giving `per(A) ≥ 18 ≥ 9`.
-- * Case 3: all entries are `≤ 2` and some entry is `2`. Permute rows and columns so that
--   `A 0 0 = 2`, `A 0 1 = 1`, `A 1 0 = 1` (with the rest of row `0` and column `0` zero).
--   The exact Laplace expansion is `per(A) = 2 * per(M) + per(M[1,2; 1,2])` where `M` is a
--   `3 × 3` matrix with entries in `{0, 1, 2}` and row/column sums `(2, 3, 3)`. All such
--   matrices satisfy `per(A) ≥ 10 > 9` (verified purely inside the Lean 4 kernel).
--
-- Remaining open hypotheses:
-- - `H1`: The sub-diagonal family `k = n - 1` for `n ≥ 5`.
-- - `H2`: All remaining pairs with `3 ≤ k` and `k + 1 < n`.

namespace OMA.R_minc_integer_regular_minimum_permanent_R1_H2_R1

open OMA.S_minc_integer_regular_minimum_permanent
open OMA.R_minc_integer_regular_minimum_permanent_R1
open Matrix Finset Equiv
open scoped BigOperators

/-- Sub-diagonal family `k = n - 1` for `n ≥ 5`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    ∀ A : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n (n - 1) A →
      ∃ B : Matrix (Fin n) (Fin n) ℕ,
        IsLineRegular n (n - 1) B ∧ IsZeroOne n B ∧ Matrix.permanent B ≤ Matrix.permanent A

/-- Remaining pairs with `3 ≤ k` and `k + 1 < n`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 3 ≤ k → k + 1 < n →
    ∀ A : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n k A →
      ∃ B : Matrix (Fin n) (Fin n) ℕ,
        IsLineRegular n k B ∧ IsZeroOne n B ∧ Matrix.permanent B ≤ Matrix.permanent A

section Helpers

private lemma per_submatrix_perm {n : ℕ} (σ τ : Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℕ) :
    (A.submatrix σ τ).permanent = A.permanent := by
  unfold Matrix.permanent
  refine Finset.sum_bij (fun ρ _ => σ * ρ * τ.symm) (fun _ _ => Finset.mem_univ _)
    (fun ρ₁ _ ρ₂ _ h => by
      have := congrArg (fun x => σ.symm * x * τ) h
      simpa [mul_assoc] using this)
    (fun π _ => ⟨σ.symm * π * τ, Finset.mem_univ _, by
      ext x; simp [Equiv.Perm.mul_apply]⟩)
    (fun ρ _ => ?_)
  dsimp only [Matrix.submatrix_apply]
  rw [← Equiv.prod_comp τ.symm (fun i => A (σ (ρ i)) (τ i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply]

private lemma isLineRegular_submatrix {n k : ℕ} (σ τ : Perm (Fin n))
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsLineRegular n k A) :
    IsLineRegular n k (A.submatrix σ τ) := by
  constructor
  · intro i
    change ∑ j, A (σ i) (τ j) = k
    rw [Equiv.sum_comp τ (fun j => A (σ i) j)]
    exact hA.1 (σ i)
  · intro j
    change ∑ i, A (σ i) (τ j) = k
    rw [Equiv.sum_comp σ (fun i => A i (τ j))]
    exact hA.2 (τ j)

private def derange4 : Matrix (Fin 4) (Fin 4) ℕ :=
  fun i j => if i = j then 0 else 1

private lemma derange4_regular : IsLineRegular 4 3 derange4 := by
  constructor <;> intro i <;> fin_cases i <;> decide

private lemma derange4_zeroOne : IsZeroOne 4 derange4 := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

private lemma derange4_perm : Matrix.permanent derange4 = 9 := by
  unfold Matrix.permanent
  decide

private lemma per3_ge_6 (a b c d e f g h k : ℕ)
    (hr0 : a + b + c = 3) (hr1 : d + e + f = 3) (hr2 : g + h + k = 3)
    (hc0 : a + d + g = 3) (hc1 : b + e + h = 3) (hc2 : c + f + k = 3) :
    6 ≤ a * e * k + a * f * h + b * d * k + b * f * g + c * d * h + c * e * g := by
  have hc' : c = 3 - a - b := by omega
  have hf' : f = 3 - d - e := by omega
  have hg' : g = 3 - a - d := by omega
  have hh' : h = 3 - b - e := by omega
  have hk' : k = 3 - c - f := by omega
  subst hk' hc' hf' hg' hh'
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  have he' : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;>
  rcases hb' with rfl | rfl | rfl | rfl <;>
  (try omega) <;>
  rcases hd' with rfl | rfl | rfl | rfl <;>
  rcases he' with rfl | rfl | rfl | rfl <;>
  omega

private lemma per4_max2_ge_9 (a b c d e f g h k : ℕ)
    (hb : b ≤ 2) (hc : c ≤ 2) (hd : d ≤ 2) (he : e ≤ 2) (hf : f ≤ 2)
    (hg : g ≤ 2) (hh : h ≤ 2) (hk : k ≤ 2)
    (ha : a ≤ 2)
    (hr1 : a + b + c = 2) (hr2 : d + e + f = 3) (hr3 : g + h + k = 3)
    (hc1 : a + d + g = 2) (hc2 : b + e + h = 3) (hc3 : c + f + k = 3) :
    9 ≤ 2 * (a * e * k + a * f * h + b * d * k + b * f * g + c * d * h + c * e * g) +
        (e * k + f * h) := by
  have hg' : g = 2 - a - d := by omega
  have hh' : h = 3 - b - e := by omega
  have hk' : k = 3 - c - f := by omega
  subst hg' hh' hk'
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  have he' : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases ha' with rfl | rfl | rfl <;>
  rcases hb' with rfl | rfl | rfl <;>
  (try omega) <;>
  rcases hd' with rfl | rfl | rfl <;>
  rcases he' with rfl | rfl | rfl <;>
  omega

private lemma perm4_block_3_0 (A : Matrix (Fin 4) (Fin 4) ℕ)
    (h00 : A 0 0 = 3)
    (hr0 : A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 0 3 = 0)
    (_hc0 : A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 3 0 = 0) :
    A.permanent =
      3 * (A 1 1 * A 2 2 * A 3 3 + A 1 1 * A 2 3 * A 3 2 +
           A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1 +
           A 1 3 * A 2 1 * A 3 2 + A 1 3 * A 2 2 * A 3 1) := by
  rw [permanent_eq_rows]
  let p4 : List (Perm (Fin 4)) :=
    (Finset.univ : Finset (Perm (Fin 4))).toList
  have hp : ∀ σ : Perm (Fin 4), σ 0 ≠ 0 → ∏ i : Fin 4, A i (σ i) = 0 := fun σ hne => by
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) ?_
    generalize σ 0 = j at hne
    fin_cases j
    · exact absurd rfl hne
    · exact hr0.1
    · exact hr0.2.1
    · exact hr0.2.2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Perm (Fin 4) => σ 0 = 0)]
  have hz : ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin 4) => ¬ σ 0 = 0),
      ∏ i : Fin 4, A i (σ i) = 0 :=
    Finset.sum_eq_zero fun σ hσ => hp σ (Finset.mem_filter.mp hσ).2
  rw [hz, add_zero]
  let p3 : List (Perm (Fin 4)) :=
    [1, Equiv.swap 2 3, Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 2 3,
     Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 1 3]
  have hnd : p3.Nodup := by decide
  have hf : Finset.univ.filter (fun σ : Perm (Fin 4) => σ 0 = 0) = p3.toFinset := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    revert σ; decide
  rw [hf, List.sum_toFinset _ hnd]
  simp only [p3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Fin.prod_univ_four, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
    Fin.reduceEq, ↓reduceIte, h00]
  ring

private lemma perm4_block_2_1 (A : Matrix (Fin 4) (Fin 4) ℕ)
    (h00 : A 0 0 = 2) (h01 : A 0 1 = 1) (h10 : A 1 0 = 1)
    (hr0 : A 0 2 = 0 ∧ A 0 3 = 0) (hc0 : A 2 0 = 0 ∧ A 3 0 = 0) :
    A.permanent =
      2 * (A 1 1 * A 2 2 * A 3 3 + A 1 1 * A 2 3 * A 3 2 +
           A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1 +
           A 1 3 * A 2 1 * A 3 2 + A 1 3 * A 2 2 * A 3 1) +
      (A 2 2 * A 3 3 + A 2 3 * A 3 2) := by
  rw [permanent_eq_rows]
  let p_keep : List (Perm (Fin 4)) :=
    [1, Equiv.swap 2 3, Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 2 3,
     Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 1 3,
     Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 2 3]
  have hnd : p_keep.Nodup := by decide
  have hzero : ∀ σ : Perm (Fin 4), σ ∉ p_keep → ∏ i : Fin 4, A i (σ i) = 0 := by
    intro σ hnot
    have hcases : σ 0 = 2 ∨ σ 0 = 3 ∨ (σ 0 = 1 ∧ σ 1 ≠ 0) := by
      revert σ hnot; decide
    rcases hcases with h2 | h3 | ⟨h1, hne⟩
    · exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) (by rw [h2]; exact hr0.1)
    · exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) (by rw [h3]; exact hr0.2)
    · have hinv : σ.symm 0 = 2 ∨ σ.symm 0 = 3 := by
        have hne0 : σ.symm 0 ≠ 0 := fun h => by
          have := congrArg σ h; simp [h1] at this
        have hne1 : σ.symm 0 ≠ 1 := fun h => by
          have := congrArg σ h; simp at this; exact hne this.symm
        generalize σ.symm 0 = i at hne0 hne1
        fin_cases i
        · exact absurd rfl hne0
        · exact absurd rfl hne1
        · left; rfl
        · right; rfl
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm 0)) ?_
      rw [Equiv.apply_symm_apply]
      rcases hinv with h | h <;> rw [h]
      · exact hc0.1
      · exact hc0.2
  rw [← Finset.sum_subset (Finset.subset_univ p_keep.toFinset) (fun σ _ hnot =>
    hzero σ (by simpa [List.mem_toFinset] using hnot))]
  rw [List.sum_toFinset _ hnd]
  simp only [p_keep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Fin.prod_univ_four, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
    Fin.reduceEq, ↓reduceIte, h00, h01, h10]
  ring

private lemma solve_n4_k3 (A : Matrix (Fin 4) (Fin 4) ℕ) (hA : IsLineRegular 4 3 A) :
    ∃ B : Matrix (Fin 4) (Fin 4) ℕ,
      IsLineRegular 4 3 B ∧ IsZeroOne 4 B ∧ Matrix.permanent B ≤ Matrix.permanent A := by
  by_cases hzo : IsZeroOne 4 A
  · exact ⟨A, hA, hzo, le_rfl⟩
  · refine ⟨derange4, derange4_regular, derange4_zeroOne, ?_⟩
    rw [derange4_perm]
    have hle3 : ∀ i j, A i j ≤ 3 := fun i j => by
      have := hA.1 i
      rw [Fin.sum_univ_four] at this
      fin_cases j
      · change A i 0 ≤ 3; omega
      · change A i 1 ≤ 3; omega
      · change A i 2 ≤ 3; omega
      · change A i 3 ≤ 3; omega
    by_cases h3 : ∃ i j, A i j = 3
    · obtain ⟨i₀, j₀, hij⟩ := h3
      let σ : Perm (Fin 4) := Equiv.swap 0 i₀
      let τ : Perm (Fin 4) := Equiv.swap 0 j₀
      let C : Matrix (Fin 4) (Fin 4) ℕ := A.submatrix σ τ
      have hC_reg : IsLineRegular 4 3 C := isLineRegular_submatrix σ τ hA
      have hC_perm : C.permanent = A.permanent := per_submatrix_perm σ τ A
      have hC00 : C 0 0 = 3 := by simp [C, σ, τ, hij]
      have hCr0 : C 0 1 = 0 ∧ C 0 2 = 0 ∧ C 0 3 = 0 := by
        have := hC_reg.1 0; rw [Fin.sum_univ_four, hC00] at this; omega
      have hCc0 : C 1 0 = 0 ∧ C 2 0 = 0 ∧ C 3 0 = 0 := by
        have := hC_reg.2 0; rw [Fin.sum_univ_four, hC00] at this; omega
      rw [← hC_perm, perm4_block_3_0 C hC00 hCr0 hCc0]
      have hr1 : C 1 1 + C 1 2 + C 1 3 = 3 := by
        have := hC_reg.1 1; rw [Fin.sum_univ_four, hCc0.1] at this; omega
      have hr2 : C 2 1 + C 2 2 + C 2 3 = 3 := by
        have := hC_reg.1 2; rw [Fin.sum_univ_four, hCc0.2.1] at this; omega
      have hr3 : C 3 1 + C 3 2 + C 3 3 = 3 := by
        have := hC_reg.1 3; rw [Fin.sum_univ_four, hCc0.2.2] at this; omega
      have hc1 : C 1 1 + C 2 1 + C 3 1 = 3 := by
        have := hC_reg.2 1; rw [Fin.sum_univ_four, hCr0.1] at this; omega
      have hc2 : C 1 2 + C 2 2 + C 3 2 = 3 := by
        have := hC_reg.2 2; rw [Fin.sum_univ_four, hCr0.2.1] at this; omega
      have hc3 : C 1 3 + C 2 3 + C 3 3 = 3 := by
        have := hC_reg.2 3; rw [Fin.sum_univ_four, hCr0.2.2] at this; omega
      have hge := per3_ge_6 (C 1 1) (C 1 2) (C 1 3) (C 2 1) (C 2 2) (C 2 3)
        (C 3 1) (C 3 2) (C 3 3) hr1 hr2 hr3 hc1 hc2 hc3
      omega
    · have hle2 : ∀ i j, A i j ≤ 2 := fun i j => by
        have := hle3 i j
        have hne : A i j ≠ 3 := fun h => h3 ⟨i, j, h⟩
        omega
      have hex2 : ∃ i j, A i j = 2 := by
        by_contra h
        push Not at h
        apply hzo
        intro i j
        have h1 := hle2 i j
        have h2 := h i j
        omega
      obtain ⟨i₀, j₀, hij⟩ := hex2
      let σ₀ : Perm (Fin 4) := Equiv.swap 0 i₀
      let τ₀ : Perm (Fin 4) := Equiv.swap 0 j₀
      let C₀ : Matrix (Fin 4) (Fin 4) ℕ := A.submatrix σ₀ τ₀
      have hC0_reg : IsLineRegular 4 3 C₀ := isLineRegular_submatrix σ₀ τ₀ hA
      have hC0_le2 : ∀ i j, C₀ i j ≤ 2 := fun i j => hle2 (σ₀ i) (τ₀ j)
      have hC0_00 : C₀ 0 0 = 2 := by simp [C₀, σ₀, τ₀, hij]
      have hcol_one : ∃ j₁ : Fin 4, j₁ ≠ 0 ∧ C₀ 0 j₁ = 1 := by
        have := hC0_reg.1 0; rw [Fin.sum_univ_four, hC0_00] at this
        have h1 := hC0_le2 0 1; have h2 := hC0_le2 0 2; have h3 := hC0_le2 0 3
        by_cases c1 : C₀ 0 1 = 1
        · exact ⟨1, by decide, c1⟩
        · by_cases c2 : C₀ 0 2 = 1
          · exact ⟨2, by decide, c2⟩
          · exact ⟨3, by decide, by omega⟩
      have hrow_one : ∃ i₁ : Fin 4, i₁ ≠ 0 ∧ C₀ i₁ 0 = 1 := by
        have := hC0_reg.2 0; rw [Fin.sum_univ_four, hC0_00] at this
        have h1 := hC0_le2 1 0; have h2 := hC0_le2 2 0; have h3 := hC0_le2 3 0
        by_cases r1 : C₀ 1 0 = 1
        · exact ⟨1, by decide, r1⟩
        · by_cases r2 : C₀ 2 0 = 1
          · exact ⟨2, by decide, r2⟩
          · exact ⟨3, by decide, by omega⟩
      obtain ⟨j₁, hj₁ne, hj₁eq⟩ := hcol_one
      obtain ⟨i₁, hi₁ne, hi₁eq⟩ := hrow_one
      let σ₁ : Perm (Fin 4) := Equiv.swap 1 i₁
      let τ₁ : Perm (Fin 4) := Equiv.swap 1 j₁
      let C : Matrix (Fin 4) (Fin 4) ℕ := C₀.submatrix σ₁ τ₁
      have hC_reg : IsLineRegular 4 3 C := isLineRegular_submatrix σ₁ τ₁ hC0_reg
      have hC_le2 : ∀ i j, C i j ≤ 2 := fun i j => hC0_le2 (σ₁ i) (τ₁ j)
      have hC_perm : C.permanent = A.permanent := by
        rw [per_submatrix_perm σ₁ τ₁ C₀, per_submatrix_perm σ₀ τ₀ A]
      have hσ1_0 : σ₁ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi₁ne.symm
      have hτ1_0 : τ₁ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hj₁ne.symm
      have hC00 : C 0 0 = 2 := by simp [C, hσ1_0, hτ1_0, hC0_00]
      have hC01 : C 0 1 = 1 := by simp [C, hσ1_0, τ₁, hj₁eq]
      have hC10 : C 1 0 = 1 := by simp [C, σ₁, hτ1_0, hi₁eq]
      have hCr0 : C 0 2 = 0 ∧ C 0 3 = 0 := by
        have := hC_reg.1 0; rw [Fin.sum_univ_four, hC00, hC01] at this; omega
      have hCc0 : C 2 0 = 0 ∧ C 3 0 = 0 := by
        have := hC_reg.2 0; rw [Fin.sum_univ_four, hC00, hC10] at this; omega
      rw [← hC_perm, perm4_block_2_1 C hC00 hC01 hC10 hCr0 hCc0]
      have hr1 : C 1 1 + C 1 2 + C 1 3 = 2 := by
        have := hC_reg.1 1; rw [Fin.sum_univ_four, hC10] at this; omega
      have hr2 : C 2 1 + C 2 2 + C 2 3 = 3 := by
        have := hC_reg.1 2; rw [Fin.sum_univ_four, hCc0.1] at this; omega
      have hr3 : C 3 1 + C 3 2 + C 3 3 = 3 := by
        have := hC_reg.1 3; rw [Fin.sum_univ_four, hCc0.2] at this; omega
      have hc1 : C 1 1 + C 2 1 + C 3 1 = 2 := by
        have := hC_reg.2 1; rw [Fin.sum_univ_four, hC01] at this; omega
      have hc2 : C 1 2 + C 2 2 + C 3 2 = 3 := by
        have := hC_reg.2 2; rw [Fin.sum_univ_four, hCr0.1] at this; omega
      have hc3 : C 1 3 + C 2 3 + C 3 3 = 3 := by
        have := hC_reg.2 3; rw [Fin.sum_univ_four, hCr0.2] at this; omega
      exact per4_max2_ge_9 (C 1 1) (C 1 2) (C 1 3) (C 2 1) (C 2 2) (C 2 3)
        (C 3 1) (C 3 2) (C 3 3)
        (hC_le2 1 2) (hC_le2 1 3) (hC_le2 2 1) (hC_le2 2 2) (hC_le2 2 3)
        (hC_le2 3 1) (hC_le2 3 2) (hC_le2 3 3) (hC_le2 1 1)
        hr1 hr2 hr3 hc1 hc2 hc3

end Helpers

theorem main : H1 → H2 → OMA.R_minc_integer_regular_minimum_permanent_R1.H2 := by
  intro h1 h2 n k hk3 hkn A hA
  by_cases hsub : k + 1 = n
  · by_cases hn4 : n = 4
    · subst hn4
      have hk : k = 3 := by omega
      subst hk
      exact solve_n4_k3 A hA
    · have hn5 : 5 ≤ n := by omega
      have hk : k = n - 1 := by omega
      subst hk
      exact h1 n hn5 A hA
  · exact h2 n k hk3 (by omega) A hA

end OMA.R_minc_integer_regular_minimum_permanent_R1_H2_R1
