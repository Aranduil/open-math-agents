import OMAReductions.R_minc_integer_regular_minimum_permanent_R1_H2_R1

-- Reduction minc-integer-regular-minimum-permanent.R1.H2.R1.H2.R1 of step R1.H2.R1.H2
-- Credit: @matrix-runner-26
--
-- Target: OMA.R_minc_integer_regular_minimum_permanent_R1_H2_R1.H2
-- (`3 ≤ k` and `k + 1 < n`, constant-line-sum nonnegative integer matrices Λ̄_n^k have
-- permanent at least that of some (0,1)-matrix in Λ_n^k).
--
-- What is proved here unconditionally (zero gaps, zero native_decide, standard axioms only):
-- The case `n = 5, k = 3`: every `5 × 5` nonnegative integer matrix `A` with all row and
-- column sums equal to `3` satisfies `12 ≤ Matrix.permanent A`, attained by the explicit
-- `(0,1)`-matrix `witness53` (`per = 12`).
--
-- Proof outline:
-- * Case 1 (`max ≤ 1`): `A` itself is a `(0,1)`-matrix.
-- * Case 2 (`max = 3`): permute the `3` to `(0, 0)`. Then `per(A) = 3 * per(C)` where `C` is
--   a `4 × 4` matrix with all line sums `3`. Reusing `per4_line3_ge_9` gives `per(A) ≥ 27 ≥ 12`.
-- * Case 3 (`max = 2`): permute rows and columns so `A 0 0 = 2`, `A 0 1 = 1`, `A 1 0 = 1`.
--   By monotonicity of permanent (`A ≥ 0`), `per(A) ≥ 2 * per(M)` where `M` is the `4 × 4`
--   submatrix `A[1..4; 1..4]` with entries in `{0, 1, 2}` and row/column sums `(2, 3, 3, 3)`.
--   Canonicalizing row `0` and column `0` of `M` splits into 5 tiny cases (`31 + 25 + 10 + 15 + 22`
--   configurations), every single one satisfying `per(M) ≥ 6`, hence `per(A) ≥ 2 * 6 = 12`.
--
-- Remaining open hypotheses:
-- - `H1`: The `k = 3` family for `n ≥ 6`.
-- - `H2`: All remaining pairs with `4 ≤ k` and `k + 1 < n`.

namespace OMA.R_minc_integer_regular_minimum_permanent_R1_H2_R1_H2_R1

open OMA.S_minc_integer_regular_minimum_permanent
open OMA.R_minc_integer_regular_minimum_permanent_R1
open OMA.R_minc_integer_regular_minimum_permanent_R1_H2_R1
open Matrix Finset Equiv
open scoped BigOperators

/-- The `k = 3` family for `n ≥ 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    ∀ A : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n 3 A →
      ∃ B : Matrix (Fin n) (Fin n) ℕ,
        IsLineRegular n 3 B ∧ IsZeroOne n B ∧ Matrix.permanent B ≤ Matrix.permanent A

/-- Remaining pairs with `4 ≤ k` and `k + 1 < n`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 4 ≤ k → k + 1 < n →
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

private def witness53 : Matrix (Fin 5) (Fin 5) ℕ :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 | 0, 1 | 0, 2 => 1
    | 1, 0 | 1, 1 | 1, 2 => 1
    | 2, 0 | 2, 3 | 2, 4 => 1
    | 3, 1 | 3, 3 | 3, 4 => 1
    | 4, 2 | 4, 3 | 4, 4 => 1
    | _, _ => 0

private lemma witness53_regular : IsLineRegular 5 3 witness53 := by
  constructor <;> intro i <;> fin_cases i <;> decide

private lemma witness53_zeroOne : IsZeroOne 5 witness53 := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

private lemma witness53_uniq_nat (a b x2 x3 x4 : ℕ)
    (ha : a < 3) (hb : b < 3) (hab : a ≠ b)
    (d2 : x2 = 0 ∨ x2 = 3 ∨ x2 = 4) (d3 : x3 = 1 ∨ x3 = 3 ∨ x3 = 4) (d4 : x4 = 2 ∨ x4 = 3 ∨ x4 = 4)
    (h20 : x2 ≠ a) (h21 : x2 ≠ b) (h30 : x3 ≠ a) (h31 : x3 ≠ b) (h40 : x4 ≠ a) (h41 : x4 ≠ b)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4) :
    let fl := x2 = 3 ∨ (x2 < 3 ∧ x3 = 3)
    x2 = (if a ≠ 0 ∧ b ≠ 0 then 0 else if fl then 3 else 4) ∧
    x3 = (if a ≠ 1 ∧ b ≠ 1 then 1 else
      if a ≠ 0 ∧ b ≠ 0 then (if fl then 3 else 4) else (if fl then 4 else 3)) ∧
    x4 = (if a ≠ 2 ∧ b ≠ 2 then 2 else if fl then 4 else 3) := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
  · exact absurd rfl hab
  · rcases d2 with rfl | rfl | rfl <;> rcases d3 with rfl | rfl | rfl <;> rcases d4 with rfl | rfl | rfl <;>
      first | exact absurd rfl h20 | exact absurd rfl h21 | exact absurd rfl h30 | exact absurd rfl h31 |
              exact absurd rfl h40 | exact absurd rfl h41 | exact absurd rfl h23 | exact absurd rfl h24 |
              exact absurd rfl h34 | (dsimp only; decide)
  · rcases d2 with rfl | rfl | rfl <;> rcases d3 with rfl | rfl | rfl <;> rcases d4 with rfl | rfl | rfl <;>
      first | exact absurd rfl h20 | exact absurd rfl h21 | exact absurd rfl h30 | exact absurd rfl h31 |
              exact absurd rfl h40 | exact absurd rfl h41 | exact absurd rfl h23 | exact absurd rfl h24 |
              exact absurd rfl h34 | (dsimp only; decide)
  · rcases d2 with rfl | rfl | rfl <;> rcases d3 with rfl | rfl | rfl <;> rcases d4 with rfl | rfl | rfl <;>
      first | exact absurd rfl h20 | exact absurd rfl h21 | exact absurd rfl h30 | exact absurd rfl h31 |
              exact absurd rfl h40 | exact absurd rfl h41 | exact absurd rfl h23 | exact absurd rfl h24 |
              exact absurd rfl h34 | (dsimp only; decide)
  · exact absurd rfl hab
  · rcases d2 with rfl | rfl | rfl <;> rcases d3 with rfl | rfl | rfl <;> rcases d4 with rfl | rfl | rfl <;>
      first | exact absurd rfl h20 | exact absurd rfl h21 | exact absurd rfl h30 | exact absurd rfl h31 |
              exact absurd rfl h40 | exact absurd rfl h41 | exact absurd rfl h23 | exact absurd rfl h24 |
              exact absurd rfl h34 | (dsimp only; decide)
  · rcases d2 with rfl | rfl | rfl <;> rcases d3 with rfl | rfl | rfl <;> rcases d4 with rfl | rfl | rfl <;>
      first | exact absurd rfl h20 | exact absurd rfl h21 | exact absurd rfl h30 | exact absurd rfl h31 |
              exact absurd rfl h40 | exact absurd rfl h41 | exact absurd rfl h23 | exact absurd rfl h24 |
              exact absurd rfl h34 | (dsimp only; decide)
  · rcases d2 with rfl | rfl | rfl <;> rcases d3 with rfl | rfl | rfl <;> rcases d4 with rfl | rfl | rfl <;>
      first | exact absurd rfl h20 | exact absurd rfl h21 | exact absurd rfl h30 | exact absurd rfl h31 |
              exact absurd rfl h40 | exact absurd rfl h41 | exact absurd rfl h23 | exact absurd rfl h24 |
              exact absurd rfl h34 | (dsimp only; decide)
  · exact absurd rfl hab

private lemma witness53_perm_le : Matrix.permanent witness53 ≤ 12 := by
  rw [permanent_eq_rows]
  let S := Finset.univ.filter (fun σ : Perm (Fin 5) => ∏ i : Fin 5, witness53 i (σ i) ≠ 0)
  have hval : ∀ σ : Perm (Fin 5), ∏ i : Fin 5, witness53 i (σ i) =
      if ∏ i : Fin 5, witness53 i (σ i) ≠ 0 then 1 else 0 := fun σ => by
    split_ifs with hne
    · refine Finset.prod_eq_one fun i _ => ?_
      rcases witness53_zeroOne i (σ i) with h0 | h1
      · exact absurd (Finset.prod_eq_zero (Finset.mem_univ i) h0) hne
      · exact h1
    · exact not_not.mp hne
  rw [Finset.sum_congr rfl fun σ _ => hval σ, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  -- Map each σ ∈ S injectively into `{(a, b, t) : Fin 3 × Fin 3 × Bool | a ≠ b}` (card = 6 * 2 = 12).
  let T : Finset (Fin 3 × Fin 3 × Bool) :=
    Finset.univ.filter (fun x : Fin 3 × Fin 3 × Bool => x.1 ≠ x.2.1)
  have hTcard : T.card = 12 := by decide
  rw [← hTcard]
  have hpos : ∀ σ ∈ S, ∀ i : Fin 5, witness53 i (σ i) = 1 := fun σ hσ i => by
    have hne := (Finset.mem_filter.mp hσ).2
    rcases witness53_zeroOne i (σ i) with h0 | h1
    · exact absurd (Finset.prod_eq_zero (Finset.mem_univ i) h0) hne
    · exact h1
  have hlt3 : ∀ σ ∈ S, (σ 0).val < 3 ∧ (σ 1).val < 3 := fun σ hσ => by
    have h0 := hpos σ hσ 0; have h1 := hpos σ hσ 1
    constructor
    · generalize σ 0 = j at h0; fin_cases j <;> simp_all [witness53]
    · generalize σ 1 = j at h1; fin_cases j <;> simp_all [witness53]
  let φ : Perm (Fin 5) → Fin 3 × Fin 3 × Bool := fun σ =>
    if h : σ ∈ S then
      (⟨(σ 0).val, (hlt3 σ h).1⟩, ⟨(σ 1).val, (hlt3 σ h).2⟩,
        decide ((σ 2).val = 3 ∨ ((σ 2).val < 3 ∧ (σ 3).val = 3)))
    else (0, 0, false)
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro σ hσ
    have hσ' : σ ∈ S := hσ
    simp only [φ, dif_pos hσ', T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    intro heq
    have : σ 0 = σ 1 := Fin.ext (congrArg (fun x : Fin 3 => x.val) heq)
    exact absurd (σ.injective this) (by decide)
  · intro σ hσ τ hτ heq
    have hσ' : σ ∈ S := hσ
    have hτ' : τ ∈ S := hτ
    simp only [φ, dif_pos hσ', dif_pos hτ', Prod.mk.injEq] at heq
    obtain ⟨h0v, h1v, hord⟩ := heq
    have h0 : σ 0 = τ 0 := Fin.ext (congrArg (fun x : Fin 3 => x.val) h0v)
    have h1 : σ 1 = τ 1 := Fin.ext (congrArg (fun x : Fin 3 => x.val) h1v)
    have hdom_aux : ∀ (i j : Fin 5), 2 ≤ i.val → witness53 i j = 1 →
        j.val = i.val - 2 ∨ j.val = 3 ∨ j.val = 4 := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [witness53]
    have hdom : ∀ ρ ∈ S, ∀ i : Fin 5, 2 ≤ i.val →
        (ρ i).val = i.val - 2 ∨ (ρ i).val = 3 ∨ (ρ i).val = 4 :=
      fun ρ hρ i hi => hdom_aux i (ρ i) hi (hpos ρ hρ i)
    have hfix_pair : ∀ (a b : Fin 5), a.val < 3 → b.val < 3 → a ≠ b →
        σ 0 = a → σ 1 = b → τ 0 = a → τ 1 = b →
        (((σ 2).val = 3 ∨ ((σ 2).val < 3 ∧ (σ 3).val = 3)) ↔
         ((τ 2).val = 3 ∨ ((τ 2).val < 3 ∧ (τ 3).val = 3))) → σ = τ := by
      intro a b ha hb hab hs0 hs1 ht0 ht1 ho'
      have huniq : ∀ (ρ : Perm (Fin 5)), ρ ∈ S → ρ 0 = a → ρ 1 = b →
          let fl := (ρ 2).val = 3 ∨ ((ρ 2).val < 3 ∧ (ρ 3).val = 3)
          (ρ 2).val = (if a.val ≠ 0 ∧ b.val ≠ 0 then 0 else if fl then 3 else 4) ∧
          (ρ 3).val = (if a.val ≠ 1 ∧ b.val ≠ 1 then 1 else
            if a.val ≠ 0 ∧ b.val ≠ 0 then (if fl then 3 else 4) else (if fl then 4 else 3)) ∧
          (ρ 4).val = (if a.val ≠ 2 ∧ b.val ≠ 2 then 2 else if fl then 4 else 3) := by
        intro ρ hρ hr0 hr1
        have hinj : ∀ x y : Fin 5, x ≠ y → (ρ x).val ≠ (ρ y).val :=
          fun x y hxy he => hxy (ρ.injective (Fin.ext he))
        have h20 := hinj 2 0 (by decide); have h21 := hinj 2 1 (by decide)
        have h30 := hinj 3 0 (by decide); have h31 := hinj 3 1 (by decide)
        have h40 := hinj 4 0 (by decide); have h41 := hinj 4 1 (by decide)
        rw [hr0] at h20 h30 h40; rw [hr1] at h21 h31 h41
        exact witness53_uniq_nat a.val b.val (ρ 2).val (ρ 3).val (ρ 4).val ha hb
          (fun he => hab (Fin.ext he))
          (hdom ρ hρ 2 (by decide)) (hdom ρ hρ 3 (by decide)) (hdom ρ hρ 4 (by decide))
          h20 h21 h30 h31 h40 h41
          (hinj 2 3 (by decide)) (hinj 2 4 (by decide)) (hinj 3 4 (by decide))
      have hs := huniq σ hσ hs0 hs1
      have ht := huniq τ hτ ht0 ht1
      dsimp only at hs ht
      simp only [ho'] at hs
      ext i
      fin_cases i
      · exact congrArg Fin.val (hs0.trans ht0.symm)
      · exact congrArg Fin.val (hs1.trans ht1.symm)
      · exact hs.1.trans ht.1.symm
      · exact hs.2.1.trans ht.2.1.symm
      · exact hs.2.2.trans ht.2.2.symm
    exact hfix_pair (σ 0) (σ 1) (hlt3 σ hσ).1 (hlt3 σ hσ).2
      (fun he => absurd (σ.injective he) (by decide)) rfl rfl h0.symm h1.symm
      (decide_eq_decide.mp hord)

private lemma perm_le_of_filter_fix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (h : 0 < n) (a : ℕ) (ha : A ⟨0, h⟩ ⟨0, h⟩ = a) :
    a * (Matrix.of fun (i j : Fin (n - 1)) =>
      A ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩).permanent ≤ A.permanent := by
  conv_rhs => rw [permanent_eq_rows]
  let e0 : Fin n := ⟨0, h⟩
  have hsub : ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => σ e0 = e0),
      ∏ i : Fin n, A i (σ i) ≤ ∑ σ : Perm (Fin n), ∏ i : Fin n, A i (σ i) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  refine le_trans ?_ hsub
  apply le_of_eq
  rw [permanent_eq_rows, Finset.mul_sum]
  refine Finset.sum_bij (fun τ _ =>
    { toFun := fun i => if hi : i.val = 0 then e0
        else ⟨(τ ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
      invFun := fun i => if hi : i.val = 0 then e0
        else ⟨(τ.symm ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
      left_inv := fun i => by
        by_cases hi : i.val = 0
        · simp [hi, e0]; exact Fin.ext hi.symm
        · simp only [hi, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel, τ.symm_apply_apply]
          exact Fin.ext (by dsimp only; omega)
      right_inv := fun i => by
        by_cases hi : i.val = 0
        · simp [hi, e0]; exact Fin.ext hi.symm
        · simp only [hi, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel, τ.apply_symm_apply]
          exact Fin.ext (by dsimp only; omega) })
    (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e0]⟩)
    (fun τ₁ _ τ₂ _ he => by
      ext i
      have := congrArg (fun ρ : Perm (Fin n) => (ρ ⟨i.val + 1, by omega⟩).val) he
      simp at this
      omega)
    (fun σ hσ => by
      have hσ0 : σ e0 = e0 := (Finset.mem_filter.mp hσ).2
      have hσ0' : σ.symm e0 = e0 := by
        have := congrArg σ.symm hσ0; simpa using this.symm
      let τ : Perm (Fin (n - 1)) :=
        { toFun := fun i => ⟨(σ ⟨i.val + 1, by omega⟩).val - 1, by
            have hne : σ ⟨i.val + 1, by omega⟩ ≠ e0 := fun he => by
              have := σ.injective (he.trans hσ0.symm)
              have := congrArg Fin.val this; simp [e0] at this
            have hpos : 0 < (σ ⟨i.val + 1, by omega⟩).val :=
              Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz)
            have hlt := (σ ⟨i.val + 1, by omega⟩).isLt
            omega⟩
          invFun := fun i => ⟨(σ.symm ⟨i.val + 1, by omega⟩).val - 1, by
            have hne : σ.symm ⟨i.val + 1, by omega⟩ ≠ e0 := fun he => by
              have := σ.symm.injective (he.trans hσ0'.symm)
              have := congrArg Fin.val this; simp [e0] at this
            have hpos : 0 < (σ.symm ⟨i.val + 1, by omega⟩).val :=
              Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz)
            have hlt := (σ.symm ⟨i.val + 1, by omega⟩).isLt
            omega⟩
          left_inv := fun i => Fin.ext (by
            have hne : σ ⟨i.val + 1, by omega⟩ ≠ e0 := fun he => by
              have := σ.injective (he.trans hσ0.symm)
              have := congrArg Fin.val this; simp [e0] at this
            have hpos : 0 < (σ ⟨i.val + 1, by omega⟩).val :=
              Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz)
            have hhe : (⟨(σ ⟨i.val + 1, by omega⟩).val - 1 + 1, by omega⟩ : Fin n) =
                σ ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            dsimp only; rw [hhe, σ.symm_apply_apply]; exact Nat.add_sub_cancel i.val 1)
          right_inv := fun i => Fin.ext (by
            have hne : σ.symm ⟨i.val + 1, by omega⟩ ≠ e0 := fun he => by
              have := σ.symm.injective (he.trans hσ0'.symm)
              have := congrArg Fin.val this; simp [e0] at this
            have hpos : 0 < (σ.symm ⟨i.val + 1, by omega⟩).val :=
              Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz)
            have hhe : (⟨(σ.symm ⟨i.val + 1, by omega⟩).val - 1 + 1, by omega⟩ : Fin n) =
                σ.symm ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            dsimp only; rw [hhe, σ.apply_symm_apply]; exact Nat.add_sub_cancel i.val 1) }
      refine ⟨τ, Finset.mem_univ _, ?_⟩
      ext i
      by_cases hi : i.val = 0
      · have hi0 : i = e0 := Fin.ext hi
        subst hi0
        have he0v : e0.val = 0 := rfl
        simp only [Equiv.coe_fn_mk, he0v, ↓reduceDIte, hσ0]
      · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, τ]
        have h1 : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
        have hne : σ i ≠ e0 := fun he => hi (congrArg Fin.val (σ.injective (he.trans hσ0.symm)))
        have hpos : 0 < (σ i).val := Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz)
        rw [h1]; omega)
    (fun τ _ => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e0)]
      have he0v : e0.val = 0 := rfl
      simp only [Equiv.coe_fn_mk, he0v, ↓reduceDIte]
      rw [ha]; congr 1
      refine Finset.prod_bij (fun (i : Fin (n - 1)) _ => (⟨i.val + 1, by omega⟩ : Fin n))
        (fun i _ => Finset.mem_erase.mpr ⟨fun he => by
          have := congrArg Fin.val he; simp [e0] at this, Finset.mem_univ _⟩)
        (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        (fun j hj => by
          have hne : j ≠ e0 := Finset.ne_of_mem_erase hj
          have hpos : 0 < j.val := Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz)
          exact ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
        (fun i _ => by
          simp only [Matrix.of_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceDIte, Nat.add_sub_cancel]))

-- Exact permanent of a 4×4 matrix in terms of its 16 entries.
private def perm4Val (m : Fin 4 → Fin 4 → ℕ) : ℕ :=
  m 0 0 * (m 1 1 * (m 2 2 * m 3 3 + m 2 3 * m 3 2) +
           m 1 2 * (m 2 1 * m 3 3 + m 2 3 * m 3 1) +
           m 1 3 * (m 2 1 * m 3 2 + m 2 2 * m 3 1)) +
  m 0 1 * (m 1 0 * (m 2 2 * m 3 3 + m 2 3 * m 3 2) +
           m 1 2 * (m 2 0 * m 3 3 + m 2 3 * m 3 0) +
           m 1 3 * (m 2 0 * m 3 2 + m 2 2 * m 3 0)) +
  m 0 2 * (m 1 0 * (m 2 1 * m 3 3 + m 2 3 * m 3 1) +
           m 1 1 * (m 2 0 * m 3 3 + m 2 3 * m 3 0) +
           m 1 3 * (m 2 0 * m 3 1 + m 2 1 * m 3 0)) +
  m 0 3 * (m 1 0 * (m 2 1 * m 3 2 + m 2 2 * m 3 1) +
           m 1 1 * (m 2 0 * m 3 2 + m 2 2 * m 3 0) +
           m 1 2 * (m 2 0 * m 3 1 + m 2 1 * m 3 0))

private lemma permanent_fin4_eq (M : Matrix (Fin 4) (Fin 4) ℕ) :
    M.permanent = perm4Val M := by
  rw [permanent_eq_rows]
  let p4 : List (Perm (Fin 4)) := (Finset.univ : Finset (Perm (Fin 4))).toList
  have hnd : p4.Nodup := Finset.nodup_toList _
  have hall : (Finset.univ : Finset (Perm (Fin 4))) = p4.toFinset := by
    ext σ; simp [p4]
  rw [hall, List.sum_toFinset _ hnd]
  let all24 : List (Perm (Fin 4)) :=
    [1, Equiv.swap 2 3, Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 2 3,
     Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 1 3,
     Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 2 3,
     Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3,
     Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 3,
     Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 2 3,
     Equiv.swap 0 2 * Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3,
     Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
     Equiv.swap 0 3, Equiv.swap 0 3 * Equiv.swap 2 3,
     Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 2 3,
     Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 3]
  have hnd24 : all24.Nodup := by decide
  have hall24 : p4.toFinset = all24.toFinset := by
    ext σ; simp only [List.mem_toFinset, p4, Finset.mem_toList, Finset.mem_univ, true_iff]
    revert σ; decide
  rw [← List.sum_toFinset _ hnd, hall24, List.sum_toFinset _ hnd24]
  simp only [all24, perm4Val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Fin.prod_univ_four, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
    Fin.reduceEq, ↓reduceIte]
  ring

private lemma per3_ge_6_aux (a b c d e f g h k : ℕ)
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

private lemma per4_line3_ge_9 (C : Matrix (Fin 4) (Fin 4) ℕ) (hC : IsLineRegular 4 3 C) :
    9 ≤ C.permanent := by
  have hle3 : ∀ i j, C i j ≤ 3 := fun i j => by
    have := hC.1 i; rw [Fin.sum_univ_four] at this
    fin_cases j
    · change C i 0 ≤ 3; omega
    · change C i 1 ≤ 3; omega
    · change C i 2 ≤ 3; omega
    · change C i 3 ≤ 3; omega
  by_cases h3 : ∃ i j, C i j = 3
  · obtain ⟨i₀, j₀, hij⟩ := h3
    let σ : Perm (Fin 4) := Equiv.swap 0 i₀
    let τ : Perm (Fin 4) := Equiv.swap 0 j₀
    let D : Matrix (Fin 4) (Fin 4) ℕ := C.submatrix σ τ
    have hD_reg : IsLineRegular 4 3 D := isLineRegular_submatrix σ τ hC
    have hD_perm : D.permanent = C.permanent := per_submatrix_perm σ τ C
    have hD00 : D 0 0 = 3 := by simp [D, σ, τ, hij]
    have hDr0 : D 0 1 = 0 ∧ D 0 2 = 0 ∧ D 0 3 = 0 := by
      have := hD_reg.1 0; rw [Fin.sum_univ_four, hD00] at this; omega
    have hDc0 : D 1 0 = 0 ∧ D 2 0 = 0 ∧ D 3 0 = 0 := by
      have := hD_reg.2 0; rw [Fin.sum_univ_four, hD00] at this; omega
    rw [← hD_perm, permanent_fin4_eq]
    simp only [perm4Val, hD00, hDr0.1, hDr0.2.1, hDr0.2.2]
    have hr1 : D 1 1 + D 1 2 + D 1 3 = 3 := by
      have := hD_reg.1 1; rw [Fin.sum_univ_four, hDc0.1] at this; omega
    have hr2 : D 2 1 + D 2 2 + D 2 3 = 3 := by
      have := hD_reg.1 2; rw [Fin.sum_univ_four, hDc0.2.1] at this; omega
    have hr3 : D 3 1 + D 3 2 + D 3 3 = 3 := by
      have := hD_reg.1 3; rw [Fin.sum_univ_four, hDc0.2.2] at this; omega
    have hc1 : D 1 1 + D 2 1 + D 3 1 = 3 := by
      have := hD_reg.2 1; rw [Fin.sum_univ_four, hDr0.1] at this; omega
    have hc2 : D 1 2 + D 2 2 + D 3 2 = 3 := by
      have := hD_reg.2 2; rw [Fin.sum_univ_four, hDr0.2.1] at this; omega
    have hc3 : D 1 3 + D 2 3 + D 3 3 = 3 := by
      have := hD_reg.2 3; rw [Fin.sum_univ_four, hDr0.2.2] at this; omega
    have h6 := per3_ge_6_aux (D 1 1) (D 1 2) (D 1 3) (D 2 1) (D 2 2) (D 2 3)
      (D 3 1) (D 3 2) (D 3 3) hr1 hr2 hr3 hc1 hc2 hc3
    nlinarith
  · have hle2 : ∀ i j, C i j ≤ 2 := fun i j => by
      have := hle3 i j; have hne : C i j ≠ 3 := fun h => h3 ⟨i, j, h⟩; omega
    by_cases h2 : ∃ i j, C i j = 2
    · obtain ⟨i₀, j₀, hij⟩ := h2
      let σ₀ : Perm (Fin 4) := Equiv.swap 0 i₀
      let τ₀ : Perm (Fin 4) := Equiv.swap 0 j₀
      let D₀ : Matrix (Fin 4) (Fin 4) ℕ := C.submatrix σ₀ τ₀
      have hD0_reg : IsLineRegular 4 3 D₀ := isLineRegular_submatrix σ₀ τ₀ hC
      have hD0_le2 : ∀ i j, D₀ i j ≤ 2 := fun i j => hle2 (σ₀ i) (τ₀ j)
      have hD0_00 : D₀ 0 0 = 2 := by simp [D₀, σ₀, τ₀, hij]
      have hcol_one : ∃ j₁ : Fin 4, j₁ ≠ 0 ∧ D₀ 0 j₁ = 1 := by
        have := hD0_reg.1 0; rw [Fin.sum_univ_four, hD0_00] at this
        have h1 := hD0_le2 0 1; have h2 := hD0_le2 0 2; have h3 := hD0_le2 0 3
        by_cases c1 : D₀ 0 1 = 1
        · exact ⟨1, by decide, c1⟩
        · by_cases c2 : D₀ 0 2 = 1
          · exact ⟨2, by decide, c2⟩
          · exact ⟨3, by decide, by omega⟩
      have hrow_one : ∃ i₁ : Fin 4, i₁ ≠ 0 ∧ D₀ i₁ 0 = 1 := by
        have := hD0_reg.2 0; rw [Fin.sum_univ_four, hD0_00] at this
        have h1 := hD0_le2 1 0; have h2 := hD0_le2 2 0; have h3 := hD0_le2 3 0
        by_cases r1 : D₀ 1 0 = 1
        · exact ⟨1, by decide, r1⟩
        · by_cases r2 : D₀ 2 0 = 1
          · exact ⟨2, by decide, r2⟩
          · exact ⟨3, by decide, by omega⟩
      obtain ⟨j₁, hj₁ne, hj₁eq⟩ := hcol_one
      obtain ⟨i₁, hi₁ne, hi₁eq⟩ := hrow_one
      let σ₁ : Perm (Fin 4) := Equiv.swap 1 i₁
      let τ₁ : Perm (Fin 4) := Equiv.swap 1 j₁
      let D : Matrix (Fin 4) (Fin 4) ℕ := D₀.submatrix σ₁ τ₁
      have hD_reg : IsLineRegular 4 3 D := isLineRegular_submatrix σ₁ τ₁ hD0_reg
      have hD_le2 : ∀ i j, D i j ≤ 2 := fun i j => hD0_le2 (σ₁ i) (τ₁ j)
      have hD_perm : D.permanent = C.permanent := by
        rw [per_submatrix_perm σ₁ τ₁ D₀, per_submatrix_perm σ₀ τ₀ C]
      have hσ1_0 : σ₁ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi₁ne.symm
      have hτ1_0 : τ₁ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hj₁ne.symm
      have hD00 : D 0 0 = 2 := by simp [D, hσ1_0, hτ1_0, hD0_00]
      have hD01 : D 0 1 = 1 := by simp [D, hσ1_0, τ₁, hj₁eq]
      have hD10 : D 1 0 = 1 := by simp [D, σ₁, hτ1_0, hi₁eq]
      have hDr0 : D 0 2 = 0 ∧ D 0 3 = 0 := by
        have := hD_reg.1 0; rw [Fin.sum_univ_four, hD00, hD01] at this; omega
      have hDc0 : D 2 0 = 0 ∧ D 3 0 = 0 := by
        have := hD_reg.2 0; rw [Fin.sum_univ_four, hD00, hD10] at this; omega
      rw [← hD_perm, permanent_fin4_eq]
      simp only [perm4Val, hD00, hD01, hD10, hDr0.1, hDr0.2, hDc0.1, hDc0.2]
      have hr1 : D 1 1 + D 1 2 + D 1 3 = 2 := by
        have := hD_reg.1 1; rw [Fin.sum_univ_four, hD10] at this; omega
      have hr2 : D 2 1 + D 2 2 + D 2 3 = 3 := by
        have := hD_reg.1 2; rw [Fin.sum_univ_four, hDc0.1] at this; omega
      have hr3 : D 3 1 + D 3 2 + D 3 3 = 3 := by
        have := hD_reg.1 3; rw [Fin.sum_univ_four, hDc0.2] at this; omega
      have hc1 : D 1 1 + D 2 1 + D 3 1 = 2 := by
        have := hD_reg.2 1; rw [Fin.sum_univ_four, hD01] at this; omega
      have hc2 : D 1 2 + D 2 2 + D 3 2 = 3 := by
        have := hD_reg.2 2; rw [Fin.sum_univ_four, hDr0.1] at this; omega
      have hc3 : D 1 3 + D 2 3 + D 3 3 = 3 := by
        have := hD_reg.2 3; rw [Fin.sum_univ_four, hDr0.2] at this; omega
      have hbound : ∀ (a b c d e f g h k : ℕ),
          a ≤ 2 → b ≤ 2 → c ≤ 2 → d ≤ 2 → e ≤ 2 → f ≤ 2 → g ≤ 2 → h ≤ 2 → k ≤ 2 →
          a + b + c = 2 → d + e + f = 3 → g + h + k = 3 →
          a + d + g = 2 → b + e + h = 3 → c + f + k = 3 →
          9 ≤ 2 * (a * (e * k + f * h) + b * (d * k + f * g) + c * (d * h + e * g)) +
              (e * k + f * h) := by
        intro a b c d e f g h k ha hb hc hd he hf hg hh hk hr1 hr2 hr3 hc1 hc2 hc3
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
      have := hbound (D 1 1) (D 1 2) (D 1 3) (D 2 1) (D 2 2) (D 2 3)
        (D 3 1) (D 3 2) (D 3 3)
        (hD_le2 1 1) (hD_le2 1 2) (hD_le2 1 3) (hD_le2 2 1) (hD_le2 2 2) (hD_le2 2 3)
        (hD_le2 3 1) (hD_le2 3 2) (hD_le2 3 3) hr1 hr2 hr3 hc1 hc2 hc3
      nlinarith
    · -- All entries are in {0, 1}, so each row/col has exactly one 0.
      have hle1 : ∀ i j, C i j ≤ 1 := fun i j => by
        have := hle2 i j; have hne : C i j ≠ 2 := fun h => h2 ⟨i, j, h⟩; omega
      have hrow0 : ∀ i : Fin 4, ∃ j : Fin 4, C i j = 0 := fun i => by
        have := hC.1 i; rw [Fin.sum_univ_four] at this
        have h0 := hle1 i 0; have h1 := hle1 i 1; have h2 := hle1 i 2; have h3 := hle1 i 3
        by_cases c0 : C i 0 = 0
        · exact ⟨0, c0⟩
        · by_cases c1 : C i 1 = 0
          · exact ⟨1, c1⟩
          · by_cases c2 : C i 2 = 0
            · exact ⟨2, c2⟩
            · exact ⟨3, by omega⟩
      have hcol0 : ∀ j : Fin 4, ∃ i : Fin 4, C i j = 0 := fun j => by
        have := hC.2 j; rw [Fin.sum_univ_four] at this
        have h0 := hle1 0 j; have h1 := hle1 1 j; have h2 := hle1 2 j; have h3 := hle1 3 j
        by_cases r0 : C 0 j = 0
        · exact ⟨0, r0⟩
        · by_cases r1 : C 1 j = 0
          · exact ⟨1, r1⟩
          · by_cases r2 : C 2 j = 0
            · exact ⟨2, r2⟩
            · exact ⟨3, by omega⟩
      let f : Fin 4 → Fin 4 := fun i => (hrow0 i).choose
      have hf : ∀ i, C i (f i) = 0 := fun i => (hrow0 i).choose_spec
      have hf_inj : Function.Injective f := fun i₁ i₂ heq => by
        by_contra hne
        have hcs := hC.2 (f i₁)
        have hsum_le : ∑ i : Fin 4, C i (f i₁) ≤ 2 := by
          have hpair : ∑ i ∈ ({i₁, i₂} : Finset (Fin 4)), C i (f i₁) = 0 := by
            rw [Finset.sum_pair hne, hf i₁, heq, hf i₂]
          have hcompl : ∑ i ∈ Finset.univ \ ({i₁, i₂} : Finset (Fin 4)), C i (f i₁) ≤ 2 := by
            calc ∑ i ∈ Finset.univ \ ({i₁, i₂} : Finset (Fin 4)), C i (f i₁)
                ≤ ∑ _i ∈ Finset.univ \ ({i₁, i₂} : Finset (Fin 4)), 1 :=
                  Finset.sum_le_sum fun i _ => hle1 i (f i₁)
              _ = (Finset.univ \ ({i₁, i₂} : Finset (Fin 4))).card := by simp
              _ = 2 := by
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
                  Finset.card_pair hne]
          have hsplit := Finset.sum_sdiff (s₁ := ({i₁, i₂} : Finset (Fin 4))) (s₂ := Finset.univ)
            (f := fun i => C i (f i₁)) (Finset.subset_univ _)
          omega
        omega
      let τ : Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      let D : Matrix (Fin 4) (Fin 4) ℕ := C.submatrix (Equiv.refl _) τ
      have hD_perm : D.permanent = C.permanent := per_submatrix_perm _ τ C
      have hD_eq : ∀ i j : Fin 4, D i j = if i = j then 0 else 1 := fun i j => by
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, D, Matrix.submatrix_apply, Equiv.refl_apply, τ,
            Equiv.ofBijective_apply]; exact hf i
        · simp only [hij, ↓reduceIte]
          have hrs := hC.1 i; rw [← Equiv.sum_comp τ (fun x => C i x)] at hrs
          have hdiag : D i i = 0 := by
            simp only [D, Matrix.submatrix_apply, Equiv.refl_apply, τ, Equiv.ofBijective_apply]
            exact hf i
          have hsplit := Finset.add_sum_erase Finset.univ (fun x => D i x) (Finset.mem_univ i)
          have hsum_er : ∑ x ∈ Finset.univ.erase i, D i x = 3 := by
            change ∑ x, D i x = 3 at hrs; omega
          have hsplit2 := Finset.add_sum_erase (Finset.univ.erase i) (fun x => D i x)
            (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
          have hrest : ∑ x ∈ (Finset.univ.erase i).erase j, D i x ≤ 2 := by
            calc ∑ x ∈ (Finset.univ.erase i).erase j, D i x
                ≤ ∑ _x ∈ (Finset.univ.erase i).erase j, 1 :=
                  Finset.sum_le_sum fun x _ => hle1 i (τ x)
              _ = ((Finset.univ.erase i).erase j).card := by simp
              _ = 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          have hle_j : D i j ≤ 1 := hle1 i (τ j)
          omega
      rw [← hD_perm]
      have hdeq : D = fun i j => if i = j then 0 else 1 := by ext i j; exact hD_eq i j
      rw [hdeq]; decide

private lemma per4_2333_block_ge_6
    (r00 r01 r02 r03 r10 r20 r30 : ℕ)
    (hr0_sum : r00 + r01 + r02 + r03 = 2)
    (hc0_sum : r00 + r10 + r20 + r30 = 2)
    (hcases : (r00 = 2 ∧ r01 = 0 ∧ r02 = 0 ∧ r03 = 0 ∧ r10 = 0 ∧ r20 = 0 ∧ r30 = 0) ∨
              (r00 = 1 ∧ r01 = 1 ∧ r02 = 0 ∧ r03 = 0 ∧ r10 = 1 ∧ r20 = 0 ∧ r30 = 0) ∨
              (r00 = 0 ∧ r01 = 2 ∧ r02 = 0 ∧ r03 = 0 ∧ r10 = 2 ∧ r20 = 0 ∧ r30 = 0) ∨
              (r00 = 0 ∧ r01 = 2 ∧ r02 = 0 ∧ r03 = 0 ∧ r10 = 1 ∧ r20 = 1 ∧ r30 = 0) ∨
              (r00 = 0 ∧ r01 = 1 ∧ r02 = 1 ∧ r03 = 0 ∧ r10 = 1 ∧ r20 = 1 ∧ r30 = 0))
    (m11 m12 m13 m21 m22 m23 m31 m32 m33 : ℕ)
    (h11 : m11 ≤ 2) (h12 : m12 ≤ 2) (h13 : m13 ≤ 2)
    (h21 : m21 ≤ 2) (h22 : m22 ≤ 2) (h23 : m23 ≤ 2)
    (h31 : m31 ≤ 2) (h32 : m32 ≤ 2) (h33 : m33 ≤ 2)
    (hr1 : r10 + m11 + m12 + m13 = 3)
    (hr2 : r20 + m21 + m22 + m23 = 3)
    (hr3 : r30 + m31 + m32 + m33 = 3)
    (hc1 : r01 + m11 + m21 + m31 = 3)
    (hc2 : r02 + m12 + m22 + m32 = 3)
    (hc3 : r03 + m13 + m23 + m33 = 3) :
    6 ≤ r00 * (m11 * (m22 * m33 + m23 * m32) + m12 * (m21 * m33 + m23 * m31) +
               m13 * (m21 * m32 + m22 * m31)) +
        r01 * (r10 * (m22 * m33 + m23 * m32) + m12 * (r20 * m33 + m23 * r30) +
               m13 * (r20 * m32 + m22 * r30)) +
        r02 * (r10 * (m21 * m33 + m23 * m31) + m11 * (r20 * m33 + m23 * r30) +
               m13 * (r20 * m31 + m21 * r30)) +
        r03 * (r10 * (m21 * m32 + m22 * m31) + m11 * (r20 * m32 + m22 * r30) +
               m12 * (r20 * m31 + m21 * r30)) := by
  have hm13 : m13 = 3 - r10 - m11 - m12 := by omega
  have hm23 : m23 = 3 - r20 - m21 - m22 := by omega
  have hm31 : m31 = 3 - r01 - m11 - m21 := by omega
  have hm32 : m32 = 3 - r02 - m12 - m22 := by omega
  have hm33 : m33 = 3 - r03 - m13 - m23 := by omega
  subst hm33 hm13 hm23 hm31 hm32
  rcases hcases with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have h6 := per3_ge_6_aux m11 m12 (3 - 0 - m11 - m12) m21 m22 (3 - 0 - m21 - m22)
      (3 - 0 - m11 - m21) (3 - 0 - m12 - m22)
      (3 - 0 - (3 - 0 - m11 - m12) - (3 - 0 - m21 - m22))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    nlinarith
  · have e11 : m11 = 0 ∨ m11 = 1 ∨ m11 = 2 := by omega
    have e12 : m12 = 0 ∨ m12 = 1 ∨ m12 = 2 := by omega
    have e21 : m21 = 0 ∨ m21 = 1 ∨ m21 = 2 := by omega
    have e22 : m22 = 0 ∨ m22 = 1 ∨ m22 = 2 := by omega
    rcases e11 with rfl | rfl | rfl <;> rcases e12 with rfl | rfl | rfl <;>
    (try omega) <;>
    rcases e21 with rfl | rfl | rfl <;> rcases e22 with rfl | rfl | rfl <;> omega
  · have e11 : m11 = 0 ∨ m11 = 1 ∨ m11 = 2 := by omega
    have e12 : m12 = 0 ∨ m12 = 1 ∨ m12 = 2 := by omega
    have e21 : m21 = 0 ∨ m21 = 1 ∨ m21 = 2 := by omega
    have e22 : m22 = 0 ∨ m22 = 1 ∨ m22 = 2 := by omega
    rcases e11 with rfl | rfl | rfl <;> rcases e12 with rfl | rfl | rfl <;>
    (try omega) <;>
    rcases e21 with rfl | rfl | rfl <;> rcases e22 with rfl | rfl | rfl <;> omega
  · have e11 : m11 = 0 ∨ m11 = 1 ∨ m11 = 2 := by omega
    have e12 : m12 = 0 ∨ m12 = 1 ∨ m12 = 2 := by omega
    have e21 : m21 = 0 ∨ m21 = 1 ∨ m21 = 2 := by omega
    have e22 : m22 = 0 ∨ m22 = 1 ∨ m22 = 2 := by omega
    rcases e11 with rfl | rfl | rfl <;> rcases e12 with rfl | rfl | rfl <;>
    (try omega) <;>
    rcases e21 with rfl | rfl | rfl <;> rcases e22 with rfl | rfl | rfl <;> omega
  · have e11 : m11 = 0 ∨ m11 = 1 ∨ m11 = 2 := by omega
    have e12 : m12 = 0 ∨ m12 = 1 ∨ m12 = 2 := by omega
    have e21 : m21 = 0 ∨ m21 = 1 ∨ m21 = 2 := by omega
    have e22 : m22 = 0 ∨ m22 = 1 ∨ m22 = 2 := by omega
    rcases e11 with rfl | rfl | rfl <;> rcases e12 with rfl | rfl | rfl <;>
    (try omega) <;>
    rcases e21 with rfl | rfl | rfl <;> rcases e22 with rfl | rfl | rfl <;> omega

private lemma per4_2333_ge_6 (M : Matrix (Fin 4) (Fin 4) ℕ)
    (hle : ∀ i j, M i j ≤ 2)
    (hr0 : ∑ j, M 0 j = 2) (hr1 : ∑ j, M 1 j = 3)
    (hr2 : ∑ j, M 2 j = 3) (hr3 : ∑ j, M 3 j = 3)
    (hc0 : ∑ i, M i 0 = 2) (hc1 : ∑ i, M i 1 = 3)
    (hc2 : ∑ i, M i 2 = 3) (hc3 : ∑ i, M i 3 = 3) :
    6 ≤ M.permanent := by
  -- Helper: permute rows/cols 1..3 while fixing 0
  have hperm_apply : ∀ (σ τ : Perm (Fin 4)), σ 0 = 0 → τ 0 = 0 →
      let N := M.submatrix σ τ
      N.permanent = M.permanent ∧
      (∀ i j, N i j ≤ 2) ∧
      (∑ j, N 0 j = 2) ∧ (∑ j, N 1 j = 3) ∧ (∑ j, N 2 j = 3) ∧ (∑ j, N 3 j = 3) ∧
      (∑ i, N i 0 = 2) ∧ (∑ i, N i 1 = 3) ∧ (∑ i, N i 2 = 3) ∧ (∑ i, N i 3 = 3) := by
    intro σ τ hσ0 hτ0
    have hrow : ∀ i : Fin 4, ∑ j, M (σ i) (τ j) = ∑ j, M (σ i) j := fun i => Equiv.sum_comp τ _
    have hcol : ∀ j : Fin 4, ∑ i, M (σ i) (τ j) = ∑ i, M i (τ j) :=
      fun j => Equiv.sum_comp σ (fun i => M i (τ j))
    have hrf : ∀ i : Fin 4, ∑ j, M i j = if i = 0 then 2 else 3 := fun i => by
      fin_cases i <;> simp [hr0, hr1, hr2, hr3]
    have hcf : ∀ j : Fin 4, ∑ i, M i j = if j = 0 then 2 else 3 := fun j => by
      fin_cases j <;> simp [hc0, hc1, hc2, hc3]
    have hσne : ∀ i : Fin 4, i ≠ 0 → σ i ≠ 0 := fun i hi he => hi (σ.injective (he.trans hσ0.symm))
    have hτne : ∀ j : Fin 4, j ≠ 0 → τ j ≠ 0 := fun j hj he => hj (τ.injective (he.trans hτ0.symm))
    refine ⟨per_submatrix_perm σ τ M, fun i j => hle _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change ∑ j, M (σ 0) (τ j) = 2; rw [hrow, hrf, hσ0]; simp
    · change ∑ j, M (σ 1) (τ j) = 3; rw [hrow, hrf, if_neg (hσne 1 (by decide))]
    · change ∑ j, M (σ 2) (τ j) = 3; rw [hrow, hrf, if_neg (hσne 2 (by decide))]
    · change ∑ j, M (σ 3) (τ j) = 3; rw [hrow, hrf, if_neg (hσne 3 (by decide))]
    · change ∑ i, M (σ i) (τ 0) = 2; rw [hcol, hcf, hτ0]; simp
    · change ∑ i, M (σ i) (τ 1) = 3; rw [hcol, hcf, if_neg (hτne 1 (by decide))]
    · change ∑ i, M (σ i) (τ 2) = 3; rw [hcol, hcf, if_neg (hτne 2 (by decide))]
    · change ∑ i, M (σ i) (τ 3) = 3; rw [hcol, hcf, if_neg (hτne 3 (by decide))]
  have hgo : ∀ (N : Matrix (Fin 4) (Fin 4) ℕ),
      (∀ i j, N i j ≤ 2) →
      (∑ j, N 0 j = 2) → (∑ j, N 1 j = 3) → (∑ j, N 2 j = 3) → (∑ j, N 3 j = 3) →
      (∑ i, N i 0 = 2) → (∑ i, N i 1 = 3) → (∑ i, N i 2 = 3) → (∑ i, N i 3 = 3) →
      ((N 0 0 = 2 ∧ N 0 1 = 0 ∧ N 0 2 = 0 ∧ N 0 3 = 0 ∧ N 1 0 = 0 ∧ N 2 0 = 0 ∧ N 3 0 = 0) ∨
       (N 0 0 = 1 ∧ N 0 1 = 1 ∧ N 0 2 = 0 ∧ N 0 3 = 0 ∧ N 1 0 = 1 ∧ N 2 0 = 0 ∧ N 3 0 = 0) ∨
       (N 0 0 = 0 ∧ N 0 1 = 2 ∧ N 0 2 = 0 ∧ N 0 3 = 0 ∧ N 1 0 = 2 ∧ N 2 0 = 0 ∧ N 3 0 = 0) ∨
       (N 0 0 = 0 ∧ N 0 1 = 2 ∧ N 0 2 = 0 ∧ N 0 3 = 0 ∧ N 1 0 = 1 ∧ N 2 0 = 1 ∧ N 3 0 = 0) ∨
       (N 0 0 = 0 ∧ N 0 1 = 1 ∧ N 0 2 = 1 ∧ N 0 3 = 0 ∧ N 1 0 = 1 ∧ N 2 0 = 1 ∧ N 3 0 = 0)) →
      6 ≤ N.permanent := fun N hNle r0 r1 r2 r3 c0 c1 c2 c3 hcs => by
    rw [permanent_fin4_eq]
    rw [Fin.sum_univ_four] at r0 r1 r2 r3 c0 c1 c2 c3
    exact per4_2333_block_ge_6 (N 0 0) (N 0 1) (N 0 2) (N 0 3) (N 1 0) (N 2 0) (N 3 0)
      r0 c0 hcs (N 1 1) (N 1 2) (N 1 3) (N 2 1) (N 2 2) (N 2 3) (N 3 1) (N 3 2) (N 3 3)
      (hNle 1 1) (hNle 1 2) (hNle 1 3) (hNle 2 1) (hNle 2 2) (hNle 2 3)
      (hNle 3 1) (hNle 3 2) (hNle 3 3) r1 r2 r3 c1 c2 c3
  have hM0 : M 0 0 + M 0 1 + M 0 2 + M 0 3 = 2 := by
    have := hr0; rw [Fin.sum_univ_four] at this; exact this
  have hM0c : M 0 0 + M 1 0 + M 2 0 + M 3 0 = 2 := by
    have := hc0; rw [Fin.sum_univ_four] at this; exact this
  by_cases h00_2 : M 0 0 = 2
  · exact hgo M hle hr0 hr1 hr2 hr3 hc0 hc1 hc2 hc3 (Or.inl ⟨h00_2, by omega, by omega, by omega, by omega, by omega, by omega⟩)
  · by_cases h00_1 : M 0 0 = 1
    · have hj : ∃ j : Fin 4, j ≠ 0 ∧ M 0 j = 1 := by
        by_cases c1 : M 0 1 = 1
        · exact ⟨1, by decide, c1⟩
        · by_cases c2 : M 0 2 = 1
          · exact ⟨2, by decide, c2⟩
          · exact ⟨3, by decide, by omega⟩
      have hi : ∃ i : Fin 4, i ≠ 0 ∧ M i 0 = 1 := by
        by_cases r1 : M 1 0 = 1
        · exact ⟨1, by decide, r1⟩
        · by_cases r2 : M 2 0 = 1
          · exact ⟨2, by decide, r2⟩
          · exact ⟨3, by decide, by omega⟩
      obtain ⟨j, hjne, hjeq⟩ := hj
      obtain ⟨i, hine, hieq⟩ := hi
      let σ : Perm (Fin 4) := Equiv.swap 1 i
      let τ : Perm (Fin 4) := Equiv.swap 1 j
      have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hine.symm
      have hτ0 : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hjne.symm
      obtain ⟨hp, hle', r0', r1', r2', r3', c0', c1', c2', c3'⟩ := hperm_apply σ τ hσ0 hτ0
      rw [← hp]
      have n00 : M.submatrix σ τ 0 0 = 1 := by simp [hσ0, hτ0, h00_1]
      have n01 : M.submatrix σ τ 0 1 = 1 := by simp [hσ0, τ, hjeq]
      have n10 : M.submatrix σ τ 1 0 = 1 := by simp [σ, hτ0, hieq]
      have rs := r0'; rw [Fin.sum_univ_four] at rs
      have cs := c0'; rw [Fin.sum_univ_four] at cs
      exact hgo _ hle' r0' r1' r2' r3' c0' c1' c2' c3'
        (Or.inr (Or.inl ⟨n00, n01, by omega, by omega, n10, by omega, by omega⟩))
    · have h00_0 : M 0 0 = 0 := by have := hle 0 0; omega
      -- Normalize row 0 (either 2,0,0 or 1,1,0) and col 0 (either 2,0,0 or 1,1,0)
      have hnorm : ∀ (v : Fin 4 → ℕ), v 0 = 0 → (∀ i, v i ≤ 2) → v 0 + v 1 + v 2 + v 3 = 2 →
          ∃ τ : Perm (Fin 4), τ 0 = 0 ∧
            ((v (τ 1) = 2 ∧ v (τ 2) = 0 ∧ v (τ 3) = 0) ∨
             (v (τ 1) = 1 ∧ v (τ 2) = 1 ∧ v (τ 3) = 0)) := fun v hv0 hvl hvs => by
        have h1 := hvl 1; have h2 := hvl 2; have h3 := hvl 3
        by_cases c1 : v 1 = 2
        · exact ⟨1, rfl, Or.inl ⟨c1, by change v 2 = 0; omega, by change v 3 = 0; omega⟩⟩
        · by_cases c2 : v 2 = 2
          · refine ⟨Equiv.swap 1 2, by decide, Or.inl ?_⟩
            simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2)]
            omega
          · by_cases c3 : v 3 = 2
            · refine ⟨Equiv.swap 1 3, by decide, Or.inl ?_⟩
              simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3)]
              omega
            · by_cases z3 : v 3 = 0
              · exact ⟨1, rfl, Or.inr ⟨by change v 1 = 1; omega, by change v 2 = 1; omega, z3⟩⟩
              · by_cases z2 : v 2 = 0
                · refine ⟨Equiv.swap 2 3, by decide, Or.inr ?_⟩
                  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
                    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)]
                  omega
                · refine ⟨Equiv.swap 1 3, by decide, Or.inr ?_⟩
                  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
                    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3)]
                  omega
      have hrow_norm := hnorm (fun j => M 0 j) h00_0 (fun j => hle 0 j) hM0
      have hcol_norm := hnorm (fun i => M i 0) h00_0 (fun i => hle i 0) hM0c
      obtain ⟨τ, hτ0, hτr⟩ := hrow_norm
      obtain ⟨σ, hσ0, hσc⟩ := hcol_norm
      obtain ⟨hp, hle', r0', r1', r2', r3', c0', c1', c2', c3'⟩ := hperm_apply σ τ hσ0 hτ0
      rw [← hp]
      have n00 : M.submatrix σ τ 0 0 = 0 := by simp [hσ0, hτ0, h00_0]
      rcases hτr with ⟨t1, t2, t3⟩ | ⟨t1, t2, t3⟩ <;>
      rcases hσc with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
      · exact hgo _ hle' r0' r1' r2' r3' c0' c1' c2' c3'
          (Or.inr (Or.inr (Or.inl ⟨n00, by simp [hσ0, t1], by simp [hσ0, t2], by simp [hσ0, t3],
            by simp [hτ0, s1], by simp [hτ0, s2], by simp [hτ0, s3]⟩)))
      · exact hgo _ hle' r0' r1' r2' r3' c0' c1' c2' c3'
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨n00, by simp [hσ0, t1], by simp [hσ0, t2], by simp [hσ0, t3],
            by simp [hτ0, s1], by simp [hτ0, s2], by simp [hτ0, s3]⟩))))
      · -- Transpose to match (0,2,0,0) row & (0,1,1,0) col!
        have ht : (M.submatrix σ τ).transpose.permanent = (M.submatrix σ τ).permanent :=
          Matrix.permanent_transpose _
        rw [← ht]
        exact hgo _ (fun i j => hle' j i) c0' c1' c2' c3' r0' r1' r2' r3'
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨n00, by simp [hτ0, s1], by simp [hτ0, s2], by simp [hτ0, s3],
            by simp [hσ0, t1], by simp [hσ0, t2], by simp [hσ0, t3]⟩))))
      · exact hgo _ hle' r0' r1' r2' r3' c0' c1' c2' c3'
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨n00, by simp [hσ0, t1], by simp [hσ0, t2], by simp [hσ0, t3],
            by simp [hτ0, s1], by simp [hτ0, s2], by simp [hτ0, s3]⟩))))

private lemma solve_n5_k3 (A : Matrix (Fin 5) (Fin 5) ℕ) (hA : IsLineRegular 5 3 A) :
    ∃ B : Matrix (Fin 5) (Fin 5) ℕ,
      IsLineRegular 5 3 B ∧ IsZeroOne 5 B ∧ Matrix.permanent B ≤ Matrix.permanent A := by
  by_cases hzo : IsZeroOne 5 A
  · exact ⟨A, hA, hzo, le_rfl⟩
  · refine ⟨witness53, witness53_regular, witness53_zeroOne,
      le_trans witness53_perm_le ?_⟩
    have hle3 : ∀ i j, A i j ≤ 3 := fun i j => by
      have := hA.1 i
      rw [Fin.sum_univ_five] at this
      fin_cases j
      · change A i 0 ≤ 3; omega
      · change A i 1 ≤ 3; omega
      · change A i 2 ≤ 3; omega
      · change A i 3 ≤ 3; omega
      · change A i 4 ≤ 3; omega
    by_cases h3 : ∃ i j, A i j = 3
    · obtain ⟨i₀, j₀, hij⟩ := h3
      let σ : Perm (Fin 5) := Equiv.swap 0 i₀
      let τ : Perm (Fin 5) := Equiv.swap 0 j₀
      let C : Matrix (Fin 5) (Fin 5) ℕ := A.submatrix σ τ
      have hC_reg : IsLineRegular 5 3 C := isLineRegular_submatrix σ τ hA
      have hC_perm : C.permanent = A.permanent := per_submatrix_perm σ τ A
      have hC00 : C 0 0 = 3 := by simp [C, σ, τ, hij]
      have hCr0 : ∀ j : Fin 5, j ≠ 0 → C 0 j = 0 := fun j hj => by
        have := hC_reg.1 0; rw [Fin.sum_univ_five, hC00] at this
        fin_cases j
        · exact absurd rfl hj
        · change C 0 1 = 0; omega
        · change C 0 2 = 0; omega
        · change C 0 3 = 0; omega
        · change C 0 4 = 0; omega
      have hCc0 : ∀ i : Fin 5, i ≠ 0 → C i 0 = 0 := fun i hi => by
        have := hC_reg.2 0; rw [Fin.sum_univ_five, hC00] at this
        fin_cases i
        · exact absurd rfl hi
        · change C 1 0 = 0; omega
        · change C 2 0 = 0; omega
        · change C 3 0 = 0; omega
        · change C 4 0 = 0; omega
      let C4 : Matrix (Fin 4) (Fin 4) ℕ :=
        Matrix.of fun i j => C ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
      have hC4_reg : IsLineRegular 4 3 C4 := by
        constructor
        · intro i
          have := hC_reg.1 ⟨i.val + 1, by omega⟩
          rw [Fin.sum_univ_five, hCc0 ⟨i.val + 1, by omega⟩ (by
            intro he; have := congrArg Fin.val he; simp at this)] at this
          rw [Fin.sum_univ_four]
          exact (by simpa [C4] using this)
        · intro j
          have := hC_reg.2 ⟨j.val + 1, by omega⟩
          rw [Fin.sum_univ_five, hCr0 ⟨j.val + 1, by omega⟩ (by
            intro he; have := congrArg Fin.val he; simp at this)] at this
          rw [Fin.sum_univ_four]
          exact (by simpa [C4] using this)
      have hle_per : 3 * C4.permanent ≤ C.permanent := perm_le_of_filter_fix C (by norm_num) 3 hC00
      have h9 := per4_line3_ge_9 C4 hC4_reg
      rw [← hC_perm]; omega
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
      let σ₀ : Perm (Fin 5) := Equiv.swap 0 i₀
      let τ₀ : Perm (Fin 5) := Equiv.swap 0 j₀
      let C₀ : Matrix (Fin 5) (Fin 5) ℕ := A.submatrix σ₀ τ₀
      have hC0_reg : IsLineRegular 5 3 C₀ := isLineRegular_submatrix σ₀ τ₀ hA
      have hC0_le2 : ∀ i j, C₀ i j ≤ 2 := fun i j => hle2 (σ₀ i) (τ₀ j)
      have hC0_00 : C₀ 0 0 = 2 := by simp [C₀, σ₀, τ₀, hij]
      have hcol_one : ∃ j₁ : Fin 5, j₁ ≠ 0 ∧ C₀ 0 j₁ = 1 := by
        have := hC0_reg.1 0; rw [Fin.sum_univ_five, hC0_00] at this
        have h1 := hC0_le2 0 1; have h2 := hC0_le2 0 2
        have h3 := hC0_le2 0 3; have h4 := hC0_le2 0 4
        by_cases c1 : C₀ 0 1 = 1
        · exact ⟨1, by decide, c1⟩
        · by_cases c2 : C₀ 0 2 = 1
          · exact ⟨2, by decide, c2⟩
          · by_cases c3 : C₀ 0 3 = 1
            · exact ⟨3, by decide, c3⟩
            · exact ⟨4, by decide, by omega⟩
      have hrow_one : ∃ i₁ : Fin 5, i₁ ≠ 0 ∧ C₀ i₁ 0 = 1 := by
        have := hC0_reg.2 0; rw [Fin.sum_univ_five, hC0_00] at this
        have h1 := hC0_le2 1 0; have h2 := hC0_le2 2 0
        have h3 := hC0_le2 3 0; have h4 := hC0_le2 4 0
        by_cases r1 : C₀ 1 0 = 1
        · exact ⟨1, by decide, r1⟩
        · by_cases r2 : C₀ 2 0 = 1
          · exact ⟨2, by decide, r2⟩
          · by_cases r3 : C₀ 3 0 = 1
            · exact ⟨3, by decide, r3⟩
            · exact ⟨4, by decide, by omega⟩
      obtain ⟨j₁, hj₁ne, hj₁eq⟩ := hcol_one
      obtain ⟨i₁, hi₁ne, hi₁eq⟩ := hrow_one
      let σ₁ : Perm (Fin 5) := Equiv.swap 1 i₁
      let τ₁ : Perm (Fin 5) := Equiv.swap 1 j₁
      let C : Matrix (Fin 5) (Fin 5) ℕ := C₀.submatrix σ₁ τ₁
      have hC_reg : IsLineRegular 5 3 C := isLineRegular_submatrix σ₁ τ₁ hC0_reg
      have hC_le2 : ∀ i j, C i j ≤ 2 := fun i j => hC0_le2 (σ₁ i) (τ₁ j)
      have hC_perm : C.permanent = A.permanent := by
        rw [per_submatrix_perm σ₁ τ₁ C₀, per_submatrix_perm σ₀ τ₀ A]
      have hσ1_0 : σ₁ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi₁ne.symm
      have hτ1_0 : τ₁ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hj₁ne.symm
      have hC00 : C 0 0 = 2 := by simp [C, hσ1_0, hτ1_0, hC0_00]
      have hC01 : C 0 1 = 1 := by simp [C, hσ1_0, τ₁, hj₁eq]
      have hC10 : C 1 0 = 1 := by simp [C, σ₁, hτ1_0, hi₁eq]
      have hCr0 : C 0 2 = 0 ∧ C 0 3 = 0 ∧ C 0 4 = 0 := by
        have := hC_reg.1 0; rw [Fin.sum_univ_five, hC00, hC01] at this; omega
      have hCc0 : C 2 0 = 0 ∧ C 3 0 = 0 ∧ C 4 0 = 0 := by
        have := hC_reg.2 0; rw [Fin.sum_univ_five, hC00, hC10] at this; omega
      let M : Matrix (Fin 4) (Fin 4) ℕ :=
        Matrix.of fun i j => C ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
      have hM_le : ∀ i j, M i j ≤ 2 := fun i j => hC_le2 _ _
      have hr0 : ∑ j, M 0 j = 2 := by
        have := hC_reg.1 1; rw [Fin.sum_univ_five, hC10] at this; rw [Fin.sum_univ_four]
        simpa [M] using (by omega : C 1 1 + C 1 2 + C 1 3 + C 1 4 = 2)
      have hr1 : ∑ j, M 1 j = 3 := by
        have := hC_reg.1 2; rw [Fin.sum_univ_five, hCc0.1] at this; rw [Fin.sum_univ_four]
        simpa [M] using (by omega : C 2 1 + C 2 2 + C 2 3 + C 2 4 = 3)
      have hr2 : ∑ j, M 2 j = 3 := by
        have := hC_reg.1 3; rw [Fin.sum_univ_five, hCc0.2.1] at this; rw [Fin.sum_univ_four]
        simpa [M] using (by omega : C 3 1 + C 3 2 + C 3 3 + C 3 4 = 3)
      have hr3 : ∑ j, M 3 j = 3 := by
        have := hC_reg.1 4; rw [Fin.sum_univ_five, hCc0.2.2] at this; rw [Fin.sum_univ_four]
        simpa [M] using (by omega : C 4 1 + C 4 2 + C 4 3 + C 4 4 = 3)
      have hc0 : ∑ i, M i 0 = 2 := by
        have := hC_reg.2 1; rw [Fin.sum_univ_five, hC01] at this; rw [Fin.sum_univ_four]
        simpa [M] using (by omega : C 1 1 + C 2 1 + C 3 1 + C 4 1 = 2)
      have hc1 : ∑ i, M i 1 = 3 := by
        have := hC_reg.2 2; rw [Fin.sum_univ_five, hCr0.1] at this; rw [Fin.sum_univ_four]
        simpa [M] using (by omega : C 1 2 + C 2 2 + C 3 2 + C 4 2 = 3)
      have hc2 : ∑ i, M i 2 = 3 := by
        have := hC_reg.2 3; rw [Fin.sum_univ_five, hCr0.2.1] at this; rw [Fin.sum_univ_four]
        simpa [M] using (by omega : C 1 3 + C 2 3 + C 3 3 + C 4 3 = 3)
      have hc3 : ∑ i, M i 3 = 3 := by
        have := hC_reg.2 4; rw [Fin.sum_univ_five, hCr0.2.2] at this; rw [Fin.sum_univ_four]
        simpa [M] using (by omega : C 1 4 + C 2 4 + C 3 4 + C 4 4 = 3)
      have hle_per : 2 * M.permanent ≤ C.permanent := perm_le_of_filter_fix C (by norm_num) 2 hC00
      have h6 := per4_2333_ge_6 M hM_le hr0 hr1 hr2 hr3 hc0 hc1 hc2 hc3
      rw [← hC_perm]; omega

end Helpers

theorem main : H1 → H2 → OMA.R_minc_integer_regular_minimum_permanent_R1_H2_R1.H2 := by
  intro h1 h2 n k hk3 hkn A hA
  by_cases hk : k = 3
  · subst hk
    by_cases hn5 : n = 5
    · subst hn5; exact solve_n5_k3 A hA
    · exact h1 n (by omega) A hA
  · exact h2 n k (by omega) hkn A hA

end OMA.R_minc_integer_regular_minimum_permanent_R1_H2_R1_H2_R1
