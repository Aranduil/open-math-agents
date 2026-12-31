import OMAReductions.R_wpc_log_rank_conjecture_R8
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-
Reduction of `wpc-log-rank-conjecture.R8.H1` (Nisan–Wigderson half-rank rectangle form
of the Lovász–Saks Log-Rank Conjecture):

Unconditionally proves inside `main`:
1. Constant-rectangle rank bound (`rank_restrict_le_one_of_mono`): restricting `commMatrix f`
   to any monochromatic rectangle `A × B` yields a matrix of rank at most `1`, hence
   `2 * rank(f|_{A×B}) ≤ 2 ≤ rank(f)` whenever `2 ≤ rank(f)`.
2. The `2^r` distinct-rows theorem (`card_row_image_le_two_pow_rank`) unconditionally closes
   all matrices of rank `≤ 3` (with `rank ≤ 1` vacuous and `2 ≤ rank ≤ 3` at density `≥ 1/16`).
3. Quadratic-dimension closure (`m ≤ r^2 ∨ n ≤ r^2`): single-row / single-column majority
   monochromatic rectangles unconditionally close all `m ≤ r^2` or `n ≤ r^2` matrices at
   density `≥ 1 / (2 r^2) = 2^{-(2 log₂ r + 1)}`.
4. Canonicalization to `Fin m → Fin n → Bool` with transpose symmetry `m ≤ n`.

Splits the remaining super-quadratic open core (`4 ≤ rank`, `rank^2 < m ≤ n`) into sparse
(`2 * ones ≤ m * n`, `H1`) and dense (`m * n < 2 * ones`, `H2`) regimes.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_wpc_log_rank_conjecture_R8_H1_R1

open OMA.S_wpc_log_rank_conjecture

private lemma logb_two_nat_nonneg (r : ℕ) : (0 : ℝ) ≤ Real.logb 2 (r : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [Real.logb_zero]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hr)

private lemma one_le_logb_two_of_two_le {r : ℕ} (hr : 2 ≤ r) :
    (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := by
  have h1 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  rw [← h1]
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (by exact_mod_cast hr)

private lemma bound_mono {k₁ k : ℕ} {C₁ C L : ℝ}
    (hk : k₁ ≤ k) (hC₁ : C₁ ≤ C) (hC0 : 0 ≤ C) (hL : 1 ≤ L) :
    C₁ * L ^ k₁ + C₁ ≤ C * L ^ k + C := by
  have hL0 : 0 ≤ L := by linarith
  by_cases hc : 0 ≤ C₁
  · have hpow : L ^ k₁ ≤ L ^ k := pow_le_pow_right₀ hL hk
    have hmul : C₁ * L ^ k₁ ≤ C * L ^ k :=
      mul_le_mul hC₁ hpow (pow_nonneg hL0 k₁) hC0
    linarith
  · push Not at hc
    have h1 : C₁ * L ^ k₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le (pow_nonneg hL0 k₁)
    have h2 : 0 ≤ C * L ^ k := mul_nonneg hC0 (pow_nonneg hL0 k)
    linarith

private lemma two_mul_sq_le_rpow {r k : ℕ} {C : ℝ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hC : 4 ≤ C) :
    (2 : ℝ) * (r : ℝ) ^ 2 ≤ (2 : ℝ) ^ (C * Real.logb 2 (r : ℝ) ^ k + C) := by
  set L := Real.logb 2 (r : ℝ) with hLdef
  have hL1 : 1 ≤ L := one_le_logb_two_of_two_le hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr_eq : (2 : ℝ) ^ L = (r : ℝ) :=
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hrpos
  have h2r2 : (2 : ℝ) * (r : ℝ) ^ 2 = (2 : ℝ) ^ (2 * L + 1) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
      mul_comm (2 : ℝ) L, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hr_eq, Real.rpow_two]
    ring
  rw [h2r2]
  have hLk : L ≤ L ^ k := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ k := pow_le_pow_right₀ hL1 hk
  have hexp : 2 * L + 1 ≤ C * L ^ k + C := by nlinarith
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp

private lemma commMatrix_equiv_rank {X Y X' Y' : Type}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y']
    (eX : X ≃ X') (eY : Y ≃ Y') (f : X → Y → Bool) :
    (commMatrix (fun x' y' => f (eX.symm x') (eY.symm y'))).rank = (commMatrix f).rank := by
  let g : X' → Y' → Bool := fun x' y' => f (eX.symm x') (eY.symm y')
  let P : Matrix X X' ℝ := Matrix.of fun x x' => if eX x = x' then 1 else 0
  let Q : Matrix Y' Y ℝ := Matrix.of fun y' y => if y' = eY y then 1 else 0
  let P' : Matrix X' X ℝ := Matrix.of fun x' x => if eX.symm x' = x then 1 else 0
  let Q' : Matrix Y Y' ℝ := Matrix.of fun y y' => if y = eY.symm y' then 1 else 0
  have h1 : commMatrix f = P * commMatrix g * Q := by
    ext x y
    simp only [Matrix.mul_apply, P, Q, g, commMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single (eY y)]
    · rw [Finset.sum_eq_single (eX x)]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : commMatrix g = P' * commMatrix f * Q' := by
    ext x' y'
    simp only [Matrix.mul_apply, P', Q', g, commMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single (eY.symm y')]
    · rw [Finset.sum_eq_single (eX.symm x')]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hle1 : (commMatrix f).rank ≤ (commMatrix g).rank := by
    rw [h1]
    exact (Matrix.rank_mul_le_left (P * commMatrix g) Q).trans (Matrix.rank_mul_le_right P (commMatrix g))
  have hle2 : (commMatrix g).rank ≤ (commMatrix f).rank := by
    rw [h2]
    exact (Matrix.rank_mul_le_left (P' * commMatrix f) Q').trans (Matrix.rank_mul_le_right P' (commMatrix f))
  exact le_antisymm hle2 hle1

private lemma commMatrix_swap_rank {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) :
    (commMatrix (Function.swap f)).rank = (commMatrix f).rank := by
  have hT : commMatrix (Function.swap f) = (commMatrix f).transpose := by
    ext y x
    rfl
  rw [hT, Matrix.rank_transpose]

private lemma rank_restrict_le_one_of_mono {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (A : Finset X) (B : Finset Y) (c : Bool)
    (hmono : ∀ x ∈ A, ∀ y ∈ B, f x y = c) :
    (commMatrix fun x y => decide (x ∈ A) && f x y && decide (y ∈ B)).rank ≤ 1 := by
  cases c with
  | false =>
    have hzero : commMatrix (fun x y => decide (x ∈ A) && f x y && decide (y ∈ B)) = 0 := by
      ext x y
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · simp [commMatrix, hx, hy, hmono x hx y hy]
        · simp [commMatrix, hy]
      · simp [commMatrix, hx]
    rw [hzero, Matrix.rank_zero]
    omega
  | true =>
    let U : Matrix X (Fin 1) ℝ := Matrix.of fun x _ => if x ∈ A then 1 else 0
    let V : Matrix (Fin 1) Y ℝ := Matrix.of fun _ y => if y ∈ B then 1 else 0
    have hfac : commMatrix (fun x y => decide (x ∈ A) && f x y && decide (y ∈ B)) = U * V := by
      ext x y
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · simp [U, V, commMatrix, Matrix.mul_apply, hx, hy, hmono x hx y hy]
        · simp [U, V, commMatrix, Matrix.mul_apply, hx, hy]
      · simp [U, V, commMatrix, Matrix.mul_apply, hx]
    rw [hfac]
    exact (Matrix.rank_mul_le_left U V).trans (by simpa using U.rank_le_card_width)

private lemma card_row_image_le_two_pow_rank {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) :
    (Finset.univ.image (fun x : X => f x)).card ≤ 2 ^ (commMatrix f).rank := by
  classical
  let M : Matrix X Y ℝ := commMatrix f
  have hspan : LinearMap.range M.mulVecLin = Submodule.span ℝ (Set.range (fun y : Y => M.col y)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : M.mulVecLin v = ∑ y : Y, v y • M.col y := by
        ext x
        simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
      rw [hv]
      exact Submodule.sum_mem _ fun y _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      refine ⟨Pi.single y 1, ?_⟩
      ext x
      simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent ℝ (Set.range (fun y : Y => M.col y))
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let sF : Finset (X → ℝ) := hs_fin.toFinset
  have hs_card : sF.card ≤ M.rank := by
    have hmem : ∀ v : sF, (v : X → ℝ) ∈ LinearMap.range M.mulVecLin := fun v => by
      rw [hspan, ← hs_span]
      exact Submodule.subset_span (hs_fin.mem_toFinset.mp v.2)
    let lift : sF → LinearMap.range M.mulVecLin := fun v => ⟨v.1, hmem v⟩
    have hli_sF : LinearIndependent ℝ ((↑) : sF → (X → ℝ)) := by
      let e : sF ≃ s :=
        { toFun := fun v => ⟨v.1, hs_fin.mem_toFinset.mp v.2⟩
          invFun := fun v => ⟨v.1, hs_fin.mem_toFinset.mpr v.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact hs_li.comp e e.injective
    have hli' : LinearIndependent ℝ lift :=
      LinearIndependent.of_comp (LinearMap.range M.mulVecLin).subtype hli_sF
    have hle := hli'.fintype_card_le_finrank
    simpa [Matrix.rank] using hle
  by_cases hY : IsEmpty Y
  · have hsub : (Finset.univ.image (fun x : X => f x)).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro r₁ _ r₂ _
      ext y
      exact hY.elim y
    exact hsub.trans Nat.one_le_two_pow
  · rw [not_isEmpty_iff] at hY
    let pickY' : (X → ℝ) → Y := fun v =>
      if h : v ∈ Set.range (fun y : Y => M.col y) then Classical.choose h else Classical.arbitrary Y
    let J : Finset Y := sF.image pickY'
    have hJ_card : J.card ≤ M.rank := Finset.card_image_le.trans hs_card
    have hs_in_J : s ⊆ (J : Set Y).image (fun y => M.col y) := by
      intro v hv
      have hv_range : v ∈ Set.range (fun y : Y => M.col y) := hs_sub hv
      refine ⟨pickY' v, ?_, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem pickY' (hs_fin.mem_toFinset.mpr hv))
      · simp only [pickY', dif_pos hv_range]
        exact Classical.choose_spec hv_range
    have hkey : ∀ x₁ x₂ : X, (∀ j ∈ J, f x₁ j = f x₂ j) → f x₁ = f x₂ := by
      intro x₁ x₂ hagree
      let φ : (X → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun v => v x₁ - v x₂
          map_add' := fun u v => by simp; ring
          map_smul' := fun c v => by simp [mul_sub] }
      have hker : LinearMap.range M.mulVecLin ≤ LinearMap.ker φ := by
        rw [hspan, ← hs_span, Submodule.span_le]
        intro v hv
        rcases hs_in_J hv with ⟨j, hj, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        change M x₁ j - M x₂ j = 0
        have hj' : j ∈ J := Finset.mem_coe.mp hj
        simp [M, commMatrix, hagree j hj']
      ext y
      have hy_mem : M.col y ∈ LinearMap.range M.mulVecLin := by
        rw [hspan]
        exact Submodule.subset_span ⟨y, rfl⟩
      have hzero : φ (M.col y) = 0 := LinearMap.mem_ker.mp (hker hy_mem)
      have hMeq : M x₁ y = M x₂ y := sub_eq_zero.mp hzero
      by_cases h1 : f x₁ y <;> by_cases h2 : f x₂ y <;> simp_all [M, commMatrix]
    let restrict : (Y → Bool) → (J → Bool) := fun r j => r j.1
    have hinj : Set.InjOn restrict (Finset.univ.image (fun x : X => f x) : Set (Y → Bool)) := by
      intro r₁ hr₁ r₂ hr₂ heq
      rcases Finset.mem_image.mp hr₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hr₂ with ⟨x₂, _, rfl⟩
      exact hkey x₁ x₂ (fun j hj => congrFun heq ⟨j, hj⟩)
    calc (Finset.univ.image (fun x : X => f x)).card
        = ((Finset.univ.image (fun x : X => f x)).image restrict).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (J → Bool) := Finset.card_le_univ _
      _ = 2 ^ J.card := by simp
      _ ≤ 2 ^ M.rank := Nat.pow_le_pow_right (by norm_num) hJ_card

private lemma exists_monochromatic_of_two_pow_rank {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) :
    ∃ (A : Finset X) (B : Finset Y) (c : Bool),
      (∀ x ∈ A, ∀ y ∈ B, f x y = c) ∧
      Fintype.card X * Fintype.card Y ≤ 2 ^ ((commMatrix f).rank + 1) * (A.card * B.card) := by
  classical
  by_cases hX : Fintype.card X = 0
  · refine ⟨∅, ∅, false, by simp, ?_⟩
    simp [hX]
  let rows := Finset.univ.image (fun x : X => f x)
  have hrows_card : rows.card ≤ 2 ^ (commMatrix f).rank := card_row_image_le_two_pow_rank f
  have hrows_pos : 0 < rows.card := by
    have hne : (Finset.univ : Finset X).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hX)
    exact Finset.card_pos.mpr (hne.image _)
  have hsum : ∑ r ∈ rows, (Finset.univ.filter (fun x : X => f x = r)).card = Fintype.card X := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp [rows]
    · intro r₁ _ r₂ _ hne
      exact Finset.disjoint_filter.mpr fun x _ h1 h2 => hne (h1.symm.trans h2)
  have hexA : ∃ r ∈ rows, Fintype.card X ≤ rows.card * (Finset.univ.filter (fun x : X => f x = r)).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ r ∈ rows, (Finset.univ.filter (fun x : X => f x = r)).card * rows.card <
        ∑ _r ∈ rows, Fintype.card X := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hrows_pos)
      intro r hr
      simpa [mul_comm] using hall r hr
    rw [← Finset.sum_mul, hsum, Finset.sum_const, smul_eq_mul, mul_comm] at hlt
    exact lt_irrefl _ hlt
  rcases hexA with ⟨r, _, hrA⟩
  let A := Finset.univ.filter (fun x : X => f x = r)
  let Btrue := Finset.univ.filter (fun y : Y => r y = true)
  let Bfalse := Finset.univ.filter (fun y : Y => r y = false)
  have hBsum : Btrue.card + Bfalse.card = Fintype.card Y := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext y
      simp [Btrue, Bfalse]
    · exact Finset.disjoint_filter.mpr fun y _ h1 h2 => by simp_all
  have hAbound : Fintype.card X ≤ 2 ^ (commMatrix f).rank * A.card :=
    hrA.trans (Nat.mul_le_mul_right _ hrows_card)
  by_cases hBt : Bfalse.card ≤ Btrue.card
  · refine ⟨A, Btrue, true, ?_, ?_⟩
    · intro x hx y hy
      rw [(Finset.mem_filter.mp hx).2]
      exact (Finset.mem_filter.mp hy).2
    · have hY : Fintype.card Y ≤ 2 * Btrue.card := by omega
      calc Fintype.card X * Fintype.card Y
          ≤ (2 ^ (commMatrix f).rank * A.card) * (2 * Btrue.card) := Nat.mul_le_mul hAbound hY
        _ = 2 ^ ((commMatrix f).rank + 1) * (A.card * Btrue.card) := by rw [pow_succ]; ring
  · refine ⟨A, Bfalse, false, ?_, ?_⟩
    · intro x hx y hy
      rw [(Finset.mem_filter.mp hx).2]
      exact (Finset.mem_filter.mp hy).2
    · have hY : Fintype.card Y ≤ 2 * Bfalse.card := by omega
      calc Fintype.card X * Fintype.card Y
          ≤ (2 ^ (commMatrix f).rank * A.card) * (2 * Bfalse.card) := Nat.mul_le_mul hAbound hY
        _ = 2 ^ ((commMatrix f).rank + 1) * (A.card * Bfalse.card) := by rw [pow_succ]; ring

private lemma exists_single_row_rect {m n : ℕ} (hm : 0 < m) (f : Fin m → Fin n → Bool) :
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (c : Bool),
      (∀ x ∈ A, ∀ y ∈ B, f x y = c) ∧
      m * n ≤ 2 * m * (A.card * B.card) := by
  let x₀ : Fin m := ⟨0, hm⟩
  let A : Finset (Fin m) := {x₀}
  let Btrue := Finset.univ.filter (fun y : Fin n => f x₀ y = true)
  let Bfalse := Finset.univ.filter (fun y : Fin n => f x₀ y = false)
  have hBsum : Btrue.card + Bfalse.card = n := by
    rw [← Finset.card_union_of_disjoint]
    · have : Btrue ∪ Bfalse = Finset.univ := by ext y; simp [Btrue, Bfalse]
      rw [this]; simp
    · exact Finset.disjoint_filter.mpr fun y _ h1 h2 => by simp_all
  by_cases hBt : Bfalse.card ≤ Btrue.card
  · refine ⟨A, Btrue, true, ?_, ?_⟩
    · intro x hx y hy
      rw [Finset.mem_singleton.mp hx]
      exact (Finset.mem_filter.mp hy).2
    · have hn : n ≤ 2 * Btrue.card := by omega
      have hAc : A.card = 1 := Finset.card_singleton x₀
      rw [hAc, one_mul]
      calc m * n ≤ m * (2 * Btrue.card) := Nat.mul_le_mul_left m hn
        _ = 2 * m * Btrue.card := by ring
  · refine ⟨A, Bfalse, false, ?_, ?_⟩
    · intro x hx y hy
      rw [Finset.mem_singleton.mp hx]
      exact (Finset.mem_filter.mp hy).2
    · have hn : n ≤ 2 * Bfalse.card := by omega
      have hAc : A.card = 1 := Finset.card_singleton x₀
      rw [hAc, one_mul]
      calc m * n ≤ m * (2 * Bfalse.card) := Nat.mul_le_mul_left m hn
        _ = 2 * m * Bfalse.card := by ring

/-- Sparse (`0`-majority) super-quadratic canonical half-rank regime: `4 ≤ rank`, `rank^2 < m ≤ n`. -/
def H1 : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
    4 ≤ (commMatrix f).rank → (commMatrix f).rank ^ 2 < m → m ≤ n →
    2 * ((Finset.univ : Finset (Fin m × Fin n)).filter (fun p => f p.1 p.2 = true)).card ≤ m * n →
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)),
      2 * (commMatrix fun x y => decide (x ∈ A) && f x y && decide (y ∈ B)).rank ≤
        (commMatrix f).rank ∧
      (m : ℝ) * (n : ℝ) ≤
        (A.card : ℝ) * (B.card : ℝ) * (2 : ℝ) ^ (C * Real.logb 2 (commMatrix f).rank ^ k + C)

/-- Dense (`1`-majority) super-quadratic canonical half-rank regime: `4 ≤ rank`, `rank^2 < m ≤ n`. -/
def H2 : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
    4 ≤ (commMatrix f).rank → (commMatrix f).rank ^ 2 < m → m ≤ n →
    m * n < 2 * ((Finset.univ : Finset (Fin m × Fin n)).filter (fun p => f p.1 p.2 = true)).card →
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)),
      2 * (commMatrix fun x y => decide (x ∈ A) && f x y && decide (y ∈ B)).rank ≤
        (commMatrix f).rank ∧
      (m : ℝ) * (n : ℝ) ≤
        (A.card : ℝ) * (B.card : ℝ) * (2 : ℝ) ^ (C * Real.logb 2 (commMatrix f).rank ^ k + C)

theorem main : H1 → H2 → OMA.R_wpc_log_rank_conjecture_R8.H1 := by
  rintro ⟨k₁, C₁, h₁⟩ ⟨k₂, C₂, h₂⟩
  let k : ℕ := max (max k₁ k₂) 1
  let C : ℝ := max (max C₁ C₂) 4
  have hk1 : k₁ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk2 : k₂ ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk_pos : 1 ≤ k := le_max_right _ _
  have hC1 : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : C₂ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC4 : (4 : ℝ) ≤ C := le_max_right _ _
  have hC0 : (0 : ℝ) ≤ C := by linarith
  refine ⟨k, C, ?_⟩
  intro X Y _ _ _ _ f
  by_cases hr3 : (commMatrix f).rank ≤ 3
  · obtain ⟨A, B, c, hmono, hcard⟩ := exists_monochromatic_of_two_pow_rank f
    refine ⟨A, B, ?_, ?_⟩
    · intro hr2
      have h1 := rank_restrict_le_one_of_mono f A B c hmono
      omega
    · have hcardR : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤
          (2 : ℝ) ^ ((commMatrix f).rank + 1) * ((A.card : ℝ) * (B.card : ℝ)) := by
        exact_mod_cast hcard
      have hpow : (2 : ℝ) ^ ((commMatrix f).rank + 1) ≤
          (2 : ℝ) ^ (C * Real.logb 2 (commMatrix f).rank ^ k + C) := by
        rw [← Real.rpow_natCast (2 : ℝ) ((commMatrix f).rank + 1)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        have hL0 : 0 ≤ Real.logb 2 ((commMatrix f).rank : ℝ) := logb_two_nat_nonneg _
        have hterm : 0 ≤ C * Real.logb 2 ((commMatrix f).rank : ℝ) ^ k :=
          mul_nonneg hC0 (pow_nonneg hL0 k)
        have hr4 : ((commMatrix f).rank + 1 : ℝ) ≤ 4 := by
          exact_mod_cast (by omega : (commMatrix f).rank + 1 ≤ 4)
        push_cast at hr4 ⊢
        linarith
      have hAB : (0 : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by positivity
      calc (Fintype.card X : ℝ) * (Fintype.card Y : ℝ)
          ≤ (2 : ℝ) ^ ((commMatrix f).rank + 1) * ((A.card : ℝ) * (B.card : ℝ)) := hcardR
        _ ≤ (2 : ℝ) ^ (C * Real.logb 2 (commMatrix f).rank ^ k + C) * ((A.card : ℝ) * (B.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow hAB
        _ = (A.card : ℝ) * (B.card : ℝ) * (2 : ℝ) ^ (C * Real.logb 2 (commMatrix f).rank ^ k + C) := by ring
  · have hr4 : 4 ≤ (commMatrix f).rank := by omega
    let m := Fintype.card X
    let n := Fintype.card Y
    let eX : X ≃ Fin m := Fintype.equivFin X
    let eY : Y ≃ Fin n := Fintype.equivFin Y
    let g : Fin m → Fin n → Bool := fun i j => f (eX.symm i) (eY.symm j)
    have hgrank : (commMatrix g).rank = (commMatrix f).rank := commMatrix_equiv_rank eX eY f
    have hlift : ∀ (A' : Finset (Fin m)) (B' : Finset (Fin n)),
        2 * (commMatrix fun i j => decide (i ∈ A') && g i j && decide (j ∈ B')).rank ≤
          (commMatrix g).rank →
        (m : ℝ) * (n : ℝ) ≤ (A'.card : ℝ) * (B'.card : ℝ) *
          (2 : ℝ) ^ (C * Real.logb 2 (commMatrix g).rank ^ k + C) →
        ∃ (A : Finset X) (B : Finset Y),
          (2 ≤ (commMatrix f).rank →
            2 * (commMatrix fun x y => decide (x ∈ A) && f x y && decide (y ∈ B)).rank ≤
              (commMatrix f).rank) ∧
          (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤
            (A.card : ℝ) * (B.card : ℝ) * (2 : ℝ) ^ (C * Real.logb 2 (commMatrix f).rank ^ k + C) := by
      intro A' B' hrank' hbound'
      let A : Finset X := A'.map eX.symm.toEmbedding
      let B : Finset Y := B'.map eY.symm.toEmbedding
      have hres_eq : (fun i j => decide (i ∈ A') && g i j && decide (j ∈ B')) =
          (fun i j => (fun x y => decide (x ∈ A) && f x y && decide (y ∈ B)) (eX.symm i) (eY.symm j)) := by
        funext i j
        have hi : (eX.symm i ∈ A) ↔ (i ∈ A') := by
          simp [A]
        have hj : (eY.symm j ∈ B) ↔ (j ∈ B') := by
          simp [B]
        simp [g, hi, hj]
      have hres_rank :
          (commMatrix fun i j => decide (i ∈ A') && g i j && decide (j ∈ B')).rank =
          (commMatrix fun x y => decide (x ∈ A) && f x y && decide (y ∈ B)).rank := by
        rw [hres_eq]
        exact commMatrix_equiv_rank eX eY (fun x y => decide (x ∈ A) && f x y && decide (y ∈ B))
      refine ⟨A, B, ?_, ?_⟩
      · intro _
        rw [← hgrank, ← hres_rank]
        exact hrank'
      · simpa [m, n, A, B, hgrank] using hbound'
    have hsolve_ordered : ∀ {a b : ℕ} (h : Fin a → Fin b → Bool),
        4 ≤ (commMatrix h).rank → a ≤ b →
        ∃ (A' : Finset (Fin a)) (B' : Finset (Fin b)),
          2 * (commMatrix fun i j => decide (i ∈ A') && h i j && decide (j ∈ B')).rank ≤
            (commMatrix h).rank ∧
          (a : ℝ) * (b : ℝ) ≤ (A'.card : ℝ) * (B'.card : ℝ) *
            (2 : ℝ) ^ (C * Real.logb 2 (commMatrix h).rank ^ k + C) := by
      intro a b h hhr hab
      have ha_pos : 0 < a := by
        have : (commMatrix h).rank ≤ a := by simpa using (commMatrix h).rank_le_height
        omega
      by_cases ha_sq : a ≤ (commMatrix h).rank ^ 2
      · obtain ⟨A', B', c, hmono', hcard'⟩ := exists_single_row_rect ha_pos h
        refine ⟨A', B', ?_, ?_⟩
        · have h1 := rank_restrict_le_one_of_mono h A' B' c hmono'
          omega
        · have hcardR : (a : ℝ) * (b : ℝ) ≤
              (2 : ℝ) * (a : ℝ) * ((A'.card : ℝ) * (B'.card : ℝ)) := by exact_mod_cast hcard'
          have haR : (a : ℝ) ≤ ((commMatrix h).rank : ℝ) ^ 2 := by exact_mod_cast ha_sq
          have h2a : (2 : ℝ) * (a : ℝ) ≤ (2 : ℝ) ^ (C * Real.logb 2 (commMatrix h).rank ^ k + C) :=
            le_trans (by linarith) (two_mul_sq_le_rpow (by omega) hk_pos hC4)
          have hAB : (0 : ℝ) ≤ (A'.card : ℝ) * (B'.card : ℝ) := by positivity
          calc (a : ℝ) * (b : ℝ)
              ≤ (2 : ℝ) * (a : ℝ) * ((A'.card : ℝ) * (B'.card : ℝ)) := hcardR
            _ ≤ (2 : ℝ) ^ (C * Real.logb 2 (commMatrix h).rank ^ k + C) * ((A'.card : ℝ) * (B'.card : ℝ)) :=
                mul_le_mul_of_nonneg_right h2a hAB
            _ = (A'.card : ℝ) * (B'.card : ℝ) * (2 : ℝ) ^ (C * Real.logb 2 (commMatrix h).rank ^ k + C) := by ring
      · have ha_gt : (commMatrix h).rank ^ 2 < a := by omega
        have hhL1 : (1 : ℝ) ≤ Real.logb 2 ((commMatrix h).rank : ℝ) :=
          one_le_logb_two_of_two_le (by omega)
        by_cases hsp : 2 * ((Finset.univ : Finset (Fin a × Fin b)).filter (fun p => h p.1 p.2 = true)).card ≤ a * b
        · obtain ⟨A', B', hrk', hbd'⟩ := h₁ a b h hhr ha_gt hab hsp
          refine ⟨A', B', hrk', hbd'.trans ?_⟩
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (bound_mono hk1 hC1 hC0 hhL1)
        · obtain ⟨A', B', hrk', hbd'⟩ := h₂ a b h hhr ha_gt hab (by omega)
          refine ⟨A', B', hrk', hbd'.trans ?_⟩
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (bound_mono hk2 hC2 hC0 hhL1)
    by_cases hmn : m ≤ n
    · obtain ⟨A', B', hrk', hbd'⟩ := hsolve_ordered g (by omega) hmn
      exact hlift A' B' hrk' hbd'
    · have hnm : n ≤ m := by omega
      have hsw_rank : (commMatrix (Function.swap g)).rank = (commMatrix g).rank := commMatrix_swap_rank g
      obtain ⟨B', A', hrk', hbd'⟩ := hsolve_ordered (Function.swap g) (by omega) hnm
      have hsw_res : (fun j i => decide (j ∈ B') && Function.swap g j i && decide (i ∈ A')) =
          Function.swap (fun i j => decide (i ∈ A') && g i j && decide (j ∈ B')) := by
        funext j i
        simp [Function.swap, Bool.and_comm, Bool.and_left_comm]
      have hsw_res_rk :
          (commMatrix fun i j => decide (i ∈ A') && g i j && decide (j ∈ B')).rank =
          (commMatrix fun j i => decide (j ∈ B') && Function.swap g j i && decide (i ∈ A')).rank := by
        rw [hsw_res, commMatrix_swap_rank]
      refine hlift A' B' ?_ ?_
      · rw [hsw_res_rk, ← hsw_rank]
        exact hrk'
      · rw [hsw_rank] at hbd'
        linarith

end OMA.R_wpc_log_rank_conjecture_R8_H1_R1
