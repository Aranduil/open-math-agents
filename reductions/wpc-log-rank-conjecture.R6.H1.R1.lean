import OMAReductions.R_wpc_log_rank_conjecture_R6
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-
Reduction of `wpc-log-rank-conjecture.R6.H1` (one-sided `1`-rectangle cover form of the
Lovász–Saks Log-Rank Conjecture):

Unconditionally proves inside `main`:
1. The `2^r` distinct-rows theorem (`card_row_image_le_two_pow_rank`) and exact twin-row /
   twin-column quotient (`exists_twin_free_quotient`), reducing arbitrary `f : X → Y → Bool`
   to a twin-free matrix `g : Fin m → Fin n → Bool` with `m, n ≤ 2^rank`, preserving
   `(commMatrix g).rank = (commMatrix f).rank` and lifting any `1`-rectangle cover without
   increasing cardinality.
2. Unconditional `rank ≤ 3` closure via single-row `1`-rectangle covers (`m ≤ 2^rank ≤ 8`).
3. Unconditional quadratic-dimension closure (`m ≤ rank^2 ∨ n ≤ rank^2`) via single-row /
   single-column `1`-rectangle covers (`min m n ≤ rank^2 = 2^(2 log₂ rank)`).
4. Transpose symmetry normalization `m ≤ n`.

Splits the remaining twin-free super-quadratic open core (`4 ≤ rank`, `rank^2 < m ≤ n ≤ 2^rank`)
into sparse (`2 * ones ≤ m * n`, `H1`) and dense (`m * n < 2 * ones`, `H2`) regimes.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_wpc_log_rank_conjecture_R6_H1_R1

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

private lemma sq_le_rpow {r k : ℕ} {C : ℝ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hC : 4 ≤ C) :
    (r : ℝ) ^ 2 ≤ (2 : ℝ) ^ (C * Real.logb 2 (r : ℝ) ^ k + C) := by
  set L := Real.logb 2 (r : ℝ) with hLdef
  have hL1 : 1 ≤ L := one_le_logb_two_of_two_le hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr_eq : (2 : ℝ) ^ L = (r : ℝ) :=
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hrpos
  have hr2 : (r : ℝ) ^ 2 = (2 : ℝ) ^ (2 * L) := by
    rw [mul_comm (2 : ℝ) L, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hr_eq, Real.rpow_two]
  rw [hr2]
  have hLk : L ≤ L ^ k := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ k := pow_le_pow_right₀ hL1 hk
  have hexp : 2 * L ≤ C * L ^ k + C := by nlinarith
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp

private lemma commMatrix_swap_rank {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) :
    (commMatrix (Function.swap f)).rank = (commMatrix f).rank := by
  have hT : commMatrix (Function.swap f) = (commMatrix f).transpose := by
    ext y x
    rfl
  rw [hT, Matrix.rank_transpose]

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

private lemma exists_row_quotient {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) :
    ∃ (m : ℕ) (g : Fin m → Y → Bool) (π : X → Fin m),
      (∀ x y, f x y = g (π x) y) ∧
      Function.Injective g ∧
      (commMatrix g).rank = (commMatrix f).rank ∧
      m ≤ 2 ^ (commMatrix f).rank := by
  classical
  let rows : Finset (Y → Bool) := Finset.univ.image (fun x : X => f x)
  let m : ℕ := rows.card
  let e : {r // r ∈ rows} ≃ Fin m := rows.equivFin
  let π : X → Fin m := fun x => e ⟨f x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  let ι : Fin m → X := fun i =>
    Classical.choose (Finset.mem_image.mp (e.symm i).2)
  have hι : ∀ i : Fin m, f (ι i) = (e.symm i).1 := fun i =>
    (Classical.choose_spec (Finset.mem_image.mp (e.symm i).2)).2
  let g : Fin m → Y → Bool := fun i y => f (ι i) y
  have hfac : ∀ x y, f x y = g (π x) y := by
    intro x y
    change f x y = f (ι (π x)) y
    have hrow : f (ι (π x)) = f x := by
      rw [hι (π x)]
      simp [π]
    rw [hrow]
  have hinj : Function.Injective g := by
    intro i₁ i₂ heq
    have h1 : (e.symm i₁).1 = (e.symm i₂).1 := by
      rw [← hι i₁, ← hι i₂]
      exact heq
    exact e.symm.injective (Subtype.ext h1)
  have hrank : (commMatrix g).rank = (commMatrix f).rank := by
    let P : Matrix X (Fin m) ℝ := Matrix.of fun x i => if π x = i then 1 else 0
    let P' : Matrix (Fin m) X ℝ := Matrix.of fun i x => if ι i = x then 1 else 0
    have hM1 : commMatrix f = P * commMatrix g := by
      ext x y
      simp only [Matrix.mul_apply, P, Matrix.of_apply, commMatrix]
      rw [Finset.sum_eq_single (π x)]
      · simp [hfac x y]
      · intro i _ hi
        simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hM2 : commMatrix g = P' * commMatrix f := by
      ext i y
      simp only [Matrix.mul_apply, P', Matrix.of_apply, commMatrix]
      rw [Finset.sum_eq_single (ι i)]
      · simp [g]
      · intro x _ hx
        simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hle1 : (commMatrix f).rank ≤ (commMatrix g).rank := by
      rw [hM1]
      exact Matrix.rank_mul_le_right P (commMatrix g)
    have hle2 : (commMatrix g).rank ≤ (commMatrix f).rank := by
      rw [hM2]
      exact Matrix.rank_mul_le_right P' (commMatrix f)
    exact le_antisymm hle2 hle1
  exact ⟨m, g, π, hfac, hinj, hrank, card_row_image_le_two_pow_rank f⟩

private lemma exists_twin_free_quotient {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) :
    ∃ (m n : ℕ) (g : Fin m → Fin n → Bool) (πX : X → Fin m) (πY : Y → Fin n),
      (∀ x y, f x y = g (πX x) (πY y)) ∧
      Function.Injective g ∧
      Function.Injective (Function.swap g) ∧
      (commMatrix g).rank = (commMatrix f).rank ∧
      m ≤ 2 ^ (commMatrix g).rank ∧
      n ≤ 2 ^ (commMatrix g).rank := by
  obtain ⟨m, f₁, πX, hfac1, hinj1, hrk1, hm⟩ := exists_row_quotient f
  obtain ⟨n, f₂, πY, hfac2, hinj2, hrk2, hn⟩ := exists_row_quotient (Function.swap f₁)
  let g : Fin m → Fin n → Bool := Function.swap f₂
  have hfac : ∀ x y, f x y = g (πX x) (πY y) := by
    intro x y
    rw [hfac1 x y]
    exact hfac2 y (πX x)
  have hsw_eq : Function.swap g = f₂ := rfl
  have hinj_col : Function.Injective (Function.swap g) := hinj2
  have hinj_row : Function.Injective g := by
    intro i₁ i₂ heq
    apply hinj1
    funext y
    change Function.swap f₁ y i₁ = Function.swap f₁ y i₂
    rw [hfac2 y i₁, hfac2 y i₂]
    exact congrFun heq (πY y)
  have hrk : (commMatrix g).rank = (commMatrix f).rank := by
    calc (commMatrix g).rank
        = (commMatrix (Function.swap g)).rank := (commMatrix_swap_rank g).symm
      _ = (commMatrix f₂).rank := by rw [hsw_eq]
      _ = (commMatrix (Function.swap f₁)).rank := hrk2
      _ = (commMatrix f₁).rank := commMatrix_swap_rank f₁
      _ = (commMatrix f).rank := hrk1
  have hn' : n ≤ 2 ^ (commMatrix g).rank := by
    rw [hrk, ← hrk1, ← commMatrix_swap_rank f₁]
    exact hn
  exact ⟨m, n, g, πX, πY, hfac, hinj_row, hinj_col, hrk, by rwa [hrk], hn'⟩

private lemma exists_row_one_cover {m n : ℕ} (g : Fin m → Fin n → Bool) :
    ∃ W : Finset (Finset (Fin m) × Finset (Fin n)),
      (∀ S ∈ W, ∀ i ∈ S.1, ∀ j ∈ S.2, g i j = true) ∧
      (∀ i j, g i j = true → ∃ S ∈ W, i ∈ S.1 ∧ j ∈ S.2) ∧
      W.card ≤ m := by
  let W : Finset (Finset (Fin m) × Finset (Fin n)) :=
    Finset.univ.image (fun i : Fin m => ({i}, Finset.univ.filter (fun j : Fin n => g i j = true)))
  refine ⟨W, ?_, ?_, ?_⟩
  · intro S hS i hi j hj
    rcases Finset.mem_image.mp hS with ⟨i₀, _, rfl⟩
    have hi0 : i = i₀ := Finset.mem_singleton.mp hi
    rw [hi0]
    exact (Finset.mem_filter.mp hj).2
  · intro i j hij
    refine ⟨({i}, Finset.univ.filter (fun j' : Fin n => g i j' = true)),
      Finset.mem_image_of_mem _ (Finset.mem_univ i), Finset.mem_singleton_self i, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩
  · exact Finset.card_image_le.trans (by simp)

/-- Sparse twin-free super-quadratic canonical `1`-cover regime: `4 ≤ rank`, `rank^2 < m ≤ n ≤ 2^rank`. -/
def H1 : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
    Function.Injective f → Function.Injective (Function.swap f) →
    4 ≤ (commMatrix f).rank → (commMatrix f).rank ^ 2 < m → m ≤ n → n ≤ 2 ^ (commMatrix f).rank →
    2 * ((Finset.univ : Finset (Fin m × Fin n)).filter (fun p => f p.1 p.2 = true)).card ≤ m * n →
    ∃ W : Finset (Finset (Fin m) × Finset (Fin n)),
      (∀ S ∈ W, ∀ x ∈ S.1, ∀ y ∈ S.2, f x y = true) ∧
      (∀ x y, f x y = true → ∃ S ∈ W, x ∈ S.1 ∧ y ∈ S.2) ∧
      (W.card : ℝ) ≤ (2 : ℝ) ^ (C * Real.logb 2 (commMatrix f).rank ^ k + C)

/-- Dense twin-free super-quadratic canonical `1`-cover regime: `4 ≤ rank`, `rank^2 < m ≤ n ≤ 2^rank`. -/
def H2 : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
    Function.Injective f → Function.Injective (Function.swap f) →
    4 ≤ (commMatrix f).rank → (commMatrix f).rank ^ 2 < m → m ≤ n → n ≤ 2 ^ (commMatrix f).rank →
    m * n < 2 * ((Finset.univ : Finset (Fin m × Fin n)).filter (fun p => f p.1 p.2 = true)).card →
    ∃ W : Finset (Finset (Fin m) × Finset (Fin n)),
      (∀ S ∈ W, ∀ x ∈ S.1, ∀ y ∈ S.2, f x y = true) ∧
      (∀ x y, f x y = true → ∃ S ∈ W, x ∈ S.1 ∧ y ∈ S.2) ∧
      (W.card : ℝ) ≤ (2 : ℝ) ^ (C * Real.logb 2 (commMatrix f).rank ^ k + C)

theorem main : H1 → H2 → OMA.R_wpc_log_rank_conjecture_R6.H1 := by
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
  obtain ⟨m, n, g, πX, πY, hfac, hinj_r, hinj_c, hgrank, hm_le, hn_le⟩ := exists_twin_free_quotient f
  have hlift : ∀ W' : Finset (Finset (Fin m) × Finset (Fin n)),
      (∀ S ∈ W', ∀ i ∈ S.1, ∀ j ∈ S.2, g i j = true) →
      (∀ i j, g i j = true → ∃ S ∈ W', i ∈ S.1 ∧ j ∈ S.2) →
      (W'.card : ℝ) ≤ (2 : ℝ) ^ (C * Real.logb 2 (commMatrix g).rank ^ k + C) →
      ∃ W : Finset (Finset X × Finset Y),
        (∀ S ∈ W, ∀ x ∈ S.1, ∀ y ∈ S.2, f x y = true) ∧
        (∀ x y, f x y = true → ∃ S ∈ W, x ∈ S.1 ∧ y ∈ S.2) ∧
        (W.card : ℝ) ≤ (2 : ℝ) ^ (C * Real.logb 2 (commMatrix f).rank ^ k + C) := by
    intro W' hmono' hcov' hbd'
    let liftR : Finset (Fin m) × Finset (Fin n) → Finset X × Finset Y :=
      fun S => (Finset.univ.filter (fun x => πX x ∈ S.1), Finset.univ.filter (fun y => πY y ∈ S.2))
    refine ⟨W'.image liftR, ?_, ?_, ?_⟩
    · intro S hS x hx y hy
      rcases Finset.mem_image.mp hS with ⟨S', hS', rfl⟩
      rw [hfac x y]
      exact hmono' S' hS' (πX x) (Finset.mem_filter.mp hx).2 (πY y) (Finset.mem_filter.mp hy).2
    · intro x y hxy
      rw [hfac x y] at hxy
      obtain ⟨S', hS', hx', hy'⟩ := hcov' (πX x) (πY y) hxy
      refine ⟨liftR S', Finset.mem_image_of_mem liftR hS',
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy'⟩⟩
    · have hcle : ((W'.image liftR).card : ℝ) ≤ (W'.card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      rw [← hgrank]
      exact hcle.trans hbd'
  by_cases hr3 : (commMatrix g).rank ≤ 3
  · obtain ⟨W', hmono', hcov', hWc⟩ := exists_row_one_cover g
    refine hlift W' hmono' hcov' ?_
    have hWle : W'.card ≤ 2 ^ (commMatrix g).rank := hWc.trans hm_le
    have hWR : (W'.card : ℝ) ≤ (2 : ℝ) ^ (commMatrix g).rank := by exact_mod_cast hWle
    refine hWR.trans ?_
    rw [← Real.rpow_natCast (2 : ℝ) (commMatrix g).rank]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    have hL0 : 0 ≤ Real.logb 2 ((commMatrix g).rank : ℝ) := logb_two_nat_nonneg _
    have hterm : 0 ≤ C * Real.logb 2 ((commMatrix g).rank : ℝ) ^ k :=
      mul_nonneg hC0 (pow_nonneg hL0 k)
    have hr3R : ((commMatrix g).rank : ℝ) ≤ 3 := by exact_mod_cast hr3
    linarith
  · have hsolve_ordered : ∀ {a b : ℕ} (h : Fin a → Fin b → Bool),
        Function.Injective h → Function.Injective (Function.swap h) →
        4 ≤ (commMatrix h).rank → a ≤ b → b ≤ 2 ^ (commMatrix h).rank →
        ∃ W' : Finset (Finset (Fin a) × Finset (Fin b)),
          (∀ S ∈ W', ∀ i ∈ S.1, ∀ j ∈ S.2, h i j = true) ∧
          (∀ i j, h i j = true → ∃ S ∈ W', i ∈ S.1 ∧ j ∈ S.2) ∧
          (W'.card : ℝ) ≤ (2 : ℝ) ^ (C * Real.logb 2 (commMatrix h).rank ^ k + C) := by
      intro a b h hir hic hhr hab hb2
      by_cases ha_sq : a ≤ (commMatrix h).rank ^ 2
      · obtain ⟨W', hmono', hcov', hWc⟩ := exists_row_one_cover h
        refine ⟨W', hmono', hcov', ?_⟩
        have hWR : (W'.card : ℝ) ≤ ((commMatrix h).rank : ℝ) ^ 2 := by
          exact_mod_cast (hWc.trans ha_sq)
        exact hWR.trans (sq_le_rpow (by omega) hk_pos hC4)
      · have ha_gt : (commMatrix h).rank ^ 2 < a := by omega
        have hhL1 : (1 : ℝ) ≤ Real.logb 2 ((commMatrix h).rank : ℝ) :=
          one_le_logb_two_of_two_le (by omega)
        by_cases hsp : 2 * ((Finset.univ : Finset (Fin a × Fin b)).filter (fun p => h p.1 p.2 = true)).card ≤ a * b
        · obtain ⟨W', hmono', hcov', hbd'⟩ := h₁ a b h hir hic hhr ha_gt hab hb2 hsp
          refine ⟨W', hmono', hcov', hbd'.trans ?_⟩
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (bound_mono hk1 hC1 hC0 hhL1)
        · obtain ⟨W', hmono', hcov', hbd'⟩ := h₂ a b h hir hic hhr ha_gt hab hb2 (by omega)
          refine ⟨W', hmono', hcov', hbd'.trans ?_⟩
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (bound_mono hk2 hC2 hC0 hhL1)
    by_cases hmn : m ≤ n
    · obtain ⟨W', hmono', hcov', hbd'⟩ := hsolve_ordered g hinj_r hinj_c (by omega) hmn hn_le
      exact hlift W' hmono' hcov' hbd'
    · have hnm : n ≤ m := by omega
      have hsw_rank : (commMatrix (Function.swap g)).rank = (commMatrix g).rank := commMatrix_swap_rank g
      obtain ⟨W', hmono', hcov', hbd'⟩ :=
        hsolve_ordered (Function.swap g) hinj_c hinj_r (by omega) hnm (by rwa [hsw_rank])
      let swapR : Finset (Fin n) × Finset (Fin m) → Finset (Fin m) × Finset (Fin n) :=
        fun S => (S.2, S.1)
      refine hlift (W'.image swapR) ?_ ?_ ?_
      · intro S hS i hi j hj
        rcases Finset.mem_image.mp hS with ⟨S', hS', rfl⟩
        exact hmono' S' hS' j hj i hi
      · intro i j hij
        obtain ⟨S', hS', hj', hi'⟩ := hcov' j i hij
        exact ⟨swapR S', Finset.mem_image_of_mem swapR hS', hi', hj'⟩
      · have hcle : ((W'.image swapR).card : ℝ) ≤ (W'.card : ℝ) := by
          exact_mod_cast Finset.card_image_le
        rw [hsw_rank] at hbd'
        exact hcle.trans hbd'

end OMA.R_wpc_log_rank_conjecture_R6_H1_R1
