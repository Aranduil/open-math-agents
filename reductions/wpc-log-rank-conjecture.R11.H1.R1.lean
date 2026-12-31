import OMAReductions.R_wpc_log_rank_conjecture_R11
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-
Reduction of `wpc-log-rank-conjecture.R11.H1` (public-coin randomized log-rank form of the
Lovász–Saks Log-Rank Conjecture):

Unconditionally proves inside `main`:
1. The `2^r` distinct-rows theorem (`card_row_image_le_two_pow_rank`) and exact twin-row /
   twin-column quotient (`exists_twin_free_quotient`), reducing arbitrary `f : X → Y → Bool`
   to a twin-free matrix `g : Fin m → Fin n → Bool` with `m, n ≤ 2^rank`, preserving
   `(commMatrix g).rank = (commMatrix f).rank` and pulling back any protocol distribution
   along `(πX, πY)` with identical depths and exact error counts.
2. Explicit deterministic binary-tree protocol (`aliceSend`) of depth `d + 1` with zero
   error whenever `m ≤ 2^d`, unconditionally closing:
   - all matrices of rank `≤ 3` (`m ≤ 2^rank`, depth `≤ 4`), and
   - all quadratic-dimension matrices (`m ≤ rank^2 ∨ n ≤ rank^2`, depth `≤ ⌈2 log₂ rank⌉ + 1 ≤ 2 log₂ rank + 2`).
3. Exact protocol-swap symmetry (`Protocol.swap`) normalizing `m ≤ n`.

Splits the remaining twin-free super-quadratic open core (`4 ≤ rank`, `rank^2 < m ≤ n ≤ 2^rank`)
into sparse (`2 * ones ≤ m * n`, `H1`) and dense (`m * n < 2 * ones`, `H2`) regimes.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_wpc_log_rank_conjecture_R11_H1_R1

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

private def pullProtocol {X Y X' Y' : Type} (πX : X → X') (πY : Y → Y') :
    Protocol X' Y' → Protocol X Y
  | Protocol.leaf b => Protocol.leaf b
  | Protocol.alice a p q =>
      Protocol.alice (fun x => a (πX x)) (pullProtocol πX πY p) (pullProtocol πX πY q)
  | Protocol.bob b p q =>
      Protocol.bob (fun y => b (πY y)) (pullProtocol πX πY p) (pullProtocol πX πY q)

private lemma pullProtocol_depth {X Y X' Y' : Type} (πX : X → X') (πY : Y → Y') :
    ∀ P : Protocol X' Y', (pullProtocol πX πY P).depth = P.depth
  | Protocol.leaf _ => rfl
  | Protocol.alice _ p q => by
      simp [pullProtocol, Protocol.depth, pullProtocol_depth πX πY p, pullProtocol_depth πX πY q]
  | Protocol.bob _ p q => by
      simp [pullProtocol, Protocol.depth, pullProtocol_depth πX πY p, pullProtocol_depth πX πY q]

private lemma pullProtocol_eval {X Y X' Y' : Type} (πX : X → X') (πY : Y → Y') :
    ∀ (P : Protocol X' Y') (x : X) (y : Y),
      (pullProtocol πX πY P).eval x y = P.eval (πX x) (πY y)
  | Protocol.leaf _, _, _ => rfl
  | Protocol.alice a p q, x, y => by
      simp [pullProtocol, Protocol.eval, pullProtocol_eval πX πY p, pullProtocol_eval πX πY q]
  | Protocol.bob b p q, x, y => by
      simp [pullProtocol, Protocol.eval, pullProtocol_eval πX πY p, pullProtocol_eval πX πY q]

private def swapProtocol {X Y : Type} : Protocol X Y → Protocol Y X
  | Protocol.leaf b => Protocol.leaf b
  | Protocol.alice a p q => Protocol.bob a (swapProtocol p) (swapProtocol q)
  | Protocol.bob b p q => Protocol.alice b (swapProtocol p) (swapProtocol q)

private lemma swapProtocol_depth {X Y : Type} : ∀ P : Protocol X Y, (swapProtocol P).depth = P.depth
  | Protocol.leaf _ => rfl
  | Protocol.alice _ p q => by
      simp [swapProtocol, Protocol.depth, swapProtocol_depth p, swapProtocol_depth q]
  | Protocol.bob _ p q => by
      simp [swapProtocol, Protocol.depth, swapProtocol_depth p, swapProtocol_depth q]

private lemma swapProtocol_eval {X Y : Type} :
    ∀ (P : Protocol X Y) (y : Y) (x : X), (swapProtocol P).eval y x = P.eval x y
  | Protocol.leaf _, _, _ => rfl
  | Protocol.alice _ p q, y, x => by
      simp [swapProtocol, Protocol.eval, swapProtocol_eval p, swapProtocol_eval q]
  | Protocol.bob _ p q, y, x => by
      simp [swapProtocol, Protocol.eval, swapProtocol_eval p, swapProtocol_eval q]

private def aliceSend {m n : ℕ} (g : Fin m → Fin n → Bool) :
    ℕ → ℕ → Protocol (Fin m) (Fin n)
  | 0, offset =>
      Protocol.bob (fun y => if h : offset < m then g ⟨offset, h⟩ y else false)
        (Protocol.leaf false) (Protocol.leaf true)
  | d + 1, offset =>
      Protocol.alice (fun x => decide (offset + 2 ^ d ≤ x.val))
        (aliceSend g d offset)
        (aliceSend g d (offset + 2 ^ d))

private lemma aliceSend_depth {m n : ℕ} (g : Fin m → Fin n → Bool) :
    ∀ d offset : ℕ, (aliceSend g d offset).depth = d + 1
  | 0, _ => rfl
  | d + 1, offset => by
      simp [aliceSend, Protocol.depth, aliceSend_depth g d offset, aliceSend_depth g d (offset + 2 ^ d)]

private lemma aliceSend_eval {m n : ℕ} (g : Fin m → Fin n → Bool) :
    ∀ (d offset : ℕ) (x : Fin m) (y : Fin n),
      offset ≤ x.val → x.val < offset + 2 ^ d →
      (aliceSend g d offset).eval x y = g x y
  | 0, offset, x, y, hlo, hhi => by
      have hx : x.val = offset := by simp at hhi; omega
      have hlt : offset < m := hx ▸ x.isLt
      have hfin : (⟨offset, hlt⟩ : Fin m) = x := Fin.ext hx.symm
      simp [aliceSend, Protocol.eval, hlt, hfin]
  | d + 1, offset, x, y, hlo, hhi => by
      simp only [aliceSend, Protocol.eval, decide_eq_true_eq]
      by_cases hge : offset + 2 ^ d ≤ x.val
      · rw [if_pos hge]
        apply aliceSend_eval g d (offset + 2 ^ d) x y hge
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        omega
      · rw [if_neg hge]
        exact aliceSend_eval g d offset x y hlo (by omega)

/-- Sparse twin-free super-quadratic canonical public-coin regime: `4 ≤ rank`, `rank^2 < m ≤ n ≤ 2^rank`. -/
def H1 : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
    Function.Injective f → Function.Injective (Function.swap f) →
    4 ≤ (commMatrix f).rank → (commMatrix f).rank ^ 2 < m → m ≤ n → n ≤ 2 ^ (commMatrix f).rank →
    2 * ((Finset.univ : Finset (Fin m × Fin n)).filter (fun p => f p.1 p.2 = true)).card ≤ m * n →
    ∃ L : List (Protocol (Fin m) (Fin n)), L ≠ [] ∧
      (∀ P ∈ L, (P.depth : ℝ) ≤ C * Real.logb 2 (commMatrix f).rank ^ k + C) ∧
      ∀ x y, 3 * L.countP (fun P => P.eval x y != f x y) ≤ L.length

/-- Dense twin-free super-quadratic canonical public-coin regime: `4 ≤ rank`, `rank^2 < m ≤ n ≤ 2^rank`. -/
def H2 : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
    Function.Injective f → Function.Injective (Function.swap f) →
    4 ≤ (commMatrix f).rank → (commMatrix f).rank ^ 2 < m → m ≤ n → n ≤ 2 ^ (commMatrix f).rank →
    m * n < 2 * ((Finset.univ : Finset (Fin m × Fin n)).filter (fun p => f p.1 p.2 = true)).card →
    ∃ L : List (Protocol (Fin m) (Fin n)), L ≠ [] ∧
      (∀ P ∈ L, (P.depth : ℝ) ≤ C * Real.logb 2 (commMatrix f).rank ^ k + C) ∧
      ∀ x y, 3 * L.countP (fun P => P.eval x y != f x y) ≤ L.length

theorem main : H1 → H2 → OMA.R_wpc_log_rank_conjecture_R11.H1 := by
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
  have hlift : ∀ L' : List (Protocol (Fin m) (Fin n)),
      L' ≠ [] →
      (∀ P ∈ L', (P.depth : ℝ) ≤ C * Real.logb 2 (commMatrix g).rank ^ k + C) →
      (∀ i j, 3 * L'.countP (fun P => P.eval i j != g i j) ≤ L'.length) →
      ∃ L : List (Protocol X Y), L ≠ [] ∧
        (∀ P ∈ L, (P.depth : ℝ) ≤ C * Real.logb 2 (commMatrix f).rank ^ k + C) ∧
        ∀ x y, 3 * L.countP (fun P => P.eval x y != f x y) ≤ L.length := by
    intro L' hne' hdep' herr'
    refine ⟨L'.map (pullProtocol πX πY), by simpa using hne', ?_, ?_⟩
    · intro P hP
      rcases List.mem_map.mp hP with ⟨P', hP', rfl⟩
      rw [pullProtocol_depth, ← hgrank]
      exact hdep' P' hP'
    · intro x y
      rw [List.length_map, List.countP_map]
      have hfn : ((fun P : Protocol X Y => P.eval x y != f x y) ∘ pullProtocol πX πY) =
          (fun P' : Protocol (Fin m) (Fin n) => P'.eval (πX x) (πY y) != g (πX x) (πY y)) := by
        funext P'
        simp [pullProtocol_eval, hfac x y]
      rw [hfn]
      exact herr' (πX x) (πY y)
  by_cases hr3 : (commMatrix g).rank ≤ 3
  · let P₀ : Protocol (Fin m) (Fin n) := aliceSend g (commMatrix g).rank 0
    refine hlift [P₀] (by simp) ?_ ?_
    · intro P hP
      rw [List.mem_singleton.mp hP, aliceSend_depth]
      have hL0 : 0 ≤ Real.logb 2 ((commMatrix g).rank : ℝ) := logb_two_nat_nonneg _
      have hterm : 0 ≤ C * Real.logb 2 ((commMatrix g).rank : ℝ) ^ k :=
        mul_nonneg hC0 (pow_nonneg hL0 k)
      have hr4R : (((commMatrix g).rank + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : (commMatrix g).rank + 1 ≤ 4)
      linarith
    · intro i j
      have hev : P₀.eval i j = g i j :=
        aliceSend_eval g (commMatrix g).rank 0 i j (Nat.zero_le _) (by simpa using lt_of_lt_of_le i.isLt hm_le)
      simp [hev]
  · have hsolve_ordered : ∀ {a b : ℕ} (h : Fin a → Fin b → Bool),
        Function.Injective h → Function.Injective (Function.swap h) →
        4 ≤ (commMatrix h).rank → a ≤ b → b ≤ 2 ^ (commMatrix h).rank →
        ∃ L' : List (Protocol (Fin a) (Fin b)), L' ≠ [] ∧
          (∀ P ∈ L', (P.depth : ℝ) ≤ C * Real.logb 2 (commMatrix h).rank ^ k + C) ∧
          ∀ i j, 3 * L'.countP (fun P => P.eval i j != h i j) ≤ L'.length := by
      intro a b h hir hic hhr hab hb2
      have hhL1 : (1 : ℝ) ≤ Real.logb 2 ((commMatrix h).rank : ℝ) :=
        one_le_logb_two_of_two_le (by omega)
      by_cases ha_sq : a ≤ (commMatrix h).rank ^ 2
      · let d : ℕ := ⌈2 * Real.logb 2 ((commMatrix h).rank : ℝ)⌉₊
        have hd_pow : a ≤ 2 ^ d := by
          have haR : (a : ℝ) ≤ ((commMatrix h).rank : ℝ) ^ 2 := by exact_mod_cast ha_sq
          have hrpos : (0 : ℝ) < ((commMatrix h).rank : ℝ) := by positivity
          have hr_eq : (2 : ℝ) ^ Real.logb 2 ((commMatrix h).rank : ℝ) = ((commMatrix h).rank : ℝ) :=
            Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hrpos
          have h2le : ((commMatrix h).rank : ℝ) ^ 2 ≤ (2 : ℝ) ^ d := by
            have hr2 : ((commMatrix h).rank : ℝ) ^ 2 =
                (2 : ℝ) ^ (2 * Real.logb 2 ((commMatrix h).rank : ℝ)) := by
              rw [mul_comm (2 : ℝ) _, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hr_eq, Real.rpow_two]
            rw [hr2, ← Real.rpow_natCast (2 : ℝ) d]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_ceil _)
          exact_mod_cast haR.trans h2le
        have hd_le : (d : ℝ) ≤ 2 * Real.logb 2 ((commMatrix h).rank : ℝ) + 1 :=
          (Nat.ceil_lt_add_one (by linarith)).le
        let P₀ : Protocol (Fin a) (Fin b) := aliceSend h d 0
        refine ⟨[P₀], by simp, ?_, ?_⟩
        · intro P hP
          rw [List.mem_singleton.mp hP, aliceSend_depth]
          have hLk : Real.logb 2 ((commMatrix h).rank : ℝ) ≤
              Real.logb 2 ((commMatrix h).rank : ℝ) ^ k := by
            calc Real.logb 2 ((commMatrix h).rank : ℝ)
                = Real.logb 2 ((commMatrix h).rank : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ Real.logb 2 ((commMatrix h).rank : ℝ) ^ k := pow_le_pow_right₀ hhL1 hk_pos
          push_cast
          nlinarith
        · intro i j
          have hev : P₀.eval i j = h i j :=
            aliceSend_eval h d 0 i j (Nat.zero_le _) (by simpa using lt_of_lt_of_le i.isLt hd_pow)
          simp [hev]
      · have ha_gt : (commMatrix h).rank ^ 2 < a := by omega
        by_cases hsp : 2 * ((Finset.univ : Finset (Fin a × Fin b)).filter (fun p => h p.1 p.2 = true)).card ≤ a * b
        · obtain ⟨L', hne', hdep', herr'⟩ := h₁ a b h hir hic hhr ha_gt hab hb2 hsp
          refine ⟨L', hne', ?_, herr'⟩
          intro P hP
          exact (hdep' P hP).trans (bound_mono hk1 hC1 hC0 hhL1)
        · obtain ⟨L', hne', hdep', herr'⟩ := h₂ a b h hir hic hhr ha_gt hab hb2 (by omega)
          refine ⟨L', hne', ?_, herr'⟩
          intro P hP
          exact (hdep' P hP).trans (bound_mono hk2 hC2 hC0 hhL1)
    by_cases hmn : m ≤ n
    · obtain ⟨L', hne', hdep', herr'⟩ := hsolve_ordered g hinj_r hinj_c (by omega) hmn hn_le
      exact hlift L' hne' hdep' herr'
    · have hnm : n ≤ m := by omega
      have hsw_rank : (commMatrix (Function.swap g)).rank = (commMatrix g).rank := commMatrix_swap_rank g
      obtain ⟨L', hne', hdep', herr'⟩ :=
        hsolve_ordered (Function.swap g) hinj_c hinj_r (by omega) hnm (by rwa [hsw_rank])
      refine hlift (L'.map swapProtocol) (by simpa using hne') ?_ ?_
      · intro P hP
        rcases List.mem_map.mp hP with ⟨P', hP', rfl⟩
        rw [swapProtocol_depth, ← hsw_rank]
        exact hdep' P' hP'
      · intro i j
        rw [List.length_map, List.countP_map]
        have hfn : ((fun P : Protocol (Fin m) (Fin n) => P.eval i j != g i j) ∘ swapProtocol) =
            (fun P' : Protocol (Fin n) (Fin m) => P'.eval j i != Function.swap g j i) := by
          funext P'
          simp [swapProtocol_eval, Function.swap]
        rw [hfn]
        exact herr' j i

end OMA.R_wpc_log_rank_conjecture_R11_H1_R1
