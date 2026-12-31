import OMAReductions.R_wpc_log_rank_conjecture_R9
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-
Reduction of `wpc-log-rank-conjecture.R9.H1` (Lovász–Saks chromatic number vs. adjacency
matrix rank form of the Log-Rank Conjecture):

Unconditionally proves inside `main`:
1. The `2^r` twin-class graph quotient theorem (`exists_graph_twin_quotient`): any finite
   simple graph `G` with adjacency matrix rank `r = (G.adjMatrix ℝ).rank` has at most `2^r`
   distinct neighborhood classes, every twin class is an independent set (by looplessness),
   and the quotient graph `G'` on `Fin n` (`n ≤ 2^r`) is twin-free, satisfies
   `(G'.adjMatrix ℝ).rank = (G.adjMatrix ℝ).rank`, and pulls back every `m`-coloring of `G'`
   to an `m`-coloring of `G`.
2. Unconditional `rank ≤ 3` closure via the trivial `n`-coloring of `G'` (`n ≤ 2^rank ≤ 8`).
3. Unconditional quadratic-order closure (`n ≤ rank^2`) via the trivial `n`-coloring of `G'`
   (`n ≤ rank^2 = 2^(2 log₂ rank)`).

Splits the remaining twin-free super-quadratic canonical open core (`4 ≤ rank`,
`rank^2 < n ≤ 2^rank`) into sparse (`2 * |{(i,j) | G.Adj i j}| ≤ n * n`, `H1`) and dense
(`n * n < 2 * |{(i,j) | G.Adj i j}|`, `H2`) regimes.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_wpc_log_rank_conjecture_R9_H1_R1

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

private lemma adjMatrix_eq_commMatrix {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMatrix ℝ = commMatrix (fun u v => decide (G.Adj u v)) := by
  ext u v
  by_cases h : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, commMatrix, h]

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

private lemma exists_graph_twin_quotient {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (n : ℕ) (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj) (π : V → Fin n),
      (∀ u v, G.Adj u v ↔ G'.Adj (π u) (π v)) ∧
      (∀ i j : Fin n, (∀ k : Fin n, G'.Adj i k ↔ G'.Adj j k) → i = j) ∧
      (G'.adjMatrix ℝ).rank = (G.adjMatrix ℝ).rank ∧
      n ≤ 2 ^ (G'.adjMatrix ℝ).rank := by
  classical
  let f : V → V → Bool := fun u v => decide (G.Adj u v)
  let rows : Finset (V → Bool) := Finset.univ.image (fun u : V => f u)
  let n : ℕ := rows.card
  let e : {r // r ∈ rows} ≃ Fin n := rows.equivFin
  let π : V → Fin n := fun u => e ⟨f u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
  let ι : Fin n → V := fun i => Classical.choose (Finset.mem_image.mp (e.symm i).2)
  have hι : ∀ i : Fin n, f (ι i) = (e.symm i).1 := fun i =>
    (Classical.choose_spec (Finset.mem_image.mp (e.symm i).2)).2
  have hrow_eq : ∀ u : V, f (ι (π u)) = f u := fun u => by
    rw [hι (π u)]; simp [π]
  have hadj_l : ∀ u v : V, G.Adj u v ↔ G.Adj (ι (π u)) v := by
    intro u v
    have h := congrFun (hrow_eq u) v
    simp only [f, decide_eq_decide] at h
    exact h.symm
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun i j => G.Adj (ι i) (ι j)
      symm := ⟨fun _ _ h => G.adj_symm h⟩
      loopless := ⟨fun i h => G.loopless.irrefl (ι i) h⟩ }
  let decG' : DecidableRel G'.Adj := fun a b => inferInstanceAs (Decidable (G.Adj (ι a) (ι b)))
  have hiff : ∀ u v : V, G.Adj u v ↔ G'.Adj (π u) (π v) := by
    intro u v
    calc G.Adj u v ↔ G.Adj (ι (π u)) v := hadj_l u v
      _ ↔ G.Adj v (ι (π u)) := G.adj_comm _ _
      _ ↔ G.Adj (ι (π v)) (ι (π u)) := hadj_l v (ι (π u))
      _ ↔ G.Adj (ι (π u)) (ι (π v)) := G.adj_comm _ _
  have htwin : ∀ i j : Fin n, (∀ k : Fin n, G'.Adj i k ↔ G'.Adj j k) → i = j := by
    intro i j hk
    have hfeq : f (ι i) = f (ι j) := by
      funext v
      have h1 : G.Adj (ι i) v ↔ G'.Adj i (π v) := by
        calc G.Adj (ι i) v ↔ G.Adj v (ι i) := G.adj_comm _ _
          _ ↔ G.Adj (ι (π v)) (ι i) := hadj_l v (ι i)
          _ ↔ G.Adj (ι i) (ι (π v)) := G.adj_comm _ _
      have h2 : G.Adj (ι j) v ↔ G'.Adj j (π v) := by
        calc G.Adj (ι j) v ↔ G.Adj v (ι j) := G.adj_comm _ _
          _ ↔ G.Adj (ι (π v)) (ι j) := hadj_l v (ι j)
          _ ↔ G.Adj (ι j) (ι (π v)) := G.adj_comm _ _
      simp only [f, decide_eq_decide]
      exact h1.trans ((hk (π v)).trans h2.symm)
    have he : (e.symm i).1 = (e.symm j).1 := by
      rw [← hι i, ← hι j]
      exact hfeq
    exact e.symm.injective (Subtype.ext he)
  have hrank : (G'.adjMatrix ℝ).rank = (G.adjMatrix ℝ).rank := by
    let P : Matrix V (Fin n) ℝ := Matrix.of fun u i => if π u = i then 1 else 0
    let Q : Matrix (Fin n) V ℝ := Matrix.of fun j v => if j = π v then 1 else 0
    let P' : Matrix (Fin n) V ℝ := Matrix.of fun i u => if ι i = u then 1 else 0
    let Q' : Matrix V (Fin n) ℝ := Matrix.of fun v j => if v = ι j then 1 else 0
    have hM1 : G.adjMatrix ℝ = P * G'.adjMatrix ℝ * Q := by
      ext u v
      simp only [Matrix.mul_apply, P, Q, Matrix.of_apply, SimpleGraph.adjMatrix_apply]
      rw [Finset.sum_eq_single (π v)]
      · rw [Finset.sum_eq_single (π u)]
        · simp [hiff u v]
        · intro i _ hi
          simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj
        simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hM2 : G'.adjMatrix ℝ = P' * G.adjMatrix ℝ * Q' := by
      ext i j
      simp only [Matrix.mul_apply, P', Q', Matrix.of_apply, SimpleGraph.adjMatrix_apply]
      rw [Finset.sum_eq_single (ι j)]
      · rw [Finset.sum_eq_single (ι i)]
        · simp [G']
        · intro u _ hu
          simp [Ne.symm hu]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro v _ hv
        simp [hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hle1 : (G.adjMatrix ℝ).rank ≤ (G'.adjMatrix ℝ).rank := by
      rw [hM1]
      exact (Matrix.rank_mul_le_left (P * G'.adjMatrix ℝ) Q).trans
        (Matrix.rank_mul_le_right P (G'.adjMatrix ℝ))
    have hle2 : (G'.adjMatrix ℝ).rank ≤ (G.adjMatrix ℝ).rank := by
      rw [hM2]
      exact (Matrix.rank_mul_le_left (P' * G.adjMatrix ℝ) Q').trans
        (Matrix.rank_mul_le_right P' (G.adjMatrix ℝ))
    exact le_antisymm hle2 hle1
  have hn_le : n ≤ 2 ^ (G'.adjMatrix ℝ).rank := by
    rw [hrank, adjMatrix_eq_commMatrix G]
    exact card_row_image_le_two_pow_rank f
  exact ⟨n, G', decG', π, hiff, htwin, hrank, hn_le⟩

/-- Sparse twin-free super-quadratic canonical graph coloring regime: `4 ≤ rank`, `rank^2 < n ≤ 2^rank`. -/
def H1 : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ i j : Fin n, (∀ l : Fin n, G.Adj i l ↔ G.Adj j l) → i = j) →
    4 ≤ (G.adjMatrix ℝ).rank → (G.adjMatrix ℝ).rank ^ 2 < n → n ≤ 2 ^ (G.adjMatrix ℝ).rank →
    2 * ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => G.Adj p.1 p.2)).card ≤ n * n →
    ∃ m : ℕ, G.Colorable m ∧
      (m : ℝ) ≤ (2 : ℝ) ^ (C * Real.logb 2 (G.adjMatrix ℝ).rank ^ k + C)

/-- Dense twin-free super-quadratic canonical graph coloring regime: `4 ≤ rank`, `rank^2 < n ≤ 2^rank`. -/
def H2 : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ i j : Fin n, (∀ l : Fin n, G.Adj i l ↔ G.Adj j l) → i = j) →
    4 ≤ (G.adjMatrix ℝ).rank → (G.adjMatrix ℝ).rank ^ 2 < n → n ≤ 2 ^ (G.adjMatrix ℝ).rank →
    n * n < 2 * ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => G.Adj p.1 p.2)).card →
    ∃ m : ℕ, G.Colorable m ∧
      (m : ℝ) ≤ (2 : ℝ) ^ (C * Real.logb 2 (G.adjMatrix ℝ).rank ^ k + C)

theorem main : H1 → H2 → OMA.R_wpc_log_rank_conjecture_R9.H1 := by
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
  intro V _ _ G _
  obtain ⟨n, G', hdec', π, hiff, htwin, hrank, hn_le⟩ := exists_graph_twin_quotient G
  have hpull : ∀ m : ℕ, G'.Colorable m → G.Colorable m := by
    rintro m ⟨c⟩
    exact ⟨SimpleGraph.Coloring.mk (fun v => c (π v)) (fun {u w} huw => c.valid ((hiff u w).mp huw))⟩
  have htriv : G'.Colorable n :=
    ⟨SimpleGraph.Coloring.mk id (fun {i j} hij => G'.ne_of_adj hij)⟩
  by_cases hr3 : (G'.adjMatrix ℝ).rank ≤ 3
  · refine ⟨n, hpull n htriv, ?_⟩
    have hnR : (n : ℝ) ≤ (2 : ℝ) ^ (G'.adjMatrix ℝ).rank := by exact_mod_cast hn_le
    rw [← hrank]
    refine hnR.trans ?_
    rw [← Real.rpow_natCast (2 : ℝ) (G'.adjMatrix ℝ).rank]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    have hL0 : 0 ≤ Real.logb 2 ((G'.adjMatrix ℝ).rank : ℝ) := logb_two_nat_nonneg _
    have hterm : 0 ≤ C * Real.logb 2 ((G'.adjMatrix ℝ).rank : ℝ) ^ k :=
      mul_nonneg hC0 (pow_nonneg hL0 k)
    have hr3R : ((G'.adjMatrix ℝ).rank : ℝ) ≤ 3 := by exact_mod_cast hr3
    linarith
  · have hr4 : 4 ≤ (G'.adjMatrix ℝ).rank := by omega
    by_cases hn_sq : n ≤ (G'.adjMatrix ℝ).rank ^ 2
    · refine ⟨n, hpull n htriv, ?_⟩
      rw [← hrank]
      have hnR : (n : ℝ) ≤ ((G'.adjMatrix ℝ).rank : ℝ) ^ 2 := by exact_mod_cast hn_sq
      exact hnR.trans (sq_le_rpow (by omega) hk_pos hC4)
    · have hn_gt : (G'.adjMatrix ℝ).rank ^ 2 < n := by omega
      have hL1 : (1 : ℝ) ≤ Real.logb 2 ((G'.adjMatrix ℝ).rank : ℝ) :=
        one_le_logb_two_of_two_le (by omega)
      by_cases hsp : 2 * (@Finset.filter (Fin n × Fin n) (fun p => G'.Adj p.1 p.2)
          (fun p => hdec' p.1 p.2) Finset.univ).card ≤ n * n
      · obtain ⟨m, hcol, hbd⟩ := @h₁ n G' hdec' htwin hr4 hn_gt hn_le hsp
        refine ⟨m, hpull m hcol, ?_⟩
        rw [← hrank]
        exact hbd.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (bound_mono hk1 hC1 hC0 hL1))
      · obtain ⟨m, hcol, hbd⟩ := @h₂ n G' hdec' htwin hr4 hn_gt hn_le (by omega)
        refine ⟨m, hpull m hcol, ?_⟩
        rw [← hrank]
        exact hbd.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (bound_mono hk2 hC2 hC0 hL1))

end OMA.R_wpc_log_rank_conjecture_R9_H1_R1
