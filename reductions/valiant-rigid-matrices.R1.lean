import OMAStatements.S_valiant_rigid_matrices
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- A permutation covers one entry per row and per column. We pay one rank
-- for each heavy line, charging at least k + 1 previously uncharged edits.
-- H1 is the bipartite edge colouring step. H2 is the open construction.
namespace OMA.R_valiant_rigid_matrices_R1

open OMA.S_valiant_rigid_matrices Finset Matrix

def H1 : Prop :=
  ∀ (N k : ℕ) (D : Fin N → Fin N → ℕ),
    (∀ i, ∑ j, D i j ≤ k) → (∀ j, ∑ i, D i j ≤ k) →
      ∃ σ : Fin k → Equiv.Perm (Fin N), ∀ i j, D i j ≠ 0 → ∃ t, σ t i = j

def H2 : Prop :=
  ∃ (A : ∀ N : ℕ, Matrix (Fin N) (Fin N) (ZMod 2)) (g : List Bool → List Bool),
    PolyTimeFun g ∧ (∀ N, g (List.replicate N true) = matrixBits (A N)) ∧
      ∃ α δ : ℝ, 0 < α ∧ 0 < δ ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ k : ℕ,
        2 * (N : ℝ) ^ δ ≤ α * ((k : ℝ) + 1) ∧
        ∀ (σ : Fin k → Equiv.Perm (Fin N)) (C : Matrix (Fin N) (Fin N) (ZMod 2)),
          (∀ i j, A N i j ≠ C i j → ∃ t, σ t i = j) → α * N ≤ (C.rank : ℝ)

variable {N : ℕ}

lemma rankAdd (A B : Matrix (Fin N) (Fin N) (ZMod 2)) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  refine (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans ?_
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right _ _

lemma countEdits (A B : Matrix (Fin N) (Fin N) (ZMod 2)) :
    hamming A B = ∑ i, ∑ j, if A i j ≠ B i j then 1 else 0 := by
  unfold hamming
  simpa only [Fintype.sum_prod_type, Nat.cast_id] using
    (Finset.sum_boole (R := ℕ) (fun p : Fin N × Fin N => A p.1 p.2 ≠ B p.1 p.2) univ).symm

lemma countTranspose (A B : Matrix (Fin N) (Fin N) (ZMod 2)) :
    hamming Aᵀ Bᵀ = hamming A B := by
  rw [countEdits, countEdits, sum_comm]
  rfl

lemma fixRow (A B : Matrix (Fin N) (Fin N) (ZMod 2)) (k : ℕ) (r : Fin N)
    (hr : k < ∑ j, if A r j ≠ B r j then 1 else 0) :
    ∃ C : Matrix (Fin N) (Fin N) (ZMod 2),
      C.rank ≤ B.rank + 1 ∧ hamming A C + (k + 1) ≤ hamming A B := by
  let C := B + vecMulVec (Pi.single r 1) (fun j => A r j - B r j)
  refine ⟨C, (rankAdd _ _).trans (Nat.add_le_add_left (rank_vecMulVec_le _ _) _), ?_⟩
  have hc (i j) : C i j = if i = r then A i j else B i j := by
    by_cases h : i = r
    · subst i
      simp [C, vecMulVec_apply]
    · simp [C, vecMulVec_apply, h]
  rw [countEdits, countEdits]
  refine (Nat.add_le_add_left hr _).trans (le_of_eq ?_)
  rw [show (∑ j, if A r j ≠ B r j then 1 else 0 : ℕ) =
    ∑ i : Fin N, if i = r then (∑ j, if A i j ≠ B i j then 1 else 0) else 0 by simp,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i = r <;> simp [hc, h]

lemma trim (cover : H1) (k : ℕ) (A B : Matrix (Fin N) (Fin N) (ZMod 2)) :
    ∃ (σ : Fin k → Equiv.Perm (Fin N)) (C : Matrix (Fin N) (Fin N) (ZMod 2)),
      (∀ i j, A i j ≠ C i j → ∃ t, σ t i = j) ∧
        (k + 1) * C.rank ≤ (k + 1) * B.rank + hamming A B := by
  induction hn : hamming A B using Nat.strong_induction_on generalizing B with
  | h n ih =>
    have step (C : Matrix (Fin N) (Fin N) (ZMod 2)) (hc : C.rank ≤ B.rank + 1)
        (hd : hamming A C + (k + 1) ≤ hamming A B) :
        ∃ (σ : Fin k → Equiv.Perm (Fin N)) (F : Matrix (Fin N) (Fin N) (ZMod 2)),
          (∀ i j, A i j ≠ F i j → ∃ t, σ t i = j) ∧
            (k + 1) * F.rank ≤ (k + 1) * B.rank + n := by
      obtain ⟨σ, F, hσ, hf⟩ := ih (hamming A C) (by omega) C rfl
      refine ⟨σ, F, hσ, ?_⟩
      have hh := Nat.mul_le_mul_left (k + 1) hc
      rw [Nat.mul_add, Nat.mul_one] at hh
      omega
    by_cases hr : ∀ i, (∑ j, if A i j ≠ B i j then 1 else 0) ≤ k
    · by_cases hc : ∀ j, (∑ i, if A i j ≠ B i j then 1 else 0) ≤ k
      · obtain ⟨σ, hs⟩ := cover N k (fun i j => if A i j ≠ B i j then 1 else 0) hr hc
        exact ⟨σ, B, fun i j h => hs i j (by simp [h]), Nat.le_add_right _ _⟩
      · push Not at hc
        obtain ⟨j, hj⟩ := hc
        obtain ⟨C, hC, hd⟩ := fixRow Aᵀ Bᵀ k j hj
        apply step Cᵀ
        · simpa only [rank_transpose] using hC
        · rw [← countTranspose A Cᵀ, transpose_transpose, ← countTranspose A B]
          exact hd
    · push Not at hr
      obtain ⟨i, hi⟩ := hr
      obtain ⟨C, hC, hd⟩ := fixRow A B k i hi
      exact step C hC hd

theorem main : H1 → H2 → type_of% @OMA.S_valiant_rigid_matrices.main := by
  rintro cover ⟨A, g, hg, ha, α, δ, hα, hδ, hp⟩
  refine ⟨A, g, hg, ha, α / 2, δ, by positivity, hδ, ?_⟩
  intro N₀
  obtain ⟨n, hn, k, hk, htest⟩ := hp (max N₀ 1)
  have hn' : 0 < n := (le_max_right N₀ 1).trans hn
  refine ⟨n, (le_max_left _ _).trans hn, ?_⟩
  intro B hB
  obtain ⟨σ, C, hσ, hc⟩ := trim cover k (A n) B
  have hc' : ((k : ℝ) + 1) * C.rank ≤ ((k : ℝ) + 1) * B.rank + hamming (A n) B := by
    exact_mod_cast hc
  have ht : 0 ≤ (k : ℝ) + 1 := by positivity
  rw [Real.rpow_add (by positivity), Real.rpow_one]
  linarith only [hc', mul_le_mul_of_nonneg_left (htest σ C hσ) ht,
    mul_le_mul_of_nonneg_left hB ht, mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) n)]

end OMA.R_valiant_rigid_matrices_R1
