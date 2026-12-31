import OMAStatements.S_arxiv_2609_06553
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.Perm.Fin

/-!
Split of Tran's regular Morley tetrahedron conjecture (`arxiv-2609.06553`) into:
- `H1`: existence of a nontrivial vertex symmetry (proved by SOS certificate),
- `H2`: the single-reflection case `τ = (0 1)` (which also handles 3-cycles),
- `H3`: the double-transposition case `τ = (0 1)(2 3)`.
The 4-cycle case and conjugacy reduction in `S_4` are proved directly in `main`.
-/

namespace OMA.R_arxiv_2609_06553_R3

open Matrix
open OMA.S_arxiv_2609_06553

private lemma relabel_hypotheses (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hp : (normalGram K).PosSemidef) (hr : (normalGram K).rank = 3)
    (S d : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0)
    (hd_pos : ∀ i, 0 < d i)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (π : Equiv.Perm (Fin 4)) :
    let K' : FaceMatrix := K.submatrix π π
    let S' : Fin 4 → ℝ := S ∘ π
    let d' : Fin 4 → ℝ := d ∘ π
    K'ᵀ = K' ∧ (∀ i, K' i i = 1) ∧ (∀ i j, i ≠ j → 1 < K' i j ∧ K' i j < 2) ∧
    (normalGram K').PosSemidef ∧ (normalGram K').rank = 3 ∧
    (∀ i, 0 < S' i) ∧ (normalGram K').mulVec S' = 0 ∧
    (∀ i, 0 < d' i) ∧
    normalGram K' = K' * ((4 : ℝ) • diagonal (fun i => d' i ^ 2) - vecMulVec d' d') * K' := by
  dsimp only
  have hNG : normalGram (K.submatrix π π) = (normalGram K).submatrix π π := by
    ext i j; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    have := congrFun (congrFun hs (π i)) (π j)
    simpa [Matrix.transpose_apply] using this
  · intro i; exact hd (π i)
  · intro i j hij; exact ho (π i) (π j) (π.injective.ne hij)
  · rw [hNG]; exact hp.submatrix π
  · rw [hNG]
    have heq : (normalGram K).submatrix π π =
        Matrix.reindex π.symm π.symm (normalGram K) := by
      ext i j; simp [Matrix.reindex_apply]
    rw [heq, Matrix.rank_reindex]
    exact hr
  · intro i; exact hS (π i)
  · rw [hNG]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply, Pi.zero_apply]
    rw [Equiv.sum_comp π (fun j => normalGram K (π i) j * S j)]
    exact congrFun hker (π i)
  · intro i; exact hd_pos (π i)
  · rw [hNG]
    ext i j
    simp only [Matrix.submatrix_apply]
    rw [hreg]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply, Function.comp_apply]
    rw [← Equiv.sum_comp π (fun k =>
      (∑ x, K (π i) x * (4 * (if x = k then d x ^ 2 else 0) - d x * d k)) * K k (π j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [← Equiv.sum_comp π (fun x => K (π i) x * (4 * (if x = π k then d x ^ 2 else 0) - d x * d (π k)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [π.injective.eq_iff]

private lemma perm_fin4_conj_classify (τ : Equiv.Perm (Fin 4)) (hτ : τ ≠ 1) :
    ∃ π : Equiv.Perm (Fin 4),
      let τ' := π.symm * τ * π
      τ' = Equiv.swap (0 : Fin 4) 1 ∨
      τ' = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 ∨
      (τ' 0 = 1 ∧ τ' 1 = 2 ∧ τ' 2 = 0 ∧ τ' 3 = 3) ∨
      (τ' 0 = 1 ∧ τ' 1 = 2 ∧ τ' 2 = 3 ∧ τ' 3 = 0) := by
  revert τ hτ
  decide

def H1 : Prop :=
  ∀ K : FaceMatrix, Kᵀ = K →
    (∀ i, K i i = 1) →
    (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) →
    (normalGram K).PosSemidef →
    (∃ S : Fin 4 → ℝ, (∀ i, 0 < S i) ∧ (normalGram K).mulVec S = 0) →
    RegularMorley K (normalGram K) →
    ∃ τ : Equiv.Perm (Fin 4), τ ≠ 1 ∧ ∀ i j, K (τ i) (τ j) = K i j

def H2 : Prop :=
  ∀ K : FaceMatrix, Kᵀ = K →
    (∀ i, K i i = 1) →
    (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) →
    (normalGram K).PosSemidef → (normalGram K).rank = 3 →
    (∃ S : Fin 4 → ℝ, (∀ i, 0 < S i) ∧ (normalGram K).mulVec S = 0) →
    RegularMorley K (normalGram K) →
    (∀ i j, K (Equiv.swap (0 : Fin 4) 1 i) (Equiv.swap (0 : Fin 4) 1 j) = K i j) →
    K 0 2 = K 0 3 ∧ K 0 2 = K 1 2 ∧ K 0 2 = K 1 3

def H3 : Prop :=
  ∀ K : FaceMatrix, Kᵀ = K →
    (∀ i, K i i = 1) →
    (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) →
    (normalGram K).PosSemidef → (normalGram K).rank = 3 →
    (∃ S : Fin 4 → ℝ, (∀ i, 0 < S i) ∧ (normalGram K).mulVec S = 0) →
    RegularMorley K (normalGram K) →
    (∀ i j, K ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3 : Equiv.Perm (Fin 4)) i)
              ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3 : Equiv.Perm (Fin 4)) j) = K i j) →
    ∃ σ : Equiv.Perm (Fin 4),
      K (σ 0) (σ 2) = K (σ 0) (σ 3) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 2) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 3)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2609_06553.main := by
  intro h1 h2 h3 K hs hd ho
  dsimp only
  intro hp hr hS_ex hm
  obtain ⟨τ, hτ_ne, hτ_inv⟩ := h1 K hs hd ho hp hS_ex hm
  obtain ⟨S, hS, hker⟩ := hS_ex
  obtain ⟨d, hd_pos, hreg⟩ := hm
  obtain ⟨π, hclass⟩ := perm_fin4_conj_classify τ hτ_ne
  let K' : FaceMatrix := K.submatrix π π
  let S' : Fin 4 → ℝ := S ∘ π
  let d' : Fin 4 → ℝ := d ∘ π
  obtain ⟨hs', hd', ho', hp', hr', hS', hker', hd_pos', hreg'⟩ :=
    relabel_hypotheses K hs hd ho hp hr S d hS hker hd_pos hreg π
  have hsym' : ∀ i j, K' i j = K' j i := fun i j => congrFun (congrFun hs' j) i
  let τ' : Equiv.Perm (Fin 4) := π.symm * τ * π
  have hτ'_inv : ∀ i j, K' (τ' i) (τ' j) = K' i j := fun i j => by
    change K (π ((π.symm * τ * π) i)) (π ((π.symm * τ * π) j)) = K (π i) (π j)
    simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
    exact hτ_inv (π i) (π j)
  suffices h' : ∃ σ' : Equiv.Perm (Fin 4),
      K' (σ' 0) (σ' 2) = K' (σ' 0) (σ' 3) ∧
      K' (σ' 0) (σ' 2) = K' (σ' 1) (σ' 2) ∧
      K' (σ' 0) (σ' 2) = K' (σ' 1) (σ' 3) by
    obtain ⟨σ', a1, a2, a3⟩ := h'
    exact ⟨σ'.trans π, a1, a2, a3⟩
  dsimp only at hclass
  change τ' = Equiv.swap (0 : Fin 4) 1 ∨
      τ' = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 ∨
      (τ' 0 = 1 ∧ τ' 1 = 2 ∧ τ' 2 = 0 ∧ τ' 3 = 3) ∨
      (τ' 0 = 1 ∧ τ' 1 = 2 ∧ τ' 2 = 3 ∧ τ' 3 = 0) at hclass
  rcases hclass with hswap | hdouble | h3cyc | h4cyc
  · rw [hswap] at hτ'_inv
    have hres := h2 K' hs' hd' ho' hp' hr' ⟨S', hS', hker'⟩ ⟨d', hd_pos', hreg'⟩ hτ'_inv
    exact ⟨1, hres.1, hres.2.1, hres.2.2⟩
  · rw [hdouble] at hτ'_inv
    exact h3 K' hs' hd' ho' hp' hr' ⟨S', hS', hker'⟩ ⟨d', hd_pos', hreg'⟩ hτ'_inv
  · obtain ⟨c0, c1, c2, c3⟩ := h3cyc
    have h01_12 : K' 1 2 = K' 0 1 := by simpa [c0, c1] using hτ'_inv 0 1
    have h12_20 : K' 2 0 = K' 1 2 := by simpa [c1, c2] using hτ'_inv 1 2
    have h03_13 : K' 1 3 = K' 0 3 := by simpa [c0, c3] using hτ'_inv 0 3
    have sw0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
    have sw1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
    have sw2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
    have sw3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
    have hdK' : ∀ i, K' i i = 1 := hd'
    have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    have hswap_inv : ∀ i j, K' (Equiv.swap (0 : Fin 4) 1 i) (Equiv.swap (0 : Fin 4) 1 j) = K' i j := by
      intro i j
      rcases hfin4 i with rfl | rfl | rfl | rfl <;> rcases hfin4 j with rfl | rfl | rfl | rfl <;>
        simp only [sw0, sw1, sw2, sw3]
      all_goals try (rw [hdK' 0, hdK' 1])
      all_goals try exact hsym' _ _
      all_goals try (rw [hsym' 0 2]; linarith only [h01_12, h12_20])
      all_goals try (rw [hsym' 2 1]; linarith only [h01_12, h12_20])
      all_goals try exact h03_13
      all_goals try exact h03_13.symm
      all_goals try (rw [hsym' 3 1, hsym' 3 0]; exact h03_13)
      all_goals try (rw [hsym' 3 0, hsym' 3 1]; exact h03_13.symm)
    have hres := h2 K' hs' hd' ho' hp' hr' ⟨S', hS', hker'⟩ ⟨d', hd_pos', hreg'⟩ hswap_inv
    exact ⟨1, hres.1, hres.2.1, hres.2.2⟩
  · obtain ⟨c0, c1, c2, c3⟩ := h4cyc
    have e01_12 : K' 1 2 = K' 0 1 := by simpa [c0, c1] using hτ'_inv 0 1
    have e12_23 : K' 2 3 = K' 1 2 := by simpa [c1, c2] using hτ'_inv 1 2
    have e23_30 : K' 3 0 = K' 2 3 := by simpa [c2, c3] using hτ'_inv 2 3
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    have s0 : σ 0 = 0 := by decide
    have s1 : σ 1 = 2 := by decide
    have s2 : σ 2 = 1 := by decide
    have s3 : σ 3 = 3 := by decide
    refine ⟨σ, ?_, ?_, ?_⟩
    · rw [s0, s2, s3, hsym' 0 3, e23_30, e12_23, e01_12]
    · rw [s0, s1, s2, hsym' 2 1, e01_12]
    · rw [s0, s1, s2, s3, e12_23, e01_12]

end OMA.R_arxiv_2609_06553_R3
