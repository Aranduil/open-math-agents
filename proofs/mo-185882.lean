import OMAStatements.S_mo_185882

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/75308
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65898e54ab657bb5df3ddc2a18d6cf41e65b0c05/proofs/mo-185882.lean
-- Source: https://mathoverflow.net/a/348355
/-! A centered independent set indicator contradicts the bottom eigenvalue
bound at equality. A positive semidefinite adjacency matrix has trace zero,
hence vanishes, ruling out even the case of an empty independent set. -/
open Matrix

namespace OMA.P185882

theorem rayleigh {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (m : ℝ) (hm : ∀ i, m ≤ hA.eigenvalues₀ i) (v : V → ℝ) : m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
  have hT : (toEuclideanLin A).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) with hb
  set x : EuclideanSpace ℝ V := WithLp.toLp 2 v with hx
  have hev : ∀ i, hA.eigenvalues₀ i = hT.eigenvalues finrank_euclideanSpace i := fun i => rfl
  suffices m * inner ℝ x x ≤ inner ℝ x (toEuclideanLin A x) by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, hx, star_trivial,
      WithLp.ofLp_toLp, dotProduct_comm (A *ᵥ v)] using this
  rw [← b.sum_inner_mul_inner x x, ← b.sum_inner_mul_inner x (toEuclideanLin A x), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [real_inner_comm, ← b.repr_apply_apply, ← b.repr_apply_apply, hb,
    hT.eigenvectorBasis_apply_self_apply, ← hev]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [mul_left_comm _ (hA.eigenvalues₀ i)]
  exact mul_le_mul_of_nonneg_right (hm i) (mul_self_nonneg _)

end OMA.P185882

open OMA.P185882 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185882.main) := by
  rintro ⟨n, k, ε, G, inst, hnk, hk, hε, ⟨hreg, -, hlow⟩, S, hS, hcard⟩
  have hA := G.isHermitian_adjMatrix ℝ
  set t := 1 - ε with ht
  have hmin : ∀ i, -(t * k) ≤ hA.eigenvalues₀ i := by
    intro i
    have hi := i.isLt
    unfold OMA.S_mo_185882.eig at hlow
    rw [dif_pos (show Fintype.card (Fin n) - 1 < Fintype.card (Fin n) by omega)] at hlow
    exact hlow.trans (hA.eigenvalues₀_antitone (show i.val ≤ Fintype.card (Fin n) - 1 by omega))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ht0 : 0 < t := by
    by_contra! h
    have ps : (G.adjMatrix ℝ).PosSemidef := hA.posSemidef_iff_eigenvalues_nonneg.mpr
      fun _ => (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h hk0.le)).trans (hmin _)
    have hz := ps.trace_eq_zero_iff.mp (G.trace_adjMatrix ℝ)
    let a : Fin n := ⟨0, by omega⟩
    obtain ⟨b,hb⟩ := (G.degree_pos_iff_exists_adj a).mp (by rw [hreg.degree_eq]; omega)
    have := congrArg (fun M => M a b) hz
    simp [SimpleGraph.adjMatrix_apply, hb] at this
  set u : Fin n → ℝ := fun i => if i ∈ S then 1 else 0 with hu
  set e : Fin n → ℝ := Function.const (Fin n) 1 with he
  have hAe : G.adjMatrix ℝ *ᵥ e = (k : ℝ) • e := by
    ext i
    rw [he, SimpleGraph.adjMatrix_mulVec_const_apply, hreg.degree_eq]
    simp
  have hAu : u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [SimpleGraph.adjMatrix_mulVec_apply]
    by_cases hi : i ∈ S
    · have : ∑ w ∈ G.neighborFinset i, u w = 0 := by
        apply Finset.sum_eq_zero
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        have hw' : w ∉ S := fun hwS => hS (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hwS)
          (G.ne_of_adj hw) hw
        simp [hu, hw']
      rw [this, mul_zero]
    · simp [hu, hi]
  have hsym : ∀ w : Fin n → ℝ, w ⬝ᵥ (G.adjMatrix ℝ *ᵥ e) = e ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := by
    intro w
    rw [dotProduct_mulVec e, ← SimpleGraph.transpose_adjMatrix, vecMul_transpose,
      SimpleGraph.transpose_adjMatrix, dotProduct_comm]
  have hue : u ⬝ᵥ e = S.card := by
    simp [hu, he, dotProduct, Finset.sum_ite_mem]
  have huu : u ⬝ᵥ u = S.card := by
    simp [hu, dotProduct, Finset.sum_ite_mem]
  have hee : e ⬝ᵥ e = n := by
    simp [he, dotProduct]
  have h := rayleigh hA _ hmin (u - t • e)
  rw [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    dotProduct_sub, sub_dotProduct, sub_dotProduct] at h
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hAu, ← hsym u, hAe,
    hue, hee, huu, dotProduct_comm e u, hcard] at h
  linarith only [h, show 0 < t ^ 3 * k * (n : ℝ) by positivity]
