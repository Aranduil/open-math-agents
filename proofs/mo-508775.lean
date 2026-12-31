import OMAStatements.S_mo_508775

/-!
# Proof of the Minkowski Gram matrix characterization of spacelike simplices (MO 508775)
-/

namespace OMA.P_mo_508775

open OMA.S_mo_508775 BigOperators

private lemma minkowski_comm {d : ℕ} (u v : Fin (d + 1) → ℝ) :
    minkowski u v = minkowski v u := by
  unfold minkowski
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma minkowski_sum_left {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin (d + 1) → ℝ) (v : Fin (d + 1) → ℝ) :
    minkowski (∑ k ∈ s, f k) v = ∑ k ∈ s, minkowski (f k) v := by
  unfold minkowski
  simp only [Finset.sum_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

private lemma minkowski_sum_right {d : ℕ} {ι : Type*} (s : Finset ι)
    (u : Fin (d + 1) → ℝ) (g : ι → Fin (d + 1) → ℝ) :
    minkowski u (∑ k ∈ s, g k) = ∑ k ∈ s, minkowski u (g k) := by
  rw [minkowski_comm, minkowski_sum_left]
  refine Finset.sum_congr rfl fun k _ => minkowski_comm _ _

private lemma minkowski_smul_left {d : ℕ} (c : ℝ) (u v : Fin (d + 1) → ℝ) :
    minkowski (c • u) v = c * minkowski u v := by
  unfold minkowski
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => by ring

private lemma minkowski_smul_right {d : ℕ} (c : ℝ) (u v : Fin (d + 1) → ℝ) :
    minkowski u (c • v) = c * minkowski u v := by
  rw [minkowski_comm, minkowski_smul_left, minkowski_comm]

private lemma minkowski_linear_comb {d m : ℕ} (x : Fin (m + 1) → Fin (d + 1) → ℝ)
    (c : Fin m → ℝ) :
    minkowski (∑ i : Fin m, c i • (x i.succ - x 0)) (∑ j : Fin m, c j • (x j.succ - x 0)) =
      star c ⬝ᵥ (edgeGram x).mulVec c := by
  rw [minkowski_sum_left]
  simp_rw [minkowski_sum_right, minkowski_smul_left, minkowski_smul_right]
  simp only [dotProduct, Matrix.mulVec, edgeGram, Matrix.of_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma edgeGram_isHermitian {d m : ℕ} (x : Fin (m + 1) → Fin (d + 1) → ℝ) :
    (edgeGram x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, edgeGram, Matrix.of_apply]
  exact minkowski_comm _ _

private lemma exists_weights_of_mem_convexHull {d m : ℕ} (x : Fin (m + 1) → Fin (d + 1) → ℝ)
    {u : Fin (d + 1) → ℝ} (hu : u ∈ convexHull ℝ (Set.range x)) :
    ∃ w : Fin (m + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      u = ∑ k : Fin (m + 1), w k • x k := by
  rw [convexHull_range_eq_exists_affineCombination] at hu
  rcases hu with ⟨s, w, hw0, hw1, rfl⟩
  refine ⟨fun k => if k ∈ s then w k else 0, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs with hk
    · exact hw0 k hk
    · exact le_rfl
  · simp [Finset.univ_inter, hw1]
  · rw [Finset.affineCombination_eq_linear_combination s x _ hw1]
    simp [Finset.univ_inter]

end OMA.P_mo_508775

open OMA.P_mo_508775 OMA.S_mo_508775 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_508775.main := by
  intro d m x
  have edge (w : Fin (m+1) → ℝ) (hw : ∑ k, w k = 0) :
      (∑ k, w k • x k) = ∑ i : Fin m, w i.succ • (x i.succ - x 0) := by
    rw [Fin.sum_univ_succ] at hw ⊢
    simp only [smul_sub,sum_sub_distrib,← Finset.sum_smul]
    rw [eq_neg_of_add_eq_zero_left hw,neg_smul]
    abel
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨edgeGram_isHermitian x, fun c => ?_⟩
    -- Start with positive masses large enough to absorb the signed weights.
    let w : Fin (m+1) → ℝ := Fin.cases (-∑ i,c i) c
    have hw : ∑ k, w k = 0 := by simp [w,Fin.sum_univ_succ]
    let b (k) := |w k|+1
    let a (k) := b k + w k
    have hb : 0 < ∑ k,b k := sum_pos (fun i _ => by unfold b; positivity) univ_nonempty
    have e : ∑ k,a k = ∑ k,b k := by simp [a,sum_add_distrib,hw]
    have mem (f : Fin (m+1) → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : 0 < ∑ i,f i) :
        univ.centerMass f x ∈ convexHull ℝ (Set.range x) :=
      (convex_convexHull ℝ _).centerMass_mem (fun i _ => hf i) hs
        (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
    have z := h _ (mem a (fun i => by unfold a b; linarith [neg_le_abs (w i)]) (e.symm ▸ hb))
      _ (mem b (fun i => by unfold b; positivity) hb)
    unfold Finset.centerMass at z
    rw [e,← smul_sub,← sum_sub_distrib] at z
    simp only [a, add_smul, add_sub_cancel_left] at z
    rw [edge w hw,minkowski_smul_left,minkowski_smul_right,minkowski_linear_comb] at z
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right z (inv_pos.mpr hb)) (inv_pos.mpr hb)
  · intro h u hu v hv
    obtain ⟨a,_,ha,rfl⟩ := exists_weights_of_mem_convexHull x hu
    obtain ⟨b,_,hb,rfl⟩ := exists_weights_of_mem_convexHull x hv
    rw [← sum_sub_distrib]
    simp_rw [← sub_smul]
    rw [edge (fun k => a k - b k) (by rw [sum_sub_distrib,ha,hb,sub_self]), minkowski_linear_comb]
    exact h.2 _
