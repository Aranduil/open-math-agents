import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-
No normed bilinear map B from R^10 x R^6 to R^15 has sum_(t,i) <B_t r, B(y) e_i>^2 <= 4 for all unit y, r.
Fix r = e_0. For a orthogonal to e_0 let W_a be the 10 x 10 matrix with entries <B_s e_0, B_t a>. It is skew.
1. For unit a, 1 + W_a^2 has rank <= 5. The corank is even, so the rank is <= 4 and tr W_a^2 <= -6 (theorem pair).
2. The bound gives sum_j tr W_j^2 >= -30, so there is equality: W_a^3 = -|a|^2 W_a and sum_j W_j^2 = -3.
3. Trace counts, also for e_i + e_k, give W_i W_j W_i = 0 and W_i W_j W_k = - W_k W_j W_i (theorem ineq, core).
4. The commuting projections -W_i^2 split R^10. The dimensions of the joint eigenspaces satisfy exchange relations and
   one of them is even because it carries a skew isometry. The count is then impossible (theorem final).
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

open scoped BigOperators Matrix

section
variable {n : Type} [Fintype n] [DecidableEq n]

theorem sym_zero (S : Matrix n n ℝ) (hS : S.transpose = S) (h : ∀ x, x ⬝ᵥ S *ᵥ x = 0) : S = 0 := by
  have key : ∀ x y, x ⬝ᵥ S *ᵥ y = 0 := by
    intro x y
    have h1 := h (x + y)
    have h2 : y ⬝ᵥ S *ᵥ x = x ⬝ᵥ S *ᵥ y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, dotProduct_comm]
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, h x, h y, h2] at h1
    linarith
  ext i j
  have := key (Pi.single i 1) (Pi.single j 1)
  simpa using this

theorem mv_sym {S : Matrix n n ℝ} (hS : S.transpose = S) (x y : n → ℝ) :
    (S *ᵥ x) ⬝ᵥ y = x ⬝ᵥ S *ᵥ y := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, dotProduct_comm]
end

theorem trace_le_rank {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.transpose = S) (h : ∀ x, x ⬝ᵥ S *ᵥ x ≤ x ⬝ᵥ x) :
    S.trace ≤ S.rank := by
  have hH : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hS]
  have h1 : S.trace = ∑ i, hH.eigenvalues i := by simpa using hH.trace_eq_sum_eigenvalues
  have h2 : ∀ i, hH.eigenvalues i ≤ 1 := by
    intro i
    have a := hH.mulVec_eigenvectorBasis i
    have b := h (hH.eigenvectorBasis i)
    have c : (hH.eigenvectorBasis i : Fin m → ℝ) ⬝ᵥ (hH.eigenvectorBasis i : Fin m → ℝ) = 1 := by
      have := orthonormal_iff_ite.1 hH.eigenvectorBasis.orthonormal i i
      rw [PiLp.inner_apply, if_pos rfl] at this
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => by simp [pow_two]
    rw [a, dotProduct_smul, c] at b
    simpa using b
  rw [h1, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype, Finset.card_filter]
  push_cast
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h0 : hH.eigenvalues i = 0
  · simp [h0]
  · simpa [h0] using h2 i

/-- 1 + W^2 has even corank. -/
theorem even_ker (W : Matrix (Fin 10) (Fin 10) ℝ) : ∃ k : ℕ, (1 + W * W).rank + 2 * k = 10 := by
  obtain ⟨K, hK⟩ : ∃ K, K = LinearMap.ker (1 + W * W).mulVecLin := ⟨_, rfl⟩
  have mem : ∀ x, x ∈ K ↔ W *ᵥ (W *ᵥ x) = -x := by
    intro x
    rw [hK, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      add_comm, add_eq_zero_iff_eq_neg]
  have inv : ∀ x ∈ K, W.mulVecLin x ∈ K := by
    intro x hx
    rw [mem] at hx ⊢
    rw [Matrix.mulVecLin_apply, hx, Matrix.mulVec_neg]
  obtain ⟨f, hf⟩ : ∃ f, f = W.mulVecLin.restrict inv := ⟨_, rfl⟩
  have ff : f ∘ₗ f = (-1:ℝ) • LinearMap.id := by
    ext x : 2
    rw [hf]
    simp only [LinearMap.comp_apply, LinearMap.restrict_coe_apply, Matrix.mulVecLin_apply, LinearMap.smul_apply,
      LinearMap.id_apply, neg_smul, one_smul, Submodule.coe_neg]
    exact (mem _).1 x.2
  have d := congrArg LinearMap.det ff
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one] at d
  have ev : Even (Module.finrank ℝ K) := by
    by_contra ho
    rw [Nat.not_even_iff_odd] at ho
    rw [ho.neg_one_pow] at d
    nlinarith [mul_self_nonneg (LinearMap.det f)]
  obtain ⟨k, hk⟩ := ev
  refine ⟨k, ?_⟩
  have := LinearMap.finrank_range_add_finrank_ker (1 + W * W).mulVecLin
  rw [← hK, hk] at this
  simp at this
  rw [Matrix.rank]
  omega

theorem trz {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ (Z.transpose * Z).trace ∧ ((Z.transpose * Z).trace ≤ 0 → Z = 0) := by
  have h : (Z.transpose * Z).trace = ∑ j, ∑ i, Z i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  have h0 : 0 ≤ ∑ j, ∑ i, Z i j ^ 2 := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [h]
  refine ⟨h0, fun h1 => ?_⟩
  have h2 := le_antisymm h1 h0
  ext i j
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _)).1 h2 j (Finset.mem_univ _)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).1 h3 i (Finset.mem_univ _)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h4

/-- a positive semidefinite symmetric matrix of trace zero is zero -/
theorem psd0 {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.transpose = S) (h : ∀ x, 0 ≤ x ⬝ᵥ S *ᵥ x) (ht : S.trace ≤ 0) :
    S = 0 := by
  have d : ∀ i, 0 ≤ S i i := by intro i; simpa using h (Pi.single i 1)
  have d0 : ∀ i, S i i = 0 := by
    have : ∑ i, S i i = 0 := le_antisymm ht (Finset.sum_nonneg fun i _ => d i)
    intro i; exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => d i).1 this i (Finset.mem_univ _)
  have sy : ∀ i j, S i j = S j i := fun i j => congrFun (congrFun hS j) i
  ext i j
  have a := h (Pi.single i 1 + Pi.single j 1)
  have b := h (Pi.single i 1 - Pi.single j 1)
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
    Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply, d0] at a b
  have := sy i j
  simp only [Matrix.zero_apply]
  linarith

/-- for two isometries U, V with U^T V skew: |U^T V|^2 >= 6, and equality gives W^3 = -W -/
theorem pair (U V : Matrix (Fin 15) (Fin 10) ℝ) (hU : U.transpose * U = 1) (hV : V.transpose * V = 1)
    (W : Matrix (Fin 10) (Fin 10) ℝ) (hW : W = U.transpose * V) (sk : W.transpose = -W) :
    (W * W).trace ≤ -6 ∧ ((W * W).trace = -6 → W * W * W = -W) := by
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin 15) (Fin 15) ℝ, E = 1 - U * U.transpose := ⟨_, rfl⟩
  have Es : E.transpose = E := by rw [hE]; simp [Matrix.transpose_mul]
  have UE : U.transpose * E = 0 := by rw [hE, Matrix.mul_sub, ← Matrix.mul_assoc, hU]; simp
  have EU : E * U = 0 := by rw [hE, Matrix.sub_mul, Matrix.mul_assoc, hU]; simp
  have EE : E * E = E := by
    nth_rw 1 [hE]; rw [Matrix.sub_mul, Matrix.mul_assoc, UE]; simp
  have N1 : 1 + W * W = V.transpose * E * V := by
    have : W * W = -(W.transpose * W) := by rw [sk, Matrix.neg_mul, neg_neg]
    rw [this, hW, hE, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, sub_eq_add_neg]
  have N2 : 1 + W * W = (E * V).transpose * (E * V) := by
    rw [N1, Matrix.transpose_mul, Es, Matrix.mul_assoc V.transpose E (E * V), ← Matrix.mul_assoc E E V, EE, Matrix.mul_assoc]
  have rE : E.rank ≤ 5 := by
    have h3 := Matrix.rank_add_rank_le_card_of_mul_eq_zero EU
    have h4 : U.rank = 10 := by rw [← Matrix.rank_transpose_mul_self, hU, Matrix.rank_one]; simp
    rw [h4] at h3
    simp at h3
    omega
  have rN : (1 + W * W).rank ≤ 5 := by
    rw [N1]; exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans rE
  obtain ⟨k, hk⟩ := even_ker W
  have rN4 : (1 + W * W).rank ≤ 4 := by omega
  have t := trace_le_rank (1 + W * W) (by rw [Matrix.transpose_add, Matrix.transpose_mul, sk]; simp) (by
    intro x
    have p : 0 ≤ (W *ᵥ x) ⬝ᵥ (W *ᵥ x) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have e : x ⬝ᵥ (W * W) *ᵥ x = -((W *ᵥ x) ⬝ᵥ (W *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, sk, Matrix.neg_mulVec, neg_dotProduct]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, e]; linarith)
  have t2 : ((1 + W * W).rank : ℝ) ≤ 4 := by exact_mod_cast rN4
  have t3 : (1 + W * W).trace = 10 + (W * W).trace := by rw [Matrix.trace_add]; simp
  refine ⟨by linarith, fun h6 => ?_⟩
  -- N = 1 + W^2 has trace 4 >= rank; compare with 2N - N^2
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + W * W := ⟨_, rfl⟩
  have Ns : N.transpose = N := by rw [hN, Matrix.transpose_add, Matrix.transpose_mul, sk]; simp
  have q1 : (N * (2 - N)).trace ≤ (N * (2 - N)).rank := by
    refine trace_le_rank _ ?_ ?_
    · rw [Matrix.transpose_mul, Matrix.transpose_sub, Ns]
      have : (2 : Matrix (Fin 10) (Fin 10) ℝ).transpose = 2 := by
        rw [← one_add_one_eq_two, Matrix.transpose_add, Matrix.transpose_one]
      rw [this]; noncomm_ring
    · intro x
      have e : N * (2 - N) = 1 - (1 - N) * (1 - N) := by noncomm_ring
      have s1 : (1 - N).transpose = 1 - N := by rw [Matrix.transpose_sub, Ns, Matrix.transpose_one]
      rw [e, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← mv_sym s1]
      have p : 0 ≤ ((1 - N) *ᵥ x) ⬝ᵥ ((1 - N) *ᵥ x) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      linarith
  have q2 : ((N * (2 - N)).rank : ℝ) ≤ 4 := by
    have rNN : N.rank ≤ 4 := by rw [hN]; exact rN4
    have := (Matrix.rank_mul_le_left N (2 - N)).trans rNN
    exact_mod_cast this
  have q3 : N * (2 - N) = N + (N - N * N) := by noncomm_ring
  have q4 : N - N * N = ((E * V) * W).transpose * ((E * V) * W) := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (E * V).transpose, ← N2, sk, hN]
    noncomm_ring
  have q5 : ((E * V) * W) = 0 := by
    apply (trz _).2
    rw [← q4]
    have : (N * (2 - N)).trace = N.trace + (N - N * N).trace := by rw [q3, Matrix.trace_add]
    have q6 : N.trace = 4 := by rw [hN, t3, h6]; norm_num
    linarith
  have q7 : (1 + W * W) * W = 0 := by rw [N2, Matrix.mul_assoc, q5, Matrix.mul_zero]
  rw [Matrix.add_mul, Matrix.one_mul] at q7
  exact (neg_eq_of_add_eq_zero_right q7).symm

abbrev Mt := Matrix (Fin 10) (Fin 10) ℝ

/-- trace inequality for two members of the family -/
theorem ineq (a b : Mt) (al be : ℝ) (hal : 0 < al) (sa : a.transpose = -a) (sb : b.transpose = -b)
    (ca : a * a * a = -(al • a)) (pol : a * a * b + a * b * a + b * a * a = -(al • b)) (tb : (b * b).trace = -6 * be) :
    3 * al * be ≤ (a * a * (b * b)).trace ∧ ((a * a * (b * b)).trace ≤ 3 * al * be → a * b * a = 0) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = a * b * a := ⟨_, rfl⟩
  have aZa : a * Z * a = al • Z := by
    have h := congrArg (fun K => a * K * a) pol
    have e1 : a * (a * a * b + a * b * a + b * a * a) * a = (a * a * a) * (b * a) + a * Z * a + (a * b) * (a * a * a) := by
      rw [hZ]; noncomm_ring
    simp only [e1, ca] at h
    have e2 : -(al • a) * (b * a) = -(al • Z) := by rw [hZ, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc]
    have e3 : a * b * -(al • a) = -(al • Z) := by rw [hZ, Matrix.mul_neg, Matrix.mul_smul]
    have e4 : a * -(al • b) * a = -(al • Z) := by rw [hZ, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e2, e3, e4] at h
    have : a * Z * a = -(al • Z) + al • Z + al • Z := by rw [← h]; abel
    rw [this]; abel
  have t1 : (Z * Z).trace = al * (Z * b).trace := by
    have : Z * Z = a * (b * a * Z) := by nth_rw 1 [hZ]; noncomm_ring
    rw [this, Matrix.trace_mul_comm]
    have : b * a * Z * a = b * (a * Z * a) := by noncomm_ring
    rw [this, aZa, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm, smul_eq_mul]
  have t2 : 2 * (a * a * (b * b)).trace + (Z * b).trace = 6 * al * be := by
    have h := congrArg (fun K => (K * b).trace) pol
    have e1 : (a * a * b + a * b * a + b * a * a) * b = a * a * (b * b) + Z * b + b * (a * a * b) := by rw [hZ]; noncomm_ring
    have e2 : a * a * b * b = a * a * (b * b) := by noncomm_ring
    simp only [e1, Matrix.trace_add, Matrix.trace_mul_comm b, e2, Matrix.neg_mul, Matrix.smul_mul, Matrix.trace_neg,
      Matrix.trace_smul, tb, smul_eq_mul] at h
    linarith
  have Zs : Z.transpose = -Z := by
    rw [hZ, Matrix.transpose_mul, Matrix.transpose_mul, sa, sb]; noncomm_ring
  have t3 : (Z.transpose * Z).trace = al * (2 * (a * a * (b * b)).trace - 6 * al * be) := by
    rw [Zs, Matrix.neg_mul, Matrix.trace_neg, t1]
    have : (Z * b).trace = 6 * al * be - 2 * (a * a * (b * b)).trace := by linarith
    rw [this]; ring
  have z := trz Z
  rw [t3] at z
  constructor
  · have := (mul_nonneg_iff_of_pos_left hal).1 z.1
    linarith
  · intro h
    rw [← hZ]
    apply z.2
    exact mul_nonpos_of_nonneg_of_nonpos hal.le (by linarith)

set_option maxHeartbeats 4000000 in
/-- the algebraic contradiction -/
theorem final (W : Fin 5 → Mt) (sk : ∀ i, (W i).transpose = -W i) (c3 : ∀ i, W i * W i * W i = -W i)
    (sw : ∀ i j, i ≠ j → W i * W i * W j + W j * (W i * W i) = -W j)
    (rev : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → W i * W j * W k = -(W k * W j * W i))
    (tr : (W 0 * W 0).trace = -6) : False := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 5 → Bool → Mt, ∀ i b, Q i b = cond b (-(W i * W i)) (1 + W i * W i) := ⟨_, fun _ _ => rfl⟩
  have QT : ∀ i, Q i true = -(W i * W i) := fun i => hQ i true
  have QF : ∀ i, Q i false = 1 + W i * W i := fun i => hQ i false
  have mv : ∀ i j b, i ≠ j → Q i b * W j = W j * Q i (!b) := by
    intro i j b h
    have := sw i j h
    have e : W i * W i * W j = -W j - W j * (W i * W i) := eq_sub_of_add_eq this
    cases b
    · rw [Bool.not_false, QT, QF, Matrix.add_mul, e]; noncomm_ring
    · rw [Bool.not_true, QT, QF, Matrix.neg_mul, e]; noncomm_ring
  have mvl : ∀ i j b (Z : Mt), i ≠ j → Q i b * (W j * Z) = W j * (Q i (!b) * Z) := by
    intro i j b Z h; rw [← Matrix.mul_assoc, mv i j b h, Matrix.mul_assoc]
  have ww : ∀ i (Z : Mt), W i * (W i * Z) = -(Q i true * Z) := by
    intro i Z; rw [QT, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have cmT : ∀ i j b, i ≠ j → Q i b * (W j * W j) = (W j * W j) * Q i b := by
    intro i j b h; rw [← Matrix.mul_assoc, mv i j b h, Matrix.mul_assoc, mv i j _ h, Bool.not_not, Matrix.mul_assoc]
  have cm : ∀ i j a b, i ≠ j → Q i a * Q j b = Q j b * Q i a := by
    intro i j a b h
    cases b
    · rw [QF, Matrix.mul_add, Matrix.add_mul, cmT i j a h, Matrix.mul_one, Matrix.one_mul]
    · rw [QT, Matrix.mul_neg, Matrix.neg_mul, cmT i j a h]
  have lc : ∀ i j a b (Z : Mt), i ≠ j → Q i a * (Q j b * Z) = Q j b * (Q i a * Z) := by
    intro i j a b Z h; rw [← Matrix.mul_assoc, cm i j a b h, Matrix.mul_assoc]
  have QQ : ∀ i b, Q i b * Q i b = Q i b := by
    intro i b
    have e : W i * W i * (W i * W i) = -(W i * W i) := by rw [← Matrix.mul_assoc, c3, Matrix.neg_mul]
    cases b
    · have e' : (1 + W i * W i) * (1 + W i * W i) = 1 + W i * W i + W i * W i + W i * W i * (W i * W i) := by noncomm_ring
      rw [QF, e', e]; abel
    · rw [QT, Matrix.neg_mul, Matrix.mul_neg, e, neg_neg]
  have QQl : ∀ i b (Z : Mt), Q i b * (Q i b * Z) = Q i b * Z := by intro i b Z; rw [← Matrix.mul_assoc, QQ]
  have Qs : ∀ i b, (Q i b).transpose = Q i b := by
    intro i b
    cases b
    · rw [QF, Matrix.transpose_add, Matrix.transpose_mul, sk]; simp
    · rw [QT, Matrix.transpose_neg, Matrix.transpose_mul, sk]; simp
  obtain ⟨G, hG⟩ : ∃ G : Bool → Bool → Bool → Bool → Bool → Mt, ∀ a b c d e,
      G a b c d e = Q 0 a * (Q 1 b * (Q 2 c * (Q 3 d * Q 4 e))) := ⟨_, fun _ _ _ _ _ => rfl⟩
  have GG : ∀ a b c d e, G a b c d e * G a b c d e = G a b c d e := by
    intro a b c d e
    rw [hG]
    simp only [Matrix.mul_assoc]
    rw [lc 4 0 _ _ _ (by decide), lc 3 0 _ _ _ (by decide), lc 2 0 _ _ _ (by decide), lc 1 0 _ _ _ (by decide), QQl,
      lc 4 1 _ _ _ (by decide), lc 3 1 _ _ _ (by decide), lc 2 1 _ _ _ (by decide), QQl,
      lc 4 2 _ _ _ (by decide), lc 3 2 _ _ _ (by decide), QQl, lc 4 3 _ _ _ (by decide), QQl, QQ]
  have Gs : ∀ a b c d e, (G a b c d e).transpose = G a b c d e := by
    intro a b c d e
    rw [hG]
    simp only [Matrix.transpose_mul, Qs, Matrix.mul_assoc]
    rw [lc 4 3 _ _ _ (by decide), lc 4 2 _ _ _ (by decide), lc 4 1 _ _ _ (by decide), cm 4 0 _ _ (by decide),
      lc 3 2 _ _ _ (by decide), lc 3 1 _ _ _ (by decide), lc 3 0 _ _ _ (by decide),
      lc 2 1 _ _ _ (by decide), lc 2 0 _ _ _ (by decide), lc 1 0 _ _ _ (by decide)]
  have pr : ∀ S : Mt, S * S = S → S.transpose = S → S.trace = S.rank ∧ S.rank + (1 - S).rank = 10 := by
    have q : ∀ S : Mt, S * S = S → S.transpose = S → S.trace ≤ S.rank := by
      intro S h1 h2
      refine trace_le_rank S h2 fun x => ?_
      have s1 : (1 - S).transpose = 1 - S := by rw [Matrix.transpose_sub, h2, Matrix.transpose_one]
      have p : 0 ≤ ((1 - S) *ᵥ x) ⬝ᵥ ((1 - S) *ᵥ x) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have e : (1 - S) * (1 - S) = 1 - S := by
        have : (1 - S) * (1 - S) = 1 - S - S + S * S := by noncomm_ring
        rw [this, h1]; abel
      rw [mv_sym s1, Matrix.mulVec_mulVec, e, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at p
      linarith
    intro S h1 h2
    have e : (1 - S) * (1 - S) = 1 - S := by
      have : (1 - S) * (1 - S) = 1 - S - S + S * S := by noncomm_ring
      rw [this, h1]; abel
    have a := q S h1 h2
    have b := q (1 - S) e (by rw [Matrix.transpose_sub, h2, Matrix.transpose_one])
    have c := Matrix.rank_add_rank_le_card_of_mul_eq_zero (show S * (1 - S) = 0 by rw [Matrix.mul_sub, h1, Matrix.mul_one, sub_self])
    simp only [Fintype.card_fin] at c
    have c' : (S.rank : ℝ) + (1 - S).rank ≤ 10 := by exact_mod_cast c
    rw [Matrix.trace_sub, Matrix.trace_one] at b
    simp only [Fintype.card_fin, Nat.cast_ofNat] at b
    refine ⟨by linarith, ?_⟩
    have : (10:ℝ) ≤ S.rank + (1 - S).rank := by linarith
    have : 10 ≤ S.rank + (1 - S).rank := by exact_mod_cast this
    omega
  obtain ⟨n, hn⟩ : ∃ n : Bool → Bool → Bool → Bool → Bool → ℕ, ∀ a b c d e, (G a b c d e).trace = n a b c d e :=
    ⟨fun a b c d e => (G a b c d e).rank, fun a b c d e => (pr _ (GG a b c d e) (Gs a b c d e)).1⟩
  -- exchange
  have ex : ∀ i (R R' : Mt), R * W i = W i * R' → (Q i true * R).trace = (Q i true * R').trace := by
    intro i R R' h
    rw [QT, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_neg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, h, Matrix.mul_assoc]
  have x0 : ∀ b c d e, n true b c d e = n true (!b) (!c) (!d) (!e) := by
    intro b c d e
    have : ((n true b c d e : ℕ) : ℝ) = n true (!b) (!c) (!d) (!e) := by
      rw [← hn, ← hn, hG, hG]
      apply ex
      simp only [Matrix.mul_assoc]
      rw [mv 4 0 _ (by decide), mvl 3 0 _ _ (by decide), mvl 2 0 _ _ (by decide), mvl 1 0 _ _ (by decide)]
    exact_mod_cast this
  have x1 : ∀ a c d e, n a true c d e = n (!a) true (!c) (!d) (!e) := by
    intro a c d e
    have : ((n a true c d e : ℕ) : ℝ) = n (!a) true (!c) (!d) (!e) := by
      rw [← hn, ← hn, hG, hG, lc 0 1 _ _ _ (by decide), lc 0 1 _ _ _ (by decide)]
      apply ex
      simp only [Matrix.mul_assoc]
      rw [mv 4 1 _ (by decide), mvl 3 1 _ _ (by decide), mvl 2 1 _ _ (by decide), mvl 0 1 _ _ (by decide)]
    exact_mod_cast this
  have x2 : ∀ a b d e, n a b true d e = n (!a) (!b) true (!d) (!e) := by
    intro a b d e
    have : ((n a b true d e : ℕ) : ℝ) = n (!a) (!b) true (!d) (!e) := by
      rw [← hn, ← hn, hG, hG, lc 1 2 _ _ _ (by decide), lc 0 2 _ _ _ (by decide), lc 1 2 _ _ _ (by decide),
        lc 0 2 _ _ _ (by decide)]
      apply ex
      simp only [Matrix.mul_assoc]
      rw [mv 4 2 _ (by decide), mvl 3 2 _ _ (by decide), mvl 1 2 _ _ (by decide), mvl 0 2 _ _ (by decide)]
    exact_mod_cast this
  have x3 : ∀ a b c e, n a b c true e = n (!a) (!b) (!c) true (!e) := by
    intro a b c e
    have : ((n a b c true e : ℕ) : ℝ) = n (!a) (!b) (!c) true (!e) := by
      rw [← hn, ← hn, hG, hG, lc 2 3 _ _ _ (by decide), lc 1 3 _ _ _ (by decide), lc 0 3 _ _ _ (by decide),
        lc 2 3 _ _ _ (by decide), lc 1 3 _ _ _ (by decide), lc 0 3 _ _ _ (by decide)]
      apply ex
      simp only [Matrix.mul_assoc]
      rw [mv 4 3 _ (by decide), mvl 2 3 _ _ (by decide), mvl 1 3 _ _ (by decide), mvl 0 3 _ _ (by decide)]
    exact_mod_cast this
  have x4 : ∀ a b c d, n a b c d true = n (!a) (!b) (!c) (!d) true := by
    intro a b c d
    have : ((n a b c d true : ℕ) : ℝ) = n (!a) (!b) (!c) (!d) true := by
      rw [← hn, ← hn, hG, hG, cm 3 4 _ _ (by decide), lc 2 4 _ _ _ (by decide), lc 1 4 _ _ _ (by decide),
        lc 0 4 _ _ _ (by decide), cm 3 4 _ _ (by decide), lc 2 4 _ _ _ (by decide), lc 1 4 _ _ _ (by decide),
        lc 0 4 _ _ _ (by decide)]
      apply ex
      simp only [Matrix.mul_assoc]
      rw [mv 3 4 _ (by decide), mvl 2 4 _ _ (by decide), mvl 1 4 _ _ (by decide), mvl 0 4 _ _ (by decide)]
    exact_mod_cast this
  -- marginals
  have s1 : ∀ i, Q i true + Q i false = 1 := by intro i; rw [QT, QF]; abel
  have mar : ∀ a, (Q 0 a).trace = ∑ b, ∑ c, ∑ d, ∑ e, (n a b c d e : ℝ) := by
    intro a
    have : Q 0 a = ∑ b, ∑ c, ∑ d, ∑ e, G a b c d e := by
      simp only [hG, ← Matrix.mul_sum, Fintype.sum_bool, ← Matrix.mul_add, s1, Matrix.mul_one]
    conv_lhs => rw [this]
    simp only [Matrix.trace_sum, hn]
  have m1 := mar true
  have m0 := mar false
  rw [QT, Matrix.trace_neg, tr] at m1
  rw [QF, Matrix.trace_add, tr, Matrix.trace_one] at m0
  simp only [Fintype.sum_bool, Fintype.card_fin] at m1 m0
  have m1' : 6 = (n true true true true true + n true true true true false + (n true true true false true + n true true true false false)) +
      (n true true false true true + n true true false true false + (n true true false false true + n true true false false false)) +
      ((n true false true true true + n true false true true false + (n true false true false true + n true false true false false)) +
      (n true false false true true + n true false false true false + (n true false false false true + n true false false false false))) := by
    apply Nat.cast_injective (R := ℝ); push_cast; linarith [m1]
  have m0' : 4 = (n false true true true true + n false true true true false + (n false true true false true + n false true true false false)) +
      (n false true false true true + n false true false true false + (n false true false false true + n false true false false false)) +
      ((n false false true true true + n false false true true false + (n false false true false true + n false false true false false)) +
      (n false false false true true + n false false false true false + (n false false false false true + n false false false false false))) := by
    apply Nat.cast_injective (R := ℝ); push_cast; norm_num at m0; linarith [m0]
  -- parity
  obtain ⟨k, hk⟩ : ∃ k, n true true true false false = 2 * k := by
    obtain ⟨X, hX⟩ : ∃ X, X = W 2 * W 4 * W 1 * W 3 * W 0 := ⟨_, rfl⟩
    have Xs : X.transpose = -X := by
      have e0 : X.transpose = -(W 0 * W 3 * W 1 * W 4 * W 2) := by
        rw [hX]; simp only [Matrix.transpose_mul, sk]; noncomm_ring
      have e1 : W 0 * W 3 * W 1 * W 4 * W 2 = X := by
        calc W 0 * W 3 * W 1 * W 4 * W 2 = -(W 1 * W 3 * W 0) * W 4 * W 2 := by
              rw [rev 0 3 1 (by decide) (by decide) (by decide)]
          _ = -(W 1 * W 3 * (W 0 * W 4 * W 2)) := by noncomm_ring
          _ = W 1 * W 3 * W 2 * W 4 * W 0 := by rw [rev 0 4 2 (by decide) (by decide) (by decide)]; noncomm_ring
          _ = -(W 2 * (W 3 * W 1 * W 4) * W 0) := by
              rw [rev 1 3 2 (by decide) (by decide) (by decide)]; noncomm_ring
          _ = X := by rw [rev 3 1 4 (by decide) (by decide) (by decide), hX]; noncomm_ring
      rw [e0, e1]
    have XX : X * X = -(G true true true false false) := by
      have e2 : X * X = -(X.transpose * X) := by rw [Xs, Matrix.neg_mul, neg_neg]
      have e3 : X.transpose * X = -(W 0 * (W 3 * (W 1 * (W 4 * (W 2 * (W 2 * (W 4 * (W 1 * (W 3 * (W 0 * 1)))))))))) := by
        nth_rw 2 [hX]; rw [hX]; simp only [Matrix.transpose_mul, sk]; noncomm_ring
      rw [e2, e3, neg_inj, ww, mvl 2 4 _ _ (by decide), Matrix.mul_neg, ww, mvl 2 1 _ _ (by decide), mvl 4 1 _ _ (by decide),
        neg_neg, ww, mvl 2 3 _ _ (by decide), mvl 4 3 _ _ (by decide), mvl 1 3 _ _ (by decide), Matrix.mul_neg, ww,
        mvl 2 0 _ _ (by decide), mvl 4 0 _ _ (by decide), mvl 1 0 _ _ (by decide), mvl 3 0 _ _ (by decide), neg_neg, ww,
        neg_neg, hG, Matrix.mul_one]
      simp only [Bool.not_true, Bool.not_false]
      rw [lc 3 1 _ _ _ (by decide), cm 4 2 _ _ (by decide), lc 3 2 _ _ _ (by decide)]
    obtain ⟨k, hk⟩ := even_ker X
    have p := pr _ (GG true true true false false) (Gs true true true false false)
    rw [XX, ← sub_eq_add_neg] at hk
    refine ⟨k, ?_⟩
    have p1 := p.1
    rw [hn] at p1
    have p1' : n true true true false false = (G true true true false false).rank := by exact_mod_cast p1
    have p2 := p.2
    omega
  have y0 := fun b c d => x0 b c d true
  have y0' := fun b c d => x0 b c d false
  have y1 := fun a c d => x1 a c d true
  have y2 := fun a b d => x2 a b d true
  have y3 := fun a b c => x3 a b c true
  have y3' := fun a b c => x3 a b c false
  have y4 := x4
  simp only [Bool.forall_bool, Bool.not_true, Bool.not_false] at y0 y0' y1 y2 y3 y3' y4
  omega

theorem core (B : Fin 10 → Matrix (Fin 15) (Fin 6) ℝ)
    (BB : ∀ y : Fin 10 → ℝ, (∑ s, y s • B s).transpose * (∑ s, y s • B s) = (y ⬝ᵥ y) • 1)
    (hb : ∀ (y : Fin 10 → ℝ) (r : Fin 6 → ℝ), y ⬝ᵥ y = 1 → r ⬝ᵥ r = 1 →
      ∑ t, ∑ i, ((B t *ᵥ r) ⬝ᵥ (∑ s, y s • B s).col i) ^ 2 ≤ 4) : False := by
  have bb : ∀ (y : Fin 10 → ℝ) (r r' : Fin 6 → ℝ), ((∑ s, y s • B s) *ᵥ r) ⬝ᵥ ((∑ s, y s • B s) *ᵥ r') = (y ⬝ᵥ y) * (r ⬝ᵥ r') := by
    intro y r r'
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, BB, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  have e1 : ∀ s, ∑ k, (Pi.single s 1 : Fin 10 → ℝ) k • B k = B s := by
    intro s; simp [Pi.single_apply, ite_smul]
  have e2 : ∀ s t, ∑ k, (Pi.single s 1 + Pi.single t 1 : Fin 10 → ℝ) k • B k = B s + B t := by
    intro s t
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, e1]
  have pol : ∀ s t r r', (B s *ᵥ r) ⬝ᵥ (B t *ᵥ r') + (B t *ᵥ r) ⬝ᵥ (B s *ᵥ r') = 2 * (1 : Mt) s t * (r ⬝ᵥ r') := by
    intro s t r r'
    have h := bb (Pi.single s 1 + Pi.single t 1) r r'
    have h1 := bb (Pi.single s 1) r r'
    have h2 := bb (Pi.single t 1) r r'
    rw [e2] at h
    rw [e1] at h1 h2
    have h3 : (Pi.single s 1 + Pi.single t 1 : Fin 10 → ℝ) ⬝ᵥ (Pi.single s 1 + Pi.single t 1) = 2 + 2 * (1 : Mt) s t := by
      simp only [add_dotProduct, dotProduct_add, single_dotProduct, one_mul, Pi.single_eq_same, Matrix.one_apply, Pi.single_apply, eq_comm (a := t) (b := s)]
      ring
    have h4 : ∀ s, (Pi.single s 1 : Fin 10 → ℝ) ⬝ᵥ Pi.single s 1 = 1 := by intro s; simp
    rw [h4, one_mul] at h1 h2
    rw [h3] at h
    simp only [Matrix.add_mulVec, add_dotProduct, dotProduct_add] at h
    linarith
  obtain ⟨U, hU⟩ : ∃ U : (Fin 6 → ℝ) → Matrix (Fin 15) (Fin 10) ℝ, ∀ r, U r = Matrix.of fun k s => (B s *ᵥ r) k := ⟨_, fun _ => rfl⟩
  have Ue : ∀ r r' s t, ((U r).transpose * U r') s t = (B s *ᵥ r) ⬝ᵥ (B t *ᵥ r') := by
    intro r r' s t; rw [hU, hU]; rfl
  have U1 : ∀ r, r ⬝ᵥ r = 1 → (U r).transpose * U r = 1 := by
    intro r hr
    ext s t
    have := pol s t r r
    rw [Ue]
    rw [dotProduct_comm (B t *ᵥ r), hr] at this
    linarith
  have Usk : ∀ r r', r ⬝ᵥ r' = 0 → ((U r).transpose * U r').transpose = -((U r).transpose * U r') := by
    intro r r' hr
    ext s t
    have := pol s t r r'
    rw [Matrix.transpose_apply, Matrix.neg_apply, Ue, Ue]
    rw [hr] at this
    linarith
  have Uv : ∀ r y, U r *ᵥ y = (∑ s, y s • B s) *ᵥ r := by
    intro r y
    ext k
    rw [hU, Matrix.sum_mulVec, Finset.sum_apply]
    change ∑ s, (B s *ᵥ r) k * y s = _
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; exact mul_comm _ _
  obtain ⟨z, hz⟩ : ∃ z : Fin 6 → ℝ, z = Matrix.vecCons 1 0 := ⟨_, rfl⟩
  have zz : z ⬝ᵥ z = 1 := by rw [hz]; simp [Matrix.cons_dotProduct_cons]
  obtain ⟨L, hL⟩ : ∃ L : (Fin 5 → ℝ) →ₗ[ℝ] Mt, ∀ a, L a = (U z).transpose * U (Matrix.vecCons 0 a) := by
    refine ⟨{ toFun := fun a => (U z).transpose * U (Matrix.vecCons 0 a), map_add' := ?_, map_smul' := ?_ }, fun a => rfl⟩
    · intro a b
      ext s t
      have : (Matrix.vecCons 0 (a + b) : Fin 6 → ℝ) = Matrix.vecCons 0 a + Matrix.vecCons 0 b := by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [Matrix.add_apply, Ue, Ue, Ue, this, Matrix.mulVec_add, dotProduct_add]
    · intro c a
      ext s t
      have : (Matrix.vecCons 0 (c • a) : Fin 6 → ℝ) = c • Matrix.vecCons 0 a := by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [Matrix.smul_apply, Ue, Ue, this, Matrix.mulVec_smul, dotProduct_smul, RingHom.id_apply]
  have Ls : ∀ a, (L a).transpose = -L a := by
    intro a; rw [hL]; apply Usk; rw [hz]; simp [Matrix.cons_dotProduct_cons]
  have P1 : ∀ a, a ⬝ᵥ a = 1 → (L a * L a).trace ≤ -6 ∧ ((L a * L a).trace = -6 → L a * L a * L a = -L a) := by
    intro a ha
    exact pair (U z) (U (Matrix.vecCons 0 a)) (U1 z zz) (U1 _ (by simpa [Matrix.cons_dotProduct_cons] using ha)) (L a) (hL a) (Ls a)
  have sc : ∀ {m : ℕ} (a : Fin m → ℝ), a ≠ 0 → ∃ c : ℝ, 0 < c ∧ a ⬝ᵥ a = c * c ∧ (c⁻¹ • a) ⬝ᵥ (c⁻¹ • a) = 1 ∧ a = c • (c⁻¹ • a) := by
    intro m a ha
    have p0 : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have p : 0 < a ⬝ᵥ a := lt_of_le_of_ne p0 fun h => ha (dotProduct_self_eq_zero.1 h.symm)
    have q := Real.mul_self_sqrt p0
    have q' := Real.sqrt_pos.2 p
    refine ⟨Real.sqrt (a ⬝ᵥ a), q', q.symm, ?_, ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      nth_rw 3 [← q]
      field_simp
    · rw [smul_smul, mul_inv_cancel₀ q'.ne', one_smul]
  have P2 : ∀ a, (L a * L a).trace ≤ -6 * (a ⬝ᵥ a) := by
    intro a
    by_cases ha : a = 0
    · rw [ha]; simp
    obtain ⟨c, c0, c1, c2, c3⟩ := sc a ha
    have h := (P1 _ c2).1
    rw [c1]
    nth_rw 1 2 [c3]
    rw [map_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    nlinarith [mul_pos c0 c0]
  obtain ⟨e, he⟩ : ∃ e : Fin 5 → Fin 5 → ℝ, ∀ i, e i = Pi.single i 1 := ⟨_, fun _ => rfl⟩
  have ee : ∀ i j, e i ⬝ᵥ e j = (1 : Matrix (Fin 5) (Fin 5) ℝ) i j := by
    intro i j; rw [he, he, single_dotProduct, one_mul, Matrix.one_apply, Pi.single_apply]
  -- the bound
  have B1 : ∀ y, y ⬝ᵥ y = 1 → ∑ j, (L (e j) *ᵥ y) ⬝ᵥ (L (e j) *ᵥ y) ≤ 3 := by
    intro y hy
    have h := hb y z hy zz
    have h1 : ∀ t i, (B t *ᵥ z) ⬝ᵥ (∑ s, y s • B s).col i = (((U z).transpose * U (Pi.single i 1)) *ᵥ y) t := by
      intro t i
      rw [← Matrix.mulVec_mulVec, Uv, Matrix.mulVec_single_one, hU]; rfl
    simp only [h1] at h
    rw [Finset.sum_comm, Fin.sum_univ_succ] at h
    have h2 : (Pi.single 0 1 : Fin 6 → ℝ) = z := by
      rw [hz]; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have h3 : ∀ j : Fin 5, (Pi.single j.succ 1 : Fin 6 → ℝ) = Matrix.vecCons 0 (e j) := by
      intro j; rw [he]; ext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp [Pi.single_apply]
    rw [h2, U1 z zz, Matrix.one_mulVec] at h
    simp only [h3, ← hL] at h
    have h4 : ∑ t, y t ^ 2 = 1 := by rw [← hy]; exact Finset.sum_congr rfl fun t _ => pow_two _
    have h5 : ∑ j, (L (e j) *ᵥ y) ⬝ᵥ (L (e j) *ᵥ y) = ∑ j, ∑ t, (L (e j) *ᵥ y) t ^ 2 :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => (pow_two _).symm
    rw [h5]; linarith
  have B2 : ∀ x, ∑ j, (L (e j) *ᵥ x) ⬝ᵥ (L (e j) *ᵥ x) ≤ 3 * (x ⬝ᵥ x) := by
    intro x
    by_cases hx : x = 0
    · rw [hx]; simp
    obtain ⟨c, c0, c1, c2, c3⟩ := sc x hx
    have h := B1 _ c2
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← Finset.mul_sum] at h
    rw [c1]
    have h6 := mul_le_mul_of_nonneg_left h (mul_pos c0 c0).le
    have h7 : c * c * (c⁻¹ * (c⁻¹ * ∑ j, (L (e j) *ᵥ x) ⬝ᵥ (L (e j) *ᵥ x))) = ∑ j, (L (e j) *ᵥ x) ⬝ᵥ (L (e j) *ᵥ x) := by
      field_simp
    linarith
  have qf : ∀ a (x : Fin 10 → ℝ), x ⬝ᵥ (L a * L a) *ᵥ x = -((L a *ᵥ x) ⬝ᵥ (L a *ᵥ x)) := by
    intro a x
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Ls, Matrix.neg_mulVec, neg_dotProduct]
  have t6 : ∀ j, (L (e j) * L (e j)).trace ≤ -6 := by
    intro j; have := P2 (e j); rw [ee, Matrix.one_apply_eq] at this; linarith
  have t30 : ∑ j, (L (e j) * L (e j)).trace ≤ -30 := by
    refine (Finset.sum_le_sum fun j _ => t6 j).trans ?_
    simp; norm_num
  have S0 : (3:ℝ) • (1 : Mt) + ∑ j, L (e j) * L (e j) = 0 := by
    apply psd0
    · rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.transpose_mul, Ls, neg_mul_neg]
    · intro x
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_smul, dotProduct_sum]
      simp only [qf, Finset.sum_neg_distrib, smul_eq_mul]
      linarith [B2 x]
    · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_sum]
      simp only [Fintype.card_fin, smul_eq_mul]
      norm_num
      linarith
  have S1 : ∑ j, L (e j) * L (e j) = -((3:ℝ) • (1 : Mt)) := (neg_eq_of_add_eq_zero_right S0).symm
  have T0 : ∑ j, (L (e j) * L (e j)).trace = -30 := by
    rw [← Matrix.trace_sum, S1, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_one]; norm_num
  have Lsum : ∀ a, L a = ∑ j, a j • L (e j) := by
    intro a
    have : a = ∑ j, a j • e j := by
      ext i; simp [he, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    rw [map_sum]; simp only [map_smul]
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Fin 5) (Fin 5) ℝ, ∀ i j, S i j = -(L (e i) * L (e j)).trace - 6 * (1 : Matrix (Fin 5) (Fin 5) ℝ) i j :=
    ⟨Matrix.of fun i j => _, fun i j => rfl⟩
  have Sq : ∀ x, x ⬝ᵥ S *ᵥ x = -(L x * L x).trace - 6 * (x ⬝ᵥ x) := by
    intro x
    have a1 : (L x * L x).trace = ∑ i, ∑ j, x i * (x j * (L (e i) * L (e j)).trace) := by
      rw [Lsum x, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have a2 : x ⬝ᵥ x = ∑ i, ∑ j, x i * (x j * (1 : Matrix (Fin 5) (Fin 5) ℝ) i j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.one_apply]
    rw [a1, a2, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hS]; ring
  have SZ : S = 0 := by
    apply psd0
    · ext i j
      rw [Matrix.transpose_apply, hS, hS, Matrix.trace_mul_comm, Matrix.one_apply, Matrix.one_apply]; simp only [eq_comm]
    · intro x; rw [Sq]; linarith [P2 x]
    · have : S.trace = ∑ i, (-(L (e i) * L (e i)).trace - 6) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.diag_apply, hS, Matrix.one_apply_eq, mul_one]
      rw [this, Finset.sum_sub_distrib, Finset.sum_neg_distrib, T0]; simp; norm_num
  have T2 : ∀ a, (L a * L a).trace = -6 * (a ⬝ᵥ a) := by
    intro a
    have := Sq a
    rw [SZ, Matrix.zero_mulVec, dotProduct_zero] at this
    linarith
  have cub : ∀ a, L a * L a * L a = -((a ⬝ᵥ a) • L a) := by
    intro a
    by_cases ha : a = 0
    · rw [ha]; simp
    obtain ⟨c, c0, c1, c2, c3⟩ := sc a ha
    have h := (P1 _ c2).2 (by rw [T2, c2]; norm_num)
    have h8 : L a = c • L (c⁻¹ • a) := by rw [← map_smul, ← c3]
    rw [c1, h8, smul_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, smul_neg]
    rw [mul_assoc]
  have PL : ∀ a b, a ⬝ᵥ b = 0 → L a * L a * L b + L a * L b * L a + L b * L a * L a = -((a ⬝ᵥ a) • L b) := by
    intro a b hab
    have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hab
    have h1 := cub (a + b)
    have h2 := cub (a - b)
    have h3 := cub b
    have n1 : (a + b) ⬝ᵥ (a + b) = a ⬝ᵥ a + b ⬝ᵥ b := by simp only [add_dotProduct, dotProduct_add, hab, hba]; ring
    have n2 : (a - b) ⬝ᵥ (a - b) = a ⬝ᵥ a + b ⬝ᵥ b := by simp only [sub_dotProduct, dotProduct_sub, hab, hba]; ring
    rw [n1, map_add] at h1
    rw [n2, map_sub] at h2
    have h4 : (2:ℝ) • (L a * L a * L b + L a * L b * L a + L b * L a * L a) =
        (L a + L b) * (L a + L b) * (L a + L b) - (L a - L b) * (L a - L b) * (L a - L b) - (2:ℝ) • (L b * L b * L b) := by
      rw [two_smul, two_smul]; noncomm_ring
    rw [h1, h2, h3] at h4
    have h5 : (2:ℝ) • (L a * L a * L b + L a * L b * L a + L b * L a * L a) = (2:ℝ) • (-((a ⬝ᵥ a) • L b)) := by
      rw [h4]; module
    exact smul_right_injective Mt (two_ne_zero (α := ℝ)) h5
  have IQ : ∀ a b, a ⬝ᵥ b = 0 → 0 < a ⬝ᵥ a → 3 * (a ⬝ᵥ a) * (b ⬝ᵥ b) ≤ (L a * L a * (L b * L b)).trace ∧
      ((L a * L a * (L b * L b)).trace ≤ 3 * (a ⬝ᵥ a) * (b ⬝ᵥ b) → L a * L b * L a = 0) :=
    fun a b hab ha => ineq (L a) (L b) _ _ ha (Ls a) (Ls b) (cub a) (PL a b hab) (T2 b)
  have ei : ∀ i, e i ⬝ᵥ e i = 1 := fun i => by rw [ee, Matrix.one_apply_eq]
  have ej : ∀ i j, i ≠ j → e i ⬝ᵥ e j = 0 := fun i j h => by rw [ee, Matrix.one_apply_ne h]
  have D3 : ∀ i j, i ≠ j → (L (e i) * L (e i) * (L (e j) * L (e j))).trace = 3 := by
    intro i j hij
    have low : ∀ k, i ≠ k → 3 ≤ (L (e i) * L (e i) * (L (e k) * L (e k))).trace := by
      intro k hk
      have := (IQ (e i) (e k) (ej i k hk) (by rw [ei]; norm_num)).1
      rw [ei, ei] at this; linarith
    have di : (L (e i) * L (e i) * (L (e i) * L (e i))).trace = 6 := by
      rw [← Matrix.mul_assoc, cub, ei, one_smul, Matrix.neg_mul, Matrix.trace_neg, T2, ei]; norm_num
    have tot : ∑ k, (L (e i) * L (e i) * (L (e k) * L (e k))).trace = 18 := by
      rw [← Matrix.trace_sum, ← Matrix.mul_sum, S1, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_neg,
        Matrix.trace_smul, T2, ei]; norm_num
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), di,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)] at tot
    have r3 : ∑ k ∈ (Finset.univ.erase i).erase j, (3:ℝ) ≤ ∑ k ∈ (Finset.univ.erase i).erase j, (L (e i) * L (e i) * (L (e k) * L (e k))).trace :=
      Finset.sum_le_sum fun k hk => low k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i)] at r3
    simp at r3
    norm_num at r3
    have := low j hij
    linarith
  have Z1 : ∀ i j, i ≠ j → L (e i) * L (e j) * L (e i) = 0 := by
    intro i j hij
    apply (IQ (e i) (e j) (ej i j hij) (by rw [ei]; norm_num)).2
    rw [D3 i j hij, ei, ei]; norm_num
  have Z2 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → L (e i) * L (e j) * L (e k) = -(L (e k) * L (e j) * L (e i)) := by
    intro i j k hij hjk hik
    have n1 : (e i + e k) ⬝ᵥ (e i + e k) = 2 := by
      simp only [add_dotProduct, dotProduct_add, ei, ej i k hik, ej k i hik.symm]; norm_num
    have n2 : (e i - e k) ⬝ᵥ (e i - e k) = 2 := by
      simp only [sub_dotProduct, dotProduct_sub, ei, ej i k hik, ej k i hik.symm]; norm_num
    have o1 : (e i + e k) ⬝ᵥ e j = 0 := by rw [add_dotProduct, ej i j hij, ej k j hjk.symm]; norm_num
    have o2 : (e i - e k) ⬝ᵥ e j = 0 := by rw [sub_dotProduct, ej i j hij, ej k j hjk.symm]; norm_num
    have q1 := IQ _ _ o1 (by rw [n1]; norm_num)
    have q2 := (IQ _ _ o2 (by rw [n2]; norm_num)).1
    rw [n1, ei, map_add] at q1
    rw [n2, ei, map_sub] at q2
    have s : ((L (e i) + L (e k)) * (L (e i) + L (e k)) * (L (e j) * L (e j))).trace + ((L (e i) - L (e k)) * (L (e i) - L (e k)) * (L (e j) * L (e j))).trace = 12 := by
      have s1 : (L (e i) + L (e k)) * (L (e i) + L (e k)) * (L (e j) * L (e j)) + (L (e i) - L (e k)) * (L (e i) - L (e k)) * (L (e j) * L (e j)) =
          (L (e i) * L (e i) * (L (e j) * L (e j)) + L (e i) * L (e i) * (L (e j) * L (e j))) +
          (L (e k) * L (e k) * (L (e j) * L (e j)) + L (e k) * L (e k) * (L (e j) * L (e j))) := by noncomm_ring
      rw [← Matrix.trace_add, s1]
      simp only [Matrix.trace_add, D3 i j hij, D3 k j hjk.symm]; norm_num
    have q3 := q1.2 (by linarith)
    have q4 : (L (e i) + L (e k)) * L (e j) * (L (e i) + L (e k)) = L (e i) * L (e j) * L (e i) + L (e k) * L (e j) * L (e k) +
        (L (e i) * L (e j) * L (e k) + L (e k) * L (e j) * L (e i)) := by noncomm_ring
    rw [q4, Z1 i j hij, Z1 k j hjk.symm, zero_add, zero_add] at q3
    exact eq_neg_of_add_eq_zero_left q3
  refine final (fun i => L (e i)) (fun i => Ls _) (fun i => ?_) (fun i j hij => ?_) Z2 ?_
  · have := cub (e i); rwa [ei, one_smul] at this
  · have := PL (e i) (e j) (ej i j hij)
    rw [Z1 i j hij, ei, one_smul, add_zero, Matrix.mul_assoc (L (e j))] at this
    exact this
  · have := T2 (e 0); rw [ei] at this; linarith

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨B, BB, hb⟩
  exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.core B BB hb
