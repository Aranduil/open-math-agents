import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-
Block problem A_s = (0, B_s^T; B_s, 0) with B_s of size 15 x 6 and vectors v_as in R^15, split in three cases.
Put V(y,k) = sum y_a k_s v_as.
* H1: a statement on normed bilinear maps R^10 x R^6 -> R^15 only (no v): sum_(t,i) <B_t r, B(y) e_i>^2 <= 4 for all unit
  y, r is impossible. (For each unit r the mean over y is at least 4, thus only the equality case is left.)
* H2: V(y,y) is not zero for some y.
* H3: V(y,y) = 0 for all y and V(y,.) is injective on the orthogonal complement of some unit y.
Proved here: if V(y,y) = 0 and V(y,k) = 0 for a unit k orthogonal to y, then B(y)^T B(k) = 0, the vectors V(y,t) are in
the orthogonal complement (dimension 3) of the images of B(y) and B(k), and a trace estimate gives the bound in H1.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

open scoped BigOperators Matrix

/-- There is no normed bilinear map B from R^10 x R^6 to R^15 with sum_(t,i) <B_t r, B(y) e_i>^2 <= 4 for all unit
vectors y and r. -/
def H1 : Prop :=
 ¬ ∃ B : Fin 10 → Matrix (Fin 15) (Fin 6) ℝ,
 (∀ y : Fin 10 → ℝ, (∑ s, y s • B s).transpose * (∑ s, y s • B s) = (y ⬝ᵥ y) • 1) ∧
 ∀ (y : Fin 10 → ℝ) (r : Fin 6 → ℝ), y ⬝ᵥ y = 1 → r ⬝ᵥ r = 1 →
  ∑ t, ∑ i, ((B t *ᵥ r) ⬝ᵥ (∑ s, y s • B s).col i) ^ 2 ≤ 4

/-- The block problem has no solution with V(y,y) not zero for some y. -/
def H2 : Prop :=
 ¬ ∃ (B : Fin 10 → Matrix (Fin 15) (Fin 6) ℝ) (v : Fin 10 → Fin 10 → Fin 15 → ℝ),
 (∀ y : Fin 10 → ℝ, (∑ s, y s • B s).transpose * (∑ s, y s • B s) = (y ⬝ᵥ y) • 1) ∧
 (∀ a s t, (B s).transpose *ᵥ v a t + (B t).transpose *ᵥ v a s = 0) ∧
 (∀ (y : Fin 10 → ℝ) (r : Fin 6 → ℝ) (f : Fin 15 → ℝ),
 let w s := ∑ a, y a • v a s
 let C := ∑ s, y s • B s
 let n s := f ⬝ᵥ B s *ᵥ r
 let h := C.transpose *ᵥ f
 let G := ∑ s, (w s ⬝ᵥ f) • ((B s).transpose *ᵥ f)
 let K := ∑ s, (n s • w s + (w s ⬝ᵥ f) • B s *ᵥ r)
 h ⬝ᵥ G + (C *ᵥ r) ⬝ᵥ K = 0 ∧ (C *ᵥ h) ⬝ᵥ K = (y ⬝ᵥ y) * ∑ s, (w s ⬝ᵥ f) * n s ∧
 (f ⬝ᵥ C *ᵥ r) ^ 2 + G ⬝ᵥ G + K ⬝ᵥ K + (y ⬝ᵥ y) * ∑ s, n s ^ 2 - 2 * ∑ s, n s * ((B s *ᵥ r) ⬝ᵥ C *ᵥ h) -
  (r ⬝ᵥ r + f ⬝ᵥ f) * (h ⬝ᵥ h + (y ⬝ᵥ y) * (r ⬝ᵥ r)) +
  ∑ s, (((B s).transpose *ᵥ f) ⬝ᵥ h + (B s *ᵥ r) ⬝ᵥ C *ᵥ r) ^ 2 = 0 ∧
 ∑ a, n a * ∑ s, (v a s ⬝ᵥ f) * n s = 0 ∧
 (∑ a, (∑ s, (v a s ⬝ᵥ f) * n s) ^ 2) + (∑ s, n s • ((B s).transpose *ᵥ f)) ⬝ᵥ (∑ s, n s • ((B s).transpose *ᵥ f)) +
  (∑ s, n s • B s *ᵥ r) ⬝ᵥ (∑ s, n s • B s *ᵥ r) = (r ⬝ᵥ r + f ⬝ᵥ f) * ∑ s, n s ^ 2) ∧
 ∃ y : Fin 10 → ℝ, ∑ s, y s • ∑ a, y a • v a s ≠ 0

/-- The block problem has no solution with V(y,y) = 0 for all y and V(y,.) injective on the complement of a unit y. -/
def H3 : Prop :=
 ¬ ∃ (B : Fin 10 → Matrix (Fin 15) (Fin 6) ℝ) (v : Fin 10 → Fin 10 → Fin 15 → ℝ),
 (∀ y : Fin 10 → ℝ, (∑ s, y s • B s).transpose * (∑ s, y s • B s) = (y ⬝ᵥ y) • 1) ∧
 (∀ a s t, (B s).transpose *ᵥ v a t + (B t).transpose *ᵥ v a s = 0) ∧
 (∀ (y : Fin 10 → ℝ) (r : Fin 6 → ℝ) (f : Fin 15 → ℝ),
 let w s := ∑ a, y a • v a s
 let C := ∑ s, y s • B s
 let n s := f ⬝ᵥ B s *ᵥ r
 let h := C.transpose *ᵥ f
 let G := ∑ s, (w s ⬝ᵥ f) • ((B s).transpose *ᵥ f)
 let K := ∑ s, (n s • w s + (w s ⬝ᵥ f) • B s *ᵥ r)
 h ⬝ᵥ G + (C *ᵥ r) ⬝ᵥ K = 0 ∧ (C *ᵥ h) ⬝ᵥ K = (y ⬝ᵥ y) * ∑ s, (w s ⬝ᵥ f) * n s ∧
 (f ⬝ᵥ C *ᵥ r) ^ 2 + G ⬝ᵥ G + K ⬝ᵥ K + (y ⬝ᵥ y) * ∑ s, n s ^ 2 - 2 * ∑ s, n s * ((B s *ᵥ r) ⬝ᵥ C *ᵥ h) -
  (r ⬝ᵥ r + f ⬝ᵥ f) * (h ⬝ᵥ h + (y ⬝ᵥ y) * (r ⬝ᵥ r)) +
  ∑ s, (((B s).transpose *ᵥ f) ⬝ᵥ h + (B s *ᵥ r) ⬝ᵥ C *ᵥ r) ^ 2 = 0 ∧
 ∑ a, n a * ∑ s, (v a s ⬝ᵥ f) * n s = 0 ∧
 (∑ a, (∑ s, (v a s ⬝ᵥ f) * n s) ^ 2) + (∑ s, n s • ((B s).transpose *ᵥ f)) ⬝ᵥ (∑ s, n s • ((B s).transpose *ᵥ f)) +
  (∑ s, n s • B s *ᵥ r) ⬝ᵥ (∑ s, n s • B s *ᵥ r) = (r ⬝ᵥ r + f ⬝ᵥ f) * ∑ s, n s ^ 2) ∧
 (∀ y : Fin 10 → ℝ, ∑ s, y s • ∑ a, y a • v a s = 0) ∧
 ∃ y : Fin 10 → ℝ, y ⬝ᵥ y = 1 ∧ ∀ k : Fin 10 → ℝ, k ⬝ᵥ y = 0 → ∑ s, k s • ∑ a, y a • v a s = 0 → k = 0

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

/-- Bessel inequality for the images B_s h. -/
theorem bessel (b : Fin 10 → Fin 15 → ℝ) (H : ℝ) (hH : 0 ≤ H) (hb : ∀ s t, b s ⬝ᵥ b t = if s = t then H else 0)
    (f : Fin 15 → ℝ) : H * ∑ s, (f ⬝ᵥ b s) ^ 2 ≤ H ^ 2 * (f ⬝ᵥ f) ∨ H = 0 := by
  rcases hH.lt_or_eq with h0 | h0
  · left
    obtain ⟨z, hz⟩ : ∃ z, z = ∑ s, (f ⬝ᵥ b s) • b s := ⟨_, rfl⟩
    have h1 : z ⬝ᵥ z = H * ∑ s, (f ⬝ᵥ b s) ^ 2 := by
      rw [hz]
      simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, hb, smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    have h2 : f ⬝ᵥ z = ∑ s, (f ⬝ᵥ b s) ^ 2 := by
      rw [hz, dotProduct_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [dotProduct_smul, smul_eq_mul]; ring
    have h3 : 0 ≤ (H • f - z) ⬝ᵥ (H • f - z) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, h1, dotProduct_comm z f, h2] at h3
    nlinarith
  · right; exact h0.symm

theorem bound (B : Fin 10 → Matrix (Fin 15) (Fin 6) ℝ) (y k : Fin 10 → ℝ) (w : Fin 10 → Fin 15 → ℝ)
    (BB : ∀ y : Fin 10 → ℝ, (∑ s, y s • B s).transpose * (∑ s, y s • B s) = (y ⬝ᵥ y) • 1)
    (hw : ∀ s t, (B s).transpose *ᵥ w t + (B t).transpose *ᵥ w s = 0)
    (C : Matrix (Fin 15) (Fin 6) ℝ) (hC : C = ∑ s, y s • B s)
    (E8 : ∀ (r : Fin 6 → ℝ) (f : Fin 15 → ℝ),
      (f ⬝ᵥ C *ᵥ r) ^ 2 + (∑ s, (w s ⬝ᵥ f) • ((B s).transpose *ᵥ f)) ⬝ᵥ (∑ s, (w s ⬝ᵥ f) • ((B s).transpose *ᵥ f)) +
        (∑ s, ((f ⬝ᵥ B s *ᵥ r) • w s + (w s ⬝ᵥ f) • B s *ᵥ r)) ⬝ᵥ (∑ s, ((f ⬝ᵥ B s *ᵥ r) • w s + (w s ⬝ᵥ f) • B s *ᵥ r)) +
        (y ⬝ᵥ y) * ∑ s, (f ⬝ᵥ B s *ᵥ r) ^ 2 -
        2 * ∑ s, (f ⬝ᵥ B s *ᵥ r) * ((B s *ᵥ r) ⬝ᵥ C *ᵥ (C.transpose *ᵥ f)) -
        (r ⬝ᵥ r + f ⬝ᵥ f) * ((C.transpose *ᵥ f) ⬝ᵥ (C.transpose *ᵥ f) + (y ⬝ᵥ y) * (r ⬝ᵥ r)) +
        ∑ s, (((B s).transpose *ᵥ f) ⬝ᵥ (C.transpose *ᵥ f) + (B s *ᵥ r) ⬝ᵥ C *ᵥ r) ^ 2 = 0)
    (hy : y ⬝ᵥ y = 1) (hk : k ⬝ᵥ k = 1) (hky : k ⬝ᵥ y = 0) (wy : ∑ s, y s • w s = 0) (wk : ∑ s, k s • w s = 0)
    (r : Fin 6 → ℝ) (hr : r ⬝ᵥ r = 1) : ∑ t, ∑ i, ((B t *ᵥ r) ⬝ᵥ C.col i) ^ 2 ≤ 4 := by
  have adj : ∀ (S : Matrix (Fin 15) (Fin 6) ℝ) f r, (S.transpose *ᵥ f) ⬝ᵥ r = f ⬝ᵥ S *ᵥ r := by
    intro S f r; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have com : ∀ (z : Fin 10 → ℝ) r, (∑ s, z s • B s) *ᵥ r = ∑ s, z s • B s *ᵥ r := by
    intro z r; simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
  -- scalar products of the vectors B_s r
  have iso : ∀ (z z' : Fin 10 → ℝ) r, ((∑ s, z s • B s) *ᵥ r) ⬝ᵥ ((∑ s, z' s • B s) *ᵥ r) = (z ⬝ᵥ z') * (r ⬝ᵥ r) := by
    have q : ∀ (z : Fin 10 → ℝ) r, ((∑ s, z s • B s) *ᵥ r) ⬝ᵥ ((∑ s, z s • B s) *ᵥ r) = (z ⬝ᵥ z) * (r ⬝ᵥ r) := by
      intro z r
      rw [← adj, Matrix.mulVec_mulVec, BB, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
    intro z z' r
    have a := q (z + z') r
    have b := q z r
    have c := q z' r
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Matrix.add_mulVec, dotProduct_add, add_dotProduct] at a
    rw [b, c, dotProduct_comm ((∑ s, z' s • B s) *ᵥ r), dotProduct_comm z' z] at a
    linarith
  have sing : ∀ s, ∑ t, (Pi.single s 1 : Fin 10 → ℝ) t • B t = B s := by
    intro s; rw [Finset.sum_eq_single s] <;> simp +contextual [Pi.single_apply]
  have bb : ∀ s t r, (B s *ᵥ r) ⬝ᵥ (B t *ᵥ r) = if s = t then r ⬝ᵥ r else 0 := by
    intro s t r
    have := iso (Pi.single s 1) (Pi.single t 1) r
    rw [sing, sing] at this
    rw [this]
    by_cases h : s = t
    · subst h; simp
    · simp [h, Ne.symm h]
  have bz : ∀ s (z : Fin 10 → ℝ) r, (B s *ᵥ r) ⬝ᵥ ((∑ s, z s • B s) *ᵥ r) = z s * (r ⬝ᵥ r) := by
    intro s z r
    have := iso (Pi.single s 1) z r
    rw [sing] at this
    rw [this]; simp
  have sk : ∀ s t x, w t ⬝ᵥ B s *ᵥ x = -(w s ⬝ᵥ B t *ᵥ x) := by
    intro s t x
    have := congrArg (fun u => u ⬝ᵥ x) (hw s t)
    simp only [add_dotProduct, adj, zero_dotProduct] at this
    linarith
  have wz : ∀ z : Fin 10 → ℝ, ∑ s, z s • w s = 0 → ∀ t x, w t ⬝ᵥ (∑ s, z s • B s) *ᵥ x = 0 := by
    intro z hz t x
    rw [com, dotProduct_sum]
    have : ∀ s, w t ⬝ᵥ z s • B s *ᵥ x = -((z s • w s) ⬝ᵥ B t *ᵥ x) := by
      intro s; rw [dotProduct_smul, sk, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    simp only [this, Finset.sum_neg_distrib, ← sum_dotProduct, hz, zero_dotProduct, neg_zero]
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin 15) (Fin 6) ℝ, D = ∑ s, k s • B s := ⟨_, rfl⟩
  have wC : ∀ t x, w t ⬝ᵥ C *ᵥ x = 0 := by rw [hC]; exact wz y wy
  have wD : ∀ t x, w t ⬝ᵥ D *ᵥ x = 0 := by rw [hD]; exact wz k wk
  have Csum : ∀ (g : Fin 10 → ℝ) (F : (Fin 15 → ℝ)) r, (∀ s, g s = F ⬝ᵥ B s *ᵥ r) → ∑ s, y s * g s = F ⬝ᵥ C *ᵥ r := by
    intro g F r hg
    rw [hC, com, dotProduct_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [hg, dotProduct_smul, smul_eq_mul]
  -- the images of B(y) and B(k) are orthogonal
  have flat : ∀ r : Fin 6 → ℝ, r ⬝ᵥ r = 1 → C.transpose *ᵥ (D *ᵥ r) = 0 := by
    intro r hr
    have e := E8 r (D *ᵥ r)
    have n1 : ∀ s, (D *ᵥ r) ⬝ᵥ B s *ᵥ r = k s := by intro s; rw [dotProduct_comm, hD, bz, hr, mul_one]
    have n2 : (D *ᵥ r) ⬝ᵥ (D *ᵥ r) = 1 := by rw [hD, iso, hk, hr, one_mul]
    have n3 : (D *ᵥ r) ⬝ᵥ C *ᵥ r = 0 := by rw [hD, hC, iso, hky, zero_mul]
    have n4 : ∀ s, (B s *ᵥ r) ⬝ᵥ C *ᵥ r = y s := by intro s; rw [hC, bz, hr, mul_one]
    obtain ⟨h, hh⟩ : ∃ h, h = C.transpose *ᵥ (D *ᵥ r) := ⟨_, rfl⟩
    have n5 : ∑ s, k s * ((B s *ᵥ r) ⬝ᵥ C *ᵥ h) = h ⬝ᵥ h := by
      nth_rw 2 [hh]
      rw [adj, hD, com, sum_dotProduct]
      exact Finset.sum_congr rfl fun s _ => by rw [smul_dotProduct, smul_eq_mul]
    have n6 : ∑ s, k s ^ 2 = 1 := by rw [← hk]; exact Finset.sum_congr rfl fun i _ => by ring
    have n7 : ∑ s, y s ^ 2 = 1 := by rw [← hy]; exact Finset.sum_congr rfl fun i _ => by ring
    have n8 : ∑ s, (((B s).transpose *ᵥ (D *ᵥ r)) ⬝ᵥ h + y s) ^ 2 =
        ∑ s, ((D *ᵥ r) ⬝ᵥ B s *ᵥ h) ^ 2 + 2 * (h ⬝ᵥ h) + 1 := by
      have : h ⬝ᵥ h = ∑ s, y s * ((D *ᵥ r) ⬝ᵥ B s *ᵥ h) := by
        rw [Csum _ (D *ᵥ r) h fun _ => rfl]
        nth_rw 1 [hh]
        rw [adj]
      rw [this, ← n7, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [adj]; ring
    simp only [n1, n2, n3, n4, wD, zero_smul, add_zero, Finset.sum_const_zero, wk, zero_dotProduct, hy, hr, ← hh, n5, n6, n8] at e
    have b := bessel (fun s => B s *ᵥ h) (h ⬝ᵥ h) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      (fun s t => bb s t h) (D *ᵥ r)
    rw [n2] at b
    have e2 : ∑ s, ((D *ᵥ r) ⬝ᵥ B s *ᵥ h) ^ 2 = 2 * (h ⬝ᵥ h) := by linarith
    have h0 : h ⬝ᵥ h = 0 := by
      rcases b with b | b
      · simp only [e2] at b
        nlinarith [mul_self_nonneg (h ⬝ᵥ h)]
      · exact b
    rw [← hh]; exact dotProduct_self_eq_zero.1 h0
  have CD : C.transpose * D = 0 := by
    ext i j
    have := congrFun (flat (Pi.single j 1) (by simp)) i
    rw [Matrix.mulVec_mulVec] at this
    simpa using this
  have CC : C.transpose * C = 1 := by rw [hC, BB, hy, one_smul]
  have DD : D.transpose * D = 1 := by rw [hD, BB, hk, one_smul]
  have DC : D.transpose * C = 0 := by
    have := congrArg Matrix.transpose CD
    simpa [Matrix.transpose_mul] using this
  -- the matrix of the vectors w
  obtain ⟨R, hR⟩ : ∃ R : Matrix (Fin 15) (Fin 15) ℝ, R = (Matrix.of w).transpose * Matrix.of w := ⟨_, rfl⟩
  have rR : R.rank ≤ 3 := by
    have h1 : Matrix.of w * Matrix.fromCols C D = 0 := by
      ext t (i | i)
      · have := wC t (Pi.single i 1)
        simpa [Matrix.mul_apply, dotProduct] using this
      · have := wD t (Pi.single i 1)
        simpa [Matrix.mul_apply, dotProduct] using this
    have h2 : R * Matrix.fromCols C D = 0 := by rw [hR, Matrix.mul_assoc, h1, Matrix.mul_zero]
    have h3 := Matrix.rank_add_rank_le_card_of_mul_eq_zero h2
    have h4 : (Matrix.fromCols C D).rank = 12 := by
      rw [← Matrix.rank_transpose_mul_self]
      have : (Matrix.fromCols C D).transpose * Matrix.fromCols C D = 1 := by
        rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, CC, CD, DC, DD, Matrix.fromBlocks_one]
      rw [this, Matrix.rank_one]; simp
    rw [h4] at h3
    simp at h3
    omega
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin 15) (Fin 10) ℝ, U = (Matrix.of fun t => B t *ᵥ r).transpose := ⟨_, rfl⟩
  have UU : U.transpose * U = 1 := by
    ext s t
    have := bb s t r
    rw [hr] at this
    rw [Matrix.one_apply, ← this, hU]; rfl
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin 15) (Fin 15) ℝ, E = 1 - U * U.transpose := ⟨_, rfl⟩
  have Es : E.transpose = E := by rw [hE]; simp [Matrix.transpose_mul]
  have UE : U.transpose * E = 0 := by rw [hE, Matrix.mul_sub, ← Matrix.mul_assoc, UU]; simp
  have EE : E * E = E := by
    nth_rw 1 [hE]; rw [Matrix.sub_mul, Matrix.mul_assoc, UE]; simp
  -- the quadratic relation on the complement of the image of U
  have rel : ∀ f : Fin 15 → ℝ, (∀ s, f ⬝ᵥ B s *ᵥ r = 0) →
      ∑ s, (w s ⬝ᵥ f) ^ 2 = f ⬝ᵥ f - (C.transpose *ᵥ f) ⬝ᵥ (C.transpose *ᵥ f) := by
    intro f hf
    have key : ∀ c : ℝ, c ^ 4 * ((∑ s, (w s ⬝ᵥ f) • ((B s).transpose *ᵥ f)) ⬝ᵥ (∑ s, (w s ⬝ᵥ f) • ((B s).transpose *ᵥ f)) -
        (f ⬝ᵥ f) * ((C.transpose *ᵥ f) ⬝ᵥ (C.transpose *ᵥ f)) + ∑ s, (((B s).transpose *ᵥ f) ⬝ᵥ (C.transpose *ᵥ f)) ^ 2) +
        c ^ 2 * (∑ s, (w s ⬝ᵥ f) ^ 2 + (C.transpose *ᵥ f) ⬝ᵥ (C.transpose *ᵥ f) - f ⬝ᵥ f) = 0 := by
      intro c
      have e := E8 r (c • f)
      have n4 : ∀ s, (B s *ᵥ r) ⬝ᵥ C *ᵥ r = y s := by intro s; rw [hC, bz, hr, mul_one]
      have n3 : f ⬝ᵥ C *ᵥ r = 0 := by
        rw [← Csum (fun _ => 0) f r fun s => (hf s).symm]; simp
      have n7 : ∑ s, y s ^ 2 = 1 := by rw [← hy]; exact Finset.sum_congr rfl fun i _ => by ring
      have g1 : ∑ s, (w s ⬝ᵥ (c • f)) • ((B s).transpose *ᵥ (c • f)) =
          (c ^ 2) • ∑ s, (w s ⬝ᵥ f) • ((B s).transpose *ᵥ f) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun s _ => by
          rw [dotProduct_smul, Matrix.mulVec_smul, smul_smul, smul_smul, smul_eq_mul]; congr 1; ring
      have g2 : (∑ s, (w s ⬝ᵥ (c • f)) • B s *ᵥ r) ⬝ᵥ (∑ s, (w s ⬝ᵥ (c • f)) • B s *ᵥ r) = c ^ 2 * ∑ s, (w s ⬝ᵥ f) ^ 2 := by
        simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, bb, hr, smul_eq_mul, mul_ite, mul_zero,
          mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      have g3 : ∑ s, (((B s).transpose *ᵥ (c • f)) ⬝ᵥ (C.transpose *ᵥ (c • f)) + y s) ^ 2 =
          c ^ 4 * ∑ s, (((B s).transpose *ᵥ f) ⬝ᵥ (C.transpose *ᵥ f)) ^ 2 +
          2 * c ^ 2 * ((C.transpose *ᵥ f) ⬝ᵥ (C.transpose *ᵥ f)) + 1 := by
        have : (C.transpose *ᵥ f) ⬝ᵥ (C.transpose *ᵥ f) = ∑ s, y s * (((B s).transpose *ᵥ f) ⬝ᵥ (C.transpose *ᵥ f)) := by
          rw [Csum _ f (C.transpose *ᵥ f) fun s => adj _ _ _, adj]
        rw [this, ← n7, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      have hf' : ∀ s, (c • f) ⬝ᵥ B s *ᵥ r = 0 := by intro s; rw [smul_dotProduct, hf, smul_zero]
      have n3' : (c • f) ⬝ᵥ C *ᵥ r = 0 := by rw [smul_dotProduct, n3, smul_zero]
      simp only [hf', n3', n4, hy, hr, zero_smul, zero_add, g2, g3] at e
      rw [g1] at e
      simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, zero_mul, Finset.sum_const_zero] at e
      have z0 : ∑ _x : Fin 10, (0:ℝ) ^ 2 = 0 := by simp
      rw [z0] at e
      linear_combination e
    have k1 := key 1
    have k2 := key 2
    linarith
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Fin 15) (Fin 15) ℝ, S = E * (1 - C * C.transpose) * E := ⟨_, rfl⟩
  have form : ∀ x, x ⬝ᵥ S *ᵥ x = (E *ᵥ x) ⬝ᵥ (E *ᵥ x) - (C.transpose *ᵥ (E *ᵥ x)) ⬝ᵥ (C.transpose *ᵥ (E *ᵥ x)) := by
    intro x
    rw [hS, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← mv_sym Es, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, adj]
  have SR : S = E * R * E := by
    have hs : (S - E * R * E).transpose = S - E * R * E := by
      rw [hS, hR]
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, Es, Matrix.transpose_one,
        Matrix.mul_assoc]
    have h0 := sym_zero _ hs (by
      intro x
      have f1 : ∀ s, (E *ᵥ x) ⬝ᵥ B s *ᵥ r = 0 := by
        intro s
        have := congrFun (congrArg (fun K => K *ᵥ x) UE) s
        simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec] at this
        rw [hU] at this
        rw [dotProduct_comm]; exact this
      have f2 := rel _ f1
      rw [Matrix.sub_mulVec, dotProduct_sub, form, ← f2, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← mv_sym Es,
        ← Matrix.mulVec_mulVec, hR, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, sub_eq_zero]
      exact Finset.sum_congr rfl fun s _ => by rw [pow_two]; rfl)
    exact sub_eq_zero.1 h0
  have t1 : S.trace ≤ 3 := by
    have hs : S.transpose = S := by
      rw [hS]
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, Es, Matrix.transpose_one,
        Matrix.mul_assoc]
    have a := trace_le_rank S hs (by
      intro x
      rw [form]
      have p1 : 0 ≤ (C.transpose *ᵥ (E *ᵥ x)) ⬝ᵥ (C.transpose *ᵥ (E *ᵥ x)) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have p2 : (E *ᵥ x) ⬝ᵥ (E *ᵥ x) = x ⬝ᵥ x - (U.transpose *ᵥ x) ⬝ᵥ (U.transpose *ᵥ x) := by
        rw [mv_sym Es, Matrix.mulVec_mulVec, EE, hE, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x U, ← Matrix.mulVec_transpose]
      have p3 : 0 ≤ (U.transpose *ᵥ x) ⬝ᵥ (U.transpose *ᵥ x) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      linarith)
    have b : S.rank ≤ R.rank := by
      rw [SR]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have c : (S.rank : ℝ) ≤ 3 := by exact_mod_cast b.trans rR
    exact a.trans c
  have t2 : S.trace = -1 + ∑ t, ∑ i, ((B t *ᵥ r) ⬝ᵥ C.col i) ^ 2 := by
    have s1 : S.trace = E.trace - (C.transpose * E * C).trace := by
      rw [hS, Matrix.trace_mul_comm, ← Matrix.mul_assoc, EE, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
        ← Matrix.mul_assoc, Matrix.trace_mul_comm (E * C), Matrix.mul_assoc]
    have s2 : E.trace = 5 := by
      rw [hE, Matrix.trace_sub, Matrix.trace_mul_comm, UU]; simp; norm_num
    have s3 : C.transpose * E * C = 1 - (U.transpose * C).transpose * (U.transpose * C) := by
      rw [hE, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, CC]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have s4 : ((U.transpose * C).transpose * (U.transpose * C)).trace = ∑ t, ∑ i, ((B t *ᵥ r) ⬝ᵥ C.col i) ^ 2 := by
      rw [Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := (U.transpose * C).transpose), Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
      rw [pow_two, hU]; rfl
    rw [s1, s2, s3, Matrix.trace_sub, s4]; simp; ring
  linarith

theorem main : H1 → H2 → H3 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3
  rintro ⟨B, v, BB, hv, hE⟩
  have c2 : ∀ y : Fin 10 → ℝ, ∑ s, y s • ∑ a, y a • v a s = 0 := by
    by_contra hc
    push Not at hc
    exact h2 ⟨B, v, BB, hv, hE, hc⟩
  refine h1 ⟨B, BB, fun y r hy hr => ?_⟩
  obtain ⟨k, k1, k2, k0⟩ : ∃ k : Fin 10 → ℝ, k ⬝ᵥ y = 0 ∧ ∑ s, k s • ∑ a, y a • v a s = 0 ∧ k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h3 ⟨B, v, BB, hv, hE, c2, y, hy, hc⟩
  have kp : 0 < k ⬝ᵥ k := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    fun h => k0 (dotProduct_self_eq_zero.1 h.symm)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * c * (k ⬝ᵥ k) = 1 := by
    refine ⟨(Real.sqrt (k ⬝ᵥ k))⁻¹, ?_⟩
    have h2 := Real.mul_self_sqrt kp.le
    have h3 := (Real.sqrt_pos.2 kp).ne'
    nth_rw 3 [← h2]
    field_simp
  refine bound B y (c • k) (fun s => ∑ a, y a • v a s) BB ?_ _ rfl (fun r f => (hE y r f).2.2.1) hy ?_ ?_ (c2 y) ?_ r hr
  · intro s t
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, ← Finset.sum_add_distrib, ← smul_add, hv, smul_zero,
      Finset.sum_const_zero]
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc]
  · rw [smul_dotProduct, k1, smul_zero]
  · have : ∑ s, (c • k) s • ∑ a, y a • v a s = c • ∑ s, k s • ∑ a, y a • v a s := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
    rw [this, k2, smul_zero]

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
