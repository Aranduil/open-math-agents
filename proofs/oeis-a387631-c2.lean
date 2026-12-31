import OMAStatements.S_oeis_a387631_c2
import Mathlib

/-!
Let `N` be the incidence matrix of the points and the `3 n` lines of the board. Then `N Nᵀ` is the adjacency matrix plus `3`
(`NNt`), and the graph is regular of degree `2 (n - 1)` (`deg`), so the Sombor matrix is a multiple of `N Nᵀ - 3`.

The matrices `N Nᵀ` and `Nᵀ N` have the same eigenvalues up to zeros. The matrix `Nᵀ N` belongs to the lines and splits by
the symmetry of the three directions into `L + 2 J` and two copies of `L - J` (`B_charpoly`). Here `L` is the diagonal
matrix of the lengths `n - a` of the lines, and `J a b` is `1` if the lines `a` and `b` of two directions meet on the board.
Both have explicit eigenvectors for `n` different eigenvalues, which are whole numbers (`root1` to `root5`).

The trace of `N Nᵀ - 3` is zero, so the energy is twice the sum of the negative parts, and only the eigenvalues below `3` of
`N Nᵀ` count (`energy_formula`). For `n ≥ 6` these are `0`, `1` and `2` with known multiplicities (`energy_large`).
-/

open Finset

namespace OMA.S_oeis_a387631_c2

private lemma sombor_symm {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (sombor G).IsHermitian := by
  ext u v
  simp [sombor, G.adj_comm, add_comm]

section eig
variable (n : ℕ)

private def J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => if (a : ℕ) + b < n then 1 else 0
private def L : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun a => (n : ℝ) - a

/-- An eigenvector from a function on ℕ with known partial sums. -/
private lemma eig_of (c l : ℝ) (f S : ℕ → ℝ) (h0 : S 0 = 0) (hS : ∀ m < n, S (m + 1) = S m + f m)
    (he : ∀ a < n, ((n : ℝ) - a) * f a + c * S (n - a) = l * f a) (hf : ∃ a < n, f a ≠ 0) :
    ((L n + c • J n).charpoly).IsRoot l := by
  have hSum : ∀ m ≤ n, ∑ b ∈ range m, f b = S m := by
    intro m
    induction m with
    | zero => intro _; simp [h0]
    | succ m ih => intro h; rw [sum_range_succ, ih (by omega), hS m (by omega)]
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  obtain ⟨a₀, ha₀, hne⟩ := hf
  refine ⟨fun a => f a, fun h => hne (by simpa using congrFun h ⟨a₀, ha₀⟩), ?_⟩
  ext a
  have hJ : (J n).mulVec (fun a : Fin n => f a) a = S (n - a) := by
    rw [← hSum (n - a) (by omega)]
    simp only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Fin.sum_univ_eq_sum_range (fun b => if (a : ℕ) + b < n then f b else 0), ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext b
    simp only [mem_filter, mem_range]
    omega
  have hL : (L n).mulVec (fun a : Fin n => f a) a = ((n : ℝ) - a) * f a := by
    simp [L, Matrix.mulVec_diagonal]
  have := he a a.2
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, hJ, hL, smul_eq_mul, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.zero_apply]
  linarith

private lemma root1 (k : ℕ) (hk : 2 * k < n) : ((L n + (-1 : ℝ) • J n).charpoly).IsRoot (k : ℝ) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 2 * k + d + 1 := ⟨n - 2 * k - 1, by omega⟩
  refine eig_of _ _ _ (fun a => if a < k then 0 else if a < k + d + 1 then -1 else if a = k + d + 1 then d + 1 else 0)
    (fun m => if m ≤ k then 0 else if m ≤ k + d + 1 then (k : ℝ) - m else 0) (by simp) ?_ ?_ ⟨k, by omega, by simp⟩
  · intro m hm
    split_ifs <;> first | omega | (push_cast; ring1) | skip
    all_goals first
      | (have e : m = k := (by omega); subst e; push_cast; ring1)
      | (have e : m = k + d + 1 := (by omega); subst e; push_cast; ring1)
  · intro a ha
    have hc : ((2 * k + d + 1 - a : ℕ) : ℝ) = 2 * k + d + 1 - a := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc]
    push_cast
    split_ifs <;> first | omega | ring1 | skip
    all_goals subst_vars; push_cast; ring1

private lemma root2 (k : ℕ) (hk : 2 * k + 1 < n) :
    ((L n + (-1 : ℝ) • J n).charpoly).IsRoot ((n : ℝ) - k) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 2 * k + d + 2 := ⟨n - 2 * k - 2, by omega⟩
  refine eig_of _ _ _ (fun a => if a < k then 0 else if a = k then -(d + 1) else if a < k + d + 2 then 1 else 0)
    (fun m => if m ≤ k then 0 else if m ≤ k + d + 2 then (m : ℝ) - (k + d + 2) else 0) (by simp) ?_ ?_
    ⟨k, by omega, by simp only [lt_irrefl, if_false, if_true, sub_self, mul_zero, sub_zero, ne_eq, neg_eq_zero, show k < k + d + 2 by omega]; positivity⟩
  · intro m hm
    split_ifs <;> first | omega | (push_cast; ring1) | skip
    all_goals first
      | (have e : m = k := (by omega); subst e; push_cast; ring1)
      | (have e : m = k + d + 2 := (by omega); subst e; push_cast; ring1)
  · intro a ha
    have hc : ((2 * k + d + 2 - a : ℕ) : ℝ) = 2 * k + d + 2 - a := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc]
    push_cast
    split_ifs <;> first | omega | ring1 | skip
    all_goals subst_vars; push_cast; ring1

private lemma root3 (k : ℕ) (hk : 2 * k + 1 < n) :
    ((L n + (2 : ℝ) • J n).charpoly).IsRoot (k : ℝ) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 2 * k + d + 2 := ⟨n - 2 * k - 2, by omega⟩
  refine eig_of _ _ _ (fun a => if a < k then 0 else if a < k + d + 2 then (d : ℝ) + 1 - 3 * ((a : ℝ) - k) else if a = k + d + 2 then ((d : ℝ) + 2) * (d + 1) / 2 else 0)
    (fun m => if m ≤ k then 0 else if m ≤ k + d + 2 then ((m : ℝ) - k) * (2 * (d + 1) - 3 * (m - k - 1)) / 2 else 0)
    (by simp) ?_ ?_ ⟨k, by omega, by simp only [lt_irrefl, if_false, if_true, sub_self, mul_zero, sub_zero, ne_eq, neg_eq_zero, show k < k + d + 2 by omega]; positivity⟩
  · intro m hm
    split_ifs <;> first | omega | (push_cast; ring1) | skip
    all_goals first
      | (have e : m = k := (by omega); subst e; push_cast; ring1)
      | (have e : m = k + d + 2 := (by omega); subst e; push_cast; ring1)
  · intro a ha
    have hc : ((2 * k + d + 2 - a : ℕ) : ℝ) = 2 * k + d + 2 - a := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc]
    push_cast
    split_ifs <;> first | omega | ring1 | skip
    all_goals subst_vars; push_cast; ring1

private lemma root4 (k : ℕ) (hk : 2 * k + 2 < n) :
    ((L n + (2 : ℝ) • J n).charpoly).IsRoot ((n : ℝ) - k) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 2 * k + d + 3 := ⟨n - 2 * k - 3, by omega⟩
  refine eig_of _ _ _ (fun a => if a < k then 0 else if a = k then ((d : ℝ) + 2) * (d + 1) / 2 else if a < k + d + 3 then 3 * ((a : ℝ) - k) - (2 * d + 5) else 0)
    (fun m => if m ≤ k then 0 else if m ≤ k + d + 3 then ((k : ℝ) + d + 3 - m) * (3 * (k + d + 3 - m) - (2 * d + 5)) / 2 else 0)
    (by simp) ?_ ?_ ⟨k, by omega, by simp only [lt_irrefl, if_false, if_true, sub_self, mul_zero, sub_zero, ne_eq, neg_eq_zero, show k < k + d + 2 by omega]; positivity⟩
  · intro m hm
    split_ifs <;> first | omega | (push_cast; ring1) | skip
    all_goals first
      | (have e : m = k := (by omega); subst e; push_cast; ring1)
      | (have e : m = k + d + 3 := (by omega); subst e; push_cast; ring1)
  · intro a ha
    have hc : ((2 * k + d + 3 - a : ℕ) : ℝ) = 2 * k + d + 3 - a := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc]
    push_cast
    split_ifs <;> first | omega | ring1 | skip
    all_goals subst_vars; push_cast; ring1

private lemma root5 (hn : 0 < n) : ((L n + (2 : ℝ) • J n).charpoly).IsRoot (2 * (n : ℝ) + 1) := by
  refine eig_of _ _ _ (fun a => (n : ℝ) - a) (fun m => (m : ℝ) * (2 * n - m + 1) / 2) (by simp) ?_ ?_
    ⟨0, hn, by simp; omega⟩
  · intro m _; push_cast; ring
  · intro a ha
    rw [Nat.cast_sub ha.le]; ring

end eig

section roots
open Polynomial

private lemma roots_sum {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (e : ℕ → ℕ)
    (he : ∀ i < n, K.charpoly.IsRoot (e i)) (hi : Set.InjOn e (range n)) (g : ℝ → ℝ) :
    (K.charpoly.roots.map g).sum = ∑ i ∈ range n, g (e i) := by
  have hi' : Set.InjOn (fun i => (e i : ℝ)) (range n) := fun a ha b hb h =>
    hi ha hb (Nat.cast_injective (R := ℝ) h)
  have hle : ((range n).image fun i => (e i : ℝ)).val ≤ K.charpoly.roots := by
    rw [Multiset.le_iff_subset (Finset.nodup _)]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (Finset.mem_val.mp hx)
    exact (mem_roots K.charpoly_monic.ne_zero).mpr (he i (mem_range.mp hi))
  have hc : K.charpoly.roots.card ≤ ((range n).image fun i => (e i : ℝ)).val.card := by
    rw [Finset.card_val, card_image_of_injOn hi', card_range]
    refine (card_roots' _).trans ?_
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [← Multiset.eq_of_le_of_card_le hle hc]
  exact sum_image (f := g) hi'

private def e1 (n i : ℕ) : ℕ := if 2 * i < n then i else i + 1
private def e2 (n i : ℕ) : ℕ := if 2 * i + 1 < n then i else if i + 1 < n then i + 2 else 2 * n + 1

private lemma sum1 (n : ℕ) (g : ℝ → ℝ) :
    ((L n + (-1 : ℝ) • J n).charpoly.roots.map g).sum = ∑ i ∈ range n, g (e1 n i) := by
  refine roots_sum _ _ (fun i hi => ?_) ?_ g
  · unfold e1
    split_ifs with h
    · exact root1 n i h
    · have := root2 n (n - 1 - i) (by omega)
      rwa [show (n : ℝ) - ((n - 1 - i : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring] at this
  · intro a ha b hb h
    simp only [coe_range, Set.mem_Iio] at ha hb
    simp only [e1] at h
    split_ifs at h <;> omega

private lemma sum2 (n : ℕ) (g : ℝ → ℝ) :
    ((L n + (2 : ℝ) • J n).charpoly.roots.map g).sum = ∑ i ∈ range n, g (e2 n i) := by
  refine roots_sum _ _ (fun i hi => ?_) ?_ g
  · unfold e2
    split_ifs with h h'
    · exact root3 n i h
    · have := root4 n (n - 2 - i) (by omega)
      rwa [show (n : ℝ) - ((n - 2 - i : ℕ) : ℝ) = ((i + 2 : ℕ) : ℝ) by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring] at this
    · have := root5 n (by omega)
      rwa [show 2 * (n : ℝ) + 1 = ((2 * n + 1 : ℕ) : ℝ) by push_cast; ring] at this
  · intro a ha b hb h
    simp only [coe_range, Set.mem_Iio] at ha hb
    simp only [e2] at h
    split_ifs at h <;> omega

/-- The Gram matrix of the lines of the board. -/
private def B (n : ℕ) : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℝ :=
  Matrix.of fun p q => if p.2 = q.2 then L n p.1 q.1 else J n p.1 q.1

private def Q : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 1, -1, 0; 1, 0, -1]
private noncomputable def Q' : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/3, 1/3, 1/3; 1/3, -2/3, 1/3; 1/3, 1/3, -2/3]

private def D (n : ℕ) (i : Fin 3) : Matrix (Fin n) (Fin n) ℝ :=
  L n + (if i = 0 then (2 : ℝ) else -1) • J n

private lemma B_charpoly (n : ℕ) : (B n).charpoly =
    (L n + (2 : ℝ) • J n).charpoly * (L n + (-1 : ℝ) • J n).charpoly ^ 2 := by
  let P : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℝ := Matrix.kroneckerMap (· * ·) 1 Q
  let P' : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℝ := Matrix.kroneckerMap (· * ·) 1 Q'
  have hQ : Q * Q' = 1 := by
    rw [Q, Q', Matrix.mul_fin_three, Matrix.one_fin_three]; norm_num
  have hQ' : Q' * Q = 1 := by
    rw [Q, Q', Matrix.mul_fin_three, Matrix.one_fin_three]; norm_num
  have hP : P * P' = 1 := by
    simp only [P, P', ← Matrix.mul_kronecker_mul, hQ, one_mul, Matrix.one_kronecker_one]
  have hP' : P' * P = 1 := by
    simp only [P, P', ← Matrix.mul_kronecker_mul, hQ', one_mul, Matrix.one_kronecker_one]
  have hBP : B n * P = P * Matrix.blockDiagonal (D n) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, P, Matrix.kroneckerMap_apply,
      Matrix.blockDiagonal_apply, Matrix.one_apply, B, Matrix.of_apply, D]
    have h1 : ∀ x : Fin n, (∑ k : Fin 3, (if i = k then L n a x else J n a x) *
        ((if x = b then (1 : ℝ) else 0) * Q k j)) =
        if x = b then ∑ k : Fin 3, (if i = k then L n a b else J n a b) * Q k j else 0 := by
      intro x
      split_ifs with h
      · subst h; simp
      · simp
    have h2 : ∀ x : Fin n, (∑ k : Fin 3, ((if a = x then (1 : ℝ) else 0) * Q i k) *
        (if k = j then (L n + (if k = 0 then (2 : ℝ) else -1) • J n) x b else 0)) =
        if a = x then Q i j * (L n + (if j = 0 then (2 : ℝ) else -1) • J n) a b else 0 := by
      intro x
      by_cases h : a = x
      · subst h
        rw [if_pos rfl, sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
        simp only [if_true, one_mul]
      · simp [h]
    simp only [h1, sum_ite_eq', mem_univ, if_true, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Q] <;> ring
  have hB : B n = (P * Matrix.blockDiagonal (D n)) * P' := by
    rw [← hBP, mul_assoc, hP, mul_one]
  rw [hB, Matrix.charpoly_mul_comm, ← mul_assoc, hP', one_mul]
  have hchar : (Matrix.blockDiagonal (D n)).charmatrix =
      Matrix.blockDiagonal fun i => (D n i).charmatrix := by
    ext ⟨a, i⟩ ⟨b, j⟩ : 1
    by_cases h : i = j
    · subst h
      by_cases h' : a = b
      · subst h'; simp [Matrix.charmatrix_apply]
      · simp [Matrix.charmatrix_apply, h']
    · simp [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply, h]
  rw [Matrix.charpoly, hchar, Matrix.det_blockDiagonal, Fin.prod_univ_three]
  simp only [D]
  simp only [Fin.isValue, if_true, if_false, one_ne_zero, show (2 : Fin 3) ≠ 0 by decide, mul_assoc, sq]
  rfl

end roots

section graph
variable {n : ℕ}

private lemma vsum (v : Vertex n) : ((v.1 0 : ℕ) : ℝ) + (v.1 1 : ℕ) + (v.1 2 : ℕ) = n - 1 := by
  have := congrArg (Nat.cast (R := ℝ)) v.2
  push_cast at this
  linarith

private lemma vext {u v : Vertex n} {i j : Fin 3} (hij : i ≠ j) (hi : u.1 i = v.1 i)
    (hj : u.1 j = v.1 j) : u = v := by
  have hu := u.2
  have hv := v.2
  apply Subtype.ext
  funext k
  apply Fin.ext
  have hi' := congrArg Fin.val hi
  have hj' := congrArg Fin.val hj
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> omega

private lemma count2 {i j : Fin 3} (hij : i ≠ j) (a b : Fin n) :
    #{v : Vertex n | v.1 i = a ∧ v.1 j = b} = if (a : ℕ) + b < n then 1 else 0 := by
  split_ifs with h
  · rw [card_eq_one]
    have key : ∃ v : Vertex n, v.1 i = a ∧ v.1 j = b := by
      let c : Fin n := ⟨n - 1 - a - b, by omega⟩
      have hc : (a : ℕ) + b + c + 1 = n := by simp only [c]; omega
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
      · exact ⟨⟨![a, b, c], by simp; omega⟩, by simp⟩
      · exact ⟨⟨![a, c, b], by simp; omega⟩, by simp⟩
      · exact ⟨⟨![b, a, c], by simp; omega⟩, by simp⟩
      · exact ⟨⟨![c, a, b], by simp; omega⟩, by simp⟩
      · exact ⟨⟨![b, c, a], by simp; omega⟩, by simp⟩
      · exact ⟨⟨![c, b, a], by simp; omega⟩, by simp⟩
    obtain ⟨v, hv⟩ := key
    refine ⟨v, ?_⟩
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hu => vext hij (hu.1.trans hv.1.symm) (hu.2.trans hv.2.symm), fun hu => hu ▸ hv⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro v - ⟨h1, h2⟩
    have hv := v.2
    subst h1 h2
    apply h
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega

private lemma count1 (i : Fin 3) (a : Fin n) : #{v : Vertex n | v.1 i = a} = n - a := by
  obtain ⟨j, hij⟩ : ∃ j, i ≠ j := ⟨i + 1, by fin_cases i <;> decide⟩
  rw [card_eq_sum_card_fiberwise (f := fun v => v.1 j) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))]
  simp only [filter_filter, count2 hij]
  rw [Fin.sum_univ_eq_sum_range (fun b => if (a : ℕ) + b < n then 1 else 0), sum_boole]
  rw [show (range n).filter (fun b => (a : ℕ) + b < n) = range (n - a) by
    ext b; simp only [mem_filter, mem_range]; omega]
  simp

private lemma cardV : (Fintype.card (Vertex n) : ℝ) = n * (n + 1) / 2 := by
  have h : Fintype.card (Vertex n) = ∑ a ∈ range n, (n - a) := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun v : Vertex n => v.1 0) (t := univ)
      (fun _ _ => mem_coe.mpr (mem_univ _))]
    simp only [count1]
    exact Fin.sum_univ_eq_sum_range (fun a => n - a) n
  have g : ∀ m : ℕ, ∑ a ∈ range m, (a : ℝ) = m * (m - 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [h, Nat.cast_sum, sum_congr rfl fun a ha => Nat.cast_sub (mem_range.mp ha).le,
    sum_sub_distrib, g, sum_const, card_range, nsmul_eq_mul]
  ring

/-- Incidence of points and lines. -/
private def N (n : ℕ) : Matrix (Vertex n) (Fin n × Fin 3) ℝ :=
  Matrix.of fun v p => if v.1 p.2 = p.1 then 1 else 0

private lemma NtN : (N n).transpose * N n = B n := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, N, B, Matrix.of_apply, ← ite_and,
    ite_mul, one_mul, zero_mul]
  rw [sum_boole]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, L, Matrix.diagonal_apply]
    by_cases h' : a = b
    · subst h'
      simp only [and_self, count1, if_true]
      exact Nat.cast_sub a.2.le
    · rw [if_neg h', filter_false_of_mem]
      · simp
      · rintro v - ⟨h1, h2⟩
        exact h' (h1.symm.trans h2)
  · rw [if_neg h, count2 h, J, Matrix.of_apply]
    split_ifs <;> simp

private lemma NNt (u v : Vertex n) : (N n * (N n).transpose) u v =
    if u = v then 3 else if (queen n).Adj u v then 1 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, N, Matrix.of_apply, Fintype.sum_prod_type_right,
    ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  split_ifs with h h'
  · subst h; simp
  · obtain ⟨-, i, hi⟩ := h'
    rw [sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      rw [if_neg]
      intro hj'
      exact h (vext hj hj'.symm hi)
    · simp
  · refine sum_eq_zero fun i _ => ?_
    rw [if_neg]
    intro hi
    exact h' ⟨h, i, hi.symm⟩

private lemma deg (u : Vertex n) : ((queen n).degree u : ℝ) = 2 * (n - 1) := by
  have h1 : ∑ v, (N n * (N n).transpose) u v = 3 + (queen n).degree u := by
    simp only [NNt]
    rw [← add_sum_erase _ _ (mem_univ u), if_pos rfl]
    congr 1
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, ← sum_boole]
    rw [← add_sum_erase _ (fun v => if (queen n).Adj u v then (1 : ℝ) else 0) (mem_univ u)]
    simp only [SimpleGraph.irrefl, if_false, zero_add]
    exact sum_congr rfl fun v hv => if_neg (ne_of_mem_erase hv).symm
  have h2 : ∑ v, (N n * (N n).transpose) u v = 3 * n - (n - 1) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, N, Matrix.of_apply,
      Fintype.sum_prod_type_right, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    rw [sum_comm]
    simp only [sum_boole, count1, Fin.sum_univ_three]
    rw [Nat.cast_sub (u.1 0).2.le, Nat.cast_sub (u.1 1).2.le, Nat.cast_sub (u.1 2).2.le, ← vsum u]
    ring
  linarith

end graph

section energy
open Polynomial
variable {n : ℕ}

private noncomputable def G (n : ℕ) : Matrix (Vertex n) (Vertex n) ℝ := N n * (N n).transpose

private lemma G_symm : (G n).IsHermitian := by
  unfold G
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.isHermitian_mul_conjTranspose_self _

private lemma sombor_eq (hn : 1 ≤ n) :
    sombor (queen n) = (√2 * (2 * ((n : ℝ) - 1))) • (G n - (3 : ℝ) • 1) := by
  have h0 : (0 : ℝ) ≤ 2 * ((n : ℝ) - 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  ext u v
  simp only [sombor, G, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, NNt, deg, smul_eq_mul,
    Matrix.one_apply]
  by_cases h : u = v
  · subst h; simp
  · rw [if_neg h, if_neg h]
    split_ifs
    · rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq h0]; ring
    · simp

private lemma energy_eq (hn : 1 ≤ n) (f : ℝ → ℝ) :
    ∑ i, f ((sombor_symm (queen n)).eigenvalues i) =
      ∑ i, f (√2 * (2 * ((n : ℝ) - 1)) * ((G_symm (n := n)).eigenvalues i - 3)) := by
  set c := √2 * (2 * ((n : ℝ) - 1)) with hc
  have hG : IsSelfAdjoint (G n) := G_symm
  have h1 : cfc (fun t : ℝ => c * (t - 3)) (G n) = sombor (queen n) := by
    rw [sombor_eq hn, cfc_const_mul c (fun t : ℝ => t - 3) (G n), 
      cfc_sub (fun t : ℝ => t) (fun _ => (3 : ℝ)) (G n), cfc_id' ℝ (G n), cfc_const (3 : ℝ) (G n),
      Algebra.algebraMap_eq_smul_one]
  have h2 := (G_symm (n := n)).charpoly_cfc_eq (fun t : ℝ => c * (t - 3))
  rw [h1] at h2
  have h3 := (sombor_symm (queen n)).roots_charpoly_eq_eigenvalues
  rw [h2, Polynomial.roots_prod _ _ (prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _)] at h3
  have h4 := congrArg (fun s => (s.map f).sum) h3
  simp only [roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map] at h4
  exact h4.symm

private lemma G_sum (g : ℝ → ℝ) :
    3 * n * g 0 + ∑ i, g ((G_symm (n := n)).eigenvalues i) =
      n * (n + 1) / 2 * g 0 + (∑ i ∈ range n, g (e2 n i) + 2 * ∑ i ∈ range n, g (e1 n i)) := by
  have h := Matrix.charpoly_mul_comm' (N n) (N n).transpose
  rw [NtN, B_charpoly] at h
  have h' := congrArg (fun p : ℝ[X] => (p.roots.map g).sum) h
  have hm := fun (m : ℕ) (K : Matrix (Fin m) (Fin m) ℝ) => K.charpoly_monic.ne_zero
  have hX : ∀ k : ℕ, (X ^ k : ℝ[X]) ≠ 0 := fun k => pow_ne_zero _ X_ne_zero
  have hg := (G_symm (n := n)).roots_charpoly_eq_eigenvalues
  simp only [G] at hg
  rw [roots_mul (mul_ne_zero (hX _) (Matrix.charpoly_monic _).ne_zero),
    roots_mul (mul_ne_zero (hX _) (mul_ne_zero (hm _ _) (pow_ne_zero _ (hm _ _)))),
    roots_mul (mul_ne_zero (hm _ _) (pow_ne_zero _ (hm _ _))), hg] at h'
  simp only [roots_pow, roots_X, Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul,
    Multiset.sum_nsmul, sum1, sum2, Multiset.map_singleton, Multiset.sum_singleton,
    Multiset.map_map, nsmul_eq_mul, cardV, Fintype.card_prod, Fintype.card_fin] at h'
  push_cast at h'
  rw [mul_comm (3 : ℝ)]
  exact h'

private lemma energy_formula (hn : 1 ≤ n) :
    somborEnergy (queen n) / √2 = 4 * ((n : ℝ) - 1) * (3 * (n * (n + 1) / 2 - 3 * n) +
      (∑ i ∈ range n, max (3 - (e2 n i : ℝ)) 0 + 2 * ∑ i ∈ range n, max (3 - (e1 n i : ℝ)) 0)) := by
  have h0 : (0 : ℝ) ≤ 2 * ((n : ℝ) - 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2 : (0 : ℝ) < √2 := by positivity
  have h1 := energy_eq hn fun t => |t|
  have hg := G_sum (n := n) fun t => max (3 - t) 0
  have ht : ∑ i, ((G_symm (n := n)).eigenvalues i - 3) = 0 := by
    have := (G_symm (n := n)).trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at this
    rw [sum_sub_distrib, ← this, Matrix.trace]
    simp [G, NNt, Matrix.diag]
  have habs : ∀ t : ℝ, |√2 * (2 * ((n : ℝ) - 1)) * (t - 3)| =
      √2 * (2 * ((n : ℝ) - 1)) * ((t - 3) + 2 * max (3 - t) 0) := by
    intro t
    rw [abs_mul, abs_of_nonneg (mul_nonneg h2.le h0)]
    congr 1
    rcases le_total t 3 with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  simp only [habs] at h1
  rw [← mul_sum, sum_add_distrib, ht, ← mul_sum] at h1
  rw [somborEnergy, h1]
  simp only [sub_zero, show max (3 : ℝ) 0 = 3 by norm_num] at hg
  rw [show ∑ i, max (3 - (G_symm (n := n)).eigenvalues i) 0 = 3 * (n * (n + 1) / 2 - 3 * n) +
      (∑ i ∈ range n, max (3 - (e2 n i : ℝ)) 0 + 2 * ∑ i ∈ range n, max (3 - (e1 n i : ℝ)) 0) by
    linarith]
  field_simp
  ring

private lemma tail (e : ℕ → ℕ) (h : 6 ≤ n) (h0 : e 0 = 0) (h1 : e 1 = 1) (h2 : e 2 = 2)
    (h3 : ∀ i ≥ 3, 3 ≤ e i) : ∑ i ∈ range n, max (3 - (e i : ℝ)) 0 = 6 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 3 + m := ⟨n - 3, by omega⟩
  rw [sum_range_add, sum_eq_zero (s := range m)]
  · simp only [sum_range_succ, sum_range_zero, h0, h1, h2]
    norm_num
  · intro i _
    have : (3 : ℝ) ≤ e (3 + i) := by exact_mod_cast h3 _ (by omega)
    exact max_eq_right (by linarith)

private lemma energy_large (h : 6 ≤ n) :
    somborEnergy (queen n) / √2 = 4 * (3 * ((n : ℝ) - 1) * (n ^ 2 - 5 * n + 12) / 2) := by
  rw [energy_formula (by omega), tail (e1 n) h, tail (e2 n) h]
  · ring
  all_goals first
    | (simp only [e1, e2]; rw [if_pos (by omega)]; done)
    | (intro i hi; simp only [e1, e2]; split_ifs <;> omega)

end energy

end OMA.S_oeis_a387631_c2

open OMA.S_oeis_a387631_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a387631_c2.main := by
  refine ⟨fun n h => energy_large h, fun n h => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [energy_large (by omega)]; push_cast; ring
  all_goals
    rw [energy_formula (by norm_num)]
    norm_num [sum_range_succ, e1, e2]
