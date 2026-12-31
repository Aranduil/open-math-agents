import OMAReductions.R_exchange_only_lieb_oxford_constant_R1

/-!
A split of the matrix weight step R1.H2 by the size of the matrices.

H1 is the inequality for two by two matrices. H2 is the inequality for matrices
of size at least three that have no common reducing subspace, where the
inequality may be assumed for every smaller size. The proof below only carries
out the induction on the size. It proves nothing by itself about H1 or H2.

Ye Li's preprint Nearly Tight Lieb-Oxford Bound on the Exchange Energy (arXiv 2612.19596,
December 2026) proves the corresponding bound for all two-electron determinants, and for
every number of electrons with a slightly larger constant.
-/

namespace OMA.R_exchange_only_lieb_oxford_constant_R1_H2_R1

open OMA.S_exchange_only_lieb_oxford_constant Matrix
open scoped ComplexOrder

/-- The matrix weight inequality for positive semidefinite two by two matrices with sum one. -/
def H1 : Prop :=
  let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
  let W := fun i j => if i = j then (0 : ℝ) else (dist (c i) (c j) + 4)⁻¹
  ∀ B : ℝ, 0 ≤ B →
    (∀ (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ),
      (∀ i ∈ T, 0 ≤ q i) → (∑ i ∈ T, q i) = 1 →
      (∑ i ∈ T, ∑ j ∈ T, W i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ)) →
    ∀ (S : Finset (Fin 3 → ℤ)) (A : (Fin 3 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i ∈ S, (A i).PosSemidef) → (∑ i ∈ S, A i) = 1 →
      (∑ i ∈ S, ∑ j ∈ S, W i j * (Matrix.trace (A i * A j)).re) ≤
        B * ∑ i ∈ S, (Matrix.trace (A i)).re ^ (4 / 3 : ℝ)

/-- The same inequality for size `N ≥ 3`, when only the projections `0` and `1` commute with all
the weights and the inequality holds for every smaller size with the same constant `B`. -/
def H2 : Prop :=
  let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
  let W := fun i j => if i = j then (0 : ℝ) else (dist (c i) (c j) + 4)⁻¹
  ∀ B : ℝ, 0 ≤ B →
    (∀ (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ),
      (∀ i ∈ T, 0 ≤ q i) → (∑ i ∈ T, q i) = 1 →
      (∑ i ∈ T, ∑ j ∈ T, W i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ)) →
    ∀ N : ℕ, 3 ≤ N →
      (∀ M : ℕ, M < N → ∀ (S : Finset (Fin 3 → ℤ))
        (A : (Fin 3 → ℤ) → Matrix (Fin M) (Fin M) ℂ),
        (∀ i ∈ S, (A i).PosSemidef) → (∑ i ∈ S, A i) = 1 →
        (∑ i ∈ S, ∑ j ∈ S, W i j * (Matrix.trace (A i * A j)).re) ≤
          B * ∑ i ∈ S, (Matrix.trace (A i)).re ^ (4 / 3 : ℝ)) →
      ∀ (S : Finset (Fin 3 → ℤ)) (A : (Fin 3 → ℤ) → Matrix (Fin N) (Fin N) ℂ),
        (∀ i ∈ S, (A i).PosSemidef) → (∑ i ∈ S, A i) = 1 →
        (∀ P : Matrix (Fin N) (Fin N) ℂ, P.IsHermitian → P * P = P →
          (∀ i ∈ S, A i * P = P * A i) → P = 0 ∨ P = 1) →
        (∑ i ∈ S, ∑ j ∈ S, W i j * (Matrix.trace (A i * A j)).re) ≤
          B * ∑ i ∈ S, (Matrix.trace (A i)).re ^ (4 / 3 : ℝ)

/-- An orthogonal projection factors through an isometry from its range. -/
lemma isometry {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.IsHermitian) (h : P * P = P) :
    ∃ (r : ℕ) (V : Matrix (Fin N) (Fin r) ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = P := by
  classical
  let U : Matrix (Fin N) (Fin N) ℂ := hP.eigenvectorUnitary
  let d : Fin N → ℂ := fun k => (hP.eigenvalues k : ℂ)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hP.eigenvectorUnitary
  have hs : P = U * diagonal d * Uᴴ := by
    have := hP.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hd : diagonal d = Uᴴ * P * U := by
    rw [hs]
    calc diagonal d = (Uᴴ * U) * diagonal d * (Uᴴ * U) := by rw [hU]; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  have hU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hP.eigenvectorUnitary
  have hd2 : diagonal d * diagonal d = diagonal d := by
    rw [hd]
    calc Uᴴ * P * U * (Uᴴ * P * U) = Uᴴ * P * (U * Uᴴ) * P * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (P * P) * U := by rw [hU']; simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = _ := by rw [h]
  have hk (k) : d k = 0 ∨ d k = 1 := by
    have := congrFun (congrFun hd2 k) k
    rw [diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at this
    have h0 : d k * (d k - 1) = 0 := by linear_combination this
    rcases mul_eq_zero.1 h0 with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  let e := Fintype.equivFin {k // d k = 1}
  refine ⟨_, U.submatrix id (fun a => (e.symm a : Fin N)), ?_, ?_⟩
  · ext a b
    have := congrFun (congrFun hU (e.symm a)) (e.symm b)
    rw [Matrix.mul_apply] at this
    rw [Matrix.mul_apply]
    refine Eq.trans this ?_
    simp [Matrix.one_apply, Subtype.ext_iff.symm]
  · ext a b
    rw [hs, Matrix.mul_apply, Matrix.mul_apply]
    simp only [mul_diagonal, submatrix_apply, id, conjTranspose_apply]
    rw [e.symm.sum_comp (fun k : {k // d k = 1} => U a k * star (U b k)),
      ← Finset.sum_subtype (Finset.univ.filter fun k => d k = 1) (by simp)
        (fun k => U a k * star (U b k)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases hk k with h | h <;> simp [h]

/-- Compression to the range of a commuting projection. -/
lemma compress {N r : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} {V : Matrix (Fin N) (Fin r) ℂ}
    (h2 : V * Vᴴ = P) (hp : P * P = P) {A A' : Matrix (Fin N) (Fin N) ℂ}
    (hA : A * P = P * A) :
    (Vᴴ * A * V).trace = (P * A).trace ∧
      ((Vᴴ * A * V) * (Vᴴ * A' * V)).trace = (P * (A * A')).trace := by
  constructor
  · rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, h2, hA]
  · calc _ = (Vᴴ * (A * (V * Vᴴ) * A' * V)).trace := by simp only [Matrix.mul_assoc]
      _ = (A * P * A' * P).trace := by
        rw [Matrix.trace_mul_comm, h2, Matrix.mul_assoc, h2]
      _ = (P * (A * P * A')).trace := Matrix.trace_mul_comm _ _
      _ = _ := by rw [hA]; simp only [← Matrix.mul_assoc, hp]

theorem main : H1 → H2 → OMA.R_exchange_only_lieb_oxford_constant_R1.H2 := by
  intro h1 h2
  unfold OMA.R_exchange_only_lieb_oxford_constant_R1.H2
  intro c W B hB hs
  suffices H : ∀ (N : ℕ) (S : Finset (Fin 3 → ℤ))
      (A : (Fin 3 → ℤ) → Matrix (Fin N) (Fin N) ℂ),
      (∀ i ∈ S, (A i).PosSemidef) → (∑ i ∈ S, A i) = 1 →
      (∑ i ∈ S, ∑ j ∈ S, W i j * (Matrix.trace (A i * A j)).re) ≤
        B * ∑ i ∈ S, (Matrix.trace (A i)).re ^ (4 / 3 : ℝ) from
    fun N S A ha hm _ => H N S A ha hm
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S A ha hm
  rcases Nat.lt_or_ge N 2 with hN | hN
  · refine OMA.R_exchange_only_lieb_oxford_constant_R1.commuting_test W B hB hs S A ha
      (by rw [hm, sub_self]; exact Matrix.PosSemidef.zero) fun i _ j _ => ?_
    have : Subsingleton (Fin N) := Fin.subsingleton_iff_le_one.2 (by omega)
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Subsingleton.elim k a, Subsingleton.elim b a, mul_comm]
  rcases hN.eq_or_lt with rfl | hN
  · exact h1 B hB hs S A ha hm
  by_cases hi : ∀ P : Matrix (Fin N) (Fin N) ℂ, P.IsHermitian → P * P = P →
      (∀ i ∈ S, A i * P = P * A i) → P = 0 ∨ P = 1
  · exact h2 B hB hs N hN ih S A ha hm hi
  push Not at hi
  obtain ⟨P, hP, hp, hc, h0, h1'⟩ := hi
  obtain ⟨r, V, v1, v2⟩ := isometry hP hp
  have hq : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hp]; simp
  obtain ⟨s, U, u1, u2⟩ := isometry (Matrix.isHermitian_one.sub hP) hq
  have hrs : r + s = N := by
    have a : P.trace = r := by rw [← v2, Matrix.trace_mul_comm, v1]; simp
    have b : (1 - P).trace = s := by rw [← u2, Matrix.trace_mul_comm, u1]; simp
    rw [Matrix.trace_sub, a, Matrix.trace_one, Fintype.card_fin] at b
    have : (N : ℂ) = ((r + s : ℕ) : ℂ) := by push_cast; linear_combination b
    exact (Nat.cast_injective this).symm
  have hr : r ≠ 0 := by
    rintro rfl
    exact h0 (by rw [← v2]; ext a b; simp [Matrix.mul_apply])
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h1' (sub_eq_zero.1 (by rw [← u2]; ext a b; simp [Matrix.mul_apply])).symm
  have hc' (i) (hi : i ∈ S) : A i * (1 - P) = (1 - P) * A i := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hc i hi]; simp
  have hsum {m : ℕ} (X : Matrix (Fin N) (Fin m) ℂ) (hX : Xᴴ * X = 1) :
      ∑ i ∈ S, Xᴴ * A i * X = 1 := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hm, Matrix.mul_one, hX]
  have I1 := ih r (by omega) S (fun i => Vᴴ * A i * V)
    (fun i hi => (ha i hi).conjTranspose_mul_mul_same V) (hsum V v1)
  have I2 := ih s (by omega) S (fun i => Uᴴ * A i * U)
    (fun i hi => (ha i hi).conjTranspose_mul_mul_same U) (hsum U u1)
  have t (i) (hi : i ∈ S) : (A i).trace.re =
      (Vᴴ * A i * V).trace.re + (Uᴴ * A i * U).trace.re := by
    rw [(compress v2 hp (A' := A i) (hc i hi)).1, (compress u2 hq (A' := A i) (hc' i hi)).1,
      ← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul]
    simp
  have p (i) (hi : i ∈ S) (j) : (A i * A j).trace.re =
      ((Vᴴ * A i * V) * (Vᴴ * A j * V)).trace.re + ((Uᴴ * A i * U) * (Uᴴ * A j * U)).trace.re := by
    rw [(compress v2 hp (hc i hi)).2, (compress u2 hq (hc' i hi)).2,
      ← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul]
    simp
  have n {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ} (hX : X.PosSemidef) : 0 ≤ X.trace.re :=
    (Complex.nonneg_iff.1 hX.trace_nonneg).1
  calc _ = (∑ i ∈ S, ∑ j ∈ S, W i j * ((Vᴴ * A i * V) * (Vᴴ * A j * V)).trace.re) +
        ∑ i ∈ S, ∑ j ∈ S, W i j * ((Uᴴ * A i * U) * (Uᴴ * A j * U)).trace.re := by
        simp only [← Finset.sum_add_distrib, ← mul_add]
        exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => by rw [p i hi j]
    _ ≤ B * ∑ i ∈ S, ((Vᴴ * A i * V).trace.re ^ (4 / 3 : ℝ) +
        (Uᴴ * A i * U).trace.re ^ (4 / 3 : ℝ)) := by
        rw [Finset.sum_add_distrib, mul_add]
        exact add_le_add I1 I2
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) hB
        rw [t i hi]
        exact Real.add_rpow_le_rpow_add (n ((ha i hi).conjTranspose_mul_mul_same V))
          (n ((ha i hi).conjTranspose_mul_mul_same U)) (by norm_num)

end OMA.R_exchange_only_lieb_oxford_constant_R1_H2_R1
