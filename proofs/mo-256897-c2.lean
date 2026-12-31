import OMAStatements.S_mo_256897_c2

/-!
A simultaneous example for all target ranks. Project the first k standard
basis vectors orthogonally off the all-ones vector in dimension n. The
strict column bound then rules out every higher-order minimizer by scaling.

Question by Ulderique Demoitre on MathOverflow, formalized by @yhay81.
-/

-- Source: https://mathoverflow.net/questions/256897
-- Credit: @yxchen-leo (shorter proof, Codex / gpt-6.3-astra)

open OMA.S_mo_256897_c2 Finset Matrix
namespace OMA.P_mo_256897_c2
noncomputable section
variable {n k l : ℕ}

abbrev A (n k : ℕ) := Matrix (Fin n) (Fin k) ℝ

def overlap (h : ℕ) (M : A n k) (N : A n l) : ℝ :=
  ∑ j, ∑ i, ((Mᵀ * N) i j) ^ h

def Frame (N : A n l) := Nᵀ * N = 1

-- Compute Frobenius products by separating the tensor coordinates.
lemma dot (h : ℕ) (M : A n k) (N : A n l) :
    ∑ a, tensorSum M h a * tensorSum N h a = overlap h M N := by
  simp only [tensorSum, Fintype.sum_mul_sum, ← prod_mul_distrib, overlap, mul_apply, transpose_apply]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simpa using (Fintype.prod_sum (fun (_ : Fin h) (r : Fin n) => M r i * N r j)).symm

lemma frame_norm {N : A n l} (e : Frame N) {h : ℕ} (a : h ≠ 0) :
    overlap h N N = l := by
  simp [overlap, show Nᵀ * N = 1 from e, one_apply, ite_pow, zero_pow a]

lemma energy (h : ℕ) (M : A n k) (N : A n l) :
    frobDist h M N ^ 2 = overlap h M M - 2 * overlap h M N + overlap h N N := by
  rw [frobDist, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
  simp only [sq, dot]

lemma scale (h : ℕ) (M : A n k) (N : A n l) (s : ℝ) :
    overlap h M (s • N) = s ^ h * overlap h M N ∧
    overlap h (s • N) (s • N) = (s ^ h) ^ 2 * overlap h N N := by
  simp [overlap, mul_pow, ← mul_sum, sq, mul_assoc]

-- Take l orthonormal vectors in the zero-sum hyperplane in k dimensions.
lemma centred (a : l < k) :
    ∃ U : Fin l → Fin k → ℝ, (∀ j, ∑ i, U j i = 0) ∧
      ∀ i j, ∑ r, U i r * U j r = if i = j then 1 else 0 := by
  let f : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ := ∑ i : Fin k, (EuclideanSpace.proj i).toLinearMap
  have d : Module.finrank ℝ f.range + Module.finrank ℝ f.ker = k := by
    simpa using f.finrank_range_add_finrank_ker
  have h : Module.finrank ℝ f.range ≤ 1 := f.range.finrank_le.trans_eq (Module.finrank_self ℝ)
  let e : Fin l ↪ Fin (Module.finrank ℝ f.ker) := Fin.castLEEmb (by omega)
  let b := stdOrthonormalBasis ℝ f.ker
  refine ⟨fun j i => (b (e j)).val i, fun j => ?_, fun i j => ?_⟩
  · simpa only [f, LinearMap.sum_apply] using! LinearMap.mem_ker.mp (b (e j)).property
  · simpa only [Submodule.coe_inner, PiLp.inner_apply, Real.inner_apply, e.injective.eq_iff]
      using b.inner_eq_ite (e i) (e j)

-- Use the spare coordinate to certify independence. Centering contracts the norm.
lemma witness (a : l < k) (b : k < n) :
    ∃ (M : A n k) (P : A n l) (q : ℝ), LinearIndependent ℝ M.col ∧ Frame P ∧
      overlap 2 M P = l ∧ (∀ (N : A n l) j, ∑ i, ((Mᵀ * N) i j) ^ 2 ≤ (Nᵀ * N) j j) ∧
      0 < q ∧ q < 1 ∧ ∀ i, ∑ r, M r i ^ 2 ≤ q ^ 2 := by
  obtain ⟨U, z, u⟩ := centred a
  let e := Fin.castLEEmb b.le
  let M : A n k := of fun r i => (if e i = r then 1 else 0) - (n : ℝ)⁻¹
  let P : A n l := of fun r j => ∑ i, if e i = r then U j i else 0
  have d : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have h : 0 < (n : ℝ) := by linarith
  have E (N : A n l) i j : (Mᵀ * N) i j = N (e i) j - (n : ℝ)⁻¹ * ∑ r, N r j := by
    simp [M, mul_apply, sub_mul, sum_sub_distrib, ite_mul, ← mul_sum]
  have p (i j) : P (e i) j = U j i := by simp [P, e.injective.eq_iff]
  have s (j) : ∑ r, P r j = 0 := by simpa [P, sum_comm (γ := Fin n) (α := Fin k)] using z j
  refine ⟨M, P, 1 - (2 * (n : ℝ))⁻¹, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Fintype.linearIndependent_iff.mpr fun f hf i => ?_
    have x (j) : e j ≠ ⟨k, b⟩ := fun hh => j.isLt.ne (congrArg Fin.val hh)
    have t := congrFun hf (e i)
    have v := congrFun hf ⟨k, b⟩
    simp [M, Matrix.col, Finset.sum_apply, x, e.injective.eq_iff, mul_sub, mul_ite, sum_sub_distrib] at t v
    linarith
  · ext i j
    simp [P, mul_apply, sum_mul, ite_mul, sum_comm (γ := Fin n) (α := Fin k), e.injective.eq_iff, u, one_apply]
  · simp [overlap, E, p, s, sq, u]
  · intro N j
    simp_rw [E]
    rw [← sum_map univ e (fun r => (N r j - (n : ℝ)⁻¹ * ∑ r, N r j) ^ 2)]
    refine (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans ?_
    simp only [mul_apply, transpose_apply, ← sq, sub_sq, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    nlinarith [sq_nonneg (∑ r, N r j)]
  · field_simp
    linarith
  · exact sub_lt_self _ (by positivity)
  · intro i
    simp [M, sub_sq, sum_sub_distrib, sum_add_distrib, ite_pow, mul_ite, ite_mul]
    field_simp
    linarith

-- The squared Gram defect is bounded by the excess at order two.
lemma quadratic {M : A n k} {P : A n l}
    (p : Frame P) (e : overlap 2 M P = l)
    (c : ∀ (N : A n l) j, ∑ i, ((Mᵀ * N) i j) ^ 2 ≤ (Nᵀ * N) j j) :
    IsMinimizer 2 M P ∧ ∀ N : A n l, IsMinimizer 2 M N → Frame N := by
  have r : P.rank = l :=
    P.rank_le_width.antisymm (by simpa [show Pᵀ * P = 1 from p] using rank_mul_le_right Pᵀ P)
  have d : frobDist 2 M P ^ 2 = overlap 2 M M - l := by
    rw [energy, frame_norm p (by decide), e]
    ring
  let D (N : A n l) := ∑ j, ∑ i, ((Nᵀ * N) i j - (1 : A l l) i j) ^ 2
  have t (N) : 0 ≤ D N := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have u (N) : frobDist 2 M P ^ 2 + D N ≤ frobDist 2 M N ^ 2 := by
    have h : overlap 2 M N ≤ ∑ j, (Nᵀ * N) j j := sum_le_sum fun j _ => c N j
    have v : D N = overlap 2 N N - 2 * (∑ j, (Nᵀ * N) j j) + l := by
      simp [D, overlap, sub_sq, one_apply, ite_pow, mul_ite, sum_add_distrib, sum_sub_distrib, mul_sum]
    linarith only [d, energy 2 M N, h, v]
  refine ⟨⟨r, fun N _ => le_of_sq_le_sq ((le_add_of_nonneg_right (t N)).trans (u N)) (Real.sqrt_nonneg _)⟩,
    fun N h => ?_⟩
  have v := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.2 _ r) 2
  have z : D N = 0 := by linarith only [(u N).trans v, t N]
  ext i j
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).mp z j (mem_univ _))
    i (mem_univ _)))

end
end OMA.P_mo_256897_c2

open OMA.P_mo_256897_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_256897_c2.main := by
  intro n k l hl a b
  obtain ⟨M, P, q, i, p, e, c, u, v, w⟩ := witness a b
  obtain ⟨r, t⟩ := quadratic p e c
  refine ⟨M, i, ⟨P, r⟩, fun N hn h hh hm => ?_⟩
  have f := t N hn
  have g : Nᵀ * N = 1 := f
  -- Strict loss in the overlap, followed by a competitive scaling.
  have hB : overlap h M N ≤ q * l := by
    have C : overlap 2 M N ≤ l := calc
      _ ≤ ∑ j, (Nᵀ * N) j j := sum_le_sum fun j _ => c N j
      _ = _ := by simp [g]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left C u.le)
    simp only [overlap, mul_sum]
    refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
    have d : ∑ r, N r j ^ 2 = 1 := by simpa [mul_apply, sq] using congrArg (fun X => X j j) g
    let x := (Mᵀ * N) i j
    have hx : |x| ≤ q := abs_le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq univ
      (fun r => M r i) (fun r => N r j)).trans (by simpa [d] using w i)) u.le
    refine (le_abs_self (x ^ h)).trans ?_
    rw [abs_pow, show |x| ^ h = |x| ^ (h - 2) * |x| ^ 2 by rw [← pow_add, Nat.sub_add_cancel hh.le], sq_abs]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_of_le_one (abs_nonneg _) (hx.trans v.le) (by omega)).trans hx) (sq_nonneg _)
  let s := q ^ (h : ℝ)⁻¹
  have y : 0 < s := Real.rpow_pos_of_pos u _
  have j : s ^ h = q := Real.rpow_inv_natCast_pow u.le (by omega)
  have m := pow_le_pow_left₀ (show 0 ≤ frobDist h M N from Real.sqrt_nonneg _)
    (hm.2 _ ((N.rank_smul_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero y.ne')).trans hn.1)) 2
  rw [energy, energy, (scale h M N s).1, (scale h M N s).2, frame_norm f (by omega), j] at m
  have L : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l from hl)
  linarith only [m, mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr v.le),
    mul_pos L (sq_pos_of_pos (sub_pos.mpr v))]
