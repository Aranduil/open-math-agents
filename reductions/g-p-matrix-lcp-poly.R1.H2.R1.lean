import OMAReductions.R_g_p_matrix_lcp_poly_R1

/-!
# Exact active sets from approximate fixed points of a bounded map

Credit: @iKzN

For input length L set K = 2^((L+2)^2). Each scalar gate clamps
x_i - (Mx+q)_i to [0,4K²]. H3 asks only for coarse labels consistent
with an approximate fixed point. Labels in a gray interval are unrestricted.
The precision in bits is quadratic in L. The machine need not output the point.

H1 transfers coordinate bounds from row selections to intervals between rows.
H2 is a rational height estimate for ordinary linear systems, with no search
or complementarity requirement. Neither assumes existence of an LCP solution.
The proof first rules out upper saturation. It then repairs the approximate
point using one row selection, possibly different from the output mask.
Zero variables with zero slack require no promise or generic perturbation.

Background on error bounds for P-matrix LCPs: X. Chen and S. Xiang,
"Computation of Error Bounds for P-Matrix Linear Complementarity Problems".
-/

namespace OMA.R_g_p_matrix_lcp_poly_R1_H2_R1

open OMA.S_g_p_matrix_lcp_poly Matrix

/-- A coordinate bound valid for all row selections also holds if each pair
of row values merely straddles the interval [-r,r]. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (r R : ℚ), 0 ≤ r →
    (∀ B : Matrix (Fin n) (Fin n) ℚ, (∀ i, B i = (1 : Matrix (Fin n) (Fin n) ℚ) i ∨ B i = M i) →
      0 < B.det ∧ ∀ u : Fin n → ℚ, (∀ i, |B.mulVec u i| ≤ r) → ∀ i, |u i| ≤ R) →
    ∀ x : Fin n → ℚ,
      (∀ i, (x i ≤ r ∨ M.mulVec x i ≤ r) ∧ (-r ≤ x i ∨ -r ≤ M.mulVec x i)) →
      ∀ i, |x i| ≤ R

/-- Two bit-size bounds. The inverse estimate controls both the vector
and its image. The separation estimate covers all basic vectors and slacks. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ),
    let K : ℚ := 2 ^ (((encodeInstance n M q).length + 2) ^ 2)
    (∀ i, |q i| ≤ K) ∧
    ∀ B : Matrix (Fin n) (Fin n) ℚ, (∀ i, B i = (1 : Matrix (Fin n) (Fin n) ℚ) i ∨ B i = M i) →
      0 < B.det →
      (∀ (u : Fin n → ℚ) (r : ℚ), 0 ≤ r → (∀ i, |B.mulVec u i| ≤ r) →
        ∀ i, |u i| ≤ K*r ∧ |M.mulVec u i| ≤ K*r) ∧
      (∀ z : Fin n → ℚ, (∀ i, B.mulVec z i = 0 ∨ B.mulVec z i = -q i) →
        ∀ i, (z i ≠ 0 → 1/K ≤ |z i|) ∧
          (M.mulVec z i + q i ≠ 0 → 1/K ≤ |M.mulVec z i + q i|))

/-- The remaining algorithmic problem on a box. A machine may output either
label between 1/(4K) and 3/(4K). -/
def H3 : Prop :=
  ∃ f : List Bool → List Bool, PolyTimeFun f ∧
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ), IsPMatrix M →
      let K : ℚ := 2 ^ (((encodeInstance n M q).length + 2) ^ 2)
      ∃ (x : Fin n → ℚ) (b : Fin n → Bool),
        f (encodeInstance n M q) = (List.finRange n).map b ∧
        ∀ i, |x i - max 0 (min (4*K^2) (x i - (M.mulVec x i + q i)))| ≤ 1/(8*K^2) ∧
          (x i ≤ 1/(4*K) → b i = false) ∧ (3/(4*K) ≤ x i → b i = true)

section Repair

variable {n : ℕ}

private lemma fixed_rows (M B : Matrix (Fin n) (Fin n) ℚ) (hp : IsPMatrix M)
    (fixed : ∀ i, B i = (1 : Matrix (Fin n) (Fin n) ℚ) i ∨ B i = M i) : 0 < B.det := by
  classical
  let S := Finset.univ.filter fun i => B i = M i
  have inside (i : Fin n) (hi : i ∈ S) : B i = M i := (Finset.mem_filter.mp hi).2
  have outside (i : Fin n) (hi : i ∉ S) : B i = (1 : Matrix (Fin n) (Fin n) ℚ) i :=
    (fixed i).resolve_right (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have tri (i : Fin n) (hi : i ∉ S) (j : Fin n) (hj : j ∈ S) : B i j = 0 := by
    have ne : i ≠ j := by rintro rfl; exact hi hj
    rw [outside i hi, Matrix.one_apply, if_neg ne]
  have block1 : B.toSquareBlockProp (fun i => i ∈ S) =
      M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n)) := by
    ext i j
    exact congrFun (inside i i.property) j
  have block2 : B.toSquareBlockProp (fun i => i ∉ S) = 1 := by
    ext i j
    change B i.val j.val = _
    rw [outside i i.property, Matrix.one_apply, Matrix.one_apply]
    simp [Subtype.ext_iff]
  rw [Matrix.twoBlockTriangular_det B (fun i => i ∈ S) tri, block1, block2,
      Matrix.det_one, mul_one]
  have inst : Subtype.fintype (fun i => i ∈ S) = Finset.Subtype.fintype S := Subsingleton.elim _ _
  rw [inst]
  exact hp S

-- Adapted from my proof of the support certificate for the parent reduction.
private lemma restrict_row (M : Matrix (Fin n) (Fin n) ℚ) (z : Fin n → ℚ)
    (S : Finset (Fin n)) (off : ∀ i, i ∉ S → z i = 0) (i : Fin n) :
    M.mulVec z i = ∑ j : S, M i j * z j := by
  let f := fun j => M i j * z j
  have eq : ∑ j ∈ S, f j = ∑ j, f j := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro j _ hj
    simp [f, off j hj]
  exact ((Finset.sum_coe_sort S f).trans eq).symm

private lemma scaled_slack (M : Matrix (Fin n) (Fin n) ℚ) (q z : Fin n → ℚ)
    (S : Finset (Fin n)) (D : ℚ) (c : S → ℚ)
    (off : ∀ i, i ∉ S → z i = 0) (scaled : ∀ j : S, D * z j = c j) (i : Fin n) :
    D * (M.mulVec z + q) i = (∑ j : S, M i j * c j) + D * q i := by
  rw [Pi.add_apply, mul_add, restrict_row M z S off, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← scaled j, mul_left_comm]

private lemma cramer_of_solution {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℚ) (x b : I → ℚ) (eq : A.mulVec x = b) :
    A.det • x = A.cramer b := by
  rw [← eq, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma mul_row {B C : Matrix (Fin n) (Fin n) ℚ} (u : Fin n → ℚ)
    (i : Fin n) (e : B i = C i) : B.mulVec u i = C.mulVec u i :=
  congrArg (fun v => v ⬝ᵥ u) e

private lemma id_row {B : Matrix (Fin n) (Fin n) ℚ} (u : Fin n → ℚ)
    (i : Fin n) (e : B i = (1 : Matrix (Fin n) (Fin n) ℚ) i) : B.mulVec u i = u i := by
  rw [mul_row u i e, Matrix.one_mulVec]

private lemma straddle {x v q K ε : ℚ} (k : 1 ≤ K) (small : ε ≤ 1) (hq : |q| ≤ K)
    (h : |x - max 0 (min (4*K^2) (x - (v + q)))| ≤ ε) :
    (x ≤ 2*K ∨ v ≤ 2*K) ∧ (-(2*K) ≤ x ∨ -(2*K) ≤ v) := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have pos : 0 ≤ max 0 (min (4*K^2) (x - (v + q))) := le_max_left _ _
  refine ⟨?_, Or.inl (by linarith)⟩
  rcases le_total (min (4*K^2) (x - (v + q))) 0 with hh | hh
  · rw [max_eq_left hh] at hu
    exact Or.inl (by linarith)
  · rw [max_eq_right hh] at hu
    exact Or.inr (by linarith [(abs_le.mp hq).1, min_le_right (4*K^2) (x - (v + q))])

private lemma unclip {x w K ε : ℚ} (k : 1 ≤ K) (small : ε ≤ 1)
    (bx : |x| ≤ K*(2*K)) (h : |x - max 0 (min (4*K^2) (x-w))| ≤ ε) :
    -ε ≤ x ∧ -ε ≤ w ∧ (ε < x → |w| ≤ ε) := by
  have lo := (abs_le.mp h).1
  have hi := (abs_le.mp h).2
  have tt : x-w ≤ 4*K^2 := by
    by_contra! hlarge
    rw [min_eq_left hlarge.le, max_eq_right (by positivity)] at lo
    nlinarith [(abs_le.mp bx).2]
  rw [min_eq_right tt] at lo hi
  refine ⟨by linarith [le_max_left (0:ℚ) (x-w)], by linarith [le_max_right (0:ℚ) (x-w)], ?_⟩
  intro hx
  have hw : 0 ≤ x-w := by
    by_contra! hn
    rw [max_eq_left hn.le] at hi
    linarith
  rw [max_eq_right hw] at hi lo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma recover {x z K ε : ℚ}
    (margin : ε + K*ε < 1/K) (hx : -ε ≤ x) (close : |x-z| ≤ K*ε)
    (gap : z ≠ 0 → 1/K ≤ |z|) : 0 ≤ z := by
  by_contra! hz
  have e := gap hz.ne
  rw [abs_of_neg hz] at e
  linarith [(abs_le.mp close).2]

private lemma solve_rows (B : Matrix (Fin n) (Fin n) ℚ) (hd : 0 < B.det)
    (b : Fin n → ℚ) : ∃ z, B.mulVec z = b := by
  refine ⟨B.det⁻¹ • B.cramer b, ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ hd.ne']

private lemma label {x z K ε : ℚ} {b : Bool} (k : 1 ≤ K)
    (small : K*ε ≤ 1/(4*K)) (close : |x-z| ≤ K*ε)
    (hz : 0 ≤ z) (gap : z ≠ 0 → 1/K ≤ |z|)
    (f : x ≤ 1/(4*K) → b = false) (t : 3/(4*K) ≤ x → b = true) :
    b = decide (0 < z) := by
  rcases hz.eq_or_lt with h | h
  · subst z
    simpa using f (by linarith [(abs_le.mp close).2])
  · rw [decide_eq_true h]
    apply t
    have gh := gap h.ne'
    rw [abs_of_pos h] at gh
    have aux : 3/(4*K) + 1/(4*K) = 1/K := by
      have hk : 0 < K := by linarith
      field_simp
      ring
    linarith [(abs_le.mp close).1]

private lemma support (M : Matrix (Fin n) (Fin n) ℚ) (hp : IsPMatrix M)
    (q z : Fin n → ℚ) (hz : ∀ i, 0 ≤ z i) (hw : ∀ i, 0 ≤ M.mulVec z i + q i)
    (hc : ∀ i, z i = 0 ∨ M.mulVec z i + q i = 0) :
    let S := Finset.univ.filter fun i => 0 < z i
    let A := M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))
    let c := A.cramer (fun i : S => -q i)
    (∀ i : S, 0 < c i) ∧ (∀ i, i ∉ S → 0 ≤ (∑ j : S, M i j * c j) + A.det*q i) := by
  intro S A c
  have hd : 0 < A.det := hp S
  have off (i : Fin n) (hi : i ∉ S) : z i = 0 := by
    simp [S] at hi
    exact le_antisymm hi (hz i)
  have onS (i : S) : 0 < z i := (Finset.mem_filter.mp i.property).2
  have eq : A.mulVec (fun i : S => z i) = (fun i : S => -q i) := by
    funext i
    have e := (hc i).resolve_left (onS i).ne'
    rw [restrict_row M z S off] at e
    exact eq_neg_of_add_eq_zero_left e
  have scaled (j : S) : A.det * z j = c j :=
    congrFun (cramer_of_solution A _ _ eq) j
  constructor
  · intro i
    rw [← scaled]
    exact mul_pos hd (onS i)
  · intro i _
    rw [← scaled_slack M q z S A.det c off scaled i]
    exact mul_nonneg hd.le (hw i)

end Repair

theorem main : H1 → H2 → H3 → OMA.R_g_p_matrix_lcp_poly_R1.H2 := by
  rintro bridge height ⟨f, pf, find⟩
  refine ⟨f, pf, ?_⟩
  intro n M q hp
  let K : ℚ := 2 ^ (((encodeInstance n M q).length + 2) ^ 2)
  let ε := 1/(8*K^2)
  have k : 1 ≤ K := one_le_pow₀ (by norm_num)
  have kp : 0 < K := by linarith
  have ep : 0 < ε := by unfold ε; positivity
  have small : ε ≤ 1 := by
    unfold ε
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have quarter : K * ε ≤ 1/(4*K) := by
    unfold ε
    field_simp
    nlinarith
  have margin : ε + K*ε < 1/K := by
    unfold ε
    field_simp
    nlinarith
  obtain ⟨hq, estimates⟩ := height n M q
  obtain ⟨x, b, code, approx⟩ := find n M q hp
  -- Apply the row interval principle before assuming that no upper gate clips.
  have box : ∀ i, |x i| ≤ K*(2*K) := by
    apply bridge n M (2*K) (K*(2*K)) (by positivity) _ x
    · exact fun i => straddle k small (hq i) (approx i).1
    · intro B rows
      have hd := fixed_rows M B hp rows
      exact ⟨hd, fun u hu i => ((estimates B rows hd).1 u _ (by positivity) hu i).1⟩
  have valid (i : Fin n) : -ε ≤ x i ∧ -ε ≤ M.mulVec x i + q i ∧
      (ε < x i → |M.mulVec x i + q i| ≤ ε) :=
    unclip k small (box i) (approx i).1
  -- Select a row using the residual tolerance, not the output threshold.
  let B : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i => if ε < x i then M i else (1 : Matrix (Fin n) (Fin n) ℚ) i
  let d := fun i => if ε < x i then -q i else 0
  have onRow (i) (hi : ε < x i) : B i = M i := by
    change (if ε < x i then M i else (1 : Matrix (Fin n) (Fin n) ℚ) i) = M i
    rw [if_pos hi]
  have offRow (i) (hi : ¬ ε < x i) : B i = (1 : Matrix (Fin n) (Fin n) ℚ) i := by
    change (if ε < x i then M i else (1 : Matrix (Fin n) (Fin n) ℚ) i) = _
    rw [if_neg hi]
  have rows : ∀ i, B i = (1 : Matrix (Fin n) (Fin n) ℚ) i ∨ B i = M i := by
    intro i
    by_cases h : ε < x i
    · exact Or.inr (onRow i h)
    · exact Or.inl (offRow i h)
  have hd := fixed_rows M B hp rows
  obtain ⟨z, eq⟩ := solve_rows B hd d
  obtain ⟨bound, sep⟩ := estimates B rows hd
  have gap := sep z (by
    intro i
    rw [eq]
    by_cases h : ε < x i <;> simp [d, h])
  have close := bound (x-z) ε ep.le (by
    intro i
    rw [Matrix.mulVec_sub, Pi.sub_apply, eq]
    by_cases h : ε < x i
    · rw [mul_row x i (onRow i h)]
      simpa only [d, if_pos h, sub_neg_eq_add] using (valid i).2.2 h
    · rw [id_row x i (offRow i h)]
      simpa only [d, if_neg h, sub_zero] using abs_le.mpr (And.intro (valid i).1 (le_of_not_gt h)))
  have hz (i) : 0 ≤ z i :=
    recover margin (valid i).1 (close i).1 (gap i).1
  have hw (i) : 0 ≤ M.mulVec z i + q i := by
    apply recover margin (valid i).2.1 _ (gap i).2
    rw [add_sub_add_right_eq_sub]
    simpa only [Matrix.mulVec_sub, Pi.sub_apply] using (close i).2
  have hc (i) : z i = 0 ∨ M.mulVec z i + q i = 0 := by
    have e := congrFun eq i
    by_cases h : ε < x i
    · rw [mul_row z i (onRow i h)] at e
      exact Or.inr (by rw [e]; simp [d, h])
    · rw [id_row z i (offRow i h)] at e
      exact Or.inl (by rw [e]; simp [d, h])
  refine ⟨Finset.univ.filter (fun i => 0 < z i), ?_, support M hp q z hz hw hc⟩
  rw [code]
  apply congrArg (fun g : Fin n → Bool => (List.finRange n).map g)
  funext i
  simpa using label k quarter (close i).1 (hz i) (gap i).1 (approx i).2.1 (approx i).2.2

end OMA.R_g_p_matrix_lcp_poly_R1_H2_R1
