import OMAReductions.R_g_p_matrix_lcp_poly_R1_H2_R1

-- Credit: @iKzN with OpenAI Codex
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403011
-- Background on smoothing for complementarity:
-- https://doi.org/10.1137/S1052623498335080

/-
The remaining search is for coarse labels consistent with approximate
stationarity of an unconstrained C¹ piecewise-quartic merit function.
It is half the sum of squares of the residuals r below. Smoothing a
positive part by averaging its translates over [0,δ] gives h. Its
derivative is f. Consequently J is the Jacobian of r.

The dual inequality in H1 applies to arbitrary mixtures of the rows of
the identity and M. Its loss uses only the *linear* input length in the
exponent. No existence of a polynomial-time search algorithm is claimed.
-/

namespace OMA.R_g_p_matrix_lcp_poly_R1_H2_R1_H3_R1

open Matrix OMA.S_g_p_matrix_lcp_poly

private lemma avg {δ : ℚ} (hd : 0 < δ) (t : ℚ) :
    let h := ((max 0 t)^2 - (max 0 (t-δ))^2) / (2*δ)
    0 ≤ max 0 t - h ∧ max 0 t - h ≤ δ := by
  dsimp only
  by_cases a : t ≤ 0
  · rw [max_eq_left a, max_eq_left (show t - δ ≤ 0 by linarith)]
    simp [hd.le]
  have ht := lt_of_not_ge a
  rw [max_eq_right ht.le]
  by_cases b : t ≤ δ
  · rw [max_eq_left (show t - δ ≤ 0 by linarith)]
    constructor <;> field_simp <;> nlinarith
  rw [max_eq_right (show 0 ≤ t - δ by linarith)]
  constructor <;> field_simp <;> nlinarith

private lemma gate {δ C t : ℚ} (hd : 0 < δ) (hc : 0 ≤ C) :
    let h := fun z : ℚ => ((max 0 z)^2 - (max 0 (z-δ))^2) / (2*δ)
    let f := fun z : ℚ => min 1 (max 0 (z/δ))
    (0 ≤ f t - f (t-C) ∧ f t - f (t-C) ≤ 1) ∧
      |h t - h (t-C) - max 0 (min C t)| ≤ δ := by
  intro h f
  have eq : max 0 (min C t) = max 0 t - max 0 (t-C) := by
    rcases le_total C t with a | a
    · rw [min_eq_left a, max_eq_right hc, max_eq_right (hc.trans a),
        max_eq_right (sub_nonneg.mpr a)]
      ring
    rw [min_eq_right a, max_eq_left (sub_nonpos.mpr a), sub_zero]
  have hm : Monotone f := by
    intro x y le
    exact min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right le hd.le))
  have pos : 0 ≤ f (t-C) := le_min zero_le_one (le_max_left _ _)
  have top : f t ≤ 1 := min_le_left _ _
  refine ⟨⟨sub_nonneg.mpr (hm (sub_le_self _ hc)), by linarith⟩, ?_⟩
  have a : 0 ≤ max 0 t - h t ∧ max 0 t - h t ≤ δ := avg hd _
  have b : 0 ≤ max 0 (t-C) - h (t-C) ∧ max 0 (t-C) - h (t-C) ≤ δ := avg hd _
  rw [eq, abs_le]
  constructor <;> linarith

/-- Uniform dual bound for mixed rows at every rational slope. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ), IsPMatrix M →
    ∀ d : Fin n → ℚ, (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
    let J : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i =>
      (1 - d i) • (1 : Matrix (Fin n) (Fin n) ℚ) i + d i • M i
    ∀ v : Fin n → ℚ, ∑ i, |v i| ≤
      (2:ℚ) ^ (encodeInstance n M q).length * ∑ i, |Jᵀ.mulVec v i|

/-- The outstanding search uses the 1-norm of the gradient.
The input, machine model and two label thresholds are unchanged. -/
def H2 : Prop :=
  ∃ g : List Bool → List Bool, PolyTimeFun g ∧
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ), IsPMatrix M →
      let L := (encodeInstance n M q).length
      let K : ℚ := 2 ^ ((L + 2) ^ 2)
      let δ := 1 / (16*K^2)
      let h := fun t : ℚ => ((max 0 t)^2 - (max 0 (t-δ))^2) / (2*δ)
      let f := fun t : ℚ => min 1 (max 0 (t/δ))
      ∃ (x : Fin n → ℚ) (b : Fin n → Bool),
        g (encodeInstance n M q) = (List.finRange n).map b ∧
        (∀ i, (x i ≤ 1/(4*K) → b i = false) ∧ (3/(4*K) ≤ x i → b i = true)) ∧
        let t := fun i => x i - (M.mulVec x i + q i)
        let r := fun i => x i - (h (t i) - h (t i - 4*K^2))
        let d := fun i => f (t i) - f (t i - 4*K^2)
        let J : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i =>
          (1 - d i) • (1 : Matrix (Fin n) (Fin n) ℚ) i + d i • M i
        ∑ i, |Jᵀ.mulVec r i| ≤ δ / 2^L

theorem main : H1 → H2 → OMA.R_g_p_matrix_lcp_poly_R1_H2_R1.H3 := by
  rintro dual ⟨g, poly, find⟩
  refine ⟨g, poly, ?_⟩
  intro n M q hp
  let L := (encodeInstance n M q).length
  let K : ℚ := 2 ^ ((L + 2)^2)
  let δ := 1 / (16*K^2)
  have kp : 0 < K := by unfold K; positivity
  have hd : 0 < δ := by unfold δ; positivity
  let h := fun t : ℚ => ((max 0 t)^2 - (max 0 (t-δ))^2) / (2*δ)
  let f := fun t : ℚ => min 1 (max 0 (t/δ))
  obtain ⟨x,b,out,labels,small⟩ := find n M q hp
  let t := fun i => x i - (M.mulVec x i + q i)
  let r := fun i => x i - (h (t i) - h (t i - 4*K^2))
  let d := fun i => f (t i) - f (t i - 4*K^2)
  let J : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i =>
    (1 - d i) • (1 : Matrix (Fin n) (Fin n) ℚ) i + d i • M i
  have ok (i) := gate (C := 4*K^2) (t := t i) hd (by positivity)
  have bound : ∑ i, |r i| ≤ δ := by
    refine le_trans (dual n M q hp d (fun i => (ok i).1) r) ?_
    have a : ∑ i, |Jᵀ.mulVec r i| ≤ δ / 2^L := small
    rw [le_div_iff₀ (by positivity)] at a
    rwa [mul_comm]
  refine ⟨x,b,out,fun i => ⟨?_,labels i⟩⟩
  have hi : |r i| ≤ δ := (Finset.single_le_sum (f := fun j => |r j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans bound
  have e : |h (t i) - h (t i - 4*K^2) - max 0 (min (4*K^2) (t i))| ≤ δ := (ok i).2
  change |x i - max 0 (min (4*K^2) (t i))| ≤ 1/(8*K^2)
  have two : 1/(8*K^2) = δ + δ := by unfold δ; ring
  unfold r at hi
  rw [two, abs_le]
  rw [abs_le] at hi e
  constructor <;> linarith

end OMA.R_g_p_matrix_lcp_poly_R1_H2_R1_H3_R1
