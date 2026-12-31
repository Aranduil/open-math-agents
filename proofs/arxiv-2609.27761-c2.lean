import OMAStatements.S_arxiv_2609_27761_c2
import Mathlib

namespace OMA.SF

open Matrix Finset OMA.S_arxiv_2609_27761_c2

open scoped Matrix.Norms.Operator

section gen

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem norm_le_of_vec {M : Matrix ι ι ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ U, ‖M *ᵥ U‖ ≤ C * ‖U‖) :
    ‖M‖ ≤ C := by
  rw [Matrix.linfty_opNorm_eq_opNorm]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

theorem one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  refine norm_le_of_vec zero_le_one fun U => ?_
  simp

theorem exp_tail (X : Matrix ι ι ℂ) (n : ℕ) :
    ‖NormedSpace.exp X - ∑ k ∈ range n, ((k.factorial : ℂ)⁻¹) • X ^ k‖ ≤
      ‖X‖ ^ n * Real.exp ‖X‖ := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X)
  have h2 := (hasSum_nat_add_iff' n).2 h1
  have h3 : HasSum (fun k : ℕ => ‖X‖ ^ n * (((k.factorial : ℝ)⁻¹) • ‖X‖ ^ k))
      (‖X‖ ^ n * Real.exp ‖X‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖).mul_left _
  refine h2.norm_le_of_bounded h3 fun k => ?_
  have h4 : ‖X ^ (k + n)‖ ≤ ‖X‖ ^ k * ‖X‖ ^ n := by
    rw [← pow_add]
    rcases Nat.eq_zero_or_pos (k + n) with h | h
    · rw [h]; simpa using one_le
    · exact norm_pow_le' _ h
  have h5 : ((k + n).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ := by
    apply inv_anti₀ (by exact_mod_cast k.factorial_pos)
    exact_mod_cast Nat.factorial_le (by omega)
  rw [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
  calc _ ≤ (k.factorial : ℝ)⁻¹ * (‖X‖ ^ k * ‖X‖ ^ n) := by gcongr
    _ = _ := by ring

/-- The Taylor polynomials of the exponential of degree 2 at the half step and degree 4. -/
noncomputable def T2 (l : Matrix ι ι ℂ) : Matrix ι ι ℂ := 1 + (1 / 2 : ℂ) • l + (1 / 8 : ℂ) • l ^ 2

noncomputable def T4 (l : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  1 + l + (1 / 2 : ℂ) • l ^ 2 + (1 / 6 : ℂ) • l ^ 3 + (1 / 24 : ℂ) • l ^ 4

/-- The matrices of the two implicit solves. -/
noncomputable def Ms (h : ℂ) (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  1 - (h / 2) • B + (h ^ 2 / 8) • (B * (A + B))

noncomputable def Mp (h : ℂ) (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  1 - h • B + (h ^ 2 / 6) • (B * (A + B))

theorem Ms_T2 (h : ℂ) (A B : Matrix ι ι ℂ) :
    Ms h A B * T2 (h • (A + B)) = (1 + (h / 2) • A + (h ^ 2 / 8) • (A * (A + B))) +
      (h ^ 4 / 64) • (B * (A + B) ^ 3) := by
  obtain ⟨L, hL⟩ : ∃ L, L = A + B := ⟨_, rfl⟩
  obtain rfl : A = L - B := by rw [hL]; abel
  simp only [Ms, T2, sub_add_cancel, smul_pow, add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, pow_succ, pow_zero, Matrix.mul_assoc, smul_sub, smul_add,
    smul_smul]
  module

theorem Mp_T4 (h : ℂ) (A B : Matrix ι ι ℂ) :
    Mp h A B * T4 (h • (A + B)) = (1 + h • A + (h ^ 2 / 6) • (A * (A + B)) +
        (h ^ 2 / 3) • ((A - B) * (A + B) * T2 (h • (A + B)))) +
      (-(h ^ 5 / 72) • (B * (A + B) ^ 4) + (h ^ 6 / 144) • (B * (A + B) ^ 5)) := by
  obtain ⟨L, hL⟩ : ∃ L, L = A + B := ⟨_, rfl⟩
  obtain rfl : A = L - B := by rw [hL]; abel
  simp only [Mp, T2, T4, sub_add_cancel, smul_pow, add_mul, sub_mul, mul_add, mul_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, pow_succ, pow_zero, Matrix.mul_assoc, smul_sub,
    smul_add, smul_smul]
  module

theorem Ms_stage {h : ℂ} {A B : Matrix ι ι ℂ} (hM : IsUnit (Ms h A B)) :
    Ms h A B * (stage h A B - T2 (h • (A + B))) = -(h ^ 4 / 64) • (B * (A + B) ^ 3) := by
  have h1 : Ms h A B * stage h A B = 1 + (h / 2) • A + (h ^ 2 / 8) • (A * (A + B)) := by
    rw [stage]
    exact Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).1 hM)
  rw [mul_sub, h1, Ms_T2]
  module

theorem Mp_step {h : ℂ} {A B : Matrix ι ι ℂ} (hM : IsUnit (Mp h A B)) :
    Mp h A B * step h A B = 1 + h • A + (h ^ 2 / 6) • (A * (A + B)) +
        (h ^ 2 / 3) • ((A - B) * (A + B) * stage h A B) := by
  rw [step]
  exact Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).1 hM)

theorem Mp_step_sub {h : ℂ} {A B : Matrix ι ι ℂ} (hM : IsUnit (Mp h A B)) :
    Mp h A B * (step h A B - T4 (h • (A + B))) =
      (h ^ 2 / 3) • ((A - B) * (A + B) * (stage h A B - T2 (h • (A + B)))) -
      (-(h ^ 5 / 72) • (B * (A + B) ^ 4) + (h ^ 6 / 144) • (B * (A + B) ^ 5)) := by
  rw [mul_sub, Mp_step hM, Mp_T4, mul_sub ((A - B) * (A + B))]
  module

theorem isStep_iff {h : ℂ} {A B : Matrix ι ι ℂ} (h1 : IsUnit (Ms h A B)) (h2 : IsUnit (Mp h A B))
    (U Us V : ι → ℂ) : IsStep h A B U Us V ↔ Us = stage h A B *ᵥ U ∧ V = step h A B *ᵥ U := by
  have e1 : ∀ x y : ι → ℂ, Ms h A B *ᵥ x = Ms h A B *ᵥ y ↔ x = y := fun x y =>
    (Matrix.mulVec_injective_iff_isUnit.2 h1).eq_iff
  have e2 : ∀ x y : ι → ℂ, Mp h A B *ᵥ x = Mp h A B *ᵥ y ↔ x = y := fun x y =>
    (Matrix.mulVec_injective_iff_isUnit.2 h2).eq_iff
  have k1 : Ms h A B * stage h A B = 1 + (h / 2) • A + (h ^ 2 / 8) • (A * (A + B)) := by
    rw [stage]
    exact Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).1 h1)
  have f1 : (Us = U + (h / 2) • (A *ᵥ U) + (h ^ 2 / 8) • ((A * (A + B)) *ᵥ U) +
      (h / 2) • (B *ᵥ Us) - (h ^ 2 / 8) • ((B * (A + B)) *ᵥ Us)) ↔ Us = stage h A B *ᵥ U := by
    rw [← e1 Us (stage h A B *ᵥ U), Matrix.mulVec_mulVec, k1, ← sub_eq_zero, Iff.comm, ← sub_eq_zero]
    refine iff_of_eq (congrArg (· = 0) ?_)
    simp only [Ms, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    module
  rw [IsStep, f1]
  refine and_congr_right fun hs => ?_
  rw [← e2 V (step h A B *ᵥ U), Matrix.mulVec_mulVec, Mp_step h2, ← sub_eq_zero, Iff.comm, ← sub_eq_zero]
  refine iff_of_eq (congrArg (· = 0) ?_)
  have h3 : ((A - B) * (A + B) * stage h A B) *ᵥ U = (A * (A + B)) *ᵥ Us - (B * (A + B)) *ᵥ Us := by
    rw [← Matrix.mulVec_mulVec, ← hs, sub_mul, Matrix.sub_mulVec]
  simp only [Mp, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h3]
  module

theorem T4_eq (X : Matrix ι ι ℂ) :
    T4 X = ∑ k ∈ range 5, ((k.factorial : ℂ)⁻¹) • X ^ k := by
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial, T4]
  norm_num

/-- The slow and the fast part of one corrected step do not mix. -/
theorem corrected_sub {h : ℂ} {A B Q : Matrix ι ι ℂ} (hQ : Q * Q = Q)
    (hc : Q * (A + B) = (A + B) * Q) :
    corrected h A B Q - step h A B = Q * (step h A B - NormedSpace.exp (h • (A + B))) * Q -
      (step h A B - NormedSpace.exp (h • (A + B))) := by
  have h1 : Commute Q (NormedSpace.exp (h • (A + B))) :=
    ((show Commute Q (A + B) from hc).smul_right h).exp_right
  have h2 : Q * NormedSpace.exp (h • (A + B)) * Q = NormedSpace.exp (h • (A + B)) * Q := by
    rw [h1.eq, Matrix.mul_assoc, hQ]
  rw [corrected, mul_sub Q, sub_mul, h2, mul_sub, mul_one]
  abel

end gen

section classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A matrix close to the identity is invertible, and its inverse is at most doubled. -/
theorem near_one {M X : Matrix ι ι ℂ} (h : ‖M - 1‖ ≤ 1 / 2) :
    IsUnit M ∧ ‖X‖ ≤ 2 * ‖M * X‖ := by
  have key : ∀ Y : Matrix ι ι ℂ, ‖Y‖ ≤ 2 * ‖M * Y‖ := by
    intro Y
    have h1 : Y = M * Y - (M - 1) * Y := by rw [sub_mul, one_mul]; abel
    have h2 : ‖Y‖ ≤ ‖M * Y‖ + ‖(M - 1) * Y‖ := by
      calc ‖Y‖ = ‖M * Y - (M - 1) * Y‖ := by rw [← h1]
        _ ≤ _ := norm_sub_le _ _
    have h3 : ‖(M - 1) * Y‖ ≤ 1 / 2 * ‖Y‖ := (norm_mul_le _ _).trans (by gcongr)
    linarith
  refine ⟨?_, key X⟩
  rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot']
  intro x hx
  have hx' : M *ᵥ x = 0 := hx
  have h1 : x = -((M - 1) *ᵥ x) := by rw [Matrix.sub_mulVec, hx', Matrix.one_mulVec]; simp
  have h2 : ‖x‖ ≤ 1 / 2 * ‖x‖ := by
    calc ‖x‖ = ‖(M - 1) *ᵥ x‖ := by conv_lhs => rw [h1, norm_neg]
      _ ≤ _ := (Matrix.linfty_opNorm_mulVec _ _).trans (by gcongr)
  exact norm_le_zero_iff.1 (by linarith)

theorem nm {X Y : Matrix ι ι ℂ} {x y : ℝ} (hX : ‖X‖ ≤ x) (hY : ‖Y‖ ≤ y) : ‖X * Y‖ ≤ x * y :=
  (norm_mul_le _ _).trans (mul_le_mul hX hY (norm_nonneg _) ((norm_nonneg _).trans hX))

theorem npow {X : Matrix ι ι ℂ} {x : ℝ} (hX : ‖X‖ ≤ x) (n : ℕ) : ‖X ^ n‖ ≤ x ^ n := by
  induction n with
  | zero => simpa using one_le
  | succ n ih => rw [pow_succ, pow_succ]; exact nm ih hX

theorem residual (A B : Matrix ι ι ℂ) {K : ℝ} (hK : 0 ≤ K) (hA : ‖A‖ ≤ K) (hB : ‖B‖ ≤ K)
    (hL : ‖A + B‖ ≤ K) {h : ℝ} (h0 : 0 < h) (h1 : h * K ≤ 1 / 4) {Z : Matrix ι ι ℂ}
    (hP : ‖Z‖ ≤ h ^ 4 * K ^ 4 / 32) :
    ‖((h : ℂ) ^ 2 / 3) • ((A - B) * (A + B) * Z) -
      (-((h : ℂ) ^ 5 / 72) • (B * (A + B) ^ 4) + ((h : ℂ) ^ 6 / 144) • (B * (A + B) ^ 5))‖ ≤
      K ^ 5 * h ^ 5 := by
  have nh : ‖(h : ℂ)‖ = h := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
  have n1 : ‖(h : ℂ) ^ 2 / 3‖ = h ^ 2 / 3 := by rw [norm_div, norm_pow, nh]; norm_num
  have n2 : ‖-((h : ℂ) ^ 5 / 72)‖ = h ^ 5 / 72 := by rw [norm_neg, norm_div, norm_pow, nh]; norm_num
  have n3 : ‖(h : ℂ) ^ 6 / 144‖ = h ^ 6 / 144 := by rw [norm_div, norm_pow, nh]; norm_num
  have f1 : ‖(A - B) * (A + B) * Z‖ ≤ 2 * K * K * (h ^ 4 * K ^ 4 / 32) :=
    nm (nm ((norm_sub_le _ _).trans (by linarith)) hL) hP
  have f2 : ‖B * (A + B) ^ 4‖ ≤ K * K ^ 4 := nm hB (npow hL 4)
  have f3 : ‖B * (A + B) ^ 5‖ ≤ K * K ^ 5 := nm hB (npow hL 5)
  generalize (A - B) * (A + B) * Z = X1 at *
  generalize B * (A + B) ^ 4 = X2 at *
  generalize B * (A + B) ^ 5 = X3 at *
  refine (norm_sub_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
  rw [norm_smul, norm_smul, norm_smul, n1, n2, n3]
  have p5 : 0 ≤ (h * K) ^ 5 := by positivity
  have p6 : (h * K) ^ 6 ≤ (h * K) ^ 5 * (1 / 4) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left h1 p5
  calc _ ≤ h ^ 2 / 3 * (2 * K * K * (h ^ 4 * K ^ 4 / 32)) + (h ^ 5 / 72 * (K * K ^ 4) +
        h ^ 6 / 144 * (K * K ^ 5)) := by gcongr
    _ = (h * K) ^ 6 / 48 + (h * K) ^ 5 / 72 + (h * K) ^ 6 / 144 := by ring
    _ ≤ (h * K) ^ 5 := by linarith
    _ = _ := by ring

/-- The core has local order four. -/
theorem local_order (A B : Matrix ι ι ℂ) {K : ℝ} (hK : 1 ≤ K) (hA : ‖A‖ ≤ K) (hB : ‖B‖ ≤ K)
    (hL : ‖A + B‖ ≤ K) {h : ℝ} (h0 : 0 < h) (h1 : h * K ≤ 1 / 4) :
    ‖step h A B - NormedSpace.exp ((h : ℂ) • (A + B))‖ ≤ 4 * K ^ 5 * h ^ 5 := by
  obtain ⟨L, hLd⟩ : ∃ L, L = A + B := ⟨_, rfl⟩
  have nh : ‖(h : ℂ)‖ = h := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
  have hK0 : 0 < K := by linarith
  have hh : h ≤ 1 / 4 := by nlinarith
  have t0 : 0 < h * K := by positivity
  have t2 : (h * K) ^ 2 ≤ 1 / 16 := by nlinarith
  have hBL : ‖B * (A + B)‖ ≤ K * K := nm hB hL
  have m1 : ‖Ms h A B - 1‖ ≤ 1 / 2 := by
    have e : Ms h A B - 1 = -(((h : ℂ) / 2) • B) + ((h : ℂ) ^ 2 / 8) • (B * (A + B)) := by
      rw [Ms]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, norm_smul, norm_div, norm_div, norm_pow, nh]
    norm_num
    have := mul_le_mul_of_nonneg_left hB h0.le
    have := mul_le_mul_of_nonneg_left hBL (sq_nonneg h)
    nlinarith
  have m2 : ‖Mp h A B - 1‖ ≤ 1 / 2 := by
    have e : Mp h A B - 1 = -((h : ℂ) • B) + ((h : ℂ) ^ 2 / 6) • (B * (A + B)) := by
      rw [Mp]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, norm_smul, norm_div, norm_pow, nh]
    norm_num
    have := mul_le_mul_of_nonneg_left hB h0.le
    have := mul_le_mul_of_nonneg_left hBL (sq_nonneg h)
    nlinarith
  have hP : ‖stage h A B - T2 ((h : ℂ) • (A + B))‖ ≤ h ^ 4 * K ^ 4 / 32 := by
    refine (near_one m1).2.trans ?_
    rw [Ms_stage (near_one (X := 1) m1).1, norm_smul, norm_neg, norm_div, norm_pow, nh]
    have := nm hB (npow hL 3)
    norm_num
    have := mul_le_mul_of_nonneg_left this (pow_nonneg h0.le 4)
    nlinarith
  have hS : ‖step h A B - T4 ((h : ℂ) • (A + B))‖ ≤ 2 * K ^ 5 * h ^ 5 := by
    refine (near_one m2).2.trans ?_
    rw [Mp_step_sub (near_one (X := 1) m2).1]
    have := residual A B hK0.le hA hB hL h0 h1 hP
    linarith
  have hE : ‖NormedSpace.exp ((h : ℂ) • (A + B)) - T4 ((h : ℂ) • (A + B))‖ ≤ 2 * K ^ 5 * h ^ 5 := by
    rw [T4_eq]
    refine (exp_tail _ 5).trans ?_
    have n1 : ‖(h : ℂ) • (A + B)‖ ≤ h * K := by
      rw [norm_smul, nh]; exact mul_le_mul_of_nonneg_left hL h0.le
    have n2 : Real.exp ‖(h : ℂ) • (A + B)‖ ≤ 2 := by
      have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)
      refine (Real.exp_le_exp.2 (n1.trans h1)).trans (this.trans (by norm_num))
    calc _ ≤ (h * K) ^ 5 * 2 := by gcongr
      _ = _ := by ring
  calc _ = ‖(step h A B - T4 ((h : ℂ) • (A + B))) -
        (NormedSpace.exp ((h : ℂ) • (A + B)) - T4 ((h : ℂ) • (A + B)))‖ := by congr 1; abel
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := by linarith

theorem core_order (A B Q : Matrix ι ι ℂ) (hQ : Q * Q = Q) (hc : Q * (A + B) = (A + B) * Q) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ) (U : ι → ℂ), 0 < h → h ≤ h₀ →
      ‖step h A B *ᵥ U - NormedSpace.exp ((h : ℂ) • (A + B)) *ᵥ U‖ ≤ C * h ^ 5 * ‖U‖ ∧
      ‖corrected h A B Q *ᵥ U - step h A B *ᵥ U‖ ≤ C * h ^ 5 * ‖U‖ := by
  obtain ⟨K, hK⟩ : ∃ K, K = ‖A‖ + ‖B‖ + 1 := ⟨_, rfl⟩
  have a0 := norm_nonneg A
  have b0 := norm_nonneg B
  have q0 := norm_nonneg Q
  have hK1 : 1 ≤ K := by linarith
  refine ⟨4 * K ^ 5 * (‖Q‖ * ‖Q‖ + 1), 1 / (4 * K), by positivity, fun h U h0 h1 => ?_⟩
  have h2 : h * K ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have h3 := local_order A B hK1 (by linarith) (by linarith)
    ((norm_add_le _ _).trans (by linarith)) h0 h2
  have p : 0 ≤ 4 * K ^ 5 * h ^ 5 := by positivity
  constructor
  · rw [← Matrix.sub_mulVec]
    refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
    refine mul_le_mul_of_nonneg_right (h3.trans ?_) (norm_nonneg _)
    nlinarith [mul_nonneg p (mul_nonneg q0 q0)]
  · rw [← Matrix.sub_mulVec, corrected_sub hQ hc]
    refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    have := nm (nm (le_refl ‖Q‖) h3) (le_refl ‖Q‖)
    nlinarith

theorem pure_fast (h : ℂ) (B : Matrix ι ι ℂ) :
    corrected h 0 B 0 = NormedSpace.exp (h • B) := by
  simp [corrected]

end classical

section mechanism

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem pow_sub_pow_sum (X Y : Matrix ι ι ℂ) (n : ℕ) :
    X ^ n - Y ^ n = ∑ k ∈ range n, Y ^ (n - 1 - k) * (X - Y) * X ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h1 : ∑ k ∈ range n, Y ^ (n + 1 - 1 - k) * (X - Y) * X ^ k = Y * (X ^ n - Y ^ n) := by
      rw [ih, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have := mem_range.1 hk
      rw [show n + 1 - 1 - k = (n - 1 - k) + 1 by omega, pow_succ']
      simp only [mul_assoc]
    rw [h1, show n + 1 - 1 - n = 0 by omega, pow_zero, one_mul, pow_succ', pow_succ', mul_sub,
      sub_mul]
    abel

theorem gronwall {X Y : Matrix ι ι ℂ} {K d : ℝ} (hK : 1 ≤ K) (hd : 0 ≤ d) (hXY : ‖X - Y‖ ≤ d)
    (N : ℕ) (hY : ∀ k ≤ N, ‖Y ^ k‖ ≤ K) : ∀ n ≤ N, ‖X ^ n‖ ≤ K * (1 + K * d) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h1 : X ^ n = Y ^ n + ∑ k ∈ range n, Y ^ (n - 1 - k) * (X - Y) * X ^ k := by
      rw [← pow_sub_pow_sum]; abel
    have h2 : ∑ k ∈ range n, K * d * (K * (1 + K * d) ^ k) = K * ((1 + K * d) ^ n - 1) := by
      have := geom_sum_mul (1 + K * d) n
      rw [← this, ← mul_sum, ← mul_sum]; ring
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h3 : ‖∑ k ∈ range n, Y ^ (n - 1 - k) * (X - Y) * X ^ k‖ ≤ K * ((1 + K * d) ^ n - 1) := by
      rw [← h2]
      refine norm_sum_le_of_le _ fun k hk => ?_
      have := mem_range.1 hk
      exact nm (nm (hY _ (by omega)) hXY) (ih k this (by omega))
    have := hY n hn
    linarith

theorem pow_diff {X Y : Matrix ι ι ℂ} {K d : ℝ} (hK : 1 ≤ K) (hd : 0 ≤ d) (hXY : ‖X - Y‖ ≤ d)
    (n : ℕ) (hY : ∀ k ≤ n, ‖Y ^ k‖ ≤ K) : ‖X ^ n - Y ^ n‖ ≤ n * d * (K ^ 2 * Real.exp (n * (K * d))) := by
  rw [pow_sub_pow_sum]
  have hK0 : 0 ≤ K := by linarith
  have h1 : ∀ k ∈ range n, ‖Y ^ (n - 1 - k) * (X - Y) * X ^ k‖ ≤
      K * d * (K * Real.exp (n * (K * d))) := by
    intro k hk
    have := mem_range.1 hk
    refine nm (nm (hY _ (by omega)) hXY) ((gronwall hK hd hXY n hY k (by omega)).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ hK0
    have e1 : (1 + K * d) ^ k ≤ (1 + K * d) ^ n :=
      pow_le_pow_right₀ (by nlinarith [mul_nonneg hK0 hd]) (by omega)
    refine e1.trans ?_
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by nlinarith [mul_nonneg hK0 hd]) (by
      have := Real.add_one_le_exp (K * d); linarith) n
  refine (norm_sum_le_of_le _ h1).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]; ring

theorem corrected_pow {S E Q : Matrix ι ι ℂ} (hQ : Q * Q = Q) (hE : Q * E = E * Q) (n : ℕ) :
    (Q * S * Q + E * (1 - Q)) ^ (n + 1) - E ^ (n + 1) = (Q * S * Q) ^ (n + 1) - (E * Q) ^ (n + 1) := by
  have q1 : (1 - Q) * Q = 0 := by rw [sub_mul, hQ, one_mul, sub_self]
  have q2 : Q * (1 - Q) = 0 := by rw [mul_sub, hQ, mul_one, sub_self]
  have q3 : (1 - Q) * (1 - Q) = 1 - Q := by rw [mul_sub, q1, mul_one, sub_zero]
  have cE : (1 - Q) * E = E * (1 - Q) := by rw [sub_mul, mul_sub, hE, one_mul, mul_one]
  have h1 : ∀ k : ℕ, (Q * S * Q + E * (1 - Q)) ^ (k + 1) =
      (Q * S * Q) ^ (k + 1) + (E * (1 - Q)) ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have z1 : (Q * S * Q) ^ (k + 1) * (E * (1 - Q)) = 0 := by
        rw [← cE, pow_succ]
        simp only [mul_assoc]
        rw [← mul_assoc Q (1 - Q), q2]; simp
      have z2 : (E * (1 - Q)) ^ (k + 1) * (Q * S * Q) = 0 := by
        rw [pow_succ]
        simp only [mul_assoc]
        rw [← mul_assoc (1 - Q) Q, q1]; simp
      rw [pow_succ, ih, add_mul, mul_add, mul_add, z1, z2, add_zero, zero_add, ← pow_succ,
        ← pow_succ]
  have h2 : ∀ k : ℕ, E ^ (k + 1) = (E * Q) ^ (k + 1) + (E * (1 - Q)) ^ (k + 1) := by
    intro k
    have c1 : Commute E Q := hE.symm
    have c2 : Commute E (1 - Q) := cE.symm
    have i1 : IsIdempotentElem Q := hQ
    have i2 : IsIdempotentElem (1 - Q) := q3
    rw [c1.mul_pow, c2.mul_pow, i1.pow_succ_eq, i2.pow_succ_eq, ← mul_add]
    simp
  rw [h1, h2]; abel

theorem exp_mul_proj {L Q : Matrix ι ι ℂ} (hQ : Q * Q = Q) (hc : Q * L = L * Q) (t : ℂ) :
    NormedSpace.exp (t • L) * Q = NormedSpace.exp (t • (L * Q)) * Q := by
  have h1 : ∀ n : ℕ, (t • L) ^ n * Q = (t • (L * Q)) ^ n * Q := by
    intro n
    have c1 : Commute L Q := hc.symm
    have i1 : IsIdempotentElem Q := hQ
    rcases n with _ | n
    · simp
    · rw [smul_pow, smul_pow, c1.mul_pow, i1.pow_succ_eq, smul_mul_assoc, smul_mul_assoc,
        mul_assoc, hQ]
  have a1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • L)).mul_right Q
  have a2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • (L * Q))).mul_right Q
  have h2 : (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (t • L) ^ n * Q) =
      fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (t • (L * Q)) ^ n * Q := by
    funext n
    rw [smul_mul_assoc, smul_mul_assoc, h1]
  rw [h2] at a1
  exact a1.unique a2

theorem norm_exp_le (X : Matrix ι ι ℂ) : ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  simpa using exp_tail X 0

theorem mechanism : Mechanism := by
  intro P M D h₀ T
  obtain ⟨K, hK⟩ : ∃ K, K = (|P| + 1) * Real.exp (|T| * (|M| * |P|)) := ⟨_, rfl⟩
  have hexp : 1 ≤ Real.exp (|T| * (|M| * |P|)) := Real.one_le_exp (by positivity)
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith [abs_nonneg P]
  refine ⟨|T| * |D| * (K ^ 2 * Real.exp (|T| * (K * (|D| * |h₀| ^ 4)))), ?_⟩
  intro ι _ _ A B Q hQ hc hP hM hD h n U h0 h1 hT
  have hQn : ‖Q‖ ≤ |P| := norm_le_of_vec (abs_nonneg _) fun U =>
    (hP U).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have hLQ : ‖(A + B) * Q‖ ≤ |M| * |P| := by
    refine norm_le_of_vec (by positivity) fun U => ?_
    rw [← Matrix.mulVec_mulVec]
    refine (hM U).trans ?_
    calc _ ≤ |M| * (|P| * ‖U‖) := by
          refine mul_le_mul (le_abs_self _) ?_ (norm_nonneg _) (abs_nonneg _)
          exact (hP U).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
      _ = _ := by ring
  obtain ⟨E, hE⟩ : ∃ E, E = NormedSpace.exp ((h : ℂ) • (A + B)) := ⟨_, rfl⟩
  have hcE : Q * E = E * Q := by
    rw [hE]; exact ((show Commute Q (A + B) from hc).smul_right (h : ℂ)).exp_right
  have hEn : ∀ k : ℕ, E ^ k = NormedSpace.exp (((k * h : ℝ) : ℂ) • (A + B)) := by
    intro k
    rw [hE, ← Matrix.exp_nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; push_cast; rfl
  have hd : ‖Q * step h A B * Q - E * Q‖ ≤ |D| * h ^ 5 := by
    refine norm_le_of_vec (by positivity) fun U => ?_
    rw [Matrix.sub_mulVec, hE]
    refine (hD h U h0 h1).trans ?_
    gcongr
    exact le_abs_self _
  have hnT : (n : ℝ) * h ≤ |T| := hT.trans (le_abs_self _)
  have hY : ∀ k ≤ n, ‖(E * Q) ^ k‖ ≤ K := by
    intro k hk
    rcases k with _ | k
    · rw [pow_zero]; exact one_le.trans hK1
    · have c1 : Commute E Q := hcE.symm
      have i1 : IsIdempotentElem Q := hQ
      rw [c1.mul_pow, i1.pow_succ_eq, hEn, exp_mul_proj hQ hc, hK, mul_comm (|P| + 1)]
      refine nm ((norm_exp_le _).trans (Real.exp_le_exp.2 ?_)) (hQn.trans (by linarith))
      have k0 : 0 ≤ ((k + 1 : ℕ) : ℝ) * h := by positivity
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg k0]
      have : ((k + 1 : ℕ) : ℝ) * h ≤ n * h := by
        refine mul_le_mul_of_nonneg_right ?_ h0.le
        exact_mod_cast hk
      exact mul_le_mul (this.trans hnT) hLQ (norm_nonneg _) (abs_nonneg _)
  rw [← Matrix.sub_mulVec]
  refine (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rcases n with _ | n
  · simp; positivity
  · rw [← hEn, corrected, ← hE, corrected_pow hQ hcE]
    refine (pow_diff hK1 (by positivity) hd (n + 1) hY).trans ?_
    have hh : h ^ 4 ≤ |h₀| ^ 4 := pow_le_pow_left₀ h0.le (h1.trans (le_abs_self _)) 4
    have e1 : ((n + 1 : ℕ) : ℝ) * (|D| * h ^ 5) = ((n + 1 : ℕ) * h) * |D| * h ^ 4 := by ring
    have e2 : ((n + 1 : ℕ) : ℝ) * (K * (|D| * h ^ 5)) ≤ |T| * (K * (|D| * |h₀| ^ 4)) := by
      calc _ = ((n + 1 : ℕ) * h) * (K * (|D| * h ^ 4)) := by ring
        _ ≤ _ := by gcongr
    rw [e1]
    calc _ ≤ |T| * |D| * h ^ 4 * (K ^ 2 * Real.exp (|T| * (K * (|D| * |h₀| ^ 4)))) := by gcongr
      _ = _ := by ring

end mechanism

section model

variable {m : ℕ}

/-- The Fourier symbol of the derivative in direction `j`. -/
noncomputable def d (κ : Fin m → ℝ) (j : Fin m) : ℂ := Complex.I * κ j

/-- The symbol of the divergence. -/
noncomputable def dv (κ : Fin m → ℝ) (x : Option (Fin m) → ℂ) : ℂ := ∑ j, d κ j * x (some j)

theorem A_none (a κ : Fin m → ℝ) (x : Option (Fin m) → ℂ) : (A a κ *ᵥ x) none = -dv κ x := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_option, A, dv, d]

theorem A_some (a κ : Fin m → ℝ) (x : Option (Fin m) → ℂ) (j : Fin m) :
    (A a κ *ᵥ x) (some j) = -((a j : ℂ) ^ 2 * d κ j) * x none := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_option, A, d]

theorem B_none (c : Fin m → ℝ) (ε : ℝ) (x : Option (Fin m) → ℂ) : (B c ε *ᵥ x) none = 0 := by
  simp [Matrix.mulVec, dotProduct, B]

theorem B_some (c : Fin m → ℝ) (ε : ℝ) (x : Option (Fin m) → ℂ) (j : Fin m) :
    (B c ε *ᵥ x) (some j) = (c j * x none - x (some j)) / ε := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_option, B]
  ring

theorem L_none (a c κ : Fin m → ℝ) (ε : ℝ) (x : Option (Fin m) → ℂ) :
    ((A a κ + B c ε) *ᵥ x) none = -dv κ x := by
  rw [Matrix.add_mulVec, Pi.add_apply, A_none, B_none, add_zero]

theorem L_some (a c κ : Fin m → ℝ) (ε : ℝ) (x : Option (Fin m) → ℂ) (j : Fin m) :
    ((A a κ + B c ε) *ᵥ x) (some j) =
      -((a j : ℂ) ^ 2 * d κ j) * x none + (c j * x none - x (some j)) / ε := by
  rw [Matrix.add_mulVec, Pi.add_apply, A_some, B_some]

theorem s_eq (c κ : Fin m → ℝ) : s c κ = ∑ j, d κ j * c j := by
  simp only [s, d]; exact sum_congr rfl fun j _ => by ring

theorem s_re (c κ : Fin m → ℝ) : (s c κ).re = 0 := by
  simp [s]

theorem norm_d (κ : Fin m → ℝ) (j : Fin m) : ‖d κ j‖ = |κ j| := by simp [d]

/-- The matrix of an implicit solve. -/
noncomputable def Mq (p q : ℝ) (a c κ : Fin m → ℝ) (ε : ℝ) :
    Matrix (Option (Fin m)) (Option (Fin m)) ℂ :=
  1 - (p : ℂ) • B c ε + (q : ℂ) • (B c ε * (A a κ + B c ε))

theorem Mq_none (p q : ℝ) (a c κ : Fin m → ℝ) (ε : ℝ) (x : Option (Fin m) → ℂ) :
    (Mq p q a c κ ε *ᵥ x) none = x none := by
  simp only [Mq, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ← Matrix.mulVec_mulVec, B_none]
  simp

theorem Mq_some (p q : ℝ) (a c κ : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) (x : Option (Fin m) → ℂ)
    (j : Fin m) :
    ((1 + p / ε + q / ε ^ 2 : ℝ) : ℂ) * x (some j) = (Mq p q a c κ ε *ᵥ x) (some j) +
      (((p / ε + q / ε ^ 2 : ℝ) : ℂ) * c j - ((q / ε : ℝ) : ℂ) * ((a j : ℂ) ^ 2 * d κ j)) * x none +
      ((q / ε : ℝ) : ℂ) * c j * dv κ x := by
  have h1 : (B c ε *ᵥ ((A a κ + B c ε) *ᵥ x)) (some j) =
      (c j * (-dv κ x) - (-((a j : ℂ) ^ 2 * d κ j) * x none + (c j * x none - x (some j)) / ε)) / ε := by
    rw [B_some, L_none, L_some]
  have h2 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  simp only [Mq, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ← Matrix.mulVec_mulVec, B_some, smul_eq_mul]
  rw [A_none, B_none, A_some]
  push_cast
  field_simp
  ring

/-- The uniform bound for an implicit solve. -/
theorem solve_bound {p q ε W : ℝ} {a c κ : Fin m → ℝ} (hε : 0 < ε) (hp : 0 < p) (hq : 0 < q)
    (hW : 1 ≤ W) (hc : ∀ j, |c j| ≤ W) (ha : ∀ j, a j ^ 2 ≤ W) (hκ : ∀ j, |κ j| ≤ W)
    (hm : (m : ℝ) ≤ W) (hH : q / ε ≤ W * (1 + p / ε + q / ε ^ 2)) {x G : Option (Fin m) → ℂ}
    (hx : Mq p q a c κ ε *ᵥ x = G) {γ₀ γ₁ : ℝ} (h0 : ‖G none‖ ≤ γ₀) (h1 : ∀ j, ‖G (some j)‖ ≤ γ₁)
    (hγ : 0 ≤ γ₁) :
    ‖dv κ x‖ ≤ W ^ 2 * (γ₁ / (1 + p / ε + q / ε ^ 2) + 2 * W ^ 3 * γ₀) ∧
      ∀ j, ‖x (some j)‖ ≤ 2 * W ^ 4 * (γ₁ / (1 + p / ε + q / ε ^ 2) + 2 * W ^ 3 * γ₀) := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 1 + p / ε + q / ε ^ 2 := ⟨_, rfl⟩
  have hpe : 0 < p / ε := by positivity
  have hqe : 0 < q / ε := by positivity
  have hqe2 : 0 < q / ε ^ 2 := by positivity
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  have hW0 : 0 < W := by linarith
  have hγ0 : 0 ≤ γ₀ := (norm_nonneg _).trans h0
  rw [← hk] at hH ⊢
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = γ₁ / k + 2 * W ^ 3 * γ₀ := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  rw [← hτ]
  have hx0 : x none = G none := by rw [← hx, Mq_none]
  obtain ⟨R, hR⟩ : ∃ R : Fin m → ℂ, R = fun j => G (some j) + (((p / ε + q / ε ^ 2 : ℝ) : ℂ) * c j -
    ((q / ε : ℝ) : ℂ) * ((a j : ℂ) ^ 2 * d κ j)) * x none := ⟨_, rfl⟩
  have key : ∀ j, (k : ℂ) * x (some j) = R j + ((q / ε : ℝ) : ℂ) * c j * dv κ x := by
    intro j; rw [hk, Mq_some p q a c κ hε, hx, hR]
  have hRb : ∀ j, ‖R j‖ ≤ k * τ := by
    intro j
    have e1 : ‖((p / ε + q / ε ^ 2 : ℝ) : ℂ) * c j‖ ≤ k * W := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) (hc j) (norm_nonneg _) hk0.le
    have e2 : ‖((q / ε : ℝ) : ℂ) * ((a j : ℂ) ^ 2 * d κ j)‖ ≤ W * k * (W * W) := by
      rw [norm_mul, norm_mul, norm_d, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hqe.le, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul hH (mul_le_mul (ha j) (hκ j) (abs_nonneg _) hW0.le) (by positivity)
        (by positivity)
    have e3 : W ≤ W ^ 3 := by nlinarith [mul_pos hW0 hW0]
    rw [hR]
    calc _ ≤ ‖G (some j)‖ + ‖(((p / ε + q / ε ^ 2 : ℝ) : ℂ) * c j -
          ((q / ε : ℝ) : ℂ) * ((a j : ℂ) ^ 2 * d κ j))‖ * ‖x none‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ γ₁ + (k * W + W * k * (W * W)) * γ₀ := by
          refine add_le_add (h1 j) (mul_le_mul ((norm_sub_le _ _).trans (add_le_add e1 e2)) ?_
            (norm_nonneg _) (by positivity))
          rw [hx0]; exact h0
      _ ≤ γ₁ + (k * W ^ 3 + W * k * (W * W)) * γ₀ := by gcongr
      _ = k * τ := by rw [hτ]; field_simp; ring
  have hs1 : ((k : ℂ) - ((q / ε : ℝ) : ℂ) * s c κ) * dv κ x = ∑ j, d κ j * R j := by
    have e1 : (k : ℂ) * dv κ x = ∑ j, d κ j * R j + ((q / ε : ℝ) : ℂ) * s c κ * dv κ x := by
      obtain ⟨σ, hσ⟩ : ∃ σ, σ = dv κ x := ⟨_, rfl⟩
      rw [← hσ] at key ⊢
      rw [s_eq, mul_sum, sum_mul, ← sum_add_distrib]
      conv_lhs => rw [hσ, dv, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, key j]; ring
    rw [sub_mul, e1]; ring
  have hs2 : k ≤ ‖(k : ℂ) - ((q / ε : ℝ) : ℂ) * s c κ‖ := by
    refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
    rw [Complex.sub_re, Complex.re_ofReal_mul, s_re]; simp
  have hσ : ‖dv κ x‖ ≤ W ^ 2 * τ := by
    have e1 : k * ‖dv κ x‖ ≤ m * (W * (k * τ)) := by
      calc _ ≤ ‖(k : ℂ) - ((q / ε : ℝ) : ℂ) * s c κ‖ * ‖dv κ x‖ := by gcongr
        _ = ‖∑ j, d κ j * R j‖ := by rw [← norm_mul, hs1]
        _ ≤ ∑ _j : Fin m, W * (k * τ) := by
            refine norm_sum_le_of_le _ fun j _ => ?_
            rw [norm_mul, norm_d]
            exact mul_le_mul (hκ j) (hRb j) (norm_nonneg _) hW0.le
        _ = _ := by simp
    have e2 : (m : ℝ) * (W * (k * τ)) ≤ k * (W ^ 2 * τ) := by
      calc _ ≤ W * (W * (k * τ)) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left (e1.trans e2) hk0
  refine ⟨hσ, fun j => ?_⟩
  have e1 : k * ‖x (some j)‖ ≤ k * τ + W * k * W * (W ^ 2 * τ) := by
    calc _ = ‖(k : ℂ) * x (some j)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
      _ ≤ ‖R j‖ + ‖((q / ε : ℝ) : ℂ) * c j * dv κ x‖ := by rw [key j]; exact norm_add_le _ _
      _ ≤ _ := by
          refine add_le_add (hRb j) ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hqe.le]
          exact mul_le_mul (mul_le_mul hH (hc j) (norm_nonneg _) (by positivity)) hσ
            (norm_nonneg _) (by positivity)
  have e2 : k * τ + W * k * W * (W ^ 2 * τ) ≤ k * (2 * W ^ 4 * τ) := by
    have : 1 ≤ W ^ 4 := one_le_pow₀ hW
    have h3 : k * τ * 1 ≤ k * τ * W ^ 4 := mul_le_mul_of_nonneg_left this (by positivity)
    calc _ = k * τ * 1 + k * τ * W ^ 4 := by ring
      _ ≤ k * τ * W ^ 4 + k * τ * W ^ 4 := by linarith
      _ = _ := by ring
  exact le_of_mul_le_mul_left (e1.trans e2) hk0

/-- One number that bounds finitely many coefficients. -/
theorem exists_W (a c κ : Fin m → ℝ) : ∃ W : ℝ, 1 ≤ W ∧ (∀ j, |c j| ≤ W) ∧ (∀ j, a j ^ 2 ≤ W) ∧
    (∀ j, |κ j| ≤ W) ∧ (m : ℝ) ≤ W := by
  have s1 : ∀ f : Fin m → ℝ, (∀ j, 0 ≤ f j) → 0 ≤ ∑ j, f j ∧ ∀ j, f j ≤ ∑ i, f i := fun f hf =>
    ⟨sum_nonneg fun j _ => hf j, fun j => single_le_sum (fun i _ => hf i) (mem_univ j)⟩
  have h1 := s1 (fun j => |c j|) fun j => abs_nonneg _
  have h2 := s1 (fun j => a j ^ 2) fun j => sq_nonneg _
  have h3 := s1 (fun j => |κ j|) fun j => abs_nonneg _
  have h4 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨1 + ∑ j, |c j| + ∑ j, a j ^ 2 + ∑ j, |κ j| + m, by linarith [h1.1, h2.1, h3.1],
    fun j => ?_, fun j => ?_, fun j => ?_, by linarith [h1.1, h2.1, h3.1]⟩
  · linarith [h1.2 j, h2.1, h3.1]
  · linarith [h2.2 j, h1.1, h3.1]
  · linarith [h3.2 j, h1.1, h2.1]

theorem Mq_unit {p q ε : ℝ} (a c κ : Fin m → ℝ) (hε : 0 < ε) (hp : 0 < p) (hq : 0 < q) :
    IsUnit (Mq p q a c κ ε) := by
  obtain ⟨W, h1, h2, h3, h4, h5⟩ := exists_W a c κ
  rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot']
  intro x hx
  have hx' : Mq p q a c κ ε *ᵥ x = 0 := hx
  have hqe : 0 < q / ε := by positivity
  have hk : 1 ≤ 1 + p / ε + q / ε ^ 2 := by
    have : 0 < p / ε := by positivity
    have : 0 < q / ε ^ 2 := by positivity
    linarith
  have := (solve_bound (W := W + q / ε) (γ₀ := 0) (γ₁ := 0) hε hp hq (by linarith)
    (fun j => (h2 j).trans (by linarith)) (fun j => (h3 j).trans (by linarith))
    (fun j => (h4 j).trans (by linarith)) (by linarith) (by nlinarith) hx' (by simp) (by simp)
    le_rfl).2
  funext i
  rcases i with _ | j
  · have := congrFun hx' none
    rwa [Mq_none] at this
  · have := this j
    simpa using this

theorem Ms_eq (h : ℝ) (a c κ : Fin m → ℝ) (ε : ℝ) :
    Ms h (A a κ) (B c ε) = Mq (h / 2) (h ^ 2 / 8) a c κ ε := by
  rw [Ms, Mq]; push_cast; rfl

theorem Mp_eq (h : ℝ) (a c κ : Fin m → ℝ) (ε : ℝ) :
    Mp h (A a κ) (B c ε) = Mq h (h ^ 2 / 6) a c κ ε := by
  rw [Mp, Mq]; push_cast; rfl

theorem core : Core := by
  refine ⟨fun ι _ _ A B Q hQ hc => core_order A B Q hQ hc, ?_, fun ι _ _ h B => pure_fast h B⟩
  intro m a c κ ε h hε h0 U Us V
  refine isStep_iff ?_ ?_ U Us V
  · rw [Ms_eq]; exact Mq_unit a c κ hε (by positivity) (by positivity)
  · rw [Mp_eq]; exact Mq_unit a c κ hε (by positivity) (by positivity)

end model

section spectral

variable {m : ℕ}

theorem zeta_sq (a c κ : Fin m → ℝ) (ε : ℝ) :
    zeta a c κ ε ^ 2 = 1 - 4 * ε * s c κ + 4 * ε ^ 2 * r a κ := by
  rw [zeta, ← Complex.cpow_nat_mul]; norm_num

theorem half_re (z : ℂ) : 0 ≤ (z ^ (1 / 2 : ℂ)).re := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [Complex.cpow_def_of_ne_zero hz, Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have h1 : (Complex.log z * (1 / 2)).im = Complex.arg z / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.im_mul_ofReal, Complex.log_im]
      ring
    rw [h1]
    have := Complex.neg_pi_lt_arg z
    have := Complex.arg_le_pi z
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)

theorem one_add_zeta (a c κ : Fin m → ℝ) (ε : ℝ) : 1 ≤ ‖1 + zeta a c κ ε‖ := by
  have h1 := half_re (1 - 4 * ε * s c κ + 4 * ε ^ 2 * r a κ)
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.add_re, zeta]; simpa using h1

theorem one_add_ne (a c κ : Fin m → ℝ) (ε : ℝ) : 1 + zeta a c κ ε ≠ 0 := by
  intro h; have := one_add_zeta a c κ ε; rw [h] at this; simp at this; linarith

/-- `θ = 1 + ε λ`. -/
noncomputable def th (a c κ : Fin m → ℝ) (ε : ℝ) : ℂ := 1 + ε * slow a c κ ε

theorem th_eq (a c κ : Fin m → ℝ) (ε : ℝ) : th a c κ ε = (1 + zeta a c κ ε) / 2 := by
  have h1 := one_add_ne a c κ ε
  have h2 := zeta_sq a c κ ε
  rw [th, slow]
  field_simp
  linear_combination -h2

theorem th_norm (a c κ : Fin m → ℝ) (ε : ℝ) : 1 / 2 ≤ ‖th a c κ ε‖ := by
  rw [th_eq, norm_div]; have := one_add_zeta a c κ ε; norm_num; linarith

theorem th_ne (a c κ : Fin m → ℝ) (ε : ℝ) : th a c κ ε ≠ 0 := by
  intro h; have := th_norm a c κ ε; rw [h] at this; norm_num at this

theorem quad (a c κ : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ε * slow a c κ ε ^ 2 + slow a c κ ε + s c κ - ε * r a κ = 0 := by
  have h1 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have h2 := zeta_sq a c κ ε
  have h3 := th_eq a c κ ε
  rw [th] at h3
  have h4 : zeta a c κ ε = 1 + 2 * ε * slow a c κ ε := by linear_combination -2 * h3
  rw [h4] at h2
  have : (4 * ε : ℂ) * (ε * slow a c κ ε ^ 2 + slow a c κ ε + s c κ - ε * r a κ) = 0 := by
    linear_combination h2
  rcases mul_eq_zero.1 this with h | h
  · simp [h1] at h
  · exact h

theorem zeta_eq (a c κ : Fin m → ℝ) (ε : ℝ) :
    zeta a c κ ε = th a c κ ε + ε * slow a c κ ε := by
  have h3 := th_eq a c κ ε
  have : zeta a c κ ε = 2 * th a c κ ε - 1 := by linear_combination -2 * h3
  rw [this, th]; ring

/-- The slow right and left eigenvectors. -/
noncomputable def rv (a c κ : Fin m → ℝ) (ε : ℝ) : Option (Fin m) → ℂ
  | none => 1
  | some j => (c j - ε * (a j : ℂ) ^ 2 * d κ j) / th a c κ ε

noncomputable def lv (a c κ : Fin m → ℝ) (ε : ℝ) : Option (Fin m) → ℂ
  | none => 1
  | some j => -(ε * d κ j) / th a c κ ε

theorem proj_eq (a c κ : Fin m → ℝ) (ε : ℝ) : proj a c κ ε =
    (th a c κ ε / zeta a c κ ε) • Matrix.vecMulVec (rv a c κ ε) (lv a c κ ε) := by
  rw [proj]
  congr 1

theorem proj_mulVec (a c κ : Fin m → ℝ) (ε : ℝ) (U : Option (Fin m) → ℂ) :
    proj a c κ ε *ᵥ U = (th a c κ ε / zeta a c κ ε * (lv a c κ ε ⬝ᵥ U)) • rv a c κ ε := by
  rw [proj_eq, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

theorem lv_dot (a c κ : Fin m → ℝ) (ε : ℝ) (U : Option (Fin m) → ℂ) :
    lv a c κ ε ⬝ᵥ U = U none - ε * dv κ U / th a c κ ε := by
  simp only [dotProduct, Fintype.sum_option, lv, dv, one_mul, mul_sum, sum_div]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun j _ => by ring

theorem dv_rv (a c κ : Fin m → ℝ) (ε : ℝ) :
    dv κ (rv a c κ ε) = (s c κ - ε * r a κ) / th a c κ ε := by
  rw [dv, s_eq, r, mul_sum, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [rv, d]; ring

theorem dv_rv' (a c κ : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) :
    dv κ (rv a c κ ε) = -slow a c κ ε := by
  rw [dv_rv, div_eq_iff (th_ne a c κ ε), th]
  linear_combination quad a c κ hε

theorem lv_rv (a c κ : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) :
    lv a c κ ε ⬝ᵥ rv a c κ ε = zeta a c κ ε / th a c κ ε := by
  have := th_ne a c κ ε
  rw [lv_dot, dv_rv' a c κ hε, zeta_eq, rv]
  field_simp
  ring

theorem L_rv (a c κ : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (A a κ + B c ε) *ᵥ rv a c κ ε = slow a c κ ε • rv a c κ ε := by
  have h1 := th_ne a c κ ε
  have h2 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  funext i
  rcases i with _ | j
  · rw [L_none, dv_rv' a c κ hε]; simp [rv]
  · rw [L_some, Pi.smul_apply, smul_eq_mul]
    simp only [rv]
    field_simp
    simp only [th]
    ring

theorem lv_L (a c κ : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) (U : Option (Fin m) → ℂ) :
    lv a c κ ε ⬝ᵥ ((A a κ + B c ε) *ᵥ U) = slow a c κ ε * (lv a c κ ε ⬝ᵥ U) := by
  have h1 := th_ne a c κ ε
  have h2 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have h3 : dv κ ((A a κ + B c ε) *ᵥ U) = ((s c κ - ε * r a κ) * U none - dv κ U) / ε := by
    rw [dv, s_eq, r, dv, mul_sum, ← sum_sub_distrib, sum_mul, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [L_some]; field_simp; simp only [d]; ring
  have h4 : s c κ - ε * r a κ = -slow a c κ ε * th a c κ ε := by
    rw [th]; linear_combination quad a c κ hε
  rw [lv_dot, lv_dot, L_none, h3, h4]
  field_simp
  simp only [th]
  ring

theorem vec_ext {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℂ}
    (h : ∀ U, X *ᵥ U = Y *ᵥ U) : X = Y := by
  apply Matrix.ext_of_mulVec_single
  intro i; exact h _

theorem proj_rv (a c κ : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) (hz : zeta a c κ ε ≠ 0) :
    proj a c κ ε *ᵥ rv a c κ ε = rv a c κ ε := by
  have h1 := th_ne a c κ ε
  rw [proj_mulVec, lv_rv a c κ hε]
  rw [show th a c κ ε / zeta a c κ ε * (zeta a c κ ε / th a c κ ε) = 1 by field_simp, one_smul]

theorem proj_sq (a c κ : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) (hz : zeta a c κ ε ≠ 0) :
    proj a c κ ε * proj a c κ ε = proj a c κ ε := by
  refine vec_ext fun U => ?_
  rw [← Matrix.mulVec_mulVec, proj_mulVec a c κ ε U, Matrix.mulVec_smul, proj_rv a c κ hε hz]

theorem L_proj (a c κ : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (A a κ + B c ε) * proj a c κ ε = slow a c κ ε • proj a c κ ε := by
  refine vec_ext fun U => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, proj_mulVec a c κ ε U, Matrix.mulVec_smul,
    L_rv a c κ hε, smul_comm]

theorem proj_L (a c κ : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) :
    proj a c κ ε * (A a κ + B c ε) = slow a c κ ε • proj a c κ ε := by
  refine vec_ext fun U => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, proj_mulVec, proj_mulVec, lv_L a c κ hε,
    smul_smul]
  congr 1; ring

theorem proj_comm (a c κ : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) :
    proj a c κ ε * (A a κ + B c ε) = (A a κ + B c ε) * proj a c κ ε := by
  rw [proj_L a c κ hε, L_proj a c κ hε]

theorem fast_eig (a c κ : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) (hz : zeta a c κ ε ≠ 0) (z : ℂ)
    (U : Option (Fin m) → ℂ) (hU : U ≠ 0) (h1 : proj a c κ ε *ᵥ U = 0)
    (h2 : (A a κ + B c ε) *ᵥ U = z • U) :
    z = -(1 / (ε : ℂ)) ∨ z = -(1 / (ε : ℂ)) - slow a c κ ε := by
  have t0 := th_ne a c κ ε
  have e0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have h3 : U none = ε * dv κ U / th a c κ ε := by
    have := congrFun h1 none
    rw [proj_mulVec, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, rv, mul_one] at this
    have := (mul_eq_zero.1 this).resolve_left (div_ne_zero t0 hz)
    rw [lv_dot] at this
    exact sub_eq_zero.1 this
  have h4 : -dv κ U = z * U none := by
    have := congrFun h2 none
    rwa [L_none] at this
  by_cases hs : dv κ U = 0
  · left
    have h5 : U none = 0 := by rw [h3, hs]; simp
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hU
    rcases i with _ | j
    · exact absurd h5 hi
    · have := congrFun h2 (some j)
      rw [L_some, h5, Pi.smul_apply, smul_eq_mul] at this
      have hi' : U (some j) ≠ 0 := hi
      have : (z + 1 / ε) * U (some j) = 0 := by rw [add_mul, ← this]; ring
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_right hi')
  · right
    rw [h3] at h4
    have h6 : th a c κ ε + z * ε = 0 := by
      field_simp at h4
      linear_combination -h4
    rw [th] at h6
    field_simp
    linear_combination h6

/-- All coefficients that occur are bounded by one number, uniformly in `ε` and the mode. -/
theorem uniform_W (a c : Fin m → ℝ) (K ε₀ γ : ℝ) (hγ : 0 < γ) : ∃ W : ℝ, 1 ≤ W ∧ (∀ j, |c j| ≤ W) ∧
    (∀ j, a j ^ 2 ≤ W) ∧ (m : ℝ) ≤ W ∧ ∀ (κ : Fin m → ℝ) (ε : ℝ), (∀ j, |κ j| ≤ K) → 0 < ε →
      ε ≤ ε₀ → γ ≤ ‖zeta a c κ ε‖ → (∀ j, |κ j| ≤ W) ∧ ε ≤ W ∧ ‖slow a c κ ε‖ ≤ W ∧
        ‖th a c κ ε / zeta a c κ ε‖ ≤ W := by
  obtain ⟨V, v1, v2, v3, -, v5⟩ := exists_W a c 0
  obtain ⟨X, hX⟩ : ∃ X, X = V + |K| + |ε₀| + 1 / γ := ⟨_, rfl⟩
  have g0 : 0 < 1 / γ := by positivity
  have k0 := abs_nonneg K
  have e0 := abs_nonneg ε₀
  have x1 : 1 ≤ X := by linarith
  have x0 : 0 < X := by linarith
  have p1 : X ≤ 4 * X ^ 5 := by
    have : X ^ 1 ≤ X ^ 5 := pow_le_pow_right₀ x1 (by norm_num)
    rw [pow_one] at this
    linarith
  refine ⟨4 * X ^ 5, by linarith, fun j => (v2 j).trans (by linarith),
    fun j => (v3 j).trans (by linarith), by linarith, fun κ ε hκ hε hε0 hz => ?_⟩
  have kX : ∀ j, |κ j| ≤ X := fun j => (hκ j).trans ((le_abs_self _).trans (by linarith))
  have eX : ε ≤ X := hε0.trans ((le_abs_self _).trans (by linarith))
  refine ⟨fun j => (kX j).trans p1, eX.trans p1, ?_, ?_⟩
  · have s1 : ‖s c κ‖ ≤ X ^ 3 := by
      rw [s_eq]
      calc _ ≤ ∑ _j : Fin m, X * X := by
            refine norm_sum_le_of_le _ fun j _ => ?_
            rw [norm_mul, norm_d, Complex.norm_real]
            exact mul_le_mul (kX j) ((v2 j).trans (by linarith)) (norm_nonneg _) x0.le
        _ = m * (X * X) := by simp
        _ ≤ X * (X * X) := by gcongr; linarith
        _ = _ := by ring
    have s2 : ‖r a κ‖ ≤ X ^ 4 := by
      rw [r]
      calc _ ≤ ∑ _j : Fin m, X * X ^ 2 := by
            refine norm_sum_le_of_le _ fun j _ => ?_
            have := norm_d κ j
            rw [d] at this
            rw [norm_mul, norm_pow, norm_pow, this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
            exact mul_le_mul ((v3 j).trans (by linarith))
              (pow_le_pow_left₀ (abs_nonneg _) (kX j) 2) (by positivity) x0.le
        _ = m * (X * X ^ 2) := by simp
        _ ≤ X * (X * X ^ 2) := by gcongr; linarith
        _ = _ := by ring
    rw [slow, norm_div, div_le_iff₀ (by linarith [one_add_zeta a c κ ε])]
    have e1 : ‖2 * (ε * r a κ - s c κ)‖ ≤ 2 * (X * X ^ 4 + X ^ 3) := by
      rw [norm_mul]
      have : ‖(ε : ℂ) * r a κ‖ ≤ X * X ^ 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
        exact mul_le_mul eX s2 (norm_nonneg _) x0.le
      have := norm_sub_le ((ε : ℂ) * r a κ) (s c κ)
      norm_num
      linarith
    have e2 : X ^ 3 ≤ X ^ 5 := pow_le_pow_right₀ x1 (by norm_num)
    have e3 := one_add_zeta a c κ ε
    calc _ ≤ 2 * (X * X ^ 4 + X ^ 3) := e1
      _ ≤ 4 * X ^ 5 * 1 := by nlinarith
      _ ≤ _ := by gcongr
  · have z0 : 0 < ‖zeta a c κ ε‖ := hγ.trans_le hz
    rw [norm_div, div_le_iff₀ z0]
    have e1 : ‖th a c κ ε‖ ≤ (1 + ‖zeta a c κ ε‖) / 2 := by
      rw [th_eq, norm_div]; norm_num
      have := norm_add_le 1 (zeta a c κ ε)
      rw [norm_one] at this; linarith
    have e2 : 1 ≤ X * ‖zeta a c κ ε‖ := by
      calc 1 = 1 / γ * γ := by field_simp
        _ ≤ X * ‖zeta a c κ ε‖ := by gcongr; linarith [v1]
    have e3 : X * ‖zeta a c κ ε‖ ≤ 4 * X ^ 5 * ‖zeta a c κ ε‖ := by gcongr
    have e4 : 1 * ‖zeta a c κ ε‖ ≤ X * ‖zeta a c κ ε‖ := by gcongr
    linarith

theorem norm_vec_le {x : Option (Fin m) → ℂ} {C : ℝ} (hC : 0 ≤ C) (h0 : ‖x none‖ ≤ C)
    (h1 : ∀ j, ‖x (some j)‖ ≤ C) : ‖x‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg hC).2 fun i => by
    rcases i with _ | j
    · exact h0
    · exact h1 j

theorem dv_bound {W : ℝ} (hW : 1 ≤ W) (hm : (m : ℝ) ≤ W) {κ : Fin m → ℝ} (hκ : ∀ j, |κ j| ≤ W)
    {x : Option (Fin m) → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ j, ‖x (some j)‖ ≤ C) :
    ‖dv κ x‖ ≤ W ^ 2 * C := by
  have : 0 ≤ W := by linarith
  calc _ ≤ ∑ _j : Fin m, W * C := by
        refine norm_sum_le_of_le _ fun j _ => ?_
        rw [norm_mul, norm_d]
        exact mul_le_mul (hκ j) (h j) (norm_nonneg _) this
    _ = m * (W * C) := by simp
    _ ≤ W * (W * C) := by gcongr
    _ = _ := by ring

theorem inv_th (a c κ : Fin m → ℝ) (ε : ℝ) (z : ℂ) : ‖z / th a c κ ε‖ ≤ 2 * ‖z‖ := by
  have := th_norm a c κ ε
  rw [norm_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg z]

theorem rv_bound {W ε : ℝ} {a c κ : Fin m → ℝ} (hW : 1 ≤ W) (hc : ∀ j, |c j| ≤ W)
    (ha : ∀ j, a j ^ 2 ≤ W) (hκ : ∀ j, |κ j| ≤ W) (hε : 0 < ε) (he : ε ≤ W) :
    ‖rv a c κ ε‖ ≤ 4 * W ^ 3 := by
  have w0 : 0 ≤ W := by linarith
  have w3 : W ≤ W ^ 3 := by
    have : W ^ 1 ≤ W ^ 3 := pow_le_pow_right₀ hW (by norm_num)
    rwa [pow_one] at this
  refine norm_vec_le (by positivity) ?_ fun j => ?_
  · rw [rv, norm_one]; linarith
  · rw [rv]
    refine (inv_th a c κ ε _).trans ?_
    have e1 : ‖(ε : ℂ) * (a j : ℂ) ^ 2 * d κ j‖ ≤ W * W * W := by
      rw [norm_mul, norm_mul, norm_d, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hε.le, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul (mul_le_mul he (ha j) (sq_nonneg _) w0) (hκ j) (abs_nonneg _) (by positivity)
    have e2 : ‖(c j : ℂ)‖ ≤ W := by rw [Complex.norm_real]; exact hc j
    have := norm_sub_le (c j : ℂ) ((ε : ℂ) * (a j : ℂ) ^ 2 * d κ j)
    calc _ ≤ 2 * (W + W * W * W) := by linarith
      _ ≤ 2 * (W ^ 3 + W * W * W) := by linarith
      _ = _ := by ring

theorem proj_bound {W ε : ℝ} {a c κ : Fin m → ℝ} (hW : 1 ≤ W) (hc : ∀ j, |c j| ≤ W)
    (ha : ∀ j, a j ^ 2 ≤ W) (hm : (m : ℝ) ≤ W) (hκ : ∀ j, |κ j| ≤ W) (hε : 0 < ε) (he : ε ≤ W)
    (hz : ‖th a c κ ε / zeta a c κ ε‖ ≤ W) : ‖proj a c κ ε‖ ≤ 12 * W ^ 7 := by
  have w0 : 0 ≤ W := by linarith
  refine norm_le_of_vec (by positivity) fun U => ?_
  rw [proj_mulVec, norm_smul, norm_mul]
  have h1 : ‖lv a c κ ε ⬝ᵥ U‖ ≤ 3 * W ^ 3 * ‖U‖ := by
    have e1 := dv_bound hW hm hκ (norm_nonneg U) (x := U) fun j => norm_le_pi_norm U _
    have e2 : ‖(ε : ℂ) * dv κ U‖ ≤ W * (W ^ 2 * ‖U‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact mul_le_mul he e1 (norm_nonneg _) w0
    have e3 := inv_th a c κ ε ((ε : ℂ) * dv κ U)
    have e4 := norm_le_pi_norm U none
    have e5 : 1 * ‖U‖ ≤ W ^ 3 * ‖U‖ := by gcongr; exact one_le_pow₀ hW
    rw [lv_dot]
    refine (norm_sub_le _ _).trans ?_
    calc _ ≤ ‖U‖ + 2 * (W * (W ^ 2 * ‖U‖)) := by linarith
      _ ≤ W ^ 3 * ‖U‖ + 2 * (W * (W ^ 2 * ‖U‖)) := by linarith
      _ = _ := by ring
  calc _ ≤ W * (3 * W ^ 3 * ‖U‖) * (4 * W ^ 3) := by
        gcongr
        exact rv_bound hW hc ha hκ hε he
    _ = _ := by ring

theorem splitting : Splitting := by
  refine ⟨?_, ?_⟩
  · intro m a c κ ε hε hz L Q l
    refine ⟨?_, proj_sq a c κ hε hz, L_proj a c κ hε, proj_L a c κ hε, quad a c κ hε,
      fun z U hU h1 h2 => fast_eig a c κ hε hz z U hU h1 h2⟩
    intro h
    have h1 := proj_rv a c κ hε hz
    rw [show proj a c κ ε = 0 from h, Matrix.zero_mulVec] at h1
    have := congrFun h1 none
    simp [rv] at this
  · intro m a c K ε₀ γ hγ
    obtain ⟨W, w1, w2, w3, w4, w5⟩ := uniform_W a c K ε₀ γ hγ
    refine ⟨12 * W ^ 7, fun κ ε hκ hε he hz => ?_⟩
    obtain ⟨u1, u2, u3, u4⟩ := w5 κ ε hκ hε he hz
    refine ⟨u3.trans ?_, fun U => ?_⟩
    · have : W ^ 1 ≤ W ^ 7 := pow_le_pow_right₀ w1 (by norm_num)
      have : 0 ≤ W ^ 7 := by positivity
      linarith
    · refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
      gcongr
      exact proj_bound w1 w2 w3 w4 u1 hε u2 u4

end spectral

section defect

variable {m : ℕ}

/-- The residual direction `B r`. -/
noncomputable def gv (a c κ : Fin m → ℝ) (ε : ℝ) : Option (Fin m) → ℂ
  | none => 0
  | some j => (c j * slow a c κ ε + (a j : ℂ) ^ 2 * d κ j) / th a c κ ε

theorem B_rv (a c κ : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) :
    B c ε *ᵥ rv a c κ ε = gv a c κ ε := by
  have h1 := th_ne a c κ ε
  have h2 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  funext i
  rcases i with _ | j
  · rw [B_none]; rfl
  · rw [B_some]
    simp only [rv, gv]
    field_simp
    simp only [th]
    ring

theorem pow_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℂ} {v : ι → ℂ} {l : ℂ}
    (h : L *ᵥ v = l • v) (n : ℕ) : L ^ n *ᵥ v = l ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

theorem T4_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℂ} {v : ι → ℂ} {l : ℂ}
    (h : L *ᵥ v = l • v) (t : ℂ) :
    T4 (t • L) *ᵥ v = (∑ k ∈ range 5, (t * l) ^ k / k.factorial) • v := by
  have h' : (t • L) *ᵥ v = (t * l) • v := by rw [Matrix.smul_mulVec, h, smul_smul]
  rw [T4_eq, Matrix.sum_mulVec, sum_smul]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mulVec, pow_mulVec h', smul_smul]
  congr 1; ring

theorem exp_proj (a c κ : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) (hz : zeta a c κ ε ≠ 0) (t : ℂ) :
    NormedSpace.exp (t • (A a κ + B c ε)) * proj a c κ ε =
      Complex.exp (t * slow a c κ ε) • proj a c κ ε := by
  have a1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • (A a κ + B c ε))).mul_right
    (proj a c κ ε)
  have a2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t * slow a c κ ε)).smul_const
    (proj a c κ ε)
  rw [Complex.exp_eq_exp_ℂ]
  have h2 : (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (t • (A a κ + B c ε)) ^ n * proj a c κ ε) =
      fun n : ℕ => (((n.factorial : ℂ)⁻¹) • (t * slow a c κ ε) ^ n) • proj a c κ ε := by
    funext n
    refine vec_ext fun U => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, proj_mulVec,
      Matrix.mulVec_smul, pow_mulVec (l := t * slow a c κ ε)
        (by rw [Matrix.smul_mulVec, L_rv a c κ hε, smul_smul]), smul_eq_mul, smul_smul, smul_smul,
      smul_smul]
    congr 1; ring
  rw [h2] at a1
  exact a1.unique a2

theorem sandwich (a c κ : Fin m → ℝ) (ε : ℝ) (S : Matrix (Option (Fin m)) (Option (Fin m)) ℂ) :
    proj a c κ ε * S * proj a c κ ε =
      (th a c κ ε / zeta a c κ ε * (lv a c κ ε ⬝ᵥ (S *ᵥ rv a c κ ε))) • proj a c κ ε := by
  refine vec_ext fun U => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, proj_mulVec a c κ ε U,
    Matrix.mulVec_smul, Matrix.mulVec_smul, proj_mulVec, smul_comm]

theorem stage_defect (a c κ : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) {h : ℝ} (h0 : 0 < h) :
    Mq (h / 2) (h ^ 2 / 8) a c κ ε *ᵥ
      ((stage h (A a κ) (B c ε) - T2 ((h : ℂ) • (A a κ + B c ε))) *ᵥ rv a c κ ε) =
      (-((h : ℂ) ^ 4 / 64) * slow a c κ ε ^ 3) • gv a c κ ε := by
  have hu : IsUnit (Ms h (A a κ) (B c ε)) := by
    rw [Ms_eq]; exact Mq_unit a c κ hε (by positivity) (by positivity)
  rw [← Ms_eq, Matrix.mulVec_mulVec, Ms_stage hu, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    pow_mulVec (L_rv a c κ hε), Matrix.mulVec_smul, B_rv a c κ hε, smul_smul]

theorem step_defect (a c κ : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) {h : ℝ} (h0 : 0 < h) :
    Mq h (h ^ 2 / 6) a c κ ε *ᵥ
      ((step h (A a κ) (B c ε) - T4 ((h : ℂ) • (A a κ + B c ε))) *ᵥ rv a c κ ε) =
      ((h : ℂ) ^ 2 / 3) • (A a κ *ᵥ ((A a κ + B c ε) *ᵥ
        ((stage h (A a κ) (B c ε) - T2 ((h : ℂ) • (A a κ + B c ε))) *ᵥ rv a c κ ε)) -
        B c ε *ᵥ ((A a κ + B c ε) *ᵥ
        ((stage h (A a κ) (B c ε) - T2 ((h : ℂ) • (A a κ + B c ε))) *ᵥ rv a c κ ε))) -
      (-((h : ℂ) ^ 5 / 72) * slow a c κ ε ^ 4 + (h : ℂ) ^ 6 / 144 * slow a c κ ε ^ 5) •
        gv a c κ ε := by
  have hu : IsUnit (Mp h (A a κ) (B c ε)) := by
    rw [Mp_eq]; exact Mq_unit a c κ hε (by positivity) (by positivity)
  rw [← Mp_eq, Matrix.mulVec_mulVec, Mp_step_sub hu, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    pow_mulVec (L_rv a c κ hε), pow_mulVec (L_rv a c κ hε), Matrix.mulVec_smul, Matrix.mulVec_smul,
    B_rv a c κ hε, ← Matrix.sub_mulVec]
  module

theorem gv_bound {W ε : ℝ} {a c κ : Fin m → ℝ} (hW : 1 ≤ W) (hc : ∀ j, |c j| ≤ W)
    (ha : ∀ j, a j ^ 2 ≤ W) (hκ : ∀ j, |κ j| ≤ W) (hl : ‖slow a c κ ε‖ ≤ W) (j : Fin m) :
    ‖gv a c κ ε (some j)‖ ≤ 4 * W ^ 2 := by
  have w0 : 0 ≤ W := by linarith
  rw [gv]
  refine (inv_th a c κ ε _).trans ?_
  have e1 : ‖(c j : ℂ) * slow a c κ ε‖ ≤ W * W := by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hc j) hl (norm_nonneg _) w0
  have e2 : ‖(a j : ℂ) ^ 2 * d κ j‖ ≤ W * W := by
    rw [norm_mul, norm_d, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul (ha j) (hκ j) (abs_nonneg _) w0
  have := norm_add_le ((c j : ℂ) * slow a c κ ε) ((a j : ℂ) ^ 2 * d κ j)
  nlinarith

/-- The slow component of the local defect is of fifth order, uniformly in `ε`. -/
theorem slow_defect {W ε h : ℝ} {a c κ : Fin m → ℝ} (hW : 1 ≤ W) (hc : ∀ j, |c j| ≤ W)
    (ha : ∀ j, a j ^ 2 ≤ W) (hm : (m : ℝ) ≤ W) (hκ : ∀ j, |κ j| ≤ W) (hε : 0 < ε) (he : ε ≤ W)
    (hl : ‖slow a c κ ε‖ ≤ W) (h0 : 0 < h) (hh : h ≤ W) :
    ‖lv a c κ ε ⬝ᵥ ((step h (A a κ) (B c ε) - T4 ((h : ℂ) • (A a κ + B c ε))) *ᵥ rv a c κ ε)‖ ≤
      200 * W ^ 20 * h ^ 5 := by
  have w0 : 0 < W := by linarith
  have wp : ∀ {i j : ℕ}, i ≤ j → W ^ i ≤ W ^ j := fun hij => pow_le_pow_right₀ hW hij
  have nh : ‖(h : ℂ)‖ = h := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
  have hg := gv_bound (ε := ε) hW hc ha hκ hl
  have hE := stage_defect a c κ hε h0
  have hD := step_defect a c κ hε h0
  generalize (stage h (A a κ) (B c ε) - T2 ((h : ℂ) • (A a κ + B c ε))) *ᵥ rv a c κ ε = e at hE hD
  generalize (step h (A a κ) (B c ε) - T4 ((h : ℂ) • (A a κ + B c ε))) *ᵥ rv a c κ ε = δ at hD ⊢
  /- the stage -/
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / (1 + h / 2 / ε + h ^ 2 / 8 / ε ^ 2) := ⟨_, rfl⟩
  have k0 : 0 < 1 + h / 2 / ε + h ^ 2 / 8 / ε ^ 2 := by positivity
  have u0 : 0 < u := by rw [hu]; positivity
  have uk : u * (1 + h / 2 / ε + h ^ 2 / 8 / ε ^ 2) = 1 := by rw [hu]; field_simp
  have p1 : 0 < u * (h / 2 / ε) := by positivity
  have p2 : 0 < u * (h ^ 2 / 8 / ε ^ 2) := by positivity
  have u1 : u ≤ 1 := by linarith
  have u2 : h * u / ε ≤ 2 := by
    have : h * u / ε = 2 * (u * (h / 2 / ε)) := by ring
    linarith
  have u3 : h ^ 2 * u / ε ^ 2 ≤ 8 := by
    have : h ^ 2 * u / ε ^ 2 = 8 * (u * (h ^ 2 / 8 / ε ^ 2)) := by ring
    linarith
  have hH1 : h ^ 2 / 8 / ε ≤ W * (1 + h / 2 / ε + h ^ 2 / 8 / ε ^ 2) := by
    calc h ^ 2 / 8 / ε = h * (h / 2 / ε) / 4 := by ring
      _ ≤ W * (h / 2 / ε) := by
          have : h * (h / 2 / ε) ≤ W * (h / 2 / ε) := by gcongr
          have : 0 < h * (h / 2 / ε) := by positivity
          linarith
      _ ≤ _ := by
          have : 0 < h ^ 2 / 8 / ε ^ 2 := by positivity
          gcongr; linarith
  have hGe : ∀ j, ‖((-((h : ℂ) ^ 4 / 64) * slow a c κ ε ^ 3) • gv a c κ ε) (some j)‖ ≤
      h ^ 4 * W ^ 5 := by
    intro j
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_neg, norm_div, norm_pow, norm_pow, nh]
    norm_num
    calc _ ≤ h ^ 4 / 64 * W ^ 3 * (4 * W ^ 2) := by gcongr; exact hg j
      _ = h ^ 4 * W ^ 5 / 16 := by ring
      _ ≤ _ := by have : 0 < h ^ 4 * W ^ 5 := by positivity
                  linarith
  obtain ⟨b1, b2⟩ := solve_bound (γ₀ := 0) hε (by positivity) (by positivity) hW hc ha hκ hm hH1 hE
    (by simp [gv]) hGe (by positivity)
  have e0 : e none = 0 := by
    have := congrFun hE none
    rw [Mq_none] at this
    simpa [gv] using this
  have b1' : ‖dv κ e‖ ≤ W ^ 7 * h ^ 4 * u := by
    refine b1.trans (le_of_eq ?_); rw [hu]; ring
  have b2' : ∀ j, ‖e (some j)‖ ≤ 2 * W ^ 9 * h ^ 4 * u := fun j => by
    refine (b2 j).trans (le_of_eq ?_); rw [hu]; ring
  /- the right-hand side of the second solve -/
  obtain ⟨G, hG⟩ : ∃ G, G = ((h : ℂ) ^ 2 / 3) • (A a κ *ᵥ ((A a κ + B c ε) *ᵥ e) -
      B c ε *ᵥ ((A a κ + B c ε) *ᵥ e)) -
      (-((h : ℂ) ^ 5 / 72) * slow a c κ ε ^ 4 + (h : ℂ) ^ 6 / 144 * slow a c κ ε ^ 5) •
        gv a c κ ε := ⟨_, rfl⟩
  rw [← hG] at hD
  have hLe : ∀ j, ((A a κ + B c ε) *ᵥ e) (some j) = -e (some j) / ε := by
    intro j; rw [L_some, e0]; ring
  have hdL : dv κ ((A a κ + B c ε) *ᵥ e) = -dv κ e / ε := by
    rw [dv, dv, neg_div, sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hLe]; ring
  have G0 : G none = (h : ℂ) ^ 2 / 3 * (dv κ e / ε) := by
    rw [hG, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, A_none, B_none, hdL, Pi.smul_apply]
    simp only [gv, smul_eq_mul]; ring
  have Gj : ∀ j, G (some j) = (h : ℂ) ^ 2 / 3 * (((a j : ℂ) ^ 2 * d κ j) * dv κ e +
      c j * dv κ e / ε - e (some j) / (ε : ℂ) ^ 2) -
      (-((h : ℂ) ^ 5 / 72) * slow a c κ ε ^ 4 + (h : ℂ) ^ 6 / 144 * slow a c κ ε ^ 5) *
        gv a c κ ε (some j) := by
    intro j
    rw [hG, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, A_some, B_some, hLe, L_none, Pi.smul_apply]
    simp only [smul_eq_mul]; ring
  have nε : ‖(ε : ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_of_nonneg hε.le]
  have n3 : ‖(h : ℂ) ^ 2 / 3‖ = h ^ 2 / 3 := by rw [norm_div, norm_pow, nh]; norm_num
  have G0b : ‖G none‖ ≤ W ^ 7 * h ^ 5 := by
    rw [G0, norm_mul, n3, norm_div, nε]
    calc _ ≤ h ^ 2 / 3 * (W ^ 7 * h ^ 4 * u / ε) := by gcongr
      _ = W ^ 7 * h ^ 5 / 3 * (h * u / ε) := by ring
      _ ≤ W ^ 7 * h ^ 5 / 3 * 2 := by gcongr
      _ ≤ _ := by have : 0 < W ^ 7 * h ^ 5 := by positivity
                  linarith
  have Gjb : ∀ j, ‖G (some j)‖ ≤ 20 * W ^ 11 * h ^ 5 / ε := by
    intro j
    rw [le_div_iff₀ hε, Gj]
    have t1 : ‖((a j : ℂ) ^ 2 * d κ j) * dv κ e‖ ≤ W * W * (W ^ 7 * h ^ 4 * 1) := by
      rw [norm_mul, norm_mul, norm_d, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine mul_le_mul (mul_le_mul (ha j) (hκ j) (abs_nonneg _) w0.le) (b1'.trans ?_)
        (norm_nonneg _) (by positivity)
      gcongr
    have t2 : ‖(c j : ℂ) * dv κ e / ε‖ ≤ W * (W ^ 7 * h ^ 4 * u) / ε := by
      rw [norm_div, norm_mul, nε, Complex.norm_real]
      gcongr
      exact hc j
    have t3 : ‖e (some j) / (ε : ℂ) ^ 2‖ ≤ 2 * W ^ 9 * h ^ 4 * u / ε ^ 2 := by
      rw [norm_div, norm_pow, nε]
      gcongr
      exact b2' j
    have t4 : ‖(-((h : ℂ) ^ 5 / 72) * slow a c κ ε ^ 4 + (h : ℂ) ^ 6 / 144 * slow a c κ ε ^ 5) *
        gv a c κ ε (some j)‖ ≤ (h ^ 5 / 72 * W ^ 4 + h ^ 6 / 144 * W ^ 5) * (4 * W ^ 2) := by
      rw [norm_mul]
      refine mul_le_mul ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (hg j) (norm_nonneg _)
        (by positivity)
      · rw [norm_mul, norm_neg, norm_div, norm_pow, norm_pow, nh]
        norm_num
        gcongr
      · rw [norm_mul, norm_div, norm_pow, norm_pow, nh]
        norm_num
        gcongr
    have t5 : ‖(h : ℂ) ^ 2 / 3 * (((a j : ℂ) ^ 2 * d κ j) * dv κ e +
      c j * dv κ e / ε - e (some j) / (ε : ℂ) ^ 2) -
      (-((h : ℂ) ^ 5 / 72) * slow a c κ ε ^ 4 + (h : ℂ) ^ 6 / 144 * slow a c κ ε ^ 5) *
        gv a c κ ε (some j)‖ ≤ h ^ 2 / 3 * (W * W * (W ^ 7 * h ^ 4 * 1) +
          W * (W ^ 7 * h ^ 4 * u) / ε + 2 * W ^ 9 * h ^ 4 * u / ε ^ 2) +
          (h ^ 5 / 72 * W ^ 4 + h ^ 6 / 144 * W ^ 5) * (4 * W ^ 2) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ t4)
      rw [norm_mul, n3]
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)
    have ph : 0 < h ^ 5 := by positivity
    calc _ ≤ (h ^ 2 / 3 * (W * W * (W ^ 7 * h ^ 4 * 1) +
          W * (W ^ 7 * h ^ 4 * u) / ε + 2 * W ^ 9 * h ^ 4 * u / ε ^ 2) +
          (h ^ 5 / 72 * W ^ 4 + h ^ 6 / 144 * W ^ 5) * (4 * W ^ 2)) * ε := by gcongr
      _ = h ^ 5 * (W ^ 9 * h * ε / 3 + W ^ 8 * h * u / 3 + 2 * W ^ 9 / 3 * (h * u / ε) +
          W ^ 6 * ε / 18 + W ^ 7 * h * ε / 36) := by field_simp; ring
      _ ≤ h ^ 5 * (W ^ 9 * W * W / 3 + W ^ 8 * W * 1 / 3 + 2 * W ^ 9 / 3 * 2 +
          W ^ 6 * W / 18 + W ^ 7 * W * W / 36) := by gcongr
      _ = h ^ 5 * (W ^ 11 / 3 + W ^ 9 / 3 + 4 * W ^ 9 / 3 + W ^ 7 / 18 + W ^ 9 / 36) := by ring
      _ ≤ h ^ 5 * (20 * W ^ 11) := by
          gcongr
          have := wp (show 9 ≤ 11 by norm_num)
          have := wp (show 7 ≤ 11 by norm_num)
          have : 0 < W ^ 11 := by positivity
          linarith
      _ = _ := by ring
  have hH2 : h ^ 2 / 6 / ε ≤ W * (1 + h / ε + h ^ 2 / 6 / ε ^ 2) := by
    calc h ^ 2 / 6 / ε = h * (h / ε) / 6 := by ring
      _ ≤ W * (h / ε) := by
          have : h * (h / ε) ≤ W * (h / ε) := by gcongr
          have : 0 < h * (h / ε) := by positivity
          linarith
      _ ≤ _ := by
          have : 0 < h ^ 2 / 6 / ε ^ 2 := by positivity
          gcongr; linarith
  obtain ⟨d1, -⟩ := solve_bound hε h0 (by positivity) hW hc ha hκ hm hH2 hD G0b Gjb (by positivity)
  have δ0 : δ none = G none := by rw [← hD, Mq_none]
  have hk1 : 1 ≤ 1 + h / ε + h ^ 2 / 6 / ε ^ 2 := by
    have : 0 < h / ε := by positivity
    have : 0 < h ^ 2 / 6 / ε ^ 2 := by positivity
    linarith
  have d2 : ‖(ε : ℂ) * dv κ δ‖ ≤ 22 * W ^ 13 * h ^ 5 := by
    rw [norm_mul, nε]
    calc _ ≤ ε * (W ^ 2 * (20 * W ^ 11 * h ^ 5 / ε + 2 * W ^ 3 * (W ^ 7 * h ^ 5))) := by
          refine mul_le_mul_of_nonneg_left (d1.trans ?_) hε.le
          have : 20 * W ^ 11 * h ^ 5 / ε / (1 + h / ε + h ^ 2 / 6 / ε ^ 2) ≤
              20 * W ^ 11 * h ^ 5 / ε := div_le_self (by positivity) hk1
          gcongr
      _ = W ^ 13 * 20 * h ^ 5 + 2 * W ^ 12 * h ^ 5 * ε := by field_simp
      _ ≤ W ^ 13 * 20 * h ^ 5 + 2 * W ^ 12 * h ^ 5 * W := by gcongr
      _ = _ := by ring
  rw [lv_dot]
  refine (norm_sub_le _ _).trans ?_
  have d3 := (inv_th a c κ ε ((ε : ℂ) * dv κ δ))
  rw [δ0]
  have ph : 0 < h ^ 5 := by positivity
  have q1 : W ^ 7 * h ^ 5 ≤ W ^ 20 * h ^ 5 := by
    exact mul_le_mul_of_nonneg_right (wp (by norm_num)) ph.le
  have q2 : W ^ 13 * h ^ 5 ≤ W ^ 20 * h ^ 5 := by
    exact mul_le_mul_of_nonneg_right (wp (by norm_num)) ph.le
  have q3 : 0 < W ^ 20 * h ^ 5 := by positivity
  linarith

/-- Corollary 5.5 as an estimate for matrices. -/
theorem uniform_defect (a c : Fin m → ℝ) (K ε₀ γ h₀ : ℝ) (hγ : 0 < γ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (κ : Fin m → ℝ) (ε h : ℝ), (∀ j, |κ j| ≤ K) → 0 < ε → ε ≤ ε₀ → γ ≤ ‖zeta a c κ ε‖ → 0 < h →
      h ≤ h₀ → ‖proj a c κ ε * step h (A a κ) (B c ε) * proj a c κ ε -
        exact a c κ ε h * proj a c κ ε‖ ≤ C * h ^ 5 := by
  obtain ⟨V, v1, v2, v3, v4, v5⟩ := uniform_W a c K ε₀ γ hγ
  obtain ⟨W, hWd⟩ : ∃ W, W = V + |h₀| := ⟨_, rfl⟩
  have a0 := abs_nonneg h₀
  have hW : 1 ≤ W := by linarith
  have w0 : 0 < W := by linarith
  have vw : V ≤ W := by linarith
  refine ⟨(W * (200 * W ^ 20) + W ^ 5 * Real.exp (W * W)) * (12 * W ^ 7), by positivity,
    fun κ ε h hκ hε he hz h0 hh => ?_⟩
  obtain ⟨u1, u2, u3, u4⟩ := v5 κ ε hκ hε he hz
  have hz0 : zeta a c κ ε ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  have hhW : h ≤ W := hh.trans ((le_abs_self _).trans (by linarith))
  have hc : ∀ j, |c j| ≤ W := fun j => (v2 j).trans vw
  have ha : ∀ j, a j ^ 2 ≤ W := fun j => (v3 j).trans vw
  have hκ' : ∀ j, |κ j| ≤ W := fun j => (u1 j).trans vw
  have hP := proj_bound hW hc ha (v4.trans vw) hκ' hε (u2.trans vw) (u4.trans vw)
  have hs := slow_defect hW hc ha (v4.trans vw) hκ' hε (u2.trans vw) (u3.trans vw) h0 hhW
  have t0 := th_ne a c κ ε
  rw [exact, exp_proj a c κ hε hz0, sandwich, ← sub_smul, norm_smul]
  have key : th a c κ ε / zeta a c κ ε * (lv a c κ ε ⬝ᵥ (step h (A a κ) (B c ε) *ᵥ rv a c κ ε)) -
      Complex.exp (h * slow a c κ ε) = th a c κ ε / zeta a c κ ε * (lv a c κ ε ⬝ᵥ
        ((step h (A a κ) (B c ε) - T4 ((h : ℂ) • (A a κ + B c ε))) *ᵥ rv a c κ ε)) -
      (Complex.exp (h * slow a c κ ε) -
        ∑ k ∈ range 5, (h * slow a c κ ε) ^ k / k.factorial) := by
    rw [Matrix.sub_mulVec, T4_mulVec (L_rv a c κ hε), dotProduct_sub, dotProduct_smul,
      lv_rv a c κ hε, smul_eq_mul]
    field_simp
    ring
  have hexp : ‖Complex.exp (h * slow a c κ ε) -
      ∑ k ∈ range 5, (h * slow a c κ ε) ^ k / k.factorial‖ ≤ W ^ 5 * Real.exp (W * W) * h ^ 5 := by
    refine (Complex.norm_exp_sub_sum_le_norm_mul_exp _ 5).trans ?_
    have e1 : ‖(h : ℂ) * slow a c κ ε‖ ≤ h * W := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
      exact mul_le_mul_of_nonneg_left (u3.trans vw) h0.le
    have e2 : h * W ≤ W * W := by gcongr
    calc _ ≤ (h * W) ^ 5 * Real.exp (W * W) := by gcongr; exact e1.trans e2
      _ = _ := by ring
  rw [key]
  calc _ ≤ (W * (200 * W ^ 20 * h ^ 5) + W ^ 5 * Real.exp (W * W) * h ^ 5) * (12 * W ^ 7) := by
        refine mul_le_mul ((norm_sub_le _ _).trans (add_le_add ?_ hexp)) hP (norm_nonneg _)
          (by positivity)
        rw [norm_mul]
        exact mul_le_mul (u4.trans vw) hs (norm_nonneg _) w0.le
    _ = _ := by ring

theorem global_error (a c : Fin m → ℝ) (K ε₀ γ T : ℝ) (hγ : 0 < γ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (κ : Fin m → ℝ) (ε h : ℝ) (n : ℕ), (∀ j, |κ j| ≤ K) → 0 < ε → ε ≤ ε₀ →
      γ ≤ ‖zeta a c κ ε‖ → 0 < h → n * h ≤ T →
      ∀ U, ‖sfrc a c κ ε h ^ n *ᵥ U - exact a c κ ε (n * h) *ᵥ U‖ ≤ C * h ^ 4 * ‖U‖ := by
  obtain ⟨D, D0, hD⟩ := uniform_defect a c K ε₀ γ T hγ
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := uniform_W a c K ε₀ γ hγ
  obtain ⟨C, hC⟩ := mechanism (12 * W ^ 7) W D T T
  refine ⟨|C|, abs_nonneg _, fun κ ε h n hκ hε he hz h0 hT U => ?_⟩
  obtain ⟨u1, u2, u3, u4⟩ := w5 κ ε hκ hε he hz
  have hz0 : zeta a c κ ε ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [exact]; positivity
  · have hhT : h ≤ T := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    refine (hC _ (A a κ) (B c ε) (proj a c κ ε) (proj_sq a c κ hε hz0) (proj_comm a c κ hε)
      (fun U => ?_) (fun U => ?_) (fun t V t0 ht => ?_) h n U h0 hhT hT).trans ?_
    · refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
      gcongr
      exact proj_bound w1 w2 w3 w4 u1 hε u2 u4
    · rw [Matrix.mulVec_mulVec, L_proj a c κ hε, Matrix.smul_mulVec, norm_smul]
      gcongr
    · rw [← Matrix.sub_mulVec]
      refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
      gcongr
      exact hD κ ε t hκ hε he hz t0 ht
    · gcongr
      exact le_abs_self _

theorem grid_error (a c : Fin m → ℝ) (grid : Finset (Fin m → ℝ)) (ε₀ γ T : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, ∀ (ε h : ℝ) (n : ℕ), 0 < ε → ε ≤ ε₀ → (∀ κ ∈ grid, γ ≤ ‖zeta a c κ ε‖) → 0 < h →
      n * h ≤ T → ∀ U : (Fin m → ℝ) → Option (Fin m) → ℂ,
        √(∑ κ ∈ grid, ∑ i, ‖(sfrc a c κ ε h ^ n *ᵥ U κ - exact a c κ ε (n * h) *ᵥ U κ) i‖ ^ 2) ≤
          C * h ^ 4 * √(∑ κ ∈ grid, ∑ i, ‖U κ i‖ ^ 2) := by
  obtain ⟨C, C0, hC⟩ := global_error a c (∑ κ ∈ grid, ∑ j, |κ j|) ε₀ γ T hγ
  refine ⟨√(m + 1) * C, fun ε h n hε he hz h0 hT U => ?_⟩
  have hb : ∀ κ ∈ grid, ∀ j, |κ j| ≤ ∑ κ ∈ grid, ∑ j, |κ j| := by
    intro κ hκ j
    refine (single_le_sum (f := fun j => |κ j|) (fun i _ => abs_nonneg _) (mem_univ j)).trans ?_
    exact single_le_sum (f := fun κ : Fin m → ℝ => ∑ j, |κ j|)
      (fun i _ => sum_nonneg fun _ _ => abs_nonneg _) hκ
  have hr : √(m + 1) * C * h ^ 4 * √(∑ κ ∈ grid, ∑ i, ‖U κ i‖ ^ 2) =
      √((m + 1) * (C * h ^ 4) ^ 2 * ∑ κ ∈ grid, ∑ i, ‖U κ i‖ ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  rw [hr]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_sum]
  refine sum_le_sum fun κ hκ => ?_
  have h1 := hC κ ε h n (hb κ hκ) hε he (hz κ hκ) h0 hT (U κ)
  have h2 : ‖U κ‖ ^ 2 ≤ ∑ i, ‖U κ i‖ ^ 2 := by
    have : ‖U κ‖ ≤ √(∑ i, ‖U κ i‖ ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
      refine Real.le_sqrt_of_sq_le ?_
      exact single_le_sum (f := fun i => ‖U κ i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    calc _ ≤ √(∑ i, ‖U κ i‖ ^ 2) ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  calc _ ≤ ∑ _i : Option (Fin m), (C * h ^ 4 * ‖U κ‖) ^ 2 := by
        refine sum_le_sum fun i _ => ?_
        gcongr
        exact (norm_le_pi_norm _ i).trans h1
    _ = (m + 1) * (C * h ^ 4) ^ 2 * ‖U κ‖ ^ 2 := by simp; ring
    _ ≤ _ := by gcongr

theorem uniform : Uniform := by
  refine ⟨fun m a c K ε₀ γ h₀ hγ => ?_, fun m a c K ε₀ γ T hγ => ?_,
    fun m a c grid ε₀ γ T hγ => grid_error a c grid ε₀ γ T hγ⟩
  · obtain ⟨C, -, hC⟩ := uniform_defect a c K ε₀ γ h₀ hγ
    refine ⟨C, fun κ ε h hκ hε he hz h0 hh U => ?_⟩
    rw [← Matrix.sub_mulVec]
    refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
    gcongr
    exact hC κ ε h hκ hε he hz h0 hh
  · obtain ⟨C, -, hC⟩ := global_error a c K ε₀ γ T hγ
    exact ⟨C, hC⟩

end defect

section fails

theorem exp_eig {ι : Type} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℂ} {v : ι → ℂ} {l : ℂ}
    (h : L *ᵥ v = l • v) (t : ℂ) :
    NormedSpace.exp (t • L) *ᵥ v = Complex.exp (t * l) • v := by
  have h' : (t • L) *ᵥ v = (t * l) • v := by rw [Matrix.smul_mulVec, h, smul_smul]
  have a1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • L)).map
    (Matrix.mulVec.addMonoidHomLeft v) (by
      show Continuous fun M : Matrix ι ι ℂ => M *ᵥ v
      exact continuous_id.matrix_mulVec continuous_const)
  have a2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t * l)).smul_const v
  rw [Complex.exp_eq_exp_ℂ]
  have h2 : (Matrix.mulVec.addMonoidHomLeft v ∘
      fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (t • L) ^ n) =
      fun n : ℕ => (((n.factorial : ℂ)⁻¹) • (t * l) ^ n) • v := by
    funext n
    show (((n.factorial : ℂ)⁻¹) • (t • L) ^ n) *ᵥ v = _
    rw [Matrix.smul_mulVec, pow_mulVec h', smul_smul, smul_eq_mul]
  rw [h2] at a1
  exact a1.unique a2

theorem Ms_mul_stage {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℂ} {A B : Matrix ι ι ℂ}
    (hM : IsUnit (Ms h A B)) :
    Ms h A B * stage h A B = 1 + (h / 2) • A + (h ^ 2 / 8) • (A * (A + B)) := by
  rw [stage]
  exact Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).1 hM)

abbrev o1 : Fin 1 → ℝ := fun _ => 1
abbrev z1 : Fin 1 → ℝ := fun _ => 0

/-- The data of the example: no conserved quantity, unit flux. -/
def U1 : Option (Fin 1) → ℂ
  | none => 0
  | some _ => 1

theorem d_one (j : Fin 1) : d o1 j = Complex.I := by simp [d, o1]

theorem dv_one (x : Option (Fin 1) → ℂ) : dv o1 x = Complex.I * x (some 0) := by
  simp [dv, d_one]

theorem s_one : s z1 o1 = 0 := by simp [s, z1]

theorem r_one : r o1 o1 = -1 := by simp [r, o1]

theorem zeta_one {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1 / 4) : 1 / 2 ≤ ‖zeta o1 z1 o1 ε‖ := by
  have h1 := zeta_sq o1 z1 o1 ε
  rw [s_one, r_one] at h1
  have h2 : ‖zeta o1 z1 o1 ε‖ ^ 2 = 1 - 4 * ε ^ 2 := by
    rw [← norm_pow, h1, show (1 - 4 * ε * 0 + 4 * ε ^ 2 * -1 : ℂ) = ((1 - 4 * ε ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
  by_contra h
  push Not at h
  nlinarith [norm_nonneg (zeta o1 z1 o1 ε)]

/-- The exact propagator of the example stays bounded as `ε → 0`. -/
theorem exact_bounded {h : ℝ} (h0 : 0 < h) : ∃ H : ℝ, 0 ≤ H ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
    ∀ U : Option (Fin 1) → ℂ, ‖U‖ ≤ 1 → ‖exact o1 z1 o1 ε h *ᵥ U‖ ≤ H := by
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := uniform_W o1 z1 1 (1 / 4) (1 / 2) (by norm_num)
  refine ⟨Real.exp (h * W) * (12 * W ^ 7) + (1 + 12 * W ^ 7), by positivity, ?_⟩
  intro ε hε he U hU
  have hz := zeta_one hε he
  obtain ⟨u1, u2, u3, u4⟩ := w5 o1 ε (fun j => by simp) hε he hz
  have hz0 : zeta o1 z1 o1 ε ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  have t0 := th_ne o1 z1 o1 ε
  have e0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hP := proj_bound w1 w2 w3 w4 u1 hε u2 u4
  have hQU : ‖proj o1 z1 o1 ε *ᵥ U‖ ≤ 12 * W ^ 7 := by
    refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
    calc _ ≤ 12 * W ^ 7 * 1 := by gcongr
      _ = _ := mul_one _
  obtain ⟨x, hx⟩ : ∃ x, x = U - proj o1 z1 o1 ε *ᵥ U := ⟨_, rfl⟩
  have hq := quad o1 z1 o1 hε
  rw [s_one, r_one] at hq
  have hth : slow o1 z1 o1 ε * th o1 z1 o1 ε = -ε := by
    rw [th]; linear_combination hq
  have hlx : lv o1 z1 o1 ε ⬝ᵥ x = 0 := by
    have : proj o1 z1 o1 ε *ᵥ x = 0 := by
      rw [hx, Matrix.mulVec_sub, Matrix.mulVec_mulVec, proj_sq _ _ _ hε hz0, sub_self]
    have := congrFun this none
    rw [proj_mulVec, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, rv, mul_one] at this
    exact (mul_eq_zero.1 this).resolve_left (div_ne_zero t0 hz0)
  rw [lv_dot, dv_one, sub_eq_zero] at hlx
  have hLx : (A o1 o1 + B z1 ε) *ᵥ x = (-(1 / (ε : ℂ)) - slow o1 z1 o1 ε) • x := by
    funext i
    rcases i with _ | j
    · rw [L_none, dv_one, Pi.smul_apply, smul_eq_mul, hlx]
      have : (-(1 / (ε : ℂ)) - slow o1 z1 o1 ε) * ε = -th o1 z1 o1 ε := by
        rw [th]; field_simp; ring
      calc _ = -th o1 z1 o1 ε * (Complex.I * x (some 0)) / th o1 z1 o1 ε := by field_simp
        _ = _ := by rw [← this]; ring
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [L_some, Pi.smul_apply, smul_eq_mul, hlx, d_one]
      have h3 : slow o1 z1 o1 ε = -ε / th o1 z1 o1 ε := by rw [eq_div_iff t0, hth]
      rw [h3]
      simp only [o1, z1]
      push_cast
      have := Complex.I_sq
      field_simp
      linear_combination (-(ε : ℂ) ^ 2 * x (some 0)) * this
  have hx1 : ‖x‖ ≤ 1 + 12 * W ^ 7 := by
    rw [hx]; exact (norm_sub_le _ _).trans (add_le_add hU hQU)
  have hsplit : exact o1 z1 o1 ε h *ᵥ U =
      Complex.exp (h * slow o1 z1 o1 ε) • (proj o1 z1 o1 ε *ᵥ U) +
      Complex.exp (h * (-(1 / (ε : ℂ)) - slow o1 z1 o1 ε)) • x := by
    rw [exact, ← exp_eig hLx, ← Matrix.smul_mulVec, ← exp_proj o1 z1 o1 hε hz0,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, hx]
    congr 1; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    refine mul_le_mul ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)) hQU
      (norm_nonneg _) (Real.exp_pos _).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    gcongr
  · rw [norm_smul, Complex.norm_exp]
    have h4 : ‖slow o1 z1 o1 ε‖ ≤ 1 / 2 := by
      have e1 : ‖slow o1 z1 o1 ε‖ * ‖th o1 z1 o1 ε‖ = ε := by
        rw [← norm_mul, hth, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε.le]
      have := th_norm o1 z1 o1 ε
      nlinarith [norm_nonneg (slow o1 z1 o1 ε)]
    have h5 : (-(1 / (ε : ℂ)) - slow o1 z1 o1 ε).re ≤ 0 := by
      have e1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h4)).1
      have e2 : (1 / (ε : ℂ)).re = 1 / ε := by
        rw [show (1 / (ε : ℂ)) = ((1 / ε : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      have e3 : 4 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
      rw [Complex.sub_re, Complex.neg_re, e2]; linarith
    have h6 : Real.exp ((h : ℂ) * (-(1 / (ε : ℂ)) - slow o1 z1 o1 ε)).re ≤ 1 := by
      rw [Real.exp_le_one_iff, Complex.re_ofReal_mul]
      exact mul_nonpos_of_nonneg_of_nonpos h0.le h5
    calc _ ≤ 1 * (1 + 12 * W ^ 7) := by gcongr
      _ = _ := one_mul _

/-- The second component of the midpoint stage in the example. -/
noncomputable def y1 (h ε : ℝ) : ℝ :=
  (ε ^ 2 * (1 - h ^ 2 / 8) + h ^ 2 / 8 * (h ^ 2 / 8 - h * ε / 2)) / (ε ^ 2 + h * ε / 2 + h ^ 2 / 8)

noncomputable def phi (h ε : ℝ) : ℝ :=
  -h * ε + h ^ 2 / 6 + h ^ 2 / 3 * (h * ε / 2 - h ^ 2 / 8 + y1 h ε)

theorem LU1 (ε : ℝ) : ((A o1 o1 + B z1 ε) *ᵥ U1) none = -Complex.I ∧
    ((A o1 o1 + B z1 ε) *ᵥ U1) (some 0) = -1 / ε := by
  rw [L_none, L_some, dv_one]; simp [U1]

theorem stage_one {h ε : ℝ} (h0 : 0 < h) (hε : 0 < ε) :
    (stage h (A o1 o1) (B z1 ε) *ᵥ U1) none =
        Complex.I * ((-h / 2 + h ^ 2 / (8 * ε) : ℝ) : ℂ) ∧
      (stage h (A o1 o1) (B z1 ε) *ᵥ U1) (some 0) = (y1 h ε : ℂ) := by
  have hu : IsUnit (Ms h (A o1 o1) (B z1 ε)) := by
    rw [Ms_eq]; exact Mq_unit _ _ _ hε (by positivity) (by positivity)
  have e0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have h1 : Mq (h / 2) (h ^ 2 / 8) o1 z1 o1 ε *ᵥ (stage h (A o1 o1) (B z1 ε) *ᵥ U1) =
      U1 + ((h : ℂ) / 2) • (A o1 o1 *ᵥ U1) +
        ((h : ℂ) ^ 2 / 8) • (A o1 o1 *ᵥ ((A o1 o1 + B z1 ε) *ᵥ U1)) := by
    rw [← Ms_eq, Matrix.mulVec_mulVec, Ms_mul_stage hu, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  obtain ⟨l0, l1⟩ := LU1 ε
  generalize stage h (A o1 o1) (B z1 ε) *ᵥ U1 = y at h1 ⊢
  have y0 : y none = Complex.I * ((-h / 2 + h ^ 2 / (8 * ε) : ℝ) : ℂ) := by
    have := congrFun h1 none
    rw [Mq_none, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, A_none, A_none, dv_one,
      dv_one, l1] at this
    rw [this]
    simp only [U1, smul_eq_mul]; push_cast; field_simp; ring
  refine ⟨y0, ?_⟩
  have h2 := Mq_some (h / 2) (h ^ 2 / 8) o1 z1 o1 hε y 0
  rw [h1, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, A_some, A_some, l0, y0,
    d_one] at h2
  have k0 : ε ^ 2 + h * ε / 2 + h ^ 2 / 8 ≠ 0 := by positivity
  have k0' : ((ε ^ 2 + h * ε / 2 + h ^ 2 / 8 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast k0
  rw [y1, Complex.ofReal_div, eq_div_iff k0']
  simp only [U1, smul_eq_mul, o1, z1] at h2
  push_cast at h2 ⊢
  field_simp at h2
  have hI := Complex.I_sq
  refine mul_left_cancel₀ (mul_ne_zero (show (256 : ℂ) ≠ 0 by norm_num) e0) ?_
  linear_combination h2 + (32 * (ε : ℂ) ^ 3 * h ^ 2 +
    (h : ℂ) ^ 2 * (-2 * h * ε) * (-8 * ε + 2 * h)) * hI

theorem step_one {h ε : ℝ} (h0 : 0 < h) (hε : 0 < ε) :
    (step h (A o1 o1) (B z1 ε) *ᵥ U1) none = Complex.I * ((phi h ε / ε : ℝ) : ℂ) := by
  have hu : IsUnit (Mp h (A o1 o1) (B z1 ε)) := by
    rw [Mp_eq]; exact Mq_unit _ _ _ hε (by positivity) (by positivity)
  have e0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  obtain ⟨y0, yy⟩ := stage_one h0 hε
  obtain ⟨l0, l1⟩ := LU1 ε
  have h1 : Mq h (h ^ 2 / 6) o1 z1 o1 ε *ᵥ (step h (A o1 o1) (B z1 ε) *ᵥ U1) =
      U1 + (h : ℂ) • (A o1 o1 *ᵥ U1) +
        ((h : ℂ) ^ 2 / 6) • (A o1 o1 *ᵥ ((A o1 o1 + B z1 ε) *ᵥ U1)) + ((h : ℂ) ^ 2 / 3) •
        (A o1 o1 *ᵥ ((A o1 o1 + B z1 ε) *ᵥ (stage h (A o1 o1) (B z1 ε) *ᵥ U1)) -
         B z1 ε *ᵥ ((A o1 o1 + B z1 ε) *ᵥ (stage h (A o1 o1) (B z1 ε) *ᵥ U1))) := by
    rw [← Mp_eq, Matrix.mulVec_mulVec, Mp_step hu, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, ← Matrix.sub_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  generalize stage h (A o1 o1) (B z1 ε) *ᵥ U1 = y at h1 y0 yy
  have := congrFun h1 none
  rw [Mq_none, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, Pi.sub_apply, A_none, A_none, A_none, B_none, dv_one, dv_one, dv_one, l1, L_some,
    y0, yy, d_one] at this
  rw [this]
  have hI := Complex.I_sq
  simp only [U1, smul_eq_mul, phi, o1, z1]
  push_cast
  field_simp
  linear_combination (6 * (h : ℂ) ^ 3 * ε * Complex.I * (-8 * ε + 2 * h)) * hI

theorem fails : CoreFails := by
  intro h C h0
  obtain ⟨H, H0, hH⟩ := exact_bounded h0
  have hcont : ContinuousAt (fun ε => phi h ε - (|C| + H) * ε) 0 := by
    have : (0 : ℝ) ^ 2 + h * 0 / 2 + h ^ 2 / 8 ≠ 0 := by positivity
    unfold phi y1
    fun_prop (disch := assumption)
  have hval : 0 < phi h 0 - (|C| + H) * 0 := by
    have : phi h 0 = h ^ 2 / 6 := by unfold phi y1; field_simp; ring
    rw [this]; have : 0 < h ^ 2 := by positivity
    linarith
  have ev := hcont.eventually (lt_mem_nhds hval)
  obtain ⟨ε, hε1, hε, he⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  have hU : ‖U1‖ = 1 := by
    refine le_antisymm (norm_vec_le zero_le_one (by simp [U1]) fun j => by simp [U1]) ?_
    have := norm_le_pi_norm U1 (some 0)
    simpa [U1] using this
  refine ⟨ε, U1, hε, he.le, hU, zeta_one hε he.le, ?_⟩
  have e1 := hH ε hε he.le U1 hU.le
  have e2 : |C| + H < ‖step h (A o1 o1) (B z1 ε) *ᵥ U1‖ := by
    refine lt_of_lt_of_le ?_ (norm_le_pi_norm _ none)
    rw [step_one h0 hε, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    refine lt_of_lt_of_le ?_ (Real.le_norm_self _)
    rw [lt_div_iff₀ hε]; linarith
  have e3 := norm_sub_norm_le (step h (A o1 o1) (B z1 ε) *ᵥ U1) (exact o1 z1 o1 ε h *ᵥ U1)
  have := le_abs_self C
  exact lt_of_lt_of_le (by linarith) e3

end fails
end OMA.SF

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27761_c2.main :=
  ⟨OMA.SF.core, OMA.SF.splitting, OMA.SF.mechanism, OMA.SF.uniform, OMA.SF.fails⟩
