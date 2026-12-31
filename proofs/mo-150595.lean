import OMAStatements.S_mo_150595
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators ComplexConjugate

namespace FourierCorrelation

open OMA.S_mo_150595

variable {N : ℕ} [NeZero N]

private abbrev finToZMod := ZMod.finEquiv N

private noncomputable def kernel (j k : Fin N) : ℂ :=
  ZMod.stdAddChar (-(finToZMod j * finToZMod k))

private lemma finEquiv_eq_cast (j : Fin N) : finToZMod j = (j.val : ZMod N) := by
  cases N with
  | zero => exact Fin.elim0 j
  | succ n => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (n + 1) j)).symm

private lemma exp_eq_char (j k : Fin N) :
    Complex.exp (-(2 * Complex.ofReal Real.pi * Complex.I *
      (j.val : ℂ) * (k.val : ℂ) / (N : ℂ))) = kernel j k := by
  rw [kernel, finEquiv_eq_cast j, finEquiv_eq_cast k,
    show -((j.val : ZMod N) * (k.val : ZMod N)) =
      ((-((j.val : ℤ) * (k.val : ℤ)) : ℤ) : ZMod N) by push_cast; rfl,
    ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

private lemma char_conj (x : ZMod N) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

/-- Summing a character over all frequencies gives its orthogonality relation. -/
private lemma orthogonality (j l : Fin N) :
    (∑ k : Fin N, kernel j k * conj (kernel l k)) =
      if j = l then (N : ℂ) else 0 := by
  classical
  simp only [kernel, char_conj, neg_neg, ← AddChar.map_add_eq_mul, ← neg_mul, ← add_mul]
  calc
    _ = ∑ k : ZMod N, ZMod.stdAddChar ((-finToZMod j + finToZMod l) * k) :=
      Fintype.sum_equiv (finToZMod (N := N)).toEquiv _ _ (fun _ => rfl)
    _ = _ := ?_
  by_cases h : j = l
  · subst l
    simp [ZMod.card]
  · have hne : -finToZMod j + finToZMod l ≠ 0 := by
      intro hz
      have hsub : finToZMod l - finToZMod j = 0 := by simpa [sub_eq_add_neg, add_comm] using hz
      exact h ((finToZMod (N := N)).injective (sub_eq_zero.mp hsub).symm)
    rw [if_neg h]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hne)

/-- Parseval for the indicators of nested sets. -/
private lemma parseval_subset {A B : Finset (Fin N)} (hAB : A ⊆ B) :
    (∑ k : Fin N, fourier N A k * conj (fourier N B k)) = (A.card : ℂ) := by
  classical
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hs : (Complex.ofReal (Real.sqrt (N : ℝ))) *
      Complex.ofReal (Real.sqrt (N : ℝ)) = (N : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hN.le, Complex.ofReal_natCast]
  simp only [fourier, exp_eq_char, map_div₀, map_sum, Complex.conj_ofReal, div_mul_div_comm,
    hs, ← Finset.sum_div]
  have hsum : (∑ k : Fin N, (∑ j ∈ A, kernel j k) *
      (∑ l ∈ B, conj (kernel l k))) = (A.card : ℂ) * (N : ℂ) := calc
    _ = ∑ j ∈ A, ∑ l ∈ B, ∑ k : Fin N,
        kernel j k * conj (kernel l k) := by
      simp only [Finset.sum_mul_sum]
      exact (Finset.sum_comm_cycle (s := A) (t := B) (u := Finset.univ)
        (f := fun j l k => kernel j k * conj (kernel l k))).symm
    _ = ∑ j ∈ A, (N : ℂ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp_rw [orthogonality]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        simp [Ne.symm hlj]
      · exact fun h => (h (hAB hj)).elim
    _ = _ := by simp [nsmul_eq_mul]
  rw [hsum, mul_div_cancel_right₀ _ (by exact_mod_cast NeZero.ne N)]

private lemma total_energy (A : Finset (Fin N)) :
    (∑ k : Fin N, ‖fourier N A k‖ ^ 2) = (A.card : ℝ) := by
  have h := congrArg Complex.re (parseval_subset (A := A) (B := A) (fun _ hx => hx))
  simpa only [Complex.mul_conj', Complex.re_sum, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.natCast_re] using h

private lemma fourier_zero (A : Finset (Fin N)) :
    fourier N A 0 = (A.card : ℂ) / Complex.ofReal (Real.sqrt (N : ℝ)) := by
  simp [fourier]

private lemma nonzero_energy (A : Finset (Fin N)) :
    (∑ k ∈ Finset.univ.erase (0 : Fin N), ‖fourier N A k‖ ^ 2) =
      (A.card : ℝ) - (A.card : ℝ) ^ 2 / (N : ℝ) := by
  have hN : 0 ≤ (N : ℝ) := by positivity
  have h := Finset.sum_erase_add Finset.univ (fun k : Fin N => ‖fourier N A k‖ ^ 2)
    (Finset.mem_univ (0 : Fin N))
  rw [total_energy, fourier_zero, norm_div, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hN] at h
  linarith

private lemma corr_upper (A B : Finset (Fin N)) :
    corr N A B ≤ upper N (A.card : ℝ) (B.card : ℝ) := by
  have hN : 0 ≤ (N : ℝ) := by positivity
  let s := Finset.univ.erase (0 : Fin N)
  have hzero : ‖fourier N A 0 * fourier N B 0‖ =
      (A.card : ℝ) * (B.card : ℝ) / (N : ℝ) := by
    rw [fourier_zero, fourier_zero, div_mul_div_comm, norm_div, norm_mul,
      Complex.norm_natCast, Complex.norm_natCast, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hN, Complex.ofReal_natCast, Complex.norm_natCast]
  rw [corr, upper, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin N)), hzero, add_comm]
  apply add_le_add_right
  simp only [norm_mul]
  calc
    _ ≤ Real.sqrt (∑ k ∈ s, ‖fourier N A k‖ ^ 2) *
        Real.sqrt (∑ k ∈ s, ‖fourier N B k‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt s _ _
    _ = _ := by
      dsimp [s]
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => by positivity),
        nonzero_energy, nonzero_energy]

/-- The gap in squared Cauchy–Schwarz is the square of the determinant. -/
private lemma scalar_bounds {n a b : ℝ} (hn : 0 < n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (han : a ≤ n) (hbn : b ≤ n) :
    a * b / n + Real.sqrt ((a - a ^ 2 / n) * (b - b ^ 2 / n)) ≤ Real.sqrt (a * b) ∧
    (0 < a → a < b →
      a * b / n + Real.sqrt ((a - a ^ 2 / n) * (b - b ^ 2 / n)) < Real.sqrt (a * b)) := by
  have variance_nonneg {c : ℝ} (hc : 0 ≤ c) (hcn : c ≤ n) : 0 ≤ c - c ^ 2 / n := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hn).2
    simpa [pow_two] using mul_le_mul_of_nonneg_left hcn hc
  let x := a / Real.sqrt n
  let y := b / Real.sqrt n
  let u := Real.sqrt (a - a ^ 2 / n)
  let v := Real.sqrt (b - b ^ 2 / n)
  have hx : x ^ 2 = a ^ 2 / n := by
    dsimp only [x]
    rw [div_pow, Real.sq_sqrt hn.le]
  have hy : y ^ 2 = b ^ 2 / n := by
    dsimp only [y]
    rw [div_pow, Real.sq_sqrt hn.le]
  have hu : u ^ 2 = a - a ^ 2 / n := Real.sq_sqrt (variance_nonneg ha han)
  have hv : v ^ 2 = b - b ^ 2 / n := Real.sq_sqrt (variance_nonneg hb hbn)
  have hdot : x * y + u * v =
      a * b / n + Real.sqrt ((a - a ^ 2 / n) * (b - b ^ 2 / n)) := by
    dsimp only [x, y, u, v]
    rw [div_mul_div_comm, Real.mul_self_sqrt hn.le,
      Real.sqrt_mul (variance_nonneg ha han)]
  have hgap : a * b = (x * y + u * v) ^ 2 + (y * u - x * v) ^ 2 := calc
    _ = (x ^ 2 + u ^ 2) * (y ^ 2 + v ^ 2) := by rw [hx, hy, hu, hv]; ring
    _ = _ := by ring
  rw [← hdot]
  refine ⟨Real.le_sqrt_of_sq_le ?_, fun ha' hab => Real.lt_sqrt_of_sq_lt ?_⟩
  · rw [hgap]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · have hdet : (y * u) ^ 2 - (x * v) ^ 2 = a * b * (b - a) / n := by
      rw [mul_pow, mul_pow, hy, hu, hx, hv]
      ring
    have hne : y * u - x * v ≠ 0 := by
      intro heq
      have hpos : 0 < a * b * (b - a) / n :=
        div_pos (mul_pos (mul_pos ha' (ha'.trans hab)) (sub_pos.mpr hab)) hn
      rw [← hdet, sub_eq_zero.mp heq, sub_self] at hpos
      exact (lt_irrefl _ hpos)
    rw [hgap]
    exact lt_add_of_pos_right _ (sq_pos_of_ne_zero hne)

end FourierCorrelation

open OMA.S_mo_150595 FourierCorrelation in
theorem OMA.solution : type_of% @OMA.S_mo_150595.main := by
  intro N A B hN hAB
  let _ : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hlower : (A.card : ℝ) ≤ corr N A B := calc
    _ = ‖∑ k : Fin N, fourier N A k * conj (fourier N B k)‖ := by
      rw [parseval_subset hAB, Complex.norm_natCast]
    _ ≤ ∑ k : Fin N, ‖fourier N A k * conj (fourier N B k)‖ :=
      norm_sum_le _ _
    _ = corr N A B := by simp [corr]
  have card_le (C : Finset (Fin N)) : (C.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_univ C).trans_eq (Fintype.card_fin N)
  have hbounds := scalar_bounds (n := (N : ℝ)) (a := (A.card : ℝ)) (b := (B.card : ℝ))
    (by exact_mod_cast hN)
    (by positivity) (by positivity) (card_le A) (card_le B)
  refine ⟨hlower, corr_upper A B, hbounds.1, ?_⟩
  intro ha hab
  exact hbounds.2 (by exact_mod_cast ha) (by exact_mod_cast hab)
