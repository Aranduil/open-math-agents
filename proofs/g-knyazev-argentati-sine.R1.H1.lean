import OMAReductions.R_g_knyazev_argentati_sine_R1
import Mathlib

/-!
# Changes of Ritz values and sines of principal angles: three cases

Let `A` be a `d × d` Hermitian matrix, let `X, Y` be `d × k` matrices with orthonormal columns and
let `m ≤ k`. Put `δᵢ = λᵢ(X*AX) - λᵢ(Y*AY)`, with eigenvalues in decreasing order. Write
`sin θ₁ ≥ … ≥ sin θ_k` for the sines of the principal angles between the two ranges, and `sⱼ` for
the spectral spread, which is `λⱼ(A) - λ_{d-j+1}(A)` for `j ≤ d/2` and `0` for larger `j`.
It is proved that the sum of the `m` largest `|δᵢ|` is at most `∑_{j ≤ m} sⱼ sin θⱼ`
if at least one of the following holds.

* There is a set of `m` indices whose `|δᵢ|` add up to the sum of the `m` largest, and on this set
  all `δᵢ` are `≥ 0` or all are `≤ 0`.
* All `k` sines are equal.
* The products `sⱼ sin θⱼ` for `j ≤ m` are all equal.

For `m = 0` and `m = 1` the first condition always holds.

## Scope

This proves H1. It does not prove H2, the case in which none of the three conditions holds. So it
does not settle the inequality for all `A, X, Y, m`.

## Credit

A. V. Knyazev and M. E. Argentati stated the inequality as a conjecture in Rayleigh-Ritz
majorization error bounds with applications to FEM (2010, Conjecture 2.1, (2.3)). Their stated form
uses the spread of the compression of `A` to the sum of the two ranges. In Majorization for changes
in angles between subspaces, Ritz values, and graph Laplacian spectra (2006, Theorem 4.2) they
proved the bound with the constant `λ₁(A) - λ_d(A)` in place of every `sⱼ`. The case `m = 1` and the
third condition above follow from that theorem. P. Massey, D. Stojanoff and S. Zárate, Absolute
variation of Ritz values, principal angles and spectral spread (arXiv 2012.09018, Theorem 3.4),
proved the bound with `θⱼ` in place of `sin θⱼ`. Y. Fang, Sharp spectral-spread bounds for changes
in Ritz values (2026, Theorem 1), proved the bound with squared sines when one range is invariant
under the compression of `A` to the sum of the ranges. The comparison of Ritz values along
transported flags used below is a variant of Lemma 2 of that paper, here for a linear map that may
be singular. No priority is claimed.

## Outline

* For a set of `m` indices and the overlap matrix `X*Y`, a flag construction gives `m`-dimensional
  subspaces of the two ranges, the projection of the second lying in the first, such that the sum
  of the `δᵢ` over the set is at most the difference of the traces of `A` compressed to them.
* By interlacing, the `j`th sine between these subspaces is at most `sin θⱼ`.
* For orthonormal families `xᵢ, yᵢ` with `⟨xᵢ, yⱼ⟩ = 0` for `i ≠ j`, a Bessel bound for `xᵢ ± yᵢ`
  and summation by parts bound the sum of `|⟨xᵢ, A xᵢ⟩ - ⟨yᵢ, A yᵢ⟩|` by the weighted sum of sines.
  This gives the case of `δᵢ ≥ 0`. Exchanging `X` and `Y` gives the other sign.
* If all sines are equal, principal bases make the overlap a multiple of the identity. The two signs
  are treated separately and joined through one eigenbasis of the difference of the compressions.
* For equal products, the bound for `m = 1` is multiplied by `m`.
-/

open OMA.S_g_knyazev_argentati_sine

namespace RitzSine
open Matrix

noncomputable def delta {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian) (i : Fin k) : ℝ :=
  (eigs _ hX).getD i 0 - (eigs _ hY).getD i 0

noncomputable def lhs {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian) (m : ℕ) : ℝ :=
  topSum ((List.finRange k).map fun i => |delta A X Y hX hY i|) m

noncomputable def rhs {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0

def First : Prop :=
  ∀ (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian),
    Xᴴ * X = 1 → Yᴴ * Y = 1 → ∀ m ≤ k, m ≤ 1 → lhs A X Y hX hY m ≤ rhs A X Y hA hM m

open scoped BigOperators

variable {d k n : ℕ}

noncomputable def mass (x : Fin n → ℂ) : ℝ := ∑ j, ‖x j‖ ^ 2

noncomputable def avg (f : Fin n → ℝ) (x : Fin n → ℂ) : ℝ :=
  ∑ j, f j * ‖x j‖ ^ 2

theorem avg_le {f : Fin n → ℝ} {x : Fin n → ℂ} {a : ℝ}
    (hx : mass x = 1) (h : ∀ j, x j ≠ 0 → f j ≤ a) : avg f x ≤ a := by
  calc
    _ ≤ ∑ j, a * ‖x j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : x j = 0
      · simp [hj]
      exact mul_le_mul_of_nonneg_right (h j hj) (sq_nonneg _)
    _ = a := by rw [← Finset.mul_sum, ← mass, hx, mul_one]

theorem le_avg {f : Fin n → ℝ} {x : Fin n → ℂ} {a : ℝ}
    (hx : mass x = 1) (h : ∀ j, x j ≠ 0 → a ≤ f j) : a ≤ avg f x := by
  calc
    a = ∑ j, a * ‖x j‖ ^ 2 := by rw [← Finset.mul_sum, ← mass, hx, mul_one]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : x j = 0
      · simp [hj]
      exact mul_le_mul_of_nonneg_right (h j hj) (sq_nonneg _)

theorem variation {x y : Fin n → ℂ} (hx : mass x = 1) (hy : mass y = 1) {μ : ℝ}
    (hm : μ ≤ ‖star x ⬝ᵥ y‖ ^ 2) :
    (∑ j, |‖x j‖ ^ 2 - ‖y j‖ ^ 2|) ≤ 2 * Real.sqrt (1 - μ) := by
  let b := ∑ j, ‖x j‖ * ‖y j‖
  have hb : ‖star x ⬝ᵥ y‖ ≤ b := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans ?_
    simp [b]
  have hmb : μ ≤ b ^ 2 := hm.trans (pow_le_pow_left₀ (norm_nonneg _) hb 2)
  let f := fun j => |‖x j‖ - ‖y j‖|
  let g := fun j => ‖x j‖ + ‖y j‖
  have hf : ∑ j, f j ^ 2 = 2 - 2*b := by
    calc
      _ = ∑ j, (‖x j‖ ^ 2 + ‖y j‖ ^ 2 - 2 * (‖x j‖ * ‖y j‖)) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [f]
        rw [sq_abs]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← mass, ← mass,
          hx, hy]
        unfold b
        ring
  have hg : ∑ j, g j ^ 2 = 2 + 2*b := by
    calc
      _ = ∑ j, (‖x j‖ ^ 2 + ‖y j‖ ^ 2 + 2 * (‖x j‖ * ‖y j‖)) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [g]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← mass, ← mass,
          hx, hy]
        unfold b
        ring
  have he : ∀ j, |‖x j‖ ^ 2 - ‖y j‖ ^ 2| = f j * g j := by
    intro j
    dsimp [f, g]
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      mul_comm]
  simp_rw [he]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [hf, hg] at hcs
  have hs : (∑ j, f j * g j) ^ 2 ≤ 4 * (1 - μ) := by nlinarith
  have hn : 0 ≤ 1 - μ := by nlinarith [sq_nonneg (∑ j, f j * g j)]
  have hr := Real.sq_sqrt hn
  nlinarith [Real.sqrt_nonneg (1 - μ)]

theorem avg_gap {x y : Fin n → ℂ} (hx : mass x = 1) (hy : mass y = 1) {μ : ℝ}
    (hm : μ ≤ ‖star x ⬝ᵥ y‖ ^ 2) {f : Fin n → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ j, a ≤ f j ∧ f j ≤ b) :
    |avg f x - avg f y| ≤ (b - a) * Real.sqrt (1 - μ) := by
  have hv := variation hx hy hm
  let c := (a + b) / 2
  have hc : ∀ j, |f j - c| ≤ (b - a) / 2 := by
    intro j
    dsimp [c]
    rw [abs_le]
    constructor <;> linarith [hf j]
  have eq : avg f x - avg f y =
      ∑ j, (f j - c) * (‖x j‖ ^ 2 - ‖y j‖ ^ 2) := by
    simp only [avg, sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mass, ← mass, hx, hy]
    ring
  rw [eq]
  calc
    _ ≤ ∑ j, |(f j - c) * (‖x j‖ ^ 2 - ‖y j‖ ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (b - a) / 2 * |‖x j‖ ^ 2 - ‖y j‖ ^ 2| := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hc j) (abs_nonneg _)
    _ ≤ (b - a) / 2 * (2 * Real.sqrt (1 - μ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hv (by linarith)
    _ = _ := by ring

theorem sq_star (z : ℂ) : (↑(‖z‖ ^ 2) : ℂ) = star z * z := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def, mul_comm]

theorem mass_dot (x : Fin n → ℂ) : (mass x : ℂ) = star x ⬝ᵥ x := by
  simp only [mass, Complex.ofReal_sum, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  exact sq_star (x j)

theorem shift_dot (T : Matrix (Fin d) (Fin k) ℂ) (x : Fin k → ℂ) (y : Fin d → ℂ) :
    star (T *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ Tᴴ *ᵥ y := by
  rw [star_mulVec, dotProduct_mulVec]

theorem mass_iso {T : Matrix (Fin d) (Fin k) ℂ} (h : Tᴴ * T = 1) (x : Fin k → ℂ) :
    mass (T *ᵥ x) = mass x := by
  apply Complex.ofReal_injective
  rw [mass_dot, mass_dot, shift_dot, mulVec_mulVec, h, one_mulVec]

theorem normed {x : Fin n → ℂ} (hx : x ≠ 0) :
    ∃ a : ℂ, mass (a • x) = 1 := by
  have hp : 0 < mass x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    change x i ≠ 0 at hi
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩
  refine ⟨((Real.sqrt (mass x) : ℂ)⁻¹), ?_⟩
  simp only [mass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  unfold mass at hp
  rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

noncomputable def ev {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) :
    Matrix (Fin n) (Fin n) ℂ := h.eigenvectorUnitary

theorem ev_iso {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) :
    (ev h)ᴴ * ev h = 1 := h.eigenvectorUnitary.property.1

theorem ev_coiso {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) :
    ev h * (ev h)ᴴ = 1 := h.eigenvectorUnitary.property.2

theorem coiso {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) :
    ((ev h)ᴴ)ᴴ * (ev h)ᴴ = 1 := by rw [conjTranspose_conjTranspose, ev_coiso]

theorem spectral_dot {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) (x : Fin n → ℂ) :
    star x ⬝ᵥ A *ᵥ x = (avg h.eigenvalues ((ev h)ᴴ *ᵥ x) : ℂ) := by
  have he : A = ev h * diagonal (fun i => (h.eigenvalues i : ℂ)) * (ev h)ᴴ := by
    exact h.spectral_theorem
  have hleft (y : Fin n → ℂ) : star x ⬝ᵥ ev h *ᵥ y = star ((ev h)ᴴ *ᵥ x) ⬝ᵥ y := by
    rw [shift_dot, conjTranspose_conjTranspose]
  conv_lhs => arg 2; arg 1; rw [he]
  rw [← mulVec_mulVec, ← mulVec_mulVec, hleft]
  simp only [avg, Complex.ofReal_sum, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [mulVec_diagonal, Complex.ofReal_mul, sq_star]
  change star (((ev h)ᴴ *ᵥ x) j) * _ = _
  ring

theorem projected_bound {T : Matrix (Fin k) (Fin k) ℂ} (h : (Tᴴ * T).IsHermitian)
    (v : Fin k → ℂ) (hv : mass v = 1) {a : ℝ} (ha : ∀ i, a ≤ h.eigenvalues i) :
    a ≤ mass (T *ᵥ v) := by
  have he : mass (T *ᵥ v) = avg h.eigenvalues ((ev h)ᴴ *ᵥ v) := by
    apply Complex.ofReal_injective
    rw [mass_dot, shift_dot, mulVec_mulVec, spectral_dot h]
  rw [he]
  exact le_avg ((mass_iso (coiso h) v).trans hv) (fun i _ => ha i)

theorem project_unit (w : Fin k → ℂ) (i : Fin k) :
    ∃ u : Fin k → ℂ, mass u = 1 ∧ mass w ≤ ‖star u ⬝ᵥ w‖ ^ 2 ∧
      ∀ j, j ≠ i → w j = 0 → u j = 0 := by
  by_cases hw : w = 0
  · subst w
    refine ⟨Pi.single i 1, ?_, ?_, ?_⟩
    · unfold mass
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    · simp [mass]
    · intro j hj _
      simp [hj]
  obtain ⟨a, ha⟩ := normed hw
  refine ⟨a • w, ha, ?_, fun j _ hj => by simp [hj]⟩
  have hn : ‖a‖ ^ 2 * mass w = 1 := by
    simpa only [mass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum] using ha
  rw [star_smul, smul_dotProduct, ← mass_dot, smul_eq_mul, norm_mul, norm_star,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact le_of_eq (by linear_combination -(mass w) * hn)

theorem select_coords (σ τ : Equiv.Perm (Fin k)) (T : Matrix (Fin k) (Fin k) ℂ) (i : Fin k) (p : Fin k → Prop) :
    ∃ v : Fin k → ℂ, mass v = 1 ∧
      (∀ j, j ≠ i → p j → v (τ j) = 0) ∧
      (∀ j, j ≠ i → ¬p j → (T *ᵥ v) (σ j) = 0) := by
  classical
  let R : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun j =>
    if j = i then 0 else if p j then (1 : Matrix (Fin k) (Fin k) ℂ) (τ j) else T (σ j)
  have hr : R.det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp [R]
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hr
  obtain ⟨a, ha⟩ := normed hv
  have hz' : R *ᵥ (a • v) = 0 := by rw [mulVec_smul, hz, smul_zero]
  refine ⟨a • v, ha, ?_, ?_⟩
  · intro j hj hp
    have hrow : R j = (1 : Matrix (Fin k) (Fin k) ℂ) (τ j) := by funext l; simp [R, hj, hp]
    have he := congrFun hz' j
    change R j ⬝ᵥ (a • v) = 0 at he
    rw [hrow] at he
    change ((1 : Matrix (Fin k) (Fin k) ℂ) *ᵥ (a • v)) (τ j) = 0 at he
    rwa [one_mulVec] at he
  · intro j hj hp
    have hrow : R j = T (σ j) := by funext l; simp [R, hj, hp]
    have he := congrFun hz' j
    change R j ⬝ᵥ (a • v) = 0 at he
    rw [hrow] at he
    exact he

theorem frame_mass {X : Matrix (Fin d) (Fin k) ℂ} (oX : Xᴴ * X = 1)
    {B : Matrix (Fin k) (Fin k) ℂ} (h : B.IsHermitian) (u : Fin k → ℂ) :
    mass ((X * ev h) *ᵥ u) = mass u := by
  rw [← mulVec_mulVec, mass_iso oX, mass_iso (ev_iso h)]

theorem frame_avg {A : Matrix (Fin d) (Fin d) ℂ} {X : Matrix (Fin d) (Fin k) ℂ}
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (u : Fin k → ℂ) :
    avg hA.eigenvalues ((ev hA)ᴴ *ᵥ ((X * ev hX) *ᵥ u)) = avg hX.eigenvalues u := by
  apply Complex.ofReal_injective
  rw [← spectral_dot hA, ← mulVec_mulVec, shift_dot X, mulVec_mulVec _ Xᴴ A,
    mulVec_mulVec _ (Xᴴ * A) X, spectral_dot hX, mulVec_mulVec, ev_iso, one_mulVec]

theorem frame_overlap {A : Matrix (Fin d) (Fin d) ℂ}
    {X Y : Matrix (Fin d) (Fin k) ℂ}
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (u v : Fin k → ℂ) :
    star ((ev hA)ᴴ *ᵥ ((X * ev hX) *ᵥ u)) ⬝ᵥ (ev hA)ᴴ *ᵥ ((Y * ev hY) *ᵥ v) =
    star u ⬝ᵥ ((X * ev hX)ᴴ * (Y * ev hY)) *ᵥ v := by
  rw [shift_dot, mulVec_mulVec, coiso, one_mulVec, shift_dot, mulVec_mulVec]

theorem frame_lower {A : Matrix (Fin d) (Fin d) ℂ}
    {X Y : Matrix (Fin d) (Fin k) ℂ}
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (v : Fin k → ℂ) (hv : mass v = 1)
    {a : ℝ} (ha : ∀ i, a ≤ hM.eigenvalues i) :
    a ≤ mass (((X * ev hX)ᴴ * (Y * ev hY)) *ᵥ v) := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ Y, ← mulVec_mulVec,
    mass_iso (coiso hX), ← mulVec_mulVec]
  exact projected_bound hM _ ((mass_iso (ev_iso hY) v).trans hv) ha

theorem coordinate_gap {A : Matrix (Fin d) (Fin d) ℂ}
    {X Y : Matrix (Fin d) (Fin k) ℂ}
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (oX : Xᴴ * X = 1) (oY : Yᴴ * Y = 1) (σ τ : Equiv.Perm (Fin k)) (i : Fin k)
    {a b μ : ℝ} (hab : a ≤ b) (hf : ∀ j, a ≤ hA.eigenvalues j ∧ hA.eigenvalues j ≤ b)
    (hm : ∀ j, μ ≤ hM.eigenvalues j) (p : Fin k → Prop) :
    ∃ u v : Fin k → ℂ, mass u = 1 ∧ mass v = 1 ∧
    (∀ j, j ≠ i → ¬p j → u (σ j) = 0) ∧ (∀ j, j ≠ i → p j → v (τ j) = 0) ∧
    |avg hX.eigenvalues u - avg hY.eigenvalues v| ≤ (b-a) * Real.sqrt (1-μ) := by
  let T := (X * ev hX)ᴴ * (Y * ev hY)
  obtain ⟨v, hv, hv0, hw⟩ := select_coords σ τ T i p
  obtain ⟨u, hu, hle, hu0⟩ := project_unit (T *ᵥ v) (σ i)
  refine ⟨u, v, hu, hv, fun j hj hp => hu0 (σ j) (σ.injective.ne hj) (hw j hj hp), hv0, ?_⟩
  have hu' := (mass_iso (coiso hA) ((X * ev hX) *ᵥ u)).trans ((frame_mass oX hX u).trans hu)
  have hv' := (mass_iso (coiso hA) ((Y * ev hY) *ᵥ v)).trans ((frame_mass oY hY v).trans hv)
  rw [← frame_avg hA hX u, ← frame_avg hA hY v]
  apply avg_gap hu' hv' _ hab hf
  rw [frame_overlap]
  exact (frame_lower hX hY hM v hv hm).trans hle

theorem ordered_gap {A : Matrix (Fin d) (Fin d) ℂ}
    {X Y : Matrix (Fin d) (Fin k) ℂ}
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (oX : Xᴴ * X = 1) (oY : Yᴴ * Y = 1) (σ τ : Equiv.Perm (Fin k)) (i : Fin k)
    {a b μ : ℝ} (hab : a ≤ b) (hf : ∀ j, a ≤ hA.eigenvalues j ∧ hA.eigenvalues j ≤ b)
    (hm : ∀ j, μ ≤ hM.eigenvalues j) (hx : Antitone (hX.eigenvalues ∘ σ))
    (hy : Antitone (hY.eigenvalues ∘ τ)) :
    |hX.eigenvalues (σ i) - hY.eigenvalues (τ i)| ≤ (b-a) * Real.sqrt (1-μ) := by
  rw [abs_le]
  constructor
  · obtain ⟨u, v, hu, hv, hu0, hv0, hg⟩ :=
      coordinate_gap hA hX hY hM oX oY σ τ i hab hf hm (fun j => i < j)
    have h1 : avg hX.eigenvalues u ≤ hX.eigenvalues (σ i) := by
      apply avg_le hu
      intro l hj
      obtain ⟨j, rfl⟩ := σ.surjective l
      refine hx (show i ≤ j from ?_)
      by_contra! h
      exact hj (hu0 j h.ne (not_lt_of_ge h.le))
    have h2 : hY.eigenvalues (τ i) ≤ avg hY.eigenvalues v := by
      apply le_avg hv
      intro l hj
      obtain ⟨j, rfl⟩ := τ.surjective l
      refine hy (show j ≤ i from ?_)
      by_contra! h
      exact hj (hv0 j h.ne' h)
    exact (abs_le.mp hg).1.trans (sub_le_sub h1 h2)
  · obtain ⟨u, v, hu, hv, hu0, hv0, hg⟩ :=
      coordinate_gap hA hX hY hM oX oY σ τ i hab hf hm (fun j => j < i)
    have h1 : hX.eigenvalues (σ i) ≤ avg hX.eigenvalues u := by
      apply le_avg hu
      intro l hj
      obtain ⟨j, rfl⟩ := σ.surjective l
      refine hx (show j ≤ i from ?_)
      by_contra! h
      exact hj (hu0 j h.ne' (not_lt_of_ge h.le))
    have h2 : avg hY.eigenvalues v ≤ hY.eigenvalues (τ i) := by
      apply avg_le hv
      intro l hj
      obtain ⟨j, rfl⟩ := τ.surjective l
      refine hy (show i ≤ j from ?_)
      by_contra! h
      exact hj (hv0 j h.ne h)
    exact (sub_le_sub h1 h2).trans (abs_le.mp hg).2

theorem sorted_list (f : Fin n → ℝ) (hf : Antitone f) :
    (Finset.univ.val.map f).sort (· ≤ ·) = ((List.finRange n).map f).reverse := by
  have hu : (↑(List.finRange n) : Multiset (Fin n)) = Finset.univ.val := by
    let t : Finset (Fin n) := ⟨↑(List.finRange n), List.nodup_finRange n⟩
    have h : t = Finset.univ := by
      ext j
      change j ∈ (↑(List.finRange n) : Multiset (Fin n)) ↔ _
      simp
    exact congrArg Finset.val h
  have hp : (((List.finRange n).map f).reverse).Pairwise (· ≤ ·) := by
    rw [List.pairwise_reverse, List.pairwise_map]
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact hf (Fin.mk_le_mk.mpr hij.le)
  have hm : (↑(((List.finRange n).map f).reverse) : Multiset ℝ) = Finset.univ.val.map f := by
    rw [← hu]
    simp
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂)
    (Multiset.pairwise_sort _ _) hp ?_
  exact Multiset.coe_eq_coe.mp ((Multiset.sort_eq _ _).trans hm.symm)

noncomputable def order (f : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i => -f i)

theorem order_anti (f : Fin n → ℝ) : Antitone (f ∘ order f) := by
  intro i j hij
  exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun l => -f l) hij)

theorem ordered_list (f : Fin n → ℝ) :
    (Finset.univ.val.map f).sort (· ≤ ·) =
      ((List.finRange n).map (f ∘ order f)).reverse := by
  have he : Finset.univ.val.map (f ∘ order f) = Finset.univ.val.map f := by
    have h : Finset.univ.map (order f).toEmbedding = Finset.univ :=
      Finset.map_univ_of_surjective (order f).surjective
    rw [← Multiset.map_map]
    have h' : Finset.univ.val.map (order f) = Finset.univ.val :=
      congrArg Finset.val h
    rw [h']
  exact (congrArg (fun s : Multiset ℝ => s.sort (· ≤ ·)) he.symm).trans
    (sorted_list _ (order_anti f))

theorem eigen_get {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian)
    (i : Fin n) :
    (eigs A h).getD i 0 = h.eigenvalues (order h.eigenvalues i) := by
  rw [eigs, ordered_list, List.reverse_reverse]
  simp [List.getD_eq_getElem?_getD, i.isLt]

theorem sine_get {X Y : Matrix (Fin d) (Fin k) ℂ}
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hk : 0 < k) :
    (sines X Y hM).getD 0 0 = Real.sqrt (1 - hM.eigenvalues (order hM.eigenvalues ⟨k-1, by omega⟩)) := by
  rw [sines, ordered_list, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa), Option.getD_some, List.getElem_map,
    List.getElem_reverse, List.getElem_map, List.getElem_finRange]
  simp

theorem spread_one {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian)
    (hd : 0 < d) :
    spread A h 1 = h.eigenvalues (order h.eigenvalues ⟨0, hd⟩) -
      h.eigenvalues (order h.eigenvalues ⟨d-1, by omega⟩) := by
  by_cases he : 2 ≤ d
  · rw [spread, if_pos (by omega)]
    exact congrArg₂ (· - ·) (eigen_get h ⟨0, hd⟩) (eigen_get h ⟨d-1, by omega⟩)
  have eq : (⟨0, hd⟩ : Fin d) = ⟨d-1, by omega⟩ := Fin.ext (by simp; omega)
  rw [spread, if_neg (by omega), eq, sub_self]

theorem top_one {l : List ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ x ∈ l, x ≤ a) :
    topSum l 1 ≤ a := by
  let r := ((l : Multiset ℝ).sort (· ≤ ·)).reverse
  have hr : ∀ x ∈ r, x ≤ a := by
    intro x hx
    apply h
    simpa [r] using hx
  change (r.take 1).sum ≤ a
  cases he : r with
  | nil => simpa using ha
  | cons x xs => simpa using hr x (by rw [he]; simp)

theorem dim_pos {X : Matrix (Fin d) (Fin k) ℂ} (oX : Xᴴ * X = 1) (hk : 0 < k) :
    0 < d := by
  by_contra! h
  have e : d = 0 := by omega
  subst d
  have hv := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ => M ⟨0, hk⟩ ⟨0, hk⟩) oX
  simp [Matrix.mul_apply] at hv

theorem first_bound : First := by
  intro d k A X Y hA hX hY hM oX oY m hm hm1
  rcases Nat.eq_zero_or_pos m with h | h
  · subst m
    simp [lhs, topSum, rhs]
  have em : m = 1 := by omega
  subst m
  have hk : 0 < k := by omega
  have hd := dim_pos oX hk
  let lo : Fin d := ⟨d-1, by omega⟩
  let hi : Fin d := ⟨0, hd⟩
  let bot : Fin k := ⟨k-1, by omega⟩
  let a := hA.eigenvalues (order hA.eigenvalues lo)
  let b := hA.eigenvalues (order hA.eigenvalues hi)
  let μ := hM.eigenvalues (order hM.eigenvalues bot)
  have hle : a ≤ b := order_anti hA.eigenvalues (show hi ≤ lo from Nat.zero_le _)
  have hf : ∀ j, a ≤ hA.eigenvalues j ∧ hA.eigenvalues j ≤ b := by
    intro l
    obtain ⟨j, rfl⟩ := (order hA.eigenvalues).surjective l
    exact ⟨order_anti hA.eigenvalues (show j ≤ lo by change j.val ≤ d-1; omega),
      order_anti hA.eigenvalues (show hi ≤ j from Nat.zero_le _)⟩
  have hu : ∀ j, μ ≤ hM.eigenvalues j := by
    intro l
    obtain ⟨j, rfl⟩ := (order hM.eigenvalues).surjective l
    exact order_anti hM.eigenvalues (show j ≤ bot by change j.val ≤ k-1; omega)
  rw [rhs, Finset.sum_range_one, zero_add, spread_one hA hd, sine_get hM hk]
  unfold lhs
  refine top_one (mul_nonneg (sub_nonneg.mpr hle) (Real.sqrt_nonneg _)) ?_
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  rw [delta, eigen_get hX, eigen_get hY]
  exact ordered_gap hA hX hY hM oX oY (order hX.eigenvalues) (order hY.eigenvalues)
    i hle hf hu (order_anti _) (order_anti _)

/-- The products on the right hand side are constant through the requested prefix. -/
def ConstantPrefix {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ) (hA : A.IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (m : ℕ) : Prop :=
  ∀ j < m, spread A hA (j + 1) * (sines X Y hM).getD j 0 =
    spread A hA 1 * (sines X Y hM).getD 0 0

theorem take_le (m : ℕ) (l : List ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hl : ∀ x ∈ l, x ≤ a) : (l.take m).sum ≤ (m : ℝ) * a := by
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    cases l with
    | nil =>
      simp only [List.take_nil, List.sum_nil]
      exact mul_nonneg (Nat.cast_nonneg _) ha
    | cons x xs =>
      have hx := hl x (by simp)
      have hs := ih xs (fun y hy => hl y (by simp [hy]))
      simp only [List.take, List.sum_cons]
      rw [Nat.cast_succ, add_mul, one_mul, add_comm _ a]
      exact add_le_add hx hs

theorem top_scaled (l : List ℝ) (m : ℕ) (hn : ∀ x ∈ l, 0 ≤ x) :
    topSum l m ≤ (m : ℝ) * topSum l 1 := by
  let r := ((l : Multiset ℝ).sort (· ≤ ·)).reverse
  have hp : r.Pairwise (fun a b => b ≤ a) :=
    List.pairwise_reverse.mpr (Multiset.pairwise_sort (l : Multiset ℝ) (· ≤ ·))
  have hr : ∀ x ∈ r, 0 ≤ x := by
    intro x hx
    exact hn x (by simpa [r] using hx)
  change (r.take m).sum ≤ (m : ℝ) * (r.take 1).sum
  cases he : r with
  | nil => simp
  | cons x xs =>
    rw [he] at hp hr
    have hx := hr x (by simp)
    have hs : ∀ y ∈ x :: xs, y ≤ x := by
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · exact h.le
      · exact (List.pairwise_cons.mp hp).1 y h
    simpa using take_le m (x :: xs) x hx hs

theorem constant_bound {A : Matrix (Fin d) (Fin d) ℂ}
    {X Y : Matrix (Fin d) (Fin k) ℂ}
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (oX : Xᴴ * X = 1) (oY : Yᴴ * Y = 1) {m : ℕ} (hm : m ≤ k)
    (hc : ConstantPrefix A X Y hA hM m) :
    lhs A X Y hX hY m ≤ rhs A X Y hA hM m := by
  rcases Nat.eq_zero_or_pos m with he | hp
  · exact first_bound d k A X Y hA hX hY hM oX oY m hm (by omega)
  have hb := first_bound d k A X Y hA hX hY hM oX oY 1 (by omega) le_rfl
  have he : rhs A X Y hA hM m = (m : ℝ) * rhs A X Y hA hM 1 := by
    unfold rhs
    rw [Finset.sum_range_one]
    calc
      _ = ∑ _j ∈ Finset.range m, spread A hA 1 * (sines X Y hM).getD 0 0 :=
        Finset.sum_congr rfl (fun j hj => hc j (Finset.mem_range.mp hj))
      _ = _ := by simp
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  unfold lhs
  apply top_scaled
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact abs_nonneg _

theorem fin_list_nat (l : List (Fin k)) : (l : List ℕ) = l.map Fin.val := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change i.val :: (l : List ℕ) = i.val :: l.map Fin.val
    rw [ih]

def OneSignTop {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian) (m : ℕ) : Prop :=
  ∃ I : Finset (Fin k), I.card = m ∧
    (∑ i ∈ I, |delta A X Y hX hY i|) = lhs A X Y hX hY m ∧
    ((∀ i ∈ I, 0 ≤ delta A X Y hX hY i) ∨ (∀ i ∈ I, delta A X Y hX hY i ≤ 0))

def EqualSines {d k : ℕ} (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) : Prop :=
  ∀ j < k, (sines X Y hM).getD j 0 = (sines X Y hM).getD 0 0

end RitzSine

namespace RitzSine.PA
open Module Submodule

variable {d k : ℕ}

abbrev Space (k : ℕ) := Fin k → ℂ

theorem dimInf (S T : Submodule ℂ (Space k)) :
    finrank ℂ S + finrank ℂ T ≤ k + finrank ℂ (S ⊓ T : Submodule ℂ (Space k)) := by
  have h := (S ⊔ T : Submodule ℂ (Space k)).finrank_le
  rw [finrank_pi, Fintype.card_fin] at h
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add_right h _

theorem dimPre (S : Submodule ℂ (Space k)) (R : Space d →ₗ[ℂ] Space k) :
    d + finrank ℂ S ≤ k + finrank ℂ (S.comap R) := by
  have h := (S.mkQ.comp R).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, finrank_pi, Fintype.card_fin] at h
  have h' := S.finrank_quotient_add_finrank
  rw [finrank_pi, Fintype.card_fin] at h'
  have hl := (LinearMap.range (S.mkQ.comp R)).finrank_le
  omega

theorem outside {S T : Submodule ℂ (Space k)} (h : finrank ℂ S < finrank ℂ T) :
    ∃ v ∈ T, v ∉ S := by
  by_contra! he
  exact h.not_ge (Submodule.finrank_mono (show T ≤ S from fun _ => he _))

/-- Add a direction in the next upper flag. If the transported vector is already
in the old space, any independent direction in the next flag will do. -/
theorem growLeft {L F : Submodule ℂ (Space k)} (hL : L ≤ F)
    (hl : finrank ℂ L < finrank ℂ F) {w : Space k} (hw : w ∈ F) :
    ∃ L' : Submodule ℂ (Space k), L ≤ L' ∧ L' ≤ F ∧ w ∈ L' ∧
      finrank ℂ L' = finrank ℂ L + 1 := by
  obtain ⟨u, hu, ho, he⟩ : ∃ u ∈ F, u ∉ L ∧ w ∈ L ⊔ span ℂ {u} := by
    by_cases h : w ∈ L
    · obtain ⟨u, hu, ho⟩ := outside hl
      exact ⟨u, hu, ho, (show L ≤ L ⊔ span ℂ {u} from le_sup_left) h⟩
    · exact ⟨w, hw, h, (show span ℂ {w} ≤ L ⊔ span ℂ {w} from le_sup_right)
        (mem_span_singleton_self _)⟩
  exact ⟨_, le_sup_left, sup_le hL ((span_singleton_le_iff_mem _ _).mpr hu), he,
    finrank_sup_span_singleton ho⟩

/-- Choose the deepest terminal flag admitting another vector in E. For deeper
flags the entire intersection with E is already contained in W. -/
theorem growRight (G : Fin k → Submodule ℂ (Space k)) (hg : Antitone G)
    (dg : ∀ j, k - j.val ≤ finrank ℂ (G j))
    (I : Finset (Fin k)) (i : Fin k) (hi : ∀ a ∈ I, a < i)
    (W E : Submodule ℂ (Space k)) (dw : finrank ℂ W = I.card)
    (de : i.val + 1 ≤ finrank ℂ E)
    (hw : ∀ j, (I.filter (j ≤ ·)).card ≤ finrank ℂ (W ⊓ G j : Submodule ℂ (Space k))) :
    ∃ v ∈ E, v ∉ W ∧ ∀ j, ((insert i I).filter (j ≤ ·)).card ≤
      finrank ℂ ((W ⊔ span ℂ {v}) ⊓ G j : Submodule ℂ (Space k)) := by
  classical
  let T := Finset.univ.filter fun j => ∃ v ∈ E, v ∈ G j ∧ v ∉ W
  have hn : T.Nonempty := by
    let z : Fin k := ⟨0, by omega⟩
    have hl : I.card ≤ i.val := by
      rw [← Fin.card_Iio i]
      exact Finset.card_le_card (fun a ha => Finset.mem_Iio.mpr (hi a ha))
    have h0 := dg z
    change k - 0 ≤ _ at h0
    obtain ⟨v, hv, ho⟩ := outside (S := W) (T := E ⊓ G z) (by
      have := dimInf E (G z)
      omega)
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv.1, hv.2, ho⟩⟩
  obtain ⟨v, hv, ht, ho⟩ := (Finset.mem_filter.mp (T.max'_mem hn)).2
  refine ⟨v, hv, ho, fun j => ?_⟩
  have hsub : W ⊓ G j ≤ (W ⊔ span ℂ {v}) ⊓ G j := inf_le_inf_right _ le_sup_left
  by_cases hj : j ≤ i
  · by_cases h : j ≤ T.max' hn
    · have hm : v ∈ (W ⊔ span ℂ {v}) ⊓ G j :=
        ⟨(show span ℂ {v} ≤ W ⊔ span ℂ {v} from le_sup_right)
          (mem_span_singleton_self _), hg h ht⟩
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hsub
        (fun hh => ho (hh hm).1))
      have hh := hw j
      rw [Finset.filter_insert, if_pos hj, Finset.card_insert_of_notMem
        (fun hc => (hi i (Finset.mem_filter.mp hc).1).false)]
      omega
    · have hs : E ⊓ G j ≤ W ⊓ G j := by
        intro u hu
        refine ⟨?_, hu.2⟩
        by_contra ho'
        exact h (Finset.le_max' T j (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, u, hu.1, hu.2, ho'⟩))
      have hc : ((insert i I).filter (j ≤ ·)).card ≤ (Finset.Icc j i).card := by
        apply Finset.card_le_card
        intro a ha
        obtain ⟨ha, hj'⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_Icc.mpr ⟨hj', (Finset.mem_insert.mp ha).elim
          (fun e => e.le) (fun ha' => (hi a ha').le)⟩
      rw [Fin.card_Icc] at hc
      refine le_trans ?_ (Submodule.finrank_mono (hs.trans hsub))
      have := dimInf E (G j)
      have := dg j
      omega
  · rw [Finset.filter_insert, if_neg hj]
    exact (hw j).trans (Submodule.finrank_mono hsub)

/-- Two simultaneous flag conditions for an arbitrary linear map, including
singular maps. All flag indices start at zero. -/
theorem flags (F G : Fin k → Submodule ℂ (Space k)) (hf : Monotone F) (hg : Antitone G)
    (df : ∀ j, j.val + 1 ≤ finrank ℂ (F j)) (dg : ∀ j, k - j.val ≤ finrank ℂ (G j))
    (R : Space k →ₗ[ℂ] Space k) (I : Finset (Fin k)) :
    ∃ L W : Submodule ℂ (Space k), finrank ℂ L = I.card ∧ finrank ℂ W = I.card ∧
      W ≤ L.comap R ∧
      (∀ j, (I.filter (· ≤ j)).card ≤ finrank ℂ (L ⊓ F j : Submodule ℂ (Space k))) ∧
      (∀ j, (I.filter (j ≤ ·)).card ≤ finrank ℂ (W ⊓ G j : Submodule ℂ (Space k))) := by
  induction I using Finset.induction_on_max with
  | empty => exact ⟨⊥, ⊥, by simp, by simp, bot_le, by simp, by simp⟩
  | insert i I hi ih =>
    obtain ⟨L, W, dl, dw, hr, hl, hw⟩ := ih
    have hc : I.card ≤ i.val := by
      rw [← Fin.card_Iio i]
      exact Finset.card_le_card (fun a ha => Finset.mem_Iio.mpr (hi a ha))
    have hne : i ∉ I := fun h => (hi i h).false
    have hli : L ≤ F i := by
      have h := hl i
      rw [Finset.filter_true_of_mem (fun a ha => (hi a ha).le), ← dl] at h
      exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left
        (le_antisymm (Submodule.finrank_mono inf_le_left) h))
    have hi' := df i
    obtain ⟨v, hv, ho, hg'⟩ := growRight G hg dg I i hi W ((F i).comap R) dw
      (by have := dimPre (F i) R; omega) hw
    obtain ⟨L', hs, hs', hv', dl'⟩ := growLeft hli (by omega) (w := R v) hv
    refine ⟨L', W ⊔ span ℂ {v}, ?_, ?_, ?_, ?_, hg'⟩
    · rw [dl', dl, Finset.card_insert_of_notMem hne]
    · rw [finrank_sup_span_singleton ho, dw, Finset.card_insert_of_notMem hne]
    · exact sup_le (hr.trans (comap_mono hs)) ((span_singleton_le_iff_mem _ _).mpr hv')
    · intro j
      by_cases hij : i ≤ j
      · rw [inf_eq_left.mpr (hs'.trans (hf hij)), dl', dl, ← Finset.card_insert_of_notMem hne]
        exact Finset.card_filter_le _ _
      · rw [Finset.filter_insert, if_neg hij]
        exact (hl j).trans (Submodule.finrank_mono (inf_le_inf_right _ hs))

end RitzSine.PA

namespace RitzSine.PA
open Matrix Module

variable {d k m : ℕ}

abbrev Mat (d k : ℕ) := Matrix (Fin d) (Fin k) ℂ

theorem isoMul {X : Mat d k} {J : Mat k m} (ox : Xᴴ * X = 1) (oj : Jᴴ * J = 1) :
    (X * J)ᴴ * (X * J) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, ox, Matrix.one_mul, oj]

theorem isoInj {J : Mat k m} (oj : Jᴴ * J = 1) : Function.Injective J.mulVecLin := by
  refine Function.LeftInverse.injective (g := Jᴴ.mulVecLin) ?_
  intro x
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, oj, one_mulVec]

theorem isoDim {J : Mat k m} (oj : Jᴴ * J = 1) : m ≤ k := by
  simpa [Space, finrank_pi] using LinearMap.finrank_le_finrank_of_injective (isoInj oj)

theorem gram (J : Mat k m) (i j : Fin m) :
    (Jᴴ * J) i j = star (J.col i) ⬝ᵥ J.col j := rfl

theorem isoOfCols {J : Mat k m}
    (h : ∀ i j, star (J.col i) ⬝ᵥ J.col j = if i = j then 1 else 0) : Jᴴ * J = 1 := by
  ext i j
  rw [gram, h, Matrix.one_apply]

theorem isoCols {J : Mat k m} (oj : Jᴴ * J = 1) (i j : Fin m) :
    star (J.col i) ⬝ᵥ J.col j = if i = j then 1 else 0 := by rw [← gram, oj, Matrix.one_apply]

theorem massCol {J : Mat k m} (oj : Jᴴ * J = 1) (i : Fin m) : mass (J.col i) = 1 := by
  apply Complex.ofReal_injective
  rw [mass_dot, isoCols oj, if_pos rfl, Complex.ofReal_one]

theorem isoFrame (L : Submodule ℂ (Space k)) (dl : finrank ℂ L = m) :
    ∃ J : Mat k m, Jᴴ * J = 1 ∧ LinearMap.range J.mulVecLin = L := by
  let e := (WithLp.linearEquiv 2 ℂ (Space k)).symm
  let U := L.map e.toLinearMap
  have du : finrank ℂ U = m := (e.finrank_map_eq L).trans dl
  let b := (stdOrthonormalBasis ℂ U).reindex (finCongr du)
  let J : Mat k m := Matrix.of fun i j => (b j).val i
  have oj : Jᴴ * J = 1 := by
    apply isoOfCols
    intro i j
    rw [dotProduct_comm]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  refine ⟨J, oj, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h : (b i).val ∈ U := (b i).property
    obtain ⟨x, hx, he⟩ := h
    have h' := congrArg e.symm he
    exact (show x = J.col i from h') ▸ hx
  · rw [LinearMap.finrank_range_of_inj (isoInj oj), finrank_pi, Fintype.card_fin, dl]

noncomputable def lam {B : Mat k k} (h : B.IsHermitian) (i : Fin k) :=
  h.eigenvalues (order h.eigenvalues i)

theorem lamAnti {B : Mat k k} (h : B.IsHermitian) : Antitone (lam h) := order_anti _

noncomputable def rq (B : Mat k k) (x : Space k) : ℝ := (star x ⬝ᵥ B *ᵥ x).re

noncomputable def ct (B : Mat k k) (J : Mat k m) : ℝ := (Jᴴ * B * J).trace.re

theorem rqComp (B : Mat k k) (J : Mat k m) (x : Space m) :
    rq (Jᴴ * B * J) x = rq B (J *ᵥ x) := by
  rw [rq, rq, shift_dot, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

theorem ctComp (A : Mat d d) (X : Mat d k) (J : Mat k m) :
    ct (Xᴴ * A * X) J = ct A (X * J) := by
  simp only [ct, conjTranspose_mul, Matrix.mul_assoc]

theorem ctLam {B : Mat k k} (J : Mat k m) (h : (Jᴴ * B * J).IsHermitian) :
    ct B J = ∑ i, lam h i := by
  rw [ct, h.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact (Equiv.sum_comp (order h.eigenvalues) h.eigenvalues).symm

theorem ctCols (B : Mat k k) (J : Mat k m) : ct B J = ∑ i, rq B (J.col i) := by
  unfold ct
  rw [Matrix.mul_assoc, Matrix.trace, Complex.re_sum]
  rfl

theorem ctUnitary (B : Mat k k) (J : Mat k m) {V : Mat m m} (hv : V * Vᴴ = 1) :
    ct B (J * V) = ct B J := by
  rw [← ctComp, ct, Matrix.trace_mul_cycle, hv, Matrix.one_mul, ct]

theorem ctRange (B : Mat k k) {J K : Mat k m} (oj : Jᴴ * J = 1) (ok : Kᴴ * K = 1)
    (h : LinearMap.range K.mulVecLin ≤ LinearMap.range J.mulVecLin) : ct B J = ct B K := by
  let V := Jᴴ * K
  have e : J * V = K := by
    apply Matrix.mulVec_injective
    funext x
    obtain ⟨y, hy⟩ := h (LinearMap.mem_range_self K.mulVecLin x)
    rw [mulVecLin_apply, mulVecLin_apply] at hy
    rw [← mulVec_mulVec, show V = Jᴴ * K from rfl, ← mulVec_mulVec, ← hy,
      mulVec_mulVec y Jᴴ J, oj, one_mulVec]
  have hv : Vᴴ * V = 1 := by
    have h' := congrArg (fun M : Mat k m => Mᴴ * M) e
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, oj, Matrix.one_mul, ok] at h'
    exact h'
  exact (ctUnitary B J (mul_eq_one_comm.mp hv)).symm.trans (congrArg (ct B) e)

/-- The subspace on which the specified ordered spectral coordinates vanish. -/
noncomputable def vanish {B : Mat k k} (h : B.IsHermitian) (s : Finset (Fin k)) :
    Submodule ℂ (Space k) :=
  LinearMap.ker (LinearMap.pi (fun j : s =>
    (LinearMap.proj (order h.eigenvalues j.val)).comp (ev h)ᴴ.mulVecLin))

theorem memVan {B : Mat k k} (h : B.IsHermitian) (s : Finset (Fin k)) (x : Space k) :
    x ∈ vanish h s ↔ ∀ j ∈ s, ((ev h)ᴴ *ᵥ x) (order h.eigenvalues j) = 0 := by
  rw [vanish, LinearMap.mem_ker, funext_iff]
  exact ⟨fun e j hj => e ⟨j, hj⟩, fun he j => he j.val j.property⟩

theorem dimVan {B : Mat k k} (h : B.IsHermitian) (s : Finset (Fin k)) :
    k ≤ s.card + finrank ℂ (vanish h s) := by
  let f : Space k →ₗ[ℂ] (s → ℂ) := LinearMap.pi (fun j : s =>
    (LinearMap.proj (order h.eigenvalues j.val)).comp (ev h)ᴴ.mulVecLin)
  have he := f.finrank_range_add_finrank_ker
  have hl := (LinearMap.range f).finrank_le
  rw [finrank_pi, Fintype.card_fin] at he
  rw [finrank_pi, Fintype.card_coe] at hl
  exact he.ge.trans (Nat.add_le_add_right hl _)

noncomputable def high {B : Mat k k} (h : B.IsHermitian) (i : Fin k) := vanish h (Finset.Ioi i)
noncomputable def low {B : Mat k k} (h : B.IsHermitian) (i : Fin k) := vanish h (Finset.Iio i)

theorem dimHigh {B : Mat k k} (h : B.IsHermitian) (i : Fin k) :
    i.val + 1 ≤ finrank ℂ (high h i) := by
  have := dimVan h (Finset.Ioi i)
  rw [Fin.card_Ioi] at this
  unfold high
  omega

theorem dimLow {B : Mat k k} (h : B.IsHermitian) (i : Fin k) :
    k - i.val ≤ finrank ℂ (low h i) := by
  have := dimVan h (Finset.Iio i)
  rw [Fin.card_Iio] at this
  unfold low
  omega

theorem highMono {B : Mat k k} (h : B.IsHermitian) : Monotone (high h) := by
  intro i j hij x hx
  exact (memVan h _ _).mpr (fun l hl => (memVan h _ _).mp hx l
    (Finset.mem_Ioi.mpr (lt_of_le_of_lt hij (Finset.mem_Ioi.mp hl))))

theorem lowAnti {B : Mat k k} (h : B.IsHermitian) : Antitone (low h) := by
  intro i j hij x hx
  exact (memVan h _ _).mpr (fun l hl => (memVan h _ _).mp hx l
    (Finset.mem_Iio.mpr (lt_of_lt_of_le (Finset.mem_Iio.mp hl) hij)))

theorem highRq {B : Mat k k} (h : B.IsHermitian) (i : Fin k) {x : Space k}
    (hx : x ∈ high h i) (hm : mass x = 1) : lam h i ≤ rq B x := by
  rw [rq, spectral_dot h, Complex.ofReal_re]
  apply le_avg ((mass_iso (coiso h) _).trans hm)
  intro a ha
  obtain ⟨j, rfl⟩ := (order h.eigenvalues).surjective a
  exact lamAnti h (show j ≤ i from le_of_not_gt fun hj =>
    ha ((memVan h _ _).mp hx j (Finset.mem_Ioi.mpr hj)))

theorem lowRq {B : Mat k k} (h : B.IsHermitian) (i : Fin k) {x : Space k}
    (hx : x ∈ low h i) (hm : mass x = 1) : rq B x ≤ lam h i := by
  rw [rq, spectral_dot h, Complex.ofReal_re]
  apply avg_le ((mass_iso (coiso h) _).trans hm)
  intro a ha
  obtain ⟨j, rfl⟩ := (order h.eigenvalues).surjective a
  exact lamAnti h (show i ≤ j from le_of_not_gt fun hj =>
    ha ((memVan h _ _).mp hx j (Finset.mem_Iio.mpr hj)))

end RitzSine.PA

namespace RitzSine.PA
open Matrix Module

variable {d k m : ℕ}

theorem meet {U V : Submodule ℂ (Space k)} (h : k < finrank ℂ U + finrank ℂ V) :
    ∃ x ∈ U, x ∈ V ∧ mass x = 1 := by
  obtain ⟨x, hx, hn⟩ := outside (S := ⊥) (T := U ⊓ V) (by
    rw [finrank_bot]
    have := dimInf U V
    omega)
  obtain ⟨a, ha⟩ := normed (show x ≠ 0 from hn)
  exact ⟨_, U.smul_mem a hx.1, V.smul_mem a hx.2, ha⟩

theorem meetCount {a b i n : ℕ} (ha : i + 1 ≤ a) (hb : n - i ≤ b) : n < a + b := by
  omega

theorem preCount {a b i n l : ℕ} (ha : n - i ≤ a) (hb : l + a ≤ n + b) : l - i ≤ b := by
  omega

theorem revCount {a b i n l : ℕ} (hi : i < l) (ha : n - (i + 1) + 1 ≤ a)
    (hb : l + a ≤ n + b) : l - (i + 1) + 1 ≤ b := by
  omega

theorem highLow {B : Mat k k} (h : B.IsHermitian) {J : Mat k m} (oj : Jᴴ * J = 1)
    (hc : (Jᴴ * B * J).IsHermitian) (i : Fin k) (j : Fin m)
    (hd : j.val + 1 ≤ finrank ℂ ((high h i).comap J.mulVecLin)) :
    lam h i ≤ lam hc j := by
  obtain ⟨x, hx, hx', hm⟩ := meet (U := (high h i).comap J.mulVecLin) (V := low hc j)
    (meetCount hd (dimLow hc j))
  have he := highRq h i (x := J *ᵥ x) hx ((mass_iso oj x).trans hm)
  rw [← rqComp] at he
  exact he.trans (lowRq hc j hx' hm)

theorem lowHigh {B : Mat k k} (h : B.IsHermitian) {J : Mat k m} (oj : Jᴴ * J = 1)
    (hc : (Jᴴ * B * J).IsHermitian) (i : Fin k) (j : Fin m)
    (hd : m - j.val ≤ finrank ℂ ((low h i).comap J.mulVecLin)) :
    lam hc j ≤ lam h i := by
  obtain ⟨x, hx, hx', hm⟩ := meet (U := (low h i).comap J.mulVecLin) (V := high hc j)
    (by rw [Nat.add_comm]; exact meetCount (dimHigh hc j) hd)
  have he := lowRq h i (x := J *ᵥ x) hx ((mass_iso oj x).trans hm)
  rw [← rqComp] at he
  exact (highRq hc j hx' hm).trans he

/-- Compare both ends of a compression to the corresponding ends of the full spectrum. -/
theorem interlace {B : Mat k k} (h : B.IsHermitian) {J : Mat k m} (oj : Jᴴ * J = 1)
    (hc : (Jᴴ * B * J).IsHermitian) (j : Fin m) :
    lam hc j ≤ lam h (j.castLE (isoDim oj)) ∧
      lam h (j.castLE (isoDim oj)).rev ≤ lam hc j.rev := by
  let i := j.castLE (isoDim oj)
  constructor
  · apply lowHigh h oj
    exact preCount (dimLow h i) (dimPre (low h i) J.mulVecLin)
  · apply highLow h oj
    exact revCount j.isLt (dimHigh h i.rev) (dimPre (high h i.rev) J.mulVecLin)

theorem sumSel (I : Finset (Fin k)) (h : I.card = m) (f : Fin k → ℝ) :
    ∑ i ∈ I, f i = ∑ j, f (I.orderEmbOfFin h j) := by
  exact (congrArg (fun s => ∑ i ∈ s, f i) (I.map_orderEmbOfFin_univ h).symm).trans
    (Finset.sum_map _ _ _)

/-- A transported comparison for a set of ordered eigenvalue differences.
Both selected spaces have dimension m and R maps the right one into the left. -/
theorem compareTrace {B D : Mat k k} (hb : B.IsHermitian) (hd : D.IsHermitian)
    (R : Mat k k) (I : Finset (Fin k)) (hi : I.card = m) :
    ∃ J K : Mat k m, Jᴴ * J = 1 ∧ Kᴴ * K = 1 ∧
      (∀ v, R *ᵥ (K *ᵥ v) ∈ LinearMap.range J.mulVecLin) ∧
      (∑ i ∈ I, (lam hb i - lam hd i)) ≤ ct B J - ct D K := by
  obtain ⟨L, W, dl, dw, hr, hl, hw⟩ := flags (high hb) (low hd)
    (highMono hb) (lowAnti hd) (dimHigh hb) (dimLow hd) R.mulVecLin I
  obtain ⟨J, oj, ej⟩ := isoFrame L (dl.trans hi)
  obtain ⟨K, ok, ek⟩ := isoFrame W (dw.trans hi)
  refine ⟨J, K, oj, ok, ?_, ?_⟩
  · intro v
    rw [ej]
    apply hr
    rw [← ek]
    exact LinearMap.mem_range_self K.mulVecLin v
  let a := I.orderEmbOfFin hi
  have hj := isHermitian_conjTranspose_mul_mul J hb
  have hk := isHermitian_conjTranspose_mul_mul K hd
  rw [sumSel I hi, ctLam J hj, ctLam K hk, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => sub_le_sub (highLow hb oj hj (a j) j ?_)
    (lowHigh hd ok hk (a j) j ?_)
  · have hc : j.val + 1 ≤ (I.filter (· ≤ a j)).card := by
      rw [← Fin.card_Iic j, ← Finset.card_map (f := a.toEmbedding)]
      apply Finset.card_le_card
      intro i he
      obtain ⟨l, hl', rfl⟩ := Finset.mem_map.mp he
      exact Finset.mem_filter.mpr ⟨I.orderEmbOfFin_mem hi l, a.monotone (Finset.mem_Iic.mp hl')⟩
    have he := hc.trans (hl (a j))
    rw [← ej, ← Submodule.map_comap_eq] at he
    exact he.trans (Submodule.finrank_map_le _ _)
  · have hc : m - j.val ≤ (I.filter (a j ≤ ·)).card := by
      rw [← Fin.card_Ici j, ← Finset.card_map (f := a.toEmbedding)]
      apply Finset.card_le_card
      intro i he
      obtain ⟨l, hl', rfl⟩ := Finset.mem_map.mp he
      exact Finset.mem_filter.mpr ⟨I.orderEmbOfFin_mem hi l, a.monotone (Finset.mem_Ici.mp hl')⟩
    have he := hc.trans (hw (a j))
    rw [← ek, ← Submodule.map_comap_eq] at he
    exact he.trans (Submodule.finrank_map_le _ _)

theorem upperTrace {B : Mat k k} (hb : B.IsHermitian) {J : Mat k m}
    (oj : Jᴴ * J = 1) : ct B J ≤ ∑ i : Fin m, lam hb (i.castLE (isoDim oj)) := by
  have hc := isHermitian_conjTranspose_mul_mul J hb
  rw [ctLam J hc]
  exact Finset.sum_le_sum fun i _ => (interlace hb oj hc i).1

theorem lowerTrace {B : Mat k k} (hb : B.IsHermitian) {J : Mat k m}
    (oj : Jᴴ * J = 1) : (∑ i : Fin m, lam hb (i.castLE (isoDim oj)).rev) ≤ ct B J := by
  have hc := isHermitian_conjTranspose_mul_mul J hb
  rw [ctLam J hc, ← Equiv.sum_comp Fin.revPerm (lam hc)]
  exact Finset.sum_le_sum fun i _ => (interlace hb oj hc i).2

theorem ctSub (B D : Mat k k) (J : Mat k m) : ct (B - D) J = ct B J - ct D J := by
  simp only [ct, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

theorem commonTrace {B D : Mat k k} (hb : B.IsHermitian) (hd : D.IsHermitian)
    (I : Finset (Fin k)) (hi : I.card = m) :
    ∃ J : Mat k m, Jᴴ * J = 1 ∧ (∑ i ∈ I, (lam hb i - lam hd i)) ≤ ct (B - D) J := by
  obtain ⟨J, K, oj, ok, hr, ht⟩ := compareTrace hb hd 1 I hi
  have he : LinearMap.range K.mulVecLin ≤ LinearMap.range J.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    simpa only [mulVecLin_apply, one_mulVec] using hr v
  rw [← ctRange D oj ok he, ← ctSub] at ht
  exact ⟨J, oj, ht⟩

end RitzSine.PA

namespace RitzSine.PA
open Matrix

variable {d k m : ℕ}

noncomputable def cols (X : Mat d k) (p : Fin m → Fin k) : Mat d m :=
  Matrix.of fun i j => X i (p j)

theorem colMul (X : Mat d k) (J : Mat k m) (i : Fin m) :
    (X * J).col i = X *ᵥ J.col i := rfl

theorem isoSelect {X : Mat d k} (ox : Xᴴ * X = 1) {p : Fin m → Fin k}
    (hp : Function.Injective p) : (cols X p)ᴴ * cols X p = 1 := by
  apply isoOfCols
  intro i j
  change star (X.col (p i)) ⬝ᵥ X.col (p j) = _
  simp only [isoCols ox, hp.eq_iff]

theorem evCol {B : Mat k k} (h : B.IsHermitian) (i : Fin k) :
    B *ᵥ (ev h).col i = (h.eigenvalues i : ℂ) • (ev h).col i :=
  h.mulVec_eigenvectorBasis i

theorem rqEv {B : Mat k k} (h : B.IsHermitian) (i : Fin k) :
    rq B ((ev h).col (order h.eigenvalues i)) = lam h i := by
  rw [rq, evCol h, dotProduct_smul, isoCols (ev_iso h), if_pos rfl, smul_eq_mul,
    mul_one, Complex.ofReal_re]
  rfl

/-- Complete the normalized nonzero vectors to a unitary frame, retaining
the original indices and allowing zero scale factors. -/
theorem extendScaled (v : Fin k → Space k) (c : Fin k → ℝ)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then (c i : ℂ) ^ 2 else 0) :
    ∃ U : Mat k k, Uᴴ * U = 1 ∧ ∀ i, v i = (c i : ℂ) • U.col i := by
  let s : Set (Fin k) := {i | c i ≠ 0}
  let w : Fin k → EuclideanSpace ℂ (Fin k) := fun i => WithLp.toLp 2 ((c i : ℂ)⁻¹ • v i)
  have hw : Orthonormal ℂ (s.domRestrict w) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    change ((c j.val : ℂ)⁻¹ • v j.val) ⬝ᵥ star ((c i.val : ℂ)⁻¹ • v i.val) = _
    rw [dotProduct_comm, star_smul, smul_dotProduct, dotProduct_smul, hv, star_inv₀,
      Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul]
    by_cases e : i = j
    · subst j
      have hi : (c i.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr i.property
      rw [if_pos rfl, if_pos rfl]
      field_simp
    · have he : i.val ≠ j.val := fun h => e (Subtype.ext h)
      rw [if_neg he, if_neg e, mul_zero, mul_zero]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℂ (EuclideanSpace ℂ (Fin k)) = Fintype.card (Fin k)) hw
  let U : Mat k k := Matrix.of fun l i => b i l
  refine ⟨U, isoOfCols ?_, fun i => ?_⟩
  · intro i j
    rw [dotProduct_comm]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  · by_cases h : c i = 0
    · have hm : mass (v i) = 0 := by
        apply Complex.ofReal_injective
        rw [mass_dot, hv, if_pos rfl, h]
        simp
      have he : v i = 0 := by
        by_contra hn
        obtain ⟨a, ha⟩ := normed hn
        simp only [mass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum] at ha
        rw [← mass, hm, mul_zero] at ha
        exact zero_ne_one ha
      rw [he, h, Complex.ofReal_zero, zero_smul]
    · have he : U.col i = (c i : ℂ)⁻¹ • v i := congrArg WithLp.ofLp (hb i h)
      rw [he, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr h)]

noncomputable def cosines {T : Mat k k} (h : (Tᴴ * T).IsHermitian) (i : Fin k) :=
  Real.sqrt (lam h i.rev)

theorem cosSq {T : Mat k k} (h : (Tᴴ * T).IsHermitian) (i : Fin k) :
    cosines h i ^ 2 = lam h i.rev := by
  apply Real.sq_sqrt
  have he : lam h i.rev = mass (T *ᵥ (ev h).col (order h.eigenvalues i.rev)) := by
    rw [← rqEv h, rq, ← mulVec_mulVec, ← shift_dot, ← mass_dot, Complex.ofReal_re]
  rw [he]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Principal bases in increasing order of cosine. The right frame consists
of eigenvectors of the Gram square. -/
theorem paired {X Y : Mat d k} (h : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) :
    ∃ U V : Mat k k, Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      ∀ i j, star ((X * U).col i) ⬝ᵥ (Y * V).col j =
        if i = j then (cosines h i : ℂ) else 0 := by
  let T := Xᴴ * Y
  let p := fun i : Fin k => order h.eigenvalues i.rev
  let V := cols (ev h) p
  have ov : Vᴴ * V = 1 := isoSelect (ev_iso h) ((order h.eigenvalues).injective.comp Fin.rev_injective)
  have hv (i j : Fin k) : star (T *ᵥ V.col i) ⬝ᵥ (T *ᵥ V.col j) =
      if i = j then (cosines h i : ℂ) ^ 2 else 0 := by
    have he : (Tᴴ * T) *ᵥ V.col j = (lam h j.rev : ℂ) • V.col j := evCol h (p j)
    rw [shift_dot, mulVec_mulVec, he, dotProduct_smul, isoCols ov, smul_eq_mul]
    by_cases e : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl, mul_one, ← Complex.ofReal_pow, cosSq]
    · rw [if_neg e, if_neg e, mul_zero]
  obtain ⟨U, ou, hu⟩ := extendScaled _ _ hv
  refine ⟨U, V, ou, ov, fun i j => ?_⟩
  rw [colMul, colMul, shift_dot, mulVec_mulVec]
  change star (U.col i) ⬝ᵥ T *ᵥ V.col j = _
  rw [hu j, dotProduct_smul, isoCols ou, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij]

noncomputable def sint (c : ℝ) := Real.sqrt (1 - c ^ 2)

theorem sinEntry {X Y : Mat d k} (h : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (j : Fin k) :
    (sines X Y h).getD j.val 0 = sint (cosines h j) := by
  rw [sint, cosSq, sines, ordered_list, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_map,
    List.getElem_reverse, List.getElem_map, List.getElem_finRange]
  simp [lam, Fin.rev, Nat.sub_sub, Nat.add_comm]

theorem sinAnti {T : Mat k k} (h : (Tᴴ * T).IsHermitian) :
    Antitone (fun i => sint (cosines h i)) := by
  intro i j hij
  simp only [sint, cosSq]
  exact Real.sqrt_le_sqrt (sub_le_sub le_rfl (lamAnti h (Fin.rev_le_rev.mpr hij)))

theorem cosLe {X Y : Mat d k} (ox : Xᴴ * X = 1) (oy : Yᴴ * Y = 1)
    (h : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (i : Fin k) :
    cosines h i ≤ 1 := by
  obtain ⟨U, V, ou, ov, hp⟩ := paired h
  let x := (X * U).col i
  let y := (Y * V).col i
  have hx := massCol (isoMul ox ou) i
  have hy := massCol (isoMul oy ov) i
  have he : star x ⬝ᵥ y = (cosines h i : ℂ) := (hp i i).trans (if_pos rfl)
  have hn : 0 ≤ mass (x - y) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : mass (x - y) = 2 - 2 * cosines h i := by
    apply Complex.ofReal_injective
    have he' : star y ⬝ᵥ x = (cosines h i : ℂ) := by
      rw [star_dotProduct, he, Complex.star_def, Complex.conj_ofReal]
    rw [mass_dot, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, he, he',
      ← mass_dot, ← mass_dot, show mass x = 1 from hx, show mass y = 1 from hy]
    push_cast
    ring
  linarith

end RitzSine.PA

namespace RitzSine.PA

variable {d m : ℕ}

/-- Subtract the last weight and use induction on the shorter prefix. -/
theorem weightedPrefix (t x y : Fin m → ℝ) (ht : Antitone t) (hn : ∀ i, 0 ≤ t i)
    (hp : ∀ j, (∑ i ∈ Finset.Iic j, x i) ≤ ∑ i ∈ Finset.Iic j, y i) :
    (∑ i, t i * x i) ≤ ∑ i, t i * y i := by
  induction m with
  | zero => simp
  | succ m ih =>
    let l := Fin.last m
    have hall : Finset.Iic l = Finset.univ :=
      Finset.eq_univ_of_forall fun i => Finset.mem_Iic.mpr (Fin.le_last _)
    have h := hp l
    rw [hall] at h
    have hi := ih (fun i => t i.castSucc - t l) (fun i => x i.castSucc) (fun i => y i.castSucc)
      (fun _ _ hij => sub_le_sub (ht (Fin.castSucc_le_castSucc_iff.mpr hij)) le_rfl)
      (fun i => sub_nonneg.mpr (ht (Fin.le_last i.castSucc))) (by
        intro j
        have h' := hp j.castSucc
        rw [← Fin.map_castSuccEmb_Iic, Finset.sum_map, Finset.sum_map] at h'
        exact h')
    have he (z : Fin (m+1) → ℝ) : (∑ i, t i * z i) =
        (∑ i : Fin m, (t i.castSucc - t l) * z i.castSucc) + t l * ∑ i, z i := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [Fin.sum_univ_castSucc (fun i => t i * z i), Fin.sum_univ_castSucc z]
      unfold l
      ring
    rw [he, he]
    exact add_le_add hi (mul_le_mul_of_nonneg_left h (hn _))

theorem weightRow (f w : Fin d → ℝ) (hf : Antitone f) (hn : ∀ j, 0 ≤ f j)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j ≤ 1) (a : Fin d) :
    (∑ j, f j * w j) ≤ f a + ∑ j ∈ Finset.Iic a, (f j - f a) * w j := by
  have hl : (∑ j, (f j - f a) * w j) ≤ ∑ j ∈ Finset.Iic a, (f j - f a) * w j := by
    rw [← Finset.sum_add_sum_compl (Finset.Iic a)]
    apply add_le_of_nonpos_right
    apply Finset.sum_nonpos
    intro j hj
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf
      (le_of_not_ge fun e => Finset.mem_compl.mp hj (Finset.mem_Iic.mpr e)))) (hw _)
  have hb := mul_le_mul_of_nonneg_left hs (hn a)
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hl ⊢
  linarith

/-- A nonnegative rectangular array with row and column sums at most one
can only decrease the pairing of two decreasing nonnegative lists. -/
theorem subWeight (hm : m ≤ d) (t : Fin m → ℝ) (f : Fin d → ℝ) (w : Fin m → Fin d → ℝ)
    (ht : Antitone t) (hn : ∀ i, 0 ≤ t i) (hf : Antitone f) (hp : ∀ j, 0 ≤ f j)
    (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j ≤ 1) (hc : ∀ j, ∑ i, w i j ≤ 1) :
    (∑ i, t i * ∑ j, f j * w i j) ≤ ∑ i, t i * f (i.castLE hm) := by
  apply weightedPrefix _ _ _ ht hn
  intro b
  let a := b.castLE hm
  have h : (∑ i ∈ Finset.Iic b, ∑ j ∈ Finset.Iic a, (f j - f a) * w i j) ≤
      ∑ j ∈ Finset.Iic a, (f j - f a) := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (hf (Finset.mem_Iic.mp hj)))
      ((Finset.sum_le_univ_sum_of_nonneg (fun i => hw i j)).trans (hc j))
  have he (z : Fin d → ℝ) : (∑ j ∈ Finset.Iic a, z j) =
      ∑ i ∈ Finset.Iic b, z (i.castLE hm) := by
    rw [show Finset.Iic a = (Finset.Iic b).map (Fin.castLEEmb hm) from
      (Fin.map_castLEEmb_Iic b hm).symm, Finset.sum_map]
    rfl
  refine le_trans (Finset.sum_le_sum fun i _ => weightRow f (w i) hf hp (hw i) (hr i) a) ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add le_rfl h).trans ?_
  rw [he, Finset.sum_sub_distrib, ← add_sub_assoc, add_sub_cancel_left]

theorem splitColumn {x : Fin d → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hz : ∑ j, x j = 0) (hv : ∑ j, |x j| ≤ 2 * t) :
    (∑ j, max (x j) 0 / t) ≤ 1 := by
  rcases ht.eq_or_lt with he | he
  · simp [← he]
  have ha : (∑ j, max (x j) 0) ≤ t := by
    have h : 2 * (∑ j, max (x j) 0) = (∑ j, |x j|) + ∑ j, x j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rcases le_total (x j) 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, abs_of_nonneg h]; ring
    linarith
  rw [← Finset.sum_div]
  exact (div_le_one he).mpr ha

theorem centeredTerm {a b x t : ℝ} (ht : 0 ≤ t) (hx : t = 0 → x = 0) :
    (a - b) * x ≤ t * (max (a - b) 0 * (max x 0 / t)) +
      t * (max (b - a) 0 * (max (-x) 0 / t)) := by
  rcases ht.eq_or_lt with h | hp
  · simp [hx h.symm]
  have h := hp.ne'
  rw [← mul_div_assoc, mul_div_cancel₀ _ h, ← mul_div_assoc, mul_div_cancel₀ _ h]
  by_cases hx' : 0 ≤ x
  · rw [max_eq_left hx', max_eq_right (neg_nonpos.mpr hx'), mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx'
  · have he := le_of_not_ge hx'
    rw [max_eq_right he, max_eq_left (neg_nonneg.mpr he), mul_zero, zero_add]
    exact le_trans (by exact le_of_eq (by ring) : (a-b)*x ≤ (b-a)*(-x))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (neg_nonneg.mpr he))

theorem centerSum (a : Fin d → ℝ) (b : ℝ) (x : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hz : ∑ j, x j = 0) (hx : ∀ j, t = 0 → x j = 0) :
    (∑ j, a j * x j) ≤ t * (∑ j, max (a j - b) 0 * (max (x j) 0 / t)) +
      t * (∑ j : Fin d, max (b - a j.rev) 0 * (max (-x j.rev) 0 / t)) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => centeredTerm (a := a j) (b := b) ht (hx j))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero, sub_zero] at h
  rw [← Equiv.sum_comp Fin.revPerm (fun j => max (b - a j) 0 * (max (-x j) 0 / t))] at h
  exact h

end RitzSine.PA

namespace RitzSine.PA

variable {d m : ℕ}

noncomputable def width (a : Fin d → ℝ) (j : Fin d) : ℝ :=
  if 2 * (j.val + 1) ≤ d then a j - a j.rev else 0

theorem widthNonneg {a : Fin d → ℝ} (ha : Antitone a) (j : Fin d) : 0 ≤ width a j := by
  unfold width
  split
  · apply sub_nonneg.mpr
    apply ha
    change j.val ≤ d - (j.val + 1)
    omega
  · exact le_rfl

/-- Split the spectrum at a median. The two truncated lists add up to the
spread even for odd dimension and indices beyond the midpoint. -/
theorem medianWidth (a : Fin d → ℝ) (ha : Antitone a) :
    ∃ b : ℝ, ∀ j : Fin d, max (a j - b) 0 + max (b - a j.rev) 0 = width a j := by
  by_cases hd : d = 0
  · subst d
    exact ⟨0, fun j => Fin.elim0 j⟩
  let l : Fin d := ⟨d / 2, by omega⟩
  refine ⟨a l, fun j => ?_⟩
  unfold width
  have : j.rev.val = d - (j.val + 1) := rfl
  have : l.val = d / 2 := rfl
  split
  · have h₁ := ha (show j ≤ l by omega)
    have h₂ := ha (show l ≤ j.rev by omega)
    rw [max_eq_left (sub_nonneg.mpr h₁), max_eq_left (sub_nonneg.mpr h₂)]
    ring
  · have h₁ := ha (show l ≤ j by omega)
    have h₂ := ha (show j.rev ≤ l by omega)
    rw [max_eq_right (sub_nonpos.mpr h₁), max_eq_right (sub_nonpos.mpr h₂), zero_add]

/-- Use the positive and negative parts of each signed column, normalized by t.
The total variation condition makes every column of weight zero vanish. -/
theorem weightBound (hm : m ≤ d) (t : Fin m → ℝ) (a : Fin d → ℝ) (x : Fin m → Fin d → ℝ)
    (ht : Antitone t) (hn : ∀ i, 0 ≤ t i) (ha : Antitone a)
    (hz : ∀ i, ∑ j, x i j = 0) (hv : ∀ i, ∑ j, |x i j| ≤ 2 * t i)
    (hc : ∀ j, ∑ i, |x i j| / t i ≤ 1) :
    (∑ i, ∑ j, a j * x i j) ≤ ∑ i, t i * width a (i.castLE hm) := by
  obtain ⟨b, hb⟩ := medianWidth a ha
  have hx (i : Fin m) (j : Fin d) (he : t i = 0) : x i j = 0 := by
    have h := (Finset.single_le_sum (f := fun l => |x i l|)
      (fun l _ => abs_nonneg _) (Finset.mem_univ j)).trans (hv i)
    rw [he, mul_zero] at h
    exact abs_nonpos_iff.mp h
  have hp := subWeight hm t (fun j => max (a j - b) 0)
    (fun i j => max (x i j) 0 / t i) ht hn
    (fun _ _ h => max_le_max (sub_le_sub (ha h) le_rfl) le_rfl)
    (fun _ => le_max_right _ _) (fun i _ => div_nonneg (le_max_right _ _) (hn i))
    (fun i => splitColumn (hn i) (hz i) (hv i)) (fun j => le_trans
      (Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right
        (max_le (le_abs_self _) (abs_nonneg _)) (hn i)) (hc j))
  have hq := subWeight hm t (fun j => max (b - a j.rev) 0)
    (fun i j => max (-x i j.rev) 0 / t i) ht hn
    (fun _ _ h => max_le_max (sub_le_sub le_rfl (ha (Fin.rev_le_rev.mpr h))) le_rfl)
    (fun _ => le_max_right _ _) (fun i _ => div_nonneg (le_max_right _ _) (hn i))
    (fun i => splitColumn (x := fun j => -x i j.rev) (hn i)
      (by
        rw [Finset.sum_neg_distrib, neg_eq_zero]
        exact (Equiv.sum_comp Fin.revPerm (x i)).trans (hz i))
      (by
        simp only [abs_neg]
        exact (Equiv.sum_comp Fin.revPerm (fun j => |x i j|)).le.trans (hv i)))
    (fun j => le_trans (Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right
      (max_le (neg_le_abs _) (abs_nonneg _)) (hn i)) (hc j.rev))
  refine le_trans (Finset.sum_le_sum fun i _ => centerSum a b (x i) (hn i) (hz i) (hx i)) ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add hp hq).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [← mul_add, hb]

end RitzSine.PA

namespace RitzSine.PA
open Matrix

variable {d m : ℕ}

/-- Bessel inequality for orthogonal vectors allowing zero vectors. The projection
of coordinate l has squared mass equal to its lth entry. -/
theorem besselMass {ι : Type} [Fintype ι] (v : ι → Fin d → ℂ)
    (h : ∀ i j, i ≠ j → star (v i) ⬝ᵥ v j = 0) (l : Fin d) :
    ∑ i, ‖v i l‖ ^ 2 / mass (v i) ≤ 1 := by
  classical
  let a := fun i => star (v i l) / (mass (v i) : ℂ)
  let z := ∑ i, a i • v i
  have ht (i) : (↑(‖v i l‖ ^ 2 / mass (v i)) : ℂ) = a i * v i l := by
    simp only [a, Complex.ofReal_div, sq_star, div_mul_eq_mul_div]
  let r := ∑ i, ‖v i l‖ ^ 2 / mass (v i)
  have hz : (r : ℂ) = z l := by
    simp only [r, z, Complex.ofReal_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ht]
  have he (i) : star (v i) ⬝ᵥ z = a i * (mass (v i) : ℂ) := by
    unfold z
    rw [dotProduct_sum, Finset.sum_eq_single i]
    · rw [dotProduct_smul, smul_eq_mul, mass_dot]
    · intro j _ hij
      rw [dotProduct_smul, h i j hij.symm, smul_zero]
    · simp
  have hm : mass z = r := by
    apply Complex.ofReal_injective
    unfold r
    rw [mass_dot, show star z = ∑ i, star (a i) • star (v i) from by
      simp [z, star_sum], sum_dotProduct, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_dotProduct, he, smul_eq_mul, ht]
    by_cases hi : mass (v i) = 0
    · simp [a, hi]
    have hn : (mass (v i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
    unfold a
    rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
    field_simp
  have hl : ‖z l‖ ^ 2 ≤ mass z :=
    Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
  rw [← hz, Complex.norm_real, Real.norm_eq_abs, sq_abs, hm] at hl
  change r ≤ 1
  nlinarith

end RitzSine.PA

namespace RitzSine.PA
open Matrix

variable {d m : ℕ}

theorem massNN (x : Fin d → ℂ) : 0 ≤ mass x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem absDiff (a b : ℂ) : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a + b‖ * ‖a - b‖ := by
  have he : ‖a‖ ^ 2 - ‖b‖ ^ 2 = ((a + b) * star (a - b)).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im]
    ring
  rw [he]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])

theorem divPair {a b t x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * b = 4 * t ^ 2) :
    x * y / t ≤ x ^ 2 / a + y ^ 2 / b := by
  apply le_of_sq_le_sq _ (by positivity)
  have e : (x * y / t) ^ 2 = 4 * (x ^ 2 / a * (y ^ 2 / b)) := by
    rw [div_pow, mul_pow, div_mul_div_comm, h, div_mul_eq_div_div_swap, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  rw [e]
  nlinarith [sq_nonneg (x ^ 2 / a - y ^ 2 / b)]

theorem plusMinus {x y : Fin d → ℂ} (hx : mass x = 1) (hy : mass y = 1)
    {c : ℝ} (hc : star x ⬝ᵥ y = ↑c) :
    mass (x + y) = 2 + 2*c ∧ mass (x - y) = 2 - 2*c := by
  have hc' : star y ⬝ᵥ x = (c : ℂ) := by
    rw [star_dotProduct, hc, Complex.star_def, Complex.conj_ofReal]
  have xx : star x ⬝ᵥ x = 1 := by rw [← mass_dot, hx, Complex.ofReal_one]
  have yy : star y ⬝ᵥ y = 1 := by rw [← mass_dot, hy, Complex.ofReal_one]
  constructor <;> apply Complex.ofReal_injective <;>
    simp only [mass_dot, star_add, star_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
      dotProduct_sub, hc, hc', xx, yy, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul] <;> norm_num <;> ring

/-- In each principal plane the sum and difference of the two unit vectors
are orthogonal. Their squared masses multiply to four times the squared sine.
Apply Bessel to all these directions together. -/
theorem rowBound (x y : Fin m → Fin d → ℂ) (c : Fin m → ℝ)
    (hx : ∀ i j, star (x i) ⬝ᵥ x j = if i = j then 1 else 0)
    (hy : ∀ i j, star (y i) ⬝ᵥ y j = if i = j then 1 else 0)
    (hc : ∀ i j, star (x i) ⬝ᵥ y j = if i = j then (c i : ℂ) else 0)
    (l : Fin d) : ∑ i, |‖x i l‖ ^ 2 - ‖y i l‖ ^ 2| / Real.sqrt (1 - c i ^ 2) ≤ 1 := by
  let v : Fin m ⊕ Fin m → Fin d → ℂ :=
    Sum.elim (fun i => x i + y i) (fun i => x i - y i)
  have hc' (i j) : star (y i) ⬝ᵥ x j = if i = j then (c i : ℂ) else 0 := by
    rw [star_dotProduct, hc]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  have ho : ∀ i j, i ≠ j → star (v i) ⬝ᵥ v j = 0 := by
    rintro (i | i) (j | j) h <;>
      simp only [v, Sum.elim_inl, Sum.elim_inr, star_add, star_sub, add_dotProduct,
        sub_dotProduct, dotProduct_add, dotProduct_sub, hx, hy, hc, hc'] <;>
      by_cases e : i = j <;> simp [e] at h ⊢ <;> ring
  have h := besselMass v ho l
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib] at h
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  have hxi : mass (x i) = 1 := by
    apply Complex.ofReal_injective
    rw [mass_dot, hx, if_pos rfl, Complex.ofReal_one]
  have hyi : mass (y i) = 1 := by
    apply Complex.ofReal_injective
    rw [mass_dot, hy, if_pos rfl, Complex.ofReal_one]
  obtain ⟨ha, hb⟩ := plusMinus hxi hyi (c := c i) (by rw [hc, if_pos rfl])
  have hn : 0 ≤ 1 - c i ^ 2 := by
    have h' := mul_nonneg (massNN (x i + y i)) (massNN (x i - y i))
    rw [ha, hb] at h'
    nlinarith
  refine (div_le_div_of_nonneg_right (absDiff _ _) (Real.sqrt_nonneg _)).trans ?_
  exact divPair (x := ‖x i l + y i l‖) (y := ‖x i l - y i l‖)
    (massNN (x i + y i)) (massNN (x i - y i)) (by
      change mass (x i + y i) * mass (x i - y i) = _
      rw [ha, hb, Real.sq_sqrt hn]
      ring)

end RitzSine.PA

namespace RitzSine.PA
open Matrix
variable {d m : ℕ}

theorem orient (f : Fin d → ℝ) {x y : Fin d → ℂ} (hx : mass x = 1) (hy : mass y = 1) :
    ∃ z : Fin d → ℝ, (∑ j, z j) = 0 ∧
      (∀ j, |z j| = |‖x j‖ ^ 2 - ‖y j‖ ^ 2|) ∧
      |avg f x - avg f y| = ∑ j, f j * z j := by
  rcases le_total (avg f x) (avg f y) with h | h
  · refine ⟨fun j => ‖y j‖ ^ 2 - ‖x j‖ ^ 2, ?_, fun j => abs_sub_comm _ _, ?_⟩
    · rw [Finset.sum_sub_distrib, ← mass, ← mass, hx, hy, sub_self]
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      simp only [avg, mul_sub, Finset.sum_sub_distrib]
  · refine ⟨fun j => ‖x j‖ ^ 2 - ‖y j‖ ^ 2, ?_, fun j => rfl, ?_⟩
    · rw [Finset.sum_sub_distrib, ← mass, ← mass, hx, hy, sub_self]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      simp only [avg, mul_sub, Finset.sum_sub_distrib]

/-- Choose the sign of each column separately so that its average is nonnegative. -/
theorem pairAvg (hm : m ≤ d) (f : Fin d → ℝ) (hf : Antitone f)
    (x y : Fin m → Fin d → ℂ) (c : Fin m → ℝ)
    (hx : ∀ i j, star (x i) ⬝ᵥ x j = if i = j then 1 else 0)
    (hy : ∀ i j, star (y i) ⬝ᵥ y j = if i = j then 1 else 0)
    (hc : ∀ i j, star (x i) ⬝ᵥ y j = if i = j then (c i : ℂ) else 0)
    (ht : Antitone fun i => Real.sqrt (1 - c i ^ 2)) :
    (∑ i, |avg f (x i) - avg f (y i)|) ≤
      ∑ i, Real.sqrt (1 - c i ^ 2) * width f (i.castLE hm) := by
  have mx (i) : mass (x i) = 1 := by
    apply Complex.ofReal_injective
    rw [mass_dot, hx, if_pos rfl, Complex.ofReal_one]
  have my (i) : mass (y i) = 1 := by
    apply Complex.ofReal_injective
    rw [mass_dot, hy, if_pos rfl, Complex.ofReal_one]
  choose z hz he ha using fun i => orient f (mx i) (my i)
  simp_rw [ha]
  apply weightBound hm _ _ z ht (fun _ => Real.sqrt_nonneg _) hf hz
  · intro i
    simp_rw [he]
    apply variation (mx i) (my i)
    rw [hc, if_pos rfl, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · intro j
    simp_rw [he]
    exact rowBound _ _ _ hx hy hc j

end RitzSine.PA

namespace RitzSine.PA
open Matrix

variable {d k m : ℕ}

noncomputable def coords {A : Mat d d} (h : A.IsHermitian) (x : Space d) : Space d :=
  ((ev h)ᴴ *ᵥ x) ∘ order h.eigenvalues

theorem coordsDot {A : Mat d d} (h : A.IsHermitian) (x y : Space d) :
    star (coords h x) ⬝ᵥ coords h y = star x ⬝ᵥ y := by
  calc
    _ = star ((ev h)ᴴ *ᵥ x) ⬝ᵥ ((ev h)ᴴ *ᵥ y) :=
      Equiv.sum_comp (order h.eigenvalues)
        (fun j => star (((ev h)ᴴ *ᵥ x) j) * (((ev h)ᴴ *ᵥ y) j))
    _ = _ := by rw [shift_dot, mulVec_mulVec, coiso, one_mulVec]

theorem coordsAvg {A : Mat d d} (h : A.IsHermitian) (x : Space d) :
    avg (lam h) (coords h x) = rq A x := by
  rw [rq, spectral_dot h, Complex.ofReal_re]
  exact Equiv.sum_comp (order h.eigenvalues)
    (fun j => h.eigenvalues j * ‖((ev h)ᴴ *ᵥ x) j‖ ^ 2)

theorem widthSpread {A : Mat d d} (h : A.IsHermitian) (i : Fin d) :
    width (lam h) i = spread A h (i.val + 1) := by
  rw [width, spread]
  by_cases he : 2 * (i.val + 1) ≤ d
  · rw [if_pos he, if_pos (by omega), Nat.add_sub_cancel]
    exact congrArg₂ (· - ·) (eigen_get h i).symm (eigen_get h i.rev).symm
  · rw [if_neg he, if_neg (by omega)]

theorem spreadNN {A : Mat d d} (h : A.IsHermitian) (i : Fin m) (hm : m ≤ d) :
    0 ≤ spread A h (i.val + 1) := by
  rw [← show width (lam h) (i.castLE hm) = spread A h (i.val + 1) from widthSpread h _]
  exact widthNonneg (lamAnti h) _

/-- In the ordered eigenbasis of A the two families retain their Gram matrices.
The comparison controls the sum of absolute gaps before taking a trace. -/
theorem pairRq {A : Mat d d} (h : A.IsHermitian) {X Y : Mat d m}
    (ox : Xᴴ * X = 1) (oy : Yᴴ * Y = 1) (c : Fin m → ℝ)
    (hc : ∀ i j, star (X.col i) ⬝ᵥ Y.col j = if i = j then (c i : ℂ) else 0)
    (ht : Antitone fun i => sint (c i)) :
    (∑ i, |rq A (X.col i) - rq A (Y.col i)|) ≤
      ∑ i : Fin m, spread A h (i.val + 1) * sint (c i) := by
  have hb := pairAvg (isoDim ox) (lam h) (lamAnti h)
    (fun i => coords h (X.col i)) (fun i => coords h (Y.col i)) c
    (fun i j => (coordsDot h _ _).trans (isoCols ox i j))
    (fun i j => (coordsDot h _ _).trans (isoCols oy i j))
    (fun i j => (coordsDot h _ _).trans (hc i j)) ht
  simp only [coordsAvg, widthSpread, Fin.val_castLE] at hb
  exact hb.trans (Finset.sum_le_sum fun i _ => (mul_comm _ _).le)

theorem traceBound {A : Mat d d} (h : A.IsHermitian) {X Y : Mat d m}
    (ox : Xᴴ * X = 1) (oy : Yᴴ * Y = 1) (g : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) :
    ct A X - ct A Y ≤ ∑ i : Fin m, spread A h (i.val + 1) * sint (cosines g i) := by
  obtain ⟨U, V, ou, ov, e⟩ := paired g
  have hu : U * Uᴴ = 1 := mul_eq_one_comm.mp ou
  have hv : V * Vᴴ = 1 := mul_eq_one_comm.mp ov
  rw [← ctUnitary A X hu, ← ctUnitary A Y hv, ctCols, ctCols, ← Finset.sum_sub_distrib]
  exact (Finset.sum_le_sum fun i _ => le_abs_self _).trans
    (pairRq h (isoMul ox ou) (isoMul oy ov) _ e (sinAnti g))

/-- The projected right frame lies in the selected left space. Thus inserting
the left projection into the smaller Gram matrix does not change it. -/
theorem gramComp {T : Mat k k} {J K : Mat k m} (oj : Jᴴ * J = 1)
    (hr : ∀ v, T *ᵥ (K *ᵥ v) ∈ LinearMap.range J.mulVecLin) :
    (Jᴴ * T * K)ᴴ * (Jᴴ * T * K) = Kᴴ * (Tᴴ * T) * K := by
  have he : J * (Jᴴ * (T * K)) = T * K := by
    apply Matrix.mulVec_injective
    funext v
    obtain ⟨u, hu⟩ := hr v
    rw [mulVecLin_apply] at hu
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← hu,
      mulVec_mulVec u Jᴴ J, oj, one_mulVec]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, he]

theorem lamEq {B D : Mat k k} (hb : B.IsHermitian) (hd : D.IsHermitian)
    (he : B.charpoly = D.charpoly) : lam hb = lam hd := by
  unfold lam
  rw [(Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hb hd).mpr he]

theorem subAngle {X Y : Mat d k} (h : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    {J K : Mat k m} (oj : Jᴴ * J = 1) (ok : Kᴴ * K = 1)
    (hr : ∀ v, (Xᴴ * Y) *ᵥ (K *ᵥ v) ∈ LinearMap.range J.mulVecLin)
    (g : (((X * J)ᴴ * (Y * K))ᴴ * ((X * J)ᴴ * (Y * K))).IsHermitian)
    (i : Fin m) : sint (cosines g i) ≤ (sines X Y h).getD i.val 0 := by
  have hc := isHermitian_conjTranspose_mul_mul K h
  have he : (X * J)ᴴ * (Y * K) = Jᴴ * (Xᴴ * Y) * K := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hl := lamEq g hc (by rw [he, gramComp oj hr])
  have hs : (sines X Y h).getD i.val 0 = sint (cosines h (i.castLE (isoDim ok))) :=
    sinEntry h (i.castLE (isoDim ok))
  rw [hs, sint, sint, cosSq, cosSq, hl]
  exact Real.sqrt_le_sqrt (sub_le_sub le_rfl (interlace h ok hc i).2)

theorem rhsFin {A : Mat d d} {X Y : Mat d k} (h : A.IsHermitian)
    (g : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (m : ℕ) :
    rhs A X Y h g m = ∑ j : Fin m, spread A h (j.val + 1) * (sines X Y g).getD j.val 0 :=
  Finset.sum_range (fun j => spread A h (j + 1) * (sines X Y g).getD j 0)

/-- The chosen set is arbitrary. Maximization is needed only in the next step. -/
theorem signedSum {A : Mat d d} {X Y : Mat d k} (h : A.IsHermitian)
    (hx : (Xᴴ * A * X).IsHermitian) (hy : (Yᴴ * A * Y).IsHermitian)
    (g : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (ox : Xᴴ * X = 1) (oy : Yᴴ * Y = 1) (I : Finset (Fin k)) (hi : I.card = m) :
    (∑ i ∈ I, delta A X Y hx hy i) ≤ rhs A X Y h g m := by
  obtain ⟨J, K, oj, ok, hr, ht⟩ := compareTrace hx hy (Xᴴ * Y) I hi
  rw [ctComp, ctComp] at ht
  have gc := isHermitian_conjTranspose_mul_self ((X * J)ᴴ * (Y * K))
  simp only [delta, eigen_get, rhsFin]
  refine ht.trans ((traceBound h (isoMul ox oj) (isoMul oy ok) gc).trans ?_)
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (subAngle g oj ok hr gc i)
    (spreadNN h i (isoDim (isoMul ox oj)))

theorem swapRhs {A : Mat d d} {X Y : Mat d k} (h : A.IsHermitian)
    (g : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (g' : ((Yᴴ * X)ᴴ * (Yᴴ * X)).IsHermitian)
    (m : ℕ) : rhs A Y X h g' m = rhs A X Y h g m := by
  have he : g'.eigenvalues = g.eigenvalues := by
    apply (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr
    rw [Matrix.charpoly_mul_comm, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [rhs, sines, he]

theorem oneSign {A : Mat d d} {X Y : Mat d k} (h : A.IsHermitian)
    (hx : (Xᴴ * A * X).IsHermitian) (hy : (Yᴴ * A * Y).IsHermitian)
    (g : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (ox : Xᴴ * X = 1) (oy : Yᴴ * Y = 1) (hs : OneSignTop A X Y hx hy m) :
    lhs A X Y hx hy m ≤ rhs A X Y h g m := by
  obtain ⟨I, hi, he, hp | hn⟩ := hs
  · rw [← he]
    exact le_trans (Finset.sum_le_sum fun i hi' => (abs_of_nonneg (hp i hi')).le)
      (signedSum h hx hy g ox oy I hi)
  · have g' := isHermitian_conjTranspose_mul_self (Yᴴ * X)
    rw [← he, ← swapRhs h g g']
    refine le_trans (Finset.sum_le_sum fun i hi' => ?_) (signedSum h hy hx g' oy ox I hi)
    rw [abs_of_nonpos (hn i hi'), delta, neg_sub, delta]

end RitzSine.PA

namespace RitzSine.PA
open Matrix

variable {d k m : ℕ}

theorem topSet (f : Fin k → ℝ) (hm : m ≤ k) :
    ∃ I : Finset (Fin k), I.card = m ∧ (∑ i ∈ I, f i) = topSum ((List.finRange k).map f) m := by
  let p := (Fin.castLEEmb hm).trans (order f).toEmbedding
  have he : (↑((List.finRange k).map f) : Multiset ℝ) = Finset.univ.val.map f := by
    rw [Fin.univ_val_map, List.ofFn_eq_map]
  have ht : (((List.finRange k).map (f ∘ order f)).take m) =
      List.ofFn (fun i => f (p i)) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hm]
    · intro j h h'
      rw [List.getElem_take, List.getElem_map, List.getElem_finRange, List.getElem_ofFn]
      rfl
  refine ⟨Finset.univ.map p, by simp, ?_⟩
  rw [topSum, he, ordered_list, List.reverse_reverse, ht, Fin.sum_ofFn, Finset.sum_map]

theorem signedTraces {B D : Mat k k} (hb : B.IsHermitian) (hd : D.IsHermitian)
    (I : Finset (Fin k)) :
    ∃ (p q : ℕ) (J : Mat k p) (K : Mat k q), p + q = I.card ∧ Jᴴ * J = 1 ∧ Kᴴ * K = 1 ∧
      (∑ i ∈ I, |lam hb i - lam hd i|) ≤ ct (B - D) J - ct (B - D) K := by
  let P := fun i => 0 ≤ lam hb i - lam hd i
  obtain ⟨J, oj, hj⟩ := commonTrace hb hd (I.filter P) rfl
  obtain ⟨K, ok, hk⟩ := commonTrace hd hb (I.filter fun i => ¬ P i) rfl
  refine ⟨_, _, J, K, Finset.card_filter_add_card_filter_not P, oj, ok, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not I P]
  rw [ctSub] at hk
  rw [ctSub B D K, sub_eq_add_neg _ (ct B K - ct D K), neg_sub]
  refine add_le_add ?_ ?_
  · refine le_trans (Finset.sum_le_sum fun i hi => ?_) hj
    exact (abs_of_nonneg (Finset.mem_filter.mp hi).2).le
  · refine le_trans (Finset.sum_le_sum fun i hi => ?_) hk
    have hn : ¬ P i := (Finset.mem_filter.mp hi).2
    rw [abs_of_nonpos (show lam hb i - lam hd i ≤ 0 from le_of_not_ge hn), neg_sub]

/-- The top p and bottom q eigenvectors of the same Hermitian matrix give an
orthonormal family of size p + q. This uses only p + q ≤ k. -/
theorem traceEnds {H : Mat k k} (hh : H.IsHermitian) {p q : ℕ}
    {J : Mat k p} {K : Mat k q} (oj : Jᴴ * J = 1) (ok : Kᴴ * K = 1)
    (hm : m ≤ k) (he : p + q = m) :
    ∃ a : Fin m → Fin k, Function.Injective a ∧ ct H J - ct H K ≤ ∑ i, |lam hh (a i)| := by
  subst m
  let u : Fin p → Fin k := Fin.castLE (isoDim oj)
  let v : Fin q → Fin k := fun i => (i.castLE (isoDim ok)).rev
  have hu : Function.Injective u := (Fin.castLEEmb (isoDim oj)).injective
  have hv : Function.Injective v := Fin.rev_injective.comp (Fin.castLEEmb (isoDim ok)).injective
  have huv : ∀ i j, u i ≠ v j := by
    intro i j h
    have he : i.val = k - (j.val + 1) := congrArg Fin.val h
    omega
  refine ⟨Fin.append u v, Fin.append_injective_iff.mpr ⟨hu, hv, huv⟩, ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  refine (sub_le_sub (upperTrace hh oj) (lowerTrace hh ok)).trans ?_
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact add_le_add (Finset.sum_le_sum fun _ _ => le_abs_self _)
    (Finset.sum_le_sum fun _ _ => neg_le_abs _)

/-- Use the identity transport separately on the two signs. The two resulting
frames need not be orthogonal to each other. Interlacing against B − D
replaces them by disjoint parts of a single eigenbasis. -/
theorem absCompare {B D : Mat k k} (hb : B.IsHermitian) (hd : D.IsHermitian)
    (I : Finset (Fin k)) (hi : I.card = m) (hm : m ≤ k) :
    ∃ J : Mat k m, Jᴴ * J = 1 ∧
      (∑ i ∈ I, |lam hb i - lam hd i|) ≤ ∑ i, |rq B (J.col i) - rq D (J.col i)| := by
  obtain ⟨p, q, J, K, he, oj, ok, ht⟩ := signedTraces hb hd I
  have hh := hb.sub hd
  obtain ⟨a, ha, he'⟩ := traceEnds hh oj ok hm (he.trans hi)
  let b := order hh.eigenvalues ∘ a
  refine ⟨cols (ev hh) b, isoSelect (ev_iso hh) ((order hh.eigenvalues).injective.comp ha),
    ht.trans (he'.trans (Finset.sum_le_sum fun i _ => ?_))⟩
  rw [← rqEv hh]
  change |rq (B - D) ((ev hh).col (b i))| ≤
    |rq B ((ev hh).col (b i)) - rq D ((ev hh).col (b i))|
  simp only [rq, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, le_refl]

theorem equalCos {X Y : Mat d k} (g : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (ox : Xᴴ * X = 1) (oy : Yᴴ * Y = 1) (hs : EqualSines X Y g)
    (i j : Fin k) : cosines g i = cosines g j := by
  have he : sint (cosines g i) = sint (cosines g j) := by
    rw [← sinEntry g i, ← sinEntry g j, hs _ i.isLt, hs _ j.isLt]
  have hn (l : Fin k) : 0 ≤ cosines g l := Real.sqrt_nonneg _
  have hp (l : Fin k) : 0 ≤ 1 - cosines g l ^ 2 :=
    sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (hn l) (cosLe ox oy g l) 2)
  have hsq := (Real.sqrt_inj (hp i) (hp j)).mp he
  exact (sq_eq_sq₀ (hn i) (hn j)).mp (by linarith)

theorem commonGram {X Y : Mat d k} {c : ℝ}
    (h : ∀ i j, star (X.col i) ⬝ᵥ Y.col j = if i = j then (c : ℂ) else 0)
    {J : Mat k m} (oj : Jᴴ * J = 1) (i j : Fin m) :
    star ((X * J).col i) ⬝ᵥ (Y * J).col j = if i = j then (c : ℂ) else 0 := by
  have he : Xᴴ * Y = (c : ℂ) • (1 : Mat k k) := by
    ext a b
    change star (X.col a) ⬝ᵥ Y.col b = (c : ℂ) * (1 : Mat k k) a b
    rw [h, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [colMul, colMul, shift_dot, mulVec_mulVec, he, Matrix.smul_mulVec, one_mulVec,
    dotProduct_smul, isoCols oj, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem lamUnitary {A : Mat d d} {X : Mat d k} (h : (Xᴴ * A * X).IsHermitian)
    {U : Mat k k} (ou : Uᴴ * U = 1) (h' : ((X * U)ᴴ * A * (X * U)).IsHermitian) :
    lam h = lam h' := by
  apply lamEq
  have hu : U * Uᴴ = 1 := mul_eq_one_comm.mp ou
  have he : (X * U)ᴴ * A * (X * U) = Uᴴ * (Xᴴ * A * X) * U := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [he, Matrix.charpoly_mul_comm (Uᴴ * (Xᴴ * A * X)) U, ← Matrix.mul_assoc U, hu, Matrix.one_mul]

/-- When the overlap is a scalar matrix, any common selection of coordinates
preserves the cosine. This includes the two endpoint angles. -/
theorem aligned {A : Mat d d} {X Y : Mat d k} (h : A.IsHermitian)
    (hx : (Xᴴ * A * X).IsHermitian) (hy : (Yᴴ * A * Y).IsHermitian)
    (ox : Xᴴ * X = 1) (oy : Yᴴ * Y = 1) (hm : m ≤ k) (I : Finset (Fin k)) (hi : I.card = m)
    (c : ℝ) (hc : ∀ i j, star (X.col i) ⬝ᵥ Y.col j = if i = j then (c : ℂ) else 0) :
    (∑ i ∈ I, |lam hx i - lam hy i|) ≤ ∑ j : Fin m, spread A h (j.val + 1) * sint c := by
  obtain ⟨J, oj, he⟩ := absCompare hx hy I hi hm
  simp only [rqComp] at he
  exact he.trans (pairRq h (isoMul ox oj) (isoMul oy oj) (fun _ => c)
    (commonGram hc oj) (fun _ _ _ => le_rfl))

theorem equalSines {A : Mat d d} {X Y : Mat d k} (h : A.IsHermitian)
    (hx : (Xᴴ * A * X).IsHermitian) (hy : (Yᴴ * A * Y).IsHermitian)
    (g : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (ox : Xᴴ * X = 1) (oy : Yᴴ * Y = 1) (hm : m ≤ k) (hs : EqualSines X Y g) :
    lhs A X Y hx hy m ≤ rhs A X Y h g m := by
  by_cases hk : k = 0
  · exact first_bound d k A X Y h hx hy g ox oy m hm (by omega)
  let z : Fin k := ⟨0, by omega⟩
  obtain ⟨I, hi, ht⟩ := topSet (fun i => |delta A X Y hx hy i|) hm
  obtain ⟨U, V, ou, ov, hp⟩ := paired g
  have hu := isHermitian_conjTranspose_mul_mul (X * U) h
  have hv := isHermitian_conjTranspose_mul_mul (Y * V) h
  have hc (i j : Fin k) : star ((X * U).col i) ⬝ᵥ (Y * V).col j =
      if i = j then (cosines g z : ℂ) else 0 := by
    rw [hp, equalCos g ox oy hs i z]
  have hd (i) : delta A X Y hx hy i = lam hu i - lam hv i := by
    change (eigs _ hx).getD i 0 - (eigs _ hy).getD i 0 = _
    rw [← lamUnitary hx ou hu, ← lamUnitary hy ov hv, eigen_get, eigen_get]
    rfl
  rw [lhs, ← ht, rhsFin]
  simp only [hd]
  refine (aligned h hu hv (isoMul ox ou) (isoMul oy ov) hm I hi _ hc).trans ?_
  apply Finset.sum_le_sum
  intro j _
  rw [hs _ (j.isLt.trans_le hm), show (sines X Y g).getD 0 0 = sint (cosines g z) from sinEntry g z]

end RitzSine.PA

namespace RitzSine
open Matrix

theorem one_sign_top_bound {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {X Y : Matrix (Fin d) (Fin k) ℂ}
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (oX : Xᴴ * X = 1) (oY : Yᴴ * Y = 1) {m : ℕ} (hs : OneSignTop A X Y hX hY m) :
    lhs A X Y hX hY m ≤ rhs A X Y hA hM m :=
  PA.oneSign hA hX hY hM oX oY hs

theorem equal_sines_bound {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {X Y : Matrix (Fin d) (Fin k) ℂ}
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (oX : Xᴴ * X = 1) (oY : Yᴴ * Y = 1) {m : ℕ} (hm : m ≤ k) (hs : EqualSines X Y hM) :
    lhs A X Y hX hY m ≤ rhs A X Y hA hM m :=
  PA.equalSines hA hX hY hM oX oY hm hs

end RitzSine

open RitzSine in
theorem OMA.solution : OMA.R_g_knyazev_argentati_sine_R1.H1 := by
  intro d k A X Y hA hX hY hM oX oY m hm hs
  rw [fin_list_nat, List.map_map] at hs ⊢
  change lhs A X Y hX hY m ≤ rhs A X Y hA hM m
  rcases hs with ⟨I, hi, he, hp⟩ | he | hc
  · exact one_sign_top_bound hA hX hY hM oX oY ⟨I, hi, he,
      hp.imp (fun h i hi' => sub_nonneg.mpr (h i hi')) (fun h i hi' => sub_nonpos.mpr (h i hi'))⟩
  · exact equal_sines_bound hA hX hY hM oX oY hm he
  · exact constant_bound hA hX hY hM oX oY hm hc
