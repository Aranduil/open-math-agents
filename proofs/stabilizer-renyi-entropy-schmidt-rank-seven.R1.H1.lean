import OMAReductions.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1
import Mathlib

open OMA.S_stabilizer_renyi_entropy_schmidt_rank_seven
open scoped ComplexConjugate
open Finset

namespace Seven
noncomputable section

abbrev Q (n : ℕ) := Fin n → Bool
abbrev P (n : ℕ) := Fin n → Fin 4
abbrev L := Fin 7
abbrev Edge := L × L
abbrev Cube := (Edge × Edge) × (Edge × Edge)
abbrev Frame (n : ℕ) := L → Q n → ℂ
variable {n a b : ℕ}

def columns (U : Matrix (Q n) (Q n) ℂ) : Frame n :=
  fun i x => U x (binBasis n i)

def cb (n : ℕ) : Frame n :=
  fun i x => if x = binBasis n i then 1 else 0

def tensor (μ : L → ℝ) (A : Frame a) (B : Frame b) (z : Q a × Q b) : ℂ :=
  ∑ i, A i z.1 * B i z.2 * μ i

theorem unitary_tensor (μ : L → ℝ) (U : Matrix (Q a) (Q a) ℂ)
    (V : Matrix (Q b) (Q b) ℂ) :
    applyLocalUnitary U V (psiCB a b μ) = tensor μ (columns U) (columns V) := by
  funext ⟨x,y⟩
  rw [applyLocalUnitary, tensor]
  simp only [psiCB, mul_sum]
  have exchange {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
      (f : α → β → γ → ℂ) :
      (∑ x, ∑ y, ∑ i, f x y i) = ∑ i, ∑ x, ∑ y, f x y i := by
    simp_rw [show ∀ x, (∑ y, ∑ i, f x y i) = ∑ i, ∑ y, f x y i from fun x => sum_comm]
    rw [sum_comm]
  rw [exchange]
  apply sum_congr rfl
  intro i _
  simp [columns, ite_and, mul_ite]

def flip (p : P n) (x : Q n) : Q n := fun i => xor (x i) (pauliFlips (p i))

def phase (p : P n) (x : Q n) : ℂ := ∏ i, pauliPhase (p i) (flip p x i)

def elem (A : Frame n) (p : P n) (e : Edge) : ℂ :=
  ∑ x, conj (A e.1 x) * phase p x * A e.2 (flip p x)

def w (μ : L → ℝ) (e : Edge) := μ e.1 * μ e.2

theorem pairSum {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → ℂ) (g : κ → ℂ) :
    (∑ i, f i) * (∑ j, g j) = ∑ z : ι × κ, f z.1 * g z.2 := by
  rw [Fintype.sum_prod_type]
  rw [sum_mul]
  simp_rw [mul_sum]

theorem amplitude (μ : L → ℝ) (A : Frame a) (B : Frame b) (p : P a) (q : P b) :
    (∑ z, conj (tensor μ A B z) * applyBipPauli p q (tensor μ A B) z) =
      ∑ e, (w μ e : ℂ) * elem A p e * elem B q e := by
  change (∑ z : Q a × Q b, conj (tensor μ A B z) *
    (phase p z.1 * phase q z.2 * tensor μ A B (flip p z.1, flip q z.2))) = _
  have split_sum (f g : L → ℂ) (t : ℂ) :
      (∑ i, f i) * (t * ∑ j, g j) = ∑ e : Edge, f e.1 * (t * g e.2) := by
    rw [mul_sum, pairSum]
  simp only [tensor, map_sum, split_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [mul_assoc, elem, elem, pairSum, mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [map_mul, Complex.conj_ofReal, w, Complex.ofReal_mul]
  ring

def word (f : Edge → ℂ) (c : Cube) :=
  f c.1.1 * f c.1.2 * conj (f c.2.1 * f c.2.2)

def wt (μ : L → ℝ) (c : Cube) :=
  w μ c.1.1 * w μ c.1.2 * (w μ c.2.1 * w μ c.2.2)

theorem fourth (μ : L → ℝ) (f g : Edge → ℂ) :
    ((Complex.normSq (∑ e, (w μ e : ℂ) * f e * g e) ^ 2 : ℝ) : ℂ) =
      ∑ c, (wt μ c : ℂ) * word f c * word g c := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj, mul_pow, ← map_pow, sq, pairSum, map_sum, pairSum]
  apply sum_congr rfl
  intro c _
  simp only [wt, word, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

def moment (A : Frame n) (c : Cube) : ℂ :=
  (2 : ℂ)⁻¹ ^ n * ∑ p, word (elem A p) c

theorem purity (μ : L → ℝ) (A : Frame a) (B : Frame b) :
    (stabilizerPurity (tensor μ A B) : ℂ) =
      ∑ c, (wt μ c : ℂ) * moment A c * moment B c := by
  simp only [stabilizerPurity, amplitude, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_sum]
  simp only [← Complex.ofReal_pow, fourth]
  have exchange (f : P a → P b → Cube → ℂ) :
      (∑ p, ∑ q, ∑ c, f p q c) = ∑ c, ∑ p, ∑ q, f p q c := by
    simp_rw [show ∀ p, (∑ q, ∑ c, f p q c) = ∑ c, ∑ q, f p q c from fun p => sum_comm]
    rw [sum_comm]
  rw [exchange, mul_sum]
  apply sum_congr rfl
  intro c _
  simp only [moment, pow_add, ← mul_sum, ← sum_mul]
  ring

def score (μ : L → ℝ) (A : Frame n) : ℝ :=
  ∑ c, wt μ c * Complex.normSq (moment A c)

theorem paired_bound (μ : L → ℝ) (hμ : ∀ i, 0 < μ i) (A : Frame a) (B : Frame b) :
    2 * stabilizerPurity (tensor μ A B) ≤ score μ A + score μ B := by
  have h := congrArg Complex.re (purity μ A B)
  simp only [Complex.ofReal_re, Complex.re_sum, mul_assoc, Complex.re_ofReal_mul] at h
  unfold score
  rw [h, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro c _
  have hw' (e : Edge) : 0 ≤ w μ e := mul_nonneg (hμ _).le (hμ _).le
  have hw : 0 ≤ wt μ c := mul_nonneg (mul_nonneg (hw' _) (hw' _)) (mul_nonneg (hw' _) (hw' _))
  have hz := Complex.normSq_nonneg (moment A c - conj (moment B c))
  rw [Complex.normSq_sub, Complex.normSq_conj, starRingEnd_self_apply] at hz
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) hw

def phaseSign (p : P n) : ℂ := ∏ i, if (p i).val = 2 then -1 else 1

theorem sign_sq (p : P n) : phaseSign p * phaseSign p = 1 := by
  rw [phaseSign, ← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  split <;> simp

theorem sign_phase (p : P n) (x : Q n) : phaseSign p * conj (phase p x) = phase p x := by
  unfold phaseSign phase
  rw [map_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have one (v : Fin 4) (t : Bool) :
      (if v.val = 2 then (-1 : ℂ) else 1) * conj (pauliPhase v t) = pauliPhase v t := by
    fin_cases v <;> cases t <;> norm_num [pauliPhase]
  exact one _ _

def bar (A : Frame n) : Frame n := fun i x => conj (A i x)

theorem elem_bar (A : Frame n) (p : P n) (e : Edge) :
    elem (bar A) p e = phaseSign p * conj (elem A p e) := by
  simp only [elem, bar, starRingEnd_self_apply, map_sum, map_mul, mul_sum]
  apply sum_congr rfl
  intro x _
  calc
    _ = A e.1 x * (phaseSign p * conj (phase p x)) * conj (A e.2 (flip p x)) := by
      rw [sign_phase]
    _ = _ := by ring

theorem moment_bar (A : Frame n) (c : Cube) : moment (bar A) c = conj (moment A c) := by
  simp only [moment, map_mul, map_pow, map_inv₀, map_ofNat, map_sum]
  congr 1
  apply sum_congr rfl
  intro p _
  have h (i j : Edge) :
      elem (bar A) p i * elem (bar A) p j = conj (elem A p i * elem A p j) := by
    rw [elem_bar, elem_bar, mul_mul_mul_comm, sign_sq, one_mul, map_mul]
  rw [word, h, h, word]
  simp only [map_mul]

theorem paired_eq (μ : L → ℝ) (A : Frame n) :
    stabilizerPurity (tensor μ A (bar A)) = score μ A := by
  apply Complex.ofReal_injective
  rw [purity, score, Complex.ofReal_sum]
  apply sum_congr rfl
  intro c _
  rw [moment_bar, mul_assoc, Complex.mul_conj, Complex.ofReal_mul]

end
end Seven

open Seven in
theorem OMA.solution : OMA.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1.H1 := by
  intro a b μ hμ U V
  rw [unitary_tensor μ U V, unitary_tensor μ U (fun x y => conj (U x y)),
    unitary_tensor μ V (fun x y => conj (V x y))]
  have h := paired_bound μ hμ (columns U) (columns V)
  rw [← paired_eq, ← paired_eq] at h
  exact h
