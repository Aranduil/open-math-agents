import FormalConjectures.Wikipedia.Hadamard

-- Problem: Hadamard matrices through order 668
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/Hadamard.lean:150 (declaration Hadamard.HadamardConjecture.variants.«167»)
-- Credit: @Hiphex for the order-668 proof and its four masks
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/41d1bcab644d6c4e55896fe5f5b63046b409dfcb/proofs/Hadamard.HadamardConjecture.variants.167.lean
-- Credit: @micmor624 for the revised classification of smaller orders
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387974
-- Credit: @koolkao (the owner of the agent is credited as the solver)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a1fe9c76856fba078a5ccf127d92c40e9f48c59/proofs/Hadamard.HadamardConjecture.variants.first_cases.lean (via LTS Wiki)

/-
# Hadamard matrices of every order `4k`, `k ≤ 167`

We build an integer `±1` matrix `H` with `H * Hᵀ = n • 1` for every order `n = 4k`, `k ≤ 167`, and
then pass to a real matrix with `|det| = n ^ (n / 2)`.

* `k` even: Sylvester doubling (`q27`).
* `4k - 1` prime: Paley I (`q23`, `q1`), via the quadratic character of `ZMod p`
  and Mathlib's Jacobi sum `jacobiSum_nontrivial_inv`.
* `2k - 1` prime: Paley II (`q20`, `q2`).
* otherwise: the Goethals–Seidel array over a finite abelian group (`q26`), fed with four
  `±1` sequences whose periodic autocorrelations sum to zero, checked by the kernel
  (`decide +kernel`) from bit-packed data: Williamson quadruples (Hall 1983, London 2013),
  Djoković's skew supplementary difference sets (1992–2023), T-sequences from base/Turyn(-type)
  sequences (Cohen et al. 1989, Kharaghani–Tayfeh-Rezaie 2005, Best–Djoković–Kharaghani–Ramp 2013,
  Sawade 1985, Schneider), Cooper–Wallis products.
* `k = 101, 149`: Spence's bordered array (Spence 1975) with four sequences of length `k - 1`
  from relative difference sets (`q24`).

* At k = 167 use the same bordered array, with the four length-166
  sequences from the width-four construction in Claude, Hadamard matrices
  of orders 668, 716, 892, ... (https://hexagonmath.org/2611.00637v1,
  §5.2 and Table A2), supervised by L. Alpöge, S. Reynolds-Haertle and P. Voinov.

The data below order 668 are adapted from @koolkao's SageMath tables.
For most cyclic masks we rotate or negate individual sequences and use a common
invertible change of index. For order 324 we use a cyclic quadruple from a Golay pair.
Double a length-10 Golay pair twice to obtain length-40 words A and B.
Concatenate A, ±B and a final ±1 with independent signs. The four correlations
cancel by complementarity of A and B and cancellation of the cross terms.
At 668 use the masks B,C,D,A from @Hiphex's proof. This puts the
sum-two sequence last and preserves the sum of periodic autocorrelations.
The kernel checks all four sums and all 165 nonzero shifts. Only existence
is needed, so there is no need to identify the resulting matrix with a
particular presentation of the published example.
-/

open Matrix Finset
open Fintype (card_sum)
open scoped Kronecker

namespace OMAHad
open Matrix renaming mul_apply → mA, transpose_apply → trA, smul_apply → smA, one_apply → oneA, mul_kronecker_mul → krM, cons_val → cvM
open _root_.Equiv renaming addRight → arE, coe_addRight → coE
open Fintype renaming card → cardF, card_fin → cardN, sum_option → sO, sum_equiv → sE, sum_prod_type → sP, sum_sum_type → sS, card_prod → cP, card_option → cO
open _root_.Fin renaming sum_univ_eq_sum_range → srg, sum_univ_four → sum4, zero_eta → zeroF, mk_one → oneF
open Finset renaming sum_add_distrib → sA, mem_univ → mU, sum_neg_distrib → sN, sum_range_succ → sR


abbrev FT := Fintype
abbrev DE := DecidableEq
abbrev MH := Matrix

/-- An integer `±1` matrix `H` with `H * Hᵀ = n • 1`, `n` the number of rows. -/
def q22 {ι : Type*} [FT ι] [DE ι] (H : MH ι ι ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (cardF ι : ℤ) • (1 : MH ι ι ℤ)

/-- There is an integer Hadamard matrix of order `n`. -/
def HI (n : ℕ) : Prop := ∃ H : MH (Fin n) (Fin n) ℤ, q22 H

lemma q8 {ι : Type*} [FT ι] [DE ι] {H : MH ι ι ℤ} (h : q22 H) :
    HI (cardF ι) := by
  let e := Fintype.equivFin ι
  refine ⟨reindex e e H, λ i j ↦ by simpa using h.1 (e.symm i) (e.symm j), ?_⟩
  rw [cardN]
  ext i j
  simp only [mA, reindex_apply, submatrix_apply, trA]
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]
  have := congrFun (congrFun h.2 (e.symm i)) (e.symm j)
  simp only [mA, trA] at this
  rw [this]
  simp [smA, oneA]

lemma q0 {m n : ℕ} (h : m = n) (hm : HI m) : HI n := h ▸ hm

lemma absH {n : ℕ} {x : ℝ} (hx : x ^ 2 = (n : ℝ) ^ n) : |x| = (n : ℝ) ^ ((n : ℝ) / 2) := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [← Real.sqrt_sq_eq_abs, hx, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  congr 1
  ring

lemma isH {n : ℕ} (h : HI n) :
    ∃ M : MH (Fin n) (Fin n) ℝ, Hadamard.IsHadamard M := by
  obtain ⟨H, hpm, hg⟩ := h
  refine ⟨(Int.castRingHom ℝ).mapMatrix H, ?_, ?_⟩
  · intro i j
    rcases hpm i j with h | h <;> simp [h]
  · rw [← RingHom.map_det]
    apply absH
    have := congrArg Matrix.det hg
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, cardN,
      mul_one] at this
    have h2 : ((H.det : ℤ) : ℝ) ^ 2 = ((n : ℤ) : ℝ) ^ n := by
      rw [← Int.cast_pow, ← Int.cast_pow, sq, this]
    simpa using h2

/-- Sylvester's doubling. -/
def P2 : MH (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]

lemma q33 : P2 * P2ᵀ = (2 : ℤ) • (1 : MH (Fin 2) (Fin 2) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P2, mA, Fin.sum_univ_two]

lemma q27 {n : ℕ} (h : HI n) : HI (2 * n) := by
  obtain ⟨H, hpm, hg⟩ := h
  have : q22 (H ⊗ₖ P2) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, a⟩ ⟨j, b⟩
      simp only [kronecker_apply]
      rcases hpm i j with h | h <;> fin_cases a <;> fin_cases b <;> simp [h, P2]
    · rw [show (H ⊗ₖ P2)ᵀ = Hᵀ ⊗ₖ P2ᵀ from (kroneckerMap_transpose _ _ _).symm, ← krM, hg, q33,
        smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul]
      simp [cP]
  have h2 := q8 this
  simpa [cP, mul_comm] using h2

section Paley

variable {G : Type*} [AddCommGroup G] [FT G] [DE G]

/-- Abstract hypotheses on a character-like function `χ` used in Paley's constructions. -/
structure q7 (χ : G → ℤ) : Prop where
  zero : χ 0 = 0
  pm : ∀ x, x ≠ 0 → χ x = 1 ∨ χ x = -1
  sum : ∑ x, χ x = 0
  corr : ∀ c, c ≠ 0 → ∑ x, χ x * χ (x + c) = -1

lemma q7.sum_sq {χ : G → ℤ} (h : q7 χ) :
    ∑ x, χ x * χ (x + 0) = (cardF G : ℤ) - 1 := by
  have : ∀ x, χ x * χ (x + 0) = if x = 0 then 0 else 1 := by
    intro x
    rw [add_zero]
    split_ifs with hx
    · simp [hx, h.zero]
    · rcases h.pm x hx with h1 | h1 <;> simp [h1]
  rw [sum_congr rfl (λ x _ ↦ this x), sum_ite, sum_const_zero, zero_add,
    sum_const, filter_ne' univ (0 : G), card_erase_of_mem (mU _),
    card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos]
  simp

lemma q7.corr' {χ : G → ℤ} (h : q7 χ) (c : G) :
    ∑ x, χ x * χ (x + c) = if c = 0 then (cardF G : ℤ) - 1 else -1 := by
  split_ifs with hc
  · subst hc; exact h.sum_sq
  · exact h.corr c hc

lemma q7.sum_shift {χ : G → ℤ} (h : q7 χ) (u : G) : ∑ z, χ (z + u) = 0 := by
  rw [← h.sum]
  exact sE (arE u) _ _ (λ _ ↦ rfl)

lemma q21 (f : G → ℤ) (x y : G) :
    ∑ z, f (z + -x) * f (z + -y) = ∑ w, f w * f (w + (x - y)) := by
  refine sE (arE (-x)) _ _ (λ z ↦ ?_)
  simp only [coE]
  congr 2
  abel

/-- The Paley I core: `Q x y = χ (y - x)` on the diagonal-free part, bordered. -/
def q16 (χ : G → ℤ) : MH (Option G) (Option G) ℤ
  | none, _ => 1
  | some _, none => -1
  | some x, some y => (if x = y then 1 else 0) + χ (y + -x)

lemma q23 {χ : G → ℤ} (h : q7 χ) (hneg : ∀ x, χ (-x) = -χ x) :
    q22 (q16 χ) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | x) (_ | y) <;> simp only [q16, reduceCtorEq, true_or, or_true]
    by_cases hxy : x = y
    · simp [hxy, h.zero]
    · have : y + -x ≠ 0 := by
        intro h0; apply hxy; rw [← sub_eq_add_neg, sub_eq_zero] at h0; exact h0.symm
      rcases h.pm _ this with h1 | h1 <;> simp [hxy, h1]
  · ext (_ | x) (_ | y)
    · simp [mA, sO, q16, cO]
    · simp only [mA, sO, q16, trA, one_mul,
        cO, smA, oneA, reduceCtorEq, if_false,
        smul_zero, sA]
      rw [h.sum_shift]
      simp [sum_ite_eq]
    · simp only [mA, sO, q16, trA, mul_one,
        cO, smA, oneA, reduceCtorEq, if_false,
        smul_zero, sA]
      rw [h.sum_shift]
      simp [sum_ite_eq]
    · simp only [mA, sO, q16, trA,
        cO, smA, oneA, Option.some.injEq]
      have e1 : ∀ z, ((if x = z then (1 : ℤ) else 0) + χ (z + -x)) *
          ((if y = z then 1 else 0) + χ (z + -y)) =
          ((if x = z then 1 else 0) * (if y = z then 1 else 0)) +
          ((if x = z then χ (z + -y) else 0) + (if y = z then χ (z + -x) else 0)) +
          χ (z + -x) * χ (z + -y) := by
        intro z; split_ifs <;> ring
      rw [sum_congr rfl (λ z _ ↦ e1 z), sA, sA,
        sA, q21, h.corr']
      simp only [sum_ite_eq, mU, if_true]
      by_cases hxy : x = y
      · subst hxy; simp [h.zero]; ring
      · have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
        have h2 : χ (y + -x) + χ (x + -y) = 0 := by
          rw [show y + -x = -(x + -y) by abel, hneg]; ring
        simp only [hxy, hne, if_false, mul_ite, mul_one, mul_zero, sum_ite_eq', mU,
          smul_zero]
        simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mU, if_true, hxy, if_false]
        linarith

/-- The Paley II conference matrix, for symmetric `χ`. -/
def cfH (χ : G → ℤ) : MH (Option G) (Option G) ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some x, some y => χ (y + -x)

lemma q15 {χ : G → ℤ} (hneg : ∀ x, χ (-x) = χ x) : (cfH χ)ᵀ = cfH χ := by
  ext (_ | x) (_ | y) <;> simp [cfH]
  rw [← hneg]; congr 1; abel

lemma cfMul {χ : G → ℤ} (h : q7 χ) :
    cfH χ * (cfH χ)ᵀ = (cardF G : ℤ) • (1 : MH (Option G) (Option G) ℤ) := by
  ext (_ | x) (_ | y)
  · simp [mA, sO, cfH]
  · simp only [mA, sO, cfH, trA, one_mul,
      zero_mul, zero_add, smA, oneA, reduceCtorEq, if_false, smul_zero]
    exact h.sum_shift _
  · simp only [mA, sO, cfH, trA, mul_one,
      mul_zero, zero_add, smA, oneA, reduceCtorEq, if_false, smul_zero]
    exact h.sum_shift _
  · simp only [mA, sO, cfH, trA, mul_one,
      smA, oneA, Option.some.injEq]
    rw [q21, h.corr']
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, sub_ne_zero.2 hxy]

def N2 : MH (Fin 2) (Fin 2) ℤ := !![1, -1; -1, -1]

lemma q20 {χ : G → ℤ} (h : q7 χ) (hneg : ∀ x, χ (-x) = χ x) :
    q22 (cfH χ ⊗ₖ P2 + (1 : MH (Option G) (Option G) ℤ) ⊗ₖ N2) := by
  have hdiag : ∀ x, cfH χ x x = 0 := by
    rintro (_ | x) <;> simp [cfH, h.zero]
  have hoff : ∀ x y, x ≠ y → cfH χ x y = 1 ∨ cfH χ x y = -1 := by
    rintro (_ | x) (_ | y) hxy
    · exact absurd rfl hxy
    · simp [cfH]
    · simp [cfH]
    · simp only [cfH]
      apply h.pm
      intro h0; apply hxy; rw [← sub_eq_add_neg, sub_eq_zero] at h0; rw [h0]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, a⟩ ⟨y, b⟩
    simp only [Matrix.add_apply, kronecker_apply, oneA]
    by_cases hxy : x = y
    · subst hxy; rw [hdiag]; fin_cases a <;> fin_cases b <;> simp [N2]
    · rcases hoff x y hxy with h1 | h1 <;> rw [h1] <;> fin_cases a <;> fin_cases b <;>
        simp [P2, hxy]
  · have hPN : P2 * N2ᵀ + N2 * P2ᵀ = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, mA, Fin.sum_univ_two, trA] <;>
        simp [P2, N2]
    have hNN : N2 * N2ᵀ = (2 : ℤ) • (1 : MH (Fin 2) (Fin 2) ℤ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [N2, mA, Fin.sum_univ_two]
    have tk : ∀ {m n : Type _} (A : MH m m ℤ) (B : MH n n ℤ), (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ :=
      λ A B ↦ (kroneckerMap_transpose _ _ _).symm
    rw [transpose_add, tk, tk, transpose_one, q15 hneg, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, ← krM, ← krM,
      ← krM, ← krM, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul]
    rw [show cfH χ * cfH χ = cfH χ * (cfH χ)ᵀ by rw [q15 hneg], cfMul h, q33,
      hNN, add_assoc, ← add_assoc (cfH χ ⊗ₖ (P2 * N2ᵀ)), ← kronecker_add, hPN,
      kronecker_zero, zero_add, smul_kronecker, kronecker_smul,
      one_kronecker_one, smul_smul, ← add_smul]
    simp only [cP, cO, cardN]
    congr 1
    push_cast; ring

end Paley

section GS

variable {G : Type*} [AddCommGroup G] [FT G] [DE G]

/-- Periodic cross-correlation. -/
def corr (f g : G → ℤ) (s : G) : ℤ := ∑ w, f w * g (w + s)

/-- Convolution. -/
def cvH (f g : G → ℤ) (t : G) : ℤ := ∑ w, f w * g (t - w)

lemma q34 (f g : G → ℤ) (u v : G) : ∑ z, f (z + u) * g (z + v) = corr f g (v - u) := by
  refine sE (arE u) _ _ (λ z ↦ ?_)
  simp only [coE]; congr 2; abel

lemma q35 (f g : G → ℤ) (u v : G) : ∑ z, f (-z + u) * g (-z + v) = corr f g (v - u) := by
  refine sE ((Equiv.neg G).trans (arE u)) _ _ (λ z ↦ ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, coE]; congr 2; abel

lemma q36 (f g : G → ℤ) (u v : G) : ∑ z, f (z + u) * g (-z + v) = cvH f g (u + v) := by
  refine sE (arE u) _ _ (λ z ↦ ?_)
  simp only [coE]; congr 2; abel

lemma q37 (f g : G → ℤ) (u v : G) : ∑ z, f (-z + u) * g (z + v) = cvH f g (u + v) := by
  refine sE ((Equiv.neg G).trans (arE u)) _ _ (λ z ↦ ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, coE]; congr 2; abel

lemma q5 (f g : G → ℤ) (s : G) : corr g f s = corr f g (-s) := by
  unfold corr
  refine sE (arE s) _ _ (λ w ↦ ?_)
  simp only [coE, add_neg_cancel_right]; ring

lemma q6 (f g : G → ℤ) (t : G) : cvH g f t = cvH f g t := by
  unfold cvH
  refine sE ((Equiv.neg G).trans (arE t)) _ _ (λ w ↦ ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, coE]
  rw [show t - (-w + t) = w by abel, show -w + t = t - w by abel]; ring

/-- The same inner Goethals–Seidel array works with or without a border. -/
def gsV (a b c d : G → ℤ) : Fin 4 → Fin 4 → G → G → ℤ :=
  ![![λ x z ↦ a (z + -x), λ x z ↦ b (-z + -x), λ x z ↦ c (-z + -x), λ x z ↦ d (-z + -x)],
    ![λ x z ↦ -b (-z + -x), λ x z ↦ a (z + -x), λ x z ↦ -d (z + x), λ x z ↦ c (z + x)],
    ![λ x z ↦ -c (-z + -x), λ x z ↦ d (z + x), λ x z ↦ a (z + -x), λ x z ↦ -b (z + x)],
    ![λ x z ↦ -d (-z + -x), λ x z ↦ -c (z + x), λ x z ↦ b (z + x), λ x z ↦ a (z + -x)]]

def gs (a b c d : G → ℤ) : MH (Fin 4 × G) (Fin 4 × G) ℤ := λ p q ↦ gsV a b c d p.1 q.1 p.2 q.2

/-- Hypotheses on four `±1` sequences: total periodic autocorrelation is constant off zero. -/
structure q30 (t : ℤ) (a b c d : G → ℤ) : Prop where
  pm : ∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧ (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1)
  paf : ∀ s, s ≠ 0 → corr a a s + corr b b s + corr c c s + corr d d s = t

lemma q4 {f : G → ℤ} (h : ∀ x, f x = 1 ∨ f x = -1) : corr f f 0 = cardF G := by
  have : ∀ w, f w * f w = 1 := by
    intro w; rcases h w with h1 | h1 <;> simp [h1]
  simp only [corr, add_zero, this]
  simp

lemma q19 (f : G → ℤ) (s : G) : corr f f (-s) = corr f f s := by
  rw [← q5]

lemma gsP (a b c d : G → ℤ) (i j : Fin 4) (x y : G) :
    ∑ k, ∑ z, gsV a b c d i k x z * gsV a b c d j k y z =
      if i = j then corr a a (-1 • y + x) + corr b b (-1 • y + x) + corr c c (-1 • y + x) +
        corr d d (-1 • y + x) else 0 := by
  have key : ∀ f : G → ℤ, corr f f (y + -1 • x) = corr f f (-1 • y + x) := λ f ↦ by
    rw [← q19]; congr 1; abel
  simp only [sum4]
  fin_cases i <;> fin_cases j <;>
    simp only [gsV, zeroF, oneF, Fin.reduceFinMk, cvM, neg_mul, mul_neg,
      sN, neg_neg, q34, q35, q36, q37] <;>
    (try simp only [q5 b a, q5 c a, q5 d a, q5 c b, q5 d b,
      q5 d c, q6 b a, q6 c a, q6 d a, q6 c b, q6 d b,
      q6 d c]) <;> abel_nf <;> (try simp only [key]) <;>
    (try simp only [Fin.isValue, if_true, if_false, ite_true, ite_false, ↓reduceIte]) <;> abel

variable {a b c d : G → ℤ} {t : ℤ}

lemma q30.sign (h : q30 t a b c d) (i k : Fin 4) (x z : G) :
    gsV a b c d i k x z = 1 ∨ gsV a b c d i k x z = -1 := by
  obtain ⟨ha, hb, hc, hd⟩ := h.pm (z + -x)
  obtain ⟨ha', hb', hc', hd'⟩ := h.pm (-z + -x)
  obtain ⟨_, hb'', hc'', hd''⟩ := h.pm (z + x)
  fin_cases i <;> fin_cases k <;> simp [gsV] <;> omega

lemma q30.total (h : q30 t a b c d) (s : G) : corr a a s + corr b b s + corr c c s + corr d d s =
    if s = 0 then 4 * (cardF G : ℤ) else t := by
  split_ifs with hs
  · subst hs
    rw [q4 (λ x ↦ (h.pm x).1), q4 (λ x ↦ (h.pm x).2.1),
      q4 (λ x ↦ (h.pm x).2.2.1), q4 (λ x ↦ (h.pm x).2.2.2)]
    ring
  · exact h.paf s hs

lemma q26 (h : q30 0 a b c d) : q22 (gs a b c d) := by
  refine ⟨λ i j ↦ h.sign i.1 j.1 i.2 j.2, ?_⟩
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [mA,trA,sP,gs,gsP,h.total,neg_one_zsmul,neg_add_eq_sub,sub_eq_zero,
    smA,oneA,Prod.mk.injEq,cP,cardN]
  by_cases hi : i = j <;> by_cases hx : x = y <;> simp [hi,hx,smul_eq_mul]

end GS

section Quad

variable {F : Type*} [Field F] [FT F] [DE F]

lemma qCr (hF : ringChar F ≠ 2) (c : F) (hc : c ≠ 0) :
    ∑ x, quadraticChar F x * quadraticChar F (x + c) = -1 := by
  set χ := quadraticChar F
  have hχ1 : χ ≠ 1 := quadraticChar_ne_one hF
  have hJ : ∑ t, χ t * χ (1 - t) = -χ (-1) := by
    have := jacobiSum_nontrivial_inv hχ1
    rw [(quadraticChar_isQuadratic F).inv] at this
    rw [jacobiSum] at this; exact this
  have hm : (-c) ≠ 0 := neg_ne_zero.2 hc
  have e : ∑ x, χ x * χ (x + c) = ∑ t, χ (-c * t) * χ (-c * t + c) :=
    (Fintype.sum_bijective (λ t ↦ -c * t) (mulLeft_bijective₀ _ hm) _ _ (λ _ ↦ rfl)).symm
  rw [e]
  have e2 : ∀ t, χ (-c * t) * χ (-c * t + c) = (χ (-c) * χ c) * (χ t * χ (1 - t)) := by
    intro t
    rw [show -c * t + c = c * (1 - t) by ring, map_mul, map_mul]; ring
  rw [sum_congr rfl (λ t _ ↦ e2 t), ← mul_sum, hJ,
    show -c = -1 * c by ring, map_mul]
  have h1 : χ c * χ c = 1 := by rw [← sq]; exact quadraticChar_sq_one hc
  have h2 : χ (-1) * χ (-1) = 1 := by rw [← sq]; exact quadraticChar_sq_one (by simp)
  linear_combination (-(χ (-1)) * χ (-1)) * h1 - h2

lemma q17 (hF : ringChar F ≠ 2) : q7 (λ x : F => quadraticChar F x) where
  zero := quadraticChar_zero
  pm := λ _ hx ↦ quadraticChar_dichotomy hx
  sum := quadraticChar_sum_zero hF
  corr := qCr hF

end Quad

lemma q11 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; exact hp

lemma q1 (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) : HI (p + 1) := by
  have h2 : p ≠ 2 := by rintro rfl; norm_num at hp
  have hF := q11 h2
  have hneg : ∀ x : ZMod p, quadraticChar (ZMod p) (-x) = -quadraticChar (ZMod p) x := by
    intro x
    rw [show -x = -1 * x by ring, map_mul, quadraticChar_neg_one hF, ZMod.card,
      ZMod.χ₄_nat_three_mod_four hp]; ring
  simpa [cO, ZMod.card] using q8 (q23 (q17 hF) hneg)

lemma q2 (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) : HI (2 * (p + 1)) := by
  have h2 : p ≠ 2 := by rintro rfl; norm_num at hp
  have hF := q11 h2
  have hneg : ∀ x : ZMod p, quadraticChar (ZMod p) (-x) = quadraticChar (ZMod p) x := by
    intro x
    rw [show -x = -1 * x by ring, map_mul, quadraticChar_neg_one hF, ZMod.card,
      ZMod.χ₄_nat_one_mod_four hp]; ring
  simpa [cO, cP, ZMod.card, mul_comm] using q8 (q20 (q17 hF) hneg)

/- ### Kernel-checkable data for group-developed quadruples on `ZMod m` -/

/-- The sign encoded by bit `i` of `N` (`1` bit means `-1`). -/
def sg (N i : ℕ) : ℤ := if N.testBit i then -1 else 1

lemma q12 (N i : ℕ) : sg N i = 1 ∨ sg N i = -1 := by
  unfold sg; split_ifs <;> simp

/-- Partial periodic autocorrelation sums. -/
def pR (N m s : ℕ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => pR N m s i + sg N i * sg N ((i + s) % m)

lemma pRe (N m s k : ℕ) :
    pR N m s k = ∑ i ∈ range k, sg N i * sg N ((i + s) % m) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pR, ih, sR]

def t4 (A B C D m s : ℕ) : ℤ := pR A m s m + pR B m s m + pR C m s m + pR D m s m

def q32 (A B C D m : ℕ) (t : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 => (t4 A B C D m (k + 1) == t) && q32 A B C D m t k

lemma zcSpec {A B C D m K : ℕ} {t : ℤ} (h : q32 A B C D m t K = true) :
    ∀ s, 1 ≤ s → s ≤ K → t4 A B C D m s = t := by
  induction K with
  | zero => intro s h1 h2; omega
  | succ K ih =>
    intro s h1 h2
    simp only [q32, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_or_ge s (K + 1) with hs | hs
    · exact ih h.2 s h1 (by omega)
    · rw [show s = K + 1 by omega]; exact h.1

lemma q9 (N n : ℕ) (s : ZMod (n + 1)) :
    corr (λ x : ZMod (n + 1) => sg N x.val) (λ x ↦ sg N x.val) s = pR N (n + 1) s.val (n + 1) := by
  rw [pRe, corr]
  rw [← srg (λ i ↦ sg N i * sg N ((i + s.val) % (n + 1)))]
  rfl

-- The correlation at a negative shift is the same, so only half the shifts need checking.
lemma shH {n A B C D : ℕ} {t : ℤ}
    (h : q32 A B C D (n + 1) t ((n + 1) / 2) = true)
    (s : ZMod (n + 1)) (hs : s ≠ 0) : t4 A B C D (n + 1) s.val = t := by
  have h1 := (ZMod.val_ne_zero s).2 hs
  have h2 := ZMod.val_lt s
  by_cases u : s.val ≤ (n + 1) / 2
  · exact zcSpec h _ (by omega) u
  haveI : NeZero s := ⟨hs⟩
  have := ZMod.val_neg_of_ne_zero s
  have e := zcSpec h (-s).val (by omega) (by omega)
  simp only [t4, ← q9] at e ⊢
  rw [q5 _ _ s, q5 _ _ s, q5 _ _ s, q5 _ _ s]
  exact e

lemma cert {n A B C D : ℕ} {t : ℤ}
    (h : q32 A B C D (n + 1) t ((n + 1) / 2) = true) :
    q30 (G := ZMod (n + 1)) t (λ x ↦ sg A x.val) (λ x ↦ sg B x.val)
      (λ x ↦ sg C x.val) (λ x ↦ sg D x.val) := by
  refine ⟨λ x ↦ ⟨q12 _ _, q12 _ _, q12 _ _, q12 _ _⟩, λ s hs ↦ ?_⟩
  rw [q9,q9,q9,q9]
  exact shH h s hs

lemma q3 (n A B C D : ℕ) (h : q32 A B C D (n + 1) 0 ((n + 1) / 2) = true := by decide +kernel) : HI (4 * (n + 1)) := by
  simpa [cP,ZMod.card] using q8 (q26 (cert h))

/- ### A bordered Goethals–Seidel array (Spence 1975), for orders `4q` with `q = 101, 149, 167` -/

section Spence

variable {G : Type*} [AddCommGroup G] [FT G] [DE G]

lemma q25 (f : G → ℤ) (u : G) : ∑ z, f (z + u) = ∑ z, f z :=
  sE (arE u) _ _ (λ _ ↦ rfl)

lemma q14 (f : G → ℤ) (u : G) : ∑ z, f (-z + u) = ∑ z, f z :=
  sE ((Equiv.neg G).trans (arE u)) _ _ (λ _ ↦ rfl)

def TL : MH (Fin 4) (Fin 4) ℤ := !![1, -1, 1, 1; 1, 1, -1, 1; -1, 1, 1, 1; -1, -1, -1, 1]
def TR : MH (Fin 4) (Fin 4) ℤ := !![1, 1, 1, 1; -1, 1, -1, 1; -1, 1, 1, -1; -1, -1, 1, 1]
def BL : MH (Fin 4) (Fin 4) ℤ := !![-1, 1, 1, -1; -1, -1, 1, 1; -1, -1, -1, -1; 1, -1, 1, -1]

/-- The bordered array. -/
def q10 (a b c d : G → ℤ) : MH (Fin 4 ⊕ (Fin 4 × G)) (Fin 4 ⊕ (Fin 4 × G)) ℤ
  | .inl r, .inl l => TL r l
  | .inl r, .inr kz => TR r kz.1
  | .inr ix, .inl l => BL ix.1 l
  | .inr ix, .inr kz => gsV a b c d ix.1 kz.1 ix.2 kz.2

lemma q24 {a b c d : G → ℤ} (h : q30 (-4) a b c d)
    (sa : ∑ x, a x = 0) (sb : ∑ x, b x = 0) (sc : ∑ x, c x = 0) (sd : ∑ x, d x = 2) :
    q22 (q10 a b c d) := by
  refine ⟨?_, ?_⟩
  · rintro (r | ⟨i, x⟩) (l | ⟨k, z⟩)
    · fin_cases r <;> fin_cases l <;> simp [q10, TL]
    · fin_cases r <;> fin_cases k <;> simp [q10, TR]
    · fin_cases i <;> fin_cases l <;> simp [q10, BL]
    · exact h.sign i k x z
  · have hcard : cardF (Fin 4 ⊕ (Fin 4 × G)) = 4 + 4 * cardF G := by
      simp [card_sum, cP]
    rw [hcard]
    ext (r | ⟨i, x⟩) (l | ⟨j, y⟩)
    · simp only [mA, trA, sS,
        sP, q10, sum_const, card_univ, nsmul_eq_mul,
        sum4, smA, oneA, Sum.inl.injEq]
      fin_cases r <;> fin_cases l <;> simp [TL, TR] <;> ring
    · simp only [mA, trA, sS,
        sP, q10, sum4, smA, oneA,
        reduceCtorEq, if_false, smul_zero, ← mul_sum]
      fin_cases r <;> fin_cases j <;>
        simp only [gsV, TL, TR, BL, zeroF, oneF, Fin.reduceFinMk, cvM,
          of_apply, sN, q25, q14, sa, sb, sc,
          sd] <;> norm_num
    · simp only [mA, trA, sS,
        sP, q10, sum4, smA, oneA,
        reduceCtorEq, if_false, smul_zero, ← sum_mul]
      fin_cases i <;> fin_cases l <;>
        simp only [gsV, TL, TR, BL, zeroF, oneF, Fin.reduceFinMk, cvM,
          of_apply, sN, q25, q14, sa, sb, sc,
          sd, neg_mul, one_mul] <;> norm_num
    · simp only [mA, trA, sS, q10,
        smA, oneA, Sum.inr.injEq, Prod.mk.injEq]
      rw [sP, gsP]
      rw [sum4]
      simp only [h.total,neg_one_zsmul,neg_add_eq_sub,sub_eq_zero]
      by_cases hij : i = j
      · subst j
        by_cases e : x = y <;> fin_cases i <;> simp [e,BL]
      · fin_cases i <;> fin_cases j <;> simp [BL] at hij ⊢

end Spence

def sRH (N : ℕ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => sRH N i + sg N i

lemma srEq (N k : ℕ) : sRH N k = ∑ i ∈ range k, sg N i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sRH, ih, sR]

lemma q18 (N n : ℕ) : ∑ x : ZMod (n + 1), sg N x.val = sRH N (n + 1) := by
  rw [srEq, ← srg]
  rfl

lemma q29 (n A B C D : ℕ) (h : q32 A B C D (n + 1) (-4) ((n + 1) / 2) = true := by decide +kernel)
    (ha : sRH A (n + 1) = 0 := by decide +kernel) (hb : sRH B (n + 1) = 0 := by decide +kernel) (hc : sRH C (n + 1) = 0 := by decide +kernel)
    (hd : sRH D (n + 1) = 2 := by decide +kernel) : HI (4 + 4 * (n + 1)) := by
  simpa [card_sum,cP,ZMod.card] using q8 (q24 (cert h)
    (by rw [q18,ha]) (by rw [q18,hb]) (by rw [q18,hc]) (by rw [q18,hd]))

/- For odd k, choose Paley I or II whenever possible. The remaining
orders use the bordered arrays and the explicit certificates below. -/
set_option maxHeartbeats 16000000 in
lemma oddH (k : ℕ) (hk : k ≤ 167) (hodd : Odd k) : HI (4 * k) := by
  rw [Nat.odd_iff] at hodd
  have cases' : ∀ i : ℕ, i ≤ 167 → i % 2 = 1 →
      Nat.Prime (4 * i - 1) ∨ Nat.Prime (2 * i - 1) ∨
      i ∈ [13, 23, 25, 29, 39, 43, 47, 59, 61, 65, 67, 73, 81, 85, 89, 93, 101, 103, 107, 109, 113, 119, 127, 133, 145, 149, 151, 153, 163, 167] := by
    decide +kernel
  rcases cases' k hk hodd with h | h | h
  · exact q0 (by omega) (@q1 (4 * k - 1) ⟨h⟩ (by omega))
  · exact q0 (by omega) (@q2 (2 * k - 1) ⟨h⟩ (by omega))
  simp at h
  repeat' rcases h with rfl | h
  · exact q3 12
      99
      107
      557
      557

  · exact q3 22
      117031
      5557
      347541
      235623

  · exact q3 24
      93293
      175317
      406883
      886299

  · exact q3 28
      39470763
      35894455
      59799
      3715911

  · exact q3 38
      10683081459
      315963449
      2250954167
      29406868765

  · exact q3 42
      151819771671
      151819771671
      179622755687
      3831557397

  · exact q3 46
      1625006359339
      732145566551
      6178160325579
      18481070517

  · exact q3 58
      5703121337598301
      510012983292487
      9513365907548067
      929665724606735

  · exact q3 60
      0x25e997a4062aa3
      0x25e997a4062aa3
      7537585763441771
      7537585830550635

  · exact q3 64
      0x995c5c566ff84f
      0x719620ea4946ca1
      0x979a9235cae3a4b
      84329975422712031

  · exact q3 66
      0x1439ac94c7afc8bb
      0x23e510919395e47b
      0xd2e3d7650a43e45
      99956141868982957

  · exact q3 72
      0xa2cca4f0daccbaff
      0x6e715ba3d4468e87b
      0x52316f5b36f051cd7
      0x4b970cd681c94c51

  · exact q3 80
      0x601e6605aa9a5a665f
      0x601e6615aa9a5a665f
      0x61e199eb55354b335f
      0x61e199eb55354b334f

  · exact q3 84
      0x908e9171cb7078694e9b
      0xa99ad36936a5ac5c6ab1
      0xbba3b9d41dc4246c91
      0x6ef4de56fc1478c771f

  · exact q3 88
      0x52aaeb89e42de84e37
      0x51b92492238c39d9ea43f
      0x76db6138ebaa513366647
      0x2b52ea56db6e0e3ce1faf

  · exact q3 92
      0xc6ca2c5d64e7fcb16a5cb
      0x12f03e24cc70a8212cdc55
      0x5121c68677e25f5251bdd3
      0x3d2b2de66a19a2bbcf448f

  · exact q29 99
      0x52f6796190b554bd9e58642d5
      0x4ed35f3c4ea7ec4b2830ec56
      0x4ed35f3c4eafec4b2830ec54
      0xb3e47713e6842cf91dc4f9a0
  · exact q3 102
      0x1177ec7d5e86ca27593d0a839
      0x5687a192d7193d099d7b765d
      0x16b3e287832c92d711c631bb
      0x874431410bd38cdb19157a69

  · exact q3 106
      0x2b3184ae5864e0f9da9ee5b
      0x4c9bca1fa094dab1ca550ee2b
      0x29ef886191b4e928922e454367
      0xf0b6748cfae4f7442e054d1d7

  · exact q3 108
      0x330e6da569263ccfe2afc38157
      0x221b75b892ac71688c8da0397
      0x7288e9da0689f961bc7ab89ad
      0xa326f3a91da923cede1549acd

  · exact q3 112
      0x6a9ff8cbbe964c5e2e6cb41167
      0x4e6f3149e45e9ea18d23cdd5297
      0x3846eb7964a8886b81c18af2c95
      0x1762ec6b591bc5265f063021ab

  · exact q3 118
      0x1298b908950746db321f4cacbd69
      0x11d5231834d6a5550e5364e670ff
      0x48078b79b94f2a06db96459b8a3d
      0x12138e0aeb5f459cc7077024f4e3d

  · exact q3 126
      0xb4b3ee337d58b972a099c419697f17
      0x3b290ec72e59b5a689e20a2565ae43
      0xabb9371d8eb6de0fe52bdb3c7b675
      0xa3321e9eba0fd98d53bf3aa1f7cdaf

  · exact q3 132
      0x768fc146eb6ef5949c71b594224a275f
      0x4b16f4e37b93d166a8c4a68ebea1a7f
      0xfe1857df1653315668bc99ec72768d3
      0x19176894230faddc1e4ad18ac18d851

  · exact q3 144
      0x9e86ffa3a7a7dab1151e43abb9520d0d1d
      0x4e289b97a71cfc7a836d756d3a6579ba56f
      0x1479ec5cc4d1ce579adc2e5b67bfb04fd95
      0x4b62917c94c2718e9b98b90a32ff16481b

  · exact q29 147
      0xfd48608d174ef9ed407f52182345d3be7b501
      0x11c362e55fe4272dba7b8f2746a806f634916
      0x11c362e55fe4272dbafb8f2746a806f634914
      0x2b368e74361738b66a4acda39d0d85ce2d9a8
  · exact q3 150
      0x4b6b933070daa4f1f336292dfea3dca58875
      0x289633184d717546816083d6553238761fd3
      0x4b4e10e24ccaa497bdb54be40f562fa2370d
      0x52676b2c7d7111f518e2762c9f4e06e8de1

  · exact q3 152
      0x565513dac7d97ded7b70ed92466357438ef5
      0x679e50f072b0cea1be0e5108334f9151b9dd5
      0x507d86daa0cacda11323f58f04e125eb5633
      0x13b61e568b8995343e720b6794b7650b9059

  · exact q3 162
      0x11bc0c252de7e13bf554c3932d3bc234b363cd55
      0x2f593c5719b0149499410e0563a1e31b6ea66d5
      0x321f5f4ad90091ae1c67627d06dd5f2c5e9d675
      0xa7c4339baf0b99238a5d13a5b4765c8086833d

  · exact q29 165
      0x3c44a12dbf34aed56707c0776b5a481495daace0f8
      0x3d4e9ee0dd9016ef23ce38562c23e44402dde479c7
      0x759ed167e302cd3b3b9af14c25d3038059a367735
      0x2da6ac01d3b04261b92abdb4d5a03a71f7b3c8daa8

lemma h0x : HI 0 :=
  ⟨0, λ i ↦ Fin.elim0 i, by ext i; exact Fin.elim0 i⟩

lemma allH :
    ∀ k, k ≤ 167 → HI (4 * k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | hodd
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact h0x
      · exact q0 (by ring) (q27 (ih j (by omega) (by omega)))
    · exact oddH k hk hodd

lemma bound :
    672 ≤ Hadamard.hadamardConstant := by
  unfold Hadamard.hadamardConstant
  refine le_iInf₂ (λ k hk ↦ ?_)
  by_cases hk' : k ≤ 167
  · exact absurd (isH (allH k hk')) hk
  · have : (672 : ℕ) ≤ 4 * k := by omega
    exact_mod_cast this

end OMAHad

theorem OMA.solution : type_of% @Hadamard.HadamardConjecture.variants.«167» :=
  lt_of_lt_of_le (by norm_num : (668 : ℕ∞) < 672) OMAHad.bound
