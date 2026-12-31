import OMAStatements.S_oeis_a039661

-- Problem: A039661, exp(Pi) = Sum_{k>=0} A132136(k+1) / exp(k Pi), A132136 = 16 q (psi(q^2) / phi(-q))^4.
-- The theta-function lemmas are those of the merged proof of oeis-a004405 (by @sobrien032); its
-- Jacobi transformation step gives theta_4(e^-pi) = Sum_{n in ℤ} e^(-pi (2n+1)^2 / 4) =
-- 2 e^(-pi/4) psi(e^(-2pi)), so 16 psi(e^(-2pi))^4 / theta_4(e^-pi)^4 = e^pi. Its majorant argument
-- sums 1 / phi(-q), and the fourth powers and products are Cauchy products of absolutely
-- convergent series.
namespace NeonProof
noncomputable section

open Nat renaming le_self_pow → pwN, cast_add → cA, cast_pow → cP
open MeasureTheory Filter Topology
open OMA.S_oeis_a039661
alias gsR := summable_geometric_of_lt_one
alias pwL := pow_le_pow_of_le_one
alias abN := abs_of_nonneg
open Real renaming exp → exR, pi → πR, exp_pos → exPos, norm_eq_abs → normAbs, exp_nat_mul → exNat, exp_lt_one_iff → exLt, exp_neg → exNeg, pi_pos → piPos
open OMA.S_oeis_a039661 renaming theta3Coeff → cfT, phiNeg → ph, psiSq → ps, conv → cv, A132136 → seqA
open Finset renaming range → rng, sum_mul → sumM
open Int renaming natAbs → na, natAbs_natCast → naN, natAbs_neg → naM, natAbs_zero → na0,
  cast_neg → iNeg, cast_mul → iMul, cast_one → iOne, cast_sum → iSum
open Summable renaming of_nonneg_of_le → sumOfLE
open Sum renaming inl → sL, inr → sR

open _root_ renaming Summable → Sm, HasSum → HS, pow_succ → pS, mul_left_comm → mLC,
  mul_assoc → maL, abs_mul → amL, mul_comm → mcL, one_mul → m1L, mul_one → m1R, pow_nonneg → pNN
open Function renaming Injective → Inj


/- Part 1: Theta functions and algebraic/modular identities -/

def sgn (n : ℤ) : ℝ := if n % 2 = 0 then 1 else -1

lemma sgn_neg (n : ℤ) : sgn (-n) = sgn n := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma sgn_two_mul (k : ℤ) : sgn (2 * k) = 1 := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma sgn_two_mul_add_one (k : ℤ) : sgn (2 * k + 1) = -1 := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma sgn_zero : sgn 0 = 1 := by
  simp [sgn]

lemma abs_sgn (n : ℤ) : |sgn n| = 1 := by
  unfold sgn
  split_ifs <;> norm_num

def θ3 (q : ℝ) : ℝ := ∑' n : ℤ, q ^ (na n ^ 2)

def θ4 (q : ℝ) : ℝ := ∑' n : ℤ, sgn n * q ^ (na n ^ 2)

def θodd (q : ℝ) : ℝ := ∑' n : ℤ, q ^ (na (2 * n + 1) ^ 2)

def parityE : ℤ ⊕ ℤ ≃ ℤ where
  toFun
    | sL k => 2 * k
    | sR k => 2 * k + 1
  invFun n :=
    if n % 2 = 0 then sL (n / 2) else sR ((n - 1) / 2)
  left_inv x := by
    rcases x with k | k <;> simp only <;> split_ifs <;>
      first | omega | (congr 1; omega)
  right_inv n := by
    simp only
    split_ifs <;> dsimp <;> omega

lemma natAbs_sq_two_mul (k : ℤ) : na (2 * k) ^ 2 = 4 * na k ^ 2 := by
  zify
  simp only [sq_abs]
  ring

variable {q : ℝ}

lemma sumAbs (q0 : 0 ≤ q) (q1 : q < 1) :
    Sm (λ n : ℤ => q ^ na n) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using gsR q0 q1

lemma sum3 (q0 : 0 ≤ q) (q1 : q < 1) :
    Sm (λ n : ℤ => q ^ (na n ^ 2)) := by
  refine sumOfLE (λ n ↦ pNN q0 _) (λ n ↦ ?_)
    (sumAbs q0 q1)
  exact pwL q0 q1.le (pwN (by decide) (na n))

lemma summable_norm_theta4 (q0 : 0 ≤ q) (q1 : q < 1) :
    Sm (λ n : ℤ => ‖sgn n * q ^ (na n ^ 2)‖) := by
  have h : (λ n : ℤ => ‖sgn n * q ^ (na n ^ 2)‖) = λ n : ℤ => q ^ (na n ^ 2) := by
    ext n
    rw [normAbs, amL, abs_sgn, m1L, abN (pNN q0 _)]
  rw [h]
  exact sum3 q0 q1

lemma sum4 (q0 : 0 ≤ q) (q1 : q < 1) :
    Sm (λ n : ℤ => sgn n * q ^ (na n ^ 2)) :=
  (summable_norm_theta4 q0 q1).of_norm

lemma summable_thetaodd (q0 : 0 ≤ q) (q1 : q < 1) :
    Sm (λ n : ℤ => q ^ (na (2 * n + 1) ^ 2)) := by
  refine sumOfLE (λ n ↦ pNN q0 _) (λ n ↦ ?_)
    (sumAbs q0 q1)
  have hle : na n ≤ na (2 * n + 1) ^ 2 := by
    have h1 : na n ≤ na (2 * n + 1) := by omega
    exact h1.trans (pwN (by decide) _)
  exact pwL q0 q1.le hle

lemma tsum_sum_equiv {α β γ : Type*} (e : α ⊕ β ≃ γ) {f : γ → ℝ} (hf : Sm f) :
    ∑' c : γ, f c = (∑' a : α, f (e (sL a))) + (∑' b : β, f (e (sR b))) := by
  rw [← e.tsum_eq f]
  have h := e.summable_iff.2 hf
  exact Summable.tsum_sum (f := λ x ↦ f (e x))
    (h.comp_injective Sum.inl_injective) (h.comp_injective Sum.inr_injective)

lemma tsum_int_of_even {f : ℤ → ℝ} (hf : Sm f) (heven : ∀ n, f (-n) = f n) :
    ∑' n : ℤ, f n = f 0 + 2 * ∑' k : ℕ, f ((k : ℤ) + 1) := by
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (f := f) heven hf]
  simp [tsum_pnat_eq_tsum_succ (f := λ n : ℕ ↦ f n), two_mul]

lemma theta3Sum (q0 : 0 ≤ q) (q1 : q < 1) :
    θ3 q = 1 + 2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
  unfold θ3
  rw [tsum_int_of_even (sum3 q0 q1) (λ n ↦ by simp)]
  simp only [na0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero]
  have h : (λ k : ℕ => q ^ (((k : ℤ) + 1).natAbs ^ 2)) = λ k : ℕ => q ^ ((k + 1) ^ 2) := by
    ext k
    have hk : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [hk]
  rw [h]

lemma theta4Sum (q0 : 0 ≤ q) (q1 : q < 1) :
    θ4 q = 1 + 2 * ∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by
  unfold θ4
  rw [tsum_int_of_even (sum4 q0 q1) (λ n ↦ by simp [sgn_neg])]
  simp only [sgn_zero, na0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    pow_zero, m1R]
  have h : (λ k : ℕ => sgn ((k : ℤ) + 1) * q ^ (((k : ℤ) + 1).natAbs ^ 2)) =
      λ k : ℕ => sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by
    ext k
    have hk : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [hk]
  rw [h]

lemma tsum_pow_succ_le_geom (q0 : 0 ≤ q) (q1 : q < 1) :
    ∑' k : ℕ, q ^ ((k + 1) ^ 2) ≤ q / (1 - q) := by
  have hgeom : Sm (λ k : ℕ => q * q ^ k) :=
    (gsR q0 q1).mul_left q
  have hsq : Sm (λ k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine sumOfLE (λ k ↦ pNN q0 _) (λ k ↦ ?_) hgeom
    rw [← pow_succ']
    exact pwL q0 q1.le (pwN (by decide) (k + 1))
  calc ∑' k : ℕ, q ^ ((k + 1) ^ 2)
      ≤ ∑' k : ℕ, q * q ^ k := by
        refine hsq.tsum_le_tsum (λ k ↦ ?_) hgeom
        rw [← pow_succ']
        exact pwL q0 q1.le (pwN (by decide) (k + 1))
    _ = q * ∑' k : ℕ, q ^ k := tsum_mul_left
    _ = q * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one q0 q1]
    _ = q / (1 - q) := by ring

lemma one_le_θ3 (q0 : 0 ≤ q) (q1 : q < 1) : 1 ≤ θ3 q := by
  rw [theta3Sum q0 q1]
  have hnn : 0 ≤ ∑' k : ℕ, q ^ ((k + 1) ^ 2) :=
    tsum_nonneg (λ k ↦ pNN q0 _)
  linarith

lemma θ3_le_bound (q0 : 0 ≤ q) (q1 : q < 1) :
    θ3 q ≤ 1 + 2 * (q / (1 - q)) := by
  rw [theta3Sum q0 q1]
  linarith [tsum_pow_succ_le_geom q0 q1]

lemma abs_θ4_sub_one_le (q0 : 0 ≤ q) (q1 : q < 1) :
    |θ4 q - 1| ≤ 2 * (q / (1 - q)) := by
  rw [theta4Sum q0 q1]
  have h1 : 1 + 2 * ∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) - 1 =
      2 * ∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by ring
  rw [h1, amL, abN (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq : Sm (λ k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine sumOfLE (λ k ↦ pNN q0 _) (λ k ↦ ?_)
      ((gsR q0 q1).mul_left q)
    rw [← pow_succ']
    exact pwL q0 q1.le (pwN (by decide) (k + 1))
  have hnorm : Sm (λ k : ℕ => ‖sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)‖) := by
    have heq : (λ k : ℕ => ‖sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)‖) =
        λ k : ℕ => q ^ ((k + 1) ^ 2) := by
      ext k
      rw [normAbs, amL, abs_sgn, m1L, abN (pNN q0 _)]
    rw [heq]
    exact hsq
  have habs : |∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)| ≤
      ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
    have hle := norm_tsum_le_tsum_norm hnorm
    rw [normAbs] at hle
    refine hle.trans_eq ?_
    congr 1
    ext k
    rw [normAbs, amL, abs_sgn, m1L, abN (pNN q0 _)]
  linarith [tsum_pow_succ_le_geom q0 q1]

lemma θ4_pos_of_lt_third (q0 : 0 ≤ q) (hq3 : q < 1 / 3) : 0 < θ4 q := by
  have q1 : q < 1 := by linarith
  have h := (abs_le.1 (abs_θ4_sub_one_le q0 q1)).1
  have hfrac : 2 * (q / (1 - q)) < 1 := by
    rw [mul_div_assoc', div_lt_one (by linarith)]
    linarith
  linarith

lemma θ3_split_parity {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    θ3 r = θ3 (r ^ 4) + θodd r := by
  unfold θ3 θodd
  rw [tsum_sum_equiv parityE (sum3 hr0 hr1)]
  congr 1
  congr 1
  ext k
  change r ^ (na (2 * k) ^ 2) = (r ^ 4) ^ (na k ^ 2)
  rw [natAbs_sq_two_mul, pow_mul]

lemma θ3_add_θ4 (q0 : 0 ≤ q) (q1 : q < 1) :
    θ3 q + θ4 q = 2 * θ3 (q ^ 4) := by
  unfold θ3 θ4
  rw [← (sum3 q0 q1).tsum_add (sum4 q0 q1)]
  have hSum : Sm (λ n : ℤ => q ^ (na n ^ 2) + sgn n * q ^ (na n ^ 2)) :=
    (sum3 q0 q1).add (sum4 q0 q1)
  rw [tsum_sum_equiv parityE hSum]
  have hodd : (λ k : ℤ =>
      q ^ (na (parityE (sR k)) ^ 2) +
        sgn (parityE (sR k)) * q ^ (na (parityE (sR k)) ^ 2)) =
      λ _ ↦ 0 := by
    ext k
    change q ^ (na (2 * k + 1) ^ 2) + sgn (2 * k + 1) * q ^ (na (2 * k + 1) ^ 2) = 0
    rw [sgn_two_mul_add_one]; ring
  rw [hodd, tsum_zero, add_zero, ← tsum_mul_left]
  congr 1
  ext k
  change q ^ (na (2 * k) ^ 2) + sgn (2 * k) * q ^ (na (2 * k) ^ 2) =
    2 * (q ^ 4) ^ (na k ^ 2)
  rw [sgn_two_mul, natAbs_sq_two_mul, pow_mul]
  ring

lemma θ3_exp_eq_tsum (a : ℝ) :
    θ3 (exR (-πR * a)) = ∑' n : ℤ, exR (-πR * a * (n : ℝ) ^ 2) := by
  unfold θ3
  congr 1
  ext n
  rw [← exNat]
  congr 1
  have hn : ((na n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
    rw [cP, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [hn]
  ring

lemma expBound : exR (-πR) < 1 / 20 := by
  have hpi : (3 : ℝ) < πR := Real.pi_gt_three
  have he : (2.718 : ℝ) < exR 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (20 : ℝ) < exR 3 := by
    have heq : exR 3 = exR 1 ^ 3 := by
      rw [← exNat]; norm_num
    rw [heq]
    nlinarith [sq_nonneg (exR 1 - 2.718)]
  have hlt : (20 : ℝ) < exR πR := h3.trans (Real.exp_lt_exp.2 hpi)
  rw [exNeg, inv_lt_comm₀ (exPos _) (by norm_num)]
  simpa using hlt

/- Part 2: AGM integral and evaluation via the Beta/Gamma integral -/

/- Part 3: Series convergence, Cauchy products, and final solution -/

lemma theta3Coeff_nonneg (n : ℕ) : (0 : ℤ) ≤ cfT n := by
  unfold cfT
  split_ifs <;> norm_num

lemma theta3Coeff_zero : cfT 0 = 1 := by
  simp [cfT]

lemma sumSquares (q0 : 0 ≤ q) (q1 : q < 1) : Sm (λ k : ℕ => q ^ ((k + 1) ^ 2)) := by
  refine sumOfLE (λ k ↦ pNN q0 _) (λ k ↦ ?_)
    ((gsR q0 q1).mul_left q)
  rw [← pow_succ']
  exact pwL q0 q1.le (pwN (by decide) (k + 1))

-- Both theta series have the same sparse support. Separate the common
-- square-index calculation from the choice of signs.
lemma signedSquares {q : ℝ} (g : ℕ → ℝ) (hg : g 0 = 1)
    (hs : Sm (λ k : ℕ => g ((k+1)^2) * q ^ ((k+1)^2))) :
    HS (λ n : ℕ => g n * (cfT n : ℝ) * q ^ n)
      (1 + 2 * ∑' k : ℕ, g ((k+1)^2) * q ^ ((k+1)^2)) := by
  set f : ℕ → ℝ := λ n ↦ g n * (cfT n : ℝ) * q ^ n
  have hsq_inj : Inj (λ k : ℕ => k ^ 2) := by
    intro i j hij
    have : i * i = j * j := by simpa [sq] using hij
    exact Nat.mul_self_inj.1 this
  have hsupport : ∀ n, n ∉ Set.range (λ k : ℕ => k ^ 2) → f n = 0 := by
    intro n hn
    have hnsq : ¬ IsSquare n := by
      rintro ⟨k, rfl⟩
      exact hn ⟨k, by ring⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hn ⟨0, by ring⟩
    simp [f, cfT, hn0, hnsq]
  rw [← hsq_inj.hasSum_iff hsupport]
  have hcomp : (f ∘ λ k : ℕ => k ^ 2) =
      λ k : ℕ => if k = 0 then 1 else 2 * (g (k ^ 2) * q ^ (k ^ 2)) := by
    ext k
    cases k with
    | zero => simp [f, hg, theta3Coeff_zero]
    | succ k =>
      have hsq : IsSquare ((k + 1) ^ 2) := ⟨k + 1, by ring⟩
      simp [f, cfT, hsq]
      ring
  rw [hcomp, ← hasSum_nat_add_iff' 1]
  simpa using hs.hasSum.mul_left 2

lemma hasSum_theta3Coeff (q0 : 0 ≤ q) (q1 : q < 1) :
    HS (λ n : ℕ => (cfT n : ℝ) * q ^ n) (θ3 q) := by
  rw [theta3Sum q0 q1]
  simpa using signedSquares (q := q) (λ _ ↦ 1) rfl
    (by simpa using sumSquares q0 q1)

lemma abs_phiNeg (m : ℕ) :
    |(ph m : ℝ)| = (cfT m : ℝ) := by
  have h0 : (0 : ℝ) ≤ (cfT m : ℝ) := by
    exact_mod_cast theta3Coeff_nonneg m
  simp only [ph, iMul, Int.cast_pow, iNeg, iOne,
    amL, abs_pow, abs_neg, abs_one, one_pow, m1L, abN h0]

-- A geometric majorant suffices since every coefficient of phiNeg is at most 2 in absolute value.
lemma bound_inv (n : ℕ) : |(inv n : ℝ)| ≤ 3 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [inv]
    | succ n =>
      simp only [inv, iNeg, iSum, iMul, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ k : Fin (n+1), (3:ℝ) ^ k.val * 2 := by
          refine Finset.sum_le_sum λ k _ ↦ ?_
          rw [amL, abs_phiNeg]
          refine mul_le_mul (ih k.1 k.2) ?_ (by exact_mod_cast theta3Coeff_nonneg _) (by positivity)
          unfold cfT
          split_ifs <;> norm_num
        _ ≤ 3 ^ (n+1) := by
          rw [Fin.sum_univ_eq_sum_range (λ k ↦ (3:ℝ) ^ k * 2), ← sumM]
          linarith [geom_sum_mul (3:ℝ) (n+1)]

lemma summable_norm_a_mul_pow :
    Sm (λ n : ℕ => ‖(inv n : ℝ) * exR (-πR) ^ n‖) := by
  set x := exR (-πR)
  have h : 0 ≤ x := (exPos _).le
  have g : 3 * x < 1 := by
    have := expBound
    norm_num at this
    linarith
  refine sumOfLE (λ _ ↦ norm_nonneg _) (λ n ↦ ?_)
    (gsR (by positivity) g)
  rw [norm_mul, normAbs, Real.norm_of_nonneg (pNN h _), mul_pow]
  exact mul_le_mul_of_nonneg_right (bound_inv n) (pNN h _)

lemma neg_one_pow_sq_eq_sgn (k : ℕ) : ((-1 : ℝ)) ^ (k ^ 2) = sgn (k : ℤ) := by
  rcases Nat.even_or_odd k with h | h
  · rw [(Nat.even_pow.2 ⟨h, by norm_num⟩).neg_one_pow]
    obtain ⟨j, hj⟩ := h
    have e : (k : ℤ) = 2 * (j : ℤ) := by omega
    rw [e, sgn_two_mul]
  · rw [(Odd.pow h : Odd (k ^ 2)).neg_one_pow]
    obtain ⟨j, hj⟩ := h
    have e : (k : ℤ) = 2 * (j : ℤ) + 1 := by omega
    rw [e, sgn_two_mul_add_one]

lemma hasSum_phiNeg (q0 : 0 ≤ q) (q1 : q < 1) :
    HS (λ n : ℕ => (ph n : ℝ) * q ^ n) (θ4 q) := by
  have h0 := sumSquares q0 q1
  have hsumm : Sm (λ k : ℕ => sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)) := by
    refine Summable.of_norm ?_
    refine h0.congr (λ k ↦ ?_)
    rw [norm_mul, normAbs, abs_sgn, m1L, normAbs,
      abN (pNN q0 _)]
  rw [theta4Sum q0 q1]
  simpa only [ph, iMul, Int.cast_pow, iNeg, iOne, neg_one_pow_sq_eq_sgn, cA, Nat.cast_one] using
    signedSquares (q := q) (λ n ↦ (-1) ^ n) (pow_zero _)
      (by simpa only [neg_one_pow_sq_eq_sgn, cA, Nat.cast_one] using hsumm)

lemma phiNeg_zero : ph 0 = 1 := by
  simp [ph, theta3Coeff_zero]


lemma inv_facts :
    Sm (λ k : ℕ => ‖(inv k : ℝ) * exR (-πR) ^ k‖) ∧
    HS (λ k : ℕ => (inv k : ℝ) * exR (-πR) ^ k) (1 / θ4 (exR (-πR))) := by
  set x := exR (-πR)
  have hx0 : 0 ≤ x := (exPos _).le
  have hx1 : x < 1 := expBound.trans (by norm_num)
  have hx3 : x < 1 / 3 := expBound.trans (by norm_num)
  -- the series of 1 / theta_4
  have ha_norm : Sm (λ k : ℕ => ‖(inv k : ℝ) * x ^ k‖) :=
    summable_norm_a_mul_pow
  have hp_has : HS (λ m : ℕ => (ph m : ℝ) * x ^ m) (θ4 x) :=
    hasSum_phiNeg hx0 hx1
  have hp_norm : Sm (λ m : ℕ => ‖(ph m : ℝ) * x ^ m‖) := by
    have heq : (λ m : ℕ => ‖(ph m : ℝ) * x ^ m‖) =
        λ m ↦ (cfT m : ℝ) * x ^ m := by
      ext m
      rw [norm_mul, normAbs, abs_phiNeg, normAbs,
        abN (pNN hx0 m)]
    rw [heq]
    exact (hasSum_theta3Coeff hx0 hx1).summable
  have hmul := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_norm hp_norm
  rw [hp_has.tsum_eq] at hmul
  have hinner : ∀ n : ℕ,
      (∑ k ∈ rng (n + 1),
        ((inv k : ℝ) * x ^ k) *
          ((ph (n - k) : ℝ) * x ^ (n - k))) =
      if n = 0 then 1 else 0 := by
    intro n
    cases n with
    | zero =>
      simp [inv, phiNeg_zero]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hfactor : (∑ k ∈ rng (n + 2),
          ((inv k : ℝ) * x ^ k) *
            ((ph (n + 1 - k) : ℝ) * x ^ (n + 1 - k))) =
          (∑ k ∈ rng (n + 2),
            (inv k : ℝ) * (ph (n + 1 - k) : ℝ)) *
            x ^ (n + 1) := by
        rw [sumM]
        refine Finset.sum_congr rfl (λ k hk ↦ ?_)
        have hkn : k ≤ n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hpow : x ^ k * x ^ (n + 1 - k) = x ^ (n + 1) := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
        calc (inv k : ℝ) * x ^ k *
              ((ph (n + 1 - k) : ℝ) * x ^ (n + 1 - k))
            = (inv k : ℝ) * (ph (n + 1 - k) : ℝ) *
                (x ^ k * x ^ (n + 1 - k)) := by ring
          _ = _ := by rw [hpow]
      rw [hfactor]
      have hzero : (∑ k ∈ rng (n + 2),
          (inv k : ℝ) * (ph (n + 1 - k) : ℝ)) = 0 := by
        rw [Finset.sum_range_succ, Nat.sub_self, phiNeg_zero, iOne, m1R]
        simp only [inv, iNeg, iSum, iMul]
        rw [Fin.sum_univ_eq_sum_range (λ k ↦
          (inv k : ℝ) * (ph (n + 1 - k) : ℝ))]
        ring
      rw [hzero, zero_mul]
  have hrhs : (∑' n : ℕ, ∑ k ∈ rng (n + 1),
      ((inv k : ℝ) * x ^ k) *
        ((ph (n - k) : ℝ) * x ^ (n - k))) = 1 := by
    simp only [hinner, tsum_ite_eq]
  rw [hrhs] at hmul
  have h4pos : 0 < θ4 x := θ4_pos_of_lt_third hx0 hx3
  have hinv : (∑' k : ℕ, (inv k : ℝ) * x ^ k) = 1 / θ4 x := by
    rw [eq_div_iff h4pos.ne']
    exact hmul
  exact ⟨ha_norm, by rw [← hinv]; exact ha_norm.of_norm.hasSum⟩

lemma conv_hasSum {f g : ℕ → ℤ} {x F G : ℝ}
    (hf : Sm (λ n ↦ ‖(f n : ℝ) * x ^ n‖)) (hg : Sm (λ n ↦ ‖(g n : ℝ) * x ^ n‖))
    (hF : HS (λ n ↦ (f n : ℝ) * x ^ n) F) (hG : HS (λ n ↦ (g n : ℝ) * x ^ n) G) :
    Sm (λ n ↦ ‖(cv f g n : ℝ) * x ^ n‖) ∧
    HS (λ n ↦ (cv f g n : ℝ) * x ^ n) (F * G) := by
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg
  have hsumm := summable_norm_sum_mul_range_of_summable_norm hf hg
  have hcoef : ∀ n : ℕ, (∑ k ∈ rng (n + 1),
      ((f k : ℝ) * x ^ k) * ((g (n - k) : ℝ) * x ^ (n - k))) = (cv f g n : ℝ) * x ^ n := by
    intro n
    simp only [cv, iSum, iMul, sumM]
    refine Finset.sum_congr rfl (λ k hk ↦ ?_)
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hpow : x ^ k * x ^ (n - k) = x ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [← hpow]
    ring
  simp only [hcoef] at hprod hsumm
  rw [hF.tsum_eq, hG.tsum_eq] at hprod
  exact ⟨hsumm, by rw [hprod]; exact hsumm.of_norm.hasSum⟩

lemma summable_psi {y : ℝ} (y0 : 0 ≤ y) (y1 : y < 1) :
    Sm (λ k : ℕ => y ^ (k * (k + 1))) := by
  refine sumOfLE (λ k ↦ pNN y0 _) (λ k ↦ ?_)
    (gsR y0 y1)
  exact pwL y0 y1.le (by nlinarith)

lemma hasSum_psiSq {y : ℝ} (y0 : 0 ≤ y) (y1 : y < 1) :
    HS (λ n : ℕ => (ps n : ℝ) * y ^ n) (∑' k : ℕ, y ^ (k * (k + 1))) := by
  have hinj : Inj (λ k : ℕ => k * (k + 1)) := by
    intro a b hab
    simp only at hab
    rcases lt_trichotomy a b with h | h | h
    · have : a * (a + 1) < b * (b + 1) := Nat.mul_lt_mul'' h (by omega)
      omega
    · exact h
    · have : b * (b + 1) < a * (a + 1) := Nat.mul_lt_mul'' h (by omega)
      omega
  have hsupp : ∀ n ∉ Set.range (λ k : ℕ => k * (k + 1)),
      (ps n : ℝ) * y ^ n = 0 := by
    intro n hn
    have : ¬ ∃ k : ℕ, k * (k + 1) = n := λ ⟨k, hk⟩ ↦ hn ⟨k, hk⟩
    simp [ps, this]
  rw [← hinj.hasSum_iff hsupp]
  have : ((λ n : ℕ => (ps n : ℝ) * y ^ n) ∘ λ k : ℕ => k * (k + 1)) =
      λ k : ℕ => y ^ (k * (k + 1)) := by
    ext k
    simp [ps]
  rw [this]
  exact (summable_psi y0 y1).hasSum

lemma norm_psi {y : ℝ} (y0 : 0 ≤ y) (y1 : y < 1) :
    Sm (λ n : ℕ => ‖(ps n : ℝ) * y ^ n‖) := by
  refine (hasSum_psiSq y0 y1).summable.congr (λ n ↦ ?_)
  have h0 : (0 : ℝ) ≤ (ps n : ℝ) := by
    unfold ps
    split_ifs <;> norm_num
  rw [normAbs, abN (mul_nonneg h0 (pNN y0 n))]

lemma θ4_exp_neg_pi_eq_θodd : θ4 (exR (-πR)) = θodd (exR (-πR / 4)) := by
  set r := exR (-πR / 4)
  have hr0 : 0 ≤ r := (exPos _).le
  have hr1 : r < 1 := by
    rw [exLt]
    linarith [piPos]
  have hr4 : r ^ 4 = exR (-πR) := by
    rw [← exNat]; congr 1; ring
  have hr16 : (r ^ 4) ^ 4 = exR (-πR * 4) := by
    rw [← pow_mul, ← exNat]; congr 1; ring
  have hmod : 2 * θ3 ((r ^ 4) ^ 4) = θ3 r := by
    rw [hr16, θ3_exp_eq_tsum 4]
    have h := Real.tsum_exp_neg_mul_int_sq (by norm_num : (0 : ℝ) < 4)
    rw [h]
    have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    rw [h4half]
    have hrec : ∑' n : ℤ, exR (-πR / 4 * (n : ℝ) ^ 2) = θ3 r := by
      have hr_eq : r = exR (-πR * (1 / 4)) := by
        simp only [r]; congr 1; ring
      rw [hr_eq, θ3_exp_eq_tsum (1 / 4)]
      congr 1; ext n; congr 1; ring
    rw [hrec]
    ring
  have hsplit := θ3_split_parity hr0 hr1
  have hq40 : 0 ≤ r ^ 4 := pNN hr0 4
  have hq41 : r ^ 4 < 1 := by
    rw [hr4, exLt]; linarith [piPos]
  have hadd := θ3_add_θ4 hq40 hq41
  rw [hr4] at hsplit hadd hmod
  linarith


lemma θodd_eq_psi {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    θodd r = 2 * r * ∑' k : ℕ, (r ^ 4) ^ (k * (k + 1)) := by
  have hs := summable_thetaodd hr0 hr1
  have hs1 : Sm (λ n : ℕ => r ^ (na (2 * (n : ℤ) + 1) ^ 2)) :=
    hs.comp_injective Nat.cast_injective
  have hs2 : Sm (λ n : ℕ => r ^ (na (2 * (-((n : ℤ) + 1)) + 1) ^ 2)) :=
    hs.comp_injective (λ a b h ↦ by
      have : ((a : ℤ) + 1) = ((b : ℤ) + 1) := neg_inj.1 h
      exact_mod_cast add_right_cancel this)
  have key : ∀ n : ℕ, r ^ ((2 * n + 1) ^ 2) = r * (r ^ 4) ^ (n * (n + 1)) := by
    intro n
    have hexp : (2 * n + 1) ^ 2 = 4 * (n * (n + 1)) + 1 := by ring
    rw [hexp, pS, pow_mul, mcL]
  have e1 : ∀ n : ℕ, r ^ (na (2 * (n : ℤ) + 1) ^ 2) = r * (r ^ 4) ^ (n * (n + 1)) := by
    intro n
    have h : na (2 * (n : ℤ) + 1) = 2 * n + 1 := by
      rw [show (2 * (n : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring, naN]
    rw [h]
    exact key n
  have e2 : ∀ n : ℕ, r ^ (na (2 * (-((n : ℤ) + 1)) + 1) ^ 2) = r * (r ^ 4) ^ (n * (n + 1)) := by
    intro n
    have h : na (2 * (-((n : ℤ) + 1)) + 1) = 2 * n + 1 := by
      rw [show (2 * (-((n : ℤ) + 1)) + 1) = -((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
        naM, naN]
    rw [h]
    exact key n
  have hsplit := tsum_of_nat_of_neg_add_one
    (f := λ n : ℤ => r ^ (na (2 * n + 1) ^ 2)) hs1 hs2
  have hθ : θodd r = ∑' n : ℤ, r ^ (na (2 * n + 1) ^ 2) := rfl
  have h1 : (∑' n : ℕ, r ^ (na (2 * (n : ℤ) + 1) ^ 2)) =
      ∑' n : ℕ, r * (r ^ 4) ^ (n * (n + 1)) := tsum_congr e1
  have h2 : (∑' n : ℕ, r ^ (na (2 * (-((n : ℤ) + 1)) + 1) ^ 2)) =
      ∑' n : ℕ, r * (r ^ 4) ^ (n * (n + 1)) := tsum_congr e2
  rw [hθ, hsplit, h1, h2, tsum_mul_left]
  ring

lemma main_proof :
    HS (λ k : ℕ => (seqA (k + 1) : ℝ) / exR ((k : ℝ) * πR))
      (exR πR) := by
  set x := exR (-πR)
  have hx0 : 0 ≤ x := (exPos _).le
  have hx3 : x < 1 / 3 := expBound.trans (by norm_num)
  have hx1 : x < 1 := hx3.trans (by norm_num)
  obtain ⟨hin, hih⟩ := inv_facts
  have hpn := norm_psi hx0 hx1
  have hph := hasSum_psiSq hx0 hx1
  obtain ⟨n2, h2⟩ := conv_hasSum hpn hpn hph hph
  obtain ⟨n4, h4⟩ := conv_hasSum n2 n2 h2 h2
  obtain ⟨m2, g2⟩ := conv_hasSum hin hin hih hih
  obtain ⟨m4, g4⟩ := conv_hasSum m2 m2 g2 g2
  obtain ⟨-, hc⟩ := conv_hasSum n4 m4 h4 g4
  set P := ∑' k : ℕ, x ^ (k * (k + 1))
  set r := exR (-πR / 4)
  have hr0 : 0 ≤ r := (exPos _).le
  have hr1 : r < 1 := by
    rw [exLt]
    linarith [piPos]
  have hr4 : r ^ 4 = x := by
    rw [← exNat]; congr 1; ring
  have hθ : θ4 x = 2 * r * P := by
    rw [θ4_exp_neg_pi_eq_θodd, θodd_eq_psi hr0 hr1, hr4]
  have h4pos : 0 < θ4 x := θ4_pos_of_lt_third hx0 hx3
  have hrpos : 0 < r := exPos _
  have hP : 0 < P := by
    have : 0 < 2 * r * P := hθ ▸ h4pos
    by_contra h
    have h' : P ≤ 0 := le_of_not_gt h
    nlinarith
  have hval : 16 * (P * P * (P * P) * (1 / θ4 x * (1 / θ4 x) * (1 / θ4 x * (1 / θ4 x)))) =
      exR πR := by
    rw [hθ]
    have hxe : exR πR = 1 / x := by
      simp only [x, exNeg, one_div, inv_inv]
    rw [hxe, ← hr4]
    field_simp
    ring
  have heq_fn : (λ k : ℕ => (seqA (k + 1) : ℝ) / exR ((k : ℝ) * πR)) =
      λ k : ℕ => 16 * ((cv (cv (cv ps ps)
        (cv ps ps)) (cv (cv inv inv)
        (cv inv inv)) k : ℝ) * x ^ k) := by
    ext k
    simp only [seqA, Nat.add_sub_cancel, iMul, Int.cast_ofNat]
    simp only [x, ← exNat, div_eq_mul_inv, ← exNeg]
    rw [show -((k : ℝ) * πR) = (k : ℝ) * -πR by ring]
    ring
  rw [heq_fn, ← hval]
  exact hc.mul_left 16

end
end NeonProof

theorem OMA.solution : type_of% @OMA.S_oeis_a039661.main :=
  NeonProof.main_proof
