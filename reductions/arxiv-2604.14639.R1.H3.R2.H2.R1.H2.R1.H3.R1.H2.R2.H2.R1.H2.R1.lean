import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1
import Mathlib.Analysis.Real.Sqrt

/-!
# Comparing consecutive powered Pascal sums in the cubic window

Source: https://arxiv.org/abs/2604.14639 (Byun and Poznanović, Conjecture 1.1(c))
Credit: @mikkolaaks0
Source: https://github.com/lefttosolve2/open-math-agents/pull/403464
Credit: @bigdegenenergy
The parent supplies the window, the adjacent coefficient comparison and
the idea of reflecting a half row. We use GP.prefix_bound and GP.positive_sum
of @PythonProgrammer77 in the ancestor reduction, following @MonMothma1ABY.
For a different, analytic approach to the odd case in an earlier split see
@JinhyeokYun, https://github.com/lefttosolve2/open-math-agents/pull/363007.

Here U,Y denote the two prefixes in row 3k+1, V,W the full rows k,k+1.
We prove the following unconditionally in the window.

* For odd k, Y V < U W. The proof uses only finite sums. First prove a
  half-step inequality by a positive quadratic form and summation by parts.
  Monotone reweighting then transfers that inequality to a binomial row.
* For even k with 64 ≤ k ≤ l, U W < Y V. Keep the three middle terms of V.
  Bound W by two geometric series. The resulting comparison uses a
  fourth-power estimate with a square factor.

H1 is a finite rational inequality for the remaining small k with k ≤ l.
H2 is restricted to even k with 32 ≤ l < k and (k+1)² < l³. Both signs
can occur in that part, so the task there is to rule out equality.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1_H2_R1
open Finset

private lemma theta_abel (n : ℕ) (b f : ℕ → ℝ) :
    (∑ i ∈ range (n + 1), b i * f i) =
      (∑ i ∈ range (n + 1), b i) * f 0 +
        ∑ r ∈ range n, (∑ i ∈ range (n + 1), if r < i then b i else 0) *
          (f (r + 1) - f r) := by
  calc
    _ = ∑ i ∈ range (n + 1), b i *
          (f 0 + ∑ r ∈ range n, if r < i then f (r + 1) - f r else 0) := by
      refine sum_congr rfl ?_
      intro i hi
      have hi' := mem_range.mp hi
      have h : (range n).filter (fun r => r < i) = range i := by
        ext r
        simp only [mem_filter, mem_range]
        omega
      rw [← sum_filter, h, sum_range_sub]
      ring
    _ = _ := by
      simp only [mul_add, mul_sum, sum_add_distrib, sum_mul]
      rw [sum_comm]
      simp only [mul_ite, mul_zero, ite_mul, zero_mul]

private lemma theta_mixed (q : ℝ) (i j : ℕ) :
    q ^ ((i + 1) * (j + 1)) - q ^ (i * (j + 1)) -
      (q ^ ((i + 1) * j) - q ^ (i * j)) =
      q ^ (i * j) * ((q - 1) * q ^ i * q ^ j + (q ^ i - 1) * (q ^ j - 1)) := by
  rw [show (i + 1) * (j + 1) = i * j + i + j + 1 by ring,
      show i * (j + 1) = i * j + i by ring,
      show (i + 1) * j = i * j + j by ring]
  simp only [pow_add, pow_one]
  ring

private lemma theta_psd (q : ℝ) (hq : 1 ≤ q) (n : ℕ) (b : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range n, b i * ∑ j ∈ range n, b j * q ^ (i * j) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    let B := ∑ i ∈ range (n + 1), b i
    let T := fun r : ℕ => ∑ i ∈ range (n + 1), if r < i then b i else 0
    have hz : (∑ j ∈ range (n + 1), b j * q ^ (0 * j)) = B := by simp [B]
    have hd (i : ℕ) :
        (∑ j ∈ range (n + 1), b j * q ^ ((i + 1) * j)) -
        (∑ j ∈ range (n + 1), b j * q ^ (i * j)) =
        ∑ j ∈ range n, T j * (q ^ ((i + 1) * (j + 1)) - q ^ (i * (j + 1)) -
          (q ^ ((i + 1) * j) - q ^ (i * j))) := by
      rw [← sum_sub_distrib]
      simp_rw [← mul_sub]
      rw [theta_abel n b (fun j => q ^ ((i + 1) * j) - q ^ (i * j))]
      simp [T]
    rw [theta_abel n b (fun i => ∑ j ∈ range (n + 1), b j * q ^ (i * j)), hz]
    change 0 ≤ B * B + ∑ i ∈ range n, T i *
      ((∑ j ∈ range (n + 1), b j * q ^ ((i + 1) * j)) -
        (∑ j ∈ range (n + 1), b j * q ^ (i * j)))
    have eq : (∑ i ∈ range n, T i *
          ((∑ j ∈ range (n + 1), b j * q ^ ((i + 1) * j)) -
            (∑ j ∈ range (n + 1), b j * q ^ (i * j)))) =
        (q - 1) * (∑ i ∈ range n, (T i * q ^ i) *
          ∑ j ∈ range n, (T j * q ^ j) * q ^ (i * j)) +
        ∑ i ∈ range n, (T i * (q ^ i - 1)) *
          ∑ j ∈ range n, (T j * (q ^ j - 1)) * q ^ (i * j) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro i _
      rw [hd i]
      simp only [mul_sum]
      rw [← sum_add_distrib]
      refine sum_congr rfl ?_
      intro j _
      rw [theta_mixed]
      ring
    rw [eq]
    exact add_nonneg (mul_self_nonneg B) (add_nonneg
      (mul_nonneg (sub_nonneg.mpr hq) (ih (fun i => T i * q ^ i)))
      (ih (fun i => T i * (q ^ i - 1))))

private lemma theta_kernel (t : ℝ) (ht : 0 < t) (i j : ℕ) :
    ((-1 : ℝ) ^ i / t ^ (i ^ 2)) *
      (((-1 : ℝ) ^ (i + j) / t ^ ((i + j) ^ 2)) * (t ^ 2) ^ (i * (i + j))) =
        (-1 : ℝ) ^ j / t ^ (j ^ 2) := by
  have hnum : (-1 : ℝ) ^ i * (-1 : ℝ) ^ (i + j) = (-1 : ℝ) ^ j := by
    rw [pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hden : t ^ (i ^ 2) * t ^ ((i + j) ^ 2) =
      t ^ (j ^ 2) * (t ^ 2) ^ (i * (i + j)) := by
    rw [← pow_add, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [← mul_assoc, div_mul_div_comm, hnum, hden, div_mul_eq_mul_div]
  exact mul_div_mul_right _ _ (by positivity)

private lemma theta_step (q : ℝ) (b : ℕ → ℝ) (h0 : b 0 = 1)
    (he : ∀ i j : ℕ, b i * (b (i + j) * q ^ (i * (i + j))) = b j) (n : ℕ) :
    (∑ i ∈ range (n + 1), b i * ∑ j ∈ range (n + 1), b j * q ^ (i * j)) =
      (∑ i ∈ range n, b i * ∑ j ∈ range n, b j * q ^ (i * j)) +
        1 + 2 * ∑ i ∈ range n, b (i + 1) := by
  have hrow (m : ℕ) (hm : m ≤ n) :
      (∑ i ∈ range m, b i * (b n * q ^ (i * n))) +
        (∑ i ∈ range (n - m), b (i + 1)) = ∑ i ∈ range n, b (i + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hi := ih (by omega)
      have ht := he m (n - (m + 1) + 1)
      rw [show m + (n - (m + 1) + 1) = n by omega] at ht
      rw [show n - m = n - (m + 1) + 1 by omega, sum_range_succ] at hi
      rw [sum_range_succ, ht, add_assoc, add_comm (b (n - (m + 1) + 1))]
      exact hi
  have hr := hrow n le_rfl
  simp only [Nat.sub_self, range_zero, sum_empty, add_zero] at hr
  have hd := he n 0
  rw [Nat.add_zero, h0] at hd
  have hA : (∑ i ∈ range n, b i * ∑ j ∈ range (n + 1), b j * q ^ (i * j)) =
      (∑ i ∈ range n, b i * ∑ j ∈ range n, b j * q ^ (i * j)) +
        ∑ i ∈ range n, b (i + 1) := by
    simp only [sum_range_succ, mul_add, sum_add_distrib]
    rw [hr]
  have hB : b n * (∑ j ∈ range (n + 1), b j * q ^ (n * j)) =
      (∑ j ∈ range n, b (j + 1)) + 1 := by
    rw [sum_range_succ, mul_add, hd, mul_sum, ← hr]
    refine congrArg (fun x : ℝ => x + 1) (sum_congr rfl ?_)
    intro i _
    rw [Nat.mul_comm n i]
    ring
  rw [sum_range_succ, hA, hB]
  ring

private lemma theta_pair (t : ℝ) (ht : 0 < t) (j : ℕ) :
    let b := fun i : ℕ => (-1 : ℝ) ^ i / t ^ (i ^ 2)
    b (2 * j + 1) + 2 * b (2 * j + 2) + b (2 * j + 3) =
      (1 / (t ^ 4) ^ ((j + 1) ^ 2)) *
        (2 - ((t ^ 4) ^ (j + 1) + 1 / (t ^ 4) ^ (j + 1)) / t) := by
  dsimp only
  have hsign : (-1 : ℝ) ^ (2 * j) = 1 := by
    rw [pow_mul]
    norm_num
  have h1 : t ^ ((2 * j + 1) ^ 2) * (t ^ 4) ^ (j + 1) =
      (t ^ 4) ^ ((j + 1) ^ 2) * t := by
    rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_succ]
    congr 1
    ring
  have h2 : t ^ ((2 * j + 2) ^ 2) = (t ^ 4) ^ ((j + 1) ^ 2) := by
    rw [← pow_mul]
    congr 1
    ring
  have h3 : t ^ ((2 * j + 3) ^ 2) =
      (t ^ 4) ^ ((j + 1) ^ 2) * (t ^ 4) ^ (j + 1) * t := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_succ]
    congr 1
    ring
  have hdiv : 1 / t ^ ((2 * j + 1) ^ 2) =
      (t ^ 4) ^ (j + 1) / ((t ^ 4) ^ ((j + 1) ^ 2) * t) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [one_mul, mul_comm ((t ^ 4) ^ (j + 1)), h1]
  rw [pow_add (-1 : ℝ) (2 * j) 1, pow_add (-1 : ℝ) (2 * j) 2,
    pow_add (-1 : ℝ) (2 * j) 3, hsign, h2, h3]
  simp only [one_mul, pow_one, neg_one_sq, show (-1 : ℝ) ^ 3 = -1 by norm_num,
    neg_div, hdiv]
  field_simp
  ring

private lemma theta_barrier (B D d w : ℕ → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hD : ∀ i, B (i + 1) = B i + 2 * D i)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, d (i + 1) ≤ d i)
    (h0 : 0 ≤ D 0) (hs : ∀ i, D (i + 1) = D i + w i * d i)
    (m : ℕ) : 0 ≤ D m := by
  apply le_of_not_gt
  intro h
  have hn : ∀ i, 0 < d i → 0 ≤ D i := by
    intro i
    induction i with
    | zero => exact fun _ => h0
    | succ i ih =>
      intro hi
      have hh := lt_of_lt_of_le hi (hd i)
      rw [hs i]
      exact add_nonneg (ih hh) (mul_nonneg (hw i) hh.le)
  have hm : d m ≤ 0 := le_of_not_gt (fun hm => not_lt_of_ge (hn m hm) h)
  have hdown (r : ℕ) : d (m + r) ≤ 0 ∧ D (m + r) ≤ D m := by
    induction r with
    | zero => simp [hm]
    | succ r ih =>
      rw [← Nat.add_assoc, hs]
      exact ⟨le_trans (hd _) ih.1, le_trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (hw _) ih.1)) ih.2⟩
  have hup (r : ℕ) : B (m + r) ≤ B m + r * (2 * D m) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← Nat.add_assoc, hD, Nat.cast_succ]
      linarith [(hdown r).2]
  obtain ⟨r, hr⟩ := exists_nat_gt (B m / (-(2 * D m)))
  have ht := (div_lt_iff₀ (by linarith : 0 < -(2 * D m))).mp hr
  linarith [hup r, hB (m + r)]

lemma theta (t : ℝ) (ht : 1 ≤ t) (m : ℕ) :
    0 ≤ (1 - 1/t) + ∑ j ∈ range m, (1 / (t^4)^((j+1)^2)) *
      (2 - ((t^4)^(j+1) + 1/(t^4)^(j+1))/t) := by
  have ht0 : 0 < t := by linarith
  let b := fun i : ℕ => (-1 : ℝ) ^ i / t ^ (i ^ 2)
  let F := fun n : ℕ => ∑ i ∈ range n, b i * ∑ j ∈ range n, b j * (t ^ 2) ^ (i * j)
  let P := fun n : ℕ => ∑ i ∈ range n, b (i + 1)
  let w := fun j : ℕ => 1 / (t ^ 4) ^ ((j + 1) ^ 2)
  let d := fun j : ℕ => 2 - ((t ^ 4) ^ (j + 1) + 1 / (t ^ 4) ^ (j + 1)) / t
  let D := fun n : ℕ => (1 - 1/t) + ∑ j ∈ range n, w j * d j
  have hP (n : ℕ) : P (n + 1) = P n + b (n + 1) := sum_range_succ _ _
  have hF (n : ℕ) : F (n + 1) = F n + 1 + 2 * P n :=
    theta_step (t ^ 2) b (by simp [b]) (theta_kernel t ht0) n
  have hDs (i : ℕ) : D (i + 1) = D i + w i * d i := by
    dsimp only [D]
    rw [sum_range_succ, add_assoc]
  have hDP (i : ℕ) : D i = 1 + P (2 * i) + P (2 * i + 1) := by
    induction i with
    | zero =>
      rw [Nat.mul_zero, hP]
      simp [D, P, b, sub_eq_add_neg, div_eq_mul_inv]
    | succ i ih =>
      have he : b (2 * i + 1) + 2 * b (2 * i + 2) + b (2 * i + 3) =
          w i * d i := theta_pair t ht0 i
      rw [hDs, ih, ← he, show 2 * (i + 1) = 2 * i + 1 + 1 by ring,
        hP (2 * i + 1 + 1), hP (2 * i + 1), hP (2 * i)]
      ring
  have hB (i : ℕ) : F (2 * (i + 1)) = F (2 * i) + 2 * D i := by
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, hF, hF (2 * i), hDP]
    ring
  have hd (i : ℕ) : d (i + 1) ≤ d i := by
    let x := (t ^ 4) ^ (i + 1)
    have h1 : 1 ≤ t ^ 4 := one_le_pow₀ ht
    have hx : 1 ≤ x := one_le_pow₀ h1
    have h0 : 0 < x := by linarith
    dsimp only [d]
    refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ ht0.le) _
    rw [pow_succ (t ^ 4) (i + 1)]
    change x + 1 / x ≤ x * t ^ 4 + 1 / (x * t ^ 4)
    have hx2 : 1 ≤ x ^ 2 * t ^ 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (show 1 ≤ x ^ 2 from one_le_pow₀ hx))
        (sub_nonneg.mpr h1)]
    have hm := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hx2)
    field_simp
    nlinarith
  exact theta_barrier (fun i => F (2 * i)) D d w
    (fun i => theta_psd _ (one_le_pow₀ ht) _ b) hB
    (fun i => by dsimp [w]; positivity) hd
    (by simpa [D] using sub_nonneg.mpr ((div_le_iff₀ ht0).mpr
      (show (1 : ℝ) ≤ 1 * t by simpa using ht))) hDs m

/-- Transfer the half-step inequality to weights whose successive ratios
decay at least as quickly. The induction keeps the boundary term. -/
lemma reweight (t : ℝ) (ht : 1 ≤ t) (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j)
    (m : ℕ) (step : ∀ j < m, p (j+1) * (t^4)^(2*j+1) ≤ p j) :
    p 0 + (∑ j ∈ range m, p (j+1) * ((t^4)^(j+1) + 1/(t^4)^(j+1))) ≤
      t * (p 0 + 2 * ∑ j ∈ range m, p (j+1)) := by
  let a := t^4
  let f (i : ℕ) := a^i + 1/a^i
  let z (i : ℕ) := p i * a^(i^2)
  let D (j : ℕ) := (1 - 1/t) + ∑ i ∈ range j, (1 / a^((i+1)^2)) * (2 - f (i+1)/t)
  have ht0 : 0 < t := by linarith
  have ha : 0 < a := pow_pos ht0 _
  have dn (j : ℕ) : 0 ≤ D j := theta t ht j
  have h (j : ℕ) (hj : j ≤ m) :
      z j * (t * D j) ≤ t * (p 0 + 2 * ∑ i ∈ range j, p (i+1)) -
        (p 0 + (∑ i ∈ range j, p (i+1) * f (i+1))) := by
    induction j with
    | zero =>
      simp only [z,D,show (0:ℕ)^2 = 0 by decide,pow_zero,
        sum_range_zero,add_zero,mul_zero,mul_one]
      apply le_of_eq
      field_simp
    | succ j ih =>
      have hz : z (j+1) ≤ z j := by
        unfold z
        rw [show (j+1)^2 = 2*j+1+j^2 by ring, pow_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (step j hj) (pow_nonneg ha.le _)
      have hd : D (j+1) = D j + 1 / a^((j+1)^2) * (2 - f (j+1)/t) := by
        unfold D
        rw [sum_range_succ, add_assoc]
      have hinc : z (j+1) * (t * (1 / a^((j+1)^2) * (2 - f (j+1)/t))) =
          p (j+1) * (2*t - f (j+1)) := by
        unfold z
        field_simp
      rw [hd, mul_add t (D j), mul_add, hinc, sum_range_succ, sum_range_succ]
      have hz' := (mul_le_mul_of_nonneg_right hz (mul_nonneg ht0.le (dn j))).trans
        (ih (Nat.le_of_succ_le hj))
      linarith only [hz']
  exact sub_nonneg.mp ((mul_nonneg (mul_nonneg (hp m) (pow_nonneg ha.le _))
    (mul_nonneg ht0.le (dn m))).trans (h m le_rfl))

-- Moving away from the centre, each consecutive ratio of binomial
-- coefficients acquires at least two more factors of (1+1/m) in its denominator.
private lemma row_decay (m : ℝ) (hm : 0 < m) (j : ℕ) (hj : (j:ℝ) < m) :
    (m-j) * (1+1/m)^(2*j+1) ≤ m+j+1 := by
  let R := 1+1/m
  change (m-j) * R^(2*j+1) ≤ m+j+1
  induction j with
  | zero =>
    simp only [Nat.cast_zero,sub_zero,add_zero,Nat.mul_zero,zero_add,pow_one]
    unfold R
    rw [mul_add,mul_one,mul_one_div,div_self hm.ne']
  | succ j ih =>
    push_cast at hj ⊢
    have hi := ih (by linarith)
    have ha : 0 ≤ m - (j+1:ℝ) := by linarith
    have hd : (m-(j+1:ℝ)) * R^2 * (m+j+1) ≤ (m-j)*(m+(j+1:ℝ)+1) := by
      unfold R
      field_simp
      nlinarith only [show 0 ≤ (2*m+1)*((j:ℝ)+1)^2 by positivity]
    apply le_of_mul_le_mul_right _ (show 0 < m-(j:ℝ) by linarith)
    rw [show 2*j.succ+1 = 2*j+1+2 by omega, pow_add]
    calc
      _ = (m-(j+1:ℝ))*R^2 * ((m-j)*R^(2*j+1)) := by ring
      _ ≤ (m-(j+1:ℝ))*R^2 * (m+j+1) :=
        mul_le_mul_of_nonneg_left hi (mul_nonneg ha (sq_nonneg _))
      _ ≤ (m-j)*(m+(j+1:ℝ)+1) := hd
      _ = _ := mul_comm _ _

private lemma row_step (m : ℕ) (hm : 0 < m) (j : ℕ) (hj : j < m) :
    ((2*m).choose (m+(j+1)):ℝ) * (1+1/(m:ℝ))^(2*j+1) ≤
      ((2*m).choose (m+j):ℝ) := by
  have ht := row_decay (m:ℝ) (by exact_mod_cast hm) j (by exact_mod_cast hj)
  have e := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq (2*m) (m+j))
  rw [show 2*m-(m+j) = m-j by omega] at e
  push_cast [Nat.cast_sub hj.le] at e
  rw [← Nat.add_assoc m j 1]
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)+j+1 by positivity)
  rw [mul_right_comm, e, mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

-- Geometric majorants for the two factors from the previous Pascal row.
private lemma row_sides (m : ℝ) (hm : 0 < m) (j : ℕ) :
    (m+j)/m ≤ (1+1/m)^j ∧ (m-j)/m ≤ 1/(1+1/m)^j := by
  constructor
  · have h := one_add_mul_le_pow (a := 1/m) (by
      have : 0 < 1/m := by positivity
      linarith) j
    rw [add_div,div_self hm.ne']
    simpa only [mul_one_div] using h
  · have hb : (m-j)*(1+1/m)^j ≤ m := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.cast_succ, pow_succ']
        have h : (m-((j:ℝ)+1))*(1+1/m) ≤ m-j := by
          field_simp
          linarith only [Nat.cast_nonneg (α:=ℝ) j]
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right h (by positivity)).trans ih
    apply (le_div_iff₀ (by positivity)).mpr
    rw [div_mul_eq_mul_div, div_le_iff₀ hm, one_mul]
    exact hb

private lemma row_factor (m : ℕ) (hm : 0 < m) (i : ℕ) (hi : i ≤ 2*m) :
    2 * ((2*m-1).choose i : ℝ) =
      ((2*m).choose i : ℝ) * ((2*(m:ℝ)-i)/m) := by
  have e := Nat.choose_mul_succ_eq (2*m-1) i
  rw [show 2*m-1+1 = 2*m by omega] at e
  have h := congrArg (fun n : ℕ => (n:ℝ)) e
  push_cast [Nat.cast_sub hi] at h
  rw [← mul_div_assoc, eq_div_iff (show (m:ℝ) ≠ 0 by positivity)]
  linarith only [h]

-- Split a full row at its centre, reflecting its left half.
private lemma row_split (m : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (2*m+1), f i) =
      f m + ∑ j ∈ range m, (f (m-(j+1)) + f (m+(j+1))) := by
  have h : (∑ i ∈ range m, f i) = ∑ j ∈ range m, f (m-(j+1)) := by
    rw [← sum_range_reflect f m]
    exact sum_congr rfl fun j _ => congrArg f (by omega)
  rw [show 2*m+1 = m+(m+1) by omega, sum_range_add, h,
    sum_range_succ' (fun i => f (m+i)) m, Nat.add_zero, sum_add_distrib]
  ring

private lemma row_compare (m l : ℕ) (hm : 0 < m) (j : ℕ) (hj : j ≤ m) :
    (2 * ((2*m-1).choose (m-j) : ℝ))^l +
      (2 * ((2*m-1).choose (m+j) : ℝ))^l ≤
    ((2*m).choose (m+j) : ℝ)^l *
      (((1+1/(m:ℝ))^l)^j + 1/((1+1/(m:ℝ))^l)^j) := by
  have hsym : (2*m).choose (m-j) = (2*m).choose (m+j) :=
    Nat.choose_symm_of_eq_add (by omega)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hj' : (j:ℝ) ≤ m := by exact_mod_cast hj
  obtain ⟨hl,hr⟩ := row_sides (m:ℝ) hm' j
  rw [row_factor m hm (m-j) (by omega), row_factor m hm (m+j) (by omega), hsym,
    Nat.cast_sub hj, Nat.cast_add, show 2*(m:ℝ)-(m-j) = m+j by ring,
    show 2*(m:ℝ)-(m+j) = m-j by ring, mul_pow, mul_pow, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← pow_mul, Nat.mul_comm l j, pow_mul, ← one_div_pow]
  exact add_le_add (pow_le_pow_left₀ (by positivity) hl l)
    (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hj') hm'.le) hr l)

-- The discrete Gaussian comparison uses the fourth root of (1+1/m)^l.
lemma even_row (m l : ℕ) (hm : 0 < m) (hl : 0 < l) :
    (2:ℝ)^l * (∑ i ∈ range (2*m), (((2*m-1).choose i):ℝ)^l) ≤
      (1+1/(2*((2*m:ℕ):ℝ)))^l * ∑ i ∈ range (2*m+1), (((2*m).choose i):ℝ)^l := by
  let R := 1 + 1/(m:ℝ)
  let t := Real.sqrt (Real.sqrt (R^l))
  let p (j : ℕ) := ((2*m).choose (m+j) : ℝ)^l
  let v (i : ℕ) := (2 * ((2*m-1).choose i : ℝ))^l
  let w (i : ℕ) := ((2*m).choose i : ℝ)^l
  have hR : 1 ≤ R := by unfold R; exact le_add_of_nonneg_right (by positivity)
  have ht : 1 ≤ t := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (one_le_pow₀ hR))
  have ht4 : t^4 = R^l := by
    unfold t
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (pow_nonneg (zero_le_one.trans hR) _)]
  have hb : t ≤ (1+1/(2*((2*m:ℕ):ℝ)))^l := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    rw [ht4, ← pow_mul, Nat.mul_comm l 4, pow_mul]
    apply pow_le_pow_left₀ (zero_le_one.trans hR)
    have h := one_add_mul_le_pow (a := 1/(2*((2*m:ℕ):ℝ))) (by
      have : 0 < 1/(2*((2*m:ℕ):ℝ)) := by positivity
      linarith) 4
    refine le_trans (le_of_eq ?_) h
    unfold R
    push_cast
    field_simp
    ring
  have hp (j : ℕ) : 0 ≤ p j := by unfold p; positivity
  have hs (j : ℕ) (hj : j < m) : p (j+1) * (t^4)^(2*j+1) ≤ p j := by
    unfold p
    rw [ht4, ← pow_mul, Nat.mul_comm l (2*j+1), pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (row_step m hm j hj) l
  have hv : (2:ℝ)^l * (∑ i ∈ range (2*m), (((2*m-1).choose i):ℝ)^l) =
      ∑ i ∈ range (2*m+1), v i := by
    rw [sum_range_succ, show v (2*m) = 0 by
      unfold v
      rw [Nat.choose_eq_zero_of_lt (show 2*m-1 < 2*m by omega), Nat.cast_zero,
        mul_zero, zero_pow hl.ne'], add_zero, mul_sum]
    exact sum_congr rfl fun i _ => (mul_pow _ _ _).symm
  have hmid : v m = p 0 := by
    have he : (2*(m:ℝ)-m)/m = 1 := by
      rw [show 2*(m:ℝ)-m = m by ring,div_self (by positivity)]
    unfold v p
    rw [row_factor m hm m (by omega), he, mul_one, Nat.add_zero]
  have hw : (∑ i ∈ range (2*m+1), w i) =
      p 0 + 2 * ∑ j ∈ range m, p (j+1) := by
    rw [row_split m w, mul_sum]
    have hc : w m = p 0 := by simp only [w,p,Nat.add_zero]
    rw [hc]
    refine congrArg (fun z : ℝ => p 0 + z) (sum_congr rfl ?_)
    intro j hj
    have hj' := mem_range.mp hj
    have sym : (2*m).choose (m-(j+1)) = (2*m).choose (m+(j+1)) :=
      Nat.choose_symm_of_eq_add (by omega)
    unfold w p
    rw [sym, ← two_mul]
  rw [hv, row_split m v, hmid]
  have hW : 0 ≤ ∑ i ∈ range (2*m+1), w i :=
    sum_nonneg (fun _ _ => by unfold w; positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right hb hW)
  rw [hw]
  apply le_trans _ (reweight t ht p hp m hs)
  refine add_le_add le_rfl ?_
  apply sum_le_sum
  intro j hj
  rw [ht4]
  exact row_compare m l hm (j+1) (mem_range.mp hj)

/-- The factor 2^l dwarfs the loss from the last term of the prefix. -/
private lemma room (l : ℕ) (hl : 32 ≤ l) : 64 * l^3 < 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ (2:ℕ)]
    have b : 4 * (l+1) ≤ 5 * l := by omega
    have c := Nat.pow_le_pow_left b 3
    simp only [mul_pow, show (4:ℕ)^3 = 64 by decide, show (5:ℕ)^3 = 125 by decide] at c
    exact lt_of_le_of_lt (c.trans (Nat.mul_le_mul_right _ (by decide : 125 ≤ 2*64)))
      (by rw [mul_assoc, mul_comm 2]; exact Nat.mul_lt_mul_of_pos_right ih (by decide))

/-- At a half step the quotient of the two comparison factors is
(1 - h² / 4). Bernoulli supplies a uniform bound on the other factor. -/
private lemma margin (k l : ℕ) (hl : 32 ≤ l) (hk : l < 2*k) (hc : (k+1)^2 < l^3)
    (h : ℝ) (hh : ((k:ℝ)+1)*h = 1) (h0 : 0 < h) :
    (1 + (1-h/2)^l * ((2:ℝ)^l - 1 + 4*(l:ℝ)*h)) * (1+h/2)^l < (2:ℝ)^l := by
  have sm : h ≤ 1 := by nlinarith [show 0 ≤ (k:ℝ) * h by positivity]
  have span : (l:ℝ)*h ≤ 2 := by
    have hz : (l:ℝ) < 2*(k:ℝ) := by exact_mod_cast hk
    nlinarith [mul_lt_mul_of_pos_right hz h0]
  have size : 64 * ((k:ℝ) + 1)^2 < (2:ℝ)^l := by
    exact_mod_cast lt_trans (Nat.mul_lt_mul_of_pos_left hc (by decide : 0 < 64)) (room l hl)
  have gain : 64 < (2:ℝ)^l * h^2 := by
    have := mul_lt_mul_of_pos_right size (sq_pos_of_pos h0)
    rwa [mul_assoc (64:ℝ), ← mul_pow, hh, one_pow, mul_one] at this
  let Q := 1 - h/2
  let R := 1 + h/2
  have q0 : 0 ≤ Q := by unfold Q; linarith
  have q1 : Q ≤ 1 := by unfold Q; linarith
  have r0 : 0 ≤ R := by unfold R; linarith
  have e : Q * R = 1 - h^2/4 := by unfold Q R; ring
  have hqr : (Q*R)^l ≤ 1 - h^2/4 := by
    have qr := mul_nonneg q0 r0
    rw [← e]
    exact pow_le_of_le_one qr (by rw [e]; nlinarith) (by omega)
  have hQ : 1/4 ≤ Q^l := by
    have lo : 1/2 ≤ Q^(k+1) := by
      have hb := one_add_mul_le_pow (a := -h/2) (by linarith) (k+1)
      rw [Nat.cast_add_one, neg_div] at hb
      unfold Q
      rw [sub_eq_add_neg]
      linarith only [hh,hb]
    have hn : Q^(2*(k+1)) ≤ Q^l :=
      pow_le_pow_of_le_one q0 q1 (by omega)
    rw [mul_comm, pow_mul] at hn
    nlinarith only [lo,hn]
  have hR : R^l ≤ 4 := by
    rw [mul_pow] at hqr
    nlinarith only [hqr,sq_nonneg h,
      mul_le_mul_of_nonneg_right hQ (pow_nonneg r0 l)]
  change (1 + Q^l * ((2:ℝ)^l - 1 + 4*(l:ℝ)*h)) * R^l < (2:ℝ)^l
  have hu : (2:ℝ)^l - 1 + 4*(l:ℝ)*h ≤ (2:ℝ)^l + 7 := by linarith
  have h1 := mul_le_mul_of_nonneg_right hu (pow_nonneg (mul_nonneg q0 r0) l)
  have h2 := mul_le_mul_of_nonneg_left hqr (show 0 ≤ (2:ℝ)^l + 7 by positivity)
  have h3 := h1.trans h2
  rw [mul_pow] at h3
  linarith only [h3,hR,gain,sq_nonneg h]

open OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2.GP

/-- No tie at the odd boundary index in the cubic window. -/
theorem odd_descent (k l : ℕ) (hl : 32 ≤ l) (hk : l < 2*k) (hc : (k+1)^2 < l^3)
    (ho : Odd k) :
    (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i) ^ l) <
    (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) := by
  let h := ((k : ℝ) + 1)⁻¹
  let Q := 1 - h/2
  let R := 1 + h/2
  let A := 1 + Q^l * ((2:ℝ)^l - 1 + 4*(l:ℝ)*h)
  let U := ∑ i ∈ range (k+1), ((3*k+1).choose i:ℝ)^l
  let V := ∑ i ∈ range (k+1), (k.choose i:ℝ)^l
  let W := ∑ i ∈ range (k+2), ((k+1).choose i:ℝ)^l
  let Y := ∑ i ∈ range (k+2), ((3*k+1).choose i:ℝ)^l
  have hh : ((k:ℝ) + 1)*h = 1 := mul_inv_cancel₀ (by positivity)
  have hh0 : 0 < h := by unfold h; positivity
  have hq : 0 ≤ Q := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hh0.le
    unfold Q
    nlinarith
  have hr : 0 < R := by unfold R; positivity
  have hu : 0 < U := positive_sum _ _ _
  have hv : 0 < V := positive_sum _ _ _
  -- As in @bigdegenenergy's cubic_shell_no_tie, use the adjacent
  -- binomial recurrence to compare the last term with its predecessor.
  have e : ((3*k+1).choose (k+1):ℝ) = Q * (2 * ((3*k+1).choose k : ℝ)) := by
    have ch := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq (3*k+1) k)
    push_cast [Nat.cast_sub (show k ≤ 3*k+1 by omega)] at ch
    unfold Q
    linear_combination h * ch + (2 * ((3*k+1).choose k:ℝ) - ((3*k+1).choose (k+1):ℝ)) * hh
  have hy : Y ≤ A * U := by
    unfold Y A
    rw [sum_range_succ, e, mul_pow, mul_pow, add_mul, one_mul, mul_assoc (Q ^ l)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (prefix_bound k l (by omega) h hh hh0.le) (pow_nonneg hq _))
  have hg : (2:ℝ)^l * V ≤ R^l * W := by
    obtain ⟨m, hm⟩ := ho
    have hrow := even_row (m+1) l (by omega) (by omega)
    rw [show 2*(m+1)=k+1 by omega, Nat.add_sub_cancel] at hrow
    unfold V R W h
    rw [show (k:ℝ)+1 = ((k+1:ℕ):ℝ) by simp]
    rw [show ((k+1:ℕ):ℝ)⁻¹ / 2 = 1 / (2 * ((k+1:ℕ):ℝ)) by
      rw [one_div, mul_inv, div_eq_mul_inv, mul_comm]]
    exact hrow
  have he : A * R^l < (2:ℝ)^l := margin k l hl hk hc h hh hh0
  have hstrict : Y*V < U*W := by
    apply lt_of_mul_lt_mul_left _ (pow_nonneg hr.le l)
    calc
      R^l * (Y*V) ≤ R^l * (A*U*V) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy hv.le) (pow_nonneg hr.le _)
      _ = (A * R^l) * (U*V) := by ring
      _ < (2:ℝ)^l * (U*V) := mul_lt_mul_of_pos_right he (mul_pos hu hv)
      _ = U * (2^l * V) := by ring
      _ ≤ U * (R^l * W) := mul_le_mul_of_nonneg_left hg hu.le
      _ = R^l * (U*W) := by ring
  unfold U V W Y at hstrict
  exact_mod_cast hstrict

-- A geometric series estimate used twice, once on the prefix of
-- row 3k+1 and once on half of row k+1.
private lemma prefix_ratio (n j l : ℕ) (hj : j ≤ n) (q : ℝ) (hq : 0 ≤ q)
    (h : (j:ℝ) ≤ q * ((n:ℝ)+1-j)) :
    (1-q^l) * (∑ i ∈ range (j+1), (n.choose i:ℝ)^l) ≤ (n.choose j:ℝ)^l := by
  induction j with
  | zero =>
    simp only [zero_add, sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one]
    exact sub_le_self _ (pow_nonneg hq _)
  | succ j ih =>
    rw [Nat.cast_succ] at h
    have old := ih (by omega) (by linarith)
    have step : (n.choose j:ℝ) ≤ q * (n.choose (j+1):ℝ) := by
      have hh := congrArg (fun r : ℕ => (r:ℝ)) (Nat.choose_succ_right_eq n j)
      push_cast [Nat.cast_sub (show j ≤ n by omega)] at hh
      have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < (n:ℝ)-j by linarith)
      rw [← hh, mul_comm q, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hs := pow_le_pow_left₀ (by positivity) step l
    rw [mul_pow] at hs
    rw [sum_range_succ, mul_add]
    linarith only [old, hs]

private lemma odd_half (m l : ℕ) :
    (∑ i ∈ range (2*m+2), ((2*m+1).choose i:ℝ)^l) =
    2 * ∑ i ∈ range (m+1), ((2*m+1).choose i:ℝ)^l := by
  let f (i : ℕ) := ((2*m+1).choose i:ℝ)^l
  have reflect : (∑ i ∈ range (m+1), f (m+1+i)) = ∑ i ∈ range (m+1), f i := by
    rw [← sum_range_reflect f (m+1)]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    have e : (2*m+1).choose (m+1+i) = (2*m+1).choose (m+1-1-i) :=
      Nat.choose_symm_of_eq_add (by omega)
    simp only [f,e]
  change (∑ i ∈ range (2*m+2), f i) = _
  rw [show 2*m+2=m+1+(m+1) by omega, sum_range_add, reflect, ← two_mul]

-- Retain the three central terms in the even row. Its two nearest
-- neighbours have relative weight (k/(k+2))^l.
private lemma three_middle (m l : ℕ) (hm : 0 < m) :
    (1 + 2 * (((2*m:ℕ):ℝ) / (((2*m:ℕ):ℝ)+2))^l) * (((2*m).choose m):ℝ)^l ≤
    ∑ i ∈ range (2*m+1), (((2*m).choose i):ℝ)^l := by
  let f (i : ℕ) := (((2*m).choose i):ℝ)^l
  have e : (((2*m:ℕ):ℝ) / (((2*m:ℕ):ℝ)+2)) * ((2*m).choose m:ℝ) =
      ((2*m).choose (m+1):ℝ) := by
    have step := congrArg (fun r : ℕ => (r:ℝ)) (Nat.choose_succ_right_eq (2*m) m)
    push_cast [Nat.cast_sub (show m ≤ 2*m by omega)] at step ⊢
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    linarith only [step]
  have sym : (2*m).choose (m-(0+1)) = (2*m).choose (m+(0+1)) :=
    Nat.choose_symm_of_eq_add (by omega)
  change _ ≤ ∑ i ∈ range (2*m+1), f i
  rw [row_split m f, add_mul, one_mul, mul_assoc, ← mul_pow, e]
  refine add_le_add le_rfl ?_
  have h0 := single_le_sum (s := range m) (f := fun j => f (m-(j+1)) + f (m+(j+1)))
    (fun j _ => by unfold f; positivity) (mem_range.mpr hm)
  unfold f at h0
  rw [sym, ← two_mul] at h0
  exact h0

-- Divide the odd row into reflected halves. On either side of the
-- maximum the ratios are bounded by k/(k+4).
private lemma odd_majorant (k m l : ℕ) (hk : k = 2*m) :
    (1-((k:ℝ)/(k+4))^l) * (∑ i ∈ range (k+2), ((k+1).choose i:ℝ)^l) ≤
    2 * ((2*((k:ℝ)+1)/((k:ℝ)+2)) * (k.choose m:ℝ))^l := by
  have e : (k.succ.choose m:ℝ) = 2*((k:ℝ)+1)/((k:ℝ)+2) * (k.choose m:ℝ) := by
    have h := congrArg (fun r : ℕ => (r:ℝ)) (Nat.choose_mul_succ_eq k m)
    push_cast [Nat.cast_sub (show m ≤ k+1 by omega)] at h
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    have hk' : (k:ℝ) = 2*(m:ℝ) := by exact_mod_cast hk
    linear_combination -2 * h - (k.succ.choose m:ℝ) * hk'
  have r := prefix_ratio (k+1) m l (by omega) ((k:ℝ)/(k+4)) (by positivity)
    (by
      push_cast
      field_simp
      rw [hk]
      push_cast
      exact le_of_eq (by ring))
  rw [← e]
  subst k
  rw [odd_half, mul_left_comm]
  exact mul_le_mul_of_nonneg_left r (by norm_num)

-- In the range k ≤ l < 2k the two central terms of the odd row
-- dominate its tails. The adjacent terms of the even row are retained.
-- Compare their weight w with the fourth power of the central ratio z.
-- A square factor in the final polynomial gives a uniform margin.

-- Bernoulli's inequality compares successive values of (1+4/n)^n.
private lemma even_geom_step (n : ℕ) (hn : 0 < n) :
    (((n:ℝ)+4)/n)^n ≤ ((((n:ℝ)+1)+4)/((n:ℝ)+1))^(n+1) := by
  let a := ((n:ℝ)+4)/n
  let b := -4/(((n:ℝ)+1)*(n+4))
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < ((n:ℝ)+1)*(n+4) := by positivity
  have hb : -2 ≤ b := by
    unfold b
    rw [le_div_iff₀ hd]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have he : (((n:ℝ)+1)+4)/((n:ℝ)+1) = a*(1+b) := by
    unfold a b
    field_simp
    ring
  have hx : a*(1+((n:ℝ)+1)*b) = 1 := by
    unfold a b
    field_simp
    ring
  have h := one_add_mul_le_pow hb (n+1)
  rw [Nat.cast_add_one] at h
  rw [he, mul_pow, pow_succ a, mul_assoc]
  apply le_mul_of_one_le_right (pow_nonneg ha.le _)
  exact hx.symm.trans_le (mul_le_mul_of_nonneg_left h ha.le)

private lemma even_geom (k : ℕ) (hk : 64 ≤ k) :
    (48:ℝ) ≤ (((k:ℝ)+4)/k)^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Nat.cast_add_one]
    exact ih.trans (even_geom_step k (by omega))

private lemma even_tail (k l : ℕ) (hk : 64 ≤ k) (hkl : k ≤ l) :
    (47:ℝ)/48 * (9999/10000) ≤
      (1-((k:ℝ)/(k+4))^l) * (1-(1/(2:ℝ))^l) := by
  have hkp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1 : (48:ℝ) ≤ (((k:ℝ)+4)/k)^l :=
    (even_geom k hk).trans (pow_le_pow_right₀ ((one_le_div₀ hkp).mpr (by linarith)) hkl)
  have h2 : (10000:ℝ) ≤ 2^l :=
    le_trans (by norm_num : (10000:ℝ) ≤ 2^14)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have s : ((k:ℝ)/(k+4))^l ≤ 1/48 := by
    rw [← one_div_div (a:=((k:ℝ)+4)) (b:=(k:ℝ)), one_div_pow]
    exact one_div_le_one_div_of_le (by norm_num) h1
  have t : (1/(2:ℝ))^l ≤ 1/10000 := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by norm_num) h2
  exact mul_le_mul (by linarith only [s]) (by linarith only [t]) (by norm_num)
    (by linarith only [s])

-- For n = k+1, the ratio of r = k/(k+2) to z^4 is
-- (n-1)(n+1)^3(2n-1)^4/(16n^8). Clear the denominator and keep the
-- two leading terms of the numerator.
private lemma even_ratio (n : ℝ) (hn : 1 ≤ n) :
    (1-5/(2*n^2))*(2*n^2/((n+1)*(2*n-1)))^4 ≤ (n-1)/(n+1) := by
  have h0 : 0 < n := by linarith
  have hp : 0 < 2*n-1 := by linarith
  have hpoly :
      (n-1)*(n+1)^3*(2*n-1)^4 - (16*n^8 - 40*n^6) =
        8*n^5 + 33*n^4 - 14*n^3 - 8*n^2 + 6*n - 1 := by ring
  have h3 : n^3 ≤ n^4 := pow_le_pow_right₀ hn (by decide)
  have h2 : n^2 ≤ n^4 := pow_le_pow_right₀ hn (by decide)
  have h : 0 ≤ (n-1)*(n+1)^3*(2*n-1)^4 - (16*n^8 - 40*n^6) := by
    rw [hpoly]
    linarith only [h3,h2,hn,show 0 ≤ n^5 by positivity,show 0 ≤ n^4 by positivity]
  field_simp
  linarith only [h]

private lemma even_ratio_pow (k l : ℕ) (hk : 64 ≤ k) (hl : l < 2*k) :
    (59:ℝ)/64 * ((2*((k:ℝ)+1)^2/(((k:ℝ)+2)*(2*(k:ℝ)+1)))^l)^4 ≤
      ((k:ℝ)/(k+2))^l := by
  have h64 : (64:ℝ) ≤ k := by exact_mod_cast hk
  have h2k : (l:ℝ) < 2*(k:ℝ) := by exact_mod_cast hl
  let u := -5/(2*((k:ℝ)+1)^2)
  have hu : -1 ≤ u := by
    unfold u
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [h64,sq_nonneg (k:ℝ)]
  have ht : 59/64 ≤ 1+(l:ℝ)*u := by
    unfold u
    rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith only [h64,h2k,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k)
      (sub_nonneg.mpr h64)]
  have hb : 59/64 ≤ (1+u)^l :=
    ht.trans (one_add_mul_le_pow (by linarith only [hu] : -2 ≤ u) l)
  have hh := even_ratio ((k:ℝ)+1) (by linarith only [h64])
  rw [add_sub_cancel_right,show (k:ℝ)+1+1 = k+2 by ring,
    show 2*((k:ℝ)+1)-1 = 2*k+1 by ring] at hh
  have he : 1+u = 1-5/(2*((k:ℝ)+1)^2) := by unfold u; rw [neg_div,sub_eq_add_neg]
  rw [← he] at hh
  refine le_trans (mul_le_mul_of_nonneg_right hb (by positivity)) ?_
  rw [← pow_mul, Nat.mul_comm l 4, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by linarith only [hu]) (by positivity)) hh l

private lemma even_quartic (z w d : ℝ) (hz : 0 < z) (hw : 0 ≤ w)
    (h : 59/64 * z^4 ≤ w) (hd : 47/48 * (9999/10000) ≤ d) :
    2*z < d*(1+2*w) := by
  have hsq : 0 ≤ (6*w-1)^2 * (12*w^2+28*w+27) := by positivity
  have hb : 512/27*w ≤ (1+2*w)^4 := by linarith only [hsq]
  let c : ℝ := 47/48 * (9999/10000)
  have hc : 0 < c := by unfold c; norm_num
  have hnum : (2:ℝ)^4 < c^4 * (512/27 * (59/64)) := by unfold c; norm_num
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hd (by positivity))
  apply lt_of_pow_lt_pow_left₀ 4 (show 0 ≤ c*(1+2*w) by positivity)
  rw [mul_pow,mul_pow]
  calc
    _ < (c^4 * (512/27 * (59/64))) * z^4 :=
      mul_lt_mul_of_pos_right hnum (pow_pos hz _)
    _ = c^4 * (512/27 * (59/64 * z^4)) := by ring
    _ ≤ c^4 * (1+2*w)^4 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 512/27)).trans hb)
      (by positivity)

lemma even_scalar (k l : ℕ) (hk : 64 ≤ k) (hkl : k ≤ l) (hl : l < 2*k) :
    (2:ℝ) * (2*((k:ℝ)+1)^2/(((k:ℝ)+2)*(2*(k:ℝ)+1)))^l <
      (1-((k:ℝ)/(k+4))^l) * (1-(1/(2:ℝ))^l) * (1+2*((k:ℝ)/(k+2))^l) := by
  exact even_quartic _ _ _ (by positivity) (by positivity)
    (even_ratio_pow k l hk hl) (even_tail k l hk hkl)

/-- Even indices have the opposite strict comparison once the
exponent is at least the index and the geometric comparison holds. -/
theorem even_ascent (k l : ℕ) (he : Even k) (hk : 0 < k) (hl : 0 < l)
    (bound : (2:ℝ) * (2*((k:ℝ)+1)^2/(((k:ℝ)+2)*(2*(k:ℝ)+1)))^l <
    (1-((k:ℝ)/(k+4))^l) * (1-(1/(2:ℝ))^l) * (1+2*((k:ℝ)/(k+2))^l)) :
    (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) <
    (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i) ^ l) := by
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  let d := ((3*k+1).choose k : ℝ)
  let b := (k.choose m : ℝ)
  let x := ((3*k+1).choose (k+1) : ℝ)
  let r := (k:ℝ)/(k+2)
  let s := (k:ℝ)/(k+4)
  let z := 2*((k:ℝ)+1)^2/(((k:ℝ)+2)*(2*(k:ℝ)+1))
  let p := 1 - s^l
  let q := 1 - (1/(2:ℝ))^l
  let a := 1 + 2*r^l
  let U := ∑ i ∈ range (k+1), ((3*k+1).choose i:ℝ)^l
  let V := ∑ i ∈ range (k+1), (k.choose i:ℝ)^l
  let W := ∑ i ∈ range (k+2), ((k+1).choose i:ℝ)^l
  let Y := ∑ i ∈ range (k+2), ((3*k+1).choose i:ℝ)^l
  have hp : 0 < p := sub_pos.mpr (pow_lt_one₀ (by unfold s; positivity)
    (by unfold s; rw [div_lt_one (by positivity)]; linarith) hl.ne')
  have hq : 0 < q := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hl.ne')
  have hout : 0 < x := by unfold x; exact_mod_cast Nat.choose_pos (show k+1 ≤ 3*k+1 by omega)
  have hb : 0 < b := by unfold b; exact_mod_cast Nat.choose_pos (show m ≤ k by omega)
  have hx : x * z = d * (2*((k:ℝ)+1)/((k:ℝ)+2)) := by
    have ch := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq (3*k+1) k)
    push_cast [Nat.cast_sub (show k ≤ 3*k+1 by omega)] at ch
    unfold z x d
    field_simp
    linear_combination ch
  have hu : q * U ≤ d^l :=
    prefix_ratio (3*k+1) k l (by omega) (1/2) (by norm_num) (by push_cast; linarith)
  have hw : p * W ≤ 2 * ((2*((k:ℝ)+1)/((k:ℝ)+2)) * b)^l := odd_majorant k m l hm
  have hv : a * b^l ≤ V := by
    unfold V a b r
    rw [hm]
    exact three_middle m l (by omega)
  have hy : x^l ≤ Y := by
    unfold Y
    rw [sum_range_succ]
    exact le_add_of_nonneg_left (sum_nonneg (fun _ _ => by positivity))
  have g : 2 * z^l < p * q * a := bound
  have hstrict : U * W < Y * V := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hp hq).le
    calc
      p * q * (U * W) = (q * U) * (p * W) := by ring
      _ ≤ d^l * (2 * ((2*((k:ℝ)+1)/((k:ℝ)+2)) * b)^l) :=
        mul_le_mul hu hw (mul_nonneg hp.le (by unfold W; positivity)) (by unfold d; positivity)
      _ = 2 * (d * (2*((k:ℝ)+1)/((k:ℝ)+2)) * b)^l := by rw [mul_pow, mul_pow, mul_pow]; ring
      _ = 2 * z^l * (x^l*b^l) := by rw [← hx, mul_pow, mul_pow]; ring
      _ < p * q * a * (x^l*b^l) := mul_lt_mul_of_pos_right g (by positivity)
      _ = p * q * (x^l * (a * b^l)) := by ring
      _ ≤ p * q * (Y * V) := mul_le_mul_of_nonneg_left
        (mul_le_mul hy hv (by unfold a r; positivity) ((pow_nonneg hout.le l).trans hy)) (mul_pos hp hq).le
  unfold U V W Y at hstrict
  exact_mod_cast hstrict

def H1 : Prop := ∀ k l : ℕ, Even k → k < 64 → 32 ≤ l → k ≤ l → l < 2*k →
  (2:ℝ) * (2*((k:ℝ)+1)^2/(((k:ℝ)+2)*(2*(k:ℝ)+1)))^l <
    (1-((k:ℝ)/(k+4))^l) * (1-(1/(2:ℝ))^l) * (1+2*((k:ℝ)/(k+2))^l)

def H2 : Prop := ∀ l k : ℕ, Even k → 32 ≤ l → l < k → (k + 1)^2 < l^3 →
  (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
      (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
    (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
      (∑ i ∈ range (k + 1), (k.choose i) ^ l)

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1.H2 := by
  intro small lower l k hl hk hc
  rcases Nat.even_or_odd k with he | ho
  · rcases lt_or_ge l k with h | h
    · exact lower l k he hl h hc
    · apply ne_of_lt
      apply even_ascent k l he (by omega) (by omega)
      rcases lt_or_ge k 64 with h₀ | h₀
      · exact small k l he h₀ hl h hk
      · exact even_scalar k l h₀ h hk
  · exact ne_of_gt (odd_descent k l hl hk hc ho)

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1_H2_R1
