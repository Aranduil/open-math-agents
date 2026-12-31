import OMAStatements.S_oeis_a321942
open OMA.S_oeis_a321942

open Nat renaming factorial_succ → facS, add_choose_mul_factorial_mul_factorial → chooseF
open Real renaming exp → expA, exp_pos → posE
open Finset renaming range → rgA
open OMA.S_oeis_a321942 renaming A000262 → Lah

open scoped Nat
open MeasureTheory Set Filter Topology

-- Part 1. The Lah sums A000262 satisfy the recurrence of a (creative telescoping).
-- T j k is the k-th term of A000262 (j + 1).

def TL (n k : ℕ) : ℚ :=
  (k ! : ℚ) * (n.choose k : ℚ) * ((n + 1).choose k : ℚ)

lemma TL0 (n k : ℕ) (h : n < k) : TL n k = 0 := by
  simp [TL, Nat.choose_eq_zero_of_lt h]

lemma TLc (k j : ℕ) :
    TL (k + j) k = ((k + j)! : ℚ) * ((k + j + 1)! : ℚ) /
      ((k ! : ℚ) * (j ! : ℚ) * ((j + 1)! : ℚ)) := by
  have e1 : ((k + j).choose k : ℚ) * (j !) * (k !) =
      (k + j)! := by
    have h := chooseF j k
    rw [Nat.add_comm j k] at h
    exact_mod_cast h
  have e2 : ((k + j + 1).choose k : ℚ) * ((j + 1)!) * (k !) =
      (k + j + 1)! := by
    have h := chooseF (j + 1) k
    rw [show j + 1 + k = k + j + 1 by ring] at h
    exact_mod_cast h
  have hk : (k ! : ℚ) ≠ 0 := by positivity
  have hj : (j ! : ℚ) ≠ 0 := by positivity
  have hj1 : ((j + 1)! : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff (by positivity)]
  unfold TL
  linear_combination ((k ! : ℚ) * ((k + j + 1).choose k : ℚ) *
    ((j + 1)! : ℚ)) * e1 + ((k + j)! : ℚ) * e2

-- Shift in n.
lemma shS (n k : ℕ) :
    TL n k * (((n : ℚ) + 1) * ((n : ℚ) + 2)) =
      TL (n + 1) k * (((n : ℚ) + 1 - k) * ((n : ℚ) + 2 - k)) := by
  rcases lt_trichotomy k (n + 1) with h | h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ n)
    rw [show k + j + 1 = k + (j + 1) from rfl, TLc k j, TLc k (j + 1)]
    rw [show k + (j + 1) + 1 = k + j + 1 + 1 from rfl, show k + (j + 1) = k + j + 1 from rfl]
    rw [facS (k + j + 1), facS (k + j), facS (j + 1),
      facS j]
    push_cast
    field_simp
    ring
  · rw [TL0 n k (by omega), h]
    push_cast
    ring
  · rw [TL0 n k (by omega), TL0 (n + 1) k h]
    ring

-- Shift in k.
lemma shK (n k : ℕ) :
    TL n (k + 1) * ((k : ℚ) + 1) =
      TL n k * (((n : ℚ) - k) * ((n : ℚ) + 1 - k)) := by
  rcases lt_trichotomy k n with h | h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ n from h)
    rw [TLc (k + 1) j, show k + 1 + j = k + (j + 1) by ring,
      TLc k (j + 1)]
    rw [facS k, facS (j + 1), facS j]
    push_cast
    field_simp
    ring
  · rw [TL0 n (k + 1) (by omega), h]
    ring
  · rw [TL0 n k h, TL0 n (k + 1) (by omega)]
    ring

-- The certificate.
def gL (m k : ℕ) : ℚ :=
  TL (m + 2) k * ((k : ℚ) * (((m : ℚ) + 2 - k) ^ 2 - (m : ℚ) - 3)) /
    (((m : ℚ) + 2) * ((m : ℚ) + 3))

lemma stepL (m k : ℕ) :
    TL (m + 2) k - (2 * (m : ℚ) + 5) * TL (m + 1) k +
        ((m : ℚ) + 2) * ((m : ℚ) + 1) * TL m k =
      gL m (k + 1) - gL m k := by
  have h1 := shS (m + 1) k
  have h2 := shS m k
  have h3 := shK (m + 2) k
  rw [show m + 1 + 1 = m + 2 from rfl] at h1
  push_cast at h1 h2 h3
  have p1 : (m : ℚ) + 1 ≠ 0 := by positivity
  have p2 : (m : ℚ) + 2 ≠ 0 := by positivity
  have p3 : (m : ℚ) + 3 ≠ 0 := by positivity
  have pk : (k : ℚ) + 1 ≠ 0 := by positivity
  have e1 : TL (m + 1) k = TL (m + 2) k * (((m : ℚ) + 2 - k) * ((m : ℚ) + 3 - k)) /
      (((m : ℚ) + 2) * ((m : ℚ) + 3)) := by
    rw [eq_div_iff (by positivity)]
    linear_combination h1
  have e2 : TL m k = TL (m + 1) k * (((m : ℚ) + 1 - k) * ((m : ℚ) + 2 - k)) /
      (((m : ℚ) + 1) * ((m : ℚ) + 2)) := by
    rw [eq_div_iff (by positivity)]
    linear_combination h2
  have e3 : TL (m + 2) (k + 1) =
      TL (m + 2) k * (((m : ℚ) + 2 - k) * ((m : ℚ) + 3 - k)) / ((k : ℚ) + 1) := by
    rw [eq_div_iff (by positivity)]
    linear_combination h3
  unfold gL
  rw [e3, e2, e1]
  push_cast
  field_simp
  ring

lemma extL (n d N : ℕ) (hN : N = n + 1 + d) :
    ∑ k ∈ rgA (n + 1), TL n k = ∑ k ∈ rgA N, TL n k := by
  subst hN
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [ih, show n + 1 + (d + 1) = n + 1 + d + 1 from rfl, Finset.sum_range_succ _ (n + 1 + d),
      TL0 n (n + 1 + d) (by omega), add_zero]

lemma castL (j : ℕ) :
    ((Lah (j + 1) : ℕ) : ℚ) = ∑ k ∈ rgA (j + 1), TL j k := by
  simp [Lah, TL]

lemma Lrec (m : ℕ) :
    ((Lah (m + 3) : ℕ) : ℚ) =
      (2 * (m : ℚ) + 5) * (Lah (m + 2) : ℚ) -
        ((m : ℚ) + 2) * ((m : ℚ) + 1) * (Lah (m + 1) : ℚ) := by
  have tel : ∑ k ∈ rgA (m + 2 + 1), (TL (m + 2) k -
      (2 * (m : ℚ) + 5) * TL (m + 1) k + ((m : ℚ) + 2) * ((m : ℚ) + 1) * TL m k) = 0 := by
    rw [Finset.sum_congr rfl (λ k _ ↦ stepL m k), Finset.sum_range_sub]
    have h0 : TL (m + 2) (m + 2 + 1) = 0 := TL0 _ _ (by omega)
    simp [gL, h0]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at tel
  have s2 : ((Lah (m + 3) : ℕ) : ℚ) =
      ∑ k ∈ rgA (m + 2 + 1), TL (m + 2) k := castL (m + 2)
  have s1 : ((Lah (m + 2) : ℕ) : ℚ) =
      ∑ k ∈ rgA (m + 2 + 1), TL (m + 1) k :=
    (castL (m + 1)).trans (extL (m + 1) 1 _ (by omega))
  have s0 : ((Lah (m + 1) : ℕ) : ℚ) =
      ∑ k ∈ rgA (m + 2 + 1), TL m k :=
    (castL m).trans (extL m 2 _ (by omega))
  rw [s2, s1, s0]
  linear_combination tel

-- Part 2. The integrals satisfy the same recurrence.

noncomputable def IL (n : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), (x / (1 + x)) ^ n * expA (-x)

lemma intL (n : ℕ) :
    IntegrableOn (λ x : ℝ => (x / (1 + x)) ^ n * expA (-x)) (Ioi 0) := by
  have hc : ContinuousOn (λ x : ℝ => (x / (1 + x)) ^ n * expA (-x)) (Ioi 0) := by
    apply ContinuousOn.mul
    · apply ContinuousOn.pow
      apply ContinuousOn.div continuousOn_id (continuousOn_const.add continuousOn_id)
      intro x hx
      have hx0 : (0 : ℝ) < x := hx
      show (1 : ℝ) + x ≠ 0
      positivity
    · exact Continuous.continuousOn (by fun_prop)
  refine Integrable.mono' (integrableOn_exp_neg_Ioi 0) (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  show ‖(x / (1 + x)) ^ n * expA (-x)‖ ≤ expA (-x)
  have h1 : 0 ≤ x / (1 + x) := by positivity
  have h2 : x / (1 + x) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (posE _).le (pow_le_one₀ h1 h2)

lemma recL (m : ℕ) :
    ((m : ℝ) + 1) * IL (m + 2) - (2 * (m : ℝ) + 3) * IL (m + 1) +
      ((m : ℝ) + 1) * IL m = 0 := by
  unfold IL
  have i2 := (intL (m + 2)).const_mul ((m:ℝ)+1)
  have i1 := (intL (m + 1)).const_mul (2*(m:ℝ)+3)
  have i0 := (intL m).const_mul ((m:ℝ)+1)
  have i21 : Integrable (λ x : ℝ => ((m : ℝ) + 1) * ((x / (1 + x)) ^ (m + 2) * expA (-x)) -
      (2 * (m : ℝ) + 3) * ((x / (1 + x)) ^ (m + 1) * expA (-x))) (volume.restrict (Ioi 0)) :=
    i2.sub i1
  have iall : IntegrableOn (λ x : ℝ => ((m : ℝ) + 1) * ((x / (1 + x)) ^ (m + 2) * expA (-x)) -
      (2 * (m : ℝ) + 3) * ((x / (1 + x)) ^ (m + 1) * expA (-x)) +
      ((m : ℝ) + 1) * ((x / (1 + x)) ^ m * expA (-x))) (Ioi 0) := i21.add i0
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (λ y : ℝ => (y / (1 + y)) ^ (m + 1) * expA (-y))
      (((m : ℝ) + 1) * ((x / (1 + x)) ^ (m + 2) * expA (-x)) -
        (2 * (m : ℝ) + 3) * ((x / (1 + x)) ^ (m + 1) * expA (-x)) +
        ((m : ℝ) + 1) * ((x / (1 + x)) ^ m * expA (-x))) x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have hne : (1 : ℝ) + x ≠ 0 := by positivity
    have hid := hasDerivAt_id' x
    have h1 := hid.div (hid.const_add 1) hne
    have key := (h1.pow (m+1)).mul (hasDerivAt_neg' x).exp
    have hD : (1 * (1 + x) - x * 1) / (1 + x) ^ 2 = (1 - x / (1 + x)) ^ 2 := by
      field_simp
      ring
    rw [hD, Nat.add_sub_cancel] at key
    convert key using 1 <;> try rfl
    simp only [Pi.div_apply, Pi.pow_apply]
    push_cast
    ring
  have hlim : Tendsto (λ y : ℝ => (y / (1 + y)) ^ (m + 1) * expA (-y)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      Real.tendsto_exp_neg_atTop_nhds_zero ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      positivity
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have h1 : 0 ≤ x / (1 + x) := by positivity
      have h2 : x / (1 + x) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      exact mul_le_of_le_one_left (posE _).le (pow_le_one₀ h1 h2)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv iall hlim
  rw [integral_add i21 i0, integral_sub i2 i1, integral_const_mul, integral_const_mul,
    integral_const_mul] at hftc
  rw [hftc]
  simp

lemma IL0 : IL 0 = 1 := by
  unfold IL
  simp only [pow_zero, one_mul]
  exact integral_exp_neg_Ioi_zero

lemma IL1 : IL 1 = 1 - G := by
  unfold IL G
  have hG : IntegrableOn (λ x : ℝ => expA (-x) / (1 + x)) (Ioi 0) := by
    refine ((intL 0).sub (intL 1)).congr_fun ?_ measurableSet_Ioi
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hne : (1 : ℝ) + x ≠ 0 := by positivity
    simp only [Pi.sub_apply, pow_zero, pow_one, one_mul]
    field_simp
    ring
  have e : ∫ x in Ioi (0 : ℝ), (x / (1 + x)) ^ 1 * expA (-x) =
      ∫ x in Ioi (0 : ℝ), (expA (-x) - expA (-x) / (1 + x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hne : (1 : ℝ) + x ≠ 0 := by positivity
    simp only [pow_one]
    field_simp
    ring
  rw [e, integral_sub (integrableOn_exp_neg_Ioi 0) hG, integral_exp_neg_Ioi_zero]

-- Part 3. Induction.

lemma claimL (m : ℕ) :
    IL (m + 1) * (m ! : ℝ) = (a (m + 1) : ℝ) -
        (Lah (m + 1) : ℝ) * G ∧
      IL (m + 2) * ((m + 1)! : ℝ) = (a (m + 2) : ℝ) -
        (Lah (m + 2) : ℝ) * G := by
  induction m with
  | zero =>
    have h0 := IL0
    have h1 := IL1
    have r := recL 0
    have L1 : Lah 1 = 1 := by decide +kernel
    have L2 : Lah 2 = 3 := by decide +kernel
    have a1 : a 1 = 1 := rfl
    have a2 : a 2 = 2 := rfl
    simp only [Nat.zero_add] at r ⊢
    rw [L1, L2, a1, a2]
    push_cast at r ⊢
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one] at r ⊢
    constructor <;> linarith
  | succ m ih =>
    obtain ⟨hP0, hP1⟩ := ih
    refine ⟨hP1, ?_⟩
    have r := recL (m + 1)
    simp only [show m + 1 + 1 = m + 2 from rfl, show m + 1 + 2 = m + 3 from rfl] at r ⊢
    have hL := congrArg (λ x : ℚ => (x : ℝ)) (Lrec m)
    push_cast at hL
    rw [facS m] at hP1
    rw [facS (m+1), facS m, a, hL]
    push_cast at r hP1 ⊢
    linear_combination ((m : ℝ) + 1) * (m ! : ℝ) * r + (2 * (m : ℝ) + 5) * hP1 -
      ((m : ℝ) + 2) * ((m : ℝ) + 1) * hP0

theorem OMA.solution : type_of% @OMA.S_oeis_a321942.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  show IL (m + 1) = _
  rw [← (claimL m).1, one_div, mul_comm (IL (m + 1)) _,
    inv_mul_cancel_left₀ (by positivity)]
