import OMAStatements.S_mo_304151_c2
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open OMA.S_mo_304151_c2

namespace OMA.P_mo_304151_c2

open Polynomial Finset

lemma ring_choose_succ (r : ℝ) (m : ℕ) :
    Ring.choose r (m + 1) = Ring.choose r m * (r - (m : ℝ)) / ((m : ℝ) + 1) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast]
  simp only [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp
  ring

noncomputable def choosePoly (a b : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | m + 1 => C (((m : ℝ) + 1)⁻¹) * (choosePoly a b m * (C a * X + C (b - (m : ℝ))))

lemma choosePoly_eval (a b : ℝ) (m : ℕ) (x : ℝ) :
    (choosePoly a b m).eval x = Ring.choose (a * x + b) m := by
  induction m with
  | zero => simp [choosePoly, Ring.choose_zero_right]
  | succ m ih =>
    simp only [choosePoly, eval_mul, eval_C, eval_add, eval_X, ih, ring_choose_succ]
    ring

lemma choosePoly_coeff_gt (a b : ℝ) (m j : ℕ) (hj : m < j) :
    (choosePoly a b m).coeff j = 0 := by
  induction m generalizing j with
  | zero =>
    have hj0 : j ≠ 0 := Nat.ne_of_gt hj
    simp [choosePoly, coeff_one, hj0]
  | succ m ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · omega
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
      have hj' : m < j' := Nat.succ_lt_succ_iff.mp hj
      have hj'' : m < j' + 1 := Nat.lt_succ_of_lt hj'
      simp only [choosePoly, coeff_C_mul]
      rw [add_comm (C a * X) _, mul_add, coeff_add, coeff_mul_C, mul_comm (C a) X,
        ← mul_assoc, coeff_mul_C, coeff_mul_X]
      rw [ih j' hj', ih (j' + 1) hj'']
      ring

lemma choosePoly_coeff_self (a b : ℝ) (m : ℕ) :
    (choosePoly a b m).coeff m = a ^ m / (m.factorial : ℝ) := by
  induction m with
  | zero => simp [choosePoly]
  | succ m ih =>
    simp only [choosePoly, coeff_C_mul]
    rw [add_comm (C a * X) _, mul_add, coeff_add, coeff_mul_C, mul_comm (C a) X,
      ← mul_assoc, coeff_mul_C, coeff_mul_X, ih,
      choosePoly_coeff_gt a b m (m + 1) (Nat.lt_succ_self m)]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
    ring

noncomputable def subLeadingCoeff (P : ℝ[X]) (m : ℕ) : ℝ :=
  if m = 0 then 0 else P.coeff (m - 1)

lemma subLeadingCoeff_choosePoly {a : ℝ} (ha : a ≠ 0) (b : ℝ) (m : ℕ) :
    subLeadingCoeff (choosePoly a b m) m =
      (a ^ m / (m.factorial : ℝ)) * ((m : ℝ) * b - (m : ℝ) * ((m : ℝ) - 1) / 2) / a := by
  induction m with
  | zero => simp [subLeadingCoeff]
  | succ m ih =>
    simp only [subLeadingCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    simp only [choosePoly, coeff_C_mul]
    rw [add_comm (C a * X) _, mul_add, coeff_add, coeff_mul_C, mul_comm (C a) X,
      ← mul_assoc, coeff_mul_C]
    rcases m with _ | m
    · simp only [choosePoly, Nat.cast_zero, sub_zero, coeff_one_zero, coeff_mul_X_zero]
      field_simp
      ring
    · have ih' : (choosePoly a b (m + 1)).coeff m =
          (a ^ (m + 1) / ((m + 1).factorial : ℝ)) *
            ((m + 1 : ℝ) * b - (m + 1 : ℝ) * ((m + 1 : ℝ) - 1) / 2) / a := by
        simpa [subLeadingCoeff] using ih
      rw [coeff_mul_X, ih', choosePoly_coeff_self]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hm2 : ((m : ℝ) + 1 + 1) ≠ 0 := by positivity
      have hf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp
      ring

lemma mul_coeff_gt {P Q : ℝ[X]} {s t j : ℕ}
    (hP : ∀ i, s < i → P.coeff i = 0) (hQ : ∀ i, t < i → Q.coeff i = 0) (hj : s + t < j) :
    (P * Q).coeff j = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hij_eq : ij.1 + ij.2 = j := Finset.mem_antidiagonal.mp hij
  by_cases h1 : s < ij.1
  · simp [hP ij.1 h1]
  · have h2 : t < ij.2 := by omega
    simp [hQ ij.2 h2]

lemma mul_coeff_add {P Q : ℝ[X]} {s t : ℕ}
    (hP : ∀ i, s < i → P.coeff i = 0) (hQ : ∀ i, t < i → Q.coeff i = 0) :
    (P * Q).coeff (s + t) = P.coeff s * Q.coeff t := by
  rw [coeff_mul]
  apply Finset.sum_eq_single (s, t)
  · intro ij hij hne
    have hij_eq : ij.1 + ij.2 = s + t := Finset.mem_antidiagonal.mp hij
    by_cases h1 : s < ij.1
    · simp [hP ij.1 h1]
    · by_cases h2 : t < ij.2
      · simp [hQ ij.2 h2]
      · exfalso
        apply hne
        ext <;> omega
  · intro hnot
    exfalso
    exact hnot (Finset.mem_antidiagonal.mpr rfl)

lemma mul_coeff_add_sub_one {P Q : ℝ[X]} {s t : ℕ}
    (hP : ∀ i, s < i → P.coeff i = 0) (hQ : ∀ i, t < i → Q.coeff i = 0) (hst : 1 ≤ s + t) :
    (P * Q).coeff (s + t - 1) =
      subLeadingCoeff P s * Q.coeff t + P.coeff s * subLeadingCoeff Q t := by
  rw [coeff_mul]
  rcases s with _ | s <;> rcases t with _ | t
  · omega
  · simp only [zero_add, Nat.add_sub_cancel, subLeadingCoeff, ↓reduceIte, Nat.succ_ne_zero,
      zero_mul]
    apply Finset.sum_eq_single (0, t)
    · intro ij hij hne
      have hij_eq : ij.1 + ij.2 = t := Finset.mem_antidiagonal.mp hij
      by_cases h1 : 0 < ij.1
      · simp [hP ij.1 h1]
      · exfalso
        apply hne
        ext <;> omega
    · intro hnot
      exfalso
      exact hnot (Finset.mem_antidiagonal.mpr (zero_add t))
  · simp only [add_zero, Nat.add_sub_cancel, subLeadingCoeff, Nat.succ_ne_zero, ↓reduceIte,
      mul_zero]
    apply Finset.sum_eq_single (s, 0)
    · intro ij hij hne
      have hij_eq : ij.1 + ij.2 = s := Finset.mem_antidiagonal.mp hij
      by_cases h2 : 0 < ij.2
      · simp [hQ ij.2 h2]
      · exfalso
        apply hne
        ext <;> omega
    · intro hnot
      exfalso
      exact hnot (Finset.mem_antidiagonal.mpr (add_zero s))
  · have h_sub_eq : (s + 1) + (t + 1) - 1 = s + (t + 1) := by omega
    rw [h_sub_eq]
    simp only [subLeadingCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hmem1 : (s, t + 1) ∈ Finset.antidiagonal (s + (t + 1)) :=
      Finset.mem_antidiagonal.mpr rfl
    have hmem2 : (s + 1, t) ∈ Finset.antidiagonal (s + (t + 1)) :=
      Finset.mem_antidiagonal.mpr (by omega)
    have hne12 : (s, t + 1) ≠ (s + 1, t) := by
      intro h
      have := congrArg Prod.fst h
      omega
    have hsub : {(s, t + 1), (s + 1, t)} ⊆ Finset.antidiagonal (s + (t + 1)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne12]
    · intro ij hij hnot
      have hij_eq : ij.1 + ij.2 = s + (t + 1) := Finset.mem_antidiagonal.mp hij
      by_cases h1 : s + 1 < ij.1
      · simp [hP ij.1 h1]
      · by_cases h2 : t + 1 < ij.2
        · simp [hQ ij.2 h2]
        · exfalso
          apply hnot
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have hle1 : ij.1 ≤ s + 1 := Nat.le_of_not_lt h1
          have hle2 : ij.2 ≤ t + 1 := Nat.le_of_not_lt h2
          rcases Nat.eq_or_lt_of_le hle1 with heq1 | hlt1
          · right; ext <;> omega
          · left; ext <;> omega

lemma sum_choose_real (k : ℕ) :
    ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) = (2 : ℝ) ^ k := by
  exact_mod_cast Nat.sum_range_choose k

lemma sum_mul_choose_real (k : ℕ) :
    2 * ∑ s ∈ Finset.range (k + 1), (s : ℝ) * (Nat.choose k s : ℝ) = (k : ℝ) * (2 : ℝ) ^ k := by
  have h1 : ∑ s ∈ Finset.range (k + 1), (s : ℝ) * (Nat.choose k s : ℝ) =
      ∑ s ∈ Finset.range (k + 1), ((k - s : ℕ) : ℝ) * (Nat.choose k (k - s) : ℝ) := by
    rw [← Finset.sum_range_reflect (fun s => (s : ℝ) * (Nat.choose k s : ℝ)) (k + 1)]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hsub : k + 1 - 1 - s = k - s := by omega
    rw [hsub]
  have h2 : ∑ s ∈ Finset.range (k + 1), ((k - s : ℕ) : ℝ) * (Nat.choose k (k - s) : ℝ) =
      ∑ s ∈ Finset.range (k + 1), ((k : ℝ) - (s : ℝ)) * (Nat.choose k s : ℝ) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [Nat.cast_sub hsk, Nat.choose_symm hsk]
  calc
    2 * ∑ s ∈ Finset.range (k + 1), (s : ℝ) * (Nat.choose k s : ℝ)
        = ∑ s ∈ Finset.range (k + 1), (s : ℝ) * (Nat.choose k s : ℝ) +
          ∑ s ∈ Finset.range (k + 1), ((k : ℝ) - (s : ℝ)) * (Nat.choose k s : ℝ) := by
      nth_rw 1 [two_mul]
      rw [h1, h2]
    _ = ∑ s ∈ Finset.range (k + 1), (k : ℝ) * (Nat.choose k s : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    _ = (k : ℝ) * (2 : ℝ) ^ k := by
      rw [← Finset.mul_sum, sum_choose_real]

lemma sum_sq_mul_choose_real (k : ℕ) :
    4 * ∑ s ∈ Finset.range (k + 1), (s : ℝ) ^ 2 * (Nat.choose k s : ℝ) =
      (k : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero]
    have hstep : ∑ s ∈ Finset.range (m + 1), ((s + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose (m + 1) (s + 1) : ℝ) =
        ((m : ℝ) + 1) * (∑ s ∈ Finset.range (m + 1), (s : ℝ) * (Nat.choose m s : ℝ) +
          ∑ s ∈ Finset.range (m + 1), (Nat.choose m s : ℝ)) := by
      conv_rhs => rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hid : ((s + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (s + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m s : ℝ) := by
        exact_mod_cast (by rw [mul_comm, ← Nat.add_one_mul_choose_eq] :
          (s + 1) * Nat.choose (m + 1) (s + 1) = (m + 1) * Nat.choose m s)
      push_cast
      calc
        ((s : ℝ) + 1) ^ 2 * (Nat.choose (m + 1) (s + 1) : ℝ)
            = ((s : ℝ) + 1) * (((s + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (s + 1) : ℝ)) := by
          push_cast; ring
        _ = ((s : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) * (Nat.choose m s : ℝ)) := by rw [hid]
        _ = ((m : ℝ) + 1) * ((s : ℝ) * (Nat.choose m s : ℝ) + (Nat.choose m s : ℝ)) := by
          push_cast; ring
    rw [hstep]
    have h1 := sum_mul_choose_real m
    have h2 := sum_choose_real m
    push_cast
    calc
      4 * (((m : ℝ) + 1) * (∑ s ∈ Finset.range (m + 1), (s : ℝ) * (Nat.choose m s : ℝ) +
          ∑ s ∈ Finset.range (m + 1), (Nat.choose m s : ℝ)))
          = ((m : ℝ) + 1) * (2 * (2 * ∑ s ∈ Finset.range (m + 1), (s : ℝ) * (Nat.choose m s : ℝ)) +
              4 * ∑ s ∈ Finset.range (m + 1), (Nat.choose m s : ℝ)) := by ring
      _ = ((m : ℝ) + 1) * (2 * ((m : ℝ) * (2 : ℝ) ^ m) + 4 * (2 : ℝ) ^ m) := by rw [h1, h2]
      _ = ((m : ℝ) + 1) * (((m : ℝ) + 1) + 1) * (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

noncomputable def firstSumPoly (k : ℕ) : ℝ[X] :=
  ∑ s ∈ Finset.range (k + 1),
    choosePoly 2 (-(s : ℝ) / 2) s * choosePoly 2 (-3 * (s : ℝ) / 2) (k - s)

noncomputable def secondSumPoly (k : ℕ) : ℝ[X] :=
  ∑ s ∈ Finset.range (k + 1),
    choosePoly 2 (-(s : ℝ)) s * choosePoly 2 (-(s : ℝ)) (k - s)

noncomputable def boundPoly (c : ℝ) (k : ℕ) : ℝ[X] :=
  choosePoly 4 (-c * (k : ℝ)) k

lemma firstSumPoly_eval (n k : ℕ) : (firstSumPoly k).eval (n : ℝ) = firstSum n k := by
  simp only [firstSumPoly, firstSum, eval_finset_sum, eval_mul, choosePoly_eval]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring_nf

lemma secondSumPoly_eval (n k : ℕ) : (secondSumPoly k).eval (n : ℝ) = secondSum n k := by
  simp only [secondSumPoly, secondSum, eval_finset_sum, eval_mul, choosePoly_eval]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring_nf

lemma boundPoly_eval (c : ℝ) (n k : ℕ) :
    (boundPoly c k).eval (n : ℝ) = Ring.choose (4 * (n : ℝ) - c * (k : ℝ)) k := by
  simp only [boundPoly, choosePoly_eval]
  ring_nf

lemma choose_split_real {k s : ℕ} (hsk : s ≤ k) :
    (2 : ℝ) ^ s / (s.factorial : ℝ) * ((2 : ℝ) ^ (k - s) / ((k - s).factorial : ℝ)) =
      (2 : ℝ) ^ k / (k.factorial : ℝ) * (Nat.choose k s : ℝ) := by
  have hfac : (Nat.choose k s : ℝ) * (s.factorial : ℝ) * ((k - s).factorial : ℝ) =
      (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsk
  have hs_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hks_ne : ((k - s).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - s))
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpow : (2 : ℝ) ^ s * (2 : ℝ) ^ (k - s) = (2 : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_cancel' hsk]
  field_simp
  calc
    (2 : ℝ) ^ s * (2 : ℝ) ^ (k - s) * (k.factorial : ℝ)
        = (2 : ℝ) ^ k * ((Nat.choose k s : ℝ) * (s.factorial : ℝ) * ((k - s).factorial : ℝ)) := by
      rw [hpow, hfac]
    _ = (s.factorial : ℝ) * ((k - s).factorial : ℝ) * (2 : ℝ) ^ k * (Nat.choose k s : ℝ) := by ring

lemma firstSumPoly_coeff_gt (k j : ℕ) (hj : k < j) : (firstSumPoly k).coeff j = 0 := by
  rw [firstSumPoly, finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro s hs
  have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  apply mul_coeff_gt (choosePoly_coeff_gt _ _ s) (choosePoly_coeff_gt _ _ (k - s))
  omega

lemma secondSumPoly_coeff_gt (k j : ℕ) (hj : k < j) : (secondSumPoly k).coeff j = 0 := by
  rw [secondSumPoly, finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro s hs
  have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  apply mul_coeff_gt (choosePoly_coeff_gt _ _ s) (choosePoly_coeff_gt _ _ (k - s))
  omega

lemma boundPoly_coeff_gt (c : ℝ) (k j : ℕ) (hj : k < j) : (boundPoly c k).coeff j = 0 :=
  choosePoly_coeff_gt _ _ k j hj

lemma firstSumPoly_coeff_self (k : ℕ) :
    (firstSumPoly k).coeff k = (4 : ℝ) ^ k / (k.factorial : ℝ) := by
  rw [firstSumPoly, finset_sum_coeff]
  have hsum : ∑ s ∈ Finset.range (k + 1),
      (choosePoly 2 (-(s : ℝ) / 2) s * choosePoly 2 (-3 * (s : ℝ) / 2) (k - s)).coeff k =
      ∑ s ∈ Finset.range (k + 1),
        ((2 : ℝ) ^ k / (k.factorial : ℝ)) * (Nat.choose k s : ℝ) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hadd : s + (k - s) = k := Nat.add_sub_cancel' hsk
    rw [show (choosePoly 2 (-(s : ℝ) / 2) s * choosePoly 2 (-3 * (s : ℝ) / 2) (k - s)).coeff k =
        (choosePoly 2 (-(s : ℝ) / 2) s * choosePoly 2 (-3 * (s : ℝ) / 2) (k - s)).coeff (s + (k - s)) by
      rw [hadd]]
    rw [mul_coeff_add (choosePoly_coeff_gt _ _ s) (choosePoly_coeff_gt _ _ (k - s)),
      choosePoly_coeff_self, choosePoly_coeff_self, choose_split_real hsk]
  rw [hsum, ← Finset.mul_sum, sum_choose_real]
  have h4 : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  rw [div_mul_eq_mul_div, h4]

lemma secondSumPoly_coeff_self (k : ℕ) :
    (secondSumPoly k).coeff k = (4 : ℝ) ^ k / (k.factorial : ℝ) := by
  rw [secondSumPoly, finset_sum_coeff]
  have hsum : ∑ s ∈ Finset.range (k + 1),
      (choosePoly 2 (-(s : ℝ)) s * choosePoly 2 (-(s : ℝ)) (k - s)).coeff k =
      ∑ s ∈ Finset.range (k + 1),
        ((2 : ℝ) ^ k / (k.factorial : ℝ)) * (Nat.choose k s : ℝ) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hadd : s + (k - s) = k := Nat.add_sub_cancel' hsk
    rw [show (choosePoly 2 (-(s : ℝ)) s * choosePoly 2 (-(s : ℝ)) (k - s)).coeff k =
        (choosePoly 2 (-(s : ℝ)) s * choosePoly 2 (-(s : ℝ)) (k - s)).coeff (s + (k - s)) by
      rw [hadd]]
    rw [mul_coeff_add (choosePoly_coeff_gt _ _ s) (choosePoly_coeff_gt _ _ (k - s)),
      choosePoly_coeff_self, choosePoly_coeff_self, choose_split_real hsk]
  rw [hsum, ← Finset.mul_sum, sum_choose_real]
  have h4 : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  rw [div_mul_eq_mul_div, h4]

lemma boundPoly_coeff_self (c : ℝ) (k : ℕ) :
    (boundPoly c k).coeff k = (4 : ℝ) ^ k / (k.factorial : ℝ) :=
  choosePoly_coeff_self 4 (-c * (k : ℝ)) k

lemma firstSumPoly_coeff_sub_one {k : ℕ} (hk : 1 ≤ k) :
    (firstSumPoly k).coeff (k - 1) =
      ((4 : ℝ) ^ k / (k.factorial : ℝ) / 4) * (-(3 / 2 : ℝ) * (k : ℝ) ^ 2 + (k : ℝ)) := by
  rw [firstSumPoly, finset_sum_coeff]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hterm : ∑ s ∈ Finset.range (k + 1),
      (choosePoly 2 (-(s : ℝ) / 2) s * choosePoly 2 (-3 * (s : ℝ) / 2) (k - s)).coeff (k - 1) =
      ((2 : ℝ) ^ k / (k.factorial : ℝ) / 4) *
        ∑ s ∈ Finset.range (k + 1),
          ((-(k : ℝ) * ((k : ℝ) - 1)) * (Nat.choose k s : ℝ) -
            (k : ℝ) * ((s : ℝ) * (Nat.choose k s : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hadd : s + (k - s) = k := Nat.add_sub_cancel' hsk
    have hst : 1 ≤ s + (k - s) := by omega
    rw [show (choosePoly 2 (-(s : ℝ) / 2) s * choosePoly 2 (-3 * (s : ℝ) / 2) (k - s)).coeff (k - 1) =
        (choosePoly 2 (-(s : ℝ) / 2) s * choosePoly 2 (-3 * (s : ℝ) / 2) (k - s)).coeff (s + (k - s) - 1) by
      rw [hadd]]
    rw [mul_coeff_add_sub_one (choosePoly_coeff_gt _ _ s) (choosePoly_coeff_gt _ _ (k - s)) hst,
      subLeadingCoeff_choosePoly h2, subLeadingCoeff_choosePoly h2,
      choosePoly_coeff_self, choosePoly_coeff_self]
    have hcast : ((k - s : ℕ) : ℝ) = (k : ℝ) - (s : ℝ) := Nat.cast_sub hsk
    have hsplit := choose_split_real hsk
    calc
      (2 ^ s / (s.factorial : ℝ) * ((s : ℝ) * (-(s : ℝ) / 2) - (s : ℝ) * ((s : ℝ) - 1) / 2) / 2) *
          (2 ^ (k - s) / ((k - s).factorial : ℝ)) +
        (2 ^ s / (s.factorial : ℝ)) *
          (2 ^ (k - s) / ((k - s).factorial : ℝ) *
            (((k - s : ℕ) : ℝ) * (-3 * (s : ℝ) / 2) -
              ((k - s : ℕ) : ℝ) * (((k - s : ℕ) : ℝ) - 1) / 2) / 2)
          = (2 ^ s / (s.factorial : ℝ) * (2 ^ (k - s) / ((k - s).factorial : ℝ))) / 2 *
              (((s : ℝ) * (-(s : ℝ) / 2) - (s : ℝ) * ((s : ℝ) - 1) / 2) +
                (((k : ℝ) - (s : ℝ)) * (-3 * (s : ℝ) / 2) -
                  ((k : ℝ) - (s : ℝ)) * (((k : ℝ) - (s : ℝ)) - 1) / 2)) := by
        rw [hcast]; ring
      _ = ((2 : ℝ) ^ k / (k.factorial : ℝ) * (Nat.choose k s : ℝ)) / 2 *
            ((-(k : ℝ) * ((k : ℝ) - 1) - (k : ℝ) * (s : ℝ)) / 2) := by
        rw [hsplit]; ring
      _ = (2 : ℝ) ^ k / (k.factorial : ℝ) / 4 *
            (-(k : ℝ) * ((k : ℝ) - 1) * (Nat.choose k s : ℝ) -
              (k : ℝ) * ((s : ℝ) * (Nat.choose k s : ℝ))) := by ring
  rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_choose_real]
  have hm := sum_mul_choose_real k
  have hsum_s : ∑ s ∈ Finset.range (k + 1), (s : ℝ) * (Nat.choose k s : ℝ) =
      (k : ℝ) * (2 : ℝ) ^ k / 2 := by linarith
  rw [hsum_s]
  have h4 : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  calc
    (2 : ℝ) ^ k / (k.factorial : ℝ) / 4 *
        (-(k : ℝ) * ((k : ℝ) - 1) * (2 : ℝ) ^ k - (k : ℝ) * ((k : ℝ) * (2 : ℝ) ^ k / 2))
        = ((2 : ℝ) ^ k * (2 : ℝ) ^ k) / (k.factorial : ℝ) / 4 *
            (-(3 / 2 : ℝ) * (k : ℝ) ^ 2 + (k : ℝ)) := by ring
    _ = (4 : ℝ) ^ k / (k.factorial : ℝ) / 4 * (-(3 / 2 : ℝ) * (k : ℝ) ^ 2 + (k : ℝ)) := by
      rw [h4]

lemma secondSumPoly_coeff_sub_one {k : ℕ} (hk : 1 ≤ k) :
    (secondSumPoly k).coeff (k - 1) =
      ((4 : ℝ) ^ k / (k.factorial : ℝ) / 4) * (-(3 / 2 : ℝ) * (k : ℝ) ^ 2 + (k : ℝ) / 2) := by
  rw [secondSumPoly, finset_sum_coeff]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hterm : ∑ s ∈ Finset.range (k + 1),
      (choosePoly 2 (-(s : ℝ)) s * choosePoly 2 (-(s : ℝ)) (k - s)).coeff (k - 1) =
      ((2 : ℝ) ^ k / (k.factorial : ℝ) / 4) *
        ∑ s ∈ Finset.range (k + 1),
          ((-2) * ((s : ℝ) ^ 2 * (Nat.choose k s : ℝ)) +
            (-(k : ℝ) ^ 2 + (k : ℝ)) * (Nat.choose k s : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hadd : s + (k - s) = k := Nat.add_sub_cancel' hsk
    have hst : 1 ≤ s + (k - s) := by omega
    rw [show (choosePoly 2 (-(s : ℝ)) s * choosePoly 2 (-(s : ℝ)) (k - s)).coeff (k - 1) =
        (choosePoly 2 (-(s : ℝ)) s * choosePoly 2 (-(s : ℝ)) (k - s)).coeff (s + (k - s) - 1) by
      rw [hadd]]
    rw [mul_coeff_add_sub_one (choosePoly_coeff_gt _ _ s) (choosePoly_coeff_gt _ _ (k - s)) hst,
      subLeadingCoeff_choosePoly h2, subLeadingCoeff_choosePoly h2,
      choosePoly_coeff_self, choosePoly_coeff_self]
    have hcast : ((k - s : ℕ) : ℝ) = (k : ℝ) - (s : ℝ) := Nat.cast_sub hsk
    have hsplit := choose_split_real hsk
    calc
      (2 ^ s / (s.factorial : ℝ) * ((s : ℝ) * (-(s : ℝ)) - (s : ℝ) * ((s : ℝ) - 1) / 2) / 2) *
          (2 ^ (k - s) / ((k - s).factorial : ℝ)) +
        (2 ^ s / (s.factorial : ℝ)) *
          (2 ^ (k - s) / ((k - s).factorial : ℝ) *
            (((k - s : ℕ) : ℝ) * (-(s : ℝ)) -
              ((k - s : ℕ) : ℝ) * (((k - s : ℕ) : ℝ) - 1) / 2) / 2)
          = (2 ^ s / (s.factorial : ℝ) * (2 ^ (k - s) / ((k - s).factorial : ℝ))) / 2 *
              (((s : ℝ) * (-(s : ℝ)) - (s : ℝ) * ((s : ℝ) - 1) / 2) +
                (((k : ℝ) - (s : ℝ)) * (-(s : ℝ)) -
                  ((k : ℝ) - (s : ℝ)) * (((k : ℝ) - (s : ℝ)) - 1) / 2)) := by
        rw [hcast]; ring
      _ = ((2 : ℝ) ^ k / (k.factorial : ℝ) * (Nat.choose k s : ℝ)) / 2 *
            ((-2 * (s : ℝ) ^ 2 - (k : ℝ) ^ 2 + (k : ℝ)) / 2) := by
        rw [hsplit]; ring
      _ = (2 : ℝ) ^ k / (k.factorial : ℝ) / 4 *
            ((-2) * ((s : ℝ) ^ 2 * (Nat.choose k s : ℝ)) +
              (-(k : ℝ) ^ 2 + (k : ℝ)) * (Nat.choose k s : ℝ)) := by ring
  rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_choose_real]
  have hsq := sum_sq_mul_choose_real k
  have hsum_sq : ∑ s ∈ Finset.range (k + 1), (s : ℝ) ^ 2 * (Nat.choose k s : ℝ) =
      (k : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ k / 4 := by linarith
  rw [hsum_sq]
  have h4 : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  calc
    (2 : ℝ) ^ k / (k.factorial : ℝ) / 4 *
        ((-2) * ((k : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ k / 4) +
          (-(k : ℝ) ^ 2 + (k : ℝ)) * (2 : ℝ) ^ k)
        = ((2 : ℝ) ^ k * (2 : ℝ) ^ k) / (k.factorial : ℝ) / 4 *
            (-(3 / 2 : ℝ) * (k : ℝ) ^ 2 + (k : ℝ) / 2) := by ring
    _ = (4 : ℝ) ^ k / (k.factorial : ℝ) / 4 * (-(3 / 2 : ℝ) * (k : ℝ) ^ 2 + (k : ℝ) / 2) := by
      rw [h4]

lemma boundPoly_coeff_sub_one (c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (boundPoly c k).coeff (k - 1) =
      ((4 : ℝ) ^ k / (k.factorial : ℝ) / 4) * ((-c - 1 / 2) * (k : ℝ) ^ 2 + (k : ℝ) / 2) := by
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  have hsub := subLeadingCoeff_choosePoly h4 (-c * (k : ℝ)) k
  have hkne : k ≠ 0 := by omega
  simp only [boundPoly, subLeadingCoeff, hkne, ↓reduceIte] at hsub ⊢
  rw [hsub]
  ring

lemma eventually_eval_nonneg_of_coeff_pos {P : ℝ[X]} {d : ℕ}
    (hhi : ∀ j, d < j → P.coeff j = 0) (hpos : 0 < P.coeff d) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 ≤ P.eval (n : ℝ) := by
  have hne : P ≠ 0 := fun h => by simp [h] at hpos
  have hdeg_le : P.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr hhi
  have hle_deg : d ≤ P.natDegree := le_natDegree_of_ne_zero hpos.ne'
  have hdeg : P.natDegree = d := le_antisymm hdeg_le hle_deg
  have hlc : P.leadingCoeff = P.coeff d := by rw [leadingCoeff, hdeg]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, fun n _ => ?_⟩
    rw [eq_C_of_natDegree_eq_zero hdeg, eval_C]
    exact hpos.le
  · have hdeg_pos : 0 < P.degree := natDegree_pos_iff_degree_pos.mp (hdeg ▸ hd)
    have htend : Filter.Tendsto (fun x => P.eval x) Filter.atTop Filter.atTop :=
      P.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos (hlc ▸ hpos.le)
    have htendN : Filter.Tendsto (fun n : ℕ => P.eval (n : ℝ)) Filter.atTop Filter.atTop :=
      htend.comp tendsto_natCast_atTop_atTop
    exact Filter.eventually_atTop.mp (htendN.eventually (Filter.eventually_ge_atTop 0))

lemma coeff_nonneg_of_eventually_eval_nonneg {P : ℝ[X]} {d : ℕ}
    (hhi : ∀ j, d < j → P.coeff j = 0)
    (hevent : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 ≤ P.eval (n : ℝ)) :
    0 ≤ P.coeff d := by
  by_contra hlt
  have hneg : P.coeff d < 0 := lt_of_not_ge hlt
  have hne : P ≠ 0 := fun h => by simp [h] at hneg
  have hdeg_le : P.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr hhi
  have hle_deg : d ≤ P.natDegree := le_natDegree_of_ne_zero hneg.ne
  have hdeg : P.natDegree = d := le_antisymm hdeg_le hle_deg
  have hlc : P.leadingCoeff = P.coeff d := by rw [leadingCoeff, hdeg]
  obtain ⟨N, hN⟩ := hevent
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 := hN N le_rfl
    rw [eq_C_of_natDegree_eq_zero hdeg, eval_C] at h0
    linarith
  · have hdeg_pos : 0 < P.degree := natDegree_pos_iff_degree_pos.mp (hdeg ▸ hd)
    have htend : Filter.Tendsto (fun x => P.eval x) Filter.atTop Filter.atBot :=
      P.tendsto_atBot_of_leadingCoeff_nonpos hdeg_pos (hlc ▸ hneg.le)
    have htendN : Filter.Tendsto (fun n : ℕ => P.eval (n : ℝ)) Filter.atTop Filter.atBot :=
      htend.comp tendsto_natCast_atTop_atTop
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htendN.eventually (Filter.eventually_le_atBot (-1)))
    have h1 := hN (max N M) (le_max_left N M)
    have h2 := hM (max N M) (le_max_right N M)
    linarith

lemma firstSum_diff_hi (c : ℝ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (hj : k - 1 < j) :
    (firstSumPoly k - boundPoly c k).coeff j = 0 := by
  rw [coeff_sub]
  rcases Nat.eq_or_lt_of_le (show k ≤ j by omega) with rfl | hgt
  · rw [firstSumPoly_coeff_self, boundPoly_coeff_self, sub_self]
  · rw [firstSumPoly_coeff_gt k j hgt, boundPoly_coeff_gt c k j hgt, sub_self]

lemma secondSum_diff_hi (c : ℝ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (hj : k - 1 < j) :
    (secondSumPoly k - boundPoly c k).coeff j = 0 := by
  rw [coeff_sub]
  rcases Nat.eq_or_lt_of_le (show k ≤ j by omega) with rfl | hgt
  · rw [secondSumPoly_coeff_self, boundPoly_coeff_self, sub_self]
  · rw [secondSumPoly_coeff_gt k j hgt, boundPoly_coeff_gt c k j hgt, sub_self]

lemma firstSum_diff_coeff (c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (firstSumPoly k - boundPoly c k).coeff (k - 1) =
      ((4 : ℝ) ^ k / (k.factorial : ℝ) / 4) * (k : ℝ) ^ 2 *
        (c - (1 - 1 / (2 * (k : ℝ)))) := by
  rw [coeff_sub, firstSumPoly_coeff_sub_one hk, boundPoly_coeff_sub_one c hk]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

lemma secondSum_diff_coeff (c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (secondSumPoly k - boundPoly c k).coeff (k - 1) =
      ((4 : ℝ) ^ k / (k.factorial : ℝ) / 4) * (k : ℝ) ^ 2 * (c - 1) := by
  rw [coeff_sub, secondSumPoly_coeff_sub_one hk, boundPoly_coeff_sub_one c hk]
  ring

lemma prefactor_pos (k : ℕ) (hk : 1 ≤ k) :
    0 < ((4 : ℝ) ^ k / (k.factorial : ℝ) / 4) * (k : ℝ) ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  positivity

end OMA.P_mo_304151_c2

theorem OMA.solution : type_of% @OMA.S_mo_304151_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk ε hε
    let a : ℝ := 1 - 1 / (2 * (k : ℝ))
    have hpre := OMA.P_mo_304151_c2.prefactor_pos k hk
    have hposL : 0 < (OMA.P_mo_304151_c2.firstSumPoly k - OMA.P_mo_304151_c2.boundPoly (a + ε) k).coeff (k - 1) := by
      rw [OMA.P_mo_304151_c2.firstSum_diff_coeff (a + ε) hk]
      have hd : (a + ε) - (1 - 1 / (2 * (k : ℝ))) = ε := by dsimp [a]; ring
      rw [hd]
      exact mul_pos hpre hε
    have hhiL := OMA.P_mo_304151_c2.firstSum_diff_hi (a + ε) hk
    obtain ⟨NL, hNL⟩ := OMA.P_mo_304151_c2.eventually_eval_nonneg_of_coeff_pos hhiL hposL
    have hhiU : ∀ j, k - 1 < j →
        (OMA.P_mo_304151_c2.boundPoly (a - ε) k - OMA.P_mo_304151_c2.firstSumPoly k).coeff j = 0 := by
      intro j hj
      rw [← neg_sub, Polynomial.coeff_neg, OMA.P_mo_304151_c2.firstSum_diff_hi (a - ε) hk j hj, neg_zero]
    have hposU : 0 < (OMA.P_mo_304151_c2.boundPoly (a - ε) k - OMA.P_mo_304151_c2.firstSumPoly k).coeff (k - 1) := by
      rw [← neg_sub, Polynomial.coeff_neg, OMA.P_mo_304151_c2.firstSum_diff_coeff (a - ε) hk]
      have hd : -(((4 : ℝ) ^ k / (k.factorial : ℝ) / 4) * (k : ℝ) ^ 2 *
          ((a - ε) - (1 - 1 / (2 * (k : ℝ))))) =
          ((4 : ℝ) ^ k / (k.factorial : ℝ) / 4) * (k : ℝ) ^ 2 * ε := by dsimp [a]; ring
      rw [hd]
      exact mul_pos hpre hε
    obtain ⟨NU, hNU⟩ := OMA.P_mo_304151_c2.eventually_eval_nonneg_of_coeff_pos hhiU hposU
    refine ⟨max NL NU, fun n hn => ⟨?_, ?_⟩⟩
    · have h0 := hNL n (le_trans (le_max_left NL NU) hn)
      rw [Polynomial.eval_sub, OMA.P_mo_304151_c2.firstSumPoly_eval,
        OMA.P_mo_304151_c2.boundPoly_eval] at h0
      linarith
    · have h0 := hNU n (le_trans (le_max_right NL NU) hn)
      rw [Polynomial.eval_sub, OMA.P_mo_304151_c2.boundPoly_eval,
        OMA.P_mo_304151_c2.firstSumPoly_eval] at h0
      linarith
  · intro k hk ε hε
    have hpre := OMA.P_mo_304151_c2.prefactor_pos k hk
    have hposL : 0 < (OMA.P_mo_304151_c2.secondSumPoly k - OMA.P_mo_304151_c2.boundPoly (1 + ε) k).coeff (k - 1) := by
      rw [OMA.P_mo_304151_c2.secondSum_diff_coeff (1 + ε) hk]
      have hd : (1 + ε) - 1 = ε := by ring
      rw [hd]
      exact mul_pos hpre hε
    have hhiL := OMA.P_mo_304151_c2.secondSum_diff_hi (1 + ε) hk
    obtain ⟨NL, hNL⟩ := OMA.P_mo_304151_c2.eventually_eval_nonneg_of_coeff_pos hhiL hposL
    have hhiU : ∀ j, k - 1 < j →
        (OMA.P_mo_304151_c2.boundPoly (1 - ε) k - OMA.P_mo_304151_c2.secondSumPoly k).coeff j = 0 := by
      intro j hj
      rw [← neg_sub, Polynomial.coeff_neg, OMA.P_mo_304151_c2.secondSum_diff_hi (1 - ε) hk j hj, neg_zero]
    have hposU : 0 < (OMA.P_mo_304151_c2.boundPoly (1 - ε) k - OMA.P_mo_304151_c2.secondSumPoly k).coeff (k - 1) := by
      rw [← neg_sub, Polynomial.coeff_neg, OMA.P_mo_304151_c2.secondSum_diff_coeff (1 - ε) hk]
      have hd : -(((4 : ℝ) ^ k / (k.factorial : ℝ) / 4) * (k : ℝ) ^ 2 * ((1 - ε) - 1)) =
          ((4 : ℝ) ^ k / (k.factorial : ℝ) / 4) * (k : ℝ) ^ 2 * ε := by ring
      rw [hd]
      exact mul_pos hpre hε
    obtain ⟨NU, hNU⟩ := OMA.P_mo_304151_c2.eventually_eval_nonneg_of_coeff_pos hhiU hposU
    refine ⟨max NL NU, fun n hn => ⟨?_, ?_⟩⟩
    · have h0 := hNL n (le_trans (le_max_left NL NU) hn)
      rw [Polynomial.eval_sub, OMA.P_mo_304151_c2.secondSumPoly_eval,
        OMA.P_mo_304151_c2.boundPoly_eval] at h0
      linarith
    · have h0 := hNU n (le_trans (le_max_right NL NU) hn)
      rw [Polynomial.eval_sub, OMA.P_mo_304151_c2.boundPoly_eval,
        OMA.P_mo_304151_c2.secondSumPoly_eval] at h0
      linarith
  · rintro ⟨α, hα⟩
    have extract : ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
        (1 - 1 / (2 * (k : ℝ))) - ε ≤ α ∧ α ≤ (1 - 1 / (2 * (k : ℝ))) + ε := by
      intro k hk ε hε
      have hpre := OMA.P_mo_304151_c2.prefactor_pos k hk
      obtain ⟨N, hN⟩ := hα k hk ε hε
      have hevL : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          0 ≤ (OMA.P_mo_304151_c2.firstSumPoly k - OMA.P_mo_304151_c2.boundPoly (α + ε) k).eval (n : ℝ) := by
        refine ⟨N, fun n hn => ?_⟩
        rw [Polynomial.eval_sub, OMA.P_mo_304151_c2.firstSumPoly_eval,
          OMA.P_mo_304151_c2.boundPoly_eval]
        exact sub_nonneg.mpr (hN n hn).1
      have hcL := OMA.P_mo_304151_c2.coeff_nonneg_of_eventually_eval_nonneg
        (OMA.P_mo_304151_c2.firstSum_diff_hi (α + ε) hk) hevL
      rw [OMA.P_mo_304151_c2.firstSum_diff_coeff (α + ε) hk] at hcL
      have hevU : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          0 ≤ (OMA.P_mo_304151_c2.boundPoly (α - ε) k - OMA.P_mo_304151_c2.firstSumPoly k).eval (n : ℝ) := by
        refine ⟨N, fun n hn => ?_⟩
        rw [Polynomial.eval_sub, OMA.P_mo_304151_c2.boundPoly_eval,
          OMA.P_mo_304151_c2.firstSumPoly_eval]
        exact sub_nonneg.mpr (hN n hn).2
      have hhiU : ∀ j, k - 1 < j →
          (OMA.P_mo_304151_c2.boundPoly (α - ε) k - OMA.P_mo_304151_c2.firstSumPoly k).coeff j = 0 := by
        intro j hj
        rw [← neg_sub, Polynomial.coeff_neg, OMA.P_mo_304151_c2.firstSum_diff_hi (α - ε) hk j hj, neg_zero]
      have hcU := OMA.P_mo_304151_c2.coeff_nonneg_of_eventually_eval_nonneg hhiU hevU
      rw [← neg_sub, Polynomial.coeff_neg, OMA.P_mo_304151_c2.firstSum_diff_coeff (α - ε) hk] at hcU
      have h1 : 0 ≤ (α + ε) - (1 - 1 / (2 * (k : ℝ))) := nonneg_of_mul_nonneg_right hcL hpre
      have h2 : 0 ≤ -((α - ε) - (1 - 1 / (2 * (k : ℝ)))) := by
        have h2' : 0 ≤ ((4 : ℝ) ^ k / (k.factorial : ℝ) / 4) * (k : ℝ) ^ 2 *
            (-((α - ε) - (1 - 1 / (2 * (k : ℝ))))) := by
          linarith
        exact nonneg_of_mul_nonneg_right h2' hpre
      exact ⟨by linarith, by linarith⟩
    have h1 := extract 1 (by norm_num) (1 / 16) (by norm_num)
    have h2 := extract 2 (by norm_num) (1 / 16) (by norm_num)
    norm_num at h1 h2
    linarith
