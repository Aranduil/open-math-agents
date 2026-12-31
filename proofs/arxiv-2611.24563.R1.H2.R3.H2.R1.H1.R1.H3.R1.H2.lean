import OMAReductions.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @Qwert-ly
-- The moment and mixed convolution lemmas follow #418093.
-- The nonnegative difference of consecutive powers comes from #418696.

namespace PhiCorrection

open Finset

private def cv (f g : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ range (n + 1), f i * g (n - i)

private lemma cv_succ (f g : ℕ → ℚ) (n : ℕ) :
    cv f g (n+1) = cv f (fun j => g (j+1)) n + f (n+1) * g 0 := by
  unfold cv
  rw [sum_range_succ, Nat.sub_self]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show n + 1 - i = n - i + 1 by omega]

private def L (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)
private def w (n : ℕ) : ℚ := 1 / (((n : ℚ) + 1) * (n + 2))
private def a (φ : ℕ → ℚ) (n : ℕ) : ℚ :=
  if n = 0 then 1 else n * φ n

private def RecOK (φ : ℕ → ℚ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) -
      ∑ j ∈ Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ)

private lemma cv_one {φ : ℕ → ℚ} (h : RecOK φ) (n : ℕ) :
    cv (a φ) L n = 1 := by
  by_cases hn : n = 0
  · simp [hn, cv, a, L]
  have hp : 1 ≤ n := by omega
  unfold cv
  rw [sum_range_succ, ← sum_range_add_sum_Ico _ hp, sum_range_one, Nat.sub_self]
  have hs : (∑ j ∈ Ico 1 n, a φ j * L (n-j)) =
      ∑ j ∈ Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ) := by
    apply sum_congr rfl
    intro j hj
    rw [mem_Ico] at hj
    simp [a, show j ≠ 0 by omega, L, div_eq_mul_inv]
  rw [hs]
  simp only [a, ↓reduceIte, if_neg hn, Nat.sub_zero, L, Nat.cast_zero, zero_add,
    div_one, mul_one, one_mul, h n hp]
  have he : 1 / ((n : ℚ) + 1) + (n : ℚ) / ((n : ℚ) + 1) = 1 := by
    rw [← add_div, add_comm, div_self (by positivity)]
  linarith

private lemma renewal {φ : ℕ → ℚ} (h : RecOK φ) (n : ℕ) :
    a φ (n+1) = cv (a φ) w n := by
  have he := cv_one h (n+1)
  rw [cv_succ, show L 0 = 1 by norm_num [L], mul_one] at he
  have hw : cv (a φ) w n = cv (a φ) L n - cv (a φ) (fun j => L (j+1)) n := by
    unfold cv
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [← mul_sub]
    congr 1
    unfold w L
    push_cast
    rw [show ((n-j : ℕ) : ℚ) + 1 + 1 = ((n-j : ℕ) : ℚ) + 2 by ring]
    field_simp
    ring
  rw [hw, cv_one h n]
  linarith

private lemma wpos (n : ℕ) : 0 < w n := by unfold w; positivity

private lemma wstep (i n : ℕ) (hi : i ≤ n) :
    w (i+1) ≤ w (n+1) / w n * w i := by
  have he (j : ℕ) : w (j+1) / w j = ((j : ℚ)+1) / (j+3) := by
    unfold w
    push_cast
    field_simp
    ring
  rw [← div_le_iff₀ (wpos i), he, he, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (i : ℚ) ≤ n := by exact_mod_cast hi
  linarith

private lemma apos {φ : ℕ → ℚ} (h : RecOK φ) (n : ℕ) : 0 < a φ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [a]
    | succ n =>
      rw [renewal h]
      apply sum_pos
      · intro i hi
        exact mul_pos (ih i (mem_range.mp hi)) (wpos _)
      · exact nonempty_range_iff.mpr (by omega)

-- Compare two convolutions by subtracting a multiple of the preceding degree.
private lemma compare_cv (f g b : ℕ → ℚ) (n : ℕ) (X Y C : ℚ)
    (hend : (g (n+1) * X - f (n+1) * Y) * b 0 = 0)
    (hs : ∀ i ≤ n, 0 ≤ (g i * X - f i * Y) * (b (n-i+1) - C * b (n-i))) :
    C * (cv g b n * X - cv f b n * Y) ≤ cv g b (n+1) * X - cv f b (n+1) * Y := by
  rw [cv_succ, cv_succ]
  have hh : C * (cv g b n * X - cv f b n * Y) ≤
      cv g (fun j => b (j+1)) n * X - cv f (fun j => b (j+1)) n * Y := by
    unfold cv
    simp only [sum_mul, ← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro i hi
    linarith only [hs i (Nat.le_of_lt_succ (mem_range.mp hi))]
  linarith only [hh, hend]

private def prev (u : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | i+1 => u i

private lemma prev_cv (u b : ℕ → ℚ) (n : ℕ) :
    cv (prev u) b (n+1) = cv u b n := by
  unfold cv
  rw [sum_range_succ']
  simp [prev]

private lemma aratio {φ : ℕ → ℚ} (h : RecOK φ) (n : ℕ) :
    ∀ i ≤ n, a φ (i+1) / a φ i ≤ a φ (n+1) / a φ n := by
  induction n with
  | zero =>
    intro i hi
    simp [show i = 0 by omega]
  | succ n ih =>
    have step : a φ (n+1) / a φ n ≤ a φ (n+2) / a φ (n+1) := by
      rw [div_le_div_iff₀ (apos h _) (apos h _)]
      have hc := compare_cv (prev (a φ)) (a φ) w n (a φ n) (a φ (n+1)) (w (n+1) / w n)
        (by simp [prev, mul_comm]) (by
          intro i hi
          cases i with
          | zero =>
            rw [Nat.sub_zero, div_mul_cancel₀ _ (wpos n).ne', sub_self, mul_zero]
          | succ i =>
            apply mul_nonneg_of_nonpos_of_nonpos
            · exact sub_nonpos.mpr (by
                rw [prev, mul_comm (a φ i)]
                exact (div_le_div_iff₀ (apos h _) (apos h _)).mp (ih i (by omega)))
            · exact sub_nonpos.mpr (wstep _ _ (Nat.sub_le _ _)))
      rw [prev_cv, ← renewal h (n+1), ← renewal h n] at hc
      have hz : 0 ≤ a φ (n+1) * a φ n - cv (prev (a φ)) w n * a φ (n+1) := by
        cases n with
        | zero => simpa [cv, prev] using (mul_pos (apos h 1) (apos h 0)).le
        | succ n =>
          rw [prev_cv, ← renewal h]
          exact sub_nonneg.mpr (le_of_eq (mul_comm _ _))
      exact sub_nonneg.mp ((mul_nonneg (div_nonneg (wpos _).le (wpos _).le) hz).trans hc)
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with he | hl
    · rw [he]
    · exact (ih i (by omega)).trans step

private def P (φ : ℕ → ℚ) : ℕ → ℕ → ℚ :=
  Nat.rec (fun n => if n = 0 then 1 else 0) (fun _ f => cv f φ)

private lemma ps (φ : ℕ → ℚ) (r : ℕ) : P φ (r+1) = cv (P φ r) φ := rfl

private lemma pone (φ : ℕ → ℚ) : P φ 1 = φ := by
  funext n
  rw [ps]
  change (∑ i ∈ range (n+1), (if i = 0 then (1 : ℚ) else 0) * φ (n-i)) = _
  simp

private def D (f : ℕ → ℚ) (n : ℕ) : ℚ := n * f n

private lemma series_cv (f g : ℕ → ℚ) :
    PowerSeries.mk (cv f g) = PowerSeries.mk f * PowerSeries.mk g := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j) n).symm

private lemma swap_cv (f g b : ℕ → ℚ) : cv (cv f g) b = cv (cv f b) g := by
  have e : PowerSeries.mk (cv (cv f g) b) = PowerSeries.mk (cv (cv f b) g) := by
    simp only [series_cv]
    ring
  funext n
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) e

private lemma leibniz (f g : ℕ → ℚ) (n : ℕ) :
    D (cv f g) n = cv (D f) g n + cv f (D g) n := by
  unfold D cv
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

private lemma weighted (φ : ℕ → ℚ) (r n : ℕ) :
    D (P φ (r+1)) n = ((r : ℚ)+1) * cv (P φ r) (D φ) n := by
  induction r generalizing n with
  | zero =>
    rw [ps, leibniz]
    have hz : D (P φ 0) = fun _ => 0 := by
      funext i
      change (i : ℚ) * (if i = 0 then 1 else 0) = 0
      split <;> simp_all
    rw [hz]
    simp [cv]
  | succ r ih =>
    rw [ps φ (r+1), leibniz]
    have he : cv (D (P φ (r+1))) φ n = ((r : ℚ)+1) * cv (P φ (r+1)) (D φ) n := by
      conv_rhs => rw [ps φ r, swap_cv]
      change (∑ i ∈ range (n+1), D (P φ (r+1)) i * φ (n-i)) =
        _ * ∑ i ∈ range (n+1), cv (P φ r) (D φ) i * φ (n-i)
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [ih, mul_assoc]
    rw [he, Nat.cast_succ]
    ring

private lemma unique_cv {f g : ℕ → ℚ} (h : ∀ n, cv f L n = cv g L n) : f = g := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := h n
    unfold cv at he
    rw [sum_range_succ, sum_range_succ, Nat.sub_self, show L 0 = 1 by norm_num [L],
      mul_one, mul_one] at he
    have hs : ∑ i ∈ range n, f i * L (n-i) = ∑ i ∈ range n, g i * L (n-i) := by
      exact sum_congr rfl fun i hi => by rw [ih i (mem_range.mp hi)]
    rw [hs] at he
    exact add_left_cancel he

-- Rational moments of the normalized rising factorial.
private def M : ℕ → ℕ → ℚ
  | 0, k => L k
  | n+1, k => (M n (k+1) + n * M n k) / (n+1)

private def U (n : ℕ) := M n 0
private def b (n : ℕ) := U n - U (n+1)

private lemma mstep (n k : ℕ) :
    ((n : ℚ)+1) * M (n+1) k = M n (k+1) + n * M n k := by
  rw [M, mul_div_cancel₀ _ (by positivity)]

private def F (n k : ℕ) := cv (fun i => M i k) L n

private lemma fstep (n k : ℕ) :
    ((n : ℚ)+2) * F (n+1) k =
      ((n : ℚ)+1) * F n k + F n (k+1) + M (n+1) k := by
  have he : ((n : ℚ)+2) * F (n+1) k =
      ∑ i ∈ range (n+2), ((i : ℚ) * M i k * L (n+1-i) + M i k) := by
    unfold F cv
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have ht : i ≤ n+1 := Nat.le_of_lt_succ (mem_range.mp hi)
    have hl : (((n+1-i : ℕ) : ℚ)+1) * L (n+1-i) = 1 := by
      unfold L
      field_simp
    rw [Nat.cast_sub ht, Nat.cast_succ] at hl
    linarith only [congrArg (M i k * ·) hl]
  rw [he, sum_add_distrib, sum_range_succ', sum_range_succ (fun i => M i k)]
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub, Nat.cast_succ, mstep]
  unfold F cv
  rw [← add_assoc, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hl : (((n-i : ℕ) : ℚ)+1) * L (n-i) = 1 := by
    unfold L
    field_simp
  rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))] at hl
  linarith only [congrArg (M i k * ·) hl]

private lemma fmoment (n k : ℕ) :
    F n (k+1) = 1 - ((k : ℚ)+1) * M (n+1) k := by
  induction n generalizing k with
  | zero => simp [F, cv, M, L]; field_simp; ring
  | succ n ih =>
    apply mul_left_cancel₀ (show (n : ℚ)+2 ≠ 0 by positivity)
    rw [fstep, ih, ih (k+1), Nat.cast_succ]
    have he := mstep (n+1) k
    rw [Nat.cast_succ] at he
    linarith only [congrArg (fun x : ℚ => ((k : ℚ)+1) * x) he]

private lemma ucv (n : ℕ) : cv U L n = 1 := by
  change F n 0 = 1
  induction n with
  | zero => norm_num [F, cv, M, L]
  | succ n ih =>
    apply mul_left_cancel₀ (show (n : ℚ)+2 ≠ 0 by positivity)
    rw [fstep, ih, fmoment n 0]
    push_cast
    ring

private lemma aeq {φ : ℕ → ℚ} (h : RecOK φ) : a φ = U :=
  unique_cv fun n => (cv_one h n).trans (ucv n).symm

private lemma mdec (n k : ℕ) : M n (k+1) ≤ M n k := by
  induction n generalizing k with
  | zero =>
    simp only [M, L, Nat.cast_succ]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  | succ n ih =>
    simp only [M]
    exact div_le_div_of_nonneg_right
      (add_le_add (ih _) (mul_le_mul_of_nonneg_left (ih _) (by positivity))) (by positivity)

private lemma mhalf (n k : ℕ) (hk : 1 ≤ n + k) :
    M n k - M n (k+1) ≤ 2 * (M n (k+1) - M n (k+2)) := by
  induction n generalizing k with
  | zero =>
    simp only [M, L, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    field_simp
    have : (1 : ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith
  | succ n ih =>
    apply le_of_mul_le_mul_left _ (show (0 : ℚ) < n+1 by positivity)
    rw [mul_sub, mul_left_comm _ 2, mul_sub, mstep, mstep, mstep]
    have h1 := ih (k+1) (by omega)
    cases n with
    | zero => norm_num at *; linarith
    | succ n =>
      have h2 := mul_le_mul_of_nonneg_left (ih k (by omega))
        (Nat.cast_nonneg (α := ℚ) (n+1))
      linarith only [h1, h2]

private lemma bpos (n : ℕ) : 0 ≤ b n := by
  unfold b U
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < n+1 by positivity)
  rw [mul_sub, mstep]
  linarith [mdec n 0]

private lemma bstep (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℚ)+1/2) * b n ≤ (n+2) * b (n+1) := by
  unfold b U
  have h0 := mstep n 0
  have h1 := mstep n 1
  have h2 := mstep (n+1) 0
  rw [Nat.cast_succ] at h2
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < n+1 by positivity)
  linarith only [mhalf n 0 (by omega), h0, h1, h2, congrArg ((n : ℚ) * ·) h0,
    congrArg ((n : ℚ) * ·) h2]

private lemma u_square (n : ℕ) :
    cv U U n = (∑ i ∈ range (n+1), U i) - (n : ℚ) * U n := by
  let t : ℕ → ℚ := fun _ => 1
  have hu : cv U L = t := funext ucv
  have he : (fun j => D U j + cv U U j) = cv U t := by
    apply unique_cv
    intro j
    have ha : cv (fun i => D U i + cv U U i) L j =
        cv (D U) L j + cv (cv U U) L j := by
      simp only [cv, add_mul, sum_add_distrib]
    rw [ha, swap_cv U U L, swap_cv U t L, hu]
    have hd := leibniz U L j
    rw [hu] at hd
    have hdl : cv U (D L) j = cv U t j - cv U L j := by
      unfold cv
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [← mul_sub]
      congr 1
      unfold D L t
      field_simp
      ring
    have hcomm : cv t U j = cv U t j := by
      simpa only [cv, t, one_mul, mul_one, Nat.add_sub_cancel] using
        sum_range_reflect U (j+1)
    have htt : cv t t j = (j : ℚ)+1 := by simp [cv, t]
    rw [hdl, hu, show D t j = (j : ℚ) by simp [D, t]] at hd
    rw [hcomm, htt]
    change (j : ℚ) = cv (D U) L j + (cv U t j - 1) at hd
    linarith
  have hs := congrFun he n
  change D U n + cv U U n = cv U t n at hs
  rw [show cv U t n = ∑ i ∈ range (n+1), U i by simp [cv, t], D] at hs
  linarith

private lemma du {φ : ℕ → ℚ} (h : RecOK φ) (n : ℕ) (hn : n ≠ 0) :
    D φ n = U n := by
  rw [← aeq h, a, if_neg hn]
  rfl

private lemma du_cv {φ : ℕ → ℚ} (h : RecOK φ) (f : ℕ → ℚ) (n : ℕ) :
    cv (D φ) f n = cv U f n - f n := by
  unfold cv
  rw [sum_range_succ', sum_range_succ' (fun i => U i * f (n-i))]
  simp only [du h _ (Nat.succ_ne_zero _), Nat.sub_zero, show D φ 0 = 0 by simp [D],
    show U 0 = 1 by norm_num [U, M, L], zero_mul, one_mul, add_zero, add_sub_cancel_right]

private lemma db_cv {φ : ℕ → ℚ} (h : RecOK φ) (n : ℕ) :
    cv (D φ) b n = U (n+1) - ((n : ℚ)+1) * b n := by
  have hs := cv_succ U U n
  rw [u_square, sum_range_succ, Nat.cast_succ, show U 0 = 1 by norm_num [U, M, L]] at hs
  have hb : cv U b n = cv U U n - cv U (fun j => U (j+1)) n := by
    simp only [cv, b, mul_sub, sum_sub_distrib]
  rw [du_cv h, hb, u_square, b]
  linarith

private lemma udec : Antitone U := by
  exact antitone_nat_of_succ_le fun n => sub_nonneg.mp (bpos n)

private lemma jmono (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℚ)+1)^2 * b n ≤ (n+2)^2 * b (n+1) := by
  have ha := mul_le_mul_of_nonneg_left (bstep n hn) (show (0 : ℚ) ≤ n+2 by positivity)
  linarith only [ha, mul_nonneg (Nat.cast_nonneg (α := ℚ) n) (bpos n)]

private lemma jbound (n j : ℕ) (hn : 5 ≤ n) (hj : j ≤ n) :
    ((j : ℚ)+1)^2 * b j ≤ (n+1)^2 * b n := by
  have hh (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ((i : ℚ)+1)^2 * b i ≤ (n+1)^2 * b n := by
    clear hn hj
    induction n, hin using Nat.le_induction with
    | base => exact le_rfl
    | succ n hle ih =>
      rw [Nat.cast_succ, show (n : ℚ)+1+1 = n+2 by ring]
      exact ih.trans (jmono n (by omega))
  by_cases hz : j = 0
  · subst j
    apply le_trans _ (hh 5 (by decide) hn)
    norm_num [b, U, M, L]
  · exact hh j (by omega) hj

private lemma bsum (n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ range n, ((j : ℚ)+1) * b j) ≤ 2 * (n : ℚ) * (n+1) * b n + 1/6 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [b, U, M, L]
  | succ n hn ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have he := mul_le_mul_of_nonneg_left (bstep n hn) (show (0 : ℚ) ≤ n+1 by positivity)
    linarith only [ih, he]

private lemma ub_sum (n : ℕ) (hn : 5 ≤ n) :
    (∑ j ∈ range n, U (n-j) * (((j : ℚ)+1) * b j)) ≤ ((n : ℚ)+1)^2 * b n := by
  have hs : (∑ j ∈ range n, U (n-j) * (((j : ℚ)+1) * b j)) ≤
      (∑ j ∈ range n, (1/2 * (((j : ℚ)+1) * b j) - (if j = 0 then 1/12 else 0))) := by
    apply sum_le_sum
    intro j hj
    rw [mem_range] at hj
    by_cases hz : j = 0
    · subst j
      rw [Nat.sub_zero, if_pos rfl, show b 0 = 1/2 by norm_num [b, U, M, L], Nat.cast_zero]
      have he : U n ≤ 1/3 := (udec hn).trans (by norm_num [U, M, L])
      linarith
    · rw [if_neg hz, sub_zero]
      exact mul_le_mul_of_nonneg_right ((udec (show 1 ≤ n-j by omega)).trans
        (by norm_num [U, M, L])) (mul_nonneg (by positivity) (bpos _))
  rw [sum_sub_distrib, ← mul_sum, sum_ite_eq', if_pos (mem_range.mpr (by omega))] at hs
  linarith only [hs, bsum n (by omega), mul_nonneg (show (0 : ℚ) ≤ n+1 by positivity) (bpos n)]

private lemma rev_cv (f g : ℕ → ℚ) (n : ℕ) (hf : f 0 = 0) :
    cv f g n = ∑ j ∈ range n, f (n-j) * g j := by
  unfold cv
  rw [← sum_range_reflect _ (n+1), sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, hf, zero_mul, add_zero]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show n - (n-i) = i by omega]

private lemma upos {φ : ℕ → ℚ} (h : RecOK φ) (n : ℕ) : 0 < U n := by
  rw [← aeq h]
  exact apos h n

private lemma phipos {φ : ℕ → ℚ} (h : RecOK φ) (n : ℕ) (hn : 0 < n) :
    0 < φ n := by
  have hc : 0 < D φ n := (du h n hn.ne').symm ▸ upos h n
  exact pos_of_mul_pos_right hc (Nat.cast_nonneg _)

private lemma term_bound {φ : ℕ → ℚ} (h : RecOK φ) (n j : ℕ) (hn : 5 ≤ n) (hj : j < n) :
    ((n : ℚ)+1)^2 * U n * (φ (n-j) * b j) ≤
    ((n : ℚ)+1) * U n * (D φ (n-j) * b j) +
      ((n : ℚ)+1)^2 * b n * (φ (n-j) * U j) +
      U n * (U (n-j) * (((j : ℚ)+1) * b j)) := by
  have h1 := mul_le_mul_of_nonneg_right (jbound n j hn hj.le) (upos h n).le
  have h2 := mul_le_mul_of_nonneg_left (udec hj.le)
    (mul_nonneg (sq_nonneg ((n : ℚ)+1)) (bpos n))
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (phipos h (n-j) (by omega)).le
  rw [← du h (n-j) (by omega), D, Nat.cast_sub hj.le]
  linarith only [h3]

private lemma base_bound {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (n : ℕ) (hn : 5 ≤ n) :
    ((n : ℚ)+1) * U n * cv φ b n ≤ U n * U (n+1) +
      ((n : ℚ)+1) * b n * cv φ U n := by
  have he : ((n : ℚ)+1)^2 * U n * cv φ b n ≤
      ((n : ℚ)+1) * U n * cv (D φ) b n +
      ((n : ℚ)+1)^2 * b n * cv φ U n +
      U n * (∑ j ∈ range n, U (n-j) * (((j : ℚ)+1) * b j)) := by
    rw [rev_cv φ b n hz, rev_cv φ U n hz, rev_cv (D φ) b n (by simp [D])]
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j hj => term_bound h n j hn (mem_range.mp hj)
  rw [db_cv h] at he
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < n+1 by positivity)
  linarith only [he, mul_le_mul_of_nonneg_left (ub_sum n hn) (upos h n).le]

private lemma base_large {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (n : ℕ) (hn : 5 ≤ n) :
    U (n+1) * cv φ (D φ) n ≤ U n * cv φ (D φ) (n+1) := by
  have hB : U (n+1) * cv φ U n ≤ U n * cv φ U (n+1) := by
    have he : cv φ U (n+1) = cv φ U n - cv φ b n + φ (n+1) := by
      rw [cv_succ, show U 0 = 1 by norm_num [U, M, L], mul_one]
      simp only [cv, b, mul_sub, sum_sub_distrib, sub_sub_cancel]
    have hu := du h (n+1) (by omega)
    rw [D, Nat.cast_succ] at hu
    have hb := base_bound h hz n hn
    rw [show b n = U n - U (n+1) from rfl] at hb
    rw [he]
    apply le_of_mul_le_mul_left _ (show (0 : ℚ) < n+1 by positivity)
    linarith only [hb, congrArg (U n * ·) hu]
  have hd (i : ℕ) : cv φ (D φ) i = cv φ U i - φ i := by
    unfold cv
    rw [sum_range_succ, sum_range_succ (fun j => φ j * U (i-j)), Nat.sub_self,
      show D φ 0 = 0 by simp [D], show U 0 = 1 by norm_num [U, M, L],
      mul_zero, add_zero, mul_one, add_sub_cancel_right]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [du h _ (by omega)]
  rw [hd, hd]
  have hφ : U n * φ (n+1) ≤ U (n+1) * φ n := by
    rw [← du h n (by omega), ← du h (n+1) (by omega), D, D, Nat.cast_succ]
    linarith only [mul_pos (phipos h n (by omega)) (phipos h (n+1) (by omega))]
  linarith only [hB, hφ]

private lemma base_all {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (n : ℕ) (hn : 1 ≤ n) :
    U (n+1) * cv φ (D φ) n ≤ U n * cv φ (D φ) (n+1) := by
  by_cases hm : 5 ≤ n
  · exact base_large h hz n hm
  have h1 := du h 1 (by decide)
  have h2 := du h 2 (by decide)
  have h3 := du h 3 (by decide)
  have h4 := du h 4 (by decide)
  norm_num [D, U, M, L] at h1 h2 h3 h4
  have h2' : φ 2 = 5/24 := by linarith
  have h3' : φ 3 = 1/8 := by linarith
  have h4' : φ 4 = 251/2880 := by linarith
  interval_cases n <;> norm_num [cv, sum_range_succ, D, hz, h1, h2', h3', h4', U, M, L]

private lemma pnonneg {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (r n : ℕ) : 0 ≤ P φ r n := by
  induction r generalizing n with
  | zero =>
    change (0 : ℚ) ≤ if n = 0 then 1 else 0
    split <;> norm_num
  | succ r ih =>
    rw [ps]
    apply sum_nonneg
    intro i _
    apply mul_nonneg (ih _)
    by_cases he : n-i = 0
    · rw [he, hz]
    · exact (phipos h _ (by omega)).le

private lemma pzero {φ : ℕ → ℚ} (hz : φ 0 = 0) (r n : ℕ) (hn : n < r) :
    P φ r n = 0 := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    rw [ps]
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    by_cases he : i < r
    · rw [ih i he, zero_mul]
    · rw [show n-i = 0 by omega, hz, mul_zero]

private lemma ppos {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (r n : ℕ) (hr : 1 ≤ r) (hn : r ≤ n) : 0 < P φ r n := by
  induction r, hr using Nat.le_induction generalizing n with
  | base => rw [pone]; exact phipos h n hn
  | succ r hr ih =>
    rw [ps]
    apply sum_pos'
    · intro i _
      apply mul_nonneg (pnonneg h hz _ _)
      by_cases he : n-i = 0
      · rw [he, hz]
      · exact (phipos h _ (by omega)).le
    · exact ⟨r, mem_range.mpr (by omega), mul_pos (ih r le_rfl) (phipos h _ (by omega))⟩

private def Rel (f g : ℕ → ℚ) : Prop :=
  ∀ n i : ℕ, i ≤ n → g i * f n ≤ f i * g n

private lemma extend_rel {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (r : ℕ) (hr : 1 ≤ r)
    (hs : ∀ n, r ≤ n → D (P φ (r+1)) n * D (P φ r) (n+1) ≤
      D (P φ r) n * D (P φ (r+1)) (n+1)) :
    Rel (P φ r) (P φ (r+1)) := by
  intro n i hi
  by_cases hi' : i < r
  · rw [pzero hz r i hi', pzero hz (r+1) i (by omega), zero_mul, zero_mul]
  induction n, hi using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ n hn ih =>
    have he : P φ (r+1) n * P φ r (n+1) ≤ P φ r n * P φ (r+1) (n+1) := by
      have hc := hs n (by omega)
      unfold D at hc
      apply le_of_mul_le_mul_left _ (show (0 : ℚ) < n * ((n+1 : ℕ) : ℚ) by
        have : 0 < n := by omega
        positivity)
      linarith only [hc]
    apply le_of_mul_le_mul_left _ (ppos h hz r n hr (by omega))
    linarith only [mul_le_mul_of_nonneg_right ih (pnonneg h hz r (n+1)),
      mul_le_mul_of_nonneg_left he (pnonneg h hz r i)]

private def Lower (g : ℕ → ℚ) : Prop :=
  ∀ n, 1 ≤ n → U (n+1) * D g n ≤ U n * D g (n+1)

private lemma start {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) :
    Rel (P φ 1) (P φ 2) ∧ Lower (P φ 2) := by
  have hl : Lower (P φ 2) := by
    intro n hn
    rw [weighted φ 1, weighted φ 1, pone, Nat.cast_one]
    linarith only [base_all h hz n hn]
  refine ⟨extend_rel h hz 1 le_rfl ?_, hl⟩
  intro n hn
  rw [pone, du h n (by omega), du h (n+1) (by omega), mul_comm _ (U (n+1))]
  exact hl n hn

private lemma lift_cv (f g d : ℕ → ℚ) (hr : Rel f g) (hd : d 0 = 0)
    (n : ℕ) (hf : 0 < f n) (C : ℚ)
    (hb : ∀ j, 1 ≤ j → j ≤ n → d (j+1) ≤ C * d j)
    (he : cv f d (n+1) = C * cv f d n) :
    C * cv g d n ≤ cv g d (n+1) := by
  have hc := compare_cv f g d n (f n) (g n) C (by rw [hd, mul_zero]) (by
    intro i hi
    rcases hi.eq_or_lt with hi | hi
    · subst i
      rw [mul_comm (g n), sub_self, zero_mul]
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hr n i hi.le))
        (sub_nonpos.mpr (hb _ (by omega) (by omega))))
  rw [he] at hc
  apply le_of_mul_le_mul_right _ hf
  linarith only [hc]

-- A common multiplier propagates from one weighted power to the next.
private lemma propagate {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (r : ℕ) (hr : 1 ≤ r) (ht : Rel (P φ r) (P φ (r+1))) (hl : Lower (P φ (r+1)))
    (n : ℕ) (hn : r+1 ≤ n) :
    D (P φ (r+1)) (n+1) / D (P φ (r+1)) n * D (P φ (r+2)) n ≤
      D (P φ (r+2)) (n+1) := by
  let C := D (P φ (r+1)) (n+1) / D (P φ (r+1)) n
  have hn' : 0 < n := by omega
  have hp : 0 < D (P φ (r+1)) n :=
    mul_pos (by positivity) (ppos h hz _ _ (by omega) hn)
  have hc : U (n+1) / U n ≤ C := by
    unfold C
    rw [div_le_div_iff₀ (upos h n) hp]
    linarith only [hl n hn']
  have hb (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n) : D φ (j+1) ≤ C * D φ j := by
    rw [du h j (by omega), du h (j+1) (by omega), ← div_le_iff₀ (upos h j)]
    apply le_trans _ hc
    rw [← aeq h]
    exact aratio h n j hj'
  have he : cv (P φ r) (D φ) (n+1) = C * cv (P φ r) (D φ) n := by
    have eq : C * D (P φ (r+1)) n = D (P φ (r+1)) (n+1) := div_mul_cancel₀ _ hp.ne'
    rw [weighted, weighted] at eq
    apply mul_left_cancel₀ (show (r : ℚ)+1 ≠ 0 by positivity)
    linarith only [eq]
  have hv := lift_cv _ _ _ ht (by simp [D] : D φ 0 = 0) n
    (ppos h hz r n hr (by omega)) C hb he
  change C * _ ≤ _
  rw [weighted φ (r+1), weighted φ (r+1), mul_left_comm]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

private lemma step {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (r : ℕ) (hr : 1 ≤ r) (ht : Rel (P φ r) (P φ (r+1))) (hl : Lower (P φ (r+1))) :
    Rel (P φ (r+1)) (P φ (r+2)) ∧ Lower (P φ (r+2)) := by
  have hs (n : ℕ) (hn : r+1 ≤ n) :
      D (P φ (r+2)) n * D (P φ (r+1)) (n+1) ≤
      D (P φ (r+1)) n * D (P φ (r+2)) (n+1) := by
    have he := propagate h hz r hr ht hl n hn
    have hn' : 0 < n := by omega
    have hp : 0 < D (P φ (r+1)) n :=
      mul_pos (by positivity) (ppos h hz _ _ (by omega) hn)
    rw [div_mul_eq_mul_div, div_le_iff₀ hp] at he
    linarith only [he]
  refine ⟨extend_rel h hz (r+1) (by omega) hs, ?_⟩
  intro n hn
  by_cases hm : r+1 ≤ n
  · have hp : 0 < D (P φ (r+1)) n :=
      mul_pos (by positivity) (ppos h hz _ _ (by omega) hm)
    apply le_of_mul_le_mul_left _ hp
    have hq : 0 ≤ D (P φ (r+2)) n :=
      mul_nonneg (Nat.cast_nonneg _) (pnonneg h hz _ _)
    linarith only [mul_le_mul_of_nonneg_right (hl n hn) hq,
      mul_le_mul_of_nonneg_left (hs n hm) (upos h n).le]
  · unfold D
    rw [pzero hz (r+2) n (by omega), pzero hz (r+2) (n+1) (by omega)]
    simp

private lemma powers_rel {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (r : ℕ) (hr : 1 ≤ r) :
    Rel (P φ r) (P φ (r+1)) ∧ Lower (P φ (r+1)) := by
  induction r, hr using Nat.le_induction with
  | base => exact start h hz
  | succ r hr ih => exact step h hz r hr ih.1 ih.2

private def Q (n : ℕ) : ℚ :=
  if 2 ≤ n then ((n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) + 1)) else 0

private def B (φ : ℕ → ℚ) (r : ℕ) := cv Q (P φ r)
private def C2 (φ : ℕ → ℚ) (r : ℕ) := cv Q (B φ r)

private lemma qnn (n : ℕ) : 0 ≤ Q n := by
  unfold Q
  split
  · rename_i hn
    have h : (2 : ℚ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (by linarith) (by positivity)
  · exact le_rfl

private lemma dqmono : Monotone (D Q) := by
  have eq (n : ℕ) (hn : 1 ≤ n) : D Q n = ((n : ℚ)-1) / (n+1) := by
    by_cases h : 2 ≤ n
    · have hp : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
      rw [D, Q, if_pos h]
      field_simp
    · norm_num [show n = 1 by omega, D, Q]
  apply monotone_nat_of_le_succ
  intro n
  by_cases hn : 1 ≤ n
  · rw [eq n hn, eq (n+1) (by omega), Nat.cast_succ,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · norm_num [show n = 0 by omega, D, Q]

private lemma qrel {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) : Rel φ Q := by
  intro n i hi
  by_cases hi0 : i = 0
  · simp [hi0, Q, hz]
  have hn : 0 < n := by omega
  have h1 := mul_le_mul_of_nonneg_right (dqmono hi) (upos h n).le
  have h2 := mul_le_mul_of_nonneg_left (udec hi)
    (mul_nonneg (Nat.cast_nonneg (α := ℚ) n) (qnn n))
  rw [← du h n hn.ne'] at h1 h2
  rw [← du h i hi0] at h2
  unfold D at h1 h2
  have hi' : 0 < i := by omega
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < i * (n : ℚ) by positivity)
  linarith only [h1, h2]

-- Divide Q by φ after removing a common factor x.
private def nextCoeff (φ : ℕ → ℚ) (n : ℕ) (g : ∀ i : ℕ, i < n → ℚ) : ℚ :=
  (Q (n+1) - ∑ i ∈ (range n).attach, g i.val (mem_range.mp i.property) * φ (n+1-i.val)) / φ 1

private noncomputable def quotient (φ : ℕ → ℚ) (n : ℕ) : ℚ :=
  Nat.strongRecOn (motive := fun _ => ℚ) n (nextCoeff φ)

private lemma triangular (φ : ℕ → ℚ) (n : ℕ) :
    quotient φ n = (Q (n+1) - ∑ i ∈ range n, quotient φ i * φ (n+1-i)) / φ 1 := by
  rw [← sum_attach (range n) (fun i => quotient φ i * φ (n+1-i))]
  exact Nat.strongRecOn_eq (motive := fun _ => ℚ) (nextCoeff φ) n

private lemma truncated {φ : ℕ → ℚ} (h : RecOK φ) (n : ℕ) :
    (∑ i ∈ range n, quotient φ i * φ (n-i)) = Q n := by
  cases n with
  | zero => norm_num [Q]
  | succ n =>
    rw [sum_range_succ, show n+1-n = 1 by omega, triangular φ n,
      div_mul_cancel₀ _ (phipos h 1 (by omega)).ne']
    ring

private lemma divisible {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) :
    cv (quotient φ) φ = Q := by
  funext n
  unfold cv
  rw [sum_range_succ, Nat.sub_self, hz, mul_zero, add_zero, truncated h]

private lemma quotient_nn {φ : ℕ → ℚ} (h : RecOK φ) (n : ℕ) :
    0 ≤ quotient φ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [triangular]
    apply div_nonneg _ (phipos h 1 (by omega)).le
    apply sub_nonneg.mpr
    apply le_of_mul_le_mul_left _ (show (0 : ℚ) < ↑(n+1 : ℕ) by positivity)
    apply le_trans _ (show D Q n ≤ D Q (n+1) from dqmono (Nat.le_succ n))
    rw [D, ← truncated h n, mul_sum, mul_sum]
    apply sum_le_sum
    intro i hi
    have him := mem_range.mp hi
    have hs := udec (show n-i ≤ n+1-i by omega)
    rw [← du h (n+1-i) (by omega), ← du h (n-i) (by omega), D, D,
      Nat.cast_sub (by omega : i ≤ n+1), Nat.cast_sub him.le, Nat.cast_succ] at hs
    have ht : φ (n+1-i) ≤ φ (n-i) := by
      apply le_of_mul_le_mul_left _ (show (0 : ℚ) < (n : ℚ)-i by
        exact sub_pos.mpr (by exact_mod_cast him))
      linarith only [hs, phipos h (n+1-i) (by omega)]
    rw [Nat.cast_succ, mul_left_comm, mul_left_comm (n : ℚ)]
    apply mul_le_mul_of_nonneg_left _ (ih i him)
    linarith only [hs, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℚ) i)]

private lemma comm_cv (f g : ℕ → ℚ) : cv f g = cv g f := by
  have e : PowerSeries.mk (cv f g) = PowerSeries.mk (cv g f) := by
    rw [series_cv, series_cv, mul_comm]
  funext n
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) e

private lemma bstep_cv (φ : ℕ → ℚ) (r : ℕ) : B φ (r+1) = cv (B φ r) φ := by
  unfold B
  rw [ps, comm_cv Q (cv _ _), swap_cv, comm_cv (P φ r) Q]

private lemma bzero (φ : ℕ → ℚ) : B φ 0 = Q := by
  unfold B
  rw [comm_cv]
  change P Q 1 = Q
  exact pone Q

private lemma breplace {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) (r : ℕ) :
    cv (quotient φ) (P φ (r+1)) = B φ r := by
  unfold B
  rw [ps, comm_cv (quotient φ), swap_cv, comm_cv (P φ r) (quotient φ),
    swap_cv (quotient φ), divisible h hz]

private lemma creplace {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) (r : ℕ) :
    cv (quotient φ) (B φ (r+1)) = C2 φ r := by
  change cv (quotient φ) (cv Q (P φ (r+1))) = cv Q (B φ r)
  rw [comm_cv Q (P φ (r+1)), comm_cv (quotient φ), swap_cv (P φ (r+1)),
    comm_cv (P φ (r+1)) (quotient φ), breplace h hz, comm_cv _ Q]

-- Undoing the degree weighting multiplies the successive ratio by n/(n+1).
private lemma unweight (f : ℕ → ℚ) (n : ℕ) (hn : 0 < n) :
    f (n+1) / f n = ((n : ℚ) / (n+1)) * (D f (n+1) / D f n) := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  unfold D
  rw [Nat.cast_succ]
  by_cases hf : f n = 0
  · simp [hf]
  · field_simp

private lemma phi_step_bound {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (r : ℕ) (hr : 1 ≤ r) (n : ℕ) (hn : r+1 ≤ n)
    (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    φ (j+1) ≤ P φ (r+1) (n+1) / P φ (r+1) n * φ j := by
  have hn0 : 0 < n := by omega
  have hp : 0 < D (P φ (r+1)) n :=
    mul_pos (by positivity) (ppos h hz _ _ (by omega) hn)
  rw [← div_le_iff₀ (phipos h j hj), unweight φ j hj, unweight _ n hn0,
    du h (j+1) (by omega), du h j (by omega)]
  refine mul_le_mul ?_ ?_ (div_nonneg (upos h (j+1)).le (upos h j).le) (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (j : ℚ) ≤ n := by exact_mod_cast hjn
    linarith
  · apply le_trans (b := U (n+1) / U n)
    · rw [← aeq h]
      exact aratio h n j hjn
    · rw [div_le_div_iff₀ (upos h n) hp]
      linarith only [(powers_rel h hz r hr).2 n hn0]

private lemma bnn {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) (r n : ℕ) :
    0 ≤ B φ r n := by
  unfold B cv
  exact sum_nonneg fun i _ => mul_nonneg (qnn i) (pnonneg h hz _ _)

private lemma bvanish {φ : ℕ → ℚ} (hz : φ 0 = 0) (r n : ℕ) (hn : n ≤ r) :
    B φ r n = 0 := by
  unfold B cv
  apply sum_eq_zero
  intro i hi
  rw [mem_range] at hi
  by_cases hi0 : i = 0
  · simp [hi0, Q]
  · rw [pzero hz r (n-i) (by omega), mul_zero]

-- Local inequalities suffice once the support of g starts no earlier than r.
private lemma adjacent_rel {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (r : ℕ) (hr : 1 ≤ r) (g : ℕ → ℚ)
    (hzero : ∀ i, i < r → g i = 0)
    (hs : ∀ n, r ≤ n → P φ r (n+1) / P φ r n * g n ≤ g (n+1)) :
    Rel (P φ r) g := by
  intro n i hi
  by_cases hi' : i < r
  · rw [hzero i hi', pzero hz r i hi', zero_mul, zero_mul]
  induction n, hi using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ n hn ih =>
    have hp := ppos h hz r n hr (by omega)
    have he := hs n (by omega)
    rw [div_mul_eq_mul_div, div_le_iff₀ hp] at he
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_right ih (pnonneg h hz r (n+1)),
      mul_le_mul_of_nonneg_left he (pnonneg h hz r i)]

-- Replace one φ by Q. The ratio to the original power increases in degree.
private lemma mixed_rel {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) (s : ℕ) :
    Rel (P φ (s+1)) (B φ s) := by
  induction s with
  | zero =>
    rw [pone, bzero]
    exact qrel h hz
  | succ s ih =>
    refine adjacent_rel h hz (s+2) (by omega) (B φ (s+1))
      (fun i hi => bvanish hz (s+1) i (by omega)) ?_
    intro n hn
    let C := P φ (s+2) (n+1) / P φ (s+2) n
    have he : cv (P φ (s+1)) φ (n+1) = C * cv (P φ (s+1)) φ n := by
      rw [← ps]
      exact (div_mul_cancel₀ _ (ppos h hz (s+2) n (by omega) hn).ne').symm
    rw [bstep_cv φ s]
    exact lift_cv _ _ _ ih hz n (ppos h hz (s+1) n (by omega) (by omega)) C
      (phi_step_bound h hz (s+1) (by omega) n hn) he

private lemma extra_rel {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (r : ℕ) (hr : 1 ≤ r) : Rel (P φ r) (B φ r) := by
  intro n i hi
  by_cases hn : n ≤ r
  · rw [bvanish hz r n hn, bvanish hz r i (hi.trans hn), zero_mul, mul_zero]
  apply le_of_mul_le_mul_left _ (ppos h hz (r+1) n (by omega) (by omega))
  linarith only [mul_le_mul_of_nonneg_right (mixed_rel h hz r n i hi) (pnonneg h hz r n),
    mul_le_mul_of_nonneg_left ((powers_rel h hz r hr).1 n i hi) (bnn h hz r n)]

private lemma contract {f g : ℕ → ℚ} (ht : Rel f g) (d : ℕ → ℚ)
    (hd : ∀ i, 0 ≤ d i) (k : ℕ) : f k * cv d g k ≤ g k * cv d f k := by
  unfold cv
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (ht k (k-i) (Nat.sub_le k i)) (hd i)]

private lemma bound_last {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (s k : ℕ) : P φ (s+2) k * C2 φ s k ≤ B φ (s+1) k ^ 2 := by
  have ht := contract (mixed_rel h hz (s+1)) (quotient φ) (quotient_nn h) k
  rw [creplace h hz, breplace h hz, ← sq] at ht
  exact ht

-- Keep a third of the square when bounding the double mark.
private lemma combine_bounds (k r a u v x y z : ℚ)
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : a * x ≤ u ^ 2) (hy : a * y ≤ v * u)
    (hz : r * (r-1) / 2 * (a * z) ≤ r * (r-1) / 2 * v ^ 2) :
    ((k+1) * u + r * v) ^ 2 ≤
      3 * (((k+1) * u + r * v) ^ 2 -
        a * (((k+1) * (k+2) / 2) * x + r * (k + 3/2) * y + (r * (r-1) / 2) * z)) := by
  have hk0 : 0 ≤ k := by linarith
  have hr0 : 0 ≤ r := by linarith
  have h1 := mul_le_mul_of_nonneg_left hx (show 0 ≤ (k+1) * (k+2) / 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hy (show 0 ≤ r * (k + 3/2) by positivity)
  have hk2 : 0 ≤ k - 2 := sub_nonneg.mpr hk
  have hk1 : 0 ≤ k - 1/2 := by linarith
  have h3 : 0 ≤ (k-2) * (k+1) / 2 * u ^ 2 := by positivity
  have h4 : 0 ≤ r * (k - 1/2) * (v * u) := by positivity
  have h5 : 0 ≤ r * (r+3) / 2 * v ^ 2 := by positivity
  linarith only [h1, h2, hz, h3, h4, h5]

private def firstMark (φ : ℕ → ℚ) (k r : ℕ) :=
  ((k : ℚ)+1) * B φ r k + (r : ℚ) * B φ (r-1) k

private def secondMark (φ : ℕ → ℚ) (k r : ℕ) :=
  (((k : ℚ)+1) * (k+2) / 2) * C2 φ r k +
    (r : ℚ) * ((k : ℚ) + 3/2) * C2 φ (r-1) k +
    ((r : ℚ) * ((r : ℚ)-1) / 2) * C2 φ (r-2) k

private lemma mark_gap {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) :
    firstMark φ k r ^ 2 ≤ 3 * (firstMark φ k r ^ 2 - P φ r k * secondMark φ k r) := by
  unfold firstMark secondMark
  refine combine_bounds k r (P φ r k) (B φ r k) (B φ (r-1) k)
    (C2 φ r k) (C2 φ (r-1) k) (C2 φ (r-2) k)
    (by exact_mod_cast hk) (by exact_mod_cast hr) (bnn h hz _ _) (bnn h hz _ _) ?_ ?_ ?_
  · rw [sq]
    exact contract (extra_rel h hz r hr) Q qnn k
  · have ht : Rel (P φ r) (B φ (r-1)) := by
      have ht' := mixed_rel h hz (r-1)
      rw [Nat.sub_add_cancel hr] at ht'
      exact ht'
    exact contract ht Q qnn k
  · by_cases he : r = 1
    · simp [he]
    have hr' : (1 : ℚ) ≤ r := by exact_mod_cast hr
    apply mul_le_mul_of_nonneg_left _ (div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hr')) (by norm_num))
    have ht := bound_last h hz (r-2) k
    rw [show r-2+2 = r by omega, show r-2+1 = r-1 by omega] at ht
    exact ht

private lemma cv_assoc (f g t : ℕ → ℚ) : cv (cv f g) t = cv f (cv g t) := by
  rw [comm_cv f g, swap_cv, comm_cv (cv g t)]

private lemma phi_nn {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) (i : ℕ) : 0 ≤ φ i := by
  by_cases hi : i = 0
  · rw [hi, hz]
  exact (phipos h i (by omega)).le

private def delta (φ : ℕ → ℚ) (r k j : ℕ) :=
  P φ (r+1) k * P φ r (k-j) - P φ r k * P φ (r+1) (k-j)

private lemma delta_nn {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) (r k j : ℕ) (hr : 1 ≤ r) :
    0 ≤ delta φ r k j := by
  unfold delta
  rw [sub_nonneg, mul_comm (P φ r k), mul_comm (P φ (r+1) k)]
  exact (powers_rel h hz r hr).1 k (k-j) (Nat.sub_le _ _)

private lemma delta_tail {φ : ℕ → ℚ} (hz : φ 0 = 0) (r k j : ℕ) (hr : 1 ≤ r)
    (hj : k-r < j) : delta φ r k j = 0 := by
  unfold delta
  rw [pzero hz r (k-j) (by omega), pzero hz (r+1) (k-j) (by omega)]
  ring

private lemma delta_sum (φ f : ℕ → ℚ) (r k : ℕ) :
    (∑ i ∈ range (k+1), f i * delta φ r k i) =
    P φ (r+1) k * cv f (P φ r) k - P φ r k * cv f (P φ (r+1)) k := by
  unfold cv
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold delta
  ring

private lemma delta_mass (φ : ℕ → ℚ) (r k : ℕ) :
    (∑ i ∈ range (k+1), φ i * delta φ r k i) =
      P φ (r+1) k ^ 2 - P φ r k * P φ (r+2) k := by
  rw [delta_sum, comm_cv φ (P φ r), comm_cv φ (P φ (r+1)), ← ps, ← ps, sq]

-- The zeroth moment is the gap. The first moment is bounded by
-- k-r times that gap, since the summands vanish past k-r.
private lemma moment_algebra (k r a b e x y : ℚ) (hr : 0 ≤ r)
    (hd : 0 ≤ b^2 - a*e)
    (hx : k*b = (r+1)*x) (hy : k*e = (r+2)*y)
    (hm : b*x - a*y ≤ (k-r)*(b^2 - a*e)) :
    k*b^2 ≤ (k-r)*(r+1)^2*(b^2 - a*e) := by
  have h1 := congrArg (fun t : ℚ => (r+2)*b*t) hx
  have h2 := congrArg (fun t : ℚ => (r+1)*a*t) hy
  have h3 := mul_le_mul_of_nonneg_left hm (show 0 ≤ (r+1)*(r+2) by positivity)
  have h4 : 0 ≤ r * (r + 1) * (b ^ 2 - a * e) := by positivity
  linarith only [h1, h2, h3, h4]

private lemma power_gap {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (k r : ℕ) (hr : 1 ≤ r) (hk : r ≤ k) :
    0 ≤ P φ (r+1) k ^ 2 - P φ r k * P φ (r+2) k ∧
    (k : ℚ) * P φ (r+1) k ^ 2 ≤ ((k : ℚ)-r) * ((r : ℚ)+1)^2 *
      (P φ (r+1) k ^ 2 - P φ r k * P φ (r+2) k) := by
  have hn (i : ℕ) : 0 ≤ φ i * delta φ r k i :=
    mul_nonneg (phi_nn h hz i) (delta_nn h hz r k i hr)
  have hd : 0 ≤ P φ (r+1) k ^ 2 - P φ r k * P φ (r+2) k := by
    rw [← delta_mass]
    exact sum_nonneg fun i _ => hn i
  have hm : (∑ i ∈ range (k+1), D φ i * delta φ r k i) ≤
      ((k : ℚ)-r) * (∑ i ∈ range (k+1), φ i * delta φ r k i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    by_cases ht : k-r < i
    · rw [delta_tail hz r k i hr ht]
      simp
    have hi' : (i : ℚ) ≤ (k : ℚ)-r := by
      rw [← Nat.cast_sub hk]
      exact_mod_cast (show i ≤ k-r by omega)
    rw [D, mul_assoc]
    exact mul_le_mul_of_nonneg_right hi' (hn i)
  rw [delta_sum, delta_mass, comm_cv (D φ) (P φ r), comm_cv (D φ) (P φ (r+1))] at hm
  have hy := weighted φ (r+1) k
  rw [D, Nat.cast_succ, show (r : ℚ)+1+1 = r+2 by ring] at hy
  exact ⟨hd, moment_algebra k r (P φ r k) (P φ (r+1) k) (P φ (r+2) k)
    (cv (P φ r) (D φ) k) (cv (P φ (r+1)) (D φ) k)
    (Nat.cast_nonneg _) hd (weighted φ r k) hy hm⟩

-- In φ * Dφ the term with first index one bounds half
-- of Dφ - φ, since the positive-degree coefficients of Dφ decrease.
private lemma split_one {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) (n : ℕ) :
    D φ n - φ n ≤ 2 * cv φ (D φ) n := by
  have hnneg (j : ℕ) : 0 ≤ φ j * D φ (n-j) :=
    mul_nonneg (phi_nn h hz j) (mul_nonneg (Nat.cast_nonneg _) (phi_nn h hz (n-j)))
  by_cases hn : 2 ≤ n
  · have h1 := du h 1 (by decide)
    norm_num [D, U, M, L] at h1
    have ht : φ 1 * D φ (n-1) ≤ cv φ (D φ) n := by
      exact single_le_sum (f := fun j => φ j * D φ (n-j)) (fun j _ => hnneg j)
        (mem_range.mpr (show 1 < n+1 by omega))
    rw [h1, du h (n-1) (by omega)] at ht
    rw [du h n (by omega)]
    linarith only [ht, udec (Nat.sub_le n 1), phi_nn h hz n]
  have hsmall : D φ n - φ n ≤ 0 := by
    interval_cases n <;> simp [D, hz]
  have hc : 0 ≤ cv φ (D φ) n := sum_nonneg fun j _ => hnneg j
  exact hsmall.trans (mul_nonneg (by norm_num) hc)

private lemma split_power {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (s k : ℕ) :
    cv (P φ s) (D φ) k - P φ (s+1) k ≤ 2 * cv (P φ (s+1)) (D φ) k := by
  rw [ps, cv_assoc]
  simp only [cv]
  rw [← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  have ht := mul_le_mul_of_nonneg_left (split_one h hz (k-i)) (pnonneg h hz s i)
  simp only [cv] at ht
  linarith only [ht]

private lemma power_lower {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (k r : ℕ) (hr : 1 ≤ r) :
    ((k : ℚ)-r) * ((r : ℚ)+1) * P φ r k ≤ 2 * (r : ℚ) * k * P φ (r+1) k := by
  have ht := split_power h hz (r-1) k
  have ha := weighted φ (r-1) k
  have hb := weighted φ r k
  rw [Nat.sub_add_cancel hr] at ht
  rw [Nat.sub_add_cancel hr, Nat.cast_sub hr, Nat.cast_one, sub_add_cancel, D] at ha
  rw [D] at hb
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (r : ℚ)*(r+1) by positivity),
    congrArg (fun t : ℚ => ((r : ℚ)+1)*t) ha, congrArg (fun t : ℚ => (r : ℚ)*t) hb]

-- Applying the nonnegative quotient Q/φ to consecutive powers compares
-- the two summands of the first mark.
private lemma mark_shift {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (k r : ℕ) (hr : 1 ≤ r) :
    P φ r k * B φ r k ≤ P φ (r+1) k * B φ (r-1) k := by
  have ht := contract (powers_rel h hz r hr).1 (quotient φ) (quotient_nn h) k
  have he := breplace h hz (r-1)
  rw [Nat.sub_add_cancel hr] at he
  rw [breplace h hz r, he] at ht
  exact ht

private lemma first_lower (k r a b u v : ℚ)
    (hr : 0 < r) (hl : 9 ≤ k-r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hp : (k-r)*(r+1)*a ≤ 2*r*k*b) (hv : a*u ≤ b*v) :
    (k+2*r)*(r+1)*(a*u) ≤ 3*r*(b*((k+1)*u+r*v)) := by
  have h6 : 0 ≤ k-r-6 := by linarith
  have h1 := mul_le_mul_of_nonneg_right hp hu
  have h2 := mul_le_mul_of_nonneg_left hv (sq_nonneg r)
  have h3 : 0 ≤ ((k-r-6)*(r+1)+6)*(a*u) := by positivity
  have h4 : 0 ≤ r*b*u := by positivity
  linarith only [h1, h2, h3, h4]

private lemma cubic (k r : ℚ) (hr : 0 ≤ r) (hl : 0 ≤ k-r) :
    27*r^2*(k-r) ≤ k*(k+2*r)^2 := by
  have he : k*(k+2*r)^2 - 27*r^2*(k-r) =
      (k-r)^3 + r*((3*r-2*(k-r))^2 + 3*(k-r)^2) := by ring
  rw [← sub_nonneg, he]
  positivity

private lemma assemble (k r b w x g d : ℚ)
    (hr : 0 < r) (hl : 0 < k-r) (hw : 0 ≤ w)
    (hg : 0 ≤ g) (hp : k*b^2 ≤ (k-r)*(r+1)^2*g)
    (hx : (k+2*r)*(r+1)*w ≤ 3*r*(b*x)) (hd : x^2 ≤ 3*d) :
    w^2 ≤ g*d := by
  have hk : 0 < k := by linarith
  have hs : ((k+2*r)*(r+1)*w)^2 ≤ (3*r*(b*x))^2 := by
    simp only [sq]
    exact mul_self_le_mul_self (by positivity) hx
  have h1 := mul_le_mul_of_nonneg_right (cubic k r hr.le hl.le)
    (show 0 ≤ (r+1)^2*w^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hs hk.le
  have h3 := mul_le_mul_of_nonneg_right hp (show 0 ≤ r^2*x^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left hd (show 0 ≤ r^2*(k-r)*(r+1)^2*g by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 27*r^2*(k-r)*(r+1)^2 by positivity)
  linarith only [h1, h2, h3, h4]

private lemma correction {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (k r : ℕ) (hk : 21 ≤ k) (hr : 1 ≤ r) (hl : r+9 ≤ k) :
    (P φ r k * B φ r k)^2 ≤ (P φ (r+1) k ^ 2 - P φ r k * P φ (r+2) k) *
      (firstMark φ k r ^ 2 - P φ r k * secondMark φ k r) := by
  have hr' : 0 < (r : ℚ) := by exact_mod_cast (show 0 < r by omega)
  have hl' : 9 ≤ (k : ℚ)-r := by
    have ht : (r : ℚ)+9 ≤ k := by exact_mod_cast hl
    linarith
  obtain ⟨hg,hp⟩ := power_gap h hz k r hr (by omega)
  have hu := bnn h hz r k
  have ha := pnonneg h hz r k
  have hx := first_lower k r (P φ r k) (P φ (r+1) k) (B φ r k) (B φ (r-1) k)
    hr' hl' ha (pnonneg h hz _ _) hu (power_lower h hz k r hr) (mark_shift h hz k r hr)
  exact assemble k r (P φ (r+1) k) (P φ r k * B φ r k) (firstMark φ k r)
    (P φ (r+1) k ^ 2 - P φ r k * P φ (r+2) k)
    (firstMark φ k r ^ 2 - P φ r k * secondMark φ k r)
    hr' (by linarith only [hl']) (mul_nonneg ha hu) hg hp hx
    (mark_gap h hz k r (le_trans (by decide : 2 ≤ 21) hk) hr)

end PhiCorrection

theorem OMA.solution : OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H1_R1_H3_R1.H2 := by
  intro φ hz h _q _conv _p _u _z k r hk hr hl
  exact PhiCorrection.correction h hz k r hk hr hl
