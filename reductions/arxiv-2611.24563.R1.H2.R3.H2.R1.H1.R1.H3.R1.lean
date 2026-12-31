import OMAReductions.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly

namespace OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H1_R1_H3_R1

open Finset

/- The first estimate is needed only where the comparison with the
   derivative mark does not already suffice. Its quadratic kernel uses
   only the single power p r. The second estimate controls the correction
   for changing the multiplicity of the first mark. -/

def H1 : Prop :=
  ∀ (φ : ℕ → ℚ), φ 0 = 0 →
    (∀ n : ℕ, 1 ≤ n → (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) -
      ∑ j ∈ Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ)) →
    let q : ℕ → ℚ := fun n => if 2 ≤ n then ((n : ℚ)-1) / ((n : ℚ) * ((n : ℚ)+1)) else 0
    let conv := fun (f g : ℕ → ℚ) (n : ℕ) => ∑ i ∈ range (n+1), f i * g (n-i)
    let p : ℕ → ℕ → ℚ := Nat.rec (fun n => if n = 0 then 1 else 0)
      (fun _ f => conv f φ)
    ∀ v : ℕ → ℚ, v 0 = 0 → (∀ i, 0 ≤ v i) → conv v φ = q →
    ∀ k r : ℕ, 21 ≤ k → 1 ≤ r → r+9 ≤ k →
    let K := (k : ℚ)+1
    let R := (r : ℚ)
    let A := p r k
    let B := p (r+1) k
    let E := p (r+2) k
    let g := fun i => K * q i + R * v i
    let X := conv g (p r) k
    let u := conv q (p r) k
    let Z := conv (fun i => conv g g i + K * conv q q i +
      R * conv q v i - R * conv v v i) (p r) k / 2
    let C := (((k : ℚ)-R-2) * E / (R+2)) / (((k : ℚ)-R-1) * B / (R+1))
    let W := ∑ j ∈ range (k+1), g j ^ 2 / φ j *
      (B * p r (k-j) - A * p (r+1) (k-j))
    (B^2 - A*E) * (X^2 - A*Z) < ((B-A*C)*X - A*u)^2 →
      W + A*Z ≤ X^2

def H2 : Prop :=
  ∀ (φ : ℕ → ℚ), φ 0 = 0 →
    (∀ n : ℕ, 1 ≤ n → (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) -
      ∑ j ∈ Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ)) →
    let q : ℕ → ℚ := fun n => if 2 ≤ n then ((n : ℚ)-1) / ((n : ℚ) * ((n : ℚ)+1)) else 0
    let conv := fun (f g : ℕ → ℚ) (n : ℕ) => ∑ i ∈ range (n+1), f i * g (n-i)
    let p : ℕ → ℕ → ℚ := Nat.rec (fun n => if n = 0 then 1 else 0)
      (fun _ f => conv f φ)
    let u := fun s => conv q (p s)
    let z := fun s => conv q (u s)
    ∀ k r : ℕ, 21 ≤ k → 1 ≤ r → r+9 ≤ k →
    let K := (k : ℚ)+1
    let R := (r : ℚ)
    let A := p r k
    let B := p (r+1) k
    let E := p (r+2) k
    let X := K * u r k + R * u (r-1) k
    let Z := K * ((k : ℚ)+2) / 2 * z r k + R * ((k : ℚ)+3/2) * z (r-1) k +
      R * (R-1) / 2 * z (r-2) k
    (A * u r k)^2 ≤ (B^2 - A*E) * (X^2 - A*Z)

section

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

private lemma powers_rel {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) (r : ℕ) :
    Rel (P φ r) (P φ (r+1)) := by
  by_cases hr : 1 ≤ r
  · have ht : Rel (P φ r) (P φ (r+1)) ∧ Lower (P φ (r+1)) := by
      induction r, hr using Nat.le_induction with
      | base => exact start h hz
      | succ r hr ih => exact step h hz r hr ih.1 ih.2
    exact ht.1
  rw [show r = 0 by omega, zero_add, pone]
  intro n i hi
  change φ i * (if n = 0 then 1 else 0) ≤ (if i = 0 then 1 else 0) * φ n
  by_cases hn : n = 0
  · subst n
    simp [show i = 0 by omega]
  rw [if_neg hn, mul_zero]
  exact mul_nonneg (by split <;> norm_num) (phipos h n (by omega)).le

private lemma cv_comm (f g : ℕ → ℚ) : cv f g = cv g f := by
  have he : PowerSeries.mk (cv f g) = PowerSeries.mk (cv g f) := by
    rw [series_cv, series_cv, mul_comm]
  funext n
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) he

private lemma cv_assoc (f g t : ℕ → ℚ) : cv (cv f g) t = cv f (cv g t) := by
  rw [cv_comm f g, swap_cv, cv_comm (cv g t)]

private lemma phi_nn {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) (i : ℕ) : 0 ≤ φ i := by
  by_cases hi : i = 0
  · rw [hi, hz]
  exact (phipos h i (by omega)).le

private def G (φ : ℕ → ℚ) (s : ℕ) := cv (P φ s) (D φ)

private lemma G_val (φ : ℕ → ℚ) (s n : ℕ) :
    G φ s n = (n : ℚ) * P φ (s+1) n / ((s : ℚ)+1) := by
  rw [eq_div_iff (by positivity), mul_comm]
  exact (weighted φ s n).symm

private lemma G_step (φ : ℕ → ℚ) (s : ℕ) : G φ (s+1) = cv (G φ s) φ := by
  unfold G
  rw [ps, swap_cv]

private lemma G_log {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) (s k : ℕ) :
    G φ s k * G φ (s+2) k ≤ G φ (s+1) k ^ 2 := by
  have ht : Rel (G φ s) (G φ (s+1)) := by
    intro n i hi
    rw [G_val, G_val, G_val, G_val, div_mul_div_comm, div_mul_div_comm,
      mul_comm (((s+1 : ℕ) : ℚ)+1) ((s : ℚ)+1)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (powers_rel h hz (s+1) n i hi)
      (show (0 : ℚ) ≤ i * (n : ℚ) by positivity)]
  rw [sq, G_step φ (s+1)]
  conv_rhs =>
    rhs
    rw [G_step φ s]
  unfold cv
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro i hi
  linarith only [mul_le_mul_of_nonneg_right (ht k i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (phi_nn h hz (k-i))]

private lemma strong_gap {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (r k : ℕ) (hr : 1 ≤ r) (hk : r+1 ≤ k) :
    P φ r k * P φ (r+2) k * ((r : ℚ)+1)^2 ≤
      P φ (r+1) k ^ 2 * ((r : ℚ) * ((r : ℚ)+2)) := by
  have he := G_log h hz (r-1) k
  rw [show r-1+2 = r+1 by omega, show r-1+1 = r by omega,
    G_val, G_val, G_val, show r-1+1 = r by omega, Nat.cast_sub hr, Nat.cast_one,
    sub_add_cancel, Nat.cast_succ, show (r : ℚ)+1+1 = r+2 by ring] at he
  have hp : 0 < (r : ℚ) := by exact_mod_cast (show 0 < r by omega)
  have hk' : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk')
  linarith only [he]

private lemma strict_gap (A B E R : ℚ) (hb : 0 < B) (hr : 0 < R)
    (hg : A*E*(R+1)^2 ≤ B^2*(R*(R+2))) :
    1/(R+1)^2 ≤ (B^2-A*E)/B^2 ∧ 0 < B^2-A*E := by
  have hh : 1/(R+1)^2 ≤ (B^2-A*E)/B^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hg]
  exact ⟨hh, (div_pos_iff_of_pos_right (sq_pos_of_pos hb)).mp (lt_of_lt_of_le (by positivity) hh)⟩

private def qMark (n : ℕ) : ℚ :=
  if 2 ≤ n then ((n : ℚ)-1) / ((n : ℚ) * ((n : ℚ)+1)) else 0

private lemma q_nn (n : ℕ) : 0 ≤ qMark n := by
  unfold qMark
  split
  · have hn : (1 : ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact div_nonneg (sub_nonneg.mpr hn) (by positivity)
  · exact le_rfl

private def mark (φ : ℕ → ℚ) (s : ℕ) := cv qMark (P φ s)
private def twice (φ : ℕ → ℚ) (s : ℕ) := cv qMark (mark φ s)

private lemma mark_nn {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) (s k : ℕ) :
    0 ≤ mark φ s k :=
  sum_nonneg fun i _ => mul_nonneg (q_nn i) (pnonneg h hz s (k-i))

-- The derivative mark minus one ordinary mark.
private def hook (φ : ℕ → ℚ) (i : ℕ) := D φ i - φ i

private lemma moment_lower (n j : ℕ) : M n j ≤ 2 * M n (j+1) := by
  induction n generalizing j with
  | zero =>
    simp only [M, L, Nat.cast_succ]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℚ) j]
  | succ n ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (n : ℚ)+1 by positivity)
    rw [mul_left_comm _ 2, mstep, mstep]
    linarith only [ih (j+1), mul_le_mul_of_nonneg_left (ih j) (Nat.cast_nonneg (α := ℚ) n)]

private lemma rising {φ : ℕ → ℚ} (h : RecOK φ) :
    Monotone (fun i : ℕ => ((i : ℚ)+1) * U i) := by
  apply monotone_nat_of_le_succ
  intro i
  have hm : ((i : ℚ)+1/2)*U i ≤ ((i : ℚ)+1)*U (i+1) := by
    unfold U
    linarith only [moment_lower i 0, mstep i 0]
  simp only [Nat.cast_succ]
  apply le_of_mul_le_mul_left _ (show 0 < (i : ℚ)+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ (i : ℚ)+2 by positivity),
    mul_nonneg (Nat.cast_nonneg (α := ℚ) i) (upos h i).le]

private lemma hook_eq {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) (i : ℕ) :
    hook φ i = qMark i * (((i : ℚ)+1) * U i) := by
  by_cases hi : 2 ≤ i
  · rw [hook, qMark, if_pos hi, ← du h i (by omega), D]
    have hp : 0 < (i : ℚ) := by exact_mod_cast (show 0 < i by omega)
    field_simp
  interval_cases i <;> norm_num [hook, D, hz, qMark]

private lemma hook_rel {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) :
    Rel qMark (hook φ) := by
  intro n i hi
  rw [hook_eq h hz i, hook_eq h hz n]
  linarith only [mul_le_mul_of_nonneg_left (rising h hi) (mul_nonneg (q_nn i) (q_nn n))]

-- Symmetrize the product of the two sums. The reversed degree in the
-- second comparison puts both differences on the same side of zero.
private lemma pair_compare (f g u v : ℕ → ℚ) (hf : Rel f g) (hu : Rel u v) (k : ℕ) :
    cv f u k * cv g v k ≤ cv f v k * cv g u k := by
  let t := range (k+1)
  let z := fun i j => f i * u (k-i) * (g j * v (k-j)) -
    f i * v (k-i) * (g j * u (k-j))
  have hz (i j : ℕ) (hij : i ≤ j) : z i j + z j i ≤ 0 := by
    have hx := mul_nonneg (sub_nonneg.mpr (hf j i hij))
      (sub_nonneg.mpr (hu (k-i) (k-j) (Nat.sub_le_sub_left hij k)))
    unfold z
    linarith only [hx]
  have hh : (∑ i ∈ t, ∑ j ∈ t, (z i j + z j i)) ≤ 0 := by
    apply sum_nonpos
    intro i _
    apply sum_nonpos
    intro j _
    rcases le_total i j with hl | hl
    · exact hz i j hl
    · rw [add_comm]; exact hz j i hl
  have he : (∑ i ∈ t, ∑ j ∈ t, z j i) = ∑ i ∈ t, ∑ j ∈ t, z i j := by rw [sum_comm]
  simp only [sum_add_distrib, he] at hh
  have hh' : (∑ i ∈ t, ∑ j ∈ t, z i j) ≤ 0 := by linarith only [hh]
  unfold z t at hh'
  simp only [sum_sub_distrib] at hh'
  unfold cv
  rw [sum_mul_sum, sum_mul_sum]
  exact sub_nonpos.mp hh'

private def Hval (φ : ℕ → ℚ) (s k : ℕ) := cv (hook φ) (P φ s) k

private lemma hook_val (φ : ℕ → ℚ) (s k : ℕ) :
    Hval φ s k = ((k : ℚ)-s-1) * P φ (s+1) k / ((s : ℚ)+1) := by
  have he : Hval φ s k = G φ s k - P φ (s+1) k := by
    unfold Hval G
    rw [cv_comm, ps]
    simp only [cv, hook, mul_sub, sum_sub_distrib]
  rw [he, G_val]
  field_simp
  ring

private lemma ratio_step {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) (s k : ℕ) :
    mark φ s k * Hval φ (s+1) k ≤ mark φ (s+1) k * Hval φ s k :=
  pair_compare _ _ _ _ (hook_rel h hz) (powers_rel h hz s) k

private lemma hook_log_aux (A B E R l : ℚ) (hr : 0 < R) (hl : 2 < l)
    (hg : A*E*(R+1)^2 ≤ B^2*(R*(R+2))) :
    (l*A/R) * ((l-2)*E/(R+2)) ≤ ((l-1)*B/(R+1))^2 := by
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hg
    (mul_nonneg (show 0 ≤ l by linarith) (sub_nonneg.mpr hl.le)),
    mul_nonneg (sq_nonneg B) (show 0 ≤ R*(R+2) by positivity)]

private def slope (φ : ℕ → ℚ) (r k : ℕ) :=
  (((k : ℚ)-r-2) * P φ (r+2) k / ((r : ℚ)+2)) /
    (((k : ℚ)-r-1) * P φ (r+1) k / ((r : ℚ)+1))

private lemma mixed_steps {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (r k : ℕ) (hr : 1 ≤ r) (hk : r+9 ≤ k) :
    slope φ r k * mark φ r k ≤ mark φ (r+1) k ∧
    slope φ r k ≤ Hval φ r k / Hval φ (r-1) k ∧
    Hval φ r k / Hval φ (r-1) k * mark φ (r-1) k ≤ mark φ r k := by
  have hp : 0 < (r : ℚ) := by exact_mod_cast (show 0 < r by omega)
  have hl : 2 < (k : ℚ)-r := by
    have : (r : ℚ)+9 ≤ k := by exact_mod_cast hk
    linarith
  have he : Hval φ (r-1) k = ((k : ℚ)-r) * P φ r k / r := by
    rw [hook_val, show r-1+1 = r by omega, Nat.cast_sub hr, Nat.cast_one,
      sub_add_cancel, show (k : ℚ)-(r-1)-1 = k-r by ring]
  have hn : Hval φ (r+1) k = ((k : ℚ)-r-2) * P φ (r+2) k / ((r : ℚ)+2) := by
    rw [hook_val, Nat.cast_succ, show (k : ℚ)-(r+1)-1 = k-r-2 by ring,
      show (r : ℚ)+1+1 = r+2 by ring]
  have h0 : 0 < Hval φ (r-1) k := by
    rw [he]
    exact div_pos (mul_pos (by linarith) (ppos h hz r k hr (by omega))) hp
  have h1 : 0 < Hval φ r k := by
    rw [hook_val]
    exact div_pos (mul_pos (by linarith) (ppos h hz _ _ (by omega) (by omega))) (by positivity)
  have hc : slope φ r k = Hval φ (r+1) k / Hval φ r k := by
    rw [hn, hook_val]
    rfl
  rw [hc]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ h1, mul_comm]
    exact ratio_step h hz r k
  · rw [div_le_div_iff₀ h1 h0, mul_comm, ← sq, he, hn, hook_val]
    exact hook_log_aux _ _ _ _ _ hp hl (strong_gap h hz r k hr (by omega))
  · have hs := ratio_step h hz (r-1) k
    rw [show r-1+1 = r by omega] at hs
    rw [div_mul_eq_mul_div, div_le_iff₀ h0, mul_comm]
    exact hs

private def Xval (φ : ℕ → ℚ) (r k : ℕ) :=
  ((k : ℚ)+1) * mark φ r k + (r : ℚ) * mark φ (r-1) k

private def Yval (φ : ℕ → ℚ) (r k : ℕ) :=
  ((k : ℚ)+1) * mark φ (r+1) k + ((r : ℚ)+1) * mark φ r k

private def Zval (φ : ℕ → ℚ) (r k : ℕ) :=
  ((k : ℚ)+1) * ((k : ℚ)+2) / 2 * twice φ r k +
  (r : ℚ) * ((k : ℚ)+3/2) * twice φ (r-1) k +
  ((r : ℚ) * ((r : ℚ)-1) / 2) * twice φ (r-2) k

private lemma mixed_upper {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (r k : ℕ) (hr : 1 ≤ r) (hk : r+9 ≤ k) :
    Xval φ r k * P φ (r+1) k - P φ r k * Yval φ r k ≤
    (P φ (r+1) k - P φ r k * slope φ r k) * Xval φ r k - P φ r k * mark φ r k := by
  obtain ⟨h1,h2,h3⟩ := mixed_steps h hz r k hr hk
  have hh := (mul_le_mul_of_nonneg_right h2 (mark_nn h hz (r-1) k)).trans h3
  have hy : slope φ r k * Xval φ r k + mark φ r k ≤ Yval φ r k := by
    unfold Xval Yval
    linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ (k : ℚ)+1 by positivity),
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℚ) r)]
  linarith only [mul_le_mul_of_nonneg_left hy (pnonneg h hz r k)]

private lemma phi_ratio {φ : ℕ → ℚ} (h : RecOK φ) (i n : ℕ)
    (hi : 0 < i) (hin : i ≤ n) :
    φ (i+1) ≤ φ (n+1) / φ n * φ i := by
  have hn : 0 < n := hi.trans_le hin
  have he (j : ℕ) (hj : 0 < j) :
      φ (j+1) / φ j = a φ (j+1) / a φ j * ((j : ℚ)/(j+1)) := by
    simp only [a, if_neg hj.ne', if_neg (Nat.succ_ne_zero j), Nat.cast_succ]
    have hj' : 0 < (j : ℚ) := by exact_mod_cast hj
    have hf := phipos h j hj
    field_simp
  rw [← div_le_iff₀ (phipos h i hi), he i hi, he n hn]
  refine mul_le_mul (aratio h n i hin) ?_ (by positivity)
    (div_nonneg (apos h (n+1)).le (apos h n).le)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show (i : ℚ) ≤ n by exact_mod_cast hin]

private lemma q_ratio {φ : ℕ → ℚ} (h : RecOK φ) (i n : ℕ)
    (hi : 0 < i) (hin : i ≤ n) : qMark i / φ i ≤ qMark n / φ n := by
  have he (j : ℕ) (hj : 0 < j) :
      qMark j / φ j = (((j : ℚ)-1)/(j+1)) / U j := by
    by_cases hj2 : 2 ≤ j
    · rw [qMark, if_pos hj2, ← du h j hj.ne', D]
      have hj' : 0 < (j : ℚ) := by exact_mod_cast hj
      have hf := phipos h j hj
      field_simp
    rw [show j = 1 by omega]
    norm_num [qMark]
  rw [he i hi, he n (hi.trans_le hin), div_le_div_iff₀ (upos h i) (upos h n)]
  have hm : ((i : ℚ)-1)/(i+1) ≤ ((n : ℚ)-1)/(n+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show (i : ℚ) ≤ n by exact_mod_cast hin]
  have hn : (1 : ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact mul_le_mul hm (udec hin) (upos h n).le (div_nonneg (sub_nonneg.mpr hn) (by positivity))

-- Triangular division after shifting off the constant zero of φ.
private def quotSeq (φ : ℕ → ℚ) (n : ℕ) : ℚ :=
  2 * (qMark (n+1) - ∑ j ∈ range n,
    if _hj : j < n then quotSeq φ j * φ (n+1-j) else 0)
termination_by n
decreasing_by exact _hj

private lemma quot_eq (φ : ℕ → ℚ) (n : ℕ) :
    quotSeq φ n = 2 * (qMark (n+1) - ∑ j ∈ range n, quotSeq φ j * φ (n+1-j)) := by
  rw [quotSeq]
  apply congrArg (fun x : ℚ => 2 * (qMark (n+1) - x))
  apply sum_congr rfl
  intro i hi
  simp only [dif_pos (mem_range.mp hi)]

private lemma quot_zero (φ : ℕ → ℚ) : quotSeq φ 0 = 0 := by
  rw [quot_eq]
  norm_num [qMark]

private lemma quot_cv {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) :
    cv (quotSeq φ) φ = qMark := by
  have h1 := du h 1 (by decide)
  norm_num [D, U, M, L] at h1
  funext n
  cases n with
  | zero => simp [cv, hz, qMark]
  | succ n =>
    unfold cv
    rw [sum_range_succ, Nat.sub_self, hz, mul_zero, add_zero,
      sum_range_succ, show n+1-n = 1 by omega, h1]
    linarith only [quot_eq φ n]

private lemma quot_nn {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) (n : ℕ) :
    0 ≤ quotSeq φ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · rw [hn, quot_zero]
    have hp := phipos h n (by omega)
    have hc := congrFun (quot_cv h hz) n
    unfold cv at hc
    rw [sum_range_succ, Nat.sub_self, hz, mul_zero, add_zero] at hc
    rw [quot_eq]
    apply mul_nonneg (by norm_num)
    apply sub_nonneg.mpr
    calc
      _ ≤ φ (n+1) / φ n * (∑ j ∈ range n, quotSeq φ j * φ (n-j)) := by
        rw [mul_sum]
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        rw [show n+1-j = n-j+1 by omega, mul_left_comm (φ (n+1) / φ n)]
        exact mul_le_mul_of_nonneg_left (phi_ratio h (n-j) n (by omega) (Nat.sub_le _ _)) (ih j hj')
      _ ≤ qMark (n+1) := by
        rw [hc, div_mul_eq_mul_div, div_le_iff₀ hp, mul_comm]
        exact (div_le_div_iff₀ hp (phipos h (n+1) (by omega))).mp
          (q_ratio h n (n+1) (by omega) (by omega))

private def blend (v : ℕ → ℚ) (r k i : ℕ) := ((k : ℚ)+1)*qMark i + (r : ℚ)*v i

private lemma shift_v {φ v : ℕ → ℚ} (hv : cv v φ = qMark) (s : ℕ) :
    cv v (P φ (s+1)) = mark φ s := by
  rw [ps, cv_comm (P φ s), ← cv_assoc, hv]
  rfl

private lemma blend_cv (v : ℕ → ℚ) (r k : ℕ) (f : ℕ → ℚ) (n : ℕ) :
    cv (blend v r k) f n = ((k : ℚ)+1)*cv qMark f n + (r : ℚ)*cv v f n := by
  unfold cv
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold blend
  ring

private lemma blend_values {φ v : ℕ → ℚ} (hv : cv v φ = qMark) (r k : ℕ) (hr : 1 ≤ r) :
    cv (blend v r k) (P φ r) k = Xval φ r k ∧
    cv (blend v r k) (P φ (r+1)) k = Yval φ r k - mark φ r k := by
  have he := shift_v hv (r-1)
  rw [show r-1+1 = r by omega] at he
  constructor
  · rw [blend_cv, he]
    rfl
  · rw [blend_cv, shift_v hv]
    unfold Yval mark
    ring

-- Separate the square of the convolution kernel from the pointwise square.
private def kernel (v : ℕ → ℚ) (r k i : ℕ) :=
  cv (blend v r k) (blend v r k) i + ((k : ℚ)+1) * cv qMark qMark i +
    (r : ℚ) * cv qMark v i - (r : ℚ) * cv v v i

private lemma kernel_lin (v : ℕ → ℚ) (r k i : ℕ) :
    kernel v r k i =
      ((k : ℚ)+1)*((k : ℚ)+2)*cv qMark qMark i + (r : ℚ)*(2*(k : ℚ)+3)*cv qMark v i +
      (r : ℚ)*((r : ℚ)-1)*cv v v i := by
  unfold kernel
  rw [blend_cv, cv_comm qMark (blend v r k), cv_comm v (blend v r k),
    blend_cv, blend_cv, cv_comm v qMark]
  ring

private lemma kernel_cv (v : ℕ → ℚ) (r k : ℕ) (p : ℕ → ℚ) :
    cv (kernel v r k) p k =
      ((k : ℚ)+1)*((k : ℚ)+2)*cv qMark (cv qMark p) k + (r : ℚ)*(2*(k : ℚ)+3)*cv qMark (cv v p) k +
      (r : ℚ)*((r : ℚ)-1)*cv v (cv v p) k := by
  rw [← cv_assoc qMark qMark, ← cv_assoc qMark v, ← cv_assoc v v]
  unfold cv
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [kernel_lin]
  simp only [cv]
  ring

private lemma kernel_value {φ v : ℕ → ℚ} (hv : cv v φ = qMark) (r k : ℕ) (hr : 1 ≤ r) :
    cv (kernel v r k) (P φ r) k / 2 = Zval φ r k := by
  have he := shift_v hv (r-1)
  rw [show r-1+1 = r by omega] at he
  rw [kernel_cv, he]
  by_cases hr2 : 2 ≤ r
  · have hh := shift_v hv (r-2)
    rw [show r-2+1 = r-1 by omega] at hh
    unfold Zval twice mark
    rw [← cv_assoc v qMark, cv_comm v qMark, cv_assoc qMark v, hh]
    unfold mark
    ring
  rw [show r = 1 by omega]
  unfold Zval twice mark
  push_cast
  ring

private def delta (φ : ℕ → ℚ) (r k j : ℕ) :=
  P φ (r+1) k * P φ r (k-j) - P φ r k * P φ (r+1) (k-j)

private lemma delta_nn {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0) (r k j : ℕ) :
    0 ≤ delta φ r k j := by
  unfold delta
  rw [sub_nonneg, mul_comm (P φ r k), mul_comm (P φ (r+1) k)]
  exact powers_rel h hz r k (k-j) (Nat.sub_le _ _)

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
  rw [delta_sum, cv_comm φ (P φ r), cv_comm φ (P φ (r+1)), ← ps, ← ps, sq]

private lemma q_part {φ : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (r k : ℕ) (hr : 1 ≤ r) :
    0 ≤ (∑ i ∈ range (k+1), qMark i * delta φ r k i) ∧
    (∑ i ∈ range (k+1), qMark i * delta φ r k i) ≤
    qMark (k-r) / φ (k-r) * (P φ (r+1) k ^ 2 - P φ r k * P φ (r+2) k) := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (q_nn i) (delta_nn h hz r k i), ?_⟩
  rw [← delta_mass, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : i ≤ k-r
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (delta_nn h hz r k i)
    by_cases hi0 : i = 0
    · simp [hi0, hz, qMark]
    exact (div_le_iff₀ (phipos h i (by omega))).mp (q_ratio h i _ (by omega) hi)
  · rw [delta_tail hz r k i hr (by omega)]
    simp

private def energy (φ v : ℕ → ℚ) (r k : ℕ) :=
  ∑ j ∈ range (k+1), blend v r k j ^ 2 / φ j * delta φ r k j

private lemma cauchy {φ v : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (hv0 : v 0 = 0) (r k : ℕ) :
    (∑ i ∈ range (k+1), blend v r k i * delta φ r k i)^2 ≤
    (P φ (r+1) k ^ 2 - P φ r k * P φ (r+2) k) * energy φ v r k := by
  rw [← delta_mass]
  unfold energy
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => mul_nonneg (phi_nn h hz i) (delta_nn h hz r k i)
  · exact fun i _ => mul_nonneg (div_nonneg (sq_nonneg _) (phi_nn h hz i)) (delta_nn h hz r k i)
  · intro i _
    by_cases hi : i = 0
    · simp [hi, blend, qMark, hv0]
    have hp := phipos h i (by omega)
    apply le_of_eq
    field_simp

private lemma mixed_square {φ v : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (hv0 : v 0 = 0) (hv : cv v φ = qMark) (hv' : ∀ i, 0 ≤ v i)
    (r k : ℕ) (hr : 1 ≤ r) (hk : r+9 ≤ k) :
    (Xval φ r k * P φ (r+1) k - P φ r k * Yval φ r k)^2 ≤
      max (min ((P φ (r+1) k ^ 2 - P φ r k * P φ (r+2) k) * energy φ v r k)
          (((P φ (r+1) k - P φ r k * slope φ r k) * Xval φ r k - P φ r k * mark φ r k)^2))
        ((P φ r k * mark φ r k)^2) := by
  let S := ∑ i ∈ range (k+1), blend v r k i * delta φ r k i
  have hs : 0 ≤ S := by
    have splitS : S = ((k : ℚ)+1) * (∑ i ∈ range (k+1), qMark i * delta φ r k i) +
        (r : ℚ) * (∑ i ∈ range (k+1), v i * delta φ r k i) := by
      unfold S
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold blend
      ring
    rw [splitS]
    refine add_nonneg (mul_nonneg (by positivity) (q_part h hz r k hr).1)
      (mul_nonneg (by positivity) ?_)
    exact sum_nonneg fun i _ => mul_nonneg (hv' i) (delta_nn h hz r k i)
  have ht := mul_nonneg (pnonneg h hz r k) (mark_nn h hz r k)
  have he : Xval φ r k * P φ (r+1) k - P φ r k * Yval φ r k =
      S - P φ r k * mark φ r k := by
    unfold S
    rw [delta_sum, (blend_values hv r k hr).1, (blend_values hv r k hr).2]
    ring
  rw [he]
  rcases le_total S (P φ r k * mark φ r k) with hl | hl
  · exact le_max_of_le_right (sq_le_sq' (by linarith only [hs]) (by linarith only [hl, ht]))
  · have hl' : (S - P φ r k * mark φ r k)^2 ≤ S^2 :=
      sq_le_sq' (by linarith only [hl, hs]) (by linarith only [ht])
    have hu := mixed_upper h hz r k hr hk
    rw [he] at hu
    refine le_max_of_le_left (le_min (hl'.trans (cauchy h hz hv0 r k)) ?_)
    exact sq_le_sq' (by linarith only [hu, hl]) hu

private lemma energy_bound (hw : H1) {φ v : ℕ → ℚ} (h : RecOK φ) (hz : φ 0 = 0)
    (hv0 : v 0 = 0) (hv : cv v φ = qMark) (hv' : ∀ i, 0 ≤ v i)
    (k r : ℕ) (hk : 21 ≤ k) (hr : 1 ≤ r) (hl : r+9 ≤ k) :
    (P φ (r+1) k ^ 2 - P φ r k * P φ (r+2) k) *
      (Xval φ r k ^ 2 - P φ r k * Zval φ r k) <
      ((P φ (r+1) k - P φ r k * slope φ r k) * Xval φ r k - P φ r k * mark φ r k)^2 →
    energy φ v r k + P φ r k * Zval φ r k ≤ Xval φ r k ^ 2 := by
  have hh := hw φ hz h v hv0 hv' hv k r hk hr hl
  change (P φ (r+1) k ^ 2 - P φ r k * P φ (r+2) k) *
      (cv (blend v r k) (P φ r) k ^ 2 - P φ r k * (cv (kernel v r k) (P φ r) k / 2)) <
      ((P φ (r+1) k - P φ r k * slope φ r k) * cv (blend v r k) (P φ r) k -
        P φ r k * mark φ r k)^2 →
    energy φ v r k + P φ r k * (cv (kernel v r k) (P φ r) k / 2) ≤
      cv (blend v r k) (P φ r) k ^ 2 at hh
  rw [(blend_values hv r k hr).1, kernel_value hv r k hr] at hh
  exact hh

private lemma determinant_identity (A B E X Y Z : ℚ) :
    (B^2-A*E)*(X^2-A*Z) - (X*B-A*Y)^2 =
      A * (A*(E*Z-Y^2) - B*(B*Z-X*Y) + X*(B*Y-E*X)) := by
  ring

private lemma assemble (A B E X Y Z R W L V : ℚ)
    (ha : 0 < A) (hb : 0 < B) (hr : 0 < R)
    (hg : A*E*(R+1)^2 ≤ B^2*(R*(R+2)))
    (hm : (X*B-A*Y)^2 ≤ max (min ((B^2-A*E)*W) (L^2)) (V^2))
    (hw : (B^2-A*E)*(X^2-A*Z) < L^2 → W + A*Z ≤ X^2)
    (hv : V^2 ≤ (B^2-A*E)*(X^2-A*Z)) :
    (X*B-A*Y)^2 ≤ (B^2-A*E)*(X^2-A*Z) ∧
    0 ≤ A*(E*Z-Y^2) - B*(B*Z-X*Y) + X*(B*Y-E*X) := by
  have hd := (strict_gap A B E R hb hr hg).2
  have hc : (X*B-A*Y)^2 ≤ (B^2-A*E)*(X^2-A*Z) := by
    refine hm.trans (max_le ?_ hv)
    rcases le_or_gt (L^2) ((B^2-A*E)*(X^2-A*Z)) with hsmall | hlarge
    · exact (min_le_right _ _).trans hsmall
    · exact (min_le_left _ _).trans
        (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (hw hlarge)) hd.le)
  refine ⟨hc, ?_⟩
  have he := sub_nonneg.mpr hc
  rw [determinant_identity] at he
  exact nonneg_of_mul_nonneg_right he ha

theorem main : H1 → H2 → OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H1_R1.H3 := by
  intro hw hv φ hz h q₁ pφ b₁ c₁ k r hk hr hl A B E X Y Z _hd _ht
  have hrec : RecOK φ := h
  have hq := quot_cv hrec hz
  have hn := quot_nn hrec hz
  have hs := mixed_square hrec hz (quot_zero φ) hq hn r k hr hl
  have he := energy_bound hw hrec hz (quot_zero φ) hq hn k r hk hr hl
  have ht : (P φ r k * mark φ r k)^2 ≤
      (P φ (r+1) k ^ 2 - P φ r k * P φ (r+2) k) *
      (Xval φ r k ^ 2 - P φ r k * Zval φ r k) :=
    hv φ hz h k r hk hr hl
  exact (assemble (P φ r k) (P φ (r+1) k) (P φ (r+2) k)
    (Xval φ r k) (Yval φ r k) (Zval φ r k) (r : ℚ) (energy φ (quotSeq φ) r k)
    ((P φ (r+1) k - P φ r k * slope φ r k) * Xval φ r k - P φ r k * mark φ r k)
    (P φ r k * mark φ r k) (ppos hrec hz r k hr (by omega))
    (ppos hrec hz (r+1) k (by omega) (by omega))
    (by exact_mod_cast (show 0 < r by omega)) (strong_gap hrec hz r k hr (by omega))
    hs he ht).1

end

end OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H1_R1_H3_R1
