import OMAReductions.R_OeisA234694_conjecture_5_R1_H2_R1

-- Credit: @dchaplinsky
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403547
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403598
-- Credit: @roniraijin, reindexing t=n-k on the A234694 team board.

/-!
At each t fix x = n - t + q_t and keep the centre q_x exact, where q_i
denotes the i-th prime. Only the difference d is free. Count Goldbach
representations of 2*q_x whose difference from the centre lies in the
aligned interval of length 2^b containing x. At width one this forces d=x.

H1 and H2 are open. Direct sieving for 7001 ≤ n ≤ 32767 gives both
inequalities. The least C 0 is 39 at n = 7573. The largest value of
m * (C (b+1) / C b - 2) is 363/43 at n = 7763 and b = 0.
The conclusion includes an explicit lower bound on the number of witnesses.
-/

namespace OMA.R_OeisA234694_conjecture_5_R1_H2_R1_H2_R1

open Finset

/-- Mean count of Goldbach representations at a width in (n/4,n/2]. -/
def H1 : Prop := ∀ n : ℕ, 7000 < n →
  let m := Nat.log 2 n - 1
  let C := fun b : ℕ =>
    ∑ t ∈ Ico 2 n,
      let x := n - t + Nat.nth Nat.Prime (t - 1)
      let q := Nat.nth Nat.Prime (x - 1)
      let a := x / 2 ^ b * 2 ^ b
      ((Ico a (a + 2 ^ b)).filter fun d => Nat.Prime (q+d) ∧ Nat.Prime (q-d)).card
  n * 2 ^ m ≤ (m + 1) ^ 2 * C m

/-- Aggregate cost of keeping the half interval containing x at every centre. -/
def H2 : Prop := ∀ n : ℕ, 7000 < n →
  let m := Nat.log 2 n - 1
  let C := fun b : ℕ =>
    ∑ t ∈ Ico 2 n,
      let x := n - t + Nat.nth Nat.Prime (t - 1)
      let q := Nat.nth Nat.Prime (x - 1)
      let a := x / 2 ^ b * 2 ^ b
      ((Ico a (a + 2 ^ b)).filter fun d => Nat.Prime (q+d) ∧ Nat.Prime (q-d)).card
  ∀ b : ℕ, b < m → m * C (b + 1) ≤ (2 * m + 9) * C b

theorem iterate_bound {m : ℕ} (C : ℕ → ℕ)
    (step : ∀ b : ℕ, b < m → m * C (b + 1) ≤ (2 * m + 9) * C b) :
    ∀ j ≤ m, m ^ j * C j ≤ (2 * m + 9) ^ j * C 0 := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ = m ^ j * (m * C (j + 1)) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ m ^ j * ((2 * m + 9) * C j) := Nat.mul_le_mul_left _ (step j hj)
      _ = (2 * m + 9) * (m ^ j * C j) := by ac_rfl
      _ ≤ (2 * m + 9) * ((2 * m + 9) ^ j * C 0) :=
        Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by rw [pow_succ']; ac_rfl

theorem number_of_witnesses (mass : H1) (balance : H2) (n : ℕ) (hn : 7000 < n) :
    let m := Nat.log 2 n - 1
    let G := (Ico 2 n).filter fun t =>
      let p := n - t + Nat.nth Nat.Prime (t - 1)
      Nat.Prime (Nat.nth Nat.Prime (p - 1) + p) ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) - p)
    n * 2 ^ m * m ^ m ≤ (m + 1) ^ 2 * ((2 * m + 9) ^ m * G.card) := by
  intro m G
  let C := fun b : ℕ =>
    ∑ t ∈ Ico 2 n,
      let x := n - t + Nat.nth Nat.Prime (t - 1)
      let q := Nat.nth Nat.Prime (x - 1)
      let a := x / 2 ^ b * 2 ^ b
      ((Ico a (a + 2 ^ b)).filter fun d => Nat.Prime (q+d) ∧ Nat.Prime (q-d)).card
  have diagonal : C 0 = G.card := by
    rw [show G.card = ∑ _t ∈ G, 1 by simp]
    unfold G C
    rw [sum_filter]
    refine sum_congr rfl fun t _ht => ?_
    simp [Nat.Ico_succ_singleton, filter_singleton, apply_ite Finset.card]
  have shrink := iterate_bound C (m := m) (balance n hn) m le_rfl
  rw [diagonal] at shrink
  calc
    _ ≤ (m + 1) ^ 2 * C m * m ^ m := Nat.mul_le_mul_right _ (mass n hn)
    _ = (m + 1) ^ 2 * (m ^ m * C m) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ shrink
lemma totalLoss (m : ℕ) (hm : 0 < m) :
    (2 * m + 9) ^ m ≤ (2 * m) ^ m * 91 := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have he : Real.exp ((9:ℝ)/2) ≤ 91 := by
    have hsq : Real.exp ((9:ℝ)/2) ^ 2 ≤ 91^2 := by
      rw [← Real.exp_nat_mul, show (↑(2:ℕ):ℝ) * (9/2) = (↑(9:ℕ):ℝ) * 1 by norm_num,
        Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 9).trans (by norm_num)
    nlinarith
  have bound : 2 * (m:ℝ) + 9 ≤ 2 * m * Real.exp (9 / (2 * m)) := by
    calc
      _ = 2 * (m:ℝ) * (9 / (2 * m) + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  have h := pow_le_pow_left₀ (by positivity) bound m
  rw [mul_pow, ← Real.exp_nat_mul, show (m:ℝ) * (9 / (2 * m)) = 9/2 by field_simp] at h
  have d := h.trans (mul_le_mul_of_nonneg_left he (by positivity))
  exact_mod_cast d

/-- At least n / (91 * floor(log₂ n)^2) distinct witnesses. -/
theorem density (mass : H1) (balance : H2) (n : ℕ) (hn : 7000 < n) :
    let G := (Ico 2 n).filter fun t =>
      let p := n - t + Nat.nth Nat.Prime (t - 1)
      Nat.Prime (Nat.nth Nat.Prime (p - 1) + p) ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) - p)
    n ≤ 91 * (Nat.log 2 n) ^ 2 * G.card := by
  intro G
  let m := Nat.log 2 n - 1
  have h : 12 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (by norm_num; omega)
  have hm : 0 < m := by unfold m; omega
  have hl : m + 1 = Nat.log 2 n := by unfold m; omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2*m)^m by positivity)
  calc
    _ = n * 2 ^ m * m ^ m := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ (m + 1) ^ 2 * ((2*m+9)^m * G.card) := number_of_witnesses mass balance n hn
    _ ≤ (m + 1) ^ 2 * (((2*m)^m * 91) * G.card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (totalLoss m hm))
    _ = _ := by rw [hl]; ac_rfl

theorem main : H1 → H2 → OMA.R_OeisA234694_conjecture_5_R1_H2_R1.H2 := by
  intro mass balance n hn
  let G := (Ico 2 n).filter fun t =>
    let p := n - t + Nat.nth Nat.Prime (t - 1)
    Nat.Prime (Nat.nth Nat.Prime (p - 1) + p) ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) - p)
  have hc : n ≤ 91 * (Nat.log 2 n) ^ 2 * G.card := density mass balance n hn
  have hpos : 0 < G.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hc
    omega
  obtain ⟨t, ht⟩ := card_pos.mp hpos
  obtain ⟨ht', hp⟩ := mem_filter.mp ht
  obtain ⟨hl, hu⟩ := mem_Ico.mp ht'
  refine ⟨n - t, by omega, by omega, ?_⟩
  rw [show n - (n - t) = t by omega]
  exact hp

end OMA.R_OeisA234694_conjecture_5_R1_H2_R1_H2_R1
