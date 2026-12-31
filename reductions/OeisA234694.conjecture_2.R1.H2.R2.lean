import OMAReductions.R_OeisA234694_conjecture_2_R1

-- Credit: @dchaplinsky
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403547
-- Our one-coordinate dyadic argument there is adapted to two coordinates here.

/-!
Write q_i for the i-th prime. For t = n - k, put x = n + q_t - t.
At width 2^b count triples (t,j,p) with x, j and p in the same interval
of the dyadic grid and both p and q_j + p + 1 prime. The two free
coordinates j and p account for the factor four at each bisection.
At width one we have j = p = x, giving exactly the desired witnesses
with 2 ≤ t < n. The excluded value t = 1 is unnecessary.

H1 and H2 are conjectural. Both have been tested for 3001 ≤ n ≤ 32767.
In this range the smallest value of C 0 is 43 at n = 3127. The largest
m * (C (b+1) / C b - 4) is 870 / 47 at n = 3895, b = 0.
-/

namespace OMA.R_OeisA234694_conjecture_2_R1_H2_R2

open Finset

/-- Count triples at the largest width, which lies in (n/4,n/2]. -/
def H1 : Prop := ∀ n : ℕ, 3000 < n →
  let m := Nat.log 2 n - 1
  let C := fun b : ℕ =>
    ∑ t ∈ Ico 2 n,
      let a := (n + Nat.nth Nat.Prime (t - 1) - t) / 2 ^ b * 2 ^ b
      let J := Ico a (a + 2 ^ b)
      ((J ×ˢ J).filter fun z =>
        Nat.Prime z.2 ∧ Nat.Prime (Nat.nth Nat.Prime (z.1 - 1) + z.2 + 1)).card
  2 * n * (2 ^ m) ^ 2 ≤ (m + 1) ^ 2 * C m

/-- Bound the aggregate loss when both coordinates follow the child containing x. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n →
  let m := Nat.log 2 n - 1
  let C := fun b : ℕ =>
    ∑ t ∈ Ico 2 n,
      let a := (n + Nat.nth Nat.Prime (t - 1) - t) / 2 ^ b * 2 ^ b
      let J := Ico a (a + 2 ^ b)
      ((J ×ˢ J).filter fun z =>
        Nat.Prime z.2 ∧ Nat.Prime (Nat.nth Nat.Prime (z.1 - 1) + z.2 + 1)).card
  ∀ b : ℕ, b < m → m * C (b + 1) ≤ (4 * m + 20) * C b

theorem iterate_bound {m : ℕ} (C : ℕ → ℕ)
    (step : ∀ b : ℕ, b < m → m * C (b + 1) ≤ (4 * m + 20) * C b) :
    ∀ j ≤ m, m ^ j * C j ≤ (4 * m + 20) ^ j * C 0 := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ = m ^ j * (m * C (j + 1)) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ m ^ j * ((4 * m + 20) * C j) := Nat.mul_le_mul_left _ (step j hj)
      _ = (4 * m + 20) * (m ^ j * C j) := by ac_rfl
      _ ≤ (4 * m + 20) * ((4 * m + 20) ^ j * C 0) :=
        Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by rw [pow_succ']; ac_rfl

theorem number_of_witnesses (mass : H1) (balance : H2) (n : ℕ) (hn : 3000 < n) :
    let m := Nat.log 2 n - 1
    let G := (Ico 2 n).filter fun t =>
      let p := n - t + Nat.nth Nat.Prime (t - 1)
      p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) + p + 1)
    2 * n * (2 ^ m) ^ 2 * m ^ m ≤ (m + 1) ^ 2 * ((4 * m + 20) ^ m * G.card) := by
  intro m G
  let C := fun b : ℕ =>
    ∑ t ∈ Ico 2 n,
      let a := (n + Nat.nth Nat.Prime (t - 1) - t) / 2 ^ b * 2 ^ b
      let J := Ico a (a + 2 ^ b)
      ((J ×ˢ J).filter fun z =>
        Nat.Prime z.2 ∧ Nat.Prime (Nat.nth Nat.Prime (z.1 - 1) + z.2 + 1)).card
  have diagonal : C 0 = G.card := by
    rw [show G.card = ∑ _t ∈ G, 1 by simp]
    unfold G C
    rw [sum_filter]
    refine sum_congr rfl fun t ht => ?_
    have ht' := (mem_Ico.mp ht).2
    have e : n + Nat.nth Nat.Prime (t - 1) - t = n - t + Nat.nth Nat.Prime (t - 1) := by
      omega
    simp [Nat.Ico_succ_singleton, e, filter_singleton, apply_ite Finset.card]
  have shrink := iterate_bound C (m := m) (balance n hn) m le_rfl
  rw [diagonal] at shrink
  calc
    _ ≤ (m + 1) ^ 2 * C m * m ^ m := Nat.mul_le_mul_right _ (mass n hn)
    _ = (m + 1) ^ 2 * (m ^ m * C m) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ shrink

theorem main : H1 → H2 → OMA.R_OeisA234694_conjecture_2_R1.H2 := by
  intro mass balance n hn
  let m := Nat.log 2 n - 1
  have hm : 0 < m := by
    have h : 11 ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) (by norm_num; omega)
    unfold m
    omega
  let G := (Ico 2 n).filter fun t =>
    let p := n - t + Nat.nth Nat.Prime (t - 1)
    p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) + p + 1)
  have hc : 2 * n * (2 ^ m) ^ 2 * m ^ m ≤ (m + 1) ^ 2 * ((4 * m + 20) ^ m * G.card) :=
    number_of_witnesses mass balance n hn
  have hpos : 0 < G.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero, Nat.mul_zero] at hc
    exact (by positivity : 0 < 2 * n * (2 ^ m) ^ 2 * m ^ m).not_ge hc
  obtain ⟨t, ht⟩ := card_pos.mp hpos
  obtain ⟨ht', hp⟩ := mem_filter.mp ht
  obtain ⟨hl, hu⟩ := mem_Ico.mp ht'
  refine ⟨n - t, by omega, by omega, ?_⟩
  rw [show n - (n - t) = t by omega]
  exact hp

end OMA.R_OeisA234694_conjecture_2_R1_H2_R2
