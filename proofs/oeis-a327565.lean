import OMAStatements.S_oeis_a327565
import Mathlib

namespace OMA.A327565Proof

open OMA.S_oeis_a327565

private theorem state_sum (n k : ℕ) : (state n k).1 + (state n k).2 = 2 * n := by
  induction k with
  | zero => simp [state]; omega
  | succ k ih =>
    rw [state, transfer]
    split <;> simp only <;> omega

/-- An integer residual measured from the two-cycle, with a center for each turn parity. -/
private def residual (n k : ℕ) : ℤ :=
  (if k % 2 = 0 then 4 * (n : ℤ) - 1 else 2 * (n : ℤ) - 2) - 3 * (state n k).1

private theorem residual_zero (n : ℕ) : residual n 0 = (n : ℤ) - 1 := by
  simp [residual, state]
  omega

/-- A transfer halves an even residual and sends an odd residual `r` to `(r - 3) / 2`. -/
private theorem residual_step (n k : ℕ) :
    residual n (k + 1) = residual n k / 2 - residual n k % 2 := by
  have hsum := state_sum n k
  unfold residual
  rw [state, transfer]
  by_cases hk : k % 2 = 0
  · have hn : (k + 1) % 2 ≠ 0 := by omega
    simp only [if_pos hk, if_neg hn]
    omega
  · have hn : (k + 1) % 2 = 0 := by omega
    simp only [if_neg hk, if_pos hn]
    omega

private theorem residual_bounds (n k : ℕ) :
    -2 ≤ residual n k ∧ residual n k ≤ (n : ℤ) - 1 := by
  induction k with
  | zero => rw [residual_zero]; omega
  | succ k ih => rw [residual_step]; omega

private theorem same_parity (n j k : ℕ) (hn : 0 < n) (h : state n k = state n j) :
    k % 2 = j % 2 := by
  have hj := residual_bounds n j
  have hk := residual_bounds n k
  unfold residual at hj hk
  rw [h] at hk
  split at hj <;> split at hk <;> omega

/-- The three nonpositive residuals in the orbit are fixed by two transfers. -/
private theorem cycle (n k : ℕ) (h : residual n k ≤ 0) : state n (k + 2) = state n k := by
  have hb := (residual_bounds n k).1
  have hr : residual n (k + 2) = residual n k := by
    rw [show k + 2 = (k + 1) + 1 from rfl, residual_step, residual_step]
    omega
  unfold residual at hr
  rw [show (k + 2) % 2 = k % 2 by omega] at hr
  have ha : (state n (k + 2)).1 = (state n k).1 := by omega
  have hs := state_sum n k
  have ht := state_sum n (k + 2)
  exact Prod.ext ha (by omega)

/-- Below a dyadic threshold, each transfer lowers the threshold by a factor of two.
At the threshold itself, each transfer is exact halving. -/
private theorem residual_dyadic (n k s : ℕ) :
    (residual n k < (2 : ℤ) ^ s → residual n (k + s) ≤ 0) ∧
    (residual n k = (2 : ℤ) ^ s → residual n (k + s) = 1) := by
  induction s generalizing k with
  | zero => simp; omega
  | succ s ih =>
    rw [pow_succ, show k + (s + 1) = k + 1 + s by omega]
    have h := ih (k + 1)
    rw [residual_step] at h
    exact ⟨fun hl => h.1 (by omega), fun he => h.2 (by omega)⟩

/-- After a transfer strictly below a positive bound, the orbit stays below it. -/
private theorem residual_later (n j k : ℕ) (b : ℤ) (hb : 0 < b) (hjk : j < k)
    (hj : residual n j ≤ b) : residual n k < b := by
  obtain ⟨s, rfl⟩ : ∃ s, k = j + s + 1 := ⟨k - j - 1, by omega⟩
  induction s with
  | zero => rw [Nat.add_zero, residual_step]; omega
  | succ s ih =>
    change residual n (j + s + 1 + 1) < b
    rw [residual_step]
    omega

private theorem repeat_mem (n s : ℕ) (hn : n ≤ 2 ^ s) :
    s + 2 ∈ {k : ℕ | 1 ≤ k ∧ ∃ j < k, state n k = state n j} := by
  have h : residual n 0 < (2 : ℤ) ^ s := by
    have hn' : (n : ℤ) ≤ (2 : ℤ) ^ s := by exact_mod_cast hn
    rw [residual_zero]
    omega
  have hz := (residual_dyadic n 0 s).1 h
  exact ⟨by omega, s, by omega, cycle n s (by simpa using hz)⟩

private theorem first_at_power (t : ℕ) : a (2 ^ t + 1) = t + 3 := by
  let n := 2 ^ t + 1
  have hn : 0 < n := by dsimp [n]; positivity
  have hpow : n ≤ 2 ^ (t + 1) := by
    have ht : 0 < (2 : ℕ) ^ t := by positivity
    dsimp [n]
    rw [pow_succ]
    omega
  have hrep := repeat_mem n (t + 1) hpow
  have hup : a n ≤ t + 3 := Nat.sInf_le hrep
  have hdyadic : residual n 0 = (2 : ℤ) ^ t := by
    rw [residual_zero]
    simp [n]
  have ht : residual n t = 1 := by
    simpa using (residual_dyadic n 0 t).2 hdyadic
  apply le_antisymm hup
  by_contra! hlt
  have hmem := Nat.sInf_mem ⟨_, hrep⟩
  change 1 ≤ a n ∧ ∃ j < a n, state n (a n) = state n j at hmem
  obtain ⟨_, j, hj, heq⟩ := hmem
  have hpar := same_parity n j (a n) hn heq
  have hjt : j ≤ t := by omega
  have hp : 0 < residual n j := by
    by_contra! h
    rcases lt_or_eq_of_le hjt with hlt' | rfl
    · have := residual_later n j t 1 (by decide) hlt' (by omega)
      omega
    · omega
  have hstrict := residual_later n j (a n) (residual n j) hp hj le_rfl
  unfold residual at hstrict
  rw [hpar, heq] at hstrict
  exact (lt_irrefl _) hstrict

end OMA.A327565Proof

open OMA.A327565Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a327565.main := by
  intro m hm
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 3 := ⟨m - 3, by omega⟩
  rw [show t + 3 - 3 = t by omega]
  refine ⟨first_at_power t, fun n _ hn => ?_⟩
  have h : OMA.S_oeis_a327565.a n ≤ t + 2 := Nat.sInf_le (repeat_mem n t (by omega))
  omega
