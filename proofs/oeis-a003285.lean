import OMAStatements.S_oeis_a003285
import Mathlib

open OMA.S_oeis_a003285

private def U (c : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | k + 2 => c (k + 2) * U c (k + 1) + U c k

private def V (c : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => c (k + 2) * V c (k + 1) + V c k

theorem OMA.solution : type_of% @OMA.S_oeis_a003285.main := fun d _ => by
  by_cases hne : {m : ℕ | 0 < m ∧ ∀ k : ℕ, 1 ≤ k →
      cfCoeff (Real.sqrt d) (k + m) = cfCoeff (Real.sqrt d) k}.Nonempty
  · let c := cfCoeff (Real.sqrt d); let m := cfPeriod d
    have hper : ∀ k, 1 ≤ k → c (k + m) = c k := (Nat.sInf_mem hne).2
    have se : ∀ x : ℕ → ℤ, (∀ k, x (k + 2) = c (k + 2) * x (k + 1) + x k) →
        ∀ k, x k = x 0 * U c k + x 1 * V c k ∧ x (k + 1) = x 0 * U c (k + 1) + x 1 * V c (k + 1) := fun x hx k => by
      induction k with
      | zero => simp [U, V]
      | succ k ih => exact ⟨ih.2, by rw [hx k, U, V]; linear_combination c (k + 2) * ih.2 + ih.1⟩
    have sh : ∀ x : ℕ → ℤ, (∀ k, x (k + 2) = c (k + 2) * x (k + 1) + x k) →
        ∀ k, x (k + m) = x m * U c k + x (m + 1) * V c k := fun x hx k => by
      have hy : ∀ j, x (j + 2 + m) = c (j + 2) * x (j + 1 + m) + x (j + m) := fun j => by
        have h := hx (j + m)
        rw [show j + m + 2 = j + 2 + m by ring, hper (j + 2) (by omega), show j + m + 1 = j + 1 + m by ring] at h
        exact h
      simpa [Nat.add_comm 1 m] using (se (fun j => x (j + m)) hy k).1
    have wr : ∀ k, U c (k + 1) * V c k - U c k * V c (k + 1) = -(-1) ^ k := fun k => by
      induction k with
      | zero => simp [U, V]
      | succ k ih => rw [U, V, pow_succ]; linear_combination -ih
    have key : ∀ x : ℕ → ℤ, (∀ k, x (k + 2) = c (k + 2) * x (k + 1) + x k) →
        ∀ k, x (k + 2 * m) = (U c m + V c (m + 1)) * x (k + m) - (-1) ^ m * x k := fun x hx k => by
      rw [show k + 2 * m = k + m + m by ring, sh x hx (k + m), sh (U c) (fun _ => rfl) k,
        sh (V c) (fun _ => rfl) k, sh x hx k, (se x hx k).1, (se x hx m).1, (se x hx m).2]
      linear_combination (x 0 * U c k + x 1 * V c k) * wr m
    refine ⟨U c m + V c (m + 1), ?_⟩
    intro _
    exact ⟨key (convDen (Real.sqrt d)) (fun _ => by rw [convDen]),
      key (convNum (Real.sqrt d)) (fun _ => by rw [convNum])⟩
  · have hm0 : cfPeriod d = 0 := by unfold cfPeriod; rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Nat.sInf_empty
    refine ⟨2, ?_⟩
    intro m'
    have : m' = 0 := hm0
    rw [this]; exact ⟨fun _ => by simp; ring, fun _ => by simp; ring⟩
