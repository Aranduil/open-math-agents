import OMAStatements.S_oeis_a221544
import Mathlib

-- The walk count adapts @heitorefernandes’s matrix proof for OEIS A221526.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0ba6922014196202f58f7f8b05cafd38a0bac85/proofs/oeis-a221526.lean

open OMA.S_oeis_a221544 Fin Matrix Finset PowerSeries

variable {n : ℕ}

def M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := .of fun v w => if (v : ℕ) ≠ w + 1 ∧ (w : ℕ) ≠ v + 1 then 1 else 0

def D (n : ℕ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 1
  | m + 1, a, b => ∑ v ∈ range (n + 1), D n m v (n - v) - (if a = 0 then 0 else D n m (a - 1) (b + 1)) - if b = 0 then 0 else D n m (a + 1) (b - 1)

def d m (v : Fin (n + 1)) := D n m v (n - v)

def P (n m) := 1 ⬝ᵥ d (n := n) m

lemma E m : d (n := n) (m + 1) = M *ᵥ d m := by
  ext v
  trans ∑ w ∈ range (n + 1), (1 - (if w = v - 1 then if v = 0 then 0 else 1 else 0) - if w = v + 1 then 1 else 0) * D n m w (n - w)
  · simp [sub_mul, sum_sub_distrib, d, D]
    grind
  · rw [sum_range]
    apply sum_congr rfl
    simp [M, d]
    grind

lemma F (n m) : P n (m + 1) = (n - 1) * P n m + D n m 0 n + D n m n 0 := by
  rw [P, E, dotProduct_mulVec, show 1 ᵥ* M = d 1 by rw [E]; ext; simp [vecMul, mulVec, dotProduct, M, d, D, and_comm]]
  trans ∑ v : Fin (n + 1), ((n - 1) * D n m v (n - v) + (if v = 0 then D n m 0 n else 0) + if v = last n then D n m n 0 else 0)
  · apply sum_congr rfl
    simp [d, D]
    grind
  · simp [sum_add_distrib, mul_sum, P, d, dotProduct]

lemma O (n m) : ∑ v ∈ range (n + 1), D n m v (n - v) = P n m := by simp [P, d, dotProduct, sum_range]

lemma N {m} (f : (Fin (m + 1) → Fin (n + 1)) → ℤ) : ∑ x, f x = ∑ v, ∑ y, f (vecCons v y) := by
  rw [← (consEquiv fun _ => Fin (n + 1)).sum_comp, Fintype.sum_prod_type]
  rfl

def Q (n m) := (fun v : Fin (n+1) => if v = 0 then (1 : ℤ) else 0) ⬝ᵥ d m

lemma Z (n m) : Q n m = D n m 0 n := by simp [Q, dotProduct, d]

-- Split the adjacent pairs into runs that cover every position.
set_option maxHeartbeats 1500000 in
lemma A (n) : (a n : ℤ) = P n 2 * Q n 2 + P n 1 * P n 1 * Q n 1 - Q n 5 := by
  classical
  trans ({t : Fin 6 → Fin (n + 1) | t 0 = 0 ∧ good fun i => t i}.ncard : ℤ)
  · congr 1
    exact Set.ncard_congr (fun x h i => ⟨x i, by grind⟩) (fun x h => ⟨Fin.ext (by simpa using h.1), h.2.2⟩) (fun x y _ _ h => by simpa [funext_iff] using h) fun t h => ⟨fun i => t i, ⟨by simp [h.1], by grind, h.2⟩, rfl⟩
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, ← sum_boole]
  simp only [Q, P, E, N, mulVec, dotProduct, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  congr! 12
  simp [good, forall_fin_succ, exists_fin_succ, M, d, D]
  grind

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a221544.main := by
  have h (n) : (a (n + 5) : ℤ) = n ^ 5 + 27 * n ^ 4 + 284 * n ^ 3 + 1481 * n ^ 2 + 3854 * n + 4018 := by
    simp only [A, Z, F, D, ↓O]
    simp [D, P, d, dotProduct]
    ring
  have : a 1 = 5 ∧ a 2 = 54 ∧ a 3 = 364 ∧ a 4 = 1386 := by zify; simp only [A]; decide +kernel
  refine ⟨?_, fun n k => ?_⟩
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [h, this, coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C]
    ring
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
  simp [h]
  ring
