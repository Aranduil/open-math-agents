import OMAStatements.S_oeis_a221597
-- Adapted from @heitorefernandes’s matrix proof of A221597.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0ba6922014196202f58f7f8b05cafd38a0bac85/proofs/oeis-a221597.lean

open OMA.S_oeis_a221597 Fin Matrix Finset PowerSeries

abbrev B n := Fin (n + 1)
variable {n : ℕ}

def M : Matrix (B n) (B n) ℤ := .of fun v w => if v.1 ≤ w + 1 ∧ w.1 ≤ v + 1 then 1 else 0

def D : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 1
  | m + 1, a, b => D m a b + (if a = 0 then 0 else D m (a - 1) (b + 1)) + if b = 0 then 0 else D m (a + 1) (b - 1)

def d m (v : B n) := D m v (n - v)

def P (n m) := 1 ⬝ᵥ @d n m

lemma E m : @d n (m + 1) = M *ᵥ d m := by
  ext v
  trans ∑ w ∈ range (n + 1), ((if w = v then 1 else 0) + (if w = v - 1 ∧ v ≠ 0 then 1 else 0) + if w = v + 1 then 1 else 0) * D m w (n - w)
  · simp [ite_and, add_mul, sum_add_distrib, d, D]
    grind
  · rw [sum_range]
    apply sum_congr rfl
    simp [M, d]
    grind

lemma F (n m) : P n (m + 1) = 3 * P n m - D m 0 n - D m n 0 := by
  rw [P, E, dotProduct_mulVec, show 1 ᵥ* M = d 1 by rw [E]; ext; simp [vecMul, mulVec, dotProduct, M, d, D, and_comm]]
  have h (v : B n) : d 1 v = 3 - (if v = 0 then 1 else 0) - if v = last n then 1 else 0 := by
    simp [d, D]
    grind
  simp [P, dotProduct, ↓h, sub_mul, sum_sub_distrib, mul_sum, d]

lemma N {m} (f : (B m → B n) → ℤ) : ∑ x, f x = ∑ v, ∑ y, f (vecCons v y) := by
  rw [← (consEquiv _).sum_comp, Fintype.sum_prod_type]
  rfl

lemma A (n) : (a n : ℤ) = P n 1 * P n 2 + P n 2 * P n 1 - P n 4 := by
  classical
  trans ({t : Fin 5 → B n | good fun i => t i}.ncard : ℤ)
  · congr 1
    exact Set.ncard_congr (fun x h i => ⟨x i, by grind⟩) (fun _ h => h.2) (by simp [funext_iff]) fun t h => ⟨_, ⟨by grind, h⟩, rfl⟩
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, ← sum_boole]
  simp only [P, E, N, mulVec, dotProduct, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  congr! 10
  simp [good, forall_fin_succ, exists_fin_succ, M, d, D]
  grind

theorem OMA.solution : type_of% @OMA.S_oeis_a221597.main := by
  have h (n) : (a (n + 3) : ℤ) = 54 * n ^ 2 + 255 * n + 342 := by
    simp only [A, F]
    simp [D, P, d, dotProduct]
    ring
  have : a 1 = 32 ∧ a 2 = 139 := by zify; simp only [A]; decide +kernel
  refine ⟨?_, fun n k => ?_⟩
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | n) <;> simp [h, this, coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C]
    ring
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
  simp [h]
  ring
