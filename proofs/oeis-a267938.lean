import OMAStatements.S_oeis_a267938

/-!
# A267938: the rows of Rule 251, read in base 2

From row 2 on, every cell is ON (and every cell outside the row is ON). Row `n + 1` is
therefore row `n` followed by two ON cells, so `a (n + 3) = 4 * a (n + 2) + 3`.
-/

namespace OMA.S_oeis_a267938

open PowerSeries Finset

lemma eca_iff : ∀ l c r : Bool, eca 251 l c r = true ↔ ¬(¬l ∧ c ∧ ¬r) := by decide

lemma state_iff (t : ℕ) (i : ℤ) : state (t + 2) i = true := by
  induction t generalizing i with
  | zero => simp only [state, eca_iff, decide_eq_true_eq]; omega
  | succ t ih => rw [state, ih, ih, ih]; rfl

lemma a_step (n : ℕ) : a (n + 3) = 4 * a (n + 2) + 3 := by
  simp only [a, show ∀ i, state (n + 3) i = true from state_iff (n + 1), state_iff n, ↓reduceIte]
  rw [show 2 * (n + 3) + 1 = 2 * (n + 2) + 1 + 1 + 1 from rfl, sum_range_succ,
    sum_range_succ, mul_sum, add_assoc,
    show 2 * (n + 3) - (2 * (n + 2) + 1) = 1 by omega,
    show 2 * (n + 3) - (2 * (n + 2) + 1 + 1) = 0 by omega]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [show 2 * (n + 3) - k = 2 * (n + 2) - k + 2 by omega, pow_add]
  ring

end OMA.S_oeis_a267938

open OMA.S_oeis_a267938 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267938.main := by
  have P : ∀ n, 3 < n → (a n : ℤ) = 5 * a (n - 1) - 4 * a (n - 2) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have h1 : a (m + 4) = 4 * a (m + 3) + 3 := a_step (m + 1)
    have h2 := a_step m
    show (a (m + 4) : ℤ) = 5 * a (m + 3) - 4 * a (m + 2)
    omega
  refine ⟨P, ?_⟩
  ring_nf
  ext (_|_|_|_|m) <;>
    simp [-eq_intCast,←map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_assoc] <;> try decide +kernel
  have h := P (m+4) (by omega)
  simp at h
  omega
