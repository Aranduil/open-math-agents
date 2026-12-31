import OMAStatements.S_oeis_a134016

open OMA.S_oeis_a134016 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a134016.main := by
  have hrec (k : ℕ) : a (k + 5) = 4 * a (k + 3) + a (k + 1) := by
    simp [a, Fin.sum_univ_four, v, Matrix.mulVec, dotProduct, M, p]; ring
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa only [Nat.reduceSubDiff] using hrec k
  · ring_nf
    ext (_|_|_|_|_|m) <;>
      simp [←map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_assoc,hrec] <;>
        first | decide +kernel | ring
