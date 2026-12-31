import OMAReductions.R_minc_wang_nonvanishing_hadamard_permanent_R1

-- Source: E. T. H. Wang (1974), Minc, Permanents, Problem 5
-- Credit: @iKzN

open Finset OMA.S_minc_wang_nonvanishing_hadamard_permanent

private theorem four_dvd {n : ℕ} (hn : 2 < n) (B : Matrix (Fin n) (Fin n) ℤ)
    (hB : IsHadamard B) (hz : ∀ j, B ⟨0, by omega⟩ j = 1) : 4 ∣ n := by
  let z : Fin n := ⟨0, by omega⟩
  let i : Fin n := ⟨1, by omega⟩
  let j : Fin n := ⟨2, hn⟩
  have dot (a b : Fin n) (h : a ≠ b) : ∑ k, B a k * B b k = 0 := by
    have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M a b) hB.2
    simpa [Matrix.mul_apply, Matrix.one_apply, h] using e
  have si : ∑ k, B i k = 0 := by
    simpa [z, hz] using dot i z (by simp [i, z])
  have sj : ∑ k, B j k = 0 := by
    simpa [z, hz] using dot j z (by simp [j, z])
  have sij := dot i j (by simp [i, j])
  have eq : ∑ k, (1 + B i k) * (1 + B j k) = (n : ℤ) := by
    simp only [add_mul, mul_add, one_mul, mul_one, sum_add_distrib, si, sj, sij]
    simp
  have hd : (4 : ℤ) ∣ (n : ℤ) := by
    rw [← eq]
    apply dvd_sum
    intro k _
    rcases hB.1 i k with hi | hi <;> rcases hB.1 j k with hj | hj <;> norm_num [hi, hj]
  exact_mod_cast hd

theorem OMA.solution : OMA.R_minc_wang_nonvanishing_hadamard_permanent_R1.H1 := by
  intro n A hn hA
  let z : Fin n := ⟨0, by omega⟩
  let c := fun j => A z j
  let r := fun i => A i z * A z z
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => A i j * r i * c j
  have sq (i j : Fin n) : A i j ^ 2 = 1 := by rcases hA.1 i j with h | h <;> simp [h]
  have rs (i : Fin n) : r i ^ 2 = 1 := by simp [r, mul_pow, sq]
  have cs (j : Fin n) : c j ^ 2 = 1 := sq z j
  have hr (j : Fin n) : B z j = 1 := by
    change A z j * (A z z * A z z) * A z j = 1
    rw [← pow_two, sq z z, mul_one, ← pow_two, sq z j]
  have hc (i : Fin n) : B i z = 1 := by
    change A i z * (A i z * A z z) * A z z = 1
    calc
      _ = A i z ^ 2 * A z z ^ 2 := by ring
      _ = 1 := by rw [sq, sq, one_mul]
  have hb : IsHadamard B := by
    constructor
    · intro i j
      have h : B i j ^ 2 = 1 := by simp [B, mul_pow, sq, rs, cs]
      exact sq_eq_one_iff.mp h
    · ext i j
      calc
        _ = (r i * r j) * (A * A.transpose) i j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply, mul_sum]
          apply sum_congr rfl
          intro k _
          calc
            _ = (r i * r j) * (A i k * A j k) * c k ^ 2 := by ring
            _ = _ := by rw [cs, mul_one]
        _ = _ := by
          rw [hA.2]
          by_cases h : i = j
          · subst j
            rw [← pow_two, rs, one_mul]
          · simp [h]
  refine ⟨four_dvd hn B hb hr, B, z, hb, hr, hc, ?_⟩
  have e : B.permanent = A.permanent * (∏ i, r i) * (∏ i, c i) := by
    simp only [Matrix.permanent, B, Matrix.of_apply, prod_mul_distrib, sum_mul]
    apply sum_congr rfl
    intro σ _
    rw [Equiv.prod_comp σ r]
  rw [e, mul_pow, mul_pow, ← prod_pow, ← prod_pow]
  simp [rs, cs]
