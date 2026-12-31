import OMAReductions.R_oeis_a198245_R1_H1_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-! Clear the denominators as each term is added. If the sum vanishes, its
numerator must be divisible by n. This necessary condition can be checked
using only natural numbers, including when n is composite. -/

namespace QuarterSum

private def frac (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 =>
    let z := frac n k
    if (k + 1).gcd n = 1 then
      (z.1 * (k + 1)^2 + z.2, z.2 * (k + 1)^2)
    else z

private theorem clear (n k : ℕ) :
    ((frac n k).1 : ZMod n) = (frac n k).2 *
      ∑ j ∈ (Finset.Icc 1 k).filter (fun j => j.Coprime n), ((j : ZMod n)⁻¹)^2 := by
  simp only [Finset.sum_filter]
  induction k with
  | zero => simp [frac]
  | succ k ih =>
    have hs : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hs, Finset.sum_insert (by simp)]
    by_cases h : (k + 1).Coprime n
    · have hi := ZMod.coe_mul_inv_eq_one (k + 1) h
      simp only [frac, if_pos h,
        Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, ih]
      push_cast at hi
      rw [mul_add, mul_assoc _ _ ((_ : ZMod n)⁻¹ ^ 2), ← mul_pow, hi, one_pow, mul_one]
      ring
    · simp only [frac, if_neg h, zero_add, ih]

private theorem nonzero : ∀ i : Fin 172,
    let n := 347 + 2 * i.val
    (frac n (n / 4)).1 % n ≠ 0 := by
  decide +kernel

end QuarterSum

theorem OMA.solution : OMA.R_oeis_a198245_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hodd hzero
  have hz := QuarterSum.clear n (n / 4)
  rw [hzero, mul_zero, ZMod.natCast_eq_zero_iff] at hz
  obtain ⟨j, hj⟩ := hodd
  let i : Fin 172 := ⟨j - 173, by omega⟩
  have he : 347 + 2 * i.val = n := by dsimp [i]; omega
  have hn := QuarterSum.nonzero i
  dsimp only at hn
  rw [he] at hn
  exact (hn (Nat.mod_eq_zero_of_dvd hz)).elim
