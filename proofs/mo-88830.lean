import OMAStatements.S_mo_88830

namespace OMA.P_mo_88830

open OMA.S_mo_88830 PowerSeries
open Finset hiding mk

variable (p r : ℕ) (F : Type) [Field F] [Fintype F] [CharP F p]

theorem part1 (hp : p.Prime) (hq : Fintype.card F = p ^ r) (f : Polynomial F) (S : Set F) :
    pointCount p f S = p * Nat.card {x : F // x ∈ S ∧ absoluteTrace p r (f.eval x) = 0} := by
  classical
  have fiber (a : F) : #{y : F | y ^ p - y = a} = if absoluteTrace p r a = 0 then p else 0 := by
    have := Fact.mk hp
    let := ZMod.algebra F p
    let φ : F →+ F := .mk' (fun y => y ^ p - y) fun a b => by rw [add_pow_char]; ring
    let T := (Algebra.trace (ZMod p) F).toAddMonoidHom
    have hT (x : F) : x ∈ T.ker ↔ absoluteTrace p r x = 0 := by
      rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at hq
      have h := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) F x
      rw [Nat.pow_right_injective hp.two_le hq, Nat.card_zmod] at h
      simp [T, absoluteTrace, ← h]
    have hker : Nat.card φ.ker = p := by
      rw [← Subfield.card_bot F p]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun y =>
        sub_eq_zero.trans (Subfield.mem_bot_iff_pow_eq_self F p).symm)
    have heq : φ.range = T.ker := by
      refine AddSubgroup.eq_of_le_of_card_ge ?_ ?_
      · rintro _ ⟨y, rfl⟩
        rw [hT]
        show ∑ i ∈ range r, (y ^ p - y) ^ p ^ i = 0
        simp only [sub_pow_char_pow, ← pow_mul, ← pow_succ']
        rw [sum_range_sub (fun i => y ^ p ^ i), pow_zero, pow_one, ← hq, FiniteField.pow_card,
          sub_self]
      · have h1 := φ.ker.card_mul_index
        have h2 := T.ker.card_mul_index
        rw [AddSubgroup.index_ker] at h1 h2
        rw [T.range_eq_top_of_surjective (Algebra.trace_surjective _ _), AddSubgroup.card_top,
          Nat.card_zmod, mul_comm, ← h1, hker] at h2
        exact (Nat.eq_of_mul_eq_mul_left hp.pos h2).le
    split_ifs with h
    · rw [← hT, ← heq] at h
      exact (AddMonoidHom.card_fiber_eq_of_mem_range φ h φ.range.zero_mem).trans
        ((Nat.subtype_card _ (by simp)).symm.trans hker)
    · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun y _ hy => h ((hT a).1 (heq.le ⟨y, hy⟩)))
  simp only [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter,
    Fintype.sum_prod_type, mul_sum, ite_and]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [*]

theorem part2 (hp : p.Prime) (hp2 : p ≠ 2) (hq : Fintype.card F = p ^ r) :
    pointCount p (0 : Polynomial F) (Set.range fun x : F => x ^ 2) = p * ((p ^ r + 1) / 2) := by
  classical
  have h0 : absoluteTrace p r (0 : F) = 0 := by simp [absoluteTrace, hp.ne_zero]
  have key (a : F) : (if IsSquare a then 1 else 0 : ℤ) * 2 =
      quadraticChar F a + 1 + if a = 0 then 1 else 0 := by
    rw [quadraticChar_apply, quadraticCharFun]
    split_ifs <;> simp_all
  have hs := sum_congr (s₁ := univ) rfl fun a _ => key a
  rw [← sum_mul, sum_add_distrib, sum_add_distrib,
    quadraticChar_sum_zero (ringChar.eq F p ▸ hp2 : ringChar F ≠ 2)] at hs
  simp [hq] at hs
  norm_cast at hs
  rw [part1 p r F hp hq]
  simp only [Polynomial.eval_zero, h0, and_true]
  congr 1
  rw [← hs, Nat.mul_div_cancel _ two_pos]
  exact Nat.subtype_card _ (by simp [isSquare_iff_exists_sq, eq_comm])

def zc (N : ℕ → ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => (∑ k : Fin (n + 1), N k * zc N (n - k)) / (n + 1)

theorem zeta (N : ℕ → ℕ) : ∃! Z, IsZeta N Z := by
  obtain ⟨W, h⟩ : ∃ W, IsZeta N W := by
    refine ⟨mk (zc N), by simp [zc], ?_⟩
    ext n
    simp only [coeff_derivative, coeff_mk, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [zc, sum_range (fun k => (N k : ℚ) * zc N (n - k)), div_mul_cancel₀ _ (by positivity)]
  refine ⟨W, h, fun Z hZ => ?_⟩
  have hinv := W.mul_inv_cancel (h.1 ▸ one_ne_zero)
  have hV : Z * W⁻¹ = 1 := by
    apply derivative.ext
    · simp [derivative_inv', hZ.2, h.2]
      linear_combination (-(mk (fun j => (N j : ℚ)) * Z * W⁻¹)) * hinv
    · simp [hZ.1, h.1]
  linear_combination W * hV - Z * hinv

theorem part4 (hp : p.Prime) (hp2 : p ≠ 2) (Z : ℚ⟦X⟧)
    (hZ : IsZeta (fun n => p * (((p ^ r) ^ (n + 1) + 1) / 2)) Z) :
    ((1 - X) * (1 - C ((p ^ r : ℕ) : ℚ) * X)) ^ p * Z ^ 2 = 1 := by
  have hodd : Odd (p ^ r) := (hp.odd_of_ne_two hp2).pow
  generalize p ^ r = q at *
  have h1 : mk 1 * (1 - X) = (1 : ℚ⟦X⟧) := mk_one_mul_one_sub_eq_one ℚ
  have h2 := congrArg (rescale (q : ℚ)) h1
  simp only [map_mul, map_sub, map_one, rescale_X] at h2
  have hG : 2 * mk (fun j => ((p * ((q ^ (j + 1) + 1) / 2) : ℕ) : ℚ)) =
      (p : ℚ⟦X⟧) * (C (q : ℚ) * rescale (q : ℚ) (mk 1) + mk 1) := by
    ext n
    have := congrArg (Nat.cast : ℕ → ℚ)
      (Nat.div_two_mul_two_of_even (hodd.pow (n := n + 1)).add_one)
    rw [← map_ofNat C 2, ← map_natCast C p]
    simp only [coeff_C_mul, map_add, coeff_mk, coeff_rescale, Pi.one_apply, mul_one, ← pow_succ']
    push_cast at this ⊢
    linear_combination (p : ℚ) * this
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hp.pos
  apply derivative.ext
  · simp only [sq Z, Derivation.leibniz, derivative_pow, hZ.2, map_sub, Derivation.map_one_eq_zero,
      derivative_X, derivative_C, smul_eq_mul, Nat.add_sub_cancel]
    linear_combination ((1 - X) * (1 - C (q : ℚ) * X)) ^ m * Z ^ 2 *
      ((1 - X) * (1 - C (q : ℚ) * X) * hG +
        (m + 1 : ℕ) * (C (q : ℚ) * (1 - X) * h2 + (1 - C (q : ℚ) * X) * h1))
  · simp [hZ.1]

end OMA.P_mo_88830

open OMA.P_mo_88830 in
theorem OMA.solution : type_of% @OMA.S_mo_88830.main := by
  exact ⟨part1, part2, zeta, part4⟩
