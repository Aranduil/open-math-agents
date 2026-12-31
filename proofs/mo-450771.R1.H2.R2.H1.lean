import OMAReductions.R_mo_450771_R1_H2_R2

-- Credit: @retiredrats
-- Wilson's identity in reverse order, followed by clearing the factorial.
namespace ReverseWilson450

private theorem tailProd {p t : ℕ} (h : t < p) :
    ((↑((p - 1).descFactorial t)) : ZMod p) = (-1) ^ t * ↑t.factorial := by
  rw [Nat.descFactorial_eq_prod_range, Nat.factorial_eq_prod_range_add_one,
    Nat.cast_prod, Nat.cast_prod]
  calc
    _ = ∏ i ∈ Finset.range t, -((↑(i + 1 : ℕ)) : ZMod p) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show p - 1 - i = p - (i + 1) by omega, Nat.cast_sub (by omega : i + 1 ≤ p)]
      simp
    _ = _ := by rw [Finset.prod_neg, Finset.card_range]

private theorem wilson {n p t : ℕ} (hp : p.Prime) (hn : p = n + t + 1) :
    (↑n.factorial : ZMod p) * ↑t.factorial = -((-1) ^ t) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := ZMod.wilsons_lemma p
  rw [← Nat.factorial_mul_descFactorial (show t ≤ p - 1 by omega),
    show p - 1 - t = n by omega, Nat.cast_mul, tailProd (by omega : t < p)] at h
  by_cases ht : Even t
  · simpa [ht.neg_one_pow] using h
  · have hu := Nat.not_even_iff_odd.mp ht
    rw [hu.neg_one_pow, neg_mul, mul_neg, neg_inj, one_mul] at h
    rwa [hu.neg_one_pow, neg_neg]

end ReverseWilson450

open ReverseWilson450

theorem OMA.solution : OMA.R_mo_450771_R1_H2_R2.H1 := by
  intro n k p t hp hn he
  have h₂ : 2 * (n.factorial + 1) = k * (k + 1) := by
    rw [he, Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)]
  have hsq : (2 * k + 1) ^ 2 = 8 * n.factorial + 9 := by nlinarith
  have hs : (2 * (↑k : ZMod p) + 1) ^ 2 = 8 * ↑n.factorial + 9 := by
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      congrArg (fun a : ℕ => (a : ZMod p)) hsq
  have hw := wilson hp hn
  have hp' := Nat.factorial_pos t
  refine ⟨((2 * ↑k + 1) * ↑t.factorial : ZMod p), ?_⟩
  rw [← pow_two, mul_pow, hs, Nat.cast_mul, Nat.cast_sub (by omega)]
  by_cases ht : Even t
  · rw [if_pos ht]
    rw [ht.neg_one_pow] at hw
    push_cast
    linear_combination -8 * (t.factorial : ZMod p) * hw
  · rw [if_neg ht]
    rw [(Nat.not_even_iff_odd.mp ht).neg_one_pow, neg_neg] at hw
    push_cast
    linear_combination -8 * (t.factorial : ZMod p) * hw
