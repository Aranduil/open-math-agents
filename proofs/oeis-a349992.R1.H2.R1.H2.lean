import OMAReductions.R_oeis_a349992_R1_H2_R1

-- Credit: @retiredrats
-- A prime congruent to two modulo three is inert.
namespace Inert349
open OMA.R_oeis_a349992_R1_H2_R1

theorem inert (p a b : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p%3=2)
    (hd : p ∣ a^2+3*b^2) : p ∣ a ∧ p ∣ b := by
  let : Fact p.Prime := ⟨hp⟩
  have e : legendreSym p (-3) = -1 := by
    rw [negThree h2, legendreSym.mod, ← Int.natCast_emod, h3]
    decide +kernel
  have ns : ¬ IsSquare (-3 : ZMod p) := by
    simpa using (legendreSym.eq_neg_one_iff _).mp e
  have he := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at he
  have hb : (b : ZMod p) = 0 := by
    by_contra hn
    apply ns
    refine ⟨(a : ZMod p)/b, ?_⟩
    rw [← pow_two,div_pow,eq_div_iff (pow_ne_zero _ hn)]
    linear_combination -he
  have ha : (a : ZMod p) = 0 := by
    rw [hb] at he
    simpa using he
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp ha,(ZMod.natCast_eq_zero_iff _ _).mp hb⟩

end Inert349

theorem OMA.solution : OMA.R_oeis_a349992_R1_H2_R1.H2 := Inert349.inert
