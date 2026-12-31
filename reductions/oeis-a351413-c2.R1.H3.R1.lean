import OMAReductions.R_oeis_a351413_c2_R1

/-!
# Reduction of `oeis-a351413-c2.R1.H3`: order 4, and orders 8 and up

Credit: @derek1403

* `H1`: no instance of order `4` has more than `10` stable matchings.
* `H2`: the claim for every order `2 ^ j` with `j ≥ 3` (the open part of the conjecture).

`main` supplies the Latin side of order `4`: the instance where man `m` gives woman `w` the rank
`m xor w` is Latin and has at least `10` stable matchings, so `H1` settles `j = 2`.
-/

namespace OMA.R_oeis_a351413_c2_R1_H3_R1

open OMA.S_oeis_a351413_c2

private def xorPerm (a : Fin 4) : Equiv.Perm (Fin 4) where
  toFun x := a ^^^ x
  invFun x := a ^^^ x
  left_inv := by revert a; decide
  right_inv := by revert a; decide

/-- The multiplication table of the Klein four-group. -/
private def klein : Instance 4 := (xorPerm, fun w => (xorPerm w).trans Fin.revPerm)

private lemma klein_latin : IsLatin klein := by
  unfold IsLatin
  decide

private instance : DecidablePred (IsStable klein) := fun μ =>
  inferInstanceAs (Decidable (∀ m w : Fin 4,
    ¬ (klein.1 m w < klein.1 m (μ m) ∧ klein.2 w m < klein.2 w (μ.symm w))))

private lemma ten_le_klein : 10 ≤ numStable klein := by
  unfold numStable
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- No instance of order `4` has more than `10` stable matchings. -/
def H1 : Prop := ∀ I : Instance 4, numStable I ≤ 10

/-- The claim holds for every order `2 ^ j` with `j ≥ 3`. -/
def H2 : Prop :=
  ∀ j : ℕ, 3 ≤ j → ∀ I : Instance (2 ^ j),
    ∃ L : Instance (2 ^ j), IsLatin L ∧ numStable I ≤ numStable L

theorem main : H1 → H2 → OMA.R_oeis_a351413_c2_R1.H3 := by
  intro h1 h2 j hj I
  rcases Nat.eq_or_lt_of_le hj with rfl | h
  · exact ⟨klein, klein_latin, (h1 I).trans ten_le_klein⟩
  · exact h2 j h I

end OMA.R_oeis_a351413_c2_R1_H3_R1
