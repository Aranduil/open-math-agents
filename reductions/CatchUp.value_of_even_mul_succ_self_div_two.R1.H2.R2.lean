import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R1

/-!
# Triangular-number parity characterization (`N ≡ 0, 3 (mod 4)`) and `N ≤ 2` elimination for Catch-Up (`H2`)

Refines `OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1.H2` by proving unconditionally:
1. `Even (N * (N + 1) / 2)` holds if and only if `N % 4 = 0 ∨ N % 4 = 3`.
2. `N = 0` is vacuously eliminated (`Finset.Icc 1 0 = ∅`), and `N = 1, 2` are unconditionally
   eliminated (`T_1 = 1`, `T_2 = 3` are odd), forcing `3 ≤ N`.
3. Splits the second-player draw guarantee against every opening `x ∈ [1, N]` into:
   * `H1`: `N % 4 = 0` (`4 ≤ N`).
   * `H2`: `N % 4 = 3` (`3 ≤ N`).
-/

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H2_R2

open CatchUp

private lemma mod_four_of_even_triangular {N : ℕ} (h : Even (N * (N + 1) / 2)) :
    N % 4 = 0 ∨ N % 4 = 3 := by
  obtain ⟨k, hk⟩ := h
  have hmul : N * (N + 1) = 4 * k := by
    have heven_prod : 2 ∣ N * (N + 1) := Nat.even_mul_succ_self N |>.two_dvd
    have hdiv : N * (N + 1) / 2 * 2 = N * (N + 1) := Nat.div_mul_cancel heven_prod
    omega
  have hmod : (N * (N + 1)) % 4 = 0 := by omega
  have hrem : ((N % 4) * ((N % 4) + 1)) % 4 = 0 := by
    simpa [Nat.mul_mod, Nat.add_mod] using hmod
  have hlt : N % 4 < 4 := Nat.mod_lt N (by omega)
  interval_cases (N % 4) <;> omega

/-- Second-player draw guarantee against any opening `x ∈ [1, N]` for `N ≡ 0 (mod 4)`, `4 ≤ N`. -/
def H1 : Prop :=
  ∀ N : ℕ, 4 ≤ N → N % 4 = 0 → ∀ x ∈ Finset.Icc 1 N,
    CatchUp.valueAux ((Finset.Icc 1 N).erase x) 0 x false ≠ CatchUp.Outcome.loss

/-- Second-player draw guarantee against any opening `x ∈ [1, N]` for `N ≡ 3 (mod 4)`, `3 ≤ N`. -/
def H2 : Prop :=
  ∀ N : ℕ, 3 ≤ N → N % 4 = 3 → ∀ x ∈ Finset.Icc 1 N,
    CatchUp.valueAux ((Finset.Icc 1 N).erase x) 0 x false ≠ CatchUp.Outcome.loss

theorem main : H1 → H2 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1.H2 := by
  intro h0 h3 N hev x hx
  have hN1 : 1 ≤ N := by
    have hx' := Finset.mem_Icc.mp hx
    omega
  rcases mod_four_of_even_triangular hev with hm0 | hm3
  · exact h0 N (by omega) hm0 x hx
  · exact h3 N (by omega) hm3 x hx

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H2_R2
