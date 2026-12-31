import OMAStatements.S_oeis_a279035

/-!
A279035: eliminate the parity asymptotic of #258028 by telescoping
the carries in base five under doubling. Thanks to @para1lel for
the column cancellation observation in that PR.

Write S(n) for the base-five digit sum of 2^n, padded to n+2 digits.
H2 (proved here) gives 4 a(n+2) + S(n+1) = 10 S(n).
H1, the single digit-sum asymptotic, remains open.
-/

namespace OMA.R_oeis_a279035_R2
open Finset Filter Topology OMA.S_oeis_a279035

def H1 : Prop :=
  Tendsto (fun n : ℕ =>
    ((∑ j ∈ range (n+2), (2^n / 5^j) % 5 : ℕ) : ℝ) / (n+2 : ℝ))
    atTop (𝓝 (2 * Real.logb 5 2))

def H2 : Prop :=
  ∀ n : ℕ, 4 * a (n+2) + (∑ j ∈ range (n+3), (2^(n+1) / 5^j) % 5) =
    10 * (∑ j ∈ range (n+2), (2^n / 5^j) % 5)

private theorem carries (x m : ℕ) :
    4 * (∑ j ∈ range m, (2*x / 5^j) % 10) +
      (∑ j ∈ range m, (2*x / 5^j) % 5) + 5*(2*x / 5^m) =
    10 * (∑ j ∈ range m, (x / 5^j) % 5) + 10*(x / 5^m) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    have h : 2*x / 5^m / 2 = x / 5^m := by
      rw [Nat.div_div_eq_div_mul,mul_comm (5^m),Nat.mul_div_mul_left _ _ (by decide)]
    simp only [sum_range_succ, pow_succ (5 : ℕ) m, ← Nat.div_div_eq_div_mul]
    omega

theorem H2_holds : H2 := by
  intro n
  have row : a (n+2) = ∑ j ∈ range (n+3), (2*2^n / 5^j) % 10 := by
    rw [a,sum_Ico_eq_sum_range,show 2*(n+2)+1-(n+2) = n+3 by omega]
    apply sum_congr rfl
    intro j _
    rw [show n+2+j-1 = j+(n+1) by omega, show n+2+j-(n+2) = j by omega,
      pow_add, pow_succ' (2:ℕ) n, show (10:ℕ)^j = 2^j*5^j by rw [← mul_pow]; rfl,
      Nat.mul_div_mul_left _ _ (by positivity)]
  have l : 2^n < (5:ℕ)^(n+2) := by
    calc
      _ ≤ 5^n := by gcongr; norm_num
      _ < _ := by gcongr <;> omega
  have u : 2*2^n < (5:ℕ)^(n+3) := by
    rw [pow_succ (5:ℕ) (n+2)]
    omega
  have t := carries (2^n) (n+3)
  have l' : 2^n < (5:ℕ)^(n+3) := by omega
  rw [Nat.div_eq_of_lt u,Nat.div_eq_of_lt l'] at t
  have extra : (∑ j ∈ range (n+3), (2^n / 5^j) % 5 : ℕ) =
      ∑ j ∈ range (n+2), (2^n / 5^j) % 5 := by
    rw [sum_range_succ,Nat.div_eq_of_lt l]; simp
  rw [extra] at t
  rw [row,pow_succ' (2:ℕ) n]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279035.main := by
  intro asym eq
  let S := fun n : ℕ => ((∑ j ∈ range (n+2), (2^n / 5^j) % 5 : ℕ) : ℝ)
  let c := Real.logb 5 2
  change Tendsto (fun n : ℕ => S n / (n+2 : ℝ)) atTop (𝓝 (2*c)) at asym
  have shift := (tendsto_add_atTop_iff_nat 1).mpr asym
  have little : Tendsto (fun n : ℕ => (1:ℝ) / (n+2 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_add_atTop_iff_nat 2).mpr
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have ratio : Tendsto (fun n : ℕ => (1:ℝ) + 1 / (n+2 : ℝ)) atTop (𝓝 1) := by
    simpa using little.const_add 1
  apply (tendsto_add_atTop_iff_nat 2).mp
  have lim := ((asym.const_mul 10).sub (shift.mul ratio)).div_const 4
  rw [show (9:ℝ)/2 * Real.logb 5 2 = (10*(2*c) - 2*c*1)/4 by unfold c; ring]
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  have h : 4*(a (n+2) : ℝ) + S (n+1) = 10*S n := by
    unfold S
    exact_mod_cast eq n
  dsimp only
  push_cast
  field_simp
  <;> nlinarith

end OMA.R_oeis_a279035_R2
