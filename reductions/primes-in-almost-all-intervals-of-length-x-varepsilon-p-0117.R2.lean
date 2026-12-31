import OMAStatements.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117

-- Credit: @CherryRum
/-!
A reduction via the second moment of prime gaps.
H1 is a finite covering bound. A bad start above √X is in a prime gap
of length at least X^(ε/2). The last gap can end beyond X.
H2 asks only for o(N · N^δ) for each δ > 0. In particular an O(N log^4 N)
second moment would suffice. No RH term is used in this reduction.
-/

namespace OMA.R_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117_R2
open Finset Filter Real Asymptotics
open scoped Topology Classical

def H1 : Prop :=
  ∀ ε X : ℝ, 0 < ε → 1 ≤ X →
    (Set.ncard {x : ℕ | 1 ≤ x ∧ (x : ℝ) ≤ X ∧
      ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε)} : ℝ)
    ≤ √X + ((∑ i ∈ Finset.range ⌊X⌋₊, (Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i)^2 : ℕ) : ℝ)
      / X ^ ((1/2 : ℝ) * ε)

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ →
    (fun N : ℕ => ((∑ i ∈ Finset.range N, (Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i)^2 : ℕ) : ℝ)) =o[atTop]
      fun N : ℕ => (N : ℝ) * (N : ℝ) ^ δ

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117.main := by
  intro hcount moment ε he
  let a := (1/2 : ℝ) * ε
  have ha : 0 < a := by unfold a; positivity
  let M (N : ℕ) : ℝ := ((∑ i ∈ Finset.range N, (Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i)^2 : ℕ) : ℝ)
  have hf : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have small : Tendsto (fun X : ℝ =>
      M ⌊X⌋₊ / ((⌊X⌋₊ : ℝ) * (⌊X⌋₊ : ℝ) ^ a)) atTop (𝓝 0) :=
    (moment a ha).tendsto_div_nhds_zero.comp hf
  have upper : Tendsto (fun X : ℝ => (√X)⁻¹ +
      M ⌊X⌋₊ / ((⌊X⌋₊ : ℝ) * (⌊X⌋₊ : ℝ) ^ a)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).add small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
    exact div_nonneg (Nat.cast_nonneg _) hx.le
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hx
  have hx0 : 0 < X := lt_of_lt_of_le zero_lt_one hx
  have hn : 1 ≤ (⌊X⌋₊ : ℝ) := by
    exact_mod_cast Nat.le_floor (n:=1) (by simpa using hx)
  have hn0 : 0 < (⌊X⌋₊ : ℝ) := zero_lt_one.trans_le hn
  have hle := Nat.floor_le hx0.le
  calc
    _ ≤ (√X + M ⌊X⌋₊ / X^a) / X :=
      div_le_div_of_nonneg_right (hcount ε X he hx) hx0.le
    _ = (√X)⁻¹ + M ⌊X⌋₊ / (X * X^a) := by
      have hs : 0 < √X := Real.sqrt_pos_of_pos hx0
      have ht : 0 < X^a := Real.rpow_pos_of_pos hx0 _
      field_simp
      nlinarith [Real.sq_sqrt hx0.le]
    _ ≤ _ := by
      exact add_le_add le_rfl (div_le_div_of_nonneg_left (by dsimp [M]; positivity)
        (by positivity) (mul_le_mul hle (Real.rpow_le_rpow hn0.le hle ha.le)
          (by positivity) hx0.le))

end OMA.R_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117_R2
