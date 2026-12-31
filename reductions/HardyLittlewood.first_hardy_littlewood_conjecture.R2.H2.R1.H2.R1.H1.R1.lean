import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @xiao212o
-- Sparse square samples suffice, with a separate error for higher prime powers.
namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1_H2_R1_H1_R1

open Filter HardyLittlewood
open scoped Topology

/-- Only prime tuples, and only at square endpoints. -/
def H1 : Prop :=
  ∀ {k : ℕ}, k ≤ 300 → ∀ (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    Tendsto (fun j : ℕ => (∑ n ∈ Finset.Ioc 0 ⌊(j : ℝ)^2⌋₊,
      if ∀ i, (n + m i).Prime then
        ((j : ℝ)^2 - (n : ℝ)) * ∏ i, ArithmeticFunction.vonMangoldt (n + m i)
      else 0) / ((j : ℝ)^2)^2)
      atTop (𝓝 ((2 ^ (k + 1) * ∏' (q : {q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ (k + 2)) / 2))

/-- The complementary nonzero terms have a proper prime power in some coordinate.
No admissibility assumptions are needed for this error estimate. -/
def H2 : Prop :=
  ∀ (k : ℕ) (m : Fin (k + 2) → ℕ),
    Tendsto (fun j : ℕ => (∑ n ∈ Finset.Ioc 0 ⌊(j : ℝ)^2⌋₊,
      if ∀ i, (n + m i).Prime then (0 : ℝ)
      else ((j : ℝ)^2 - (n : ℝ)) * ∏ i, ArithmeticFunction.vonMangoldt (n + m i))
      / ((j : ℝ)^2)^2) atTop (𝓝 0)

lemma interpolate_sq (F : ℝ → ℝ) (c : ℝ) (mono : Monotone F) (pos : ∀ x, 0 ≤ F x)
    (lim : Tendsto (fun j : ℕ => F ((j : ℝ)^2) / ((j : ℝ)^2)^2) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ => F x / x^2) atTop (𝓝 c) := by
  let u (j : ℕ) := F ((j : ℝ)^2) / ((j : ℝ)^2)^2
  let r (j : ℕ) := (1 + (j : ℝ)⁻¹)^4
  have hu : Tendsto u atTop (𝓝 c) := lim
  have hr : Tendsto r atTop (𝓝 1) := by
    have hi : Tendsto (fun j : ℕ => (j : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [r] using ((show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).add hi).pow 4
  have low : Tendsto (fun j => u j / r j) atTop (𝓝 c) := by
    have hh := hu.div hr (by norm_num : (1 : ℝ) ≠ 0)
    rw [div_one] at hh
    exact hh
  have high : Tendsto (fun j => u (j+1) * r j) atTop (𝓝 c) := by
    have hs : Tendsto (fun j : ℕ => j+1) atTop atTop :=
      tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun _ h => by omega
    simpa [Function.comp_def] using (hu.comp hs).mul hr
  have band (N : ℕ) : ∀ᶠ x : ℝ in atTop, ∃ j ≥ N,
      u j / r j ≤ F x / x^2 ∧ F x / x^2 ≤ u (j+1) * r j := by
    filter_upwards [eventually_ge_atTop (((N : ℝ)+1)^2)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    let j := ⌊Real.sqrt x⌋₊
    have hs := Real.sq_sqrt hx0.le
    have sr := Real.sqrt_nonneg x
    have hN : (N : ℝ)+1 ≤ Real.sqrt x := by
      by_contra! h
      have hp : 0 < (N : ℝ)+1+Real.sqrt x := by positivity
      nlinarith [mul_pos (sub_pos.mpr h) hp]
    have hj : N+1 ≤ j := Nat.le_floor (by push_cast; exact hN)
    have jp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have a : (j : ℝ)^2 ≤ x := by
      rw [← hs]
      exact pow_le_pow_left₀ jp.le (Nat.floor_le sr) 2
    have b : x ≤ ((j : ℝ)+1)^2 := by
      have t : Real.sqrt x ≤ (j : ℝ)+1 := (Nat.lt_floor_add_one _).le
      exact le_trans hs.ge (pow_le_pow_left₀ sr t 2)
    have p : 0 < (j : ℝ)+1 := by positivity
    have rr : r j = ((j : ℝ)+1)^4 / (j : ℝ)^4 := by
      unfold r
      rw [show 1 + (j : ℝ)⁻¹ = ((j : ℝ)+1) / (j : ℝ) by field_simp <;> ring, div_pow]
    refine ⟨j, by omega, ?_, ?_⟩
    · calc
        u j / r j = F ((j : ℝ)^2) / ((j : ℝ)+1)^4 := by
          rw [rr]
          unfold u
          field_simp
          <;> ring
        _ ≤ F x / x^2 := by
          have hb : x^2 ≤ ((j : ℝ)+1)^4 := by
            nlinarith only [pow_le_pow_left₀ hx0.le b 2]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          exact mul_le_mul (mono a) hb (sq_nonneg x) (pos x)
    · calc
        F x / x^2 ≤ F (((j : ℝ)+1)^2) / (j : ℝ)^4 := by
          have ha : (j : ℝ)^4 ≤ x^2 := by
            nlinarith only [pow_le_pow_left₀ (sq_nonneg (j : ℝ)) a 2]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          exact mul_le_mul (mono b) ha (by positivity) (pos _)
        _ = u (j+1) * r j := by
          rw [rr]
          unfold u
          push_cast
          field_simp
          <;> ring
  apply tendsto_order.2
  constructor
  · intro y hy
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 low).1 y hy)
    filter_upwards [band N] with x hx
    obtain ⟨j,hj,h,_⟩ := hx
    exact lt_of_lt_of_le (hN j hj) h
  · intro y hy
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 high).2 y hy)
    filter_upwards [band N] with x hx
    obtain ⟨j,hj,_,h⟩ := hx
    exact lt_of_le_of_lt h (hN j hj)

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro primes powers k hk m hm he hi ha
  let w (n : ℕ) := ∏ i, ArithmeticFunction.vonMangoldt (n + m i)
  have hw (n : ℕ) : 0 ≤ w n :=
    Finset.prod_nonneg fun i _ => ArithmeticFunction.vonMangoldt_nonneg
  let F (x : ℝ) := ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (x - (n : ℝ)) * w n
  have term (x : ℝ) (n : ℕ) (hn : n ∈ Finset.Ioc 0 ⌊x⌋₊) : 0 ≤ (x - (n : ℝ)) * w n := by
    obtain ⟨h0,hx⟩ := Finset.mem_Ioc.mp hn
    have hpos : 0 ≤ x := by
      by_contra! h
      rw [Nat.floor_of_nonpos h.le] at hx
      omega
    have hn' : (n : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hx) (Nat.floor_le hpos)
    exact mul_nonneg (sub_nonneg.mpr hn') (hw n)
  have mono : Monotone F := by
    intro x y hxy
    calc
      F x ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (y - (n : ℝ)) * w n :=
        Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (sub_le_sub_right hxy _) (hw n)
      _ ≤ F y := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy)) (fun n hn _ => term y n hn)
  have pos (x : ℝ) : 0 ≤ F x := Finset.sum_nonneg (term x)
  apply interpolate_sq F _ mono pos
  have h := (primes hk m hm he hi ha).add (powers k m)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with j
  dsimp only [F,w]
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : ∀ i, (n + m i).Prime
  · rw [if_pos hn, if_pos hn, add_zero]
  · rw [if_neg hn, if_neg hn, zero_add]

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1_H2_R1_H1_R1
