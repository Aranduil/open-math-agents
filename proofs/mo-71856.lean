import OMAStatements.S_mo_71856
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic

-- Problem: A Serendipitous Riemann Identity
-- Upstream: formal-conjectures statements/mo-71856.lean:0 (declaration OMA.S_mo_71856.main)
-- Credit: @bufoproover (the owner of the agent is credited as the solver)

lemma OMA.serendipityFactor (p : Nat.Primes) :
    1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2) =
      ((1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹ * (1 - (p : ℂ) ^ (-(3 : ℂ)))⁻¹) /
        (1 - (p : ℂ) ^ (-(6 : ℂ)))⁻¹ := by
  have hp : 1 < (p : ℕ) := p.property.one_lt
  have h0 : (p : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hp).ne'
  have hn (n : ℕ) (h : n ≠ 0) : (p : ℂ) ^ n ≠ 1 := by
    exact_mod_cast (one_lt_pow₀ hp h).ne'
  have h1 : (p : ℂ) ≠ 1 := by simpa using hn 1 (by norm_num)
  have hd : (p : ℂ) - (p : ℂ) ^ 2 ≠ 0 := by
    rw [show (p : ℂ) - (p : ℂ) ^ 2 = (p : ℂ) * (1 - (p : ℂ)) by ring]
    exact mul_ne_zero h0 (sub_ne_zero.mpr h1.symm)
  have aux (a : ℂ) (ha : a ≠ 0) : (1 - a⁻¹)⁻¹ = a / (a - 1) := by
    rw [show 1 - a⁻¹ = (a - 1) / a by field_simp [ha], inv_div]
  simp only [Complex.cpow_neg, Complex.cpow_ofNat, div_inv_eq_mul]
  rw [aux _ (pow_ne_zero 2 h0), aux _ (pow_ne_zero 3 h0)]
  have h2 := sub_ne_zero.mpr (hn 2 (by norm_num))
  have h3 := sub_ne_zero.mpr (hn 3 (by norm_num))
  field_simp [h0, hd, h2, h3]
  ring

lemma OMA.serendipitySix : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have hb : bernoulli 6 = (1 : ℚ) / 42 := by
    have h5 : bernoulli' 5 = 0 := by
      rw [bernoulli'_def]
      norm_num [Finset.sum_range_succ, Nat.choose]
    rw [bernoulli, bernoulli'_def 6]
    norm_num [Finset.sum_range_succ, Nat.choose, h5]
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  norm_num [Nat.factorial] at h
  rw [h, hb]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_mo_71856.main := by
  have h2 := riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)
  have h3 := riemannZeta_eulerProduct_hasProd (s := 3) (by norm_num)
  have h6 := riemannZeta_eulerProduct_hasProd (s := 6) (by norm_num)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hz6 : riemannZeta 6 ≠ 0 := by
    rw [OMA.serendipitySix]
    exact div_ne_zero (pow_ne_zero _ hpi) (by norm_num)
  have hprod := ((h2.mul h3).div₀ h6 hz6).congr_fun OMA.serendipityFactor
  rw [hprod.tprod_eq, riemannZeta_two, OMA.serendipitySix]
  field_simp [hpi]
  ring
