import OMAReductions.R_mo_150700_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open ArithmeticFunction Polynomial Filter

private theorem cast_inv_series (F : ℤ[X]) (hc : F.coeff 0 = 1) :
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.invOfUnit (F : PowerSeries ℤ) 1) =
    PowerSeries.invOfUnit (F.map (Int.castRingHom ℚ) : PowerSeries ℚ) 1 := by
  apply left_inv_eq_right_inv (a := (F.map (Int.castRingHom ℚ) : PowerSeries ℚ))
  · rw [Polynomial.polynomial_map_coe, ← map_mul, PowerSeries.invOfUnit_mul, map_one]
    simpa using hc
  · exact PowerSeries.mul_invOfUnit _ _ (by
      rw [Polynomial.constantCoeff_coe, Polynomial.coeff_map, hc, map_one]
      rfl)

private theorem cast_power (q : ℕ) (F : ℤ[X]) (hc : F.coeff 0 = 1) (n : ℕ) :
    ((ofPowerSeries q (PowerSeries.invOfUnit (F : PowerSeries ℤ) 1) n : ℤ) : ℚ) =
    ofPowerSeries q (PowerSeries.invOfUnit (F.map (Int.castRingHom ℚ) : PowerSeries ℚ) 1) n := by
  by_cases hq : 1 < q
  · rw [← cast_inv_series F hc]
    by_cases hn : ∃ k : ℕ, q ^ k = n
    · obtain ⟨k, rfl⟩ := hn
      rw [ofPowerSeries_apply_pow hq, ofPowerSeries_apply_pow hq, PowerSeries.coeff_map]
      rfl
    · rw [ofPowerSeries_apply hq, ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hn,
        Function.extend_apply' _ _ _ hn]
      simp
  · by_cases hn : n = 1 <;> simp [ofPowerSeries, hq, PowerSeries.constantCoeff_invOfUnit,
      hn, one_apply]

private theorem cast_finprod {ι : Type} (A : ι → ArithmeticFunction ℤ)
    (B : ι → ArithmeticFunction ℚ) (h : ∀ i n, (A i n : ℚ) = B i n) (s : Finset ι) :
    ∀ n, (((∏ i ∈ s, A i) n : ℤ) : ℚ) = (∏ i ∈ s, B i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; simp [one_apply]
  | @insert i s hi ih =>
    intro n
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_apply, mul_apply, Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Int.cast_mul, h, ih]

theorem OMA.solution : OMA.R_mo_150700_R1.H4 := by
  intro ι q _ f hf n
  let A := fun i => PowerSeries.invOfUnit (f i : PowerSeries ℤ) 1
  let B := fun i => PowerSeries.invOfUnit ((f i).map (Int.castRingHom ℚ) : PowerSeries ℚ) 1
  have hA := tendsTo_eulerProduct_ofPowerSeries q A
    (fun i => by simp [A, PowerSeries.constantCoeff_invOfUnit]) n
  have hB := tendsTo_eulerProduct_ofPowerSeries q B
    (fun i => by simp [B, PowerSeries.constantCoeff_invOfUnit]) n
  obtain ⟨s, hs, ht⟩ := (hA.and hB).exists
  rw [← hs, ← ht]
  exact cast_finprod _ _ (fun i => cast_power (q i) (f i) (hf i)) s n

