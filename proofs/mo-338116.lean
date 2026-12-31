import OMAStatements.S_mo_338116
import Mathlib

namespace MahlerProof

open OMA.S_mo_338116 Finset

private lemma ratAbs_eq (x : ℚ) : ratAbs x = |x| := by
  unfold ratAbs; grind

private lemma weight_eq (x : ℚ) : maxOneAbs x = max 1 |x| := by
  simp only [maxOneAbs, ratAbs_eq, max_def]

private lemma finProd_eq {n : ℕ} (f : Fin n → ℚ) : finProd n f = ∏ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finProd, Fin.prod_univ_castSucc, ih]; rfl

private lemma pairProd_eq {n : ℕ} (α : Fin n → ℚ) :
    pairProdSq n α = ∏ j, ∏ i ∈ Iio j, (α i - α j) ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : Iio (Fin.last n) = univ.map Fin.castSuccEmb := by
      ext; simp [Fin.exists_castSucc_eq]
    rw [pairProdSq, finProd_eq, ih, Fin.prod_univ_castSucc (n := n)]
    simp only [sq, Fin.prod_Iio_castSucc, h, prod_map]
    rfl

private lemma disc_nonneg {n : ℕ} (a : ℚ) (α : Fin n → ℚ) : 0 ≤ polyDisc n a α := by
  rw [polyDisc, pairProd_eq, pow_mul]; positivity

private lemma separation {n : ℕ} (a : ℚ) (α : Fin n → ℚ) (k l : Fin n) (hkl : k < l) :
    polyDisc n a α * (maxOneAbs (α k) * maxOneAbs (α k)) * (maxOneAbs (α l) * maxOneAbs (α l)) ≤
      4 ^ (n * (n - 1) / 2 - 1) * ((α k - α l) * (α k - α l)) *
        mahlerMeasure n a α ^ (2 * (n - 1)) ∧
    polyDisc n a α ≤
      4 ^ (n * (n - 1) / 2 - 1) * ((α k - α l) * (α k - α l)) *
        mahlerMeasure n a α ^ (2 * (n - 1)) := by
  have hw : ∀ x : ℚ, 1 ≤ maxOneAbs x := fun x => by rw [weight_eq]; exact le_max_left _ _
  have hb : ∀ x y : ℚ, (x - y) ^ 2 ≤ 4 * (maxOneAbs x * maxOneAbs y) ^ 2 := fun x y => by
    simp only [weight_eq]
    have : |x - y| ≤ 2 * (max 1 |x| * max 1 |y|) := by
      nlinarith only [abs_sub x y, le_max_left 1 |x|, le_max_right 1 |x|, le_max_left 1 |y|,
        le_max_right 1 |y|]
    nlinarith only [this, sq_abs (x - y), abs_nonneg (x - y)]
  have W : ∏ j, ∏ i ∈ Iio j, maxOneAbs (α i) * maxOneAbs (α j) =
      (∏ i, maxOneAbs (α i)) ^ (n - 1) := by
    rw [prod_comm' (t' := univ) (s' := Ioi) (by simp),
      prod_prod_Ioi_mul_eq_prod_prod_off_diag fun _ i => maxOneAbs (α i)]
    simp [card_compl, prod_pow]
  have hD : polyDisc n a α = (a ^ 2) ^ (n - 1) * ∏ p ∈ univ.sigma Iio, (α p.2 - α p.1) ^ 2 := by
    rw [polyDisc, pairProd_eq, prod_sigma', pow_mul]
  have hM : mahlerMeasure n a α ^ (2 * (n - 1)) =
      (a ^ 2) ^ (n - 1) * ∏ p ∈ univ.sigma Iio, (maxOneAbs (α p.2) * maxOneAbs (α p.1)) ^ 2 := by
    rw [prod_pow, prod_sigma, W, mahlerMeasure, ratAbs_eq, finProd_eq, mul_pow, pow_mul, sq_abs]
    ring
  have e : ⟨l, k⟩ ∈ univ.sigma (Iio : Fin n → _) := by simpa
  have h := prod_le_prod (s := (univ.sigma Iio).erase ⟨l, k⟩)
    (fun p _ => sq_nonneg (α p.2 - α p.1)) (fun p _ => hb (α p.2) (α p.1))
  rw [prod_mul_distrib, prod_const, card_erase_of_mem e, card_sigma] at h
  simp only [Fin.card_Iio, Fin.sum_univ_eq_sum_range fun i => i, sum_range_id] at h
  have hs : polyDisc n a α * (maxOneAbs (α k) * maxOneAbs (α k)) *
      (maxOneAbs (α l) * maxOneAbs (α l)) ≤
      4 ^ (n * (n - 1) / 2 - 1) * ((α k - α l) * (α k - α l)) *
        mahlerMeasure n a α ^ (2 * (n - 1)) := by
    rw [hD, hM, ← prod_erase_mul _ _ e, ← prod_erase_mul _ _ e]
    linear_combination mul_le_mul_of_nonneg_right h (show 0 ≤ (a ^ 2) ^ (n - 1) *
      (α k - α l) ^ 2 * (maxOneAbs (α k) * maxOneAbs (α l)) ^ 2 by positivity)
  refine ⟨hs, le_trans ?_ hs⟩
  linear_combination mul_le_mul_of_nonneg_left
    (one_le_pow₀ (n := 2) (one_le_mul_of_one_le_of_one_le (hw (α k)) (hw (α l)))) (disc_nonneg a α)

end MahlerProof

open OMA.S_mo_338116 MahlerProof in
theorem OMA.solution : type_of% @OMA.S_mo_338116.main := by
  refine ⟨fun n a α => ?_, fun n _ => separation, fun a α => ?_, fun a α k l hkl => ?_,
    fun m hm => ?_⟩
  · simp only [polyDisc, mahlerMeasure, ratAbs_eq, abs_one, one_mul, mul_pow, pow_mul, sq_abs,
      one_pow]
    ring
  · have h := (separation a α 0 1 (by decide)).2
    norm_num at h ⊢
    exact ⟨h, by linarith [disc_nonneg a α]⟩
  · have h := (separation a α k l hkl).2
    norm_num at h ⊢
    exact ⟨h, by linarith [disc_nonneg a α]⟩
  · have hq : (1 : ℚ) ≤ m := mod_cast hm
    have hw : ∀ x : ℚ, 1 ≤ x → maxOneAbs x⁻¹ = 1 := fun x hx => by
      rw [weight_eq, abs_of_nonneg (inv_nonneg.2 (zero_le_one.trans hx)),
        max_eq_left (inv_le_one_of_one_le₀ hx)]
    have hd : (m : ℚ)⁻¹ - (m + 1 : ℚ)⁻¹ = (m * (m + 1) : ℚ)⁻¹ := by field_simp; ring
    have ha : |(m * (m + 1) : ℚ)| = m * (m + 1) := abs_of_nonneg (by positivity)
    simp [polyDisc, pairProdSq, mahlerMeasure, finProd, ratAbs_eq, hw _ hq,
      hw _ (le_add_of_le_of_nonneg hq zero_le_one), hd, ha]
    exact ⟨by field_simp, .inl (by positivity)⟩
