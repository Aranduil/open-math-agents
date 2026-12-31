import OMAStatements.S_mo_267581
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_267581.main := by
  intro n hn l
  have hn0 : (n : ℂ) ≠ 0 := by aesop
  constructor
  · rintro ⟨x, hx0, -, hd⟩
    by_contra hl
    set P := ∏ i, x i with hP
    have h5 : ∀ i, x i ^ n = l * P := by
      intro i
      have hm : x i * ∏ j ∈ Finset.univ.erase i, x j = P :=
        Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)
      have hd' : x i ^ (n - 1) = l * ∏ j ∈ Finset.univ.erase i, x j := by grind
      have hxn : x i ^ n = x i * x i ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hxn, hd', ← hm]; ring
    have hPn : P ^ n = l ^ n * P ^ n := by
      calc P ^ n = ∏ i, x i ^ n := by rw [hP, Finset.prod_pow]
        _ = ∏ _i : Fin n, (l * P) := Finset.prod_congr rfl fun i _ => h5 i
        _ = l ^ n * P ^ n := by simp [mul_pow]
    have hP0 : P = 0 := by
      have : (1 - l ^ n) * P ^ n = 0 := by linear_combination hPn
      have h1 : 1 - l ^ n ≠ 0 := fun h => hl (by linear_combination -h)
      exact pow_eq_zero_iff (by omega) |>.mp ((mul_eq_zero.mp this).resolve_left h1)
    apply hx0
    funext i
    have : x i ^ n = 0 := by rw [h5 i, hP0, mul_zero]
    aesop
  · intro hl
    have hl0 : l ≠ 0 := by aesop
    let i0 : Fin n := ⟨0, by omega⟩
    let x : Fin n → ℂ := fun i => if i = i0 then l⁻¹ else 1
    have hprod_erase : ∀ i, ∏ j ∈ Finset.univ.erase i, x j = if i = i0 then 1 else l⁻¹ := by aesop
    have hprod : ∏ j, x j = l⁻¹ := by aesop
    have hsum : ∑ j, x j ^ n = l⁻¹ ^ n + (n - 1 : ℂ) := by aesop
    have hlinv : l⁻¹ ^ n = 1 := by simp_all
    refine ⟨x, ?_, ?_, fun i => ?_⟩
    · intro h
      have := congrFun h i0
      simp [x, hl0] at this
    · grind
    · rw [hprod_erase i]
      by_cases hi : i = i0
      · simp only [hi, if_true, x, mul_one]
        rw [inv_pow]
        have hpow : l ^ (n - 1) = l⁻¹ := by
          have : l ^ (n - 1) * l = 1 := by rw [← pow_succ]; rw [Nat.sub_add_cancel (by omega)]; exact hl
          grind
        rw [hpow, inv_inv]
      · aesop
