import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_Green68_R1_H2_R2_H3

open Finset

private def ev {p : ℕ} (x : Fin 4 → ZMod p) (h : (Fin 4 → ZMod p) × ZMod p) : ZMod p :=
  (∑ i : Fin 4, h.1 i * x i) + h.2

private def I {p : ℕ} (h : (Fin 4 → ZMod p) × ZMod p) (x : Fin 4 → ZMod p) : ℤ :=
  (1 : ℤ) - if ev x h = 0 then (p : ℤ) else 0

private lemma sum_zmod_I (p : ℕ) [Fact p.Prime] :
    (∑ c : ZMod p, ((1 : ℤ) - if c = 0 then (p : ℤ) else 0)) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, ZMod.card]
  have h0 : (∑ c : ZMod p, if c = 0 then (p : ℤ) else 0) = (p : ℤ) := by
    simp
  rw [h0]
  simp

private lemma sum_zmod_I_sq (p : ℕ) [Fact p.Prime] :
    (∑ c : ZMod p, ((1 : ℤ) - if c = 0 then (p : ℤ) else 0) ^ 2) = (p : ℤ) * ((p : ℤ) - 1) := by
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p))]
  have hrest : (∑ c ∈ univ.erase (0 : ZMod p), ((1 : ℤ) - if c = 0 then (p : ℤ) else 0) ^ 2) =
      (p : ℤ) - 1 := by
    have hpt : ∀ c ∈ univ.erase (0 : ZMod p),
        ((1 : ℤ) - if c = 0 then (p : ℤ) else 0) ^ 2 = 1 := by
      intro c hc
      have hne : c ≠ 0 := (mem_erase.mp hc).1
      simp [hne]
    rw [sum_congr rfl hpt, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    have hp : 1 ≤ p := Nat.Prime.one_le Fact.out
    simp only [nsmul_eq_mul, mul_one]
    omega
  rw [hrest]
  simp only [↓reduceIte]
  ring

private lemma sum_diag (p : ℕ) [Fact p.Prime] (x : Fin 4 → ZMod p) :
    (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h x) = (p : ℤ) ^ 5 * ((p : ℤ) - 1) := by
  let e : ((Fin 4 → ZMod p) × ZMod p) ≃ ((Fin 4 → ZMod p) × ZMod p) :=
    { toFun := fun h => (h.1, ev x h)
      invFun := fun q => (q.1, q.2 - ∑ i : Fin 4, q.1 i * x i)
      left_inv := fun ⟨a, b⟩ => by
        ext <;> simp [ev]
      right_inv := fun ⟨a, c⟩ => by
        ext <;> simp [ev] }
  have hrew : (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h x) =
      ∑ q : (Fin 4 → ZMod p) × ZMod p, ((1 : ℤ) - if q.2 = 0 then (p : ℤ) else 0) ^ 2 := by
    refine Fintype.sum_equiv e _ _ ?_
    intro h
    simp only [I, e, Equiv.coe_fn_mk, sq]
  rw [hrew, Fintype.sum_prod_type]
  dsimp only
  simp_rw [sum_zmod_I_sq]
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp only [nsmul_eq_mul, Nat.cast_pow]
  ring

private lemma sum_off_diag (p : ℕ) [Fact p.Prime] (x y : Fin 4 → ZMod p) (hxy : x ≠ y) :
    (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h y) = 0 := by
  have hex : ∃ i₀ : Fin 4, x i₀ ≠ y i₀ := by
    by_contra h
    push Not at h
    exact hxy (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  let d : ZMod p := x i₀ - y i₀
  have hd : d ≠ 0 := sub_ne_zero.mpr hi₀
  let Sx (a : Fin 4 → ZMod p) : ZMod p := ∑ i ∈ univ.erase i₀, a i * x i
  let Sy (a : Fin 4 → ZMod p) : ZMod p := ∑ i ∈ univ.erase i₀, a i * y i
  have hev_x : ∀ (a : Fin 4 → ZMod p) (b : ZMod p),
      ev x (a, b) = a i₀ * x i₀ + Sx a + b := by
    intro a b; unfold ev; rw [← add_sum_erase _ _ (mem_univ i₀)]
  have hev_y : ∀ (a : Fin 4 → ZMod p) (b : ZMod p),
      ev y (a, b) = a i₀ * y i₀ + Sy a + b := by
    intro a b; unfold ev; rw [← add_sum_erase _ _ (mem_univ i₀)]
  have hSx_upd : ∀ (a : Fin 4 → ZMod p) (t : ZMod p), Sx (Function.update a i₀ t) = Sx a := by
    intro a t
    apply sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  have hSy_upd : ∀ (a : Fin 4 → ZMod p) (t : ZMod p), Sy (Function.update a i₀ t) = Sy a := by
    intro a t
    apply sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  let e : ((Fin 4 → ZMod p) × ZMod p) ≃ ((Fin 4 → ZMod p) × ZMod p) :=
    { toFun := fun h => (Function.update h.1 i₀ (ev x h), ev y h)
      invFun := fun q =>
        let t := d⁻¹ * ((q.1 i₀ - Sx q.1) - (q.2 - Sy q.1))
        (Function.update q.1 i₀ t, q.2 - Sy q.1 - t * y i₀)
      left_inv := fun ⟨a, b⟩ => by
        let a' := Function.update a i₀ (ev x (a, b))
        have h1 : Sx a' = Sx a := hSx_upd a _
        have h2 : Sy a' = Sy a := hSy_upd a _
        have ht : d⁻¹ * ((a' i₀ - Sx a') - (ev y (a, b) - Sy a')) = a i₀ := by
          have ha' : a' i₀ = ev x (a, b) := Function.update_self i₀ _ a
          rw [ha', h1, h2, hev_x a b, hev_y a b]
          have hsub : (a i₀ * x i₀ + Sx a + b - Sx a) - (a i₀ * y i₀ + Sy a + b - Sy a) =
              d * a i₀ := by
            dsimp only [d]; ring
          rw [hsub, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
        refine Prod.ext ?_ ?_
        · funext i
          by_cases hi : i = i₀
          · subst hi
            simp only [Function.update_self]
            dsimp only [a'] at ht
            simpa only [Function.update_self] using ht
          · simp [Function.update_of_ne hi]
        · change ev y (a, b) - Sy a' -
              d⁻¹ * ((a' i₀ - Sx a') - (ev y (a, b) - Sy a')) * y i₀ = b
          rw [ht, h2, hev_y a b]
          ring
      right_inv := fun ⟨a', v⟩ => by
        let t := d⁻¹ * ((a' i₀ - Sx a') - (v - Sy a'))
        let a := Function.update a' i₀ t
        let b := v - Sy a' - t * y i₀
        have h1 : Sx a = Sx a' := hSx_upd a' t
        have h2 : Sy a = Sy a' := hSy_upd a' t
        have ha : a i₀ = t := Function.update_self i₀ t a'
        have hv : ev y (a, b) = v := by
          rw [hev_y a b, ha, h2]
          dsimp only [b]; ring
        have hu : ev x (a, b) = a' i₀ := by
          rw [hev_x a b, ha, h1]
          have hmul : t * d = (a' i₀ - Sx a') - (v - Sy a') := by
            dsimp only [t]
            rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
          dsimp only [b, d] at hmul ⊢
          linear_combination hmul
        refine Prod.ext ?_ hv
        funext i
        by_cases hi : i = i₀
        · subst hi
          simp only [Function.update_self]
          exact hu
        · simp [Function.update_of_ne hi] }
  have hrew : (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h y) =
      ∑ q : (Fin 4 → ZMod p) × ZMod p,
        ((1 : ℤ) - if q.1 i₀ = 0 then (p : ℤ) else 0) *
          ((1 : ℤ) - if q.2 = 0 then (p : ℤ) else 0) := by
    refine Fintype.sum_equiv e _ _ ?_
    intro h
    simp only [I, e, Equiv.coe_fn_mk, Function.update_self]
  rw [hrew, Fintype.sum_prod_type]
  apply sum_eq_zero
  intro a' _
  dsimp only
  trans (((1 : ℤ) - if a' i₀ = 0 then (p : ℤ) else 0) *
      ∑ y : ZMod p, ((1 : ℤ) - if y = 0 then (p : ℤ) else 0))
  · symm; rw [Finset.mul_sum]
  · rw [sum_zmod_I, mul_zero]

private lemma solve_H3 :
    ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin 4 → ZMod p)),
      let D := fun h : (Fin 4 → ZMod p) × ZMod p =>
        ∑ x ∈ X, ((1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0)
      (∑ h, D h ^ 2) = (X.card : ℤ) * ((p : ℤ) ^ 5 * ((p : ℤ) - 1)) := by
  intro p _ X D
  have hexp : ∀ h : (Fin 4 → ZMod p) × ZMod p,
      D h ^ 2 = ∑ x ∈ X, ∑ y ∈ X, I h x * I h y := by
    intro h
    dsimp only [D, I, ev]
    rw [sq, sum_mul_sum]
    rfl
  simp_rw [hexp]
  rw [sum_comm]
  have hinner : ∀ x ∈ X,
      (∑ h : (Fin 4 → ZMod p) × ZMod p, ∑ y ∈ X, I h x * I h y) =
        (p : ℤ) ^ 5 * ((p : ℤ) - 1) := by
    intro x hx
    rw [sum_comm]
    rw [← add_sum_erase _ _ hx]
    have hrest : (∑ y ∈ X.erase x, ∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h y) = 0 := by
      apply sum_eq_zero
      intro y hy
      exact sum_off_diag p x y (mem_erase.mp hy).1.symm
    rw [hrest, add_zero, sum_diag p x]
  rw [sum_congr rfl hinner, sum_const, nsmul_eq_mul]

end OMA.P_Green68_R1_H2_R2_H3

theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2.H3 :=
  OMA.P_Green68_R1_H2_R2_H3.solve_H3
