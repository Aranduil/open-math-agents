import OMAStatements.S_mo_454107
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace OMA.R_mo_454107_R2

open scoped FourierTransform BigOperators
open OMA.S_mo_454107 MeasureTheory Complex Real Finset

private theorem cubic_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : SchwartzMap Plane F) :
    ∃ C : ℝ, ∀ x : Plane, (1 + ‖x‖) ^ 3 * ‖g x‖ ≤ C := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (3, 0)) (k := 3) (n := 0) le_rfl le_rfl g
  simp only [norm_iteratedFDeriv_zero] at h
  exact ⟨_, h⟩

private theorem admissible_of_schwartz (f : SchwartzMap Plane ℝ) : admissible f := by
  let g : SchwartzMap Plane ℂ := f.postcompCLM Complex.ofRealCLM
  obtain ⟨A, hA⟩ := cubic_bound f
  obtain ⟨B, hB⟩ := cubic_bound (𝓕 g)
  let C := max 1 (max A B)
  refine ⟨f.continuous, C, 1, lt_of_lt_of_le zero_lt_one (le_max_left _ _), zero_lt_one, ?_⟩
  intro x
  have bound : ∀ y : ℝ, (1 + ‖x‖) ^ 3 * y ≤ C →
      y ≤ C * (1 + ‖x‖) ^ (-(2 + (1 : ℝ))) := by
    intro y hy
    rw [show (2 : ℝ) + 1 = ↑(3 : ℕ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
    exact hy
  constructor
  · rw [← Real.norm_eq_abs]
    exact bound _ ((hA x).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · change ‖(𝓕 g) x‖ ≤ _
    exact bound _ ((hB x).trans ((le_max_right _ _).trans (le_max_right _ _)))

private theorem fourier_integral (f : Plane → ℝ) (ξ : Plane) :
    fourier f ξ = ∫ x : Plane, (f x : ℂ) *
      Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) := by
  rw [OMA.S_mo_454107.fourier, Real.fourier_eq']
  simp only [smul_eq_mul, mul_comm (Complex.exp _) _]

def H1 : Prop :=
  let b : ℝ := √3 / 2
  let R : Finset ℕ := {0, 1, 3, 4, 7, 9}
  let Pc : ℕ → ℂ := fun | 0 => 5 | 1 => -1+2*I*b | 2 => 1+2*I*b | 3 => -2 | 4 => -1/2+I*b | 5 => -1-2*I*b | 6 => 1 | _ => 0
  let u (n j : ℕ) (t : ℝ) : ℂ := -2*(π:ℂ)^2*Complex.exp (-I*π*t*n)*∑ l ∈ Icc (j+1) 6, ((l:ℂ)/6-t)*Pc l*Complex.exp (I*π*(l:ℂ)/6*n)
  let v (n j : ℕ) (t : ℝ) : ℂ := 2*I*π*Complex.exp (-I*π*t*n)*∑ l ∈ Icc (j+1) 6, Pc l*Complex.exp (I*π*(l:ℂ)/6*n)
  let D (p : ℝ×ℝ×ℝ×(ℕ→ℝ×ℝ)) (j : ℕ) (t : ℝ) : ℂ :=
    (p.2.1:ℂ)*u 0 j t + (p.2.2.1:ℂ)*v 0 j t + ∑' n : {n:ℕ // 0<n ∧ n%12 ∈ R}, (((p.2.2.2 n.1).1:ℂ)*u n.1 j t + ((p.2.2.2 n.1).2:ℂ)*v n.1 j t)
  let F (g : ℝ→ℂ) (p : ℝ×ℝ×ℝ×(ℕ→ℝ×ℝ)) : ℝ :=
    ((p.1:ℂ)*(Pc 0*g 0 + ∑ j ∈ Icc 1 6, 2*Pc j*g ((j:ℝ)/6)) + ∑ j ∈ range 6, ∫ t in (j:ℝ)/6..((j:ℝ)+1)/6, D p j t * g t).re
  let km (s t : ℝ) : ℂ := (I/((b:ℂ)*((t:ℂ)+I*(2/5:ℂ))))*Complex.exp (I*π*(-(4/3:ℂ)/((t:ℂ)+I*(2/5:ℂ))-I*(2/5:ℂ))*s)
  let Hf (p q : ℝ×ℝ×ℝ×(ℕ→ℝ×ℝ)) (s : ℝ) : ℝ := F (fun t => Complex.exp (I*π*t*s)) p + F (km s) q
  ∀ p q : ℝ×ℝ×ℝ×(ℕ→ℝ×ℝ),
    Summable (fun n => |(p.2.2.2 n).1| + |(p.2.2.2 n).2|) →
    Summable (fun n => |(q.2.2.2 n).1| + |(q.2.2.2 n).2|) →
    (∀ n : ℕ, 0 < n → n % 12 ∈ R → Hf p q n = 0 ∧ Hf q p n = 0) →
    0 < Hf q p 0 → (∀ s, 1 ≤ s → Hf p q s ≤ 0) → (∀ s, 0 ≤ s → 0 ≤ Hf q p s) →
    ∃ f : SchwartzMap Plane ℝ,
      let Ff := fun ξ : Plane => ∫ x : Plane, (f x : ℂ) * Complex.exp (((-2 * π * inner ℝ x ξ : ℝ) : ℂ) * I)
      (∀ x y : Plane, ‖x‖ = ‖y‖ → f x = f y) ∧ Ff 0 = 1 ∧ f 0 = 2 / √3 ∧
      (∀ ξ, (Ff ξ).im = 0 ∧ 0 ≤ (Ff ξ).re) ∧ (∀ x : Plane, 1 ≤ ‖x‖ → f x ≤ 0)

def H2 : Prop :=
  let b : ℝ := √3 / 2
  let R : Finset ℕ := {0, 1, 3, 4, 7, 9}
  let Pc : ℕ → ℂ := fun | 0 => 5 | 1 => -1+2*I*b | 2 => 1+2*I*b | 3 => -2 | 4 => -1/2+I*b | 5 => -1-2*I*b | 6 => 1 | _ => 0
  let u (n j : ℕ) (t : ℝ) : ℂ := -2*(π:ℂ)^2*Complex.exp (-I*π*t*n)*∑ l ∈ Icc (j+1) 6, ((l:ℂ)/6-t)*Pc l*Complex.exp (I*π*(l:ℂ)/6*n)
  let v (n j : ℕ) (t : ℝ) : ℂ := 2*I*π*Complex.exp (-I*π*t*n)*∑ l ∈ Icc (j+1) 6, Pc l*Complex.exp (I*π*(l:ℂ)/6*n)
  let D (p : ℝ×ℝ×ℝ×(ℕ→ℝ×ℝ)) (j : ℕ) (t : ℝ) : ℂ :=
    (p.2.1:ℂ)*u 0 j t + (p.2.2.1:ℂ)*v 0 j t + ∑' n : {n:ℕ // 0<n ∧ n%12 ∈ R}, (((p.2.2.2 n.1).1:ℂ)*u n.1 j t + ((p.2.2.2 n.1).2:ℂ)*v n.1 j t)
  let F (g : ℝ→ℂ) (p : ℝ×ℝ×ℝ×(ℕ→ℝ×ℝ)) : ℝ :=
    ((p.1:ℂ)*(Pc 0*g 0 + ∑ j ∈ Icc 1 6, 2*Pc j*g ((j:ℝ)/6)) + ∑ j ∈ range 6, ∫ t in (j:ℝ)/6..((j:ℝ)+1)/6, D p j t * g t).re
  let km (s t : ℝ) : ℂ := (I/((b:ℂ)*((t:ℂ)+I*(2/5:ℂ))))*Complex.exp (I*π*(-(4/3:ℂ)/((t:ℂ)+I*(2/5:ℂ))-I*(2/5:ℂ))*s)
  let Hf (p q : ℝ×ℝ×ℝ×(ℕ→ℝ×ℝ)) (s : ℝ) : ℝ := F (fun t => Complex.exp (I*π*t*s)) p + F (km s) q
  ∃ p q : ℝ×ℝ×ℝ×(ℕ→ℝ×ℝ),
    Summable (fun n => |(p.2.2.2 n).1| + |(p.2.2.2 n).2|) ∧
    Summable (fun n => |(q.2.2.2 n).1| + |(q.2.2.2 n).2|) ∧
    (∀ n : ℕ, 0 < n → n % 12 ∈ R → Hf p q n = 0 ∧ Hf q p n = 0) ∧
    0 < Hf q p 0 ∧ (∀ s, 1 ≤ s → Hf p q s ≤ 0) ∧ (∀ s, 0 ≤ s → 0 ≤ Hf q p s)

theorem main : H1 → H2 → type_of% @OMA.S_mo_454107.main := by
  intro h1 h2
  obtain ⟨p, q, hs1, hs2, hzero, hpos, hneg, hnonneg⟩ := h2
  obtain ⟨f, hr, hF, hf, hp, hn⟩ := h1 p q hs1 hs2 hzero hpos hneg hnonneg
  refine ⟨f, admissible_of_schwartz f, hr, hn, ?_, ?_, hf⟩
  · intro ξ
    rw [fourier_integral]
    exact hp ξ
  · rw [fourier_integral]
    exact hF

end OMA.R_mo_454107_R2
