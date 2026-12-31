import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proof of `HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2`.

Establishes the uniform `O(1)` bound on the 2D strictly interior ternary discrete Fourier sum
for every surviving residue class `r : ZMod W` by:
1. Proving exact 2D discrete Fourier inversion on `S ⊆ Ioc 0 N`, removing the `ξ₁ = 0` and
   `ξ₂ = 0` boundary terms by inclusion-exclusion.
2. Proving Chebyshev's linear upper bound `∑_{1 ≤ n ≤ M} Λ n ≤ 6 * M` via Kummer's carry formula
   for `Nat.choose (2 * m) m`.
3. Proving a self-contained `d`-dimensional Selberg upper-bound sieve (`d = 2, 3`) for admissible
   linear shift tuples `∏_{c ∈ shifts} (n + c)` on `B`-coprime squarefree moduli `e ≤ z`,
   yielding `O(N / (log N)^d)` prime-pair and prime-triple counts and hence `O(N)` bounds on
   2-fold and 3-fold shifted von Mangoldt correlations.
4. Combining the physical-space correlation bounds with 2D Fourier inversion to obtain an explicit
   constant `C > 0` independent of `N`.
-/

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Classical

/- Section 1: Exact 2D Discrete Fourier Inversion on `Ioc 0 N` -/

private lemma conj_exp_two_pi_I (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) := by
  have h1 : (2 * Real.pi * Complex.I * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : -(2 * Real.pi * Complex.I * (θ : ℂ)) = ((-(2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  conv_lhs => rw [h1]
  conv_rhs => rw [h2]
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  ring

private lemma exp_two_pi_I_int (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
  have h1 : 2 * Real.pi * Complex.I * (k : ℂ) = ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_mul_I]
  have hcos : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := Real.cos_int_mul_two_pi k
  have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    simpa [Real.sin_zero] using Real.sin_int_mul_two_pi_sub (0 : ℝ) k
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  simp

private lemma exp_two_pi_I_ne_one_of_abs_lt_one {r : ℝ} (hr0 : r ≠ 0) (hr1 : |r| < 1) :
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) ≠ 1 := by
  intro heq
  have h1 : 2 * Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_mul_I] at heq
  have hre : (Complex.cos ((2 * Real.pi * r : ℝ) : ℂ) +
      Complex.sin ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I).re = (1 : ℂ).re :=
    congrArg Complex.re heq
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re] at hre
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hre
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hrk : r = (k : ℝ) := by
    have : (k : ℝ) * (2 * Real.pi) = r * (2 * Real.pi) := by linarith
    exact (mul_right_cancel₀ h2pi.ne' this).symm
  rw [hrk] at hr0 hr1
  have hk0 : k ≠ 0 := by
    intro h; subst h; simp at hr0
  have habs : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    exact_mod_cast this
  linarith

private lemma sum_geom_exp_orthog {N a b : ℕ} (ha : a ∈ Ioc 0 N) (hb : b ∈ Ioc 0 N) :
    (∑ ξ ∈ range (N + 1),
      Complex.exp (2 * Real.pi * Complex.I * (((ξ : ℂ) * ((a : ℂ) - (b : ℂ))) / ((N + 1 : ℕ) : ℂ)))) =
      if a = b then ((N + 1 : ℕ) : ℂ) else 0 := by
  have hN1 : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((a : ℂ) - (b : ℂ)) / ((N + 1 : ℕ) : ℂ)))
  have hterm : ∀ ξ : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (((ξ : ℂ) * ((a : ℂ) - (b : ℂ))) / ((N + 1 : ℕ) : ℂ))) =
        ω ^ ξ := by
    intro ξ
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  by_cases hab : a = b
  · subst hab
    have hω : ω = 1 := by simp [ω]
    simp [hω]
  · rw [if_neg hab]
    have hω_ne : ω ≠ 1 := by
      have hcast : ((a : ℂ) - (b : ℂ)) / ((N + 1 : ℕ) : ℂ) =
          ((((a : ℝ) - (b : ℝ)) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      change Complex.exp (2 * Real.pi * Complex.I * (((a : ℂ) - (b : ℂ)) / ((N + 1 : ℕ) : ℂ))) ≠ 1
      rw [hcast]
      apply exp_two_pi_I_ne_one_of_abs_lt_one
      · have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        have hsub : (a : ℝ) - (b : ℝ) ≠ 0 := by
          intro h
          apply hab
          exact_mod_cast sub_eq_zero.mp h
        exact div_ne_zero hsub hpos.ne'
      · have ha1' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (mem_Ioc.mp ha).1
        have ha2' : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast (mem_Ioc.mp ha).2
        have hb1' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (mem_Ioc.mp hb).1
        have hb2' : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast (mem_Ioc.mp hb).2
        have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        rw [abs_div, abs_of_pos hpos, div_lt_one hpos, abs_lt]
        push_cast
        constructor <;> linarith
    have hpow : ω ^ (N + 1) = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have harg : ((N + 1 : ℕ) : ℂ) *
          (2 * Real.pi * Complex.I * (((a : ℂ) - (b : ℂ)) / ((N + 1 : ℕ) : ℂ))) =
          2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) := by
        push_cast
        field_simp [hN1]
      rw [harg]
      exact exp_two_pi_I_int ((a : ℤ) - (b : ℤ))
    have hgeom : (∑ ξ ∈ range (N + 1), ω ^ ξ) * (ω - 1) = ω ^ (N + 1) - 1 :=
      geom_sum_mul ω (N + 1)
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)

private lemma fourier_1d_orthog (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Ioc 0 N) (f g : ℕ → ℝ) :
    let F : (ℕ → ℝ) → ℕ → ℂ := fun h ξ =>
      ∑ n ∈ S, (h n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
    (∑ ξ ∈ range (N + 1), F f ξ * starRingEnd ℂ (F g ξ)) =
      ((N + 1 : ℕ) : ℂ) * ∑ n ∈ S, ((f n * g n : ℝ) : ℂ) := by
  intro F
  have hconj : ∀ ξ : ℕ, starRingEnd ℂ (F g ξ) =
      ∑ n ∈ S, (g n : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) := by
    intro ξ
    simp only [F, map_sum, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    have hreal : ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)) =
        (((ξ : ℝ) * (n : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hreal, conj_exp_two_pi_I]
  simp_rw [hconj, F, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∀ a ∈ S,
      (∑ ξ ∈ range (N + 1), ∑ b ∈ S,
        (f a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (a : ℂ) / ((N + 1 : ℕ) : ℂ))) *
        ((g b : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * ((ξ : ℂ) * (b : ℂ) / ((N + 1 : ℕ) : ℂ)))))) =
      ∑ b ∈ S, ((f a : ℂ) * (g b : ℂ)) *
        ∑ ξ ∈ range (N + 1),
          Complex.exp (2 * Real.pi * Complex.I * (((ξ : ℂ) * ((a : ℂ) - (b : ℂ))) / ((N + 1 : ℕ) : ℂ))) := by
    intro a _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    let ea := Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (a : ℂ) / ((N + 1 : ℕ) : ℂ)))
    let eb := Complex.exp (-(2 * Real.pi * Complex.I * ((ξ : ℂ) * (b : ℂ) / ((N + 1 : ℕ) : ℂ))))
    have hexp : ea * eb =
        Complex.exp (2 * Real.pi * Complex.I * (((ξ : ℂ) * ((a : ℂ) - (b : ℂ))) / ((N + 1 : ℕ) : ℂ))) := by
      dsimp only [ea, eb]
      rw [← Complex.exp_add]
      congr 1
      ring
    change (f a : ℂ) * ea * ((g b : ℂ) * eb) = _
    calc
      (f a : ℂ) * ea * ((g b : ℂ) * eb) = ((f a : ℂ) * (g b : ℂ)) * (ea * eb) := by ring
      _ = _ := by rw [hexp]
  rw [Finset.sum_congr rfl hswap]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hinner :
      (∑ b ∈ S, ((f a : ℂ) * (g b : ℂ)) *
        ∑ ξ ∈ range (N + 1),
          Complex.exp (2 * Real.pi * Complex.I * (((ξ : ℂ) * ((a : ℂ) - (b : ℂ))) / ((N + 1 : ℕ) : ℂ)))) =
      ∑ b ∈ S, if a = b then ((f a : ℂ) * (g b : ℂ)) * ((N + 1 : ℕ) : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [sum_geom_exp_orthog (hS ha) (hS hb)]
    split_ifs <;> ring
  rw [hinner, Finset.sum_ite_eq S a]
  simp only [ha, ↓reduceIte, Complex.ofReal_mul]
  ring

private lemma fourier_2d_full (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Ioc 0 N) (f₁ f₂ f₃ : ℕ → ℝ) :
    let F : (ℕ → ℝ) → ℕ → ℂ := fun h ξ =>
      ∑ n ∈ S, (h n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
    (∑ ξ₁ ∈ range (N + 1), ∑ ξ₂ ∈ range (N + 1),
      F f₁ ξ₁ * F f₂ ξ₂ * starRingEnd ℂ (F f₃ (ξ₁ + ξ₂))) =
      ((N + 1 : ℕ) : ℂ) ^ 2 * ∑ n ∈ S, ((f₁ n * f₂ n * f₃ n : ℝ) : ℂ) := by
  intro F
  have hconj : ∀ ξ₁ ξ₂ : ℕ, starRingEnd ℂ (F f₃ (ξ₁ + ξ₂)) =
      ∑ n ∈ S, (f₃ n : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) := by
    intro ξ₁ ξ₂
    simp only [F, map_sum, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    have hξ : ((ξ₁ + ξ₂ : ℕ) : ℂ) = (ξ₁ : ℂ) + (ξ₂ : ℂ) := Nat.cast_add ξ₁ ξ₂
    rw [hξ]
    have hreal : (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)) =
        ((((ξ₁ : ℝ) + (ξ₂ : ℝ)) * (n : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
    have harg : 2 * Real.pi * Complex.I * (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)) =
        2 * Real.pi * Complex.I * ((((ξ₁ : ℝ) + (ξ₂ : ℝ)) * (n : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [hreal]
    rw [harg, conj_exp_two_pi_I, ← harg]
  have hinner : ∀ ξ₁ : ℕ,
      (∑ ξ₂ ∈ range (N + 1), F f₁ ξ₁ * F f₂ ξ₂ * starRingEnd ℂ (F f₃ (ξ₁ + ξ₂))) =
      ((N + 1 : ℕ) : ℂ) * F f₁ ξ₁ *
        ∑ n ∈ S, ((f₂ n * f₃ n : ℝ) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) := by
    intro ξ₁
    have hpull :
        (∑ ξ₂ ∈ range (N + 1), F f₁ ξ₁ * F f₂ ξ₂ * starRingEnd ℂ (F f₃ (ξ₁ + ξ₂))) =
        F f₁ ξ₁ * ∑ ξ₂ ∈ range (N + 1), F f₂ ξ₂ * starRingEnd ℂ (F f₃ (ξ₁ + ξ₂)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ₂ _ => by ring
    rw [hpull]
    have h2 :
        (∑ ξ₂ ∈ range (N + 1), F f₂ ξ₂ * starRingEnd ℂ (F f₃ (ξ₁ + ξ₂))) =
        ((N + 1 : ℕ) : ℂ) *
          ∑ n ∈ S, ((f₂ n * f₃ n : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) := by
      simp_rw [hconj, F, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hsw : ∀ a ∈ S,
          (∑ ξ₂ ∈ range (N + 1), ∑ b ∈ S,
            (f₂ a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * (a : ℂ) / ((N + 1 : ℕ) : ℂ))) *
            ((f₃ b : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (b : ℂ) / ((N + 1 : ℕ) : ℂ)))))) =
          ∑ b ∈ S,
            ((f₂ a : ℂ) * (f₃ b : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (b : ℂ) / ((N + 1 : ℕ) : ℂ))))) *
            ∑ ξ₂ ∈ range (N + 1),
              Complex.exp (2 * Real.pi * Complex.I * (((ξ₂ : ℂ) * ((a : ℂ) - (b : ℂ))) / ((N + 1 : ℕ) : ℂ))) := by
        intro a _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ₂ _ => ?_
        let ea := Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * (a : ℂ) / ((N + 1 : ℕ) : ℂ)))
        let eb := Complex.exp (-(2 * Real.pi * Complex.I * (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (b : ℂ) / ((N + 1 : ℕ) : ℂ))))
        let ec := Complex.exp (-(2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (b : ℂ) / ((N + 1 : ℕ) : ℂ))))
        let ed := Complex.exp (2 * Real.pi * Complex.I * (((ξ₂ : ℂ) * ((a : ℂ) - (b : ℂ))) / ((N + 1 : ℕ) : ℂ)))
        have hexp : ea * eb = ec * ed := by
          dsimp only [ea, eb, ec, ed]
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          ring
        change (f₂ a : ℂ) * ea * ((f₃ b : ℂ) * eb) = (f₂ a : ℂ) * (f₃ b : ℂ) * ec * ed
        calc
          (f₂ a : ℂ) * ea * ((f₃ b : ℂ) * eb) = ((f₂ a : ℂ) * (f₃ b : ℂ)) * (ea * eb) := by ring
          _ = ((f₂ a : ℂ) * (f₃ b : ℂ)) * (ec * ed) := by rw [hexp]
          _ = (f₂ a : ℂ) * (f₃ b : ℂ) * ec * ed := by ring
      rw [Finset.sum_congr rfl hsw]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hev :
          (∑ b ∈ S,
            ((f₂ a : ℂ) * (f₃ b : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (b : ℂ) / ((N + 1 : ℕ) : ℂ))))) *
            ∑ ξ₂ ∈ range (N + 1),
              Complex.exp (2 * Real.pi * Complex.I * (((ξ₂ : ℂ) * ((a : ℂ) - (b : ℂ))) / ((N + 1 : ℕ) : ℂ)))) =
          ∑ b ∈ S, if a = b then
            ((f₂ a : ℂ) * (f₃ b : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (b : ℂ) / ((N + 1 : ℕ) : ℂ))))) *
              ((N + 1 : ℕ) : ℂ)
            else 0 := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [sum_geom_exp_orthog (hS ha) (hS hb)]
        split_ifs <;> ring
      rw [hev, Finset.sum_ite_eq S a]
      simp only [ha, ↓reduceIte, Complex.ofReal_mul]
      ring
    rw [h2]
    ring
  simp_rw [hinner]
  have houter :
      (∑ ξ₁ ∈ range (N + 1), ((N + 1 : ℕ) : ℂ) * F f₁ ξ₁ *
        ∑ n ∈ S, ((f₂ n * f₃ n : ℝ) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))) =
      ((N + 1 : ℕ) : ℂ) * ∑ ξ₁ ∈ range (N + 1), F f₁ ξ₁ * starRingEnd ℂ (F (fun n => f₂ n * f₃ n) ξ₁) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ₁ _ => ?_
    have hc : starRingEnd ℂ (F (fun n => f₂ n * f₃ n) ξ₁) =
        ∑ n ∈ S, ((f₂ n * f₃ n : ℝ) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) := by
      simp only [F, map_sum, map_mul, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1
      have hreal : ((ξ₁ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)) =
          (((ξ₁ : ℝ) * (n : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hreal, conj_exp_two_pi_I]
    rw [hc]
    ring
  rw [houter, fourier_1d_orthog N S hS f₁ (fun n => f₂ n * f₃ n)]
  have hEq : (∑ n ∈ S, ((f₁ n * (f₂ n * f₃ n) : ℝ) : ℂ)) =
      ∑ n ∈ S, ((f₁ n * f₂ n * f₃ n : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun n _ => by congr 1; ring
  rw [hEq]
  ring

private lemma fourier_2d_interior (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Ioc 0 N) (f₁ f₂ f₃ : ℕ → ℝ) :
    let F : (ℕ → ℝ) → ℕ → ℂ := fun h ξ =>
      ∑ n ∈ S, (h n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
    (∑ ξ₁ ∈ Ico 1 (N + 1), ∑ ξ₂ ∈ Ico 1 (N + 1),
      F f₁ ξ₁ * F f₂ ξ₂ * starRingEnd ℂ (F f₃ (ξ₁ + ξ₂))) =
      ((((N + 1 : ℕ) : ℝ) ^ 2 * (∑ n ∈ S, f₁ n * f₂ n * f₃ n) -
        ((N + 1 : ℕ) : ℝ) * (∑ n ∈ S, f₁ n) * (∑ n ∈ S, f₂ n * f₃ n) -
        ((N + 1 : ℕ) : ℝ) * (∑ n ∈ S, f₂ n) * (∑ n ∈ S, f₁ n * f₃ n) +
        (∑ n ∈ S, f₁ n) * (∑ n ∈ S, f₂ n) * (∑ n ∈ S, f₃ n) : ℝ) : ℂ) := by
  intro F
  have hrange : range (N + 1) = insert 0 (Ico 1 (N + 1)) := by
    ext x
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  have h0_not : (0 : ℕ) ∉ Ico 1 (N + 1) := by simp
  have hF0 : ∀ h : ℕ → ℝ, F h 0 = ((∑ n ∈ S, h n : ℝ) : ℂ) := by
    intro h
    simp [F]
  have hfull := fourier_2d_full N S hS f₁ f₂ f₃
  have hsplit :
      (∑ ξ₁ ∈ range (N + 1), ∑ ξ₂ ∈ range (N + 1),
        F f₁ ξ₁ * F f₂ ξ₂ * starRingEnd ℂ (F f₃ (ξ₁ + ξ₂))) =
      F f₁ 0 * F f₂ 0 * starRingEnd ℂ (F f₃ 0) +
      (∑ ξ₂ ∈ Ico 1 (N + 1), F f₁ 0 * F f₂ ξ₂ * starRingEnd ℂ (F f₃ ξ₂)) +
      (∑ ξ₁ ∈ Ico 1 (N + 1), F f₁ ξ₁ * F f₂ 0 * starRingEnd ℂ (F f₃ ξ₁)) +
      (∑ ξ₁ ∈ Ico 1 (N + 1), ∑ ξ₂ ∈ Ico 1 (N + 1),
        F f₁ ξ₁ * F f₂ ξ₂ * starRingEnd ℂ (F f₃ (ξ₁ + ξ₂))) := by
    nth_rw 1 [hrange]
    rw [Finset.sum_insert h0_not]
    have hfirst :
        (∑ ξ₂ ∈ range (N + 1), F f₁ 0 * F f₂ ξ₂ * starRingEnd ℂ (F f₃ (0 + ξ₂))) =
        F f₁ 0 * F f₂ 0 * starRingEnd ℂ (F f₃ 0) +
        ∑ ξ₂ ∈ Ico 1 (N + 1), F f₁ 0 * F f₂ ξ₂ * starRingEnd ℂ (F f₃ ξ₂) := by
      rw [hrange, Finset.sum_insert h0_not]
      simp only [zero_add]
    have hrest :
        (∑ ξ₁ ∈ Ico 1 (N + 1), ∑ ξ₂ ∈ range (N + 1),
          F f₁ ξ₁ * F f₂ ξ₂ * starRingEnd ℂ (F f₃ (ξ₁ + ξ₂))) =
        (∑ ξ₁ ∈ Ico 1 (N + 1), F f₁ ξ₁ * F f₂ 0 * starRingEnd ℂ (F f₃ ξ₁)) +
        ∑ ξ₁ ∈ Ico 1 (N + 1), ∑ ξ₂ ∈ Ico 1 (N + 1),
          F f₁ ξ₁ * F f₂ ξ₂ * starRingEnd ℂ (F f₃ (ξ₁ + ξ₂)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ξ₁ _ => ?_
      rw [hrange, Finset.sum_insert h0_not, Nat.add_zero]
    rw [hfirst, hrest]
    ring
  have hb1 :
      F f₁ 0 * F f₂ 0 * starRingEnd ℂ (F f₃ 0) +
      (∑ ξ₂ ∈ Ico 1 (N + 1), F f₁ 0 * F f₂ ξ₂ * starRingEnd ℂ (F f₃ ξ₂)) =
      ((N + 1 : ℕ) : ℂ) * ((∑ n ∈ S, f₁ n : ℝ) : ℂ) * ((∑ n ∈ S, f₂ n * f₃ n : ℝ) : ℂ) := by
    have hcomb :
        F f₁ 0 * F f₂ 0 * starRingEnd ℂ (F f₃ 0) +
        (∑ ξ₂ ∈ Ico 1 (N + 1), F f₁ 0 * F f₂ ξ₂ * starRingEnd ℂ (F f₃ ξ₂)) =
        F f₁ 0 * ∑ ξ₂ ∈ range (N + 1), F f₂ ξ₂ * starRingEnd ℂ (F f₃ ξ₂) := by
      rw [hrange, Finset.sum_insert h0_not, mul_add]
      refine congrArg₂ (· + ·) (by ring) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ₂ _ => by ring
    rw [hcomb, fourier_1d_orthog N S hS f₂ f₃, hF0]
    simp only [Complex.ofReal_sum]
    ring
  have hb2 :
      F f₁ 0 * F f₂ 0 * starRingEnd ℂ (F f₃ 0) +
      (∑ ξ₁ ∈ Ico 1 (N + 1), F f₁ ξ₁ * F f₂ 0 * starRingEnd ℂ (F f₃ ξ₁)) =
      ((N + 1 : ℕ) : ℂ) * ((∑ n ∈ S, f₂ n : ℝ) : ℂ) * ((∑ n ∈ S, f₁ n * f₃ n : ℝ) : ℂ) := by
    have hcomb :
        F f₁ 0 * F f₂ 0 * starRingEnd ℂ (F f₃ 0) +
        (∑ ξ₁ ∈ Ico 1 (N + 1), F f₁ ξ₁ * F f₂ 0 * starRingEnd ℂ (F f₃ ξ₁)) =
        F f₂ 0 * ∑ ξ₁ ∈ range (N + 1), F f₁ ξ₁ * starRingEnd ℂ (F f₃ ξ₁) := by
      rw [hrange, Finset.sum_insert h0_not, mul_add]
      refine congrArg₂ (· + ·) (by ring) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ₁ _ => by ring
    rw [hcomb, fourier_1d_orthog N S hS f₁ f₃, hF0]
    simp only [Complex.ofReal_sum]
    ring
  have h00 :
      F f₁ 0 * F f₂ 0 * starRingEnd ℂ (F f₃ 0) =
      ((∑ n ∈ S, f₁ n : ℝ) : ℂ) * ((∑ n ∈ S, f₂ n : ℝ) : ℂ) * ((∑ n ∈ S, f₃ n : ℝ) : ℂ) := by
    rw [hF0, hF0, hF0, Complex.conj_ofReal]
  have hfull' :
      (∑ ξ₁ ∈ range (N + 1), ∑ ξ₂ ∈ range (N + 1),
        F f₁ ξ₁ * F f₂ ξ₂ * starRingEnd ℂ (F f₃ (ξ₁ + ξ₂))) =
      ((N + 1 : ℕ) : ℂ) ^ 2 * ((∑ n ∈ S, f₁ n * f₂ n * f₃ n : ℝ) : ℂ) := by
    rw [hfull, Complex.ofReal_sum]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  linear_combination hfull' - hsplit - hb1 - hb2 + h00

/- Section 2: Elementary Chebyshev Upper Bound `∑_{1 ≤ n ≤ M} Λ n ≤ 6 * M` -/

private lemma isPrimePow_eq_minFac_pow {n : ℕ} (hn : IsPrimePow n) :
    n = n.minFac ^ (n.factorization n.minFac) ∧ n.minFac.Prime ∧ 1 ≤ n.factorization n.minFac := by
  rcases (isPrimePow_nat_iff n).mp hn with ⟨p, k, hp, hk, rfl⟩
  have hmin : (p ^ k).minFac = p := by
    have hne : p ^ k ≠ 1 := by
      have := Nat.one_lt_pow hk.ne' hp.one_lt
      omega
    have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime hne
    have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd _
    exact (Nat.dvd_prime hp).mp (hmp.dvd_of_dvd_pow hdvd) |>.resolve_left hmp.ne_one
  rw [hmin, hp.factorization_pow, Finsupp.single_eq_same]
  exact ⟨rfl, hp, hk⟩

private lemma chebyshev_dyadic (m : ℕ) :
    ∑ n ∈ Ioc m (2 * m), Λ n ≤ 2 * (m : ℝ) := by
  by_cases hm : m = 0
  · subst hm; simp
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  set S := (Ioc m (2 * m)).filter IsPrimePow
  have hsum_eq : ∑ n ∈ Ioc m (2 * m), Λ n = ∑ n ∈ S, Real.log (n.minFac : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ArithmeticFunction.vonMangoldt_apply]
  rw [hsum_eq]
  set P := (Icc 1 (2 * m)).filter Nat.Prime
  have hmaps : ∀ n ∈ S, n.minFac ∈ P := by
    intro n hn
    obtain ⟨hI, hpp⟩ := mem_filter.mp hn
    have ⟨_, hmp, _⟩ := isPrimePow_eq_minFac_pow hpp
    have hn_pos : 0 < n := lt_trans hmpos (mem_Ioc.mp hI).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hmp.pos,
      (Nat.le_of_dvd hn_pos (Nat.minFac_dvd n)).trans (mem_Ioc.mp hI).2⟩, hmp⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ p ∈ P,
      (∑ n ∈ S.filter (fun n => n.minFac = p), Real.log (n.minFac : ℝ)) ≤
        (((Nat.choose (2 * m) m).factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    intro p hpP
    have hp : p.Prime := (mem_filter.mp hpP).2
    have hconst : (∑ n ∈ S.filter (fun n => n.minFac = p), Real.log (n.minFac : ℝ)) =
        ((S.filter (fun n => n.minFac = p)).card : ℝ) * Real.log (p : ℝ) := by
      rw [Finset.sum_congr rfl (fun n hn => by rw [(mem_filter.mp hn).2]), Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
    norm_cast
    let b := Nat.log p (2 * m) + 1
    have hch : (Nat.choose (2 * m) m).factorization p =
        ((Ico 1 b).filter (fun i => p ^ i ≤ m % p ^ i + m % p ^ i)).card := by
      have h2m : 2 * m = m + m := by omega
      rw [h2m]
      exact Nat.factorization_choose' hp (by rw [← two_mul]; omega : Nat.log p (m + m) < b)
    rw [hch]
    refine Finset.card_le_card_of_injOn (fun n => n.factorization p) ?_ ?_
    · intro n hn
      obtain ⟨hnS, hmin⟩ := mem_filter.mp hn
      obtain ⟨hI, hpp⟩ := mem_filter.mp hnS
      obtain ⟨heq, _, hge1⟩ := isPrimePow_eq_minFac_pow hpp
      rw [hmin] at heq hge1
      have hpow_lo : m < p ^ (n.factorization p) := by rw [← heq]; exact (mem_Ioc.mp hI).1
      have hpow_hi : p ^ (n.factorization p) ≤ 2 * m := by rw [← heq]; exact (mem_Ioc.mp hI).2
      have hlog_le : n.factorization p ≤ Nat.log p (2 * m) :=
        Nat.le_log_of_pow_le hp.one_lt hpow_hi
      have hmod : m % p ^ (n.factorization p) = m := Nat.mod_eq_of_lt hpow_lo
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hge1, by dsimp only; omega⟩, by dsimp only; rw [hmod]; omega⟩
    · intro n₁ hn₁ n₂ hn₂ hfeq
      dsimp only at hfeq
      obtain ⟨hn₁S, hmin₁⟩ := mem_filter.mp hn₁
      obtain ⟨hn₂S, hmin₂⟩ := mem_filter.mp hn₂
      obtain ⟨heq₁, _, _⟩ := isPrimePow_eq_minFac_pow (mem_filter.mp hn₁S).2
      obtain ⟨heq₂, _, _⟩ := isPrimePow_eq_minFac_pow (mem_filter.mp hn₂S).2
      rw [hmin₁] at heq₁
      rw [hmin₂] at heq₂
      rw [heq₁, heq₂, hfeq]
  have hsum_le :
      (∑ p ∈ P, ∑ n ∈ S.filter (fun n => n.minFac = p), Real.log (n.minFac : ℝ)) ≤
        ∑ p ∈ (Nat.choose (2 * m) m).primeFactors,
          (((Nat.choose (2 * m) m).factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    calc
      (∑ p ∈ P, ∑ n ∈ S.filter (fun n => n.minFac = p), Real.log (n.minFac : ℝ))
          ≤ ∑ p ∈ P, (((Nat.choose (2 * m) m).factorization p : ℕ) : ℝ) * Real.log (p : ℝ) :=
            Finset.sum_le_sum hfiber
      _ = ∑ p ∈ P.filter (fun p => p ∈ (Nat.choose (2 * m) m).primeFactors),
            (((Nat.choose (2 * m) m).factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
            conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hpf : p ∈ (Nat.choose (2 * m) m).primeFactors
            · simp [hpf]
            · rw [if_neg hpf]
              have hz : (Nat.choose (2 * m) m).factorization p = 0 :=
                Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpf)
              simp [hz]
      _ ≤ ∑ p ∈ (Nat.choose (2 * m) m).primeFactors,
            (((Nat.choose (2 * m) m).factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2) ?_
            intro p hp _
            have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
            exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
  have hlog_ch :
      (∑ p ∈ (Nat.choose (2 * m) m).primeFactors,
        (((Nat.choose (2 * m) m).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) =
        Real.log ((Nat.choose (2 * m) m : ℕ) : ℝ) := by
    have hch_pos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
    have hprod : ∏ p ∈ (Nat.choose (2 * m) m).primeFactors,
        p ^ ((Nat.choose (2 * m) m).factorization p) = Nat.choose (2 * m) m :=
      Nat.prod_factorization_pow_eq_self hch_pos.ne'
    have hcast : ((Nat.choose (2 * m) m : ℕ) : ℝ) =
        ∏ p ∈ (Nat.choose (2 * m) m).primeFactors,
          (p : ℝ) ^ ((Nat.choose (2 * m) m).factorization p) := by
      conv_lhs => rw [← hprod]
      push_cast
      rfl
    rw [hcast, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => (Real.log_pow (p : ℝ) _).symm
    · intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hpp.ne_zero)
  have hch_bound : Real.log ((Nat.choose (2 * m) m : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    have hch_pos : (0 : ℝ) < ((Nat.choose (2 * m) m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)
    have hle : ((Nat.choose (2 * m) m : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
      exact_mod_cast Nat.choose_le_two_pow (2 * m) m
    calc
      Real.log ((Nat.choose (2 * m) m : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 * m)) :=
        Real.log_le_log hch_pos hle
      _ = ((2 * m : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * m)
      _ ≤ ((2 * m : ℕ) : ℝ) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = 2 * (m : ℝ) := by push_cast; ring
  linarith

private lemma chebyshev_upper (M : ℕ) :
    ∑ n ∈ Icc 1 M, Λ n ≤ 6 * (M : ℝ) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    rcases M with _ | _ | M'
    · simp
    · simp [ArithmeticFunction.vonMangoldt_apply_one]
    · set n := M' + 2
      set k := (n + 1) / 2
      have hk_lt : k < n := by omega
      have hsub : Icc 1 n ⊆ Icc 1 k ∪ Ioc k (2 * k) := by
        intro x hx
        obtain ⟨h1, h2⟩ := mem_Icc.mp hx
        rw [mem_union, mem_Icc, mem_Ioc]
        omega
      have hdisj : Disjoint (Icc 1 k) (Ioc k (2 * k)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have := (mem_Icc.mp hx1).2
        have := (mem_Ioc.mp hx2).1
        omega
      have h1 : ∑ x ∈ Icc 1 n, Λ x ≤ (∑ x ∈ Icc 1 k, Λ x) + ∑ x ∈ Ioc k (2 * k), Λ x := by
        rw [← Finset.sum_union hdisj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have hih : ∑ x ∈ Icc 1 k, Λ x ≤ 6 * (k : ℝ) := ih k hk_lt
      have hdy : ∑ x ∈ Ioc k (2 * k), Λ x ≤ 2 * (k : ℝ) := chebyshev_dyadic k
      have h4k : 4 * k ≤ 3 * n := by omega
      have h8k : (8 : ℝ) * (k : ℝ) ≤ 6 * (n : ℝ) := by
        have : (4 : ℝ) * (k : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast h4k
        linarith
      linarith

/- Section 3: Unified `d`-Dimensional Selberg Upper-Bound Sieve on `B`-Coprime Moduli -/

private def copSqf (B z : ℕ) : Finset ℕ :=
  (Icc 1 z).filter fun e : ℕ => e.Coprime B ∧ Squarefree e

private noncomputable def gFn (d e : ℕ) : ℝ :=
  ((d : ℝ) ^ e.primeFactors.card) / (e : ℝ)

private noncomputable def hFn (d e : ℕ) : ℝ :=
  ∏ r ∈ e.primeFactors, (d : ℝ) / ((r : ℝ) - (d : ℝ))

private noncomputable def psiFn (d e : ℕ) : ℝ :=
  ∏ r ∈ e.primeFactors, ((r : ℝ) - (d : ℝ)) / (d : ℝ)

private noncomputable def Gval (d B z : ℕ) : ℝ :=
  ∑ e ∈ copSqf B z, hFn d e

private noncomputable def selLam (d B z e : ℕ) : ℝ :=
  (μ e : ℝ) * hFn d e / (Gval d B z * gFn d e) *
    ∑ m ∈ (copSqf B (z / e)).filter (fun m : ℕ => m.Coprime e), hFn d m

private lemma gt_of_coprime_factorial {P₀ e r : ℕ} (hcop : e.Coprime P₀.factorial)
    (hr : r ∈ e.primeFactors) : P₀ < r := by
  have hpr : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hdvd : r ∣ e := Nat.dvd_of_mem_primeFactors hr
  by_contra hle
  push Not at hle
  have hfac : r ∣ P₀.factorial := Nat.dvd_factorial hpr.pos hle
  exact hpr.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd hfac))

private lemma gFn_pos {d e : ℕ} (hd : 1 ≤ d) (he : 0 < e) : 0 < gFn d e := by
  unfold gFn
  positivity

private lemma gFn_lcm {d a b : ℕ} (hd : 1 ≤ d) (ha : a ≠ 0) (hb : b ≠ 0) :
    gFn d (Nat.lcm a b) = gFn d a * gFn d b / gFn d (Nat.gcd a b) := by
  have hgcd_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
  have hlcm_pos : 0 < Nat.lcm a b := Nat.lcm_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
  have hcard : (Nat.lcm a b).primeFactors.card + (Nat.gcd a b).primeFactors.card =
      a.primeFactors.card + b.primeFactors.card := by
    have h1 : (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
      ext r
      simp only [Nat.mem_primeFactors, mem_union]
      constructor
      · rintro ⟨hr, hdvd, _⟩
        exact (hr.dvd_mul.mp (hdvd.trans (Nat.lcm_dvd_mul a b))).imp
          (fun h => ⟨hr, h, ha⟩) (fun h => ⟨hr, h, hb⟩)
      · rintro (⟨hr, h, _⟩ | ⟨hr, h, _⟩)
        · exact ⟨hr, h.trans (Nat.dvd_lcm_left a b), hlcm_pos.ne'⟩
        · exact ⟨hr, h.trans (Nat.dvd_lcm_right a b), hlcm_pos.ne'⟩
    have h2 : (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
      ext r
      simp only [Nat.mem_primeFactors, mem_inter]
      constructor
      · rintro ⟨hr, hdvd, _⟩
        exact ⟨⟨hr, hdvd.trans (Nat.gcd_dvd_left a b), ha⟩,
          ⟨hr, hdvd.trans (Nat.gcd_dvd_right a b), hb⟩⟩
      · rintro ⟨⟨hr, h1, _⟩, ⟨_, h2, _⟩⟩
        exact ⟨hr, Nat.dvd_gcd h1 h2, hgcd_pos.ne'⟩
    rw [h1, h2]
    exact Finset.card_union_add_card_inter _ _
  have hmul : (Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ) = (a : ℝ) * (b : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm a b
  unfold gFn
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hgR : (Nat.gcd a b : ℝ) ≠ 0 := by exact_mod_cast hgcd_pos.ne'
  have hlR : (Nat.lcm a b : ℝ) ≠ 0 := by exact_mod_cast hlcm_pos.ne'
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hpow : (d : ℝ) ^ (Nat.lcm a b).primeFactors.card * (d : ℝ) ^ (Nat.gcd a b).primeFactors.card =
      (d : ℝ) ^ a.primeFactors.card * (d : ℝ) ^ b.primeFactors.card := by
    rw [← pow_add, ← pow_add, hcard]
  field_simp [haR, hbR, hgR, hlR, hdR]
  have hgoal :
      (d : ℝ) ^ (Nat.lcm a b).primeFactors.card * (d : ℝ) ^ (Nat.gcd a b).primeFactors.card *
        ((a : ℝ) * (b : ℝ)) =
      (d : ℝ) ^ a.primeFactors.card * (d : ℝ) ^ b.primeFactors.card *
        ((Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ)) := by
    rw [hpow, hmul]
  linarith

private lemma hFn_pos {d P₀ e : ℕ} (hd : 1 ≤ d) (hP : d + 1 ≤ P₀)
    (hcop : e.Coprime P₀.factorial) : 0 < hFn d e := by
  unfold hFn
  refine Finset.prod_pos fun r hr => ?_
  have hrgt : P₀ < r := gt_of_coprime_factorial hcop hr
  have : (d : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : d < r)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  exact div_pos hdpos (by linarith)

private lemma hFn_mul_coprime {d a b : ℕ} (hcop : a.Coprime b) :
    hFn d (a * b) = hFn d a * hFn d b := by
  unfold hFn
  rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]

private lemma hFn_mul_psiFn {d P₀ e : ℕ} (hd : 1 ≤ d) (hP : d + 1 ≤ P₀)
    (hcop : e.Coprime P₀.factorial) : hFn d e * psiFn d e = 1 := by
  unfold hFn psiFn
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun r hr => ?_
  have hrgt : P₀ < r := gt_of_coprime_factorial hcop hr
  have hsub : (r : ℝ) - (d : ℝ) ≠ 0 := by
    have : (d : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : d < r)
    linarith
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  field_simp [hsub, hdne]

private lemma prod_pf_subset_eq {e : ℕ} (hsq : Squarefree e) {s : Finset ℕ} (hs : s ⊆ e.primeFactors) :
    (∏ r ∈ s, r).primeFactors = s := by
  have hprod_pf : ∏ r ∈ e.primeFactors, r = e := Nat.prod_primeFactors_of_squarefree hsq
  have hsq_s : Squarefree (∏ r ∈ s, r) :=
    hsq.squarefree_of_dvd (hprod_pf ▸ Finset.prod_dvd_prod_of_subset s e.primeFactors id hs)
  ext r
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hr, hdvd, _⟩
    obtain ⟨q, hqs, hq⟩ := (hr.prime.dvd_finsetProd_iff _).mp hdvd
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (hs hqs)
    rwa [((Nat.dvd_prime hqp).mp hq).resolve_left hr.ne_one]
  · intro hrs
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors (hs hrs)
    exact ⟨hrp, Finset.dvd_prod_of_mem _ hrs, hsq_s.ne_zero⟩

private lemma one_div_gFn_eq_sum_psi {d P₀ e : ℕ} (hd : 1 ≤ d) (_hP : d + 1 ≤ P₀)
    (_hcop : e.Coprime P₀.factorial) (hsq : Squarefree e) :
    (gFn d e)⁻¹ = ∑ a ∈ e.divisors, psiFn d a := by
  have he_ne : e ≠ 0 := hsq.ne_zero
  have hprod_pf : ∏ r ∈ e.primeFactors, r = e := Nat.prod_primeFactors_of_squarefree hsq
  have he_cast : (e : ℝ) = ∏ r ∈ e.primeFactors, (r : ℝ) := by
    rw [← Nat.cast_prod, hprod_pf]
  have hlhs : (gFn d e)⁻¹ = ∏ r ∈ e.primeFactors, (1 + ((r : ℝ) - (d : ℝ)) / (d : ℝ)) := by
    unfold gFn
    rw [inv_div, he_cast, ← Finset.prod_const, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    field_simp [hdne]
    ring
  rw [hlhs, Finset.prod_one_add]
  refine Finset.sum_bij (fun s _ => ∏ r ∈ s, r) ?_ ?_ ?_ ?_
  · intro s hs
    have hsub := mem_powerset.mp hs
    exact Nat.mem_divisors.mpr ⟨hprod_pf ▸ Finset.prod_dvd_prod_of_subset s e.primeFactors id hsub, he_ne⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [← prod_pf_subset_eq hsq (mem_powerset.mp hs₁), ← prod_pf_subset_eq hsq (mem_powerset.mp hs₂), heq]
  · intro a ha
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp ha
    refine ⟨a.primeFactors, mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hdvd)⟩
    intro r hr
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      (Nat.dvd_of_mem_primeFactors hr).trans hdvd, he_ne⟩
  · intro s hs
    unfold psiFn
    rw [prod_pf_subset_eq hsq (mem_powerset.mp hs)]

private lemma hFn_div_gFn_eq_sum_h {d P₀ e : ℕ} (hd : 1 ≤ d) (hP : d + 1 ≤ P₀)
    (hcop : e.Coprime P₀.factorial) (hsq : Squarefree e) :
    hFn d e / gFn d e = ∑ a ∈ e.divisors, hFn d a := by
  have he_ne : e ≠ 0 := hsq.ne_zero
  have hprod_pf : ∏ r ∈ e.primeFactors, r = e := Nat.prod_primeFactors_of_squarefree hsq
  have he_cast : (e : ℝ) = ∏ r ∈ e.primeFactors, (r : ℝ) := by
    rw [← Nat.cast_prod, hprod_pf]
  have hlhs : hFn d e / gFn d e = ∏ r ∈ e.primeFactors, (1 + (d : ℝ) / ((r : ℝ) - (d : ℝ))) := by
    unfold hFn gFn
    rw [div_div_eq_mul_div, he_cast, ← Finset.prod_const,
      ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun r hr => ?_
    have hrgt : P₀ < r := gt_of_coprime_factorial hcop hr
    have hsub : (r : ℝ) - (d : ℝ) ≠ 0 := by
      have : (d : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : d < r)
      linarith
    have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    field_simp [hsub, hdne]
    ring
  rw [hlhs, Finset.prod_one_add]
  refine Finset.sum_bij (fun s _ => ∏ r ∈ s, r) ?_ ?_ ?_ ?_
  · intro s hs
    exact Nat.mem_divisors.mpr ⟨hprod_pf ▸ Finset.prod_dvd_prod_of_subset s e.primeFactors id (mem_powerset.mp hs), he_ne⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [← prod_pf_subset_eq hsq (mem_powerset.mp hs₁), ← prod_pf_subset_eq hsq (mem_powerset.mp hs₂), heq]
  · intro a ha
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp ha
    refine ⟨a.primeFactors, mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hdvd)⟩
    intro r hr
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      (Nat.dvd_of_mem_primeFactors hr).trans hdvd, he_ne⟩
  · intro s hs
    unfold hFn
    rw [prod_pf_subset_eq hsq (mem_powerset.mp hs)]

private lemma one_le_Gval {d P₀ z : ℕ} (hd : 1 ≤ d) (hP : d + 1 ≤ P₀) (hz : 1 ≤ z) :
    (1 : ℝ) ≤ Gval d P₀.factorial z := by
  unfold Gval
  have h1 : (1 : ℕ) ∈ copSqf P₀.factorial z :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hz⟩, Nat.coprime_one_left _, squarefree_one⟩
  calc
    (1 : ℝ) = hFn d 1 := by simp [hFn]
    _ ≤ ∑ e ∈ copSqf P₀.factorial z, hFn d e :=
      Finset.single_le_sum (fun e he => (hFn_pos hd hP (mem_filter.mp he).2.1).le) h1

private lemma selLam_one {d P₀ z : ℕ} (hd : 1 ≤ d) (hP : d + 1 ≤ P₀) (hz : 1 ≤ z) :
    selLam d P₀.factorial z 1 = 1 := by
  have hGpos : 0 < Gval d P₀.factorial z := by linarith [one_le_Gval hd hP hz]
  unfold selLam
  have hg1 : gFn d 1 = 1 := by simp [gFn]
  have hh1 : hFn d 1 = 1 := by simp [hFn]
  have hfilt : (copSqf P₀.factorial (z / 1)).filter (fun m : ℕ => m.Coprime 1) =
      copSqf P₀.factorial z := by
    ext m
    simp [Nat.div_one]
  rw [ArithmeticFunction.moebius_apply_one, hg1, hh1, hfilt]
  change ((1 : ℤ) : ℝ) * 1 / (Gval d P₀.factorial z * 1) * Gval d P₀.factorial z = 1
  rw [Int.cast_one]
  field_simp [hGpos.ne']

private lemma abs_selLam_le_one {d P₀ z e : ℕ} (hd : 1 ≤ d) (hP : d + 1 ≤ P₀)
    (hz : 1 ≤ z) (he : e ∈ copSqf P₀.factorial z) :
    |selLam d P₀.factorial z e| ≤ 1 := by
  obtain ⟨hI, hcop, hsq⟩ := mem_filter.mp he
  have he_pos : 0 < e := (mem_Icc.mp hI).1
  have hGpos : 0 < Gval d P₀.factorial z := by linarith [one_le_Gval hd hP hz]
  have hgpos : 0 < gFn d e := gFn_pos hd he_pos
  have hhpos : 0 < hFn d e := hFn_pos hd hP hcop
  have hμ : |(μ e : ℝ)| = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    simp
  set Mset := (copSqf P₀.factorial (z / e)).filter (fun m : ℕ => m.Coprime e)
  have hMnn : 0 ≤ ∑ m ∈ Mset, hFn d m :=
    Finset.sum_nonneg fun m hm => (hFn_pos hd hP (mem_filter.mp (mem_filter.mp hm).1).2.1).le
  have habs_eq : |selLam d P₀.factorial z e| =
      (hFn d e / gFn d e) * (∑ m ∈ Mset, hFn d m) / Gval d P₀.factorial z := by
    unfold selLam
    change |(μ e : ℝ) * hFn d e / (Gval d P₀.factorial z * gFn d e) * ∑ m ∈ Mset, hFn d m| = _
    rw [abs_mul, abs_div, abs_mul, hμ, abs_of_pos hhpos, abs_of_pos (mul_pos hGpos hgpos),
      abs_of_nonneg hMnn]
    ring
  rw [habs_eq, div_le_one hGpos, hFn_div_gFn_eq_sum_h hd hP hcop hsq, Finset.sum_mul]
  have hprod_sum :
      (∑ a ∈ e.divisors, hFn d a * ∑ m ∈ Mset, hFn d m) =
      ∑ p ∈ e.divisors ×ˢ Mset, hFn d (p.1 * p.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hcop_am : a.Coprime m := ((mem_filter.mp hm).2.symm).coprime_dvd_left (Nat.mem_divisors.mp ha).1
    exact (hFn_mul_coprime hcop_am).symm
  rw [hprod_sum]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (↑(e.divisors ×ˢ Mset) : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, m₁⟩ h₁ ⟨a₂, m₂⟩ h₂ heq
    obtain ⟨ha₁, hm₁⟩ := mem_product.mp (Finset.mem_coe.mp h₁)
    obtain ⟨ha₂, hm₂⟩ := mem_product.mp (Finset.mem_coe.mp h₂)
    have ha1_dvd : a₁ ∣ e := (Nat.mem_divisors.mp ha₁).1
    have ha2_dvd : a₂ ∣ e := (Nat.mem_divisors.mp ha₂).1
    have hm1_cop : m₁.Coprime e := (mem_filter.mp hm₁).2
    have hm2_cop : m₂.Coprime e := (mem_filter.mp hm₂).2
    have hg1 : Nat.gcd (a₁ * m₁) e = a₁ := by
      have hcop1 : Nat.Coprime m₁ (e / a₁) := hm1_cop.coprime_dvd_right (Nat.div_dvd_of_dvd ha1_dvd)
      calc
        Nat.gcd (a₁ * m₁) e = Nat.gcd (a₁ * m₁) (a₁ * (e / a₁)) := by rw [Nat.mul_div_cancel' ha1_dvd]
        _ = a₁ * Nat.gcd m₁ (e / a₁) := Nat.gcd_mul_left a₁ m₁ (e / a₁)
        _ = a₁ := by rw [hcop1.gcd_eq_one, mul_one]
    have hg2 : Nat.gcd (a₂ * m₂) e = a₂ := by
      have hcop2 : Nat.Coprime m₂ (e / a₂) := hm2_cop.coprime_dvd_right (Nat.div_dvd_of_dvd ha2_dvd)
      calc
        Nat.gcd (a₂ * m₂) e = Nat.gcd (a₂ * m₂) (a₂ * (e / a₂)) := by rw [Nat.mul_div_cancel' ha2_dvd]
        _ = a₂ * Nat.gcd m₂ (e / a₂) := Nat.gcd_mul_left a₂ m₂ (e / a₂)
        _ = a₂ := by rw [hcop2.gcd_eq_one, mul_one]
    dsimp only at heq
    have ha_eq : a₁ = a₂ := by rw [← hg1, ← hg2, heq]
    have ha1_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos ha1_dvd he_pos
    have hm_eq : m₁ = m₂ := by
      rw [ha_eq] at heq
      exact Nat.eq_of_mul_eq_mul_left (ha_eq ▸ ha1_pos) heq
    exact Prod.ext ha_eq hm_eq
  rw [← Finset.sum_image hinj]
  unfold Gval
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ => (hFn_pos hd hP (mem_filter.mp hn).2.1).le)
  intro n hn
  obtain ⟨⟨a, m⟩, ham, rfl⟩ := mem_image.mp hn
  obtain ⟨ha, hm⟩ := mem_product.mp ham
  obtain ⟨hmC, hm_cop_e⟩ := mem_filter.mp hm
  obtain ⟨hmI, hm_copB, hm_sq⟩ := mem_filter.mp hmC
  have ha_dvd : a ∣ e := (Nat.mem_divisors.mp ha).1
  have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd he_pos
  have ha_le_e : a ≤ e := Nat.le_of_dvd he_pos ha_dvd
  have hm_pos : 0 < m := (mem_Icc.mp hmI).1
  have hm_le : m ≤ z / e := (mem_Icc.mp hmI).2
  have ham_le : a * m ≤ z :=
    (Nat.mul_le_mul_right m ha_le_e).trans (mul_comm e m ▸ Nat.mul_le_of_le_div e m z hm_le)
  have hcop_am : a.Coprime m := hm_cop_e.symm.coprime_dvd_left ha_dvd
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha_pos hm_pos, ham_le⟩,
    (hcop.coprime_dvd_left ha_dvd).mul_left hm_copB,
    (Nat.squarefree_mul hcop_am).mpr ⟨hsq.squarefree_of_dvd ha_dvd, hm_sq⟩⟩

private lemma selberg_inner_identity {d P₀ z e : ℕ} (hd : 1 ≤ d) (hP : d + 1 ≤ P₀)
    (hz : 1 ≤ z) (he : e ∈ copSqf P₀.factorial z) :
    (∑ a ∈ (copSqf P₀.factorial z).filter (e ∣ ·), selLam d P₀.factorial z a * gFn d a) =
      (μ e : ℝ) * hFn d e / Gval d P₀.factorial z := by
  have hGpos : 0 < Gval d P₀.factorial z := by linarith [one_le_Gval hd hP hz]
  obtain ⟨heI, heCop, heSq⟩ := mem_filter.mp he
  have he_pos : 0 < e := (mem_Icc.mp heI).1
  have hterm : ∀ a ∈ (copSqf P₀.factorial z).filter (e ∣ ·),
      selLam d P₀.factorial z a * gFn d a =
        (μ a : ℝ) / Gval d P₀.factorial z *
          ∑ k ∈ (copSqf P₀.factorial z).filter (a ∣ ·), hFn d k := by
    intro a ha
    obtain ⟨haC, _⟩ := mem_filter.mp ha
    obtain ⟨haI, haCop, haSq⟩ := mem_filter.mp haC
    have ha_pos : 0 < a := (mem_Icc.mp haI).1
    have hga : gFn d a ≠ 0 := (gFn_pos hd ha_pos).ne'
    have hbij :
        hFn d a * (∑ m ∈ (copSqf P₀.factorial (z / a)).filter (fun m : ℕ => m.Coprime a), hFn d m) =
        ∑ k ∈ (copSqf P₀.factorial z).filter (a ∣ ·), hFn d k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => a * m) ?_ ?_ ?_ ?_
      · intro m hm
        obtain ⟨hmC, hmCopA⟩ := mem_filter.mp hm
        obtain ⟨hmI, hmCopB, hmSq⟩ := mem_filter.mp hmC
        have hm_pos : 0 < m := (mem_Icc.mp hmI).1
        have ham_le : a * m ≤ z := mul_comm a m ▸ Nat.mul_le_of_le_div a m z (mem_Icc.mp hmI).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha_pos hm_pos, ham_le⟩,
          haCop.mul_left hmCopB, (Nat.squarefree_mul hmCopA.symm).mpr ⟨haSq, hmSq⟩⟩, dvd_mul_right a m⟩
      · intro m₁ _ m₂ _ hEq
        exact Nat.eq_of_mul_eq_mul_left ha_pos hEq
      · intro k hk
        obtain ⟨hkC, ha_dvd_k⟩ := mem_filter.mp hk
        obtain ⟨hkI, hkCopB, hkSq⟩ := mem_filter.mp hkC
        refine ⟨k / a, ?_, Nat.mul_div_cancel' ha_dvd_k⟩
        have hkm : a * (k / a) = k := Nat.mul_div_cancel' ha_dvd_k
        have hk_pos : 0 < k := (mem_Icc.mp hkI).1
        have hka_pos : 0 < k / a := Nat.div_pos (Nat.le_of_dvd hk_pos ha_dvd_k) ha_pos
        have hka_le : k / a ≤ z / a := Nat.div_le_div_right (mem_Icc.mp hkI).2
        have hka_dvd : k / a ∣ k := Nat.div_dvd_of_dvd ha_dvd_k
        have hcop_ak : a.Coprime (k / a) := by
          rw [← hkm] at hkSq
          exact (Nat.squarefree_mul_iff.mp hkSq).1
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hka_pos, hka_le⟩,
          hkCopB.coprime_dvd_left hka_dvd, hkSq.squarefree_of_dvd hka_dvd⟩, hcop_ak.symm⟩
      · intro m hm
        exact (hFn_mul_coprime (mem_filter.mp hm).2.symm).symm
    unfold selLam
    calc
      (μ a : ℝ) * hFn d a / (Gval d P₀.factorial z * gFn d a) *
          (∑ m ∈ (copSqf P₀.factorial (z / a)).filter (fun m : ℕ => m.Coprime a), hFn d m) * gFn d a
          = (μ a : ℝ) / Gval d P₀.factorial z *
              (hFn d a * ∑ m ∈ (copSqf P₀.factorial (z / a)).filter (fun m : ℕ => m.Coprime a), hFn d m) := by
            field_simp [hGpos.ne', hga]
      _ = (μ a : ℝ) / Gval d P₀.factorial z * ∑ k ∈ (copSqf P₀.factorial z).filter (a ∣ ·), hFn d k := by
            rw [hbij]
  rw [Finset.sum_congr rfl hterm]
  have hswap :
      (∑ a ∈ (copSqf P₀.factorial z).filter (e ∣ ·),
        (μ a : ℝ) / Gval d P₀.factorial z * ∑ k ∈ (copSqf P₀.factorial z).filter (a ∣ ·), hFn d k) =
      (1 / Gval d P₀.factorial z) *
        ∑ k ∈ (copSqf P₀.factorial z).filter (e ∣ ·),
          hFn d k * ∑ a ∈ (copSqf P₀.factorial z).filter (fun a => e ∣ a ∧ a ∣ k), (μ a : ℝ) := by
    have h1 : ∀ a ∈ (copSqf P₀.factorial z).filter (e ∣ ·),
        (μ a : ℝ) / Gval d P₀.factorial z * ∑ k ∈ (copSqf P₀.factorial z).filter (a ∣ ·), hFn d k =
        ∑ k ∈ (copSqf P₀.factorial z).filter (e ∣ ·),
          if a ∣ k then (1 / Gval d P₀.factorial z) * (hFn d k * (μ a : ℝ)) else 0 := by
      intro a ha
      have hea : e ∣ a := (mem_filter.mp ha).2
      rw [Finset.mul_sum]
      have hsub_eq :
          (∑ k ∈ (copSqf P₀.factorial z).filter (a ∣ ·), (μ a : ℝ) / Gval d P₀.factorial z * hFn d k) =
          ∑ k ∈ copSqf P₀.factorial z,
            if a ∣ k then (1 / Gval d P₀.factorial z) * (hFn d k * (μ a : ℝ)) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      rw [hsub_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hak : a ∣ k
      · have hek : e ∣ k := hea.trans hak
        simp [hak, hek]
      · simp [hak]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hea : e ∣ a <;> by_cases hak : a ∣ k <;> simp [hea, hak]
  rw [hswap]
  have hmob : ∀ k ∈ (copSqf P₀.factorial z).filter (e ∣ ·),
      (∑ a ∈ (copSqf P₀.factorial z).filter (fun a => e ∣ a ∧ a ∣ k), (μ a : ℝ)) =
        if k = e then (μ e : ℝ) else 0 := by
    intro k hk
    obtain ⟨hkC, hek⟩ := mem_filter.mp hk
    obtain ⟨hkI, hkCopB, hkSq⟩ := mem_filter.mp hkC
    have hk_pos : 0 < k := (mem_Icc.mp hkI).1
    have hke_pos : 0 < k / e := Nat.div_pos (Nat.le_of_dvd hk_pos hek) he_pos
    have hbij :
        (∑ a ∈ (copSqf P₀.factorial z).filter (fun a => e ∣ a ∧ a ∣ k), (μ a : ℝ)) =
        ∑ u ∈ (k / e).divisors, (μ (e * u) : ℝ) := by
      refine Finset.sum_bij (fun a _ => a / e) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨_, hea, hak⟩ := mem_filter.mp ha
        have hdiv : a / e ∣ k / e := by
          obtain ⟨c, rfl⟩ := hea
          obtain ⟨t, rfl⟩ := hak
          refine ⟨t, ?_⟩
          rw [mul_assoc, Nat.mul_div_cancel_left _ he_pos, Nat.mul_div_cancel_left _ he_pos]
        exact Nat.mem_divisors.mpr ⟨hdiv, hke_pos.ne'⟩
      · intro a₁ ha₁ a₂ ha₂ hEq
        have h1 := Nat.mul_div_cancel' (mem_filter.mp ha₁).2.1
        have h2 := Nat.mul_div_cancel' (mem_filter.mp ha₂).2.1
        rw [← h1, ← h2, hEq]
      · intro u hu
        obtain ⟨hu_dvd, _⟩ := Nat.mem_divisors.mp hu
        have heu_dvd : e * u ∣ k := by
          rw [← Nat.mul_div_cancel' hek]
          exact mul_dvd_mul_left e hu_dvd
        have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos hu_dvd hke_pos
        have heu_pos : 0 < e * u := Nat.mul_pos he_pos hu_pos
        have heu_le : e * u ≤ z := (Nat.le_of_dvd hk_pos heu_dvd).trans (mem_Icc.mp hkI).2
        refine ⟨e * u, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨heu_pos, heu_le⟩,
          hkCopB.coprime_dvd_left heu_dvd, hkSq.squarefree_of_dvd heu_dvd⟩, dvd_mul_right e u, heu_dvd⟩,
          Nat.mul_div_cancel_left u he_pos⟩
      · intro a ha
        rw [Nat.mul_div_cancel' (mem_filter.mp ha).2.1]
    rw [hbij]
    have hcop_ek : e.Coprime (k / e) := by
      have hmul : e * (k / e) = k := Nat.mul_div_cancel' hek
      rw [← hmul] at hkSq
      exact (Nat.squarefree_mul_iff.mp hkSq).1
    have hfact : ∀ u ∈ (k / e).divisors, (μ (e * u) : ℝ) = (μ e : ℝ) * (μ u : ℝ) := by
      intro u hu
      have hcop_eu : e.Coprime u := hcop_ek.coprime_dvd_right (Nat.mem_divisors.mp hu).1
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_eu
    rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum]
    have hsum_mu : (∑ u ∈ (k / e).divisors, (μ u : ℝ)) = if k / e = 1 then 1 else 0 := by
      have hInt : (∑ u ∈ (k / e).divisors, μ u) = if k / e = 1 then 1 else 0 := by
        have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (k / e)
        rw [ArithmeticFunction.mul_apply] at h
        have hsimp : (∑ x ∈ (k / e).divisorsAntidiagonal, μ x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
            ∑ u ∈ (k / e).divisors, μ u := by
          have h1 : ∀ x ∈ (k / e).divisorsAntidiagonal,
              μ x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 = μ x.1 := by
            intro x hx
            have hx2 : x.2 ≠ 0 := by
              have hm := (Nat.mem_divisorsAntidiagonal.mp hx).1
              intro hz; rw [hz, mul_zero] at hm; exact hke_pos.ne' hm.symm
            simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]
          rw [Finset.sum_congr rfl h1, Nat.sum_divisorsAntidiagonal (f := fun x _ => μ x)]
        rw [hsimp] at h
        simpa [ArithmeticFunction.one_apply] using h
      split_ifs with h1
      · rw [if_pos h1] at hInt; exact_mod_cast hInt
      · rw [if_neg h1] at hInt; exact_mod_cast hInt
    rw [hsum_mu]
    have hiff : k / e = 1 ↔ k = e := by
      constructor
      · intro h1; rw [← Nat.mul_div_cancel' hek, h1, mul_one]
      · intro hke; subst hke; exact Nat.div_self he_pos
    by_cases hke : k = e
    · rw [if_pos (hiff.mpr hke), if_pos hke, mul_one]
    · rw [if_neg (mt hiff.mp hke), if_neg hke, mul_zero]
  have heval :
      (∑ k ∈ (copSqf P₀.factorial z).filter (e ∣ ·),
        hFn d k * ∑ a ∈ (copSqf P₀.factorial z).filter (fun a => e ∣ a ∧ a ∣ k), (μ a : ℝ)) =
      hFn d e * (μ e : ℝ) := by
    have hcongr :
        (∑ k ∈ (copSqf P₀.factorial z).filter (e ∣ ·),
          hFn d k * ∑ a ∈ (copSqf P₀.factorial z).filter (fun a => e ∣ a ∧ a ∣ k), (μ a : ℝ)) =
        ∑ k ∈ (copSqf P₀.factorial z).filter (e ∣ ·), if e = k then hFn d k * (μ e : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hmob k hk]
      by_cases hke : k = e
      · subst hke; simp
      · have hek' : e ≠ k := fun h => hke h.symm
        simp [hke, hek']
    rw [hcongr, Finset.sum_ite_eq]
    have hmem : e ∈ (copSqf P₀.factorial z).filter (e ∣ ·) := mem_filter.mpr ⟨he, dvd_rfl⟩
    simp [hmem]
  rw [heval]
  ring

private lemma selberg_quadratic_form {d P₀ z : ℕ} (hd : 1 ≤ d) (hP : d + 1 ≤ P₀) (hz : 1 ≤ z) :
    (∑ d₁ ∈ copSqf P₀.factorial z, ∑ d₂ ∈ copSqf P₀.factorial z,
      selLam d P₀.factorial z d₁ * selLam d P₀.factorial z d₂ * gFn d (Nat.lcm d₁ d₂)) =
      (Gval d P₀.factorial z)⁻¹ := by
  have hGpos : 0 < Gval d P₀.factorial z := by linarith [one_le_Gval hd hP hz]
  have hstep1 :
      (∑ d₁ ∈ copSqf P₀.factorial z, ∑ d₂ ∈ copSqf P₀.factorial z,
        selLam d P₀.factorial z d₁ * selLam d P₀.factorial z d₂ * gFn d (Nat.lcm d₁ d₂)) =
      ∑ d₁ ∈ copSqf P₀.factorial z, ∑ d₂ ∈ copSqf P₀.factorial z, ∑ e ∈ copSqf P₀.factorial z,
        if e ∣ d₁ ∧ e ∣ d₂ then
          psiFn d e * (selLam d P₀.factorial z d₁ * gFn d d₁) * (selLam d P₀.factorial z d₂ * gFn d d₂)
        else 0 := by
    refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
    obtain ⟨hI₁, hcop₁, hsq₁⟩ := mem_filter.mp hd₁
    obtain ⟨hI₂, _, _⟩ := mem_filter.mp hd₂
    have hd1_pos : 0 < d₁ := (mem_Icc.mp hI₁).1
    have hd2_pos : 0 < d₂ := (mem_Icc.mp hI₂).1
    rw [gFn_lcm hd hd1_pos.ne' hd2_pos.ne']
    have hgcd_cop : (Nat.gcd d₁ d₂).Coprime P₀.factorial := hcop₁.coprime_dvd_left (Nat.gcd_dvd_left d₁ d₂)
    have hgcd_sq : Squarefree (Nat.gcd d₁ d₂) := hsq₁.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
    have hdiv_eq : (Nat.gcd d₁ d₂).divisors = (copSqf P₀.factorial z).filter (fun e => e ∣ d₁ ∧ e ∣ d₂) := by
      ext e
      simp only [Nat.mem_divisors, mem_filter, copSqf, mem_Icc]
      constructor
      · rintro ⟨he, _⟩
        have he1 : e ∣ d₁ := he.trans (Nat.gcd_dvd_left d₁ d₂)
        have he2 : e ∣ d₂ := he.trans (Nat.gcd_dvd_right d₁ d₂)
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos he1 hd1_pos,
          (Nat.le_of_dvd hd1_pos he1).trans (mem_Icc.mp hI₁).2⟩,
          hcop₁.coprime_dvd_left he1, hsq₁.squarefree_of_dvd he1⟩, he1, he2⟩
      · rintro ⟨_, he1, he2⟩
        exact ⟨Nat.dvd_gcd he1 he2, (Nat.gcd_pos_of_pos_left d₂ hd1_pos).ne'⟩
    rw [div_eq_mul_inv, one_div_gFn_eq_sum_psi hd hP hgcd_cop hgcd_sq, hdiv_eq, Finset.sum_filter,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [hstep1]
  have hswap :
      (∑ d₁ ∈ copSqf P₀.factorial z, ∑ d₂ ∈ copSqf P₀.factorial z, ∑ e ∈ copSqf P₀.factorial z,
        if e ∣ d₁ ∧ e ∣ d₂ then
          psiFn d e * (selLam d P₀.factorial z d₁ * gFn d d₁) * (selLam d P₀.factorial z d₂ * gFn d d₂)
        else 0) =
      ∑ e ∈ copSqf P₀.factorial z,
        psiFn d e * (∑ a ∈ (copSqf P₀.factorial z).filter (e ∣ ·), selLam d P₀.factorial z a * gFn d a) ^ 2 := by
    have h1 : ∀ d₁,
        (∑ d₂ ∈ copSqf P₀.factorial z, ∑ e ∈ copSqf P₀.factorial z,
          if e ∣ d₁ ∧ e ∣ d₂ then
            psiFn d e * (selLam d P₀.factorial z d₁ * gFn d d₁) * (selLam d P₀.factorial z d₂ * gFn d d₂)
          else 0) =
        ∑ e ∈ copSqf P₀.factorial z, ∑ d₂ ∈ copSqf P₀.factorial z,
          if e ∣ d₁ ∧ e ∣ d₂ then
            psiFn d e * (selLam d P₀.factorial z d₁ * gFn d d₁) * (selLam d P₀.factorial z d₂ * gFn d d₂)
          else 0 := fun _ => Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    by_cases he1 : e ∣ d₁
    · simp only [he1, true_and, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      by_cases he2 : e ∣ d₂
      · simp [he2]; ring
      · simp [he2]
    · simp only [he1, false_and, ↓reduceIte, sum_const_zero]
  rw [hswap]
  have hterm : ∀ e ∈ copSqf P₀.factorial z,
      psiFn d e * (∑ a ∈ (copSqf P₀.factorial z).filter (e ∣ ·), selLam d P₀.factorial z a * gFn d a) ^ 2 =
        hFn d e / (Gval d P₀.factorial z) ^ 2 := by
    intro e he
    obtain ⟨_, hcop, hsq⟩ := mem_filter.mp he
    rw [selberg_inner_identity hd hP hz he]
    have hμsq : (μ e : ℝ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hmul := hFn_mul_psiFn hd hP hcop
    have hrearr : psiFn d e * ((μ e : ℝ) * hFn d e / Gval d P₀.factorial z) ^ 2 =
        (μ e : ℝ) ^ 2 * (hFn d e * psiFn d e) * hFn d e / (Gval d P₀.factorial z) ^ 2 := by ring
    rw [hrearr, hμsq, hmul, one_mul, one_mul]
  rw [Finset.sum_congr rfl hterm]
  have hpull : (∑ e ∈ copSqf P₀.factorial z, hFn d e / (Gval d P₀.factorial z) ^ 2) =
      Gval d P₀.factorial z / (Gval d P₀.factorial z) ^ 2 := by
    unfold Gval
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [div_eq_mul_inv]
  rw [hpull]
  field_simp [hGpos.ne']

/- CRT Root Counting for `∏ c ∈ shifts, (u + c) ≡ 0 (mod D)` -/

private def shiftRoots (shifts : Finset ℕ) (D : ℕ) : Finset ℕ :=
  (range D).filter fun u => D ∣ ∏ c ∈ shifts, (u + c)

private lemma card_shiftRoots_prime {shifts : Finset ℕ} {r : ℕ}
    (hr : r.Prime) (hgt : ∀ c ∈ shifts, c < r) :
    (shiftRoots shifts r).card = shifts.card := by
  have hset : shiftRoots shifts r = shifts.image (fun c => (r - c) % r) := by
    ext u
    simp only [shiftRoots, mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hur, hdvd⟩
      obtain ⟨c, hcs, hrc⟩ := (hr.prime.dvd_finsetProd_iff _).mp hdvd
      refine ⟨c, hcs, ?_⟩
      have hcr : c < r := hgt c hcs
      by_cases hc0 : c = 0
      · subst hc0
        have hu0 : u = 0 := Nat.eq_zero_of_dvd_of_lt (by simpa using hrc) hur
        simp [hu0]
      · have hrc' : r ∣ u + c := hrc
        have hlt2 : u + c < 2 * r := by omega
        have hpos : 0 < u + c := by omega
        have heq : u + c = r := by
          obtain ⟨k, hk⟩ := hrc'
          have hk1 : k = 1 := by nlinarith
          nlinarith
        have : r - c = u := by omega
        rw [this, Nat.mod_eq_of_lt hur]
    · rintro ⟨c, hcs, rfl⟩
      have hcr : c < r := hgt c hcs
      refine ⟨Nat.mod_lt _ hr.pos, ?_⟩
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem (fun x => (r - c) % r + x) hcs)
      by_cases hc0 : c = 0
      · subst hc0; simp
      · have hlt : r - c < r := by omega
        rw [Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hcr.le]
  rw [hset, Finset.card_image_of_injOn]
  intro c₁ hc₁ c₂ hc₂ heq
  dsimp only at heq
  have h1 : c₁ < r := hgt c₁ hc₁
  have h2 : c₂ < r := hgt c₂ hc₂
  by_cases h10 : c₁ = 0 <;> by_cases h20 : c₂ = 0
  · rw [h10, h20]
  · subst h10
    have hlt2 : r - c₂ < r := by omega
    rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt hlt2] at heq
    omega
  · subst h20
    have hlt1 : r - c₁ < r := by omega
    rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt hlt1] at heq
    omega
  · have hlt1 : r - c₁ < r := by omega
    have hlt2 : r - c₂ < r := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heq
    omega

private lemma dvd_shiftProd_of_modEq {shifts : Finset ℕ} {D u v : ℕ} (h : u ≡ v [MOD D]) :
    (D ∣ ∏ c ∈ shifts, (u + c)) ↔ (D ∣ ∏ c ∈ shifts, (v + c)) := by
  have hprod : (∏ c ∈ shifts, (u + c)) ≡ (∏ c ∈ shifts, (v + c)) [MOD D] := by
    induction shifts using Finset.induction_on with
    | empty => simp [Nat.ModEq.rfl]
    | @insert c s hcs ih =>
      rw [Finset.prod_insert hcs, Finset.prod_insert hcs]
      exact (h.add_right c).mul ih
  exact ⟨fun hd => Nat.dvd_of_mod_eq_zero (hprod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)),
    fun hd => Nat.dvd_of_mod_eq_zero (hprod.trans (Nat.modEq_zero_iff_dvd.mpr hd))⟩

private lemma card_shiftRoots_mul_coprime {shifts : Finset ℕ} {D₁ D₂ : ℕ}
    (h1 : 0 < D₁) (h2 : 0 < D₂) (hcop : D₁.Coprime D₂) :
    (shiftRoots shifts (D₁ * D₂)).card =
      (shiftRoots shifts D₁).card * (shiftRoots shifts D₂).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun u _ => (u % D₁, u % D₂)) ?_ ?_ ?_
  · intro u hu
    obtain ⟨_, hdvd⟩ := mem_filter.mp hu
    have h1d : D₁ ∣ ∏ c ∈ shifts, (u % D₁ + c) :=
      (dvd_shiftProd_of_modEq (Nat.mod_modEq u D₁).symm).mp (dvd_trans (dvd_mul_right D₁ D₂) hdvd)
    have h2d : D₂ ∣ ∏ c ∈ shifts, (u % D₂ + c) :=
      (dvd_shiftProd_of_modEq (Nat.mod_modEq u D₂).symm).mp (dvd_trans (dvd_mul_left D₂ D₁) hdvd)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt u h1), h1d⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt u h2), h2d⟩⟩
  · intro u₁ hu₁ u₂ hu₂ hEq
    have hlt1 : u₁ < D₁ * D₂ := mem_range.mp (mem_filter.mp hu₁).1
    have hlt2 : u₂ < D₁ * D₂ := mem_range.mp (mem_filter.mp hu₂).1
    have hm1 : u₁ ≡ u₂ [MOD D₁] := congrArg Prod.fst hEq
    have hm2 : u₁ ≡ u₂ [MOD D₂] := congrArg Prod.snd hEq
    have h12 : u₁ ≡ u₂ [MOD D₁ * D₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] using h12
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨haR, haD⟩ := mem_filter.mp ha
    obtain ⟨hbR, hbD⟩ := mem_filter.mp hb
    let crt := Nat.chineseRemainder hcop a b
    refine ⟨crt.val % (D₁ * D₂), ?_, ?_⟩
    · have hmod1 : crt.val % (D₁ * D₂) ≡ a [MOD D₁] :=
        ((Nat.mod_modEq crt.val (D₁ * D₂)).of_dvd (dvd_mul_right D₁ D₂)).trans crt.property.1
      have hmod2 : crt.val % (D₁ * D₂) ≡ b [MOD D₂] :=
        ((Nat.mod_modEq crt.val (D₁ * D₂)).of_dvd (dvd_mul_left D₂ D₁)).trans crt.property.2
      have hd1 : D₁ ∣ ∏ c ∈ shifts, (crt.val % (D₁ * D₂) + c) :=
        (dvd_shiftProd_of_modEq hmod1).mpr haD
      have hd2 : D₂ ∣ ∏ c ∈ shifts, (crt.val % (D₁ * D₂) + c) :=
        (dvd_shiftProd_of_modEq hmod2).mpr hbD
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos h1 h2)), hcop.mul_dvd_of_dvd_of_dvd hd1 hd2⟩
    · have hmod1 : crt.val % (D₁ * D₂) ≡ a [MOD D₁] :=
        ((Nat.mod_modEq crt.val (D₁ * D₂)).of_dvd (dvd_mul_right D₁ D₂)).trans crt.property.1
      have hmod2 : crt.val % (D₁ * D₂) ≡ b [MOD D₂] :=
        ((Nat.mod_modEq crt.val (D₁ * D₂)).of_dvd (dvd_mul_left D₂ D₁)).trans crt.property.2
      exact Prod.ext
        (by simpa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp haR)] using hmod1)
        (by simpa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hbR)] using hmod2)

private lemma card_shiftRoots_copSqf {shifts : Finset ℕ} {P₀ D : ℕ}
    (hP : ∀ c ∈ shifts, c < P₀) (hcop : D.Coprime P₀.factorial) (hsq : Squarefree D) :
    (shiftRoots shifts D).card = shifts.card ^ D.primeFactors.card := by
  have hprod : ∏ r ∈ D.primeFactors, r = D := Nat.prod_primeFactors_of_squarefree hsq
  have hgen : ∀ S : Finset ℕ, (∀ r ∈ S, r.Prime ∧ P₀ < r) →
      (shiftRoots shifts (∏ r ∈ S, r)).card = shifts.card ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp [shiftRoots]
    | @insert r S hrS ih =>
      intro hS
      have hr : r.Prime := (hS r (mem_insert_self r S)).1
      have hrP : P₀ < r := (hS r (mem_insert_self r S)).2
      have hS' : ∀ q ∈ S, q.Prime ∧ P₀ < q := fun q hq => hS q (mem_insert_of_mem hq)
      have hPpos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hS' q hq).1.pos
      have hcop_rS : r.Coprime (∏ q ∈ S, q) := by
        rw [hr.coprime_iff_not_dvd]
        intro hdvd
        obtain ⟨q, hqS, hq⟩ := (hr.prime.dvd_finsetProd_iff _).mp hdvd
        have hqp : q.Prime := (hS' q hqS).1
        exact hrS (((Nat.dvd_prime hqp).mp hq).resolve_left hr.ne_one ▸ hqS)
      rw [Finset.prod_insert hrS, Finset.card_insert_of_notMem hrS, pow_succ',
        card_shiftRoots_mul_coprime hr.pos hPpos hcop_rS,
        card_shiftRoots_prime hr (fun c hc => (hP c hc).trans hrP), ih hS']
  have h := hgen D.primeFactors (fun r hr => ⟨Nat.prime_of_mem_primeFactors hr, gt_of_coprime_factorial hcop hr⟩)
  rwa [hprod] at h

private lemma card_Ioc_mod_eq (N D u : ℕ) (hD : 0 < D) (hu : u < D) :
    (((Ioc 0 N).filter (fun n => n % D = u)).card : ℝ) ≤ (N : ℝ) / (D : ℝ) + 1 ∧
      (N : ℝ) / (D : ℝ) - 1 ≤ (((Ioc 0 N).filter (fun n => n % D = u)).card : ℝ) := by
  -- Every n ∈ (0, N] with n % D = u is of the form k * D + u
  set c := ((Ioc 0 N).filter (fun n => n % D = u)).card
  have hle_mul : c ≤ N / D + 1 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun n => n / D) (t := range (N / D + 1)) ?_ ?_) (by simp)
    · intro n hn
      have hle : n ≤ N := (mem_Ioc.mp (mem_filter.mp hn).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
    · intro n₁ hn₁ n₂ hn₂ hdiv
      dsimp only at hdiv
      have hm1 : n₁ % D = u := (mem_filter.mp hn₁).2
      have hm2 : n₂ % D = u := (mem_filter.mp hn₂).2
      have h1 := Nat.div_add_mod n₁ D
      have h2 := Nat.div_add_mod n₂ D
      rw [hdiv, hm1] at h1
      rw [hm2] at h2
      omega
  have hge_mul : N / D ≤ c := by
    by_cases hu0 : u = 0
    · subst hu0
      have hsub : (Icc 1 (N / D)).card ≤ c := by
        refine Finset.card_le_card_of_injOn (fun k => k * D) ?_ ?_
        · intro k hk
          obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
          have hlo : 0 < k * D := Nat.mul_pos hk1 hD
          have hhi : k * D ≤ N := (Nat.mul_le_mul_right D hk2).trans (Nat.div_mul_le_self N D)
          refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, hhi⟩, Nat.mul_mod_left k D⟩
        · intro k₁ _ k₂ _ hEq
          dsimp only at hEq
          exact Nat.eq_of_mul_eq_mul_right hD hEq
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hsub
    · have hu_pos : 0 < u := Nat.pos_of_ne_zero hu0
      have hsub : (range (N / D)).card ≤ c := by
        refine Finset.card_le_card_of_injOn (fun k => k * D + u) ?_ ?_
        · intro k hk
          have hklt : k < N / D := mem_range.mp hk
          have hlo : 0 < k * D + u := by omega
          have hhi : k * D + u ≤ N := by
            have h1 : (k + 1) * D ≤ (N / D) * D := Nat.mul_le_mul_right D (by omega)
            have h2 : (N / D) * D ≤ N := Nat.div_mul_le_self N D
            nlinarith
          refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, hhi⟩, ?_⟩
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu]
        · intro k₁ _ k₂ _ hEq
          dsimp only at hEq
          have : k₁ * D = k₂ * D := by omega
          exact Nat.eq_of_mul_eq_mul_right hD this
      simpa only [Finset.card_range] using hsub
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hdiv_le : ((N / D : ℕ) : ℝ) ≤ (N : ℝ) / (D : ℝ) := by
    rw [le_div_iff₀ hDpos]
    exact_mod_cast Nat.div_mul_le_self N D
  have hdiv_ge : (N : ℝ) / (D : ℝ) - 1 ≤ ((N / D : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hDpos]
    have hlt : N < (N / D + 1) * D := by
      have := Nat.div_add_mod N D
      have := Nat.mod_lt N hD
      nlinarith
    have hleR : (N : ℝ) ≤ ((N / D + 1 : ℕ) : ℝ) * (D : ℝ) := by exact_mod_cast hlt.le
    push_cast at hleR
    nlinarith
  have hc_le : (c : ℝ) ≤ ((N / D : ℕ) : ℝ) + 1 := by exact_mod_cast hle_mul
  have hc_ge : ((N / D : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hge_mul
  constructor <;> linarith

private lemma count_div_shiftProd {shifts : Finset ℕ} {P₀ N D : ℕ}
    (hP : ∀ c ∈ shifts, c < P₀) (hcop : D.Coprime P₀.factorial) (hsq : Squarefree D) :
    |(((Ioc 0 N).filter (fun n => D ∣ ∏ c ∈ shifts, (n + c))).card : ℝ) -
      (N : ℝ) * gFn shifts.card D| ≤ (shifts.card ^ D.primeFactors.card : ℝ) := by
  have hDpos : 0 < D := Nat.pos_of_ne_zero hsq.ne_zero
  set A := (Ioc 0 N).filter (fun n => D ∣ ∏ c ∈ shifts, (n + c))
  have hmaps : ∀ n ∈ A, n % D ∈ shiftRoots shifts D := by
    intro n hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hDpos),
      (dvd_shiftProd_of_modEq (Nat.mod_modEq n D).symm).mp (mem_filter.mp hn).2⟩
  have hcard_sum : (A.card : ℝ) =
      ∑ u ∈ shiftRoots shifts D, (((Ioc 0 N).filter (fun n => n % D = u)).card : ℝ) := by
    have hNat : A.card = ∑ u ∈ shiftRoots shifts D, (A.filter (fun n => n % D = u)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    rw [hNat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    congr 2
    ext n
    simp only [A, mem_filter]
    constructor
    · rintro ⟨⟨hI, _⟩, hmod⟩; exact ⟨hI, hmod⟩
    · rintro ⟨hI, hmod⟩
      have hmodEq : n ≡ u [MOD D] := by
        rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hu).1)]
      exact ⟨⟨hI, (dvd_shiftProd_of_modEq hmodEq).mpr (mem_filter.mp hu).2⟩, hmod⟩
  have hmain : (N : ℝ) * gFn shifts.card D =
      ∑ _u ∈ shiftRoots shifts D, (N : ℝ) / (D : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, card_shiftRoots_copSqf hP hcop hsq, gFn]
    push_cast
    ring
  rw [hcard_sum, hmain, ← Finset.sum_sub_distrib]
  calc
    |∑ u ∈ shiftRoots shifts D, ((((Ioc 0 N).filter (fun n => n % D = u)).card : ℝ) - (N : ℝ) / (D : ℝ))|
        ≤ ∑ u ∈ shiftRoots shifts D, |(((Ioc 0 N).filter (fun n => n % D = u)).card : ℝ) - (N : ℝ) / (D : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ shiftRoots shifts D, (1 : ℝ) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have ⟨hup, hlo⟩ := card_Ioc_mod_eq N D u hDpos (mem_range.mp (mem_filter.mp hu).1)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = (shifts.card ^ D.primeFactors.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_shiftRoots_copSqf hP hcop hsq]
          push_cast; rfl

private lemma pow_omega_le_self {d P₀ e : ℕ} (hP : d + 1 ≤ P₀)
    (hcop : e.Coprime P₀.factorial) (hsq : Squarefree e) :
    (d : ℝ) ^ e.primeFactors.card ≤ (e : ℝ) := by
  have hprod : ∏ r ∈ e.primeFactors, r = e := Nat.prod_primeFactors_of_squarefree hsq
  have hNat : d ^ e.primeFactors.card ≤ e := by
    calc
      d ^ e.primeFactors.card = ∏ _r ∈ e.primeFactors, d := (Finset.prod_const d).symm
      _ ≤ ∏ r ∈ e.primeFactors, r :=
            Finset.prod_le_prod (fun _ _ => Nat.zero_le d) fun r hr => by
              have hrgt := gt_of_coprime_factorial hcop hr
              omega
      _ = e := hprod
  exact_mod_cast hNat

private lemma selberg_upper_d {shifts : Finset ℕ} {P₀ N z : ℕ}
    (hd : 1 ≤ shifts.card) (hP1 : shifts.card + 1 ≤ P₀)
    (hP2 : ∀ c ∈ shifts, c < P₀) (hz : 1 ≤ z) :
    (((Ioc 0 N).filter (fun n => ∀ c ∈ shifts, (n + c).Prime)).card : ℝ) ≤
      (z : ℝ) + (N : ℝ) / Gval shifts.card P₀.factorial z + (z : ℝ) ^ 4 := by
  set d := shifts.card
  set B := P₀.factorial
  set T := (Ioc 0 N).filter (fun n => ∀ c ∈ shifts, (n + c).Prime)
  set T_small := T.filter (fun n => n ≤ z)
  set T_big := T.filter (fun n => z < n)
  have hsplit : (T.card : ℝ) = (T_small.card : ℝ) + (T_big.card : ℝ) := by
    have hNat : T.card = T_small.card + T_big.card := by
      have hdisj : Disjoint T_small T_big := by
        rw [Finset.disjoint_left]; intro n h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext n; simp only [T_small, T_big, mem_union, mem_filter]
      by_cases hle : n ≤ z
      · have hnot : ¬ z < n := by omega
        simp [hle, hnot]
      · have hgt : z < n := by omega
        simp [hle, hgt]
    exact_mod_cast hNat
  have hsmall : (T_small.card : ℝ) ≤ (z : ℝ) := by
    have hsub : T_small ⊆ Icc 1 z := by
      intro n hn
      have hI := (mem_filter.mp (mem_filter.mp hn).1).1
      exact mem_Icc.mpr ⟨(mem_Ioc.mp hI).1, (mem_filter.mp hn).2⟩
    have := (Finset.card_le_card hsub).trans (by simp : (Icc 1 z).card ≤ z)
    exact_mod_cast this
  -- For n ∈ T_big, no divisor e ∈ copSqf B z with e > 1 divides ∏ c ∈ shifts, (n + c)!
  have hbig_le : (T_big.card : ℝ) ≤
      ∑ n ∈ Ioc 0 N, (∑ e ∈ (copSqf B z).filter (fun e => e ∣ ∏ c ∈ shifts, (n + c)),
        selLam d B z e) ^ 2 := by
    calc
      (T_big.card : ℝ) = ∑ _n ∈ T_big, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ T_big, (∑ e ∈ (copSqf B z).filter (fun e => e ∣ ∏ c ∈ shifts, (n + c)),
            selLam d B z e) ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnT := (mem_filter.mp hn).1
            have hn_gt_z : z < n := (mem_filter.mp hn).2
            have hprimes : ∀ c ∈ shifts, (n + c).Prime := (mem_filter.mp hnT).2
            have hfilt_one : (copSqf B z).filter (fun e => e ∣ ∏ c ∈ shifts, (n + c)) = {1} := by
              ext e
              simp only [mem_filter, copSqf, mem_Icc, mem_singleton]
              constructor
              · rintro ⟨⟨⟨he1, hez⟩, _, _⟩, hdvd⟩
                by_contra hne1
                have hp_min : e.minFac.Prime := Nat.minFac_prime hne1
                have hp_dvd_e : e.minFac ∣ e := Nat.minFac_dvd e
                have hp_le_z : e.minFac ≤ z := (Nat.le_of_dvd (by omega) hp_dvd_e).trans hez
                obtain ⟨c, hcs, hpc⟩ := (hp_min.prime.dvd_finsetProd_iff _).mp (hp_dvd_e.trans hdvd)
                have hnc_p : (n + c).Prime := hprimes c hcs
                have heq : e.minFac = n + c := ((Nat.dvd_prime hnc_p).mp hpc).resolve_left hp_min.ne_one
                omega
              · rintro rfl
                exact ⟨⟨⟨le_rfl, hz⟩, Nat.coprime_one_left _, squarefree_one⟩, one_dvd _⟩
            rw [hfilt_one, Finset.sum_singleton, selLam_one hd hP1 hz]
            norm_num
      _ ≤ ∑ n ∈ Ioc 0 N, (∑ e ∈ (copSqf B z).filter (fun e => e ∣ ∏ c ∈ shifts, (n + c)),
            selLam d B z e) ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (mem_filter.mp (mem_filter.mp hn).1).1)
              (fun _ _ _ => sq_nonneg _)
  -- Expand the square and swap sums
  have hexpand :
      (∑ n ∈ Ioc 0 N, (∑ e ∈ (copSqf B z).filter (fun e => e ∣ ∏ c ∈ shifts, (n + c)),
        selLam d B z e) ^ 2) =
      ∑ e₁ ∈ copSqf B z, ∑ e₂ ∈ copSqf B z,
        selLam d B z e₁ * selLam d B z e₂ *
          (((Ioc 0 N).filter (fun n => Nat.lcm e₁ e₂ ∣ ∏ c ∈ shifts, (n + c))).card : ℝ) := by
    have hsq_exp : ∀ n ∈ Ioc 0 N,
        (∑ e ∈ (copSqf B z).filter (fun e => e ∣ ∏ c ∈ shifts, (n + c)), selLam d B z e) ^ 2 =
        ∑ e₁ ∈ copSqf B z, ∑ e₂ ∈ copSqf B z,
          if Nat.lcm e₁ e₂ ∣ ∏ c ∈ shifts, (n + c) then selLam d B z e₁ * selLam d B z e₂ else 0 := by
      intro n _
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      by_cases h1 : e₁ ∣ ∏ c ∈ shifts, (n + c)
      · rw [if_pos h1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e₂ _ => ?_
        by_cases h2 : e₂ ∣ ∏ c ∈ shifts, (n + c)
        · have hlcm : Nat.lcm e₁ e₂ ∣ ∏ c ∈ shifts, (n + c) := Nat.lcm_dvd h1 h2
          simp [h2, hlcm]
        · have hnot : ¬ Nat.lcm e₁ e₂ ∣ ∏ c ∈ shifts, (n + c) :=
            fun h => h2 ((Nat.dvd_lcm_right e₁ e₂).trans h)
          simp [h2, hnot]
      · rw [if_neg h1]
        symm
        refine Finset.sum_eq_zero fun e₂ _ => ?_
        have hnot : ¬ Nat.lcm e₁ e₂ ∣ ∏ c ∈ shifts, (n + c) :=
          fun h => h1 ((Nat.dvd_lcm_left e₁ e₂).trans h)
        simp [hnot]
    rw [Finset.sum_congr rfl hsq_exp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain_err :
      (∑ e₁ ∈ copSqf B z, ∑ e₂ ∈ copSqf B z,
        selLam d B z e₁ * selLam d B z e₂ *
          (((Ioc 0 N).filter (fun n => Nat.lcm e₁ e₂ ∣ ∏ c ∈ shifts, (n + c))).card : ℝ)) ≤
      (N : ℝ) / Gval d B z + (z : ℝ) ^ 4 := by
    have hsplit_sum :
        (∑ e₁ ∈ copSqf B z, ∑ e₂ ∈ copSqf B z,
          selLam d B z e₁ * selLam d B z e₂ *
            (((Ioc 0 N).filter (fun n => Nat.lcm e₁ e₂ ∣ ∏ c ∈ shifts, (n + c))).card : ℝ)) =
        (N : ℝ) * (∑ e₁ ∈ copSqf B z, ∑ e₂ ∈ copSqf B z,
          selLam d B z e₁ * selLam d B z e₂ * gFn d (Nat.lcm e₁ e₂)) +
        ∑ e₁ ∈ copSqf B z, ∑ e₂ ∈ copSqf B z,
          selLam d B z e₁ * selLam d B z e₂ *
            ((((Ioc 0 N).filter (fun n => Nat.lcm e₁ e₂ ∣ ∏ c ∈ shifts, (n + c))).card : ℝ) -
              (N : ℝ) * gFn d (Nat.lcm e₁ e₂)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e₂ _ => by ring
    rw [hsplit_sum, selberg_quadratic_form hd hP1 hz, ← div_eq_mul_inv]
    refine add_le_add le_rfl ?_
    calc
      (∑ e₁ ∈ copSqf B z, ∑ e₂ ∈ copSqf B z,
        selLam d B z e₁ * selLam d B z e₂ *
          ((((Ioc 0 N).filter (fun n => Nat.lcm e₁ e₂ ∣ ∏ c ∈ shifts, (n + c))).card : ℝ) -
            (N : ℝ) * gFn d (Nat.lcm e₁ e₂)))
          ≤ ∑ e₁ ∈ copSqf B z, ∑ e₂ ∈ copSqf B z, (z : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun e₁ he₁ => Finset.sum_le_sum fun e₂ he₂ => ?_
            obtain ⟨hI₁, hcop₁, hsq₁⟩ := mem_filter.mp he₁
            obtain ⟨hI₂, hcop₂, hsq₂⟩ := mem_filter.mp he₂
            have hlcm_cop : (Nat.lcm e₁ e₂).Coprime B :=
              (hcop₁.mul_left hcop₂).coprime_dvd_left (Nat.lcm_dvd_mul e₁ e₂)
            have hlcm_sq : Squarefree (Nat.lcm e₁ e₂) := by
              rw [Nat.squarefree_iff_prime_squarefree]
              intro p hp hdvd
              have hd1 : p * p ∣ e₁ * e₂ := hdvd.trans (Nat.lcm_dvd_mul e₁ e₂)
              have hp_not1 : ¬ p * p ∣ e₁ := (Nat.squarefree_iff_prime_squarefree.mp hsq₁) p hp
              have hp_not2 : ¬ p * p ∣ e₂ := (Nat.squarefree_iff_prime_squarefree.mp hsq₂) p hp
              -- Actually easier: p^2 ∣ lcm e₁ e₂ ↔ p^2 ∣ e₁ ∨ p^2 ∣ e₂ for prime p!
              have hfac : (Nat.lcm e₁ e₂).factorization p = max (e₁.factorization p) (e₂.factorization p) := by
                have h1p : e₁ ≠ 0 := hsq₁.ne_zero
                have h2p : e₂ ≠ 0 := hsq₂.ne_zero
                exact Nat.factorization_lcm h1p h2p ▸ rfl
              have h2le : 2 ≤ (Nat.lcm e₁ e₂).factorization p := by
                have hlcm_ne : Nat.lcm e₁ e₂ ≠ 0 := (Nat.lcm_pos (mem_Icc.mp hI₁).1 (mem_Icc.mp hI₂).1).ne'
                exact (hp.pow_dvd_iff_le_factorization hlcm_ne).mp (by simpa [sq] using hdvd)
              rw [hfac] at h2le
              rcases le_max_iff.mp h2le with h1 | h2
              · exact hp_not1 (by simpa [sq] using (hp.pow_dvd_iff_le_factorization hsq₁.ne_zero).mpr h1)
              · exact hp_not2 (by simpa [sq] using (hp.pow_dvd_iff_le_factorization hsq₂.ne_zero).mpr h2)
            have hrem := count_div_shiftProd (N := N) hP2 hlcm_cop hlcm_sq
            have hl1 := abs_selLam_le_one hd hP1 hz he₁
            have hl2 := abs_selLam_le_one hd hP1 hz he₂
            have hpow_le : (d : ℝ) ^ (Nat.lcm e₁ e₂).primeFactors.card ≤ (z : ℝ) ^ 2 := by
              have h1 := pow_omega_le_self hP1 hlcm_cop hlcm_sq
              have h2 : Nat.lcm e₁ e₂ ≤ z * z :=
                (Nat.le_of_dvd (Nat.mul_pos (mem_Icc.mp hI₁).1 (mem_Icc.mp hI₂).1) (Nat.lcm_dvd_mul e₁ e₂)).trans
                  (Nat.mul_le_mul (mem_Icc.mp hI₁).2 (mem_Icc.mp hI₂).2)
              have h2R : (Nat.lcm e₁ e₂ : ℝ) ≤ (z : ℝ) ^ 2 := by
                rw [sq]; exact_mod_cast h2
              exact h1.trans h2R
            set rem : ℝ :=
              (((Ioc 0 N).filter (fun n => Nat.lcm e₁ e₂ ∣ ∏ c ∈ shifts, (n + c))).card : ℝ) -
                (N : ℝ) * gFn d (Nat.lcm e₁ e₂)
            have hrem' : |rem| ≤ (d : ℝ) ^ (Nat.lcm e₁ e₂).primeFactors.card := hrem
            calc
              selLam d B z e₁ * selLam d B z e₂ * rem
                  ≤ |selLam d B z e₁ * selLam d B z e₂ * rem| := le_abs_self _
              _ = |selLam d B z e₁| * |selLam d B z e₂| * |rem| := by rw [abs_mul, abs_mul]
              _ ≤ 1 * 1 * (d : ℝ) ^ (Nat.lcm e₁ e₂).primeFactors.card :=
                    mul_le_mul (mul_le_mul hl1 hl2 (abs_nonneg _) zero_le_one) hrem' (abs_nonneg _) (by norm_num)
              _ ≤ (z : ℝ) ^ 2 := by linarith
      _ ≤ (z : ℝ) ^ 4 := by
            have hcard : ((copSqf B z).card : ℝ) ≤ (z : ℝ) := by
              have : (copSqf B z).card ≤ z := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
              exact_mod_cast this
            have hcard_sq : ((copSqf B z).card : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
            simp only [Finset.sum_const, nsmul_eq_mul]
            calc
              ((copSqf B z).card : ℝ) * (((copSqf B z).card : ℝ) * (z : ℝ) ^ 2)
                  = ((copSqf B z).card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by ring
              _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcard_sq (sq_nonneg _)
              _ = (z : ℝ) ^ 4 := by ring
  linarith

/- Section 4: Lower Bounds on `Gval 2 B z` and `Gval 3 B z` via `B`-Coprime Harmonic Sums -/

private lemma coprime_harmonic_lower {B M : ℕ} (hB : 1 ≤ B) (hM : 1 ≤ M) :
    Real.log (((M - 1) / B + 2 : ℕ) : ℝ) / (B : ℝ) ≤
      ∑ u ∈ (Icc 1 M).filter (fun u : ℕ => u.Coprime B), (1 : ℝ) / (u : ℝ) := by
  set K := (M - 1) / B + 1
  have hlog_step : ∀ j : ℕ,
      Real.log ((j + 2 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    intro j
    have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hdiv : ((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) = 1 + (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hjpos.ne']; ring
    rw [← Real.log_div (by positivity) hjpos.ne', hdiv]
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((j + 1 : ℕ) : ℝ))]
  have htel : Real.log ((K + 1 : ℕ) : ℝ) ≤ ∑ j ∈ range K, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    have hsum_tel :
        (∑ j ∈ range K, (Real.log ((j + 2 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ))) =
        Real.log ((K + 1 : ℕ) : ℝ) - Real.log ((1 : ℕ) : ℝ) := by
      simpa [add_assoc] using Finset.sum_range_sub (fun j => Real.log ((j + 1 : ℕ) : ℝ)) K
    have hlog1 : Real.log ((1 : ℕ) : ℝ) = 0 := by simp
    rw [hlog1, sub_zero] at hsum_tel
    rw [← hsum_tel]
    exact Finset.sum_le_sum fun j _ => hlog_step j
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hstep2 :
      (∑ j ∈ range K, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) / (B : ℝ) ≤
      ∑ j ∈ range K, (1 : ℝ) / ((1 + j * B : ℕ) : ℝ) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hle : (1 + j * B : ℕ) ≤ (j + 1) * B := by nlinarith
    have hleR : ((1 + j * B : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (B : ℝ) := by exact_mod_cast hle
    have hpos1 : (0 : ℝ) < ((1 + j * B : ℕ) : ℝ) := by positivity
    rw [← div_eq_mul_inv, div_div]
    exact one_div_le_one_div_of_le hpos1 hleR
  have hstep3 :
      (∑ j ∈ range K, (1 : ℝ) / ((1 + j * B : ℕ) : ℝ)) ≤
      ∑ u ∈ (Icc 1 M).filter (fun u : ℕ => u.Coprime B), (1 : ℝ) / (u : ℝ) := by
    have hinj : Set.InjOn (fun j : ℕ => 1 + j * B) (range K : Set ℕ) := by
      intro j₁ _ j₂ _ hEq
      dsimp only at hEq
      have : j₁ * B = j₂ * B := by omega
      exact Nat.eq_of_mul_eq_mul_right hB this
    rw [← Finset.sum_image (f := fun u : ℕ => (1 : ℝ) / (u : ℝ)) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro u hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
    have hjlt : j ≤ (M - 1) / B := by
      have := mem_range.mp hj
      omega
    have hleM : 1 + j * B ≤ M := by
      have h1 : j * B ≤ ((M - 1) / B) * B := Nat.mul_le_mul_right B hjlt
      have h2 : ((M - 1) / B) * B ≤ M - 1 := Nat.div_mul_le_self (M - 1) B
      omega
    have hcop : (1 + j * B).Coprime B := by
      rw [Nat.coprime_comm]
      have : Nat.gcd B (1 + j * B) = Nat.gcd B 1 := by
        rw [add_comm, mul_comm j B, Nat.gcd_mul_left_add_right]
      exact this.trans (Nat.gcd_one_right B)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hleM⟩, hcop⟩
  have hK1 : K + 1 = (M - 1) / B + 2 := by omega
  rw [← hK1]
  exact (div_le_div_of_nonneg_right htel hBpos.le).trans (hstep2.trans hstep3)

private lemma geom_sum_d_div_le {d r : ℕ} (hd : 1 ≤ d) (hr : d + 2 ≤ r) (M : ℕ) :
    (∑ k ∈ Icc 1 M, ((d : ℝ) / (r : ℝ)) ^ k) ≤ (d : ℝ) / ((r : ℝ) - (d : ℝ)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlt : (d : ℝ) / (r : ℝ) < 1 := by
    rw [div_lt_one hrpos]
    exact_mod_cast (by omega : d < r)
  have hne : (d : ℝ) / (r : ℝ) ≠ 1 := hlt.ne
  have hgeom : (∑ k ∈ range (M + 1), ((d : ℝ) / (r : ℝ)) ^ k) * (1 - (d : ℝ) / (r : ℝ)) =
      1 - ((d : ℝ) / (r : ℝ)) ^ (M + 1) := by
    have := geom_sum_mul ((d : ℝ) / (r : ℝ)) (M + 1)
    linarith
  have hsplit : (∑ k ∈ range (M + 1), ((d : ℝ) / (r : ℝ)) ^ k) =
      1 + ∑ k ∈ Icc 1 M, ((d : ℝ) / (r : ℝ)) ^ k := by
    have hrng : range (M + 1) = insert 0 (Icc 1 M) := by
      ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hrng, Finset.sum_insert (by simp), pow_zero]
  rw [hsplit] at hgeom
  have h1sub : (0 : ℝ) < 1 - (d : ℝ) / (r : ℝ) := sub_pos.mpr hlt
  have hpow_nn : (0 : ℝ) ≤ ((d : ℝ) / (r : ℝ)) ^ (M + 1) := by positivity
  have hle : (1 + ∑ k ∈ Icc 1 M, ((d : ℝ) / (r : ℝ)) ^ k) * (1 - (d : ℝ) / (r : ℝ)) ≤ 1 := by
    linarith
  have hsub_pos : (0 : ℝ) < (r : ℝ) - (d : ℝ) := by
    have : (d : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : d < r)
    linarith
  have hrhs : (1 : ℝ) / (1 - (d : ℝ) / (r : ℝ)) - 1 = (d : ℝ) / ((r : ℝ) - (d : ℝ)) := by
    field_simp [hrpos.ne', hsub_pos.ne']
    ring
  have hdiv : 1 + ∑ k ∈ Icc 1 M, ((d : ℝ) / (r : ℝ)) ^ k ≤ 1 / (1 - (d : ℝ) / (r : ℝ)) :=
    (le_div_iff₀ h1sub).mpr hle
  linarith

private lemma nat_add_one_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ']
    omega

private lemma d3_pow_bound_aux (k : ℕ) :
    ((range (k + 1) ×ˢ range (k + 1)).filter (fun ij : ℕ × ℕ => ij.1 + ij.2 ≤ k)).card ≤ 3 ^ k := by
  have hlin : ∀ m : ℕ, m + 2 ≤ 2 * 3 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ihm => rw [pow_succ']; omega
  induction k with
  | zero =>
    have : ((range 1 ×ˢ range 1).filter (fun ij : ℕ × ℕ => ij.1 + ij.2 ≤ 0)) = {(0, 0)} := by
      ext ⟨a, b⟩; simp [mem_filter]
    rw [this]; norm_num
  | succ k ih =>
    set A := (range (k + 2) ×ˢ range (k + 2)).filter (fun ij : ℕ × ℕ => ij.1 + ij.2 ≤ k + 1)
    set A1 := (range (k + 1) ×ˢ range (k + 1)).filter (fun ij : ℕ × ℕ => ij.1 + ij.2 ≤ k)
    set A2 := A.filter (fun ij : ℕ × ℕ => ij.1 + ij.2 = k + 1)
    have hsub : A ⊆ A1 ∪ A2 := by
      rintro ⟨i, j⟩ h
      simp only [A, A1, A2, mem_union, mem_filter, mem_product, mem_range] at h ⊢
      by_cases heq : i + j = k + 1
      · right; exact ⟨h, heq⟩
      · left; exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hA2 : A2.card ≤ k + 2 := by
      refine le_trans (Finset.card_le_card_of_injOn Prod.fst (t := range (k + 2)) ?_ ?_) (by simp)
      · rintro ⟨i, j⟩ h
        have := (mem_filter.mp h).2
        exact mem_range.mpr (by omega)
      · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hEq
        have he1 := (mem_filter.mp h₁).2
        have he2 := (mem_filter.mp h₂).2
        simp only at hEq
        exact Prod.ext hEq (by omega)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le A1 A2)
    rw [pow_succ']
    have := hlin k
    omega

private def d3 (n : ℕ) : ℕ :=
  ((n.divisors ×ˢ n.divisors).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 ∣ n)).card

private lemma d3_one : d3 1 = 1 := by
  unfold d3
  have : ((Nat.divisors 1 ×ˢ Nat.divisors 1).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 ∣ 1)) = {(1, 1)} := by
    ext ⟨a, b⟩; simp [mem_filter]
  rw [this]; simp

private lemma d3_mul_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    d3 (a * b) = d3 a * d3 b := by
  unfold d3
  rw [← Finset.card_product]
  refine Finset.card_bij (fun p _ => ((Nat.gcd p.1 a, Nat.gcd p.2 a), (Nat.gcd p.1 b, Nat.gcd p.2 b))) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hprod, hdvd⟩ := mem_filter.mp hxy
    have hxa : Nat.gcd x a ∣ a := Nat.gcd_dvd_right x a
    have hya : Nat.gcd y a ∣ a := Nat.gcd_dvd_right y a
    have hxb : Nat.gcd x b ∣ b := Nat.gcd_dvd_right x b
    have hyb : Nat.gcd y b ∣ b := Nat.gcd_dvd_right y b
    have hx_eq : x = Nat.gcd x a * Nat.gcd x b := by
      have hx_dvd : x ∣ a * b := (Nat.mem_divisors.mp (mem_product.mp hprod).1).1
      rw [← hcop.gcd_mul, Nat.gcd_eq_left hx_dvd]
    have hy_eq : y = Nat.gcd y a * Nat.gcd y b := by
      have hy_dvd : y ∣ a * b := (Nat.mem_divisors.mp (mem_product.mp hprod).2).1
      rw [← hcop.gcd_mul, Nat.gcd_eq_left hy_dvd]
    have hdvd_a : Nat.gcd x a * Nat.gcd y a ∣ a := by
      have h1 : Nat.gcd x a * Nat.gcd y a ∣ a * b := by
        rw [hx_eq, hy_eq] at hdvd
        exact dvd_trans ⟨Nat.gcd x b * Nat.gcd y b, by ring⟩ hdvd
      have hcop_b : (Nat.gcd x a * Nat.gcd y a).Coprime b :=
        (hcop.coprime_dvd_left hxa).mul_left (hcop.coprime_dvd_left hya)
      exact hcop_b.dvd_of_dvd_mul_right h1
    have hdvd_b : Nat.gcd x b * Nat.gcd y b ∣ b := by
      have h1 : Nat.gcd x b * Nat.gcd y b ∣ a * b := by
        rw [hx_eq, hy_eq] at hdvd
        exact dvd_trans ⟨Nat.gcd x a * Nat.gcd y a, by ring⟩ hdvd
      have hcop_a : (Nat.gcd x b * Nat.gcd y b).Coprime a :=
        (hcop.symm.coprime_dvd_left hxb).mul_left (hcop.symm.coprime_dvd_left hyb)
      exact hcop_a.dvd_of_dvd_mul_left h1
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hxa, ha.ne'⟩, Nat.mem_divisors.mpr ⟨hya, ha.ne'⟩⟩, hdvd_a⟩,
       mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hxb, hb.ne'⟩, Nat.mem_divisors.mpr ⟨hyb, hb.ne'⟩⟩, hdvd_b⟩⟩
  · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hEq
    have hx1 : x₁ = Nat.gcd x₁ a * Nat.gcd x₁ b := by
      rw [← hcop.gcd_mul, Nat.gcd_eq_left (Nat.mem_divisors.mp (mem_product.mp (mem_filter.mp h₁).1).1).1]
    have hy1 : y₁ = Nat.gcd y₁ a * Nat.gcd y₁ b := by
      rw [← hcop.gcd_mul, Nat.gcd_eq_left (Nat.mem_divisors.mp (mem_product.mp (mem_filter.mp h₁).1).2).1]
    have hx2 : x₂ = Nat.gcd x₂ a * Nat.gcd x₂ b := by
      rw [← hcop.gcd_mul, Nat.gcd_eq_left (Nat.mem_divisors.mp (mem_product.mp (mem_filter.mp h₂).1).1).1]
    have hy2 : y₂ = Nat.gcd y₂ a * Nat.gcd y₂ b := by
      rw [← hcop.gcd_mul, Nat.gcd_eq_left (Nat.mem_divisors.mp (mem_product.mp (mem_filter.mp h₂).1).2).1]
    have hxa : Nat.gcd x₁ a = Nat.gcd x₂ a := congrArg (fun t => t.1.1) hEq
    have hya : Nat.gcd y₁ a = Nat.gcd y₂ a := congrArg (fun t => t.1.2) hEq
    have hxb : Nat.gcd x₁ b = Nat.gcd x₂ b := congrArg (fun t => t.2.1) hEq
    have hyb : Nat.gcd y₁ b = Nat.gcd y₂ b := congrArg (fun t => t.2.2) hEq
    exact Prod.ext (by rw [hx1, hx2, hxa, hxb]) (by rw [hy1, hy2, hya, hyb])
  · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ h
    obtain ⟨h1, h2⟩ := mem_product.mp h
    obtain ⟨hp1, hd1⟩ := mem_filter.mp h1
    obtain ⟨hp2, hd2⟩ := mem_filter.mp h2
    have hx1 : x₁ ∣ a := (Nat.mem_divisors.mp (mem_product.mp hp1).1).1
    have hy1 : y₁ ∣ a := (Nat.mem_divisors.mp (mem_product.mp hp1).2).1
    have hx2 : x₂ ∣ b := (Nat.mem_divisors.mp (mem_product.mp hp2).1).1
    have hy2 : y₂ ∣ b := (Nat.mem_divisors.mp (mem_product.mp hp2).2).1
    refine ⟨(x₁ * x₂, y₁ * y₂), ?_, ?_⟩
    · refine mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul hx1 hx2, (Nat.mul_pos ha hb).ne'⟩,
        Nat.mem_divisors.mpr ⟨mul_dvd_mul hy1 hy2, (Nat.mul_pos ha hb).ne'⟩⟩, ?_⟩
      have : (x₁ * x₂) * (y₁ * y₂) = (x₁ * y₁) * (x₂ * y₂) := by ring
      rw [this]
      exact mul_dvd_mul hd1 hd2
    · have gx1 : Nat.gcd (x₁ * x₂) a = x₁ := by
        rw [(hcop.symm.coprime_dvd_left hx2).gcd_mul_right_cancel, Nat.gcd_eq_left hx1]
      have gy1 : Nat.gcd (y₁ * y₂) a = y₁ := by
        rw [(hcop.symm.coprime_dvd_left hy2).gcd_mul_right_cancel, Nat.gcd_eq_left hy1]
      have gx2 : Nat.gcd (x₁ * x₂) b = x₂ := by
        rw [(hcop.coprime_dvd_left hx1).gcd_mul_left_cancel, Nat.gcd_eq_left hx2]
      have gy2 : Nat.gcd (y₁ * y₂) b = y₂ := by
        rw [(hcop.coprime_dvd_left hy1).gcd_mul_left_cancel, Nat.gcd_eq_left hy2]
      simp [gx1, gy1, gx2, gy2]

private lemma d3_prime_pow_le {r : ℕ} (hr : r.Prime) (k : ℕ) : d3 (r ^ k) ≤ 3 ^ k := by
  unfold d3
  refine le_trans ?_ (d3_pow_bound_aux k)
  refine Finset.card_le_card_of_injOn (fun ab : ℕ × ℕ => (ab.1.factorization r, ab.2.factorization r)) ?_ ?_
  · rintro ⟨a, b⟩ hab
    obtain ⟨hprod, hdvd⟩ := mem_filter.mp hab
    have ha : a ∣ r ^ k := (Nat.mem_divisors.mp (mem_product.mp hprod).1).1
    have hb : b ∣ r ^ k := (Nat.mem_divisors.mp (mem_product.mp hprod).2).1
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hr).mp ha
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hr).mp hb
    have hmul : r ^ (i + j) ∣ r ^ k := by simpa [pow_add] using hdvd
    have hij : i + j ≤ k := (Nat.pow_dvd_pow_iff_le_right hr.one_lt).mp hmul
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, ?_⟩
    · simp only [hr.factorization_pow, Finsupp.single_eq_same]; omega
    · simp only [hr.factorization_pow, Finsupp.single_eq_same]; omega
    · simp only [hr.factorization_pow, Finsupp.single_eq_same]; exact hij
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq
    obtain ⟨i₁, _, rfl⟩ := (Nat.dvd_prime_pow hr).mp (Nat.mem_divisors.mp (mem_product.mp (mem_filter.mp h₁).1).1).1
    obtain ⟨j₁, _, rfl⟩ := (Nat.dvd_prime_pow hr).mp (Nat.mem_divisors.mp (mem_product.mp (mem_filter.mp h₁).1).2).1
    obtain ⟨i₂, _, rfl⟩ := (Nat.dvd_prime_pow hr).mp (Nat.mem_divisors.mp (mem_product.mp (mem_filter.mp h₂).1).1).1
    obtain ⟨j₂, _, rfl⟩ := (Nat.dvd_prime_pow hr).mp (Nat.mem_divisors.mp (mem_product.mp (mem_filter.mp h₂).1).2).1
    simp only [hr.factorization_pow, Finsupp.single_eq_same, Prod.mk.injEq] at hEq
    rw [hEq.1, hEq.2]

private lemma sum_mult_div_le_hFn_prod {d P₀ : ℕ} (f : ℕ → ℕ) (hd : 1 ≤ d) (hP : d + 1 ≤ P₀)
    (hf1 : f 1 = 1)
    (hfmul : ∀ a b, 0 < a → 0 < b → a.Coprime b → f (a * b) = f a * f b)
    (hfpow : ∀ r k, r.Prime → P₀ < r → f (r ^ k) ≤ d ^ k)
    (S : Finset ℕ) (z : ℕ) (hS : ∀ r ∈ S, r.Prime ∧ P₀ < r) :
    (∑ n ∈ (Icc 1 z).filter (fun n => n.primeFactors = S), (f n : ℝ) / (n : ℝ)) ≤
      ∏ r ∈ S, (d : ℝ) / ((r : ℝ) - (d : ℝ)) := by
  induction S using Finset.induction_on generalizing z with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Icc 1 z).filter (fun n : ℕ => n.primeFactors = ∅) ⊆ {1} := by
      intro n hn
      obtain ⟨hI, hpf⟩ := mem_filter.mp hn
      have hn1 : 1 ≤ n := (mem_Icc.mp hI).1
      rw [mem_singleton]
      by_contra hne
      have hmin : n.minFac.Prime := Nat.minFac_prime hne
      have : n.minFac ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hmin, Nat.minFac_dvd n, by omega⟩
      rw [hpf] at this
      exact Finset.notMem_empty _ this
    calc
      (∑ n ∈ (Icc 1 z).filter (fun n : ℕ => n.primeFactors = ∅), (f n : ℝ) / (n : ℝ))
          ≤ ∑ n ∈ ({1} : Finset ℕ), (f n : ℝ) / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp [hf1]
  | @insert r S hrS ih =>
    have hr : r.Prime := (hS r (mem_insert_self r S)).1
    have hrP : P₀ < r := (hS r (mem_insert_self r S)).2
    have hS' : ∀ q ∈ S, q.Prime ∧ P₀ < q := fun q hq => hS q (mem_insert_of_mem hq)
    rw [Finset.prod_insert hrS]
    set Mset := (Icc 1 z).filter (fun m : ℕ => m.primeFactors = S)
    have hsub :
        (Icc 1 z).filter (fun n => n.primeFactors = insert r S) ⊆
          (Icc 1 z ×ˢ Mset).image (fun km => r ^ km.1 * km.2) := by
      intro n hn
      obtain ⟨hI, hpf⟩ := mem_filter.mp hn
      have hn_pos : 0 < n := (mem_Icc.mp hI).1
      have hn_le : n ≤ z := (mem_Icc.mp hI).2
      set k := n.factorization r
      have hr_mem : r ∈ n.primeFactors := by rw [hpf]; exact mem_insert_self r S
      have hk1 : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hr hn_pos.ne' (Nat.dvd_of_mem_primeFactors hr_mem)
      set m := n / r ^ k
      have hrk_dvd : r ^ k ∣ n := Nat.ordProj_dvd n r
      have hnm : r ^ k * m = n := Nat.mul_div_cancel' hrk_dvd
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn_pos hrk_dvd) (pow_pos hr.pos k)
      have hm_le : m ≤ z := (Nat.div_le_self n (r ^ k)).trans hn_le
      have hk_le : k ≤ z := by
        have h1 : k ≤ 2 ^ k := (Nat.lt_two_pow_self).le
        have h2 : 2 ^ k ≤ r ^ k := Nat.pow_le_pow_left hr.two_le k
        have h3 : r ^ k ≤ n := Nat.le_of_dvd hn_pos hrk_dvd
        omega
      have hr_ndvd_m : ¬ r ∣ m := Nat.not_dvd_ordCompl hr hn_pos.ne'
      have hcop_rm : (r ^ k).Coprime m := (hr.coprime_iff_not_dvd.mpr hr_ndvd_m).pow_left k
      have hmpf : m.primeFactors = S := by
        have h1 : n.primeFactors = insert r m.primeFactors := by
          rw [← hnm, hcop_rm.primeFactors_mul, Nat.primeFactors_pow r (by omega : k ≠ 0),
            hr.primeFactors, Finset.singleton_union]
        rw [hpf] at h1
        have hr_not_m : r ∉ m.primeFactors := fun h => hr_ndvd_m (Nat.dvd_of_mem_primeFactors h)
        ext q
        constructor
        · intro hq
          have : q ∈ insert r S := by rw [h1]; exact mem_insert_of_mem hq
          exact (mem_insert.mp this).resolve_left (fun h => hr_not_m (h ▸ hq))
        · intro hq
          have : q ∈ insert r m.primeFactors := by rw [← h1]; exact mem_insert_of_mem hq
          exact (mem_insert.mp this).resolve_left (fun h => hrS (h ▸ hq))
      exact mem_image.mpr ⟨(k, m), mem_product.mpr ⟨mem_Icc.mpr ⟨hk1, hk_le⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hm_pos, hm_le⟩, hmpf⟩⟩, hnm⟩
    have hprod_bound :
        (∑ n ∈ (Icc 1 z ×ˢ Mset).image (fun km => r ^ km.1 * km.2), (f n : ℝ) / (n : ℝ)) ≤
        (∑ k ∈ Icc 1 z, ((d : ℝ) / (r : ℝ)) ^ k) * ∑ m ∈ Mset, (f m : ℝ) / (m : ℝ) := by
      have h1 : (∑ n ∈ (Icc 1 z ×ˢ Mset).image (fun km => r ^ km.1 * km.2), (f n : ℝ) / (n : ℝ)) ≤
          ∑ km ∈ Icc 1 z ×ˢ Mset, (f (r ^ km.1 * km.2) : ℝ) / ((r ^ km.1 * km.2 : ℕ) : ℝ) :=
        Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      refine h1.trans ?_
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm_pos : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
      have hmpf : m.primeFactors = S := (mem_filter.mp hm).2
      have hr_ndvd_m : ¬ r ∣ m := by
        intro hdvd
        have : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hdvd, hm_pos.ne'⟩
        rw [hmpf] at this
        exact hrS this
      have hcop_rm : (r ^ k).Coprime m := (hr.coprime_iff_not_dvd.mpr hr_ndvd_m).pow_left k
      rw [hfmul (r ^ k) m (pow_pos hr.pos k) hm_pos hcop_rm, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hfk : (f (r ^ k) : ℝ) ≤ (d : ℝ) ^ k := by exact_mod_cast hfpow r k hr hrP
      rw [div_pow, Nat.cast_pow]
      exact div_le_div_of_nonneg_right hfk (by positivity)
    have hstep1 :
        (∑ n ∈ (Icc 1 z).filter (fun n => n.primeFactors = insert r S), (f n : ℝ) / (n : ℝ)) ≤
        (∑ k ∈ Icc 1 z, ((d : ℝ) / (r : ℝ)) ^ k) * ∑ m ∈ Mset, (f m : ℝ) / (m : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hprod_bound
    have hnn_r : (0 : ℝ) ≤ (d : ℝ) / ((r : ℝ) - (d : ℝ)) := by
      have : (d : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : d < r)
      exact div_nonneg (Nat.cast_nonneg d) (by linarith)
    exact hstep1.trans (mul_le_mul (geom_sum_d_div_le hd (by omega) z) (ih z hS')
      (Finset.sum_nonneg fun _ _ => by positivity) hnn_r)

private lemma sum_mult_le_Gval {d P₀ z : ℕ} (f : ℕ → ℕ) (hd : 1 ≤ d) (hP : d + 1 ≤ P₀)
    (hf1 : f 1 = 1)
    (hfmul : ∀ a b, 0 < a → 0 < b → a.Coprime b → f (a * b) = f a * f b)
    (hfpow : ∀ r k, r.Prime → P₀ < r → f (r ^ k) ≤ d ^ k) :
    (∑ n ∈ (Icc 1 z).filter (fun n : ℕ => n.Coprime P₀.factorial), (f n : ℝ) / (n : ℝ)) ≤
      Gval d P₀.factorial z := by
  set A := (Icc 1 z).filter (fun n : ℕ => n.Coprime P₀.factorial)
  let rad : ℕ → ℕ := fun n => ∏ r ∈ n.primeFactors, r
  have hmaps : ∀ n ∈ A, rad n ∈ copSqf P₀.factorial z := by
    intro n hn
    obtain ⟨hI, hcop⟩ := mem_filter.mp hn
    have hn_pos : 0 < n := (mem_Icc.mp hI).1
    have hrad_dvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
    have hrad_pos : 0 < rad n := Finset.prod_pos fun r hr => (Nat.prime_of_mem_primeFactors hr).pos
    have hrad_le : rad n ≤ z := (Nat.le_of_dvd hn_pos hrad_dvd).trans (mem_Icc.mp hI).2
    have hrad_sq : Squarefree (rad n) := by
      have hgen : ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime) → Squarefree (∏ r ∈ T, r) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert r T hrT ihT =>
          intro hT
          have hr : r.Prime := hT r (mem_insert_self r T)
          have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
          have hcop_rT : r.Coprime (∏ q ∈ T, q) := by
            rw [hr.coprime_iff_not_dvd]
            intro hdvd
            obtain ⟨q, hqT, hq⟩ := (hr.prime.dvd_finsetProd_iff _).mp hdvd
            exact hrT (((Nat.dvd_prime (hT' q hqT)).mp hq).resolve_left hr.ne_one ▸ hqT)
          rw [Finset.prod_insert hrT]
          exact (Nat.squarefree_mul hcop_rT).mpr ⟨hr.squarefree, ihT hT'⟩
      exact hgen n.primeFactors (fun r hr => Nat.prime_of_mem_primeFactors hr)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hrad_pos, hrad_le⟩, hcop.coprime_dvd_left hrad_dvd, hrad_sq⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold Gval
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨_, heCop, heSq⟩ := mem_filter.mp he
  have hsub : A.filter (fun n => rad n = e) ⊆ (Icc 1 z).filter (fun n => n.primeFactors = e.primeFactors) := by
    intro n hn
    obtain ⟨hnA, hrad_eq⟩ := mem_filter.mp hn
    have hI := (mem_filter.mp hnA).1
    have hpf_rad : (rad n).primeFactors = n.primeFactors := by
      have hrad_sq : Squarefree (rad n) := hrad_eq ▸ heSq
      ext r
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hr, hdvd, _⟩
        obtain ⟨q, hqpf, hq⟩ := (hr.prime.dvd_finsetProd_iff _).mp hdvd
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
        have hrq : r = q := ((Nat.dvd_prime hqp).mp hq).resolve_left hr.ne_one
        rw [hrq]; exact Nat.mem_primeFactors.mp hqpf
      · intro ⟨hr, hdvd, hne⟩
        have hmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hdvd, hne⟩
        exact ⟨hr, Finset.dvd_prod_of_mem _ hmem, hrad_sq.ne_zero⟩
    exact mem_filter.mpr ⟨hI, by rw [← hpf_rad, hrad_eq]⟩
  calc
    (∑ n ∈ A.filter (fun n => rad n = e), (f n : ℝ) / (n : ℝ))
        ≤ ∑ n ∈ (Icc 1 z).filter (fun n => n.primeFactors = e.primeFactors), (f n : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ hFn d e :=
          sum_mult_div_le_hFn_prod f hd hP hf1 hfmul hfpow e.primeFactors z
            (fun r hr => ⟨Nat.prime_of_mem_primeFactors hr, gt_of_coprime_factorial heCop hr⟩)

private lemma Gval_two_lower {P₀ z : ℕ} (hP : 3 ≤ P₀) (hz : 1 ≤ z) :
    (Real.log (((Nat.sqrt z - 1) / P₀.factorial + 2 : ℕ) : ℝ) / (P₀.factorial : ℝ)) ^ 2 ≤
      Gval 2 P₀.factorial z := by
  set B := P₀.factorial
  have hB : 1 ≤ B := Nat.factorial_pos P₀
  set M := Nat.sqrt z
  have hM : 1 ≤ M := Nat.le_sqrt.mpr (by omega)
  set U := (Icc 1 M).filter (fun u : ℕ => u.Coprime B)
  have hharm := coprime_harmonic_lower hB hM
  have hge1 : 1 ≤ (M - 1) / B + 2 := Nat.succ_le_succ (Nat.zero_le _)
  have hlog_nn : 0 ≤ Real.log (((M - 1) / B + 2 : ℕ) : ℝ) / (B : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hge1)) (Nat.cast_nonneg B)
  have hsq : (Real.log (((M - 1) / B + 2 : ℕ) : ℝ) / (B : ℝ)) ^ 2 ≤
      (∑ u ∈ U, (1 : ℝ) / (u : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hharm 2
  have hmul_le :
      (∑ u ∈ U, (1 : ℝ) / (u : ℝ)) ^ 2 ≤
        ∑ n ∈ (Icc 1 z).filter (fun n : ℕ => n.Coprime B), (n.divisors.card : ℝ) / (n : ℝ) := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hmaps : ∀ uv ∈ U ×ˢ U, uv.1 * uv.2 ∈ (Icc 1 z).filter (fun n : ℕ => n.Coprime B) := by
      rintro ⟨u, v⟩ huv
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      obtain ⟨huI, huC⟩ := mem_filter.mp hu
      obtain ⟨hvI, hvC⟩ := mem_filter.mp hv
      have huv_le : u * v ≤ z := (Nat.mul_le_mul (mem_Icc.mp huI).2 (mem_Icc.mp hvI).2).trans (Nat.sqrt_le z)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp huI).1 (mem_Icc.mp hvI).1, huv_le⟩,
        huC.mul_left hvC⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
    have hcongr :
        (∑ uv ∈ (U ×ˢ U).filter (fun uv => uv.1 * uv.2 = n), (1 : ℝ) / (uv.1 : ℝ) * (1 / (uv.2 : ℝ))) =
        (((U ×ˢ U).filter (fun uv => uv.1 * uv.2 = n)).card : ℝ) / (n : ℝ) := by
      have hterm : ∀ uv ∈ (U ×ˢ U).filter (fun uv => uv.1 * uv.2 = n),
          (1 : ℝ) / (uv.1 : ℝ) * (1 / (uv.2 : ℝ)) = (1 : ℝ) / (n : ℝ) := by
        intro uv huv
        have heq : ((uv.1 : ℝ) * (uv.2 : ℝ)) = (n : ℝ) := by exact_mod_cast (mem_filter.mp huv).2
        rw [← heq]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hcongr]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have hcard_le : ((U ×ˢ U).filter (fun uv => uv.1 * uv.2 = n)).card ≤ n.divisors.card := by
      refine Finset.card_le_card_of_injOn (fun uv => uv.1) ?_ ?_
      · intro uv huv
        exact Nat.mem_divisors.mpr ⟨⟨uv.2, (mem_filter.mp huv).2.symm⟩, by omega⟩
      · intro uv₁ huv₁ uv₂ huv₂ hfst
        dsimp only at hfst
        have heq1 := (mem_filter.mp huv₁).2
        have heq2 := (mem_filter.mp huv₂).2
        have hu1_pos : 0 < uv₁.1 := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp huv₁).1).1).1).1
        exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left hu1_pos (heq1.trans (hfst ▸ heq2).symm))
    exact_mod_cast hcard_le
  have hG : (∑ n ∈ (Icc 1 z).filter (fun n : ℕ => n.Coprime B), (n.divisors.card : ℝ) / (n : ℝ)) ≤
      Gval 2 B z := by
    refine sum_mult_le_Gval (fun n => n.divisors.card) (by norm_num) hP (by simp) ?_ ?_
    · intro a b ha hb hcop
      rw [← Finset.card_product]
      refine Finset.card_bij (fun x _ => (Nat.gcd x a, Nat.gcd x b)) ?_ ?_ ?_
      · intro x hx
        have hxa : Nat.gcd x a ∣ a := Nat.gcd_dvd_right x a
        have hxb : Nat.gcd x b ∣ b := Nat.gcd_dvd_right x b
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hxa, ha.ne'⟩, Nat.mem_divisors.mpr ⟨hxb, hb.ne'⟩⟩
      · intro x₁ hx₁ x₂ hx₂ hEq
        have h1 : x₁ = Nat.gcd x₁ a * Nat.gcd x₁ b := by
          rw [← hcop.gcd_mul, Nat.gcd_eq_left (Nat.mem_divisors.mp hx₁).1]
        have h2 : x₂ = Nat.gcd x₂ a * Nat.gcd x₂ b := by
          rw [← hcop.gcd_mul, Nat.gcd_eq_left (Nat.mem_divisors.mp hx₂).1]
        simp only [Prod.mk.injEq] at hEq
        rw [h1, h2, hEq.1, hEq.2]
      · rintro ⟨x, y⟩ hxy
        obtain ⟨hx, hy⟩ := mem_product.mp hxy
        have hxa : x ∣ a := (Nat.mem_divisors.mp hx).1
        have hyb : y ∣ b := (Nat.mem_divisors.mp hy).1
        refine ⟨x * y, Nat.mem_divisors.mpr ⟨mul_dvd_mul hxa hyb, (Nat.mul_pos ha hb).ne'⟩, ?_⟩
        have gx : Nat.gcd (x * y) a = x := by
          rw [(hcop.symm.coprime_dvd_left hyb).gcd_mul_right_cancel, Nat.gcd_eq_left hxa]
        have gy : Nat.gcd (x * y) b = y := by
          rw [(hcop.coprime_dvd_left hxa).gcd_mul_left_cancel, Nat.gcd_eq_left hyb]
        simp [gx, gy]
    · intro r k hr _
      rw [Nat.divisors_prime_pow hr, Finset.card_map, Finset.card_range]
      exact nat_add_one_le_two_pow k
  exact hsq.trans (hmul_le.trans hG)

private lemma Gval_three_lower {P₀ z : ℕ} (hP : 4 ≤ P₀) (hz : 1 ≤ z) :
    (Real.log (((Nat.sqrt (Nat.sqrt z) - 1) / P₀.factorial + 2 : ℕ) : ℝ) / (P₀.factorial : ℝ)) ^ 3 ≤
      Gval 3 P₀.factorial z := by
  set B := P₀.factorial
  have hB : 1 ≤ B := Nat.factorial_pos P₀
  set M := Nat.sqrt (Nat.sqrt z)
  have hM : 1 ≤ M := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
  set U := (Icc 1 M).filter (fun u : ℕ => u.Coprime B)
  have hharm := coprime_harmonic_lower hB hM
  have hge1 : 1 ≤ (M - 1) / B + 2 := Nat.succ_le_succ (Nat.zero_le _)
  have hlog_nn : 0 ≤ Real.log (((M - 1) / B + 2 : ℕ) : ℝ) / (B : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hge1)) (Nat.cast_nonneg B)
  have hcube : (Real.log (((M - 1) / B + 2 : ℕ) : ℝ) / (B : ℝ)) ^ 3 ≤
      (∑ u ∈ U, (1 : ℝ) / (u : ℝ)) ^ 3 :=
    pow_le_pow_left₀ hlog_nn hharm 3
  have hM3_le : M * M * M ≤ z := by
    have h1 : M * M ≤ Nat.sqrt z := Nat.sqrt_le (Nat.sqrt z)
    have h2 : Nat.sqrt z * Nat.sqrt z ≤ z := Nat.sqrt_le z
    have hM_le_sq : M ≤ Nat.sqrt z := Nat.sqrt_le_self _
    calc
      M * M * M ≤ Nat.sqrt z * Nat.sqrt z := Nat.mul_le_mul h1 hM_le_sq
      _ ≤ z := h2
  have hmul_le :
      (∑ u ∈ U, (1 : ℝ) / (u : ℝ)) ^ 3 ≤
        ∑ n ∈ (Icc 1 z).filter (fun n : ℕ => n.Coprime B), (d3 n : ℝ) / (n : ℝ) := by
    have hexp :
        (∑ u ∈ U, (1 : ℝ) / (u : ℝ)) ^ 3 =
        ∑ p ∈ (U ×ˢ U) ×ˢ U, (1 : ℝ) / (p.1.1 : ℝ) * ((1 : ℝ) / (p.1.2 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) := by
      have hsq : (∑ u ∈ U, (1 : ℝ) / (u : ℝ)) ^ 2 =
          ∑ uv ∈ U ×ˢ U, (1 : ℝ) / (uv.1 : ℝ) * ((1 : ℝ) / (uv.2 : ℝ)) := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
      rw [pow_succ, hsq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
    rw [hexp]
    have hmaps : ∀ p ∈ (U ×ˢ U) ×ˢ U, p.1.1 * p.1.2 * p.2 ∈ (Icc 1 z).filter (fun n : ℕ => n.Coprime B) := by
      rintro ⟨⟨u, v⟩, w⟩ hp
      obtain ⟨huv, hw⟩ := mem_product.mp hp
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      obtain ⟨huI, huC⟩ := mem_filter.mp hu
      obtain ⟨hvI, hvC⟩ := mem_filter.mp hv
      obtain ⟨hwI, hwC⟩ := mem_filter.mp hw
      have hle : u * v * w ≤ z :=
        (Nat.mul_le_mul (Nat.mul_le_mul (mem_Icc.mp huI).2 (mem_Icc.mp hvI).2) (mem_Icc.mp hwI).2).trans hM3_le
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos (mem_Icc.mp huI).1 (mem_Icc.mp hvI).1)
        (mem_Icc.mp hwI).1, hle⟩, (huC.mul_left hvC).mul_left hwC⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
    have hcongr :
        (∑ p ∈ ((U ×ˢ U) ×ˢ U).filter (fun p => p.1.1 * p.1.2 * p.2 = n),
          (1 : ℝ) / (p.1.1 : ℝ) * ((1 : ℝ) / (p.1.2 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ))) =
        ((((U ×ˢ U) ×ˢ U).filter (fun p => p.1.1 * p.1.2 * p.2 = n)).card : ℝ) / (n : ℝ) := by
      have hterm : ∀ p ∈ ((U ×ˢ U) ×ˢ U).filter (fun p => p.1.1 * p.1.2 * p.2 = n),
          (1 : ℝ) / (p.1.1 : ℝ) * ((1 : ℝ) / (p.1.2 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) = (1 : ℝ) / (n : ℝ) := by
        intro p hp
        have heq : ((p.1.1 : ℝ) * (p.1.2 : ℝ) * (p.2 : ℝ)) = (n : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
        rw [← heq]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hcongr]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have hcard_le : (((U ×ˢ U) ×ˢ U).filter (fun p => p.1.1 * p.1.2 * p.2 = n)).card ≤ d3 n := by
      unfold d3
      refine Finset.card_le_card_of_injOn (fun p => (p.1.1, p.1.2)) ?_ ?_
      · rintro ⟨⟨u, v⟩, w⟩ hp
        have heq : u * v * w = n := (mem_filter.mp hp).2
        refine mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨v * w, by linarith⟩, by omega⟩,
          Nat.mem_divisors.mpr ⟨⟨u * w, by linarith⟩, by omega⟩⟩, ⟨w, heq.symm⟩⟩
      · rintro ⟨⟨u₁, v₁⟩, w₁⟩ h₁ ⟨⟨u₂, v₂⟩, w₂⟩ h₂ hEq
        simp only [Prod.mk.injEq] at hEq
        have heq1 : u₁ * v₁ * w₁ = n := (mem_filter.mp h₁).2
        have heq2 : u₂ * v₂ * w₂ = n := (mem_filter.mp h₂).2
        have hu1 : 0 < u₁ := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_product.mp (mem_filter.mp h₁).1).1).1).1).1
        have hv1 : 0 < v₁ := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_product.mp (mem_filter.mp h₁).1).1).2).1).1
        have hw : w₁ = w₂ := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu1 hv1)
          (by rw [heq1, ← heq2, hEq.1, hEq.2])
        exact Prod.ext (Prod.ext hEq.1 hEq.2) hw
    exact_mod_cast hcard_le
  have hG : (∑ n ∈ (Icc 1 z).filter (fun n : ℕ => n.Coprime B), (d3 n : ℝ) / (n : ℝ)) ≤
      Gval 3 B z :=
    sum_mult_le_Gval d3 (by norm_num) hP d3_one (fun a b ha hb hcop => d3_mul_coprime ha hb hcop)
      (fun r k hr _ => d3_prime_pow_le hr k)
  exact hcube.trans (hmul_le.trans hG)

/- Section 5: Asymptotic Prime-Tuple and Shifted von Mangoldt Correlation Bounds -/

private lemma log_le_poly_root16 (L : ℕ) (hL : 1 ≤ L) :
    Real.log (L : ℝ) ≤ 16 * ((Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt L))) + 1 : ℕ) : ℝ) := by
  set r := Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt L)))
  have hlt1 : L < (Nat.sqrt L + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt L
  have hlt2 : Nat.sqrt L < (Nat.sqrt (Nat.sqrt L) + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  have hlt3 : Nat.sqrt (Nat.sqrt L) < (Nat.sqrt (Nat.sqrt (Nat.sqrt L)) + 1) ^ 2 := by
    rw [sq]; exact Nat.lt_succ_sqrt _
  have hlt4 : Nat.sqrt (Nat.sqrt (Nat.sqrt L)) < (r + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  have hle3 : Nat.sqrt (Nat.sqrt (Nat.sqrt L)) + 1 ≤ (r + 1) ^ 2 := hlt4
  have hle2 : Nat.sqrt (Nat.sqrt L) + 1 ≤ (r + 1) ^ 4 := by
    calc
      Nat.sqrt (Nat.sqrt L) + 1 ≤ (Nat.sqrt (Nat.sqrt (Nat.sqrt L)) + 1) ^ 2 := hlt3
      _ ≤ ((r + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hle3 2
      _ = (r + 1) ^ 4 := by ring
  have hle1 : Nat.sqrt L + 1 ≤ (r + 1) ^ 8 := by
    calc
      Nat.sqrt L + 1 ≤ (Nat.sqrt (Nat.sqrt L) + 1) ^ 2 := hlt2
      _ ≤ ((r + 1) ^ 4) ^ 2 := Nat.pow_le_pow_left hle2 2
      _ = (r + 1) ^ 8 := by ring
  have hle0 : L ≤ (r + 1) ^ 16 := by
    calc
      L ≤ (Nat.sqrt L + 1) ^ 2 := hlt1.le
      _ ≤ ((r + 1) ^ 8) ^ 2 := Nat.pow_le_pow_left hle1 2
      _ = (r + 1) ^ 16 := by ring
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hleR : (L : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 16 := by exact_mod_cast hle0
  calc
    Real.log (L : ℝ) ≤ Real.log (((r + 1 : ℕ) : ℝ) ^ 16) := Real.log_le_log hLpos hleR
    _ = 16 * Real.log ((r + 1 : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
    _ ≤ 16 * ((r + 1 : ℕ) : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((r + 1 : ℕ) : ℝ))]

private lemma root16_pow_le (L : ℕ) :
    (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt L)))) ^ 16 ≤ L := by
  set a := Nat.sqrt L
  set b := Nat.sqrt a
  set c := Nat.sqrt b
  set r := Nat.sqrt c
  have h4 : r ^ 2 ≤ c := by rw [sq]; exact Nat.sqrt_le c
  have h3 : c ^ 2 ≤ b := by rw [sq]; exact Nat.sqrt_le b
  have h2 : b ^ 2 ≤ a := by rw [sq]; exact Nat.sqrt_le a
  have h1 : a ^ 2 ≤ L := by rw [sq]; exact Nat.sqrt_le L
  calc
    r ^ 16 = (((r ^ 2) ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ ((c ^ 2) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left h4 2) 2) 2
    _ ≤ (b ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h3 2) 2
    _ ≤ a ^ 2 := Nat.pow_le_pow_left h2 2
    _ ≤ L := h1

private lemma root8_pow_le (N : ℕ) :
    (Nat.sqrt (Nat.sqrt (Nat.sqrt N))) ^ 8 ≤ N := by
  set a := Nat.sqrt N
  set b := Nat.sqrt a
  set z := Nat.sqrt b
  have h3 : z ^ 2 ≤ b := by rw [sq]; exact Nat.sqrt_le b
  have h2 : b ^ 2 ≤ a := by rw [sq]; exact Nat.sqrt_le a
  have h1 : a ^ 2 ≤ N := by rw [sq]; exact Nat.sqrt_le N
  calc
    z ^ 8 = ((z ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ (b ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h3 2) 2
    _ ≤ a ^ 2 := Nat.pow_le_pow_left h2 2
    _ ≤ N := h1

private lemma proper_primePow_card_le (L : ℕ) :
    ((Icc 1 L).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime)).card ≤
      Nat.sqrt L * (Nat.log 2 L + 1) := by
  set S := (Icc 1 L).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime)
  have hcard : S.card ≤ (Icc 1 (Nat.sqrt L) ×ˢ Icc 2 (Nat.log 2 L + 2)).card := by
    refine Finset.card_le_card_of_injOn (fun m => (m.minFac, m.factorization m.minFac)) ?_ ?_
    · intro m hm
      obtain ⟨hI, hpp, hnp⟩ := mem_filter.mp hm
      obtain ⟨heq, hmp, hk1⟩ := isPrimePow_eq_minFac_pow hpp
      set p := m.minFac
      set k := m.factorization p
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk_eq : k = 1 := by omega
        rw [hk_eq, pow_one] at heq
        exact hnp (heq ▸ hmp)
      have hm_le : m ≤ L := (mem_Icc.mp hI).2
      have hp2 : p * p ≤ L := by
        have h1 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hmp.pos hk2
        rw [sq] at h1
        exact h1.trans (heq ▸ hm_le)
      have hp_le : p ≤ Nat.sqrt L := Nat.le_sqrt.mpr hp2
      have h2k : 2 ^ k ≤ L := (Nat.pow_le_pow_left hmp.two_le k).trans (heq ▸ hm_le)
      have hk_le : k ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by norm_num) h2k
      refine mem_product.mpr ⟨mem_Icc.mpr ⟨hmp.pos, hp_le⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩
      · exact hk2
      · change k ≤ Nat.log 2 L + 2; omega
    · intro m₁ hm₁ m₂ hm₂ hEq
      obtain ⟨heq₁, _, _⟩ := isPrimePow_eq_minFac_pow (mem_filter.mp hm₁).2.1
      obtain ⟨heq₂, _, _⟩ := isPrimePow_eq_minFac_pow (mem_filter.mp hm₂).2.1
      rw [Prod.mk.injEq] at hEq
      rw [heq₁, heq₂, hEq.2, hEq.1]
  have hprod_card : (Icc 1 (Nat.sqrt L) ×ˢ Icc 2 (Nat.log 2 L + 2)).card =
      Nat.sqrt L * (Nat.log 2 L + 1) := by
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    have h1 : Nat.sqrt L + 1 - 1 = Nat.sqrt L := by omega
    have h2 : Nat.log 2 L + 2 + 1 - 2 = Nat.log 2 L + 1 := by omega
    rw [h1, h2]
  exact hcard.trans_eq hprod_card

private lemma eventually_log_pow_tail (C : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      let L := N + C + 2
      let z := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
      ((z : ℝ) + (z : ℝ) ^ 4) * (Real.log (L : ℝ)) ^ 3 ≤ (N : ℝ) ∧
      ((Nat.sqrt L : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ)) * (Real.log (L : ℝ)) ^ 3 ≤ (N : ℝ) := by
  refine Filter.eventually_atTop.mpr ⟨(C + 1000) ^ 16, fun N hN => ?_⟩
  set L := N + C + 2
  set z := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
  set r := Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt L)))
  have hN_pos : 1 ≤ N := le_trans (one_le_pow₀ (by omega)) hN
  have hL_ge : 1 ≤ L := by omega
  have hL_le_2N : L ≤ 2 * N := by
    have h1 : C + 2 ≤ (C + 1000) ^ 16 :=
      (by omega : C + 2 ≤ C + 1000).trans (Nat.le_self_pow (by norm_num) _)
    omega
  have hr_ge : C + 1000 ≤ r := by
    set A := C + 1000
    have h1 : A ^ 16 ≤ L := by omega
    have h2 : A ^ 8 ≤ Nat.sqrt L := by
      refine Nat.le_sqrt.mpr ?_
      rw [← sq, ← pow_mul]; exact h1
    have h3 : A ^ 4 ≤ Nat.sqrt (Nat.sqrt L) := by
      refine Nat.le_sqrt.mpr ?_
      rw [← sq, ← pow_mul]; exact h2
    have h4 : A ^ 2 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt L)) := by
      refine Nat.le_sqrt.mpr ?_
      rw [← sq, ← pow_mul]; exact h3
    refine Nat.le_sqrt.mpr ?_
    rw [← sq]; exact h4
  have hr_pow : r ^ 16 ≤ L := root16_pow_le L
  have hlogL : Real.log (L : ℝ) ≤ 16 * ((r + 1 : ℕ) : ℝ) := log_le_poly_root16 L hL_ge
  have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL_ge)
  have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
    have : r + 1 ≤ 2 * r := by omega
    exact_mod_cast this
  have hlogL_r : Real.log (L : ℝ) ≤ 32 * (r : ℝ) := by linarith
  have hlog3 : (Real.log (L : ℝ)) ^ 3 ≤ 32768 * (r : ℝ) ^ 3 := by
    have h1 := pow_le_pow_left₀ hlogL_nn hlogL_r 3
    have h2 : (32 * (r : ℝ)) ^ 3 = 32768 * (r : ℝ) ^ 3 := by ring
    linarith
  have hz4_le : (z : ℝ) ^ 4 ≤ (Nat.sqrt N : ℝ) := by
    have h1 : (z ^ 4) ^ 2 ≤ N := by
      rw [← pow_mul]; exact root8_pow_le N
    have h2 : z ^ 4 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by rw [← sq]; exact h1)
    exact_mod_cast h2
  have hz_le_z4 : (z : ℝ) ≤ (z : ℝ) ^ 4 := by
    have : z ≤ z ^ 4 := Nat.le_self_pow (by norm_num) z
    exact_mod_cast this
  have hsqrtN_le : (Nat.sqrt N : ℝ) ≤ (Nat.sqrt L : ℝ) := by
    exact_mod_cast Nat.sqrt_le_sqrt (by omega : N ≤ L)
  have hsqrtL_le : (Nat.sqrt L : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 8 := by
    have h1 : L ≤ ((r + 1) ^ 8) ^ 2 := by
      have hlt1 : L < (Nat.sqrt L + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt L
      have hlt2 : Nat.sqrt L < (Nat.sqrt (Nat.sqrt L) + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt _
      have hlt3 : Nat.sqrt (Nat.sqrt L) < (Nat.sqrt (Nat.sqrt (Nat.sqrt L)) + 1) ^ 2 := by
        rw [sq]; exact Nat.lt_succ_sqrt _
      have hlt4 : Nat.sqrt (Nat.sqrt (Nat.sqrt L)) < (r + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt _
      have hle2 : Nat.sqrt (Nat.sqrt L) + 1 ≤ (r + 1) ^ 4 := by
        have ha : Nat.sqrt (Nat.sqrt L) + 1 ≤ (Nat.sqrt (Nat.sqrt (Nat.sqrt L)) + 1) ^ 2 := hlt3
        have hb : (Nat.sqrt (Nat.sqrt (Nat.sqrt L)) + 1) ^ 2 ≤ ((r + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hlt4 2
        rw [← pow_mul] at hb
        exact ha.trans hb
      have hle1 : Nat.sqrt L + 1 ≤ (r + 1) ^ 8 := by
        have ha : Nat.sqrt L + 1 ≤ (Nat.sqrt (Nat.sqrt L) + 1) ^ 2 := hlt2
        have hb : (Nat.sqrt (Nat.sqrt L) + 1) ^ 2 ≤ ((r + 1) ^ 4) ^ 2 := Nat.pow_le_pow_left hle2 2
        rw [← pow_mul] at hb
        exact ha.trans hb
      exact hlt1.le.trans (Nat.pow_le_pow_left hle1 2)
    have h2 : Nat.sqrt L ≤ (r + 1) ^ 8 := by
      have h3 := Nat.sqrt_le_sqrt h1
      rw [sq, Nat.sqrt_eq] at h3
      exact h3
    exact_mod_cast h2
  have hsqrtL_r8 : (Nat.sqrt L : ℝ) ≤ 256 * (r : ℝ) ^ 8 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg (r + 1)) hr1_le 8
    have h2 : (2 * (r : ℝ)) ^ 8 = 256 * (r : ℝ) ^ 8 := by ring
    linarith
  have hr16_le_2N : (r : ℝ) ^ 16 ≤ 2 * (N : ℝ) := by
    have : r ^ 16 ≤ 2 * N := hr_pow.trans hL_le_2N
    exact_mod_cast this
  have hlog2_le : ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ 100 * (r : ℝ) := by
    have hpow2 : 2 ^ (Nat.log 2 L) ≤ L := Nat.pow_log_le_self 2 (by omega)
    have hlog2R : (Nat.log 2 L : ℝ) * Real.log 2 ≤ Real.log (L : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hpow2)
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hnat : (Nat.log 2 L : ℝ) ≤ 64 * (r : ℝ) := by nlinarith
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    push_cast
    linarith
  have hr_big : (1000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1000 ≤ r)
  have hr_100 : (100 : ℝ) ≤ (r : ℝ) := by linarith
  constructor
  · calc
      ((z : ℝ) + (z : ℝ) ^ 4) * (Real.log (L : ℝ)) ^ 3
          ≤ (2 * (256 * (r : ℝ) ^ 8)) * (32768 * (r : ℝ) ^ 3) := by
            refine mul_le_mul (by linarith) hlog3 (by positivity) (by positivity)
      _ = 16777216 * (r : ℝ) ^ 11 := by ring
      _ ≤ (r : ℝ) ^ 5 * (r : ℝ) ^ 11 / 2 := by
            have h1 : (33554432 : ℝ) ≤ (r : ℝ) ^ 5 :=
              (by norm_num : (33554432 : ℝ) ≤ (100 : ℝ) ^ 5).trans (pow_le_pow_left₀ (by norm_num) hr_100 5)
            have h3 : (0 : ℝ) ≤ (r : ℝ) ^ 11 := by positivity
            nlinarith
      _ = (r : ℝ) ^ 16 / 2 := by ring
      _ ≤ (N : ℝ) := by linarith
  · calc
      ((Nat.sqrt L : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ)) * (Real.log (L : ℝ)) ^ 3
          ≤ ((256 * (r : ℝ) ^ 8) * (100 * (r : ℝ))) * (32768 * (r : ℝ) ^ 3) := by
            refine mul_le_mul
              (mul_le_mul hsqrtL_r8 hlog2_le (Nat.cast_nonneg _) (by positivity))
              hlog3 (by positivity) (by positivity)
      _ = 838860800 * (r : ℝ) ^ 12 := by ring
      _ ≤ (r : ℝ) ^ 4 * (r : ℝ) ^ 12 / 2 := by
            have h1 : (1677721600 : ℝ) ≤ (r : ℝ) ^ 4 :=
              (by norm_num : (1677721600 : ℝ) ≤ (1000 : ℝ) ^ 4).trans (pow_le_pow_left₀ (by norm_num) hr_big 4)
            have h3 : (0 : ℝ) ≤ (r : ℝ) ^ 12 := by positivity
            nlinarith
      _ = (r : ℝ) ^ 16 / 2 := by ring
      _ ≤ (N : ℝ) := by linarith

private lemma nat_le_two_mul_root32 (N : ℕ) (hM : 1 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N))))) :
    N ≤ (2 * Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N))))) ^ 32 := by
  set z := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
  set M := Nat.sqrt (Nat.sqrt z)
  have h1 : N ≤ (z + 1) ^ 8 := by
    have ha : N < (Nat.sqrt N + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt N
    have hb : Nat.sqrt N < (Nat.sqrt (Nat.sqrt N) + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt _
    have hc : Nat.sqrt (Nat.sqrt N) < (z + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt _
    have hb' : Nat.sqrt N + 1 ≤ (z + 1) ^ 4 := by
      have h' : (Nat.sqrt (Nat.sqrt N) + 1) ^ 2 ≤ ((z + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hc 2
      rw [← pow_mul, show (2 : ℕ) * 2 = 4 by rfl] at h'
      exact lt_of_lt_of_le hb h'
    have ha' : (Nat.sqrt N + 1) ^ 2 ≤ ((z + 1) ^ 4) ^ 2 := Nat.pow_le_pow_left hb' 2
    rw [← pow_mul, show (4 : ℕ) * 2 = 8 by rfl] at ha'
    exact ha.le.trans ha'
  have h2 : z + 1 ≤ (M + 1) ^ 4 := by
    have ha : z < (Nat.sqrt z + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt z
    have hb : Nat.sqrt z < (M + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt _
    have hb' : (Nat.sqrt z + 1) ^ 2 ≤ ((M + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hb 2
    rw [← pow_mul, show (2 : ℕ) * 2 = 4 by rfl] at hb'
    exact lt_of_lt_of_le ha hb'
  have h4 : M + 1 ≤ 2 * M := by omega
  have hstep1 : (z + 1) ^ 8 ≤ (M + 1) ^ 32 := by
    have h := Nat.pow_le_pow_left h2 8
    rw [← pow_mul, show (4 : ℕ) * 8 = 32 by rfl] at h
    exact h
  exact h1.trans (hstep1.trans (Nat.pow_le_pow_left h4 32))

private lemma eventually_log_ratio_Gval (B C : ℕ) (hB : 1 ≤ B) :
    ∀ᶠ N : ℕ in atTop,
      let z := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
      let M := Nat.sqrt (Nat.sqrt z)
      1 ≤ z ∧ 1 ≤ M ∧
      Real.log ((N + C + 2 : ℕ) : ℝ) ≤ 64 * Real.log (((M - 1) / B + 2 : ℕ) : ℝ) := by
  set T := 4 * B + C + 10
  refine Filter.eventually_atTop.mpr ⟨T ^ 64, fun N hN => ?_⟩
  set z := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
  set M := Nat.sqrt (Nat.sqrt z)
  have hT_ge : 10 ≤ T := by omega
  have hz_ge : T ^ 8 ≤ z := by
    have h1 : T ^ 32 ≤ Nat.sqrt N := by
      refine Nat.le_sqrt.mpr ?_
      rw [← sq, ← pow_mul, show (32 : ℕ) * 2 = 64 by rfl]; exact hN
    have h2 : T ^ 16 ≤ Nat.sqrt (Nat.sqrt N) := by
      refine Nat.le_sqrt.mpr ?_
      rw [← sq, ← pow_mul, show (16 : ℕ) * 2 = 32 by rfl]; exact h1
    refine Nat.le_sqrt.mpr ?_
    rw [← sq, ← pow_mul, show (8 : ℕ) * 2 = 16 by rfl]; exact h2
  have hM_ge : T ^ 2 ≤ M := by
    have h1 : T ^ 4 ≤ Nat.sqrt z := by
      refine Nat.le_sqrt.mpr ?_
      rw [← sq, ← pow_mul, show (4 : ℕ) * 2 = 8 by rfl]; exact hz_ge
    refine Nat.le_sqrt.mpr ?_
    rw [← sq, ← pow_mul, show (2 : ℕ) * 2 = 4 by rfl]; exact h1
  have hz1 : 1 ≤ z := le_trans (one_le_pow₀ (by omega)) hz_ge
  have hM1 : 1 ≤ M := le_trans (one_le_pow₀ (by omega)) hM_ge
  refine ⟨hz1, hM1, ?_⟩
  have hN_lt_M32 : N ≤ (2 * M) ^ 32 := nat_le_two_mul_root32 N hM1
  have hNC_le : N + C + 2 ≤ 2 * (2 * M) ^ 32 := by
    have hC_le : C + 2 ≤ (2 * M) ^ 32 := by
      have h1 : C + 2 ≤ T ^ 2 := (by omega : C + 2 ≤ T).trans (Nat.le_self_pow (Nat.succ_ne_zero 1) T)
      exact h1.trans (hM_ge.trans (le_trans (by omega : M ≤ 2 * M) (Nat.le_self_pow (Nat.succ_ne_zero 31) _)))
    calc
      N + C + 2 = N + (C + 2) := Nat.add_assoc N C 2
      _ ≤ (2 * M) ^ 32 + (2 * M) ^ 32 := Nat.add_le_add hN_lt_M32 hC_le
      _ = 2 * (2 * M) ^ 32 := (two_mul _).symm
  set K := (M - 1) / B + 2
  have hK_sq : 4 * M ≤ K ^ 2 := by
    have hKB : M ≤ K * B := by
      have hdiv := Nat.div_add_mod (M - 1) B
      have hmod := Nat.mod_lt (M - 1) hB
      have h1 : M - 1 < ((M - 1) / B + 1) * B := by nlinarith
      have h2 : M ≤ ((M - 1) / B + 1) * B := by omega
      exact h2.trans (Nat.mul_le_mul_right B (by omega))
    have hB_le_K : 4 * B ≤ K := by
      have h4B : 4 * B + 1 ≤ T := by omega
      have hsq : (4 * B + 1) ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left h4B 2
      have h1' : 4 * B * B + 1 ≤ M := by nlinarith
      have h1 : 4 * B * B ≤ M - 1 := by omega
      have h2 : 4 * B ≤ (M - 1) / B := (Nat.le_div_iff_mul_le hB).mpr h1
      omega
    nlinarith
  have hpow64 : N + C + 2 ≤ K ^ 64 := by
    have h2pow : 2 ≤ 2 ^ 32 := Nat.le_self_pow (Nat.succ_ne_zero 31) 2
    have hstep1 : 2 * (2 * M) ^ 32 ≤ (4 * M) ^ 32 := by
      have h4eq : 4 * M = 2 * (2 * M) := show (2 * 2) * M = 2 * (2 * M) from mul_assoc 2 2 M
      rw [h4eq, mul_pow 2 (2 * M) 32]
      exact Nat.mul_le_mul_right ((2 * M) ^ 32) h2pow
    have hstep2 : (4 * M) ^ 32 ≤ K ^ 64 := by
      have h := Nat.pow_le_pow_left hK_sq 32
      rw [← pow_mul, show (2 : ℕ) * 32 = 64 by rfl] at h
      exact h
    exact hNC_le.trans (hstep1.trans hstep2)
  have hleR : ((N + C + 2 : ℕ) : ℝ) ≤ (K : ℝ) ^ 64 :=
    (Nat.cast_le.mpr hpow64).trans_eq (Nat.cast_pow K 64)
  calc
    Real.log ((N + C + 2 : ℕ) : ℝ) ≤ Real.log ((K : ℝ) ^ 64) :=
      Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos (N + C + 1))) hleR
    _ = 64 * Real.log (K : ℝ) := by rw [Real.log_pow]; rfl

private lemma shifted_vonMangoldt_two_bound {c₁ c₂ : ℕ} (hne : c₁ ≠ c₂) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Ioc 0 N, Λ (n + c₁) * Λ (n + c₂)) ≤ K * (N : ℝ) := by
  set shifts : Finset ℕ := {c₁, c₂}
  have hcard : shifts.card = 2 := Finset.card_pair hne
  set C := max c₁ c₂
  set P₀ := max 3 (C + 1)
  set B := P₀.factorial
  have hB : 1 ≤ B := Nat.factorial_pos P₀
  have hP1 : shifts.card + 1 ≤ P₀ := by omega
  have hP2 : ∀ c ∈ shifts, c < P₀ := by
    intro c hc
    rcases mem_insert.mp hc with rfl | hc'
    · omega
    · rw [mem_singleton.mp hc']; omega
  refine ⟨(64 * (B : ℝ)) ^ 2 + 4, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 4, eventually_log_pow_tail C, eventually_log_ratio_Gval B C hB] with N hN4 htail hrat
  set L := N + C + 2
  set z := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
  set M := Nat.sqrt (Nat.sqrt z)
  obtain ⟨hz1, hM1, hlog_rat⟩ := hrat
  obtain ⟨htail1, htail2⟩ := htail
  have hlogL_ge1 : (1 : ℝ) ≤ Real.log (L : ℝ) := by
    have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 4 ≤ L)
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlog4 : (1 : ℝ) ≤ Real.log (4 : ℝ) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num) hL4)
  -- Split Ioc 0 N into: both prime, c₁ proper prime power, c₂ proper prime power, or zero!
  set Pboth := (Ioc 0 N).filter (fun n => (n + c₁).Prime ∧ (n + c₂).Prime)
  set Q₁ := (Ioc 0 N).filter (fun n => IsPrimePow (n + c₁) ∧ ¬ (n + c₁).Prime)
  set Q₂ := (Ioc 0 N).filter (fun n => IsPrimePow (n + c₂) ∧ ¬ (n + c₂).Prime)
  have hpt : ∀ n ∈ Ioc 0 N,
      Λ (n + c₁) * Λ (n + c₂) ≤
        ((if n ∈ Pboth then (1 : ℝ) else 0) +
         (if n ∈ Q₁ then (1 : ℝ) else 0) +
         (if n ∈ Q₂ then (1 : ℝ) else 0)) * (Real.log (L : ℝ)) ^ 2 := by
    intro n hn
    have hL1 : Λ (n + c₁) ≤ Real.log (L : ℝ) := by
      have hle : n + c₁ ≤ L := by have := (mem_Ioc.mp hn).2; omega
      have hpos : (0 : ℝ) < ((n + c₁ : ℕ) : ℝ) := by have := (mem_Ioc.mp hn).1; exact_mod_cast (by omega : 0 < n + c₁)
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hpos (by exact_mod_cast hle))
    have hL2 : Λ (n + c₂) ≤ Real.log (L : ℝ) := by
      have hle : n + c₂ ≤ L := by have := (mem_Ioc.mp hn).2; omega
      have hpos : (0 : ℝ) < ((n + c₂ : ℕ) : ℝ) := by have := (mem_Ioc.mp hn).1; exact_mod_cast (by omega : 0 < n + c₂)
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hpos (by exact_mod_cast hle))
    have hprod_le : Λ (n + c₁) * Λ (n + c₂) ≤ (Real.log (L : ℝ)) ^ 2 := by
      rw [sq]
      exact mul_le_mul hL1 hL2 ArithmeticFunction.vonMangoldt_nonneg (by linarith)
    by_cases h1 : IsPrimePow (n + c₁)
    · by_cases h2 : IsPrimePow (n + c₂)
      · by_cases hp1 : (n + c₁).Prime
        · by_cases hp2 : (n + c₂).Prime
          · have hm : n ∈ Pboth := mem_filter.mpr ⟨hn, hp1, hp2⟩
            have hge : (1 : ℝ) ≤ (if n ∈ Pboth then 1 else 0) + (if n ∈ Q₁ then 1 else 0) + (if n ∈ Q₂ then 1 else 0) := by
              rw [if_pos hm]; split_ifs <;> linarith
            nlinarith [sq_nonneg (Real.log (L : ℝ))]
          · have hm : n ∈ Q₂ := mem_filter.mpr ⟨hn, h2, hp2⟩
            have hge : (1 : ℝ) ≤ (if n ∈ Pboth then 1 else 0) + (if n ∈ Q₁ then 1 else 0) + (if n ∈ Q₂ then 1 else 0) := by
              rw [if_pos hm]; split_ifs <;> linarith
            nlinarith [sq_nonneg (Real.log (L : ℝ))]
        · have hm : n ∈ Q₁ := mem_filter.mpr ⟨hn, h1, hp1⟩
          have hge : (1 : ℝ) ≤ (if n ∈ Pboth then 1 else 0) + (if n ∈ Q₁ then 1 else 0) + (if n ∈ Q₂ then 1 else 0) := by
            rw [if_pos hm]; split_ifs <;> linarith
          nlinarith [sq_nonneg (Real.log (L : ℝ))]
      · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h2, mul_zero]
        have : (0 : ℝ) ≤ (if n ∈ Pboth then 1 else 0) + (if n ∈ Q₁ then 1 else 0) + (if n ∈ Q₂ then 1 else 0) := by
          split_ifs <;> linarith
        exact mul_nonneg this (sq_nonneg _)
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h1, zero_mul]
      have : (0 : ℝ) ≤ (if n ∈ Pboth then 1 else 0) + (if n ∈ Q₁ then 1 else 0) + (if n ∈ Q₂ then 1 else 0) := by
        split_ifs <;> linarith
      exact mul_nonneg this (sq_nonneg _)
  have hsum_le :
      (∑ n ∈ Ioc 0 N, Λ (n + c₁) * Λ (n + c₂)) ≤
        ((Pboth.card : ℝ) + (Q₁.card : ℝ) + (Q₂.card : ℝ)) * (Real.log (L : ℝ)) ^ 2 := by
    calc
      (∑ n ∈ Ioc 0 N, Λ (n + c₁) * Λ (n + c₂))
          ≤ ∑ n ∈ Ioc 0 N, ((if n ∈ Pboth then (1 : ℝ) else 0) + (if n ∈ Q₁ then 1 else 0) + (if n ∈ Q₂ then 1 else 0)) *
              (Real.log (L : ℝ)) ^ 2 := Finset.sum_le_sum hpt
      _ = (∑ n ∈ Ioc 0 N, ((if n ∈ Pboth then (1 : ℝ) else 0) + (if n ∈ Q₁ then 1 else 0) + (if n ∈ Q₂ then 1 else 0))) *
            (Real.log (L : ℝ)) ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = ((Pboth.card : ℝ) + (Q₁.card : ℝ) + (Q₂.card : ℝ)) * (Real.log (L : ℝ)) ^ 2 := by
            congr 1
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            have hc : ∀ S : Finset ℕ, S ⊆ Ioc 0 N → (∑ n ∈ Ioc 0 N, if n ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
              intro S hS; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]; simp
            rw [hc Pboth (Finset.filter_subset _ _), hc Q₁ (Finset.filter_subset _ _), hc Q₂ (Finset.filter_subset _ _)]
  -- Bound Pboth.card via 2D Selberg sieve!
  have hPboth_eq : Pboth = (Ioc 0 N).filter (fun n => ∀ c ∈ shifts, (n + c).Prime) := by
    ext n; simp [Pboth, shifts]
  have hsel := selberg_upper_d (N := N) (z := z) (by omega : 1 ≤ shifts.card) hP1 hP2 hz1
  rw [← hPboth_eq, hcard] at hsel
  -- Bound Gval 2 B z from below using M ≤ Nat.sqrt z
  have hM_le_sqz : M ≤ Nat.sqrt z := Nat.sqrt_le_self _
  have hG2_ge : (Real.log (L : ℝ) / (64 * (B : ℝ))) ^ 2 ≤ Gval 2 B z := by
    have h1 := Gval_two_lower (z := z) (by omega : 3 ≤ P₀) hz1
    have hmono : Real.log (((M - 1) / B + 2 : ℕ) : ℝ) ≤ Real.log (((Nat.sqrt z - 1) / B + 2 : ℕ) : ℝ) := by
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right hM_le_sqz 1)) 2)
    have hstep : Real.log (L : ℝ) / (64 * (B : ℝ)) ≤ Real.log (((Nat.sqrt z - 1) / B + 2 : ℕ) : ℝ) / (B : ℝ) := by
      have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
      rw [div_le_div_iff₀ (by positivity) hBpos]
      nlinarith
    exact (pow_le_pow_left₀ (by positivity) hstep 2).trans h1
  have hG2_pos : 0 < Gval 2 B z := lt_of_lt_of_le (by positivity) hG2_ge
  have hmain_bound : (N : ℝ) / Gval 2 B z * (Real.log (L : ℝ)) ^ 2 ≤ (64 * (B : ℝ)) ^ 2 * (N : ℝ) := by
    have h1 : (Real.log (L : ℝ)) ^ 2 / Gval 2 B z ≤ (64 * (B : ℝ)) ^ 2 := by
      rw [div_le_iff₀ hG2_pos, mul_comm]
      rw [div_pow] at hG2_ge
      have h64B : (0 : ℝ) < (64 * (B : ℝ)) ^ 2 := by positivity
      exact (div_le_iff₀ h64B).mp hG2_ge
    calc
      (N : ℝ) / Gval 2 B z * (Real.log (L : ℝ)) ^ 2 = (N : ℝ) * ((Real.log (L : ℝ)) ^ 2 / Gval 2 B z) := by ring
      _ ≤ (N : ℝ) * (64 * (B : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
      _ = (64 * (B : ℝ)) ^ 2 * (N : ℝ) := by ring
  have hQ_bound : ∀ c : ℕ, c ≤ C →
      (((Ioc 0 N).filter (fun n => IsPrimePow (n + c) ∧ ¬ (n + c).Prime)).card : ℝ) ≤
        (Nat.sqrt L : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ) := by
    intro c hc
    have hcard_le : ((Ioc 0 N).filter (fun n => IsPrimePow (n + c) ∧ ¬ (n + c).Prime)).card ≤
        ((Icc 1 L).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime)).card := by
      refine Finset.card_le_card_of_injOn (fun n => n + c) ?_ ?_
      · intro n hn
        obtain ⟨hI, hpp, hnp⟩ := mem_filter.mp hn
        have hlo : 0 < n := (mem_Ioc.mp hI).1
        have hhi : n ≤ N := (mem_Ioc.mp hI).2
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, hpp, hnp⟩
      · intro n₁ _ n₂ _ hEq; dsimp only at hEq; omega
    exact_mod_cast hcard_le.trans (proper_primePow_card_le L)
  have hQ1 := hQ_bound c₁ (le_max_left c₁ c₂)
  have hQ2 := hQ_bound c₂ (le_max_right c₁ c₂)
  have hlog2_le_3 : (Real.log (L : ℝ)) ^ 2 ≤ (Real.log (L : ℝ)) ^ 3 := by
    have hsq := sq_nonneg (Real.log (L : ℝ))
    have h1 := mul_le_mul_of_nonneg_left hlogL_ge1 hsq
    simpa [pow_succ] using h1
  have htail1' : ((z : ℝ) + (z : ℝ) ^ 4) * (Real.log (L : ℝ)) ^ 2 ≤ (N : ℝ) :=
    (mul_le_mul_of_nonneg_left hlog2_le_3 (by positivity)).trans htail1
  have htail2' : ((Nat.sqrt L : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ)) * (Real.log (L : ℝ)) ^ 2 ≤ (N : ℝ) :=
    (mul_le_mul_of_nonneg_left hlog2_le_3 (by positivity)).trans htail2
  have hQ1' : (Q₁.card : ℝ) * (Real.log (L : ℝ)) ^ 2 ≤ (N : ℝ) :=
    (mul_le_mul_of_nonneg_right hQ1 (sq_nonneg _)).trans htail2'
  have hQ2' : (Q₂.card : ℝ) * (Real.log (L : ℝ)) ^ 2 ≤ (N : ℝ) :=
    (mul_le_mul_of_nonneg_right hQ2 (sq_nonneg _)).trans htail2'
  have hPboth' : (Pboth.card : ℝ) * (Real.log (L : ℝ)) ^ 2 ≤ ((64 * (B : ℝ)) ^ 2 + 1) * (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hsel (sq_nonneg (Real.log (L : ℝ)))
    have h2 : ((z : ℝ) + (N : ℝ) / Gval 2 B z + (z : ℝ) ^ 4) * (Real.log (L : ℝ)) ^ 2 =
        ((z : ℝ) + (z : ℝ) ^ 4) * (Real.log (L : ℝ)) ^ 2 + (N : ℝ) / Gval 2 B z * (Real.log (L : ℝ)) ^ 2 := by ring
    linarith
  have hsum_exp : ((Pboth.card : ℝ) + (Q₁.card : ℝ) + (Q₂.card : ℝ)) * (Real.log (L : ℝ)) ^ 2 =
      (Pboth.card : ℝ) * (Real.log (L : ℝ)) ^ 2 + (Q₁.card : ℝ) * (Real.log (L : ℝ)) ^ 2 +
      (Q₂.card : ℝ) * (Real.log (L : ℝ)) ^ 2 := by ring
  linarith

private lemma vonMangoldt_triple_le_ind {N c₁ c₂ c₃ L n : ℕ}
    (hn : n ∈ Ioc 0 N) (hL1 : n + c₁ ≤ L) (hL2 : n + c₂ ≤ L) (hL3 : n + c₃ ≤ L)
    (hlogL_nn : 0 ≤ Real.log (L : ℝ)) :
    Λ (n + c₁) * Λ (n + c₂) * Λ (n + c₃) ≤
      ((if n ∈ (Ioc 0 N).filter (fun m => (m + c₁).Prime ∧ (m + c₂).Prime ∧ (m + c₃).Prime) then (1 : ℝ) else 0) +
       (if n ∈ (Ioc 0 N).filter (fun m => IsPrimePow (m + c₁) ∧ ¬ (m + c₁).Prime) then (1 : ℝ) else 0) +
       (if n ∈ (Ioc 0 N).filter (fun m => IsPrimePow (m + c₂) ∧ ¬ (m + c₂).Prime) then (1 : ℝ) else 0) +
       (if n ∈ (Ioc 0 N).filter (fun m => IsPrimePow (m + c₃) ∧ ¬ (m + c₃).Prime) then (1 : ℝ) else 0)) *
      (Real.log (L : ℝ)) ^ 3 := by
  have h01 : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun P _ => by
    by_cases h : P <;> simp [h]
  set ind : ℝ :=
    (if n ∈ (Ioc 0 N).filter (fun m => (m + c₁).Prime ∧ (m + c₂).Prime ∧ (m + c₃).Prime) then (1 : ℝ) else 0) +
    (if n ∈ (Ioc 0 N).filter (fun m => IsPrimePow (m + c₁) ∧ ¬ (m + c₁).Prime) then (1 : ℝ) else 0) +
    (if n ∈ (Ioc 0 N).filter (fun m => IsPrimePow (m + c₂) ∧ ¬ (m + c₂).Prime) then (1 : ℝ) else 0) +
    (if n ∈ (Ioc 0 N).filter (fun m => IsPrimePow (m + c₃) ∧ ¬ (m + c₃).Prime) then (1 : ℝ) else 0)
  have hind_nn : 0 ≤ ind := add_nonneg (add_nonneg (add_nonneg (h01 _) (h01 _)) (h01 _)) (h01 _)
  have hlog3_nn : 0 ≤ (Real.log (L : ℝ)) ^ 3 := pow_nonneg hlogL_nn 3
  have hpos_n : 0 < n := (mem_Ioc.mp hn).1
  have hΛ : ∀ c : ℕ, n + c ≤ L → Λ (n + c) ≤ Real.log (L : ℝ) := fun c hle =>
    ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < n + c)) (by exact_mod_cast hle))
  have hprod_le : Λ (n + c₁) * Λ (n + c₂) * Λ (n + c₃) ≤ (Real.log (L : ℝ)) ^ 3 := by
    have h12 : Λ (n + c₁) * Λ (n + c₂) ≤ (Real.log (L : ℝ)) ^ 2 := by
      rw [sq]
      exact mul_le_mul (hΛ c₁ hL1) (hΛ c₂ hL2) ArithmeticFunction.vonMangoldt_nonneg hlogL_nn
    have h123 := mul_le_mul h12 (hΛ c₃ hL3) ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
    calc
      Λ (n + c₁) * Λ (n + c₂) * Λ (n + c₃) ≤ (Real.log (L : ℝ)) ^ 2 * Real.log (L : ℝ) := h123
      _ = (Real.log (L : ℝ)) ^ 3 := by ring
  by_cases h1 : IsPrimePow (n + c₁)
  · by_cases h2 : IsPrimePow (n + c₂)
    · by_cases h3 : IsPrimePow (n + c₃)
      · suffices hind1 : (1 : ℝ) ≤ ind from
          hprod_le.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hind1 hlog3_nn)
        by_cases hp1 : (n + c₁).Prime
        · by_cases hp2 : (n + c₂).Prime
          · by_cases hp3 : (n + c₃).Prime
            · have hm : n ∈ (Ioc 0 N).filter (fun m => (m + c₁).Prime ∧ (m + c₂).Prime ∧ (m + c₃).Prime) :=
                mem_filter.mpr ⟨hn, hp1, hp2, hp3⟩
              dsimp only [ind]; rw [if_pos hm]; linarith [h01 (n ∈ (Ioc 0 N).filter (fun m => IsPrimePow (m + c₁) ∧ ¬ (m + c₁).Prime)),
                h01 (n ∈ (Ioc 0 N).filter (fun m => IsPrimePow (m + c₂) ∧ ¬ (m + c₂).Prime)),
                h01 (n ∈ (Ioc 0 N).filter (fun m => IsPrimePow (m + c₃) ∧ ¬ (m + c₃).Prime))]
            · have hm : n ∈ (Ioc 0 N).filter (fun m => IsPrimePow (m + c₃) ∧ ¬ (m + c₃).Prime) :=
                mem_filter.mpr ⟨hn, h3, hp3⟩
              dsimp only [ind]; rw [if_pos hm]; linarith [h01 (n ∈ (Ioc 0 N).filter (fun m => (m + c₁).Prime ∧ (m + c₂).Prime ∧ (m + c₃).Prime)),
                h01 (n ∈ (Ioc 0 N).filter (fun m => IsPrimePow (m + c₁) ∧ ¬ (m + c₁).Prime)),
                h01 (n ∈ (Ioc 0 N).filter (fun m => IsPrimePow (m + c₂) ∧ ¬ (m + c₂).Prime))]
          · have hm : n ∈ (Ioc 0 N).filter (fun m => IsPrimePow (m + c₂) ∧ ¬ (m + c₂).Prime) :=
              mem_filter.mpr ⟨hn, h2, hp2⟩
            dsimp only [ind]; rw [if_pos hm]; linarith [h01 (n ∈ (Ioc 0 N).filter (fun m => (m + c₁).Prime ∧ (m + c₂).Prime ∧ (m + c₃).Prime)),
              h01 (n ∈ (Ioc 0 N).filter (fun m => IsPrimePow (m + c₁) ∧ ¬ (m + c₁).Prime)),
              h01 (n ∈ (Ioc 0 N).filter (fun m => IsPrimePow (m + c₃) ∧ ¬ (m + c₃).Prime))]
        · have hm : n ∈ (Ioc 0 N).filter (fun m => IsPrimePow (m + c₁) ∧ ¬ (m + c₁).Prime) :=
            mem_filter.mpr ⟨hn, h1, hp1⟩
          dsimp only [ind]; rw [if_pos hm]; linarith [h01 (n ∈ (Ioc 0 N).filter (fun m => (m + c₁).Prime ∧ (m + c₂).Prime ∧ (m + c₃).Prime)),
            h01 (n ∈ (Ioc 0 N).filter (fun m => IsPrimePow (m + c₂) ∧ ¬ (m + c₂).Prime)),
            h01 (n ∈ (Ioc 0 N).filter (fun m => IsPrimePow (m + c₃) ∧ ¬ (m + c₃).Prime))]
      · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h3, mul_zero]
        exact mul_nonneg hind_nn hlog3_nn
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h2, mul_zero, zero_mul]
      exact mul_nonneg hind_nn hlog3_nn
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h1, zero_mul, zero_mul]
    exact mul_nonneg hind_nn hlog3_nn

private lemma shifted_vonMangoldt_three_bound {c₁ c₂ c₃ : ℕ}
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Ioc 0 N, Λ (n + c₁) * Λ (n + c₂) * Λ (n + c₃)) ≤ K * (N : ℝ) := by
  set shifts : Finset ℕ := {c₁, c₂, c₃}
  have hcard : shifts.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  set C := max c₁ (max c₂ c₃)
  set P₀ := max 4 (C + 1)
  set B := P₀.factorial
  have hB : 1 ≤ B := Nat.factorial_pos P₀
  have hP1 : shifts.card + 1 ≤ P₀ := by omega
  have hP2 : ∀ c ∈ shifts, c < P₀ := by
    intro c hc
    rcases mem_insert.mp hc with rfl | hc1
    · omega
    · rcases mem_insert.mp hc1 with rfl | hc2
      · omega
      · rw [mem_singleton.mp hc2]; omega
  refine ⟨(64 * (B : ℝ)) ^ 3 + 4, by positivity, ?_⟩
  filter_upwards [eventually_log_pow_tail C, eventually_log_ratio_Gval B C hB] with N htail hrat
  set L := N + C + 2
  set z := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
  set M := Nat.sqrt (Nat.sqrt z)
  obtain ⟨hz1, hM1, hlog_rat⟩ := hrat
  obtain ⟨htail1, htail2⟩ := htail
  have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  set Ptriple := (Ioc 0 N).filter (fun n => (n + c₁).Prime ∧ (n + c₂).Prime ∧ (n + c₃).Prime)
  set Q₁ := (Ioc 0 N).filter (fun n => IsPrimePow (n + c₁) ∧ ¬ (n + c₁).Prime)
  set Q₂ := (Ioc 0 N).filter (fun n => IsPrimePow (n + c₂) ∧ ¬ (n + c₂).Prime)
  set Q₃ := (Ioc 0 N).filter (fun n => IsPrimePow (n + c₃) ∧ ¬ (n + c₃).Prime)
  have hpt : ∀ n ∈ Ioc 0 N,
      Λ (n + c₁) * Λ (n + c₂) * Λ (n + c₃) ≤
        ((if n ∈ Ptriple then (1 : ℝ) else 0) +
         (if n ∈ Q₁ then (1 : ℝ) else 0) +
         (if n ∈ Q₂ then (1 : ℝ) else 0) +
         (if n ∈ Q₃ then (1 : ℝ) else 0)) * (Real.log (L : ℝ)) ^ 3 := by
    intro n hn
    have hle := (mem_Ioc.mp hn).2
    exact vonMangoldt_triple_le_ind hn (by omega) (by omega) (by omega) hlogL_nn
  have hsum_le :
      (∑ n ∈ Ioc 0 N, Λ (n + c₁) * Λ (n + c₂) * Λ (n + c₃)) ≤
        ((Ptriple.card : ℝ) + (Q₁.card : ℝ) + (Q₂.card : ℝ) + (Q₃.card : ℝ)) * (Real.log (L : ℝ)) ^ 3 := by
    calc
      (∑ n ∈ Ioc 0 N, Λ (n + c₁) * Λ (n + c₂) * Λ (n + c₃))
          ≤ ∑ n ∈ Ioc 0 N, ((if n ∈ Ptriple then (1 : ℝ) else 0) + (if n ∈ Q₁ then 1 else 0) +
              (if n ∈ Q₂ then 1 else 0) + (if n ∈ Q₃ then 1 else 0)) * (Real.log (L : ℝ)) ^ 3 :=
            Finset.sum_le_sum hpt
      _ = (∑ n ∈ Ioc 0 N, ((if n ∈ Ptriple then (1 : ℝ) else 0) + (if n ∈ Q₁ then 1 else 0) +
              (if n ∈ Q₂ then 1 else 0) + (if n ∈ Q₃ then 1 else 0))) * (Real.log (L : ℝ)) ^ 3 :=
            (Finset.sum_mul _ _ _).symm
      _ = ((Ptriple.card : ℝ) + (Q₁.card : ℝ) + (Q₂.card : ℝ) + (Q₃.card : ℝ)) * (Real.log (L : ℝ)) ^ 3 := by
            congr 1
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
            have hc : ∀ S : Finset ℕ, S ⊆ Ioc 0 N → (∑ n ∈ Ioc 0 N, if n ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
              intro S hS; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]; simp
            rw [hc Ptriple (Finset.filter_subset _ _), hc Q₁ (Finset.filter_subset _ _),
              hc Q₂ (Finset.filter_subset _ _), hc Q₃ (Finset.filter_subset _ _)]
  have hPtriple_eq : Ptriple = (Ioc 0 N).filter (fun n => ∀ c ∈ shifts, (n + c).Prime) := by
    ext n; simp [Ptriple, shifts]
  have hsel := selberg_upper_d (N := N) (z := z) (by omega : 1 ≤ shifts.card) hP1 hP2 hz1
  rw [← hPtriple_eq, hcard] at hsel
  have hG3_ge : (Real.log (L : ℝ) / (64 * (B : ℝ))) ^ 3 ≤ Gval 3 B z := by
    have h1 := Gval_three_lower (z := z) (by omega : 4 ≤ P₀) hz1
    have hstep : Real.log (L : ℝ) / (64 * (B : ℝ)) ≤ Real.log (((M - 1) / B + 2 : ℕ) : ℝ) / (B : ℝ) := by
      have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
      rw [div_le_div_iff₀ (by positivity) hBpos]
      nlinarith
    exact (pow_le_pow_left₀ (by positivity) hstep 3).trans h1
  have hG3_pos : 0 < Gval 3 B z := by
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2 ≤ L)
    have hlog_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
    exact lt_of_lt_of_le (by positivity) hG3_ge
  have hmain_bound : (N : ℝ) / Gval 3 B z * (Real.log (L : ℝ)) ^ 3 ≤ (64 * (B : ℝ)) ^ 3 * (N : ℝ) := by
    have h1 : (Real.log (L : ℝ)) ^ 3 / Gval 3 B z ≤ (64 * (B : ℝ)) ^ 3 := by
      rw [div_le_iff₀ hG3_pos, mul_comm]
      rw [div_pow] at hG3_ge
      have h64B : (0 : ℝ) < (64 * (B : ℝ)) ^ 3 := by positivity
      exact (div_le_iff₀ h64B).mp hG3_ge
    calc
      (N : ℝ) / Gval 3 B z * (Real.log (L : ℝ)) ^ 3 = (N : ℝ) * ((Real.log (L : ℝ)) ^ 3 / Gval 3 B z) := by ring
      _ ≤ (N : ℝ) * (64 * (B : ℝ)) ^ 3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
      _ = (64 * (B : ℝ)) ^ 3 * (N : ℝ) := by ring
  have hQ_bound : ∀ c : ℕ, c ≤ C →
      (((Ioc 0 N).filter (fun n => IsPrimePow (n + c) ∧ ¬ (n + c).Prime)).card : ℝ) ≤
        (Nat.sqrt L : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ) := by
    intro c hc
    have hcard_le : ((Ioc 0 N).filter (fun n => IsPrimePow (n + c) ∧ ¬ (n + c).Prime)).card ≤
        ((Icc 1 L).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime)).card := by
      refine Finset.card_le_card_of_injOn (fun n => n + c) ?_ ?_
      · intro n hn
        obtain ⟨hI, hpp, hnp⟩ := mem_filter.mp hn
        have hlo : 0 < n := (mem_Ioc.mp hI).1
        have hhi : n ≤ N := (mem_Ioc.mp hI).2
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, hpp, hnp⟩
      · intro n₁ _ n₂ _ hEq; dsimp only at hEq; omega
    exact_mod_cast hcard_le.trans (proper_primePow_card_le L)
  have hlog3_nn : 0 ≤ (Real.log (L : ℝ)) ^ 3 := pow_nonneg hlogL_nn 3
  have hQ1' : (Q₁.card : ℝ) * (Real.log (L : ℝ)) ^ 3 ≤ (N : ℝ) :=
    (mul_le_mul_of_nonneg_right (hQ_bound c₁ (le_max_left _ _)) hlog3_nn).trans htail2
  have hQ2' : (Q₂.card : ℝ) * (Real.log (L : ℝ)) ^ 3 ≤ (N : ℝ) :=
    (mul_le_mul_of_nonneg_right (hQ_bound c₂ ((le_max_left _ _).trans (le_max_right _ _))) hlog3_nn).trans htail2
  have hQ3' : (Q₃.card : ℝ) * (Real.log (L : ℝ)) ^ 3 ≤ (N : ℝ) :=
    (mul_le_mul_of_nonneg_right (hQ_bound c₃ ((le_max_right _ _).trans (le_max_right _ _))) hlog3_nn).trans htail2
  have hPtriple' : (Ptriple.card : ℝ) * (Real.log (L : ℝ)) ^ 3 ≤ ((64 * (B : ℝ)) ^ 3 + 1) * (N : ℝ) := by
    calc
      (Ptriple.card : ℝ) * (Real.log (L : ℝ)) ^ 3
          ≤ ((z : ℝ) + (N : ℝ) / Gval 3 B z + (z : ℝ) ^ 4) * (Real.log (L : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_right hsel hlog3_nn
      _ = ((z : ℝ) + (z : ℝ) ^ 4) * (Real.log (L : ℝ)) ^ 3 +
            (N : ℝ) / Gval 3 B z * (Real.log (L : ℝ)) ^ 3 := by ring
      _ ≤ (N : ℝ) + (64 * (B : ℝ)) ^ 3 * (N : ℝ) := add_le_add htail1 hmain_bound
      _ = ((64 * (B : ℝ)) ^ 3 + 1) * (N : ℝ) := by ring
  calc
    (∑ n ∈ Ioc 0 N, Λ (n + c₁) * Λ (n + c₂) * Λ (n + c₃))
        ≤ ((Ptriple.card : ℝ) + (Q₁.card : ℝ) + (Q₂.card : ℝ) + (Q₃.card : ℝ)) * (Real.log (L : ℝ)) ^ 3 :=
          hsum_le
    _ = (Ptriple.card : ℝ) * (Real.log (L : ℝ)) ^ 3 + (Q₁.card : ℝ) * (Real.log (L : ℝ)) ^ 3 +
          (Q₂.card : ℝ) * (Real.log (L : ℝ)) ^ 3 + (Q₃.card : ℝ) * (Real.log (L : ℝ)) ^ 3 := by ring
    _ ≤ ((64 * (B : ℝ)) ^ 3 + 1) * (N : ℝ) + (N : ℝ) + (N : ℝ) + (N : ℝ) :=
          add_le_add (add_le_add (add_le_add hPtriple' hQ1') hQ2') hQ3'
    _ = ((64 * (B : ℝ)) ^ 3 + 4) * (N : ℝ) := by ring

/- Section 6: Final Assembly for `OMA.solution` -/

private lemma shifted_vonMangoldt_one_bound (c : ℕ) :
    ∀ᶠ N : ℕ in atTop, (∑ n ∈ Ioc 0 N, Λ (n + c)) ≤ 12 * (N : ℝ) := by
  refine Filter.eventually_atTop.mpr ⟨max c 1, fun N hN => ?_⟩
  have hsub : (Ioc 0 N).image (fun n => n + c) ⊆ Icc 1 (N + c) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega, by have := (mem_Ioc.mp hn).2; omega⟩
  have hinj : Set.InjOn (fun n => n + c) (Ioc 0 N : Set ℕ) := fun _ _ _ _ h => by dsimp only at h; omega
  have h1 : (∑ n ∈ Ioc 0 N, Λ (n + c)) = ∑ m ∈ (Ioc 0 N).image (fun n => n + c), Λ m :=
    (Finset.sum_image hinj).symm
  have h2 : (∑ m ∈ (Ioc 0 N).image (fun n => n + c), Λ m) ≤ ∑ m ∈ Icc 1 (N + c), Λ m :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have h3 := chebyshev_upper (N + c)
  have hcN : (c : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_left c 1) hN)
  push_cast at h3
  linarith

private lemma abs_balanced_weight_le (W c n : ℕ) :
    |(W.totient : ℝ) / (W : ℝ) * Λ (n + c) - 1| ≤ Λ (n + c) + 1 := by
  have htot : (W.totient : ℝ) / (W : ℝ) ≤ 1 := by
    by_cases hW : W = 0
    · simp [hW]
    · have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hW
      rw [div_le_one hWpos]
      exact_mod_cast Nat.totient_le W
  have htot_nn : 0 ≤ (W.totient : ℝ) / (W : ℝ) := by positivity
  have hLnn : 0 ≤ Λ (n + c) := ArithmeticFunction.vonMangoldt_nonneg
  have hprod_le : (W.totient : ℝ) / (W : ℝ) * Λ (n + c) ≤ Λ (n + c) := by nlinarith
  have hprod_nn : 0 ≤ (W.totient : ℝ) / (W : ℝ) * Λ (n + c) := mul_nonneg htot_nn hLnn
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_fourier_comb_le {N : ℕ} (hN1 : 1 ≤ N)
    {A₁ A₂ A₃ s1 s2 s3 s13 s23 s123 : ℝ}
    (hA1_nn : 0 ≤ A₁) (hA2_nn : 0 ≤ A₂)
    (hs1 : |s1| ≤ A₁ * (N : ℝ)) (hs2 : |s2| ≤ A₁ * (N : ℝ)) (hs3 : |s3| ≤ A₁ * (N : ℝ))
    (hs23 : |s23| ≤ A₂ * (N : ℝ)) (hs13 : |s13| ≤ A₂ * (N : ℝ))
    (hs123 : |s123| ≤ A₃ * (N : ℝ)) :
    |((N + 1 : ℕ) : ℝ) ^ 2 * s123 - ((N + 1 : ℕ) : ℝ) * s1 * s23 -
      ((N + 1 : ℕ) : ℝ) * s2 * s13 + s1 * s2 * s3| ≤
      (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 * (A₃ + 2 * A₁ * A₂ + A₁ ^ 3) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hN_le_N1 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
  have htri :
      |((N + 1 : ℕ) : ℝ) ^ 2 * s123 - ((N + 1 : ℕ) : ℝ) * s1 * s23 -
        ((N + 1 : ℕ) : ℝ) * s2 * s13 + s1 * s2 * s3| ≤
      ((N + 1 : ℕ) : ℝ) ^ 2 * |s123| + ((N + 1 : ℕ) : ℝ) * |s1| * |s23| +
      ((N + 1 : ℕ) : ℝ) * |s2| * |s13| + |s1| * |s2| * |s3| := by
    have h1 := abs_add_le
      (((N + 1 : ℕ) : ℝ) ^ 2 * s123 - ((N + 1 : ℕ) : ℝ) * s1 * s23 - ((N + 1 : ℕ) : ℝ) * s2 * s13)
      (s1 * s2 * s3)
    have h2 := abs_sub
      (((N + 1 : ℕ) : ℝ) ^ 2 * s123 - ((N + 1 : ℕ) : ℝ) * s1 * s23)
      (((N + 1 : ℕ) : ℝ) * s2 * s13)
    have h3 := abs_sub (((N + 1 : ℕ) : ℝ) ^ 2 * s123) (((N + 1 : ℕ) : ℝ) * s1 * s23)
    simp only [abs_mul, abs_pow, abs_of_pos hN1pos] at h1 h2 h3
    linarith
  have ht1 : ((N + 1 : ℕ) : ℝ) ^ 2 * |s123| ≤ (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 * A₃ := by
    calc
      ((N + 1 : ℕ) : ℝ) ^ 2 * |s123| ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * (A₃ * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hs123 (sq_nonneg _)
      _ = (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 * A₃ := by ring
  have ht2 : ((N + 1 : ℕ) : ℝ) * |s1| * |s23| ≤ (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 * (A₁ * A₂) := by
    have hm := mul_le_mul hs1 hs23 (abs_nonneg _) (mul_nonneg hA1_nn hNpos.le)
    have hNsq : (N : ℝ) * (N : ℝ) ≤ (N : ℝ) * ((N + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hN_le_N1 hNpos.le
    calc
      ((N + 1 : ℕ) : ℝ) * |s1| * |s23| = ((N + 1 : ℕ) : ℝ) * (|s1| * |s23|) := by ring
      _ ≤ ((N + 1 : ℕ) : ℝ) * ((A₁ * (N : ℝ)) * (A₂ * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hm hN1pos.le
      _ = ((N + 1 : ℕ) : ℝ) * ((N : ℝ) * (N : ℝ)) * (A₁ * A₂) := by ring
      _ ≤ ((N + 1 : ℕ) : ℝ) * ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) * (A₁ * A₂) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNsq hN1pos.le) (mul_nonneg hA1_nn hA2_nn)
      _ = (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 * (A₁ * A₂) := by ring
  have ht3 : ((N + 1 : ℕ) : ℝ) * |s2| * |s13| ≤ (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 * (A₁ * A₂) := by
    have hm := mul_le_mul hs2 hs13 (abs_nonneg _) (mul_nonneg hA1_nn hNpos.le)
    have hNsq : (N : ℝ) * (N : ℝ) ≤ (N : ℝ) * ((N + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hN_le_N1 hNpos.le
    calc
      ((N + 1 : ℕ) : ℝ) * |s2| * |s13| = ((N + 1 : ℕ) : ℝ) * (|s2| * |s13|) := by ring
      _ ≤ ((N + 1 : ℕ) : ℝ) * ((A₁ * (N : ℝ)) * (A₂ * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hm hN1pos.le
      _ = ((N + 1 : ℕ) : ℝ) * ((N : ℝ) * (N : ℝ)) * (A₁ * A₂) := by ring
      _ ≤ ((N + 1 : ℕ) : ℝ) * ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) * (A₁ * A₂) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNsq hN1pos.le) (mul_nonneg hA1_nn hA2_nn)
      _ = (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 * (A₁ * A₂) := by ring
  have ht4 : |s1| * |s2| * |s3| ≤ (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 * A₁ ^ 3 := by
    have hm12 := mul_le_mul hs1 hs2 (abs_nonneg _) (mul_nonneg hA1_nn hNpos.le)
    have hm123 := mul_le_mul hm12 hs3 (abs_nonneg _) (by positivity)
    have hNsq : (N : ℝ) ^ 2 ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ hNpos.le hN_le_N1 2
    calc
      |s1| * |s2| * |s3| ≤ (A₁ * (N : ℝ)) * (A₁ * (N : ℝ)) * (A₁ * (N : ℝ)) := hm123
      _ = (N : ℝ) * (N : ℝ) ^ 2 * A₁ ^ 3 := by ring
      _ ≤ (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 * A₁ ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNsq hNpos.le) (pow_nonneg hA1_nn 3)
  calc
    |((N + 1 : ℕ) : ℝ) ^ 2 * s123 - ((N + 1 : ℕ) : ℝ) * s1 * s23 -
        ((N + 1 : ℕ) : ℝ) * s2 * s13 + s1 * s2 * s3|
        ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * |s123| + ((N + 1 : ℕ) : ℝ) * |s1| * |s23| +
            ((N + 1 : ℕ) : ℝ) * |s2| * |s13| + |s1| * |s2| * |s3| := htri
    _ ≤ (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 * A₃ +
          (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 * (A₁ * A₂) +
          (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 * (A₁ * A₂) +
          (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 * A₁ ^ 3 :=
        add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
    _ = (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 * (A₃ + 2 * A₁ * A₂ + A₁ ^ 3) := by ring

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro k m _ _ hinj _ i₁ i₂ i₃ h12 h13 h23
  refine Filter.Eventually.of_forall fun s => ?_
  intro W r _
  set c₁ := m i₁
  set c₂ := m i₂
  set c₃ := m i₃
  have hc12 : c₁ ≠ c₂ := hinj.ne h12
  have hc13 : c₁ ≠ c₃ := hinj.ne h13
  have hc23 : c₂ ≠ c₃ := hinj.ne h23
  obtain ⟨K₁₂, hK₁₂_pos, hK₁₂⟩ := shifted_vonMangoldt_two_bound hc12
  obtain ⟨K₁₃, hK₁₃_pos, hK₁₃⟩ := shifted_vonMangoldt_two_bound hc13
  obtain ⟨K₂₃, hK₂₃_pos, hK₂₃⟩ := shifted_vonMangoldt_two_bound hc23
  obtain ⟨K₁₂₃, hK₁₂₃_pos, hK₁₂₃⟩ := shifted_vonMangoldt_three_bound hc12 hc13 hc23
  set A₁ : ℝ := 13
  set A₂ : ℝ := max K₁₂ (max K₁₃ K₂₃) + 25
  set A₃ : ℝ := K₁₂₃ + K₁₂ + K₁₃ + K₂₃ + 37
  refine ⟨(W : ℝ) * (A₃ + 2 * A₁ * A₂ + A₁ ^ 3) + 1, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1,
    shifted_vonMangoldt_one_bound c₁, shifted_vonMangoldt_one_bound c₂, shifted_vonMangoldt_one_bound c₃,
    hK₁₂, hK₁₃, hK₂₃, hK₁₂₃] with N hN1 h1 h2 h3 h12b h13b h23b h123b
  set S := (Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  let f₁ : ℕ → ℝ := fun n => (W.totient : ℝ) / (W : ℝ) * Λ (n + c₁) - 1
  let f₂ : ℕ → ℝ := fun n => (W.totient : ℝ) / (W : ℝ) * Λ (n + c₂) - 1
  let f₃ : ℕ → ℝ := fun n => (W.totient : ℝ) / (W : ℝ) * Λ (n + c₃) - 1
  have hS_sub : S ⊆ Ioc 0 N := Finset.filter_subset _ _
  have hinv := fourier_2d_interior N S hS_sub f₁ f₂ f₃
  -- Match the exact goal expression with fourier_2d_interior
  have hsum_eq :
      (∑ ξ₁ ∈ Ico 1 (N + 1), ∑ ξ₂ ∈ Ico 1 (N + 1),
        (∑ n ∈ S, ((f₁ n : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
        (∑ n ∈ S, ((f₂ n : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
        starRingEnd ℂ
          (∑ n ∈ S, ((f₃ n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))) =
      ((((N + 1 : ℕ) : ℝ) ^ 2 * (∑ n ∈ S, f₁ n * f₂ n * f₃ n) -
        ((N + 1 : ℕ) : ℝ) * (∑ n ∈ S, f₁ n) * (∑ n ∈ S, f₂ n * f₃ n) -
        ((N + 1 : ℕ) : ℝ) * (∑ n ∈ S, f₂ n) * (∑ n ∈ S, f₁ n * f₃ n) +
        (∑ n ∈ S, f₁ n) * (∑ n ∈ S, f₂ n) * (∑ n ∈ S, f₃ n) : ℝ) : ℂ) := by
    convert hinv using 1
    refine Finset.sum_congr rfl fun ξ₁ _ => Finset.sum_congr rfl fun ξ₂ _ => ?_
    congr 2
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Nat.cast_add]
  change ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) * _‖ ≤ _
  rw [hsum_eq, norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  -- Bound the four physical-space sums
  have h1_bound : ∀ c : ℕ, (∑ n ∈ Ioc 0 N, Λ (n + c)) ≤ 12 * (N : ℝ) →
      |∑ n ∈ S, ((W.totient : ℝ) / (W : ℝ) * Λ (n + c) - 1)| ≤ A₁ * (N : ℝ) := by
    intro c hc
    calc
      |∑ n ∈ S, ((W.totient : ℝ) / (W : ℝ) * Λ (n + c) - 1)|
          ≤ ∑ n ∈ S, |(W.totient : ℝ) / (W : ℝ) * Λ (n + c) - 1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ S, (Λ (n + c) + 1) := Finset.sum_le_sum fun n _ => abs_balanced_weight_le W c n
      _ ≤ ∑ n ∈ Ioc 0 N, (Λ (n + c) + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun n _ _ => by linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n + c)]
      _ = (∑ n ∈ Ioc 0 N, Λ (n + c)) + (N : ℝ) := by rw [Finset.sum_add_distrib]; simp
      _ ≤ A₁ * (N : ℝ) := by dsimp only [A₁]; linarith
  have hf1 : |∑ n ∈ S, f₁ n| ≤ A₁ * (N : ℝ) := h1_bound c₁ h1
  have hf2 : |∑ n ∈ S, f₂ n| ≤ A₁ * (N : ℝ) := h1_bound c₂ h2
  have hf3 : |∑ n ∈ S, f₃ n| ≤ A₁ * (N : ℝ) := h1_bound c₃ h3
  have h2_bound : ∀ ca cb : ℕ, ∀ K : ℝ,
      (∑ n ∈ Ioc 0 N, Λ (n + ca)) ≤ 12 * (N : ℝ) →
      (∑ n ∈ Ioc 0 N, Λ (n + cb)) ≤ 12 * (N : ℝ) →
      (∑ n ∈ Ioc 0 N, Λ (n + ca) * Λ (n + cb)) ≤ K * (N : ℝ) →
      K ≤ max K₁₂ (max K₁₃ K₂₃) →
      |∑ n ∈ S, ((W.totient : ℝ) / (W : ℝ) * Λ (n + ca) - 1) *
          ((W.totient : ℝ) / (W : ℝ) * Λ (n + cb) - 1)| ≤ A₂ * (N : ℝ) := by
    intro ca cb K hca hcb hcab hKle
    calc
      |∑ n ∈ S, _| ≤ ∑ n ∈ S, |((W.totient : ℝ) / (W : ℝ) * Λ (n + ca) - 1) *
          ((W.totient : ℝ) / (W : ℝ) * Λ (n + cb) - 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ S, (Λ (n + ca) + 1) * (Λ (n + cb) + 1) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul]
            exact mul_le_mul (abs_balanced_weight_le W ca n) (abs_balanced_weight_le W cb n)
              (abs_nonneg _) (by linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n + ca)])
      _ ≤ ∑ n ∈ Ioc 0 N, (Λ (n + ca) + 1) * (Λ (n + cb) + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun n _ _ =>
              mul_nonneg (by linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n + ca)])
                (by linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n + cb)])
      _ = (∑ n ∈ Ioc 0 N, Λ (n + ca) * Λ (n + cb)) + (∑ n ∈ Ioc 0 N, Λ (n + ca)) +
            (∑ n ∈ Ioc 0 N, Λ (n + cb)) + (N : ℝ) := by
            have hexp : ∀ n, (Λ (n + ca) + 1) * (Λ (n + cb) + 1) =
                Λ (n + ca) * Λ (n + cb) + Λ (n + ca) + Λ (n + cb) + 1 := fun _ => by ring
            simp_rw [hexp, Finset.sum_add_distrib]
            simp
      _ ≤ A₂ * (N : ℝ) := by
            dsimp only [A₂]
            have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            nlinarith
  have hf23 : |∑ n ∈ S, f₂ n * f₃ n| ≤ A₂ * (N : ℝ) :=
    h2_bound c₂ c₃ K₂₃ h2 h3 h23b ((le_max_right K₁₃ K₂₃).trans (le_max_right K₁₂ _))
  have hf13 : |∑ n ∈ S, f₁ n * f₃ n| ≤ A₂ * (N : ℝ) :=
    h2_bound c₁ c₃ K₁₃ h1 h3 h13b ((le_max_left K₁₃ K₂₃).trans (le_max_right K₁₂ _))
  have hf123 : |∑ n ∈ S, f₁ n * f₂ n * f₃ n| ≤ A₃ * (N : ℝ) := by
    calc
      |∑ n ∈ S, f₁ n * f₂ n * f₃ n| ≤ ∑ n ∈ S, |f₁ n * f₂ n * f₃ n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ S, (Λ (n + c₁) + 1) * (Λ (n + c₂) + 1) * (Λ (n + c₃) + 1) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul, abs_mul]
            have h12_le := mul_le_mul (abs_balanced_weight_le W c₁ n) (abs_balanced_weight_le W c₂ n)
              (abs_nonneg _) (by linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n + c₁)])
            exact mul_le_mul h12_le (abs_balanced_weight_le W c₃ n) (abs_nonneg _)
              (mul_nonneg (by linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n + c₁)])
                (by linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n + c₂)]))
      _ ≤ ∑ n ∈ Ioc 0 N, (Λ (n + c₁) + 1) * (Λ (n + c₂) + 1) * (Λ (n + c₃) + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun n _ _ =>
              mul_nonneg (mul_nonneg (by linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n + c₁)])
                (by linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n + c₂)]))
                (by linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n + c₃)])
      _ = (∑ n ∈ Ioc 0 N, Λ (n + c₁) * Λ (n + c₂) * Λ (n + c₃)) +
            (∑ n ∈ Ioc 0 N, Λ (n + c₁) * Λ (n + c₂)) +
            (∑ n ∈ Ioc 0 N, Λ (n + c₁) * Λ (n + c₃)) +
            (∑ n ∈ Ioc 0 N, Λ (n + c₂) * Λ (n + c₃)) +
            (∑ n ∈ Ioc 0 N, Λ (n + c₁)) +
            (∑ n ∈ Ioc 0 N, Λ (n + c₂)) +
            (∑ n ∈ Ioc 0 N, Λ (n + c₃)) + (N : ℝ) := by
            have hexp : ∀ n, (Λ (n + c₁) + 1) * (Λ (n + c₂) + 1) * (Λ (n + c₃) + 1) =
                Λ (n + c₁) * Λ (n + c₂) * Λ (n + c₃) +
                Λ (n + c₁) * Λ (n + c₂) + Λ (n + c₁) * Λ (n + c₃) + Λ (n + c₂) * Λ (n + c₃) +
                Λ (n + c₁) + Λ (n + c₂) + Λ (n + c₃) + 1 := fun _ => by ring
            simp_rw [hexp, Finset.sum_add_distrib]
            simp
      _ ≤ A₃ * (N : ℝ) := by dsimp only [A₃]; linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have habs_comb := abs_fourier_comb_le hN1 (by positivity : (0 : ℝ) ≤ A₁)
    (by positivity : (0 : ℝ) ≤ A₂) hf1 hf2 hf3 hf23 hf13 hf123
  have hden_pos : (0 : ℝ) < (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
  calc
    (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2) * |_|
        ≤ (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2) *
            ((N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 * (A₃ + 2 * A₁ * A₂ + A₁ ^ 3)) :=
          mul_le_mul_of_nonneg_left habs_comb (by positivity)
    _ = (W : ℝ) * (A₃ + 2 * A₁ * A₂ + A₁ ^ 3) := by field_simp [hden_pos.ne']
    _ ≤ (W : ℝ) * (A₃ + 2 * A₁ * A₂ + A₁ ^ 3) + 1 := by linarith

