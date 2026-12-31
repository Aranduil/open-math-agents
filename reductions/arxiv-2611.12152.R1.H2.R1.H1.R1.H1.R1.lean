import OMAReductions.R_arxiv_2611_12152_R1_H2_R1_H1_R1
import Mathlib

/-!
# The quadratic cutoff via a right-half-plane estimate

Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
The two analytic inputs separate the zero location problem from an
estimate in the half-plane of absolute convergence. The elementary
majorant and the two numerical thresholds are independent of GRH.
-/
namespace OMA.R_arxiv_2611_12152_R1_H2_R1_H1_R1_H1_R1
open Polynomial Filter Topology MeasureTheory

/-- Paired Hadamard approximants. Besides coefficient convergence we
only ask that their logarithmic derivatives at positive squares converge
to that of the conductor-normalized completion, in the original variable. -/
def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ.IsPrimitive → χ ≠ 1 → χ * χ = 1 → χ.Even → 97 < N →
    let F := fun z : ℂ => (N:ℂ) ^ (z/2) * DirichletCharacter.completedLFunction χ z
    ∃ P : ℕ → ℝ[X],
      (∀ n, ∃ (c : ℝ) (l : List ℝ), 0 < c ∧ (∀ r ∈ l, 0 ≤ r) ∧
        P n = C c * (l.map (fun r => X + C r)).prod) ∧
      (∀ k : ℕ, Tendsto (fun n => ((2*k).factorial : ℝ) * (P n).coeff k) atTop
        (𝓝 (∫ t : ℝ in Set.Ioi (1 : ℝ),
          (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * k) * t ^ (-(3 / 4 : ℝ))))) ∧
      ∀ m : ℕ, 1 ≤ m →
        let x := 2*(m:ℝ)+1
        let s : ℂ := 2*(m:ℂ)+3/2
        Tendsto (fun n => 2*x*(derivative (P n)).eval (x^2) / (P n).eval (x^2))
          atTop (𝓝 ((deriv F s / F s).re))

/-- Euler product and gamma estimate on s = 2m + 3/2. The first term
uses ψ(s/2) ≥ log((s-1)/2), and the sum majorizes the prime powers. -/
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ.IsPrimitive → χ ≠ 1 → χ * χ = 1 → χ.Even →
    ∀ m : ℕ, 1 ≤ m →
      let F := fun z : ℂ => (N:ℂ) ^ (z/2) * DirichletCharacter.completedLFunction χ z
      let s : ℂ := 2*(m:ℂ)+3/2
      Real.log (N * ((m:ℝ) + 1/4) / Real.pi) / 2 -
        (∑' k : ℕ, Real.log ((k:ℝ)+2) /
          (((k:ℝ)+2)^(2*m+1) * Real.sqrt ((k:ℝ)+2))) ≤ (deriv F s / F s).re

/-- A geometric majorant uniform in the derivative index. -/
def H3 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (∑' k : ℕ, Real.log ((k:ℝ)+2) /
      (((k:ℝ)+2)^(2*m+1) * Real.sqrt ((k:ℝ)+2))) ≤ (157/1000:ℝ) / 4^(m-1)

/-- The explicit conductor cut works from the first nontrivial index on. -/
def H4 : Prop :=
  ∀ N m : ℕ, 97 < N → 1 ≤ m →
    (4*(m:ℝ)+1)/(2*(m:ℝ)+1) <
      Real.log (N * ((m:ℝ) + 1/4) / Real.pi) / 2 - (157/1000:ℝ) / 4^(m-1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2611_12152_R1_H2_R1_H1_R1.H1 := by
  intro approx lower tail cut N hN χ hp hn hq he hN'
  obtain ⟨P,fac,coeff,conv⟩ := approx N χ hp hn hq he hN'
  refine ⟨P,fac,coeff,?_⟩
  intro m hm
  have bound := (cut N m hN' hm).trans_le
    ((sub_le_sub_left (tail m hm) _).trans (lower N χ hp hn hq he m hm))
  filter_upwards [(conv m hm).eventually_const_lt bound] with n h
  let x := 2*(m:ℝ)+1
  have hx : 0 < x := by unfold x; positivity
  have hP : 0 < (P n).eval (x^2) := by
    obtain ⟨c,l,hc,hl,hf⟩ := fac n
    rw [hf,eval_mul,eval_C]
    refine mul_pos hc ?_
    clear hf
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.prod_cons,eval_mul,eval_add,eval_X,eval_C]
      exact mul_pos (add_pos_of_pos_of_nonneg (by positivity) (hl a (by simp)))
        (ih (fun r hr => hl r (by simp [hr])))
  have h' := (div_lt_div_iff₀ hx hP).mp h
  change (4*(m:ℝ)+1) * (P n).eval (x^2) ≤ 2*x^2*(derivative (P n)).eval (x^2)
  exact h'.le.trans_eq (by ring)

end OMA.R_arxiv_2611_12152_R1_H2_R1_H1_R1_H1_R1
