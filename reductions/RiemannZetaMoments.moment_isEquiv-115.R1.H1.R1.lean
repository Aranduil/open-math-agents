import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_115_R1

-- Credit: @para1lel
namespace OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1_H1_R1
open Filter Real Topology Complex Asymptotics RiemannZetaMoments
open scoped Nat

/-- Absolute logarithmic convergence and strict positivity of the arithmetic Euler product. -/
def H1 : Prop := ∀ k : ℕ, 0 < arithmeticFactor k ∧ Summable (fun p : Nat.Primes =>
    |Real.log ((1 - 1 / (p:ℝ)) ^ (k ^ 2) * ∑' m : ℕ, (k.multichoose m : ℝ) ^ 2 / (p:ℝ) ^ m)|)

/-- A triangularly weighted moment with positive leading constant recovers the sharp cutoff. -/
def H2 : Prop := ∀ (k : ℕ) (c : ℝ), 0<c →
    Tendsto (fun T : ℝ => (∫ t in (0:ℝ)..T, (T-t)*‖riemannZeta (1/2+I*t)‖^(2*k)) /
      (T^2*(Real.log T)^(k^2))) atTop (𝓝 (c/2)) →
    moment k ~[atTop] fun T : ℝ => c * (Real.log T)^(k^2)

/-- The remaining asymptotic has a continuous weight vanishing at the upper endpoint. -/
def H3 : Prop := ∀ k : ℕ, 0<k →
    Tendsto (fun T : ℝ => (∫ t in (0:ℝ)..T, (T-t)*‖riemannZeta (1/2+I*t)‖^(2*k)) /
      (T^2*(Real.log T)^(k^2))) atTop
      (𝓝 ((arithmeticFactor k * ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !)/2))

theorem main : H1 → H2 → H3 → OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1.H1 := by
  intro euler recover smooth k
  cases k with
  | zero =>
    apply Filter.EventuallyEq.isEquivalent; filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp [moment,arithmeticFactor_zero,ht.ne']
  | succ k =>
    apply recover (k+1) _ _ (smooth (k+1) (by omega))
    exact mul_pos (euler (k+1)).1 (Finset.prod_pos (fun _ _ => by positivity))
end OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1_H1_R1
