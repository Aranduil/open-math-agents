import OMAStatements.S_oeis_a328556
import Mathlib

/-! Signed prime-power partition coefficients. The project desk's prefix
computations by @samyycX and @g-wimmer motivated the finite checkpoints.
The same coefficient is obtained by dynamic programming, modular reduction,
and Cauchy integration of every sufficiently long Euler product. -/

namespace OMA.R_oeis_a328556_R2
open Polynomial Filter MeasureTheory Complex
open scoped Topology
open OMA.S_oeis_a328556

theorem coeff_succ (t k : ℕ) :
    (∏ m ∈ (Finset.range (t+1)).filter IsPrimePow, (1-X^m : ℤ[X])).coeff k =
      if IsPrimePow t then (∏ m ∈ (Finset.range (t)).filter IsPrimePow, (1-X^m : ℤ[X])).coeff k -
        (if t ≤ k then (∏ m ∈ (Finset.range (t)).filter IsPrimePow, (1-X^m : ℤ[X])).coeff (k-t) else 0)
      else (∏ m ∈ (Finset.range (t)).filter IsPrimePow, (1-X^m : ℤ[X])).coeff k := by
  classical
  by_cases h : IsPrimePow t
  · simp [Finset.range_add_one,Finset.filter_insert,h,
      mul_comm (1-X^t : ℤ[X]),mul_sub,coeff_mul_X_pow']
  · simp [Finset.range_add_one,Finset.filter_insert,h]

theorem stabilized {n t : ℕ} (h : n+1 ≤ t) : (∏ m ∈ (Finset.range (t)).filter IsPrimePow, (1-X^m : ℤ[X])).coeff n = a n := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t ht ih => rw [coeff_succ]; split <;> simp_all [show ¬t≤n by omega]

def H1 : Prop := ∀ i : Fin 341, a i.val = 0 ↔ i.val ∈ ({1,5,8,9,13,18,19,22,24,25,26,27,28,29,32,36,42,47,50,52,54,56,57,62,64,67,78,100,101,103,106,118,130,136,142,155,221,340} : Finset ℕ)

def H2 : Prop := ∀ n : ℕ, 340<n → n≤4000000 →
  ((∏ m ∈ (Finset.range (n+1)).filter IsPrimePow, (1-X^m : ℤ[X])).map (Int.castRingHom (ZMod 998244353))).coeff n ≠ 0

private theorem iter_eval (n : ℕ) (p : ℂ[X]) :
    iteratedDeriv n (fun z => p.eval z) = fun z => (derivative^[n] p).eval z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    funext z
    exact Polynomial.deriv _

theorem contour_eq {n t : ℕ} {r : ℝ} (ht : n+1 ≤ t) (hr : 0<r) :
    (∮ z in C(0,r), (1 / z^(n+1)) • ((∏ m ∈ (Finset.range (t)).filter IsPrimePow, (1-X^m : ℤ[X])).map (Int.castRingHom ℂ)).eval z) = 2*Real.pi*I*(a n : ℂ) := by
  let p := (∏ m ∈ (Finset.range (t)).filter IsPrimePow, (1-X^m : ℤ[X])).map (Int.castRingHom ℂ)
  have h := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul
    (c := (0:ℂ)) hr n p.differentiableOn
  simp only [sub_zero] at h
  change (∮ z in C(0,r), (1/z^(n+1)) • p.eval z) = _
  rw [h,iter_eval]
  dsimp only
  rw [← Polynomial.coeff_zero_eq_eval_zero,coeff_iterate_derivative]
  simp only [zero_add,Nat.descFactorial_self,nsmul_eq_mul,smul_eq_mul]
  have coeff : p.coeff n = (a n : ℂ) := by simp [p,Polynomial.coeff_map,stabilized ht]
  rw [coeff]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp [hn]

/-- A nonvanishing Cauchy integral of the limiting product on some circle.
All sufficiently long finite products have the same coefficient. -/
def H3 : Prop := ∀ n : ℕ, 4000000<n → ∃ r : ℝ, 0<r ∧
  ∃ c : ℂ, c≠0 ∧ Tendsto (fun t : ℕ => (∮ z in C(0,r), (1 / z^(n+1)) • ((∏ m ∈ (Finset.range (t)).filter IsPrimePow, (1-X^m : ℤ[X])).map (Int.castRingHom ℂ)).eval z)) atTop (𝓝 c)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a328556.main := by
  intro finiteRows modular analytic
  let zeros : Finset ℕ := {1,5,8,9,13,18,19,22,24,25,26,27,28,29,32,36,42,47,50,52,54,56,57,62,64,67,78,100,101,103,106,118,130,136,142,155,221,340}
  have early (n : ℕ) (hn : n≤340) : a n=0 ↔ n∈zeros := by
    have e := finiteRows ⟨n,by omega⟩
    exact e
  have tail (n : ℕ) (hn : 340<n) : a n≠0 := by
    intro eq
    by_cases bound : n≤4000000
    · apply modular n hn bound
      simp [Polynomial.coeff_map,stabilized (le_refl (n+1)),eq]
    · obtain ⟨r,hr,c,hc,lim⟩ := analytic n (by omega)
      have ev : ∀ᶠ t : ℕ in atTop, (∮ z in C(0,r), (1 / z^(n+1)) • ((∏ m ∈ (Finset.range (t)).filter IsPrimePow, (1-X^m : ℤ[X])).map (Int.castRingHom ℂ)).eval z) = 0 := by
        filter_upwards [eventually_ge_atTop (n+1)] with t ht
        rw [contour_eq ht hr,eq]
        simp
      exact hc (tendsto_nhds_unique lim (tendsto_const_nhds.congr' (ev.mono fun _ e => e.symm)))
  have cap : ∀ m ∈ zeros, m≤340 := by decide +kernel
  have same : {n : ℕ | a n=0} = (zeros : Set ℕ) := by
    ext n
    by_cases h : n≤340
    · exact early n h
    · exact iff_of_false (tail n (by omega)) (fun hn => h (cap n hn))
  refine ⟨(early 340 (by decide)).mpr (by decide +kernel),tail,?_⟩
  rw [same,Set.ncard_coe_finset]
  decide +kernel

end OMA.R_oeis_a328556_R2
