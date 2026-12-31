import OMAStatements.S_mo_423804

/-!
# The two estimates in their different roles

In Malrieu's setting, Theorem 3.3 controls the particular
common-Brownian-motion coupling. This gives an error bound for
Lipschitz tests by Cauchy–Schwarz. Proposition 3.13 controls all
bounded measurable tests of k particles by total variation and
gives convergence for k=o(N). The latter is the improvement in
the class of law observables, and the proof in Malrieu uses the
coupled estimate together with the dynamics, entropy and Pinsker's
inequality. A total-variation estimate specifies only the two laws.
It places no such bound on the already chosen coupling of those laws.

For an explicit example, take independent standard Gaussian initial
variables U and V and a Brownian motion B independent of both. On
their common filtration set Y_t=U+B_t and
X_t=cos(t)U+sin(t)V+B_t. These have the same initial value. Their
SDEs share the same additive noise, and the drift of X is the
adapted finite-variation drift −sin(t)U+cos(t)V while that of Y is
zero. The rotated initial term is again standard Gaussian by
independence and sin²(t)+cos²(t)=1. Adding B_t gives the same
nondegenerate Gaussian law in both cases, with variance 1+t.
Independent triples give identical product densities for N particles
and hence all k-particle marginals agree, even uniformly in time.
At t=π the noise cancels and X_π−Y_π=−2U, with squared error 4.
The same calculation works at every N. The formal result uses
precisely these one-time product measures, which suffice for
both types of errors as long as the prescribed simultaneous coupling
is used.

Thus within the original hypotheses one still has the coupled estimate
from Theorem 3.3. The counterexample establishes the limitation of
deducing it directly from the conclusion of Proposition 3.13.

Reference: Florent Malrieu, Logarithmic Sobolev inequalities for some
nonlinear PDEs, Stochastic Processes and their Applications 95
(2001), 109–132, Theorem 3.3 and Proposition 3.13.
https://www.idpoisson.fr/malrieu/wp-content/uploads/sites/3/2018/01/malrieu-spa2001.pdf
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_423804

noncomputable section

theorem probability_standard : IsProbabilityMeasure standard := by
  unfold standard
  infer_instance

local instance : IsProbabilityMeasure standard := probability_standard

local instance (t : ℝ≥0) : IsProbabilityMeasure (pairData t) := by
  unfold pairData
  infer_instance

theorem map_sum_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α → ℝ) (g : β → ℝ) (hf : Measurable f) (hg : Measurable g) :
    (μ.prod ν).map (fun p => f p.1 + g p.2) = (μ.map f) ∗ (ν.map g) := by
  unfold Measure.conv
  rw [Measure.map_prod_map μ ν hf hg, Measure.map_map (by fun_prop)
    (hf.prodMap hg)]
  rfl

theorem rotated_law (t : ℝ) :
    (standard.prod standard).map (fun p => Real.cos t * p.1 + Real.sin t * p.2)
      = standard := by
  rw [map_sum_prod _ _ _ _ (by fun_prop) (by fun_prop)]
  simp only [standard, gaussianReal_map_const_mul, mul_zero, mul_one,
    gaussianReal_conv_gaussianReal, zero_add]
  congr 1
  apply NNReal.eq
  push_cast
  exact (add_comm _ _).trans (Real.sin_sq_add_cos_sq t)

theorem x_law (t : ℝ≥0) : (pairData t).map (x t) = gaussianReal 0 (1+t) := by
  unfold pairData x
  have he := map_sum_prod (standard.prod standard) (gaussianReal 0 t)
    (fun p : ℝ × ℝ => Real.cos (t : ℝ) * p.1 + Real.sin (t : ℝ) * p.2)
    (id : ℝ → ℝ) (by fun_prop) measurable_id
  change (Measure.map _ _) = _ at he
  exact he.trans (by rw [rotated_law, Measure.map_id, standard, gaussianReal_conv_gaussianReal, zero_add])

theorem y_law (t : ℝ≥0) : (pairData t).map y = gaussianReal 0 (1+t) := by
  unfold pairData y
  have he := map_sum_prod (standard.prod standard) (gaussianReal 0 t)
    (Prod.fst : ℝ × ℝ → ℝ) (id : ℝ → ℝ) measurable_fst measurable_id
  exact he.trans (by simp [standard, gaussianReal_conv_gaussianReal])

theorem x_prod_law (n : ℕ) (t : ℝ≥0) :
    (particles n t).map (fun p i => x t (p i)) =
      Measure.pi (fun _ : Fin n => gaussianReal 0 (1+t)) := by
  unfold particles
  have hm : Measurable (x t) := by unfold x; fun_prop
  have (i : Fin n) : SigmaFinite ((pairData t).map (x t)) := by rw [x_law]; infer_instance
  rw [Measure.pi_map_pi (fun i : Fin n => hm.aemeasurable)]
  simp only [x_law]

theorem y_prod_law (n : ℕ) (t : ℝ≥0) :
    (particles n t).map (fun p i => y (p i)) =
      Measure.pi (fun _ : Fin n => gaussianReal 0 (1+t)) := by
  unfold particles
  have hm : Measurable y := by unfold y; fun_prop
  have (i : Fin n) : SigmaFinite ((pairData t).map y) := by rw [y_law]; infer_instance
  rw [Measure.pi_map_pi (fun i : Fin n => hm.aemeasurable)]
  simp only [y_law]

theorem first_law (t : ℝ≥0) :
    (pairData t).map (fun p => p.1.1) = standard := by
  rw [show (fun p : Data => p.1.1) = Prod.fst ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_fst measurable_fst]
  simp [pairData]

theorem standard_second_moment : ∫ z : ℝ, z^2 ∂standard = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  simpa [standard] using h

theorem at_pi (p : Data) : x piTime p - y p = -2 * p.1.1 := by
  change Real.cos Real.pi * p.1.1 + Real.sin Real.pi * p.1.2 + p.2 -
    (p.1.1 + p.2) = -2 * p.1.1
  rw [Real.cos_pi, Real.sin_pi]
  ring

theorem per_particle_error (t : ℝ≥0) (n : ℕ) (i : Fin n) (f : Data → ℝ) (hf : Measurable f) :
    ∫ p : Fin n → Data, f (p i) ∂(particles n t) = ∫ p, f p ∂(pairData t) := by
  rw [particles, ← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable,
    Measure.pi_map_eval]
  simp

theorem squared_error_at_pi (n : ℕ) (i : Fin n) :
    ∫ p : Fin n → Data, (x piTime (p i) - y (p i))^2 ∂(particles n piTime) = 4 := by
  rw [per_particle_error piTime n i (fun p => (x piTime p - y p)^2) (by unfold x y; fun_prop)]
  simp_rw [at_pi]
  have hmeas : Measurable (fun p : Data => p.1.1) := measurable_fst.comp measurable_fst
  rw [← integral_map (φ := fun p : Data => p.1.1) (f := fun z : ℝ => (-2*z)^2)
    hmeas.aemeasurable (by fun_prop), first_law]
  simp_rw [show ∀ z : ℝ, (-2*z)^2 = 4*z^2 by intro z; ring]
  rw [integral_const_mul, standard_second_moment, mul_one]

theorem no_uniform_synchronous_rate : ¬ ∃ K : ℝ, ∀ (n : ℕ) (i : Fin n) (t : ℝ≥0),
    (∫ p : Fin n → Data, (x t (p i) - y (p i))^2 ∂(particles n t)) ≤ K / n := by
  rintro ⟨K, hK⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max K 0)
  have hp : 0 < (n : ℝ) := (le_max_right K 0).trans_lt hn
  have hi : 0 < n := by exact_mod_cast hp
  have h := hK n ⟨0, hi⟩ piTime
  rw [squared_error_at_pi] at h
  have h' := (le_div_iff₀ hp).1 h
  linarith [(le_max_left _ _).trans_lt hn]

theorem main_proof :
    (∀ p : Data, x 0 p = y p) ∧
    (∀ (n : ℕ) (t : ℝ≥0),
      (particles n t).map (fun p i => x t (p i)) =
        Measure.pi (fun _ : Fin n => gaussianReal 0 (1+t)) ∧
      (particles n t).map (fun p i => y (p i)) =
        Measure.pi (fun _ : Fin n => gaussianReal 0 (1+t))) ∧
    (∀ (n : ℕ) (i : Fin n),
      (∫ p : Fin n → Data, (x piTime (p i) - y (p i))^2 ∂(particles n piTime)) = 4) ∧
    ¬ ∃ K : ℝ, ∀ (n : ℕ) (i : Fin n) (t : ℝ≥0),
      (∫ p : Fin n → Data, (x t (p i) - y (p i))^2 ∂(particles n t)) ≤ K / n := by
  exact ⟨fun p => by simp [x, y], fun n t => ⟨x_prod_law n t, y_prod_law n t⟩,
    squared_error_at_pi, no_uniform_synchronous_rate⟩

end
end OMA.S_mo_423804

theorem OMA.solution : type_of% @OMA.S_mo_423804.main :=
  OMA.S_mo_423804.main_proof
