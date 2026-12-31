import OMAReductions.R_pointwise_multiple_ergodic_averages_arithmetic_progressions_R1

/-!
# Binary shift reduction for multiple ergodic averages

Starting from @Magicalliuning's R1.H2 for the problem stated by @cenyejinxi
(N. Frantzikinakis, https://arxiv.org/abs/1103.3808, Problem 11), separate a one-factor
approximation lemma from a single symbolic test. Each row of a binary array
records membership of an orbit point in the chosen measurable sets.
-/

namespace OMA.R_pointwise_multiple_ergodic_averages_arithmetic_progressions_R1_H2_R1

open Filter Topology MeasureTheory

/-- Weighted convergence extends from indicators to bounded complex observables.
The weights need only be bounded along each individual sample path. -/
def H1 : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → ℕ → ℂ) (y : X → ℕ → X),
    (∀ x, ∃ C : ℝ, ∀ n, ‖w x n‖ ≤ C) →
    (∀ A : Set X, MeasurableSet A → ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, w x n * A.indicator (fun _ => (1 : ℂ)) (y x n)) /
        (N : ℂ)) atTop (𝓝 L)) →
    ∀ g : X → ℂ, Measurable g → (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) →
      ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto
        (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, w x n * g (y x n)) / (N : ℂ)) atTop (𝓝 L)

/-- Only the coordinate tests on the two-sided binary array shift remain.
The law is shift invariant and need not have independent coordinates. -/
def H2 : Prop :=
  ∀ (ν : Measure (ℤ → ℕ → Bool)) [IsProbabilityMeasure ν],
    ν.map (fun z t => z (t + 1)) = ν →
    ∀ k : ℕ, 3 ≤ k →
      ∀ᵐ z ∂ν, ∃ L : ℂ, Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.Icc 1 N, ∏ j ∈ Finset.Icc 1 k,
            if z (↑(j * n)) j then (1 : ℂ) else 0) / (N : ℂ))
        atTop (𝓝 L)

lemma binary_test (h : H2) {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (k : ℕ) (hk : 3 ≤ k) (A : ℕ → Set X) (hA : ∀ j, MeasurableSet (A j)) :
    ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, ∏ j ∈ Finset.Icc 1 k,
        (A j).indicator (fun _ => (1 : ℂ)) ((⇑T)^[j * n] x)) / (N : ℂ))
      atTop (𝓝 L) := by
  classical
  let orbit : ℤ → X → X := fun t => ⇑((T.toEquiv : Equiv.Perm X) ^ t)
  have horbit : ∀ t, Measurable (orbit t) := by
    intro t
    cases t with
    | ofNat n =>
      change Measurable (⇑((T.toEquiv : Equiv.Perm X) ^ (n : ℤ)))
      rw [zpow_natCast, Equiv.Perm.coe_pow]
      exact T.measurable.iterate n
    | negSucc n =>
      change Measurable (⇑((T.toEquiv : Equiv.Perm X) ^ (Int.negSucc n)))
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
      exact T.symm.measurable.iterate (n + 1)
  let code : X → ℤ → ℕ → Bool := fun x t j => if orbit t x ∈ A j then true else false
  have hc : Measurable code := by
    apply measurable_pi_lambda
    intro t
    apply measurable_pi_lambda
    intro j
    exact Measurable.ite ((horbit t) (hA j)) measurable_const measurable_const
  let shift : (ℤ → ℕ → Bool) → ℤ → ℕ → Bool := fun z t => z (t + 1)
  have hs : Measurable shift := measurable_pi_lambda _ fun t => measurable_pi_apply (t + 1)
  have hcomm : shift ∘ code = code ∘ T := by
    funext x t
    have he : orbit (t + 1) x = orbit t (T x) := by
      simp [orbit, zpow_add]
    simp only [Function.comp_apply, shift, code, he]
  have hinv : (μ.map code).map shift = μ.map code := by
    rw [Measure.map_map hs hc, hcomm, ← Measure.map_map hc hT.measurable, hT.map_eq]
  let := Measure.isProbabilityMeasure_map hc.aemeasurable (μ := μ)
  filter_upwards [ae_of_ae_map hc.aemeasurable (h _ hinv k hk)] with x hx
  have hnat (n : ℕ) : orbit n x = (⇑T)^[n] x := by
    simp [orbit, Equiv.Perm.coe_pow]
  have bit (n j : ℕ) : (if code x n j then (1 : ℂ) else 0) =
      (A j).indicator (fun _ => (1 : ℂ)) ((⇑T)^[n] x) := by
    simp only [code, hnat]
    by_cases ha : (⇑T)^[n] x ∈ A j <;> simp [ha]
  simpa only [bit] using hx

theorem main : H1 → H2 →
    OMA.R_pointwise_multiple_ergodic_averages_arithmetic_progressions_R1.H2 := by
  intro extend binary X _ μ _ T hT _ k hk f hf hb
  classical
  -- Allow arbitrary bounded observables at the indices in s, indicators elsewhere.
  let I := Finset.Icc 1 k
  have step (s : Finset ℕ) (hs : s ⊆ I) (g : ℕ → X → ℂ)
      (hg : ∀ j ∈ I, Measurable (g j))
      (hbg : ∀ j ∈ I, ∃ C : ℝ, ∀ x, ‖g j x‖ ≤ C)
      (hind : ∀ j ∈ I, j ∉ s → ∃ A : Set X, MeasurableSet A ∧
        g j = A.indicator (fun _ => (1 : ℂ))) :
      ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, ∏ j ∈ I, g j ((⇑T)^[j * n] x)) / (N : ℂ))
        atTop (𝓝 L) := by
    induction s using Finset.induction_on generalizing g with
    | empty =>
      have hall : ∀ j, ∃ A : Set X, MeasurableSet A ∧
          (j ∈ I → g j = A.indicator (fun _ => (1 : ℂ))) := by
        intro j
        by_cases hj : j ∈ I
        · obtain ⟨A, hA, h⟩ := hind j hj (by simp)
          exact ⟨A, hA, fun _ => h⟩
        · exact ⟨∅, MeasurableSet.empty, fun h => (hj h).elim⟩
      choose A hA hge using hall
      filter_upwards [binary_test binary μ T hT k hk A hA] with x hx
      obtain ⟨L, hL⟩ := hx
      refine ⟨L, hL.congr (fun N => ?_)⟩
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.prod_congr rfl
      intro j hj
      rw [hge j hj]
    | @insert i s hi ih =>
      have hiI := hs (Finset.mem_insert_self i s)
      let w := fun (x : X) (n : ℕ) => ∏ j ∈ I.erase i, g j ((⇑T)^[j * n] x)
      let y := fun (x : X) (n : ℕ) => (⇑T)^[i * n] x
      have hw : ∀ x, ∃ C : ℝ, ∀ n, ‖w x n‖ ≤ C := by
        choose! C hC using hbg
        intro x
        refine ⟨∏ j ∈ I.erase i, C j, fun n => ?_⟩
        unfold w
        rw [norm_prod]
        exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun j hj => hC j (Finset.mem_of_mem_erase hj) _)
      have htest : ∀ A : Set X, MeasurableSet A → ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto
          (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N,
            w x n * A.indicator (fun _ => (1 : ℂ)) (y x n)) / (N : ℂ)) atTop (𝓝 L) := by
        intro A hA
        let u := Function.update g i (A.indicator (fun _ => (1 : ℂ)))
        have hu : ∀ j ∈ I, Measurable (u j) := by
          intro j hj
          by_cases e : j = i
          · subst j
            simpa [u] using (measurable_const (a := (1 : ℂ))).indicator hA
          · simpa [u, e] using hg j hj
        have hbu : ∀ j ∈ I, ∃ C : ℝ, ∀ x, ‖u j x‖ ≤ C := by
          intro j hj
          by_cases e : j = i
          · subst j
            refine ⟨1, fun x => ?_⟩
            by_cases hx : x ∈ A <;> simp [u, Set.indicator, hx]
          · simpa [u, e] using hbg j hj
        have hui : ∀ j ∈ I, j ∉ s → ∃ B : Set X, MeasurableSet B ∧
            u j = B.indicator (fun _ => (1 : ℂ)) := by
          intro j hj hjs
          by_cases e : j = i
          · exact ⟨A, hA, by simp [u, e]⟩
          · simpa [u, e] using hind j hj (by simp [e, hjs])
        filter_upwards [ih (Finset.Subset.trans (Finset.subset_insert i s) hs) u hu hbu hui]
          with x hx
        obtain ⟨L, hL⟩ := hx
        refine ⟨L, hL.congr (fun N => ?_)⟩
        congr 1
        apply Finset.sum_congr rfl
        intro n _
        rw [← I.prod_erase_mul _ hiI]
        simp only [u, Function.update_self, y]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      filter_upwards [extend X μ w y hw htest (g i) (hg i hiI) (hbg i hiI)] with x hx
      obtain ⟨L, hL⟩ := hx
      refine ⟨L, hL.congr (fun N => ?_)⟩
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      exact I.prod_erase_mul _ hiI
  exact step I (Finset.Subset.refl _) f hf hb (fun _ hj h => (h hj).elim)

end OMA.R_pointwise_multiple_ergodic_averages_arithmetic_progressions_R1_H2_R1
