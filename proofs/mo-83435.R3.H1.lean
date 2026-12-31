import OMAReductions.R_mo_83435_R3

/-!
OpenAI, openai/math (Apache-2.0), lean/OAI/NumberTheory/Transcendence
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
Lean port by laurilehtinen, https://github.com/lefttosolve2/open-math-agents/pull/383012
Modified for this result. Modules are regrouped by their mathematical dependencies.
-/

private lemma independentPrimeLogs {ι : Type} [DecidableEq ι] (p : ι → ℕ)
    (hinj : Function.Injective p) (hprime : ∀ j, (p j).Prime) :
    LinearIndependent ℚ (fun j : ι => (Real.log (p j : ℝ) : ℂ)) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hreal : ∑ j ∈ s, (g j : ℝ) * Real.log (p j : ℝ) = 0 := by
    have hre := congrArg Complex.re hg
    rw [Complex.re_sum] at hre
    simp only [zsmul_eq_mul, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    exact hre
  have hexp : ∏ j ∈ s, ((p j : ℝ) ^ (g j)) = 1 := by
    have h1 : Real.exp (∑ j ∈ s, (g j : ℝ) * Real.log (p j : ℝ)) = 1 := by
      rw [hreal, Real.exp_zero]
    rw [Real.exp_sum] at h1
    refine Eq.trans ?_ h1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hp_pos : (0 : ℝ) < (p j : ℝ) := by exact_mod_cast (hprime j).pos
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hp_pos, mul_comm]
  let sPos := s.filter (fun j => 0 < g j)
  let sNeg := s.filter (fun j => g j < 0)
  have hprod_eq : (∏ j ∈ sPos, (p j) ^ (g j).toNat : ℕ) =
      (∏ j ∈ sNeg, (p j) ^ (-g j).toNat : ℕ) := by
    have hreal_eq : (∏ j ∈ sPos, ((p j : ℝ) ^ (g j).toNat)) =
        (∏ j ∈ sNeg, ((p j : ℝ) ^ (-g j).toNat)) := by
      have hpos_mul : (∏ j ∈ sPos, ((p j : ℝ) ^ (g j))) *
          (∏ j ∈ sNeg, ((p j : ℝ) ^ (g j))) = 1 := by
        have hunion : sPos ∪ sNeg = s.filter (fun j => g j ≠ 0) := by
          ext j
          simp only [sPos, sNeg, Finset.mem_union, Finset.mem_filter]
          by_cases hjs : j ∈ s
          · simp only [hjs, true_and]; constructor <;> [rintro (h | h); intro h] <;> omega
          · simp [hjs]
        have hdisj : Disjoint sPos sNeg := by
          rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
        rw [← Finset.prod_union hdisj, hunion, ← hexp]
        refine Finset.prod_subset (Finset.filter_subset _ s) ?_
        intro j hj hnot
        have h0 : g j = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
        rw [h0, zpow_zero]
      have hneg_inv : ∏ j ∈ sNeg, ((p j : ℝ) ^ (g j)) =
          (∏ j ∈ sNeg, ((p j : ℝ) ^ (-g j).toNat))⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hlt : g j < 0 := (Finset.mem_filter.mp hj).2
        have hnat : ((-g j).toNat : ℤ) = -g j := Int.toNat_of_nonneg (by omega)
        rw [← zpow_natCast, hnat, zpow_neg, inv_inv]
      have hpos_eq : ∏ j ∈ sPos, ((p j : ℝ) ^ (g j)) =
          ∏ j ∈ sPos, ((p j : ℝ) ^ (g j).toNat) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hgt : 0 < g j := (Finset.mem_filter.mp hj).2
        have hnat : ((g j).toNat : ℤ) = g j := Int.toNat_of_nonneg (by omega)
        rw [← zpow_natCast, hnat]
      rw [hpos_eq, hneg_inv] at hpos_mul
      have hne0 : (∏ j ∈ sNeg, ((p j : ℝ) ^ (-g j).toNat)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (by exact_mod_cast (hprime j).ne_zero)
      exact (mul_inv_eq_one₀ hne0).mp hpos_mul
    exact_mod_cast hreal_eq
  by_contra hgi
  have hpi : (p i).Prime := hprime i
  rcases lt_or_gt_of_ne hgi with hlt | hgt
  · have hmem : i ∈ sNeg := Finset.mem_filter.mpr ⟨hi, hlt⟩
    have hdvd_rhs : p i ∣ ∏ j ∈ sNeg, (p j) ^ (-g j).toNat := by
      have hpos : 0 < (-g i).toNat := by omega
      exact dvd_trans (dvd_pow_self (p i) hpos.ne') (Finset.dvd_prod_of_mem _ hmem)
    rw [← hprod_eq] at hdvd_rhs
    obtain ⟨j, hj, hdiv⟩ := (hpi.prime.dvd_finsetProd_iff _).mp hdvd_rhs
    have hpj_eq : p i = p j := (Nat.prime_dvd_prime_iff_eq hpi (hprime j)).mp
      (hpi.prime.dvd_of_dvd_pow hdiv)
    have hij : i = j := hinj hpj_eq
    have hj_pos : 0 < g j := (Finset.mem_filter.mp hj).2
    subst hij; omega
  · have hmem : i ∈ sPos := Finset.mem_filter.mpr ⟨hi, hgt⟩
    have hdvd_lhs : p i ∣ ∏ j ∈ sPos, (p j) ^ (g j).toNat := by
      have hpos : 0 < (g i).toNat := by omega
      exact dvd_trans (dvd_pow_self (p i) hpos.ne') (Finset.dvd_prod_of_mem _ hmem)
    rw [hprod_eq] at hdvd_lhs
    obtain ⟨j, hj, hdiv⟩ := (hpi.prime.dvd_finsetProd_iff _).mp hdvd_lhs
    have hpj_eq : p i = p j := (Nat.prime_dvd_prime_iff_eq hpi (hprime j)).mp
      (hpi.prime.dvd_of_dvd_pow hdiv)
    have hij : i = j := hinj hpj_eq
    have hj_neg : g j < 0 := (Finset.mem_filter.mp hj).2
    subst hij; omega

theorem OMA.solution : OMA.R_mo_83435_R3.H1 :=
  independentPrimeLogs (Nat.nth Nat.Prime) (Nat.nth_injective Nat.infinite_setOfPred_prime)
    Nat.prime_nth_prime
