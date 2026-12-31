import OMAReductions.R_mo_379086_R1

-- The running sums form a martingale with bounded increments of size at least one,
-- so they cannot converge and hence are unbounded above and below.
open OMA.S_mo_379086 DieStream DieAnswer DieDriftLaw MeasureTheory Filter in
theorem OMA.solution : OMA.R_mo_379086_R1.H2 :=
by
  intro n k _ hkn hd
  have hn : 0 < n := by omega
  have := OMA.R_mo_379086_R1.atomProb n hn
  have : IsProbabilityMeasure (law n) := by unfold law; infer_instance
  have h0 : ∑ x : Fin n, score k x = 0 := by
    have := OMA.R_mo_379086_R1.face_gain n k hkn.le
    have := (div_eq_zero_iff.mp hd).resolve_right (by positivity)
    unfold score
    linarith
  have habs (x : Fin n) : |score k x| = (x.val+1 : ℕ) := by
    unfold score DieStopped.gain
    split_ifs <;> simp only [abs_neg, Nat.abs_cast]
  have hbn (x : Fin n) : |score k x| ≤ n := by
    rw [habs]
    exact Nat.cast_le.2 x.isLt
  have hX (i : ℕ) : StronglyMeasurable fun ω : ℕ → Fin n => score k (ω i) :=
    (by fun_prop : Measurable fun ω : ℕ → Fin n => score k (ω i)).stronglyMeasurable
  have hstep (N : ℕ) (ω : ℕ → Fin n) :
      partialSum (score k) (N+1) ω - partialSum (score k) N ω = score k (ω N) := by
    simp [partialSum, Fin.sum_univ_castSucc]
  have hM : Martingale (fun N => partialSum (score k) (N+1)) (Filtration.natural _ hX) (law n) := by
    refine martingale_of_condExp_sub_eq_zero_nat
      (fun N => Finset.stronglyMeasurable_fun_sum _ fun i _ =>
        (Filtration.stronglyAdapted_natural hX i).mono ((Filtration.natural _ hX).mono i.is_le))
      (fun N => integrable_finsetSum _ fun i _ =>
        .of_bound (hX i).aestronglyMeasurable n (ae_of_all _ fun ω => hbn _))
      fun N => ?_
    simp only [Pi.sub_def, hstep]
    refine ((ProbabilityTheory.iIndepFun_infinitePi (P := fun _ => atom n) (X := fun _ => score k)
      fun _ => measurable_of_finite _).condExp_natural_ae_eq_of_lt hX N.lt_succ_self).trans
      (ae_of_all _ fun _ => ?_)
    have : ∫ x, score k x ∂atom n = 0 := by simp [atom, integral_smul_measure, h0]
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ => atom n) (N+1),
      integral_map (measurable_pi_apply _).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable] at this
    exact this
  have hbdd : ∀ᵐ ω ∂law n, ∀ i,
      |partialSum (score k) (i+1+1) ω - partialSum (score k) (i+1) ω| ≤ (n : NNReal) :=
    ae_of_all _ fun ω i => by
      rw [hstep]
      exact hbn _
  filter_upwards [hM.submartingale.bddAbove_iff_exists_tendsto hbdd,
    hM.bddAbove_range_iff_bddBelow_range hbdd] with ω h1 h2
  have hA : ¬BddAbove (Set.range fun N => partialSum (score k) (N+1) ω) := fun hb => by
    obtain ⟨c, hc⟩ := h1.1 hb
    have := ((hc.comp (tendsto_add_atTop_nat 1)).sub hc).abs
    simp only [Function.comp_def, hstep, sub_self, abs_zero] at this
    linarith [ge_of_tendsto' this fun N => show 1 ≤ |score k (ω (N+1))| by simp [habs]]
  have hB := mt h2.2 hA
  refine ⟨?_, ?_⟩
  · rw [← limsup_nat_add _ 1]
    by_contra h
    obtain ⟨y, hy, -⟩ := EReal.lt_iff_exists_real_btwn.1 (Ne.lt_top h)
    exact hA (IsBoundedUnder.bddAbove_range ⟨y, eventually_map.2 <|
      (eventually_lt_of_limsup_lt hy).mono fun N hN => (EReal.coe_lt_coe_iff.1 hN).le⟩)
  · rw [← liminf_nat_add _ 1]
    by_contra h
    obtain ⟨y, -, hy⟩ := EReal.lt_iff_exists_real_btwn.1 (Ne.bot_lt h)
    exact hB (IsBoundedUnder.bddBelow_range ⟨y, eventually_map.2 <|
      (eventually_lt_of_lt_liminf hy).mono fun N hN => (EReal.coe_lt_coe_iff.1 hN).le⟩)
