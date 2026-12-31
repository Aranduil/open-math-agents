import OMAReductions.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-
Erdős 208 (i) — Apache-2.0. Ported and reorganized for Lean 4.33.1.
Short-interval argument adapted from Max Guillabert, max-otc/crx-erdos-208,
Solution.lean, following Granville. The statement and the squarefree sequence
are imported from Formal Conjectures (Copyright 2025 The Formal Conjectures Authors).
Joint radical bound and its dependencies from OpenAI, openai/math, lean/OAI
@ 0a7d702ba75db81ba09de7600adeefcd637588c1, via the rational specialization
used in Peilin Liu's jsp-000737-lean @ 103c3009c4563e483cc3c9ae883917f01f048851
and the shared Erdos873 Lean 4.33.1 port. Arithmetic and tensor lemmas from
lefttosolve2/open-math-agents ABC.abc.variants.quality.R3 @ cdebf15c1181655de010ca6aef6ea326b82de276
(based on openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2).
See the repository LICENSE. Original modules are indicated in the text.
-/

-- JSP737.Basic
section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (step)
open NumberField Real
open scoped Classical
namespace Gap208
lemma unit_of_dvd (w : FinPlace ℚ) {M a : ℕ} (hw : w.abv (M : ℚ) = 1)
    (ha : a ∣ M) : w.abv (a : ℚ) = 1 := by
  have h (j : ℕ) : w.abv (j : ℚ) = 1 ↔ ¬ w.resPrime.val ∣ j := by
    simpa [w.natCast_mem]
      using w.abv_eq_one_iff (j : 𝓞 ℚ)
  exact (h a).mpr fun hd => (h M).mp hw (hd.trans ha)
lemma step_bound (w : FinPlace ℚ) {M : ℕ} (hM : 0 < M) (hw : w.abv (M : ℚ) ≠ 1) :
    step (Place.fin w) ≤ -log (w.abv (M : ℚ)) := by
  have hmem : (M : 𝓞 ℚ) ∈ w.asIdeal := by
    by_contra hn
    exact hw (by simpa using (w.abv_eq_one_iff _).mpr hn)
  have hle : w.abv (M : ℚ) ≤ w.step⁻¹ := by
    simpa using (w.mem_pow_iff (M : 𝓞 ℚ) 1).mp (by simpa using hmem)
  have hp : 0 < w.abv (M : ℚ) := w.abv.pos (by positivity)
  have h := log_le_log hp hle
  rw [Real.log_inv, FinPlace.step, Real.log_rpow (by exact_mod_cast w.resPrime.property.pos)] at h
  simp only [step, div_eq_mul_inv]
  linarith
lemma radical_le {ι : Type} [Finite ι] (z : ι → ℚ) (h₀ : ∀ i, z i ≠ 0)
    (h₁ : ∀ i, z i ≠ 1) {M : ℕ} (hM : 0 < M)
    (hgood : ∀ w : FinPlace ℚ, w.abv (M : ℚ) = 1 →
      ∀ i, w.abv (z i) = 1 ∧ w.abv (1 - z i) = 1) :
    Gauge.mean (jointRad z) ≤ log M := by
  have hr := (Gauge.hasMean_arch (P := Place ℚ) (log M)).sub
    (Gauge.hasMean_log (M : ℚ))
  rw [sub_zero] at hr
  refine (light_jointRad h₀ h₁).hasMean.le hr ?_
  intro v
  cases v with
  | inf w =>
    have hw : w.val (M : ℚ) = M := w.map_natCast M
    unfold jointRad
    split <;> simp [Gauge.arch, step, hw]
  | fin w =>
    simp only [Gauge.arch, Gauge.isArch_place, Place.not_isInf_fin, ite_false,
      Gauge.abv_place, Place.abv_fin, zero_sub]
    by_cases hw : w.abv (M : ℚ) = 1
    · simp [jointRad, hw, hgood w hw]
    · unfold jointRad
      split
      · exact neg_nonneg.mpr (Real.log_nonpos (w.abv.nonneg _)
          (by simpa using w.abv_le_one (M : 𝓞 ℚ)))
      · exact step_bound w hM hw
end Gap208
end

namespace Gap208
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Filter
noncomputable section

private lemma height_lower {u t : ℕ} (hu : 0 < u) (ht : 0 < t) :
    Real.log u - Real.log t ≤ height (-(u : ℚ) / t) := by
  letI : NeZero u := ⟨hu.ne'⟩
  letI : NeZero t := ⟨ht.ne'⟩
  have ha := Height.logHeight₁_mul_le (-(u : ℚ) / t) (t : ℚ)
  rw [div_mul_cancel₀ _ (by positivity), Height.logHeight₁_neg, Rat.logHeight₁_natCast,
    Rat.logHeight₁_natCast] at ha
  rw [height_eq, Module.finrank_self, Nat.cast_one, div_one]
  exact sub_le_iff_le_add.mpr ha

private lemma cost {k u : ℕ} (hu : 0 < u) {t m : Fin k → ℕ}
    (ht : ∀ i, 0 < t i) (hm : ∀ i, 0 < m i)
    (hd : ∀ i, u + t i ∣ m i ^ 2) :
    Gauge.mean (jointRad (fun i => -(u : ℚ) / t i)) ≤
      Real.log u + ∑ i, (Real.log (t i) + Real.log (m i)) := by
  let f (i : Fin k) := t i * m i
  let r := u * ∏ i, f i
  have hf (i) : 0 < f i := Nat.mul_pos (ht i) (hm i)
  have hr : 0 < r := Nat.mul_pos hu (Finset.prod_pos fun i _ => hf i)
  have hx (i) : 0 < (t i : ℚ) := Nat.cast_pos.mpr (ht i)
  have hz (i) : -(u : ℚ) / t i < 0 := div_neg_of_neg_of_pos (by simp [hu]) (hx i)
  have he : Real.log r = Real.log u + ∑ i, (Real.log (t i) + Real.log (m i)) := by
    have hf' (i) : (f i : ℝ) ≠ 0 := by exact_mod_cast (hf i).ne'
    unfold r
    rw [ Nat.cast_mul, Nat.cast_prod,
      Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (fun i _ => hf' i)),
      Real.log_prod (fun i _ => hf' i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (ht i).ne') (by exact_mod_cast (hm i).ne')]
  rw [← he]
  apply radical_le (fun i => -(u : ℚ) / t i) (fun i => (hz i).ne) (fun i => ((hz i).trans zero_lt_one).ne) hr
  intro v hv i
  have hfi : f i ∣ r := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f (Finset.mem_univ i)) _
  have htu := unit_of_dvd v hv (dvd_mul_right u (∏ i, f i))
  have htt := unit_of_dvd v hv ((dvd_mul_right (t i) (m i)).trans hfi)
  have htm := unit_of_dvd v hv ((dvd_mul_left (m i) (t i)).trans hfi)
  have hva : v.abv ((u + t i : ℕ) : ℚ) = 1 :=
    unit_of_dvd v (a := u + t i) (M := m i ^ 2) (by rw [Nat.cast_pow, map_pow, htm, one_pow]) (hd i)
  constructor
  · rw [map_div₀, map_neg_eq_map, htu, htt, div_one]
  · have hdiv : 1 - -(u : ℚ) / t i = ((u + t i : ℕ) : ℚ) / t i := by
      rw [Nat.cast_add]
      field_simp [(hx i).ne']
      ring
    rw [hdiv, map_div₀, hva, htt, div_one]

/-- For every positive exponent there is a bound independent of the fixed width. -/
theorem sparse_large_squares (grid : Grid) (compressed : Compression)
    (jointRadicalBound : JointRadicalBound) (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ W : ℕ, ∀ᶠ u : ℕ in atTop, ∀ T : Finset ℕ,
      (∀ t ∈ T, 0 < t ∧ t ≤ W ∧ ∃ p : ℕ, (u : ℝ)^δ ≤ p ∧ p^2 ∣ u+t) →
      T.card ≤ D := by
  let η := min (δ/2) (1/2)
  have hη : 0 < η := by unfold η; positivity
  have he : 0 < δ - η := by have := min_le_left (δ/2) (1/2); unfold η; linarith
  have hη' : 0 ≤ 1-η := by have := min_le_right (δ/2) (1/2); unfold η; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (δ-η))
  have hpos : 0 < (k : ℝ) * (δ-η) - 1 := sub_pos.mpr ((div_lt_iff₀ he).mp hk)
  obtain ⟨P, hp, C, hC⟩ := jointRadicalBound (Fin k) η hη
  refine ⟨P.totalDegree, fun W => ?_⟩
  let B := (1-η)*k*Real.log W + k*(Real.log W + Real.log 2) + C
  have htend : Tendsto (fun u : ℕ => Real.log u) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop W, htend.eventually
    (eventually_gt_atTop (B / ((k : ℝ)*(δ-η)-1)))] with u huW hbig
  have hu : 0 < u := (Nat.zero_le W).trans_lt huW
  intro T hT
  by_contra! hcard
  obtain ⟨t, hmt, htP⟩ := grid hu hp hcard
  have ht (i) := (hT (t i) (hmt i)).1
  have hw (i) := (hT (t i) (hmt i)).2.1
  have hlog (i) := Real.log_le_log (Nat.cast_pos.mpr (ht i)) (Nat.cast_le.mpr (hw i))
  have hsq (i) : ∃ m : ℕ, 0 < m ∧ u+t i ∣ m^2 ∧
      Real.log m ≤ Real.log 2 + (1-δ) * Real.log u := by
    obtain ⟨p, hpd, hdiv⟩ := (hT _ (hmt i)).2.2
    exact compressed hu ((hw i).trans huW.le) hpd hdiv
  choose m hm hd hsmall using hsq
  let z (i : Fin k) := -(u : ℚ) / t i
  have hneg (i) : z i < 0 :=
    div_neg_of_neg_of_pos (by simp [hu]) (Nat.cast_pos.mpr (ht i))
  have hj := hC z htP (fun i => (hneg i).ne) (fun i => ((hneg i).trans zero_lt_one).ne)
  have hh (i) : Real.log u - Real.log W ≤ height (z i) := by
    exact (sub_le_sub_left (hlog i) _).trans (height_lower hu (ht i))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  have hupp := Finset.sum_le_sum (s := Finset.univ) (fun i _ => add_le_add (hlog i) (hsmall i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum hupp
  have hmj := Gap208.cost hu ht hm hd
  have hlow := (mul_le_mul_of_nonneg_left hsum hη').trans hj
  have hhigh := hmj.trans (add_le_add_right hupp _)
  have hfinal := (div_lt_iff₀ hpos).mp hbig
  unfold B at hfinal
  change Gauge.mean (jointRad z) ≤ _ at hhigh
  linarith only [hlow, hhigh, hfinal]

end
end Gap208

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  Gap208.sparse_large_squares
