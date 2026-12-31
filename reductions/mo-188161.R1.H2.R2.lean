import OMAReductions.R_mo_188161_R1

-- Reduction mo-188161.R1.H2.R2 of step mo-188161.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_188161_R1_H2_R2

open MeasureTheory Metric
open scoped ENNReal

/-- Mean overlap at a fixed radius. The sharp Young inequality with
reciprocal exponents 9/10, 9/10, 1/5 on the three ball indicators gives
the smaller base 4 sqrt(5)/9 after Haar scaling. See Beckner,
https://doi.org/10.1073/pnas.72.2.638. -/
def H1 : Prop :=
  ∀ (m : ℕ) (S : Submodule ℝ (Fin m → ℝ)) [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [μ.IsAddHaarMeasure],
    (μ.prod μ).real {p : S × S | p.1 ∈ ball 0 3 ∧ p.2 ∈ ball 0 3 ∧ dist p.1 p.2 < 4} ≤
      (199 / 200 : ℝ) ^ Module.finrank ℝ S * (μ.real (ball 0 3)) ^ 2

/-- Strict descent at a fixed scale. The input already has distances
in [k,k+2]. Every large subset has many short and many long pairs.
Diagonals are counted in both tails and cancel in the comparison.
The case of a point in every middle annulus is handled by lower_cost.

One possible approach is to keep the inequalities on all pairs outside
a chosen block of vertices fixed. For the incident pairs, a lower bound
is witnessed by a signed coordinate, and all upper bounds are linear.
Seek a new choice of witnesses on the block allowing one fewer long pair. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ D : ℝ, 0 < D ∧
    ∀ (m n : ℕ) (S : Submodule ℝ (Fin m → ℝ)), 2 ≤ n →
      D * Real.log n ≤ (Module.finrank ℝ S : ℝ) →
      (¬ ∃ (l : ℕ) (V : Submodule ℝ (Fin l → ℝ)) (T : V →ₗ[ℝ] S),
        3 * Module.finrank ℝ ((Fin l → ℝ) ⧸ V) ≤ l ∧
        Module.finrank ℝ S ≤ 2 * Module.finrank ℝ V ∧ ∀ v, ‖T v‖ = ‖v‖) →
      ∀ x : Fin (n ^ 6) → S,
      (∀ i j, i ≠ j → (k : ℝ) ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ (k : ℝ) + 2) →
      (∀ s : Finset (Fin (n ^ 6)), n ^ 5 ≤ s.card →
        s.card ^ 2 ≤ 4 * n *
          (∑ i ∈ s, (s.filter fun j => ((k : ℝ) + 3) * ‖x i - x j‖ < ((k : ℝ) + 1) * ((k : ℝ) + 2)).card) ∧
        s.card ^ 2 ≤ 4 * n *
          (∑ i ∈ s, (s.filter fun j => i = j ∨ ((k : ℝ) + 3) * (k : ℝ) < ((k : ℝ) + 1) * ‖x i - x j‖).card)) →
      (¬ ∃ z : S, ∀ i, (k : ℝ) ≤ ‖z - x i‖ ∧
        ((k : ℝ) + 1) * ‖z - x i‖ ≤ ((k : ℝ) + 3) * (k : ℝ)) →
      ∃ y : Fin (n ^ 6) → S,
        (∀ i j, i ≠ j → (k : ℝ) ≤ ‖y i - y j‖ ∧ ‖y i - y j‖ ≤ (k : ℝ) + 2) ∧
        (∑ i, (Finset.univ.filter fun j =>
          i = j ∨ ((k : ℝ) + 3) * (k : ℝ) < ((k : ℝ) + 1) * ‖y i - y j‖).card) <
        (∑ i, (Finset.univ.filter fun j =>
          i = j ∨ ((k : ℝ) + 3) * (k : ℝ) < ((k : ℝ) + 1) * ‖x i - x j‖).card)

theorem round_letter {q : ℕ} (hq : 3 ≤ q) (z : ℝ) (hz : -1 ≤ z) (hu : z ≤ (q : ℝ) + 1) :
    ∃ v : Fin (q + 1), |z - ((v : ℕ) : ℝ)| ≤ 1 ∧
      (z ≤ 1 → (v : ℕ) = 0) ∧ ((q : ℝ) - 1 ≤ z → (v : ℕ) = q) := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  by_cases hlo : z ≤ 1
  · refine ⟨⟨0, Nat.zero_lt_succ q⟩, ?_, fun _ => rfl, fun h => ?_⟩
    · simpa using (abs_le.mpr ⟨hz, hlo⟩ : |z| ≤ 1)
    · exfalso
      linarith
  by_cases hhi : (q : ℝ) - 1 ≤ z
  · exact ⟨⟨q, Nat.lt_succ_self _⟩, show |z - (q : ℝ)| ≤ 1 from abs_le.mpr ⟨by linarith, by linarith⟩,
      fun h => (hlo h).elim, fun _ => rfl⟩
  refine ⟨⟨⌊z⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by linarith : z ≤ (q : ℝ)))⟩,
    ?_, fun h => (hlo h).elim, fun h => (hhi h).elim⟩
  change |z - (⌊z⌋₊ : ℝ)| ≤ 1
  exact abs_le.mpr ⟨by linarith [Nat.floor_le (by linarith : 0 ≤ z)], by linarith [Nat.lt_floor_add_one z]⟩

/-- Shift each coordinate to have minimum -1. A gap of at least q
forces one value at most 1 and the other at least q-1. -/
theorem grid_of_pack {m n q : ℕ} (S : Submodule ℝ (Fin m → ℝ))
    (hq : 3 ≤ q) (hn : 0 < n) (x : Fin n → S)
    (hsep : ∀ i j, i ≠ j → (q : ℝ) ≤ ‖x i - x j‖)
    (hd : ∀ i j, ‖x i - x j‖ ≤ (q : ℝ) + 2) :
    ∃ (w : Fin n → Fin m → Fin (q + 1)) (a : Fin m → ℝ),
    (∀ i, ∃ y : S, ‖(y : Fin m → ℝ) + a - (fun j => ((w i j : ℕ) : ℝ))‖ ≤ 1) ∧
    ∀ i j, i ≠ j → ∃ t, ((w i t : ℕ) = 0 ∧ (w j t : ℕ) = q) ∨
      ((w j t : ℕ) = 0 ∧ (w i t : ℕ) = q) := by
  classical
  let z (i : Fin n) := (x i : Fin m → ℝ)
  have minpoint (t : Fin m) : ∃ k : Fin n, ∀ i, z k t ≤ z i t := by
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun i => z i t)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact ⟨k, fun i => hk i (Finset.mem_univ _)⟩
  choose k hk using minpoint
  let a (t : Fin m) := -z (k t) t - 1
  have hlo (i t) : -1 ≤ z i t + a t := by
    dsimp [a]
    linarith [hk t i]
  have hhi (i t) : z i t + a t ≤ (q : ℝ) + 1 := by
    have h : |z i t - z (k t) t| ≤ (q : ℝ) + 2 :=
      (norm_le_pi_norm (z i - z (k t)) t).trans (hd i (k t))
    dsimp [a]
    linarith [(abs_le.mp h).2]
  choose w hw hw0 hwq using fun i t => round_letter hq _ (hlo i t) (hhi i t)
  refine ⟨w, a, fun i => ⟨x i, (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hw i)⟩, ?_⟩
  intro i j hij
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have h : ¬ ‖z i - z j‖ < (q : ℝ) := not_lt.mpr (hsep i j hij)
  rw [pi_norm_lt_iff (by linarith : 0 < (q : ℝ)), not_forall] at h
  obtain ⟨t, ht⟩ := h
  change ¬ |z i t - z j t| < (q : ℝ) at ht
  rw [abs_lt, not_and_or] at ht
  refine ⟨t, ?_⟩
  rcases ht with ht | ht
  · exact Or.inl ⟨hw0 i t (by linarith [hhi j t]), hwq j t (by linarith [hlo i t])⟩
  · exact Or.inr ⟨hw0 j t (by linarith [hhi i t]), hwq i t (by linarith [hlo j t])⟩

/-- At q = 2 the two endpoints share the same unit box center. -/
theorem binary_grid {m n : ℕ} (S : Submodule ℝ (Fin m → ℝ))
    (hn : 0 < n) (hd : (Real.log 2)⁻¹ * Real.log n ≤ (Module.finrank ℝ S : ℝ)) :
    ∃ (w : Fin n → Fin m → Fin (2 + 1)) (a : Fin m → ℝ),
    (∀ i, ∃ y : S, ‖(y : Fin m → ℝ) + a - (fun j => ((w i j : ℕ) : ℝ))‖ ≤ 1) ∧
    ∀ i j, i ≠ j → ∃ t, ((w i t : ℕ) = 0 ∧ (w j t : ℕ) = 2) ∨
      ((w j t : ℕ) = 0 ∧ (w i t : ℕ) = 2) := by
  classical
  have hr : (Module.finrank ℝ S : ℝ) ≤ m := by
    exact_mod_cast (show Module.finrank ℝ S ≤ m by simpa using S.finrank_le)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : (n : ℝ) ≤ (2 : ℝ) ^ m := by
    apply (Real.log_le_log_iff (by exact_mod_cast hn) (by positivity)).mp
    rw [Real.log_pow, mul_comm]
    exact (inv_mul_le_iff₀ hl).mp (hd.trans hr)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n) (β := Fin m → Bool)
    (by simpa [Fintype.card_fun] using (show n ≤ 2 ^ m by exact_mod_cast h))
  let w (i : Fin n) (t : Fin m) : Fin (2 + 1) := if e i t then 2 else 0
  refine ⟨w, fun _ => 1, fun i => ⟨0, ?_⟩, ?_⟩
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro t
    cases he : e i t <;> norm_num [w, he, Real.norm_eq_abs]
  · intro i j hij
    obtain ⟨t, ht⟩ := Function.ne_iff.mp (e.injective.ne hij)
    refine ⟨t, ?_⟩
    cases hi : e i t <;> cases hj : e j t <;> simp_all [w]

theorem sparse_select {α : Type} (s : Finset α)
    (R : α → α → Prop) [DecidableRel R] (sym : ∀ i j, R i j → R j i)
    (k : ℕ) (hk : ∀ i ∈ s, (s.filter (R i)).card ≤ k)
    (n : ℕ) (hn : n * k < s.card) :
    ∃ f : Fin n → α, (∀ i, f i ∈ s) ∧ ∀ i j, i ≠ j → ¬ R (f i) (f j) := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨f, hf, hR⟩ := ih (by rw [Nat.succ_mul] at hn; omega)
    let bad := fun i => s.filter (R (f i))
    have hbad : (Finset.univ.biUnion bad).card < s.card := by
      refine (Finset.card_biUnion_le_card_mul _ bad k (fun i _ => hk (f i) (hf i))).trans_lt ?_
      rw [Finset.card_univ, Fintype.card_fin]
      rw [Nat.succ_mul] at hn
      omega
    obtain ⟨x, hx, hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
    have hgood (i) : ¬ R (f i) x :=
      fun h => hfree (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, h⟩⟩)
    refine ⟨Fin.cons x f, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hx
      | succ i => simpa using hf i
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
      · exact (hij rfl).elim
      · exact fun h => hgood _ (sym _ _ h)
      · exact hgood _
      · exact hR _ _ (fun h => hij (congrArg Fin.succ h))

/-- Discard vertices of high degree, then select greedily. -/
theorem select_average {α : Type} (s : Finset α)
    (R : α → α → Prop) [DecidableRel R] (sym : ∀ i j, R i j → R j i)
    (n : ℕ) (hn : 0 < n)
    (h : 4 * n * (∑ i ∈ s, (s.filter (R i)).card) < s.card ^ 2) :
    ∃ f : Fin n → α, ∀ i j, i ≠ j → ¬ R (f i) (f j) := by
  classical
  let deg (i : α) := (s.filter (R i)).card
  let k := s.card / (2*n)
  let good := s.filter fun i => deg i ≤ k
  let rest := s.filter fun i => ¬deg i ≤ k
  have hcount : good.card + rest.card = s.card := Finset.card_filter_add_card_filter_not ..
  have hrest : rest.card * (k+1) ≤ ∑ i ∈ s, deg i := by
    calc
      _ = ∑ _i ∈ rest, (k+1) := by simp
      _ ≤ ∑ i ∈ rest, deg i := Finset.sum_le_sum fun i hi =>
        Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsize : n*k < good.card := by
    have hbudget : 2*n*k ≤ s.card := Nat.mul_div_le _ _
    have hnext : s.card < 2*n*(k+1) := Nat.lt_mul_div_succ _ (by omega)
    by_contra! hsmall
    have hmore : s.card ≤ 2*rest.card := by
      rw [mul_assoc] at hbudget
      omega
    change 4*n*(∑ i ∈ s, deg i) < _ at h
    apply (not_le.mpr h)
    calc
      _ = s.card * s.card := sq _
      _ ≤ (2*rest.card) * (2*n*(k+1)) := Nat.mul_le_mul hmore hnext.le
      _ = 4*n*(rest.card*(k+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hrest
  have hdeg (i) (hi : i ∈ good) : (good.filter (R i)).card ≤ k :=
    (Finset.card_le_card (show good.filter (R i) ⊆ s.filter (R i) from fun j hj =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1,
        (Finset.mem_filter.mp hj).2⟩)).trans
      (Finset.mem_filter.mp hi).2
  obtain ⟨f, _, hf⟩ := sparse_select good R sym k hdeg n hsize
  exact ⟨f, hf⟩

/-- Outside a covered region occupying at most half the ball, find
a point whose radius-four neighborhood has small relative volume. -/
theorem find_center {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (c : ℝ) (hc : 0 < c)
    (hpair : (μ.prod μ).real {p : E × E | p.1 ∈ ball 0 3 ∧ p.2 ∈ ball 0 3 ∧
      dist p.1 p.2 < 4} < c * (μ.real (ball 0 3) / 2))
    (U : Set E) (hu : MeasurableSet U) (hsub : U ⊆ ball 0 3)
    (hvol : μ.real U ≤ μ.real (ball 0 3) / 2) :
    ∃ x ∈ ball (0 : E) 3 \ U, μ.real (ball 0 3 ∩ ball x 4) < c := by
  classical
  let B := ball (0 : E) 3
  let A := B \ U
  let P := {p : E × E | p.1 ∈ B ∧ p.2 ∈ B ∧ dist p.1 p.2 < 4}
  have hB : MeasurableSet B := measurableSet_ball
  have hA : MeasurableSet A := hB.diff hu
  have hP : MeasurableSet P := (hB.preimage measurable_fst).inter
    ((hB.preimage measurable_snd).inter (isOpen_lt (continuous_fst.dist continuous_snd)
      continuous_const).measurableSet)
  have hpfin : (μ.prod μ) P ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (show P ⊆ B ×ˢ B from fun p hp => ⟨hp.1, hp.2.1⟩))
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_ball_ne_top measure_ball_ne_top
  by_contra! he
  have hlow : ENNReal.ofReal c * μ A ≤ (μ.prod μ) P := by
    rw [Measure.prod_apply hP, ← setLIntegral_const, ← lintegral_indicator hA]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have sub : B ∩ ball x 4 ⊆ Prod.mk x ⁻¹' P := by
        intro y hy
        exact ⟨hx.1, hy.1, by rw [dist_comm]; exact hy.2⟩
      refine le_trans ?_ (measure_mono sub)
      exact (ENNReal.ofReal_le_of_le_toReal (he x hx))
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  have hreal := ENNReal.toReal_mono hpfin hlow
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at hreal
  have hv : μ.real B / 2 ≤ μ.real A := by
    rw [show A = B \ U from rfl, measureReal_sdiff hsub hu measure_ball_ne_top]
    change μ.real U ≤ μ.real B / 2 at hvol
    linarith
  exact (not_lt.mpr ((mul_le_mul_of_nonneg_left hv hc.le).trans hreal)) hpair

theorem ball_pack {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (c : ℝ) (hc : 0 < c)
    (hpair : (μ.prod μ).real {p : E × E | p.1 ∈ ball 0 3 ∧ p.2 ∈ ball 0 3 ∧
      dist p.1 p.2 < 4} < c * (μ.real (ball 0 3) / 2))
    (n : ℕ) (hn : (n : ℝ) * c ≤ μ.real (ball 0 3) / 2) :
    ∃ x : Fin n → E, (∀ i, x i ∈ ball 0 3 ∧ μ.real (ball 0 3 ∩ ball (x i) 4) < c) ∧
      ∀ i j, i ≠ j → 4 ≤ dist (x i) (x j) := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    have hn' : (n : ℝ) * c ≤ μ.real (ball 0 3) / 2 := by
      rw [Nat.cast_succ, add_mul, one_mul] at hn
      linarith
    obtain ⟨x, hx, hd⟩ := ih hn'
    let f (i : Fin n) := ball (0 : E) 3 ∩ ball (x i) 4
    let U := ⋃ i ∈ Finset.univ, f i
    have hU : MeasurableSet U := MeasurableSet.biUnion (Finset.countable_toSet _)
      fun i _ => measurableSet_ball.inter measurableSet_ball
    have hs : U ⊆ ball (0 : E) 3 :=
      Set.iUnion₂_subset fun _ _ => Set.inter_subset_left
    have hu : μ.real U ≤ μ.real (ball 0 3) / 2 := by
      refine (measureReal_biUnion_finset_le Finset.univ f).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => c) (fun i _ => (hx i).2.le)).trans ?_
      simpa using hn'
    obtain ⟨z, hz, hzc⟩ := find_center μ c hc hpair U hU hs hu
    have hfree (i) : 4 ≤ dist z (x i) :=
      le_of_not_gt fun h => hz.2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, hz.1, h⟩)
    refine ⟨Fin.cons z x, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using And.intro hz.1 hzc
      | succ i => simpa using hx i
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
      · exact (hij rfl).elim
      · exact hfree _
      · rw [dist_comm]; exact hfree _
      · exact hd _ _ (fun h => hij (congrArg Fin.succ h))

/-- If either tail is sparse, select n points and dilate.
The two thresholds are (k+1)(k+2)/(k+3) and k(k+3)/(k+1). -/
theorem sharpen {k n : ℕ} (hk : 4 ≤ k) (hn : 2 ≤ n)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Fin (n ^ 6) → E)
    (hx : ∀ i j, i ≠ j → (k : ℝ) ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ (k : ℝ) + 2)
    (h : ¬ (∀ s : Finset (Fin (n ^ 6)), n ^ 5 ≤ s.card →
        s.card ^ 2 ≤ 4 * n *
          (∑ i ∈ s, (s.filter fun j => ((k : ℝ) + 3) * ‖x i - x j‖ < ((k : ℝ) + 1) * ((k : ℝ) + 2)).card) ∧
        s.card ^ 2 ≤ 4 * n *
          (∑ i ∈ s, (s.filter fun j => i = j ∨ ((k : ℝ) + 3) * (k : ℝ) < ((k : ℝ) + 1) * ‖x i - x j‖).card))) :
    ∃ y : Fin n → E, ∀ i j, i ≠ j →
      (k : ℝ) + 1 ≤ ‖y i - y j‖ ∧ ‖y i - y j‖ ≤ (k : ℝ) + 3 := by
  classical
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨s, hs⟩ := not_forall.mp h
  obtain ⟨_, h⟩ := Classical.not_imp.mp hs
  simp only [not_and_or, not_le] at h
  rcases h with hlo | hhi
  · let R (i j : Fin (n ^ 6)) := ((k : ℝ) + 3) * ‖x i - x j‖ < ((k : ℝ) + 1) * ((k : ℝ) + 2)
    have sym (i j) : R i j → R j i := by unfold R; rw [norm_sub_rev]; exact id
    obtain ⟨f, hf⟩ := select_average s R sym n (by omega) hlo
    refine ⟨fun i => (((k : ℝ)+3) / (k+2)) • x (f i), ?_⟩
    intro i j hij
    have hh := hf i j hij
    unfold R at hh
    have hne : f i ≠ f j := by
      intro he
      rw [he, sub_self, norm_zero, mul_zero] at hh
      exact hh (by positivity)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_eq_mul_div]
    exact ⟨(le_div_iff₀ (by positivity)).mpr (not_lt.mp hh),
      (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left (hx _ _ hne).2 (by positivity))⟩
  · let R (i j : Fin (n ^ 6)) := i = j ∨ ((k : ℝ) + 3) * (k : ℝ) < ((k : ℝ) + 1) * ‖x i - x j‖
    have sym (i j) : R i j → R j i := by unfold R; rw [norm_sub_rev, eq_comm]; exact id
    obtain ⟨f, hf⟩ := select_average s R sym n (by omega) hhi
    refine ⟨fun i => (((k : ℝ)+1) / k) • x (f i), ?_⟩
    intro i j hij
    have hh := hf i j hij
    have hne : f i ≠ f j := fun e => hh (Or.inl e)
    have htop := not_lt.mp (not_or.mp hh).2
    have hk0 : 0 < (k : ℝ) := by linarith
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_eq_mul_div]
    exact ⟨(le_div_iff₀ hk0).mpr (mul_le_mul_of_nonneg_left (hx _ _ hne).1 (by positivity)),
      (div_le_iff₀ hk0).mpr htop⟩

/-- Replace an endpoint of a long edge by a point in all middle
annuli. No new long edge appears and the selected edge disappears. -/
theorem lower_cost {m n k : ℕ} {S : Submodule ℝ (Fin m → ℝ)}
    (hn : 2 ≤ n) (x : Fin (n ^ 6) → S)
    (hx : ∀ i j, i ≠ j → (k : ℝ) ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ (k : ℝ) + 2)
    (hm : ∀ s : Finset (Fin (n ^ 6)), n ^ 5 ≤ s.card →
        s.card ^ 2 ≤ 4 * n *
          (∑ i ∈ s, (s.filter fun j => ((k : ℝ) + 3) * ‖x i - x j‖ < ((k : ℝ) + 1) * ((k : ℝ) + 2)).card) ∧
        s.card ^ 2 ≤ 4 * n *
          (∑ i ∈ s, (s.filter fun j => i = j ∨ ((k : ℝ) + 3) * (k : ℝ) < ((k : ℝ) + 1) * ‖x i - x j‖).card))
    (hc : ∃ z : S, ∀ i, (k : ℝ) ≤ ‖z - x i‖ ∧
        ((k : ℝ) + 1) * ‖z - x i‖ ≤ ((k : ℝ) + 3) * (k : ℝ)) :
    ∃ y : Fin (n ^ 6) → S,
      (∀ i j, i ≠ j → (k : ℝ) ≤ ‖y i - y j‖ ∧ ‖y i - y j‖ ≤ (k : ℝ) + 2) ∧
      (∑ i, (Finset.univ.filter fun j =>
          i = j ∨ ((k : ℝ) + 3) * (k : ℝ) < ((k : ℝ) + 1) * ‖y i - y j‖).card) <
      (∑ i, (Finset.univ.filter fun j =>
          i = j ∨ ((k : ℝ) + 3) * (k : ℝ) < ((k : ℝ) + 1) * ‖x i - x j‖).card) := by
  classical
  obtain ⟨z, hz⟩ := hc
  have top (i) : ‖z - x i‖ ≤ (k : ℝ) + 2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k : ℝ)+1)
    nlinarith only [(hz i).2]
  let R (v : Fin (n^6) → S) (i j : Fin (n^6)) := i = j ∨
    ((k : ℝ) + 3) * (k : ℝ) < ((k : ℝ) + 1) * ‖v i - v j‖
  have edge : ∃ a b, a ≠ b ∧ R x a b := by
    by_contra! no
    have hdiag (i : Fin (n^6)) : (Finset.univ.filter (R x i)).card = 1 := by
      have he : Finset.univ.filter (R x i) = {i} := by
        ext j
        rw [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => (Classical.byContradiction fun hji => no i j (Ne.symm hji) h.2),
          fun h => ⟨Finset.mem_univ _, Or.inl h.symm⟩⟩
      rw [he, Finset.card_singleton]
    have hcount := (hm Finset.univ (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by omega) (by decide))).2
    change (Finset.univ : Finset (Fin (n^6))).card ^ 2 ≤ 4 * n * ∑ i, (Finset.univ.filter (R x i)).card at hcount
    simp only [hdiag, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
      smul_eq_mul, mul_one] at hcount
    have hlt : 4*n < n^6 := by
      rw [show (6 : ℕ) = 5 + 1 by rfl, pow_succ]
      exact Nat.mul_lt_mul_of_pos_right
        (lt_of_lt_of_le (by decide : 4 < 2^5) (Nat.pow_le_pow_left hn _)) (by omega)
    rw [sq] at hcount
    exact (not_le.mpr (Nat.mul_lt_mul_of_pos_right hlt (by positivity))) hcount
  obtain ⟨a, b, hab, he⟩ := edge
  let y (i : Fin (n ^ 6)) := if i = a then z else x i
  refine ⟨y, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i = a
    · have hj : j ≠ a := by exact fun h => hij (hi.trans h.symm)
      simpa [y, hi, hj] using And.intro (hz j).1 (top j)
    by_cases hj : j = a
    · rw [norm_sub_rev]
      simpa [y, hi, hj] using And.intro (hz i).1 (top i)
    simpa [y, hi, hj] using hx i j hij
  · have sub (i) : Finset.univ.filter (R y i) ⊆ Finset.univ.filter (R x i) := by
      intro j hjmem
      obtain ⟨hj, h⟩ := Finset.mem_filter.mp hjmem
      refine Finset.mem_filter.mpr ⟨hj, ?_⟩
      unfold R at h ⊢
      rcases h with hij | h
      · exact Or.inl hij
      by_cases hi : i = a
      · by_cases hj : j = a
        · exact Or.inl (hi.trans hj.symm)
        simp only [y, if_pos hi, if_neg hj] at h
        exact (not_lt.mpr (hz j).2 h).elim
      by_cases hj : j = a
      · simp only [y, if_neg hi, if_pos hj, norm_sub_rev (x i) z] at h
        exact (not_lt.mpr (hz i).2 h).elim
      exact Or.inr (by simpa [y, hi, hj] using h)
    refine Finset.sum_lt_sum (fun i _ => Finset.card_le_card (sub i)) ⟨a, Finset.mem_univ _, ?_⟩
    apply Finset.card_lt_card
    refine ⟨sub a, fun rev => ?_⟩
    have h := (Finset.mem_filter.mp (rev (Finset.mem_filter.mpr ⟨Finset.mem_univ b, he⟩))).2
    have ht := h.resolve_left hab
    simp only [y, if_pos rfl, if_neg hab.symm] at ht
    exact not_lt.mpr (hz b).2 ht

/-- Minimize the integer count of long ordered pairs on configurations
of size n^6. Descent forces a large subset with a sparse tail. -/
theorem one_step (h : H2) {k : ℕ} (hk : 4 ≤ k)
    {C : ℝ}
    (prev : ∀ (m n : ℕ) (S : Submodule ℝ (Fin m → ℝ)), 2 ≤ n →
      C * Real.log n ≤ (Module.finrank ℝ S : ℝ) →
      (¬ ∃ (l : ℕ) (V : Submodule ℝ (Fin l → ℝ)) (T : V →ₗ[ℝ] S),
        3 * Module.finrank ℝ ((Fin l → ℝ) ⧸ V) ≤ l ∧
        Module.finrank ℝ S ≤ 2 * Module.finrank ℝ V ∧ ∀ v, ‖T v‖ = ‖v‖) →
      ∃ x : Fin n → S, ∀ i j, i ≠ j → (k : ℝ) ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ (k : ℝ) + 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ (m n : ℕ) (S : Submodule ℝ (Fin m → ℝ)), 2 ≤ n →
      B * Real.log n ≤ (Module.finrank ℝ S : ℝ) →
      (¬ ∃ (l : ℕ) (V : Submodule ℝ (Fin l → ℝ)) (T : V →ₗ[ℝ] S),
        3 * Module.finrank ℝ ((Fin l → ℝ) ⧸ V) ≤ l ∧
        Module.finrank ℝ S ≤ 2 * Module.finrank ℝ V ∧ ∀ v, ‖T v‖ = ‖v‖) →
      ∃ y : Fin n → S, ∀ i j, i ≠ j →
        ((k+1 : ℕ) : ℝ) ≤ ‖y i - y j‖ ∧ ‖y i - y j‖ ≤ ((k+1 : ℕ) : ℝ) + 2 := by
  classical
  obtain ⟨D, hD, descend⟩ := h k hk
  refine ⟨max D (6*C), lt_of_lt_of_le hD (le_max_left _ _), ?_⟩
  intro m n S hn hd hno
  have hn' : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hbig : C * Real.log (↑(n^6) : ℝ) ≤ (Module.finrank ℝ S : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
    linarith [mul_le_mul_of_nonneg_right (le_max_right D (6*C)) hn']
  have hn6 : 2 ≤ n^6 := le_trans (by decide : 2 ≤ (2 : ℕ)^6) (Nat.pow_le_pow_left hn _)
  obtain ⟨z, hz⟩ := prev m _ S hn6 hbig hno
  let P (x : Fin (n^6) → S) := ∀ i j, i ≠ j → (k : ℝ) ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ (k : ℝ) + 2
  let cost (x : Fin (n^6) → S) :=
    (∑ i, (Finset.univ.filter fun j =>
          i = j ∨ ((k : ℝ) + 3) * (k : ℝ) < ((k : ℝ) + 1) * ‖x i - x j‖).card)
  have hex : ∃ a : ℕ, ∃ x : Fin (n^6) → S, P x ∧ cost x = a := ⟨_, z, hz, rfl⟩
  obtain ⟨x, hx, hmin⟩ := Nat.find_spec hex
  have hsmall : ¬ (∀ s : Finset (Fin (n ^ 6)), n ^ 5 ≤ s.card →
        s.card ^ 2 ≤ 4 * n *
          (∑ i ∈ s, (s.filter fun j => ((k : ℝ) + 3) * ‖x i - x j‖ < ((k : ℝ) + 1) * ((k : ℝ) + 2)).card) ∧
        s.card ^ 2 ≤ 4 * n *
          (∑ i ∈ s, (s.filter fun j => i = j ∨ ((k : ℝ) + 3) * (k : ℝ) < ((k : ℝ) + 1) * ‖x i - x j‖).card)) := by
    intro hm
    have hD' := (mul_le_mul_of_nonneg_right (le_max_left D (6*C)) hn').trans hd
    have better : ∃ y : Fin (n^6) → S, P y ∧ cost y < cost x := by
      by_cases hc : ∃ z : S, ∀ i, (k : ℝ) ≤ ‖z - x i‖ ∧
        ((k : ℝ) + 1) * ‖z - x i‖ ≤ ((k : ℝ) + 3) * (k : ℝ)
      · exact lower_cost hn x hx hm hc
      exact descend m n S hn hD' hno x hx hm hc
    obtain ⟨y, hy, hlt⟩ := better
    have hle : Nat.find hex ≤ cost y := Nat.find_min' hex ⟨y, hy, rfl⟩
    rw [← hmin] at hle
    exact not_lt_of_ge hle hlt
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ℝ)+2 = 3 by norm_num] using
    sharpen hk hn x hx hsmall

theorem small_overlap {n d : ℕ} (hn : 2 ≤ n)
    (hd : (4 / Real.log (200/199)) * Real.log n ≤ (d : ℝ)) :
    (199/200 : ℝ)^d < 1 / (4 * (n : ℝ)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr : 0 < Real.log (200/199) := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, div_le_iff₀ hr] at hd
  have hlog : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn'
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, show (199/200 : ℝ) = (200/199 : ℝ)⁻¹ by norm_num,
    Real.log_inv, one_div, Real.log_inv,
    Real.log_mul (by norm_num) hn0.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
  linarith

/-- Begin at [4,6] by averaging and increase k one unit at a time. -/
theorem pack_all (h : H1) (h' : H2) (q : ℕ) (hq : 4 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (S : Submodule ℝ (Fin m → ℝ)), 2 ≤ n →
      C * Real.log n ≤ (Module.finrank ℝ S : ℝ) →
      (¬ ∃ (l : ℕ) (V : Submodule ℝ (Fin l → ℝ)) (T : V →ₗ[ℝ] S),
        3 * Module.finrank ℝ ((Fin l → ℝ) ⧸ V) ≤ l ∧
        Module.finrank ℝ S ≤ 2 * Module.finrank ℝ V ∧ ∀ v, ‖T v‖ = ‖v‖) →
      ∃ x : Fin n → S, ∀ i j, i ≠ j → (q : ℝ) ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ (q : ℝ) + 2 := by
  induction q, hq using Nat.le_induction with
  | base =>
    have hr : 0 < Real.log (200/199) := Real.log_pos (by norm_num)
    refine ⟨4 / Real.log (200/199), by positivity, ?_⟩
    intro m n S hn hd _
    let : MeasurableSpace S := borel S
    let : BorelSpace S := ⟨rfl⟩
    let μ : Measure S := Measure.addHaar
    let v := μ.real (ball (0 : S) 3)
    have hv : 0 < v :=
      ENNReal.toReal_pos (measure_ball_pos μ _ (by norm_num : (0 : ℝ) < 3)).ne' measure_ball_ne_top
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    let c := v / (2 * (n : ℝ))
    have hpair : (μ.prod μ).real {p : S × S | p.1 ∈ ball 0 3 ∧ p.2 ∈ ball 0 3 ∧
        dist p.1 p.2 < 4} < c * (v / 2) := by
      refine (h m S μ).trans_lt ?_
      refine (mul_lt_mul_of_pos_right (small_overlap hn hd) (pow_pos hv 2)).trans_eq ?_
      dsimp only [c]
      field_simp
      ring
    have hc : (n : ℝ) * c ≤ v / 2 := by
      dsimp only [c]
      exact le_of_eq (by field_simp)
    obtain ⟨x, hx, hs⟩ := ball_pack μ c (by unfold c; positivity) hpair n hc
    refine ⟨x, ?_⟩
    intro i j hij
    have hi : ‖x i‖ < 3 := by simpa using (hx i).1
    have hj : ‖x j‖ < 3 := by simpa using (hx j).1
    have hl := hs i j hij
    rw [dist_eq_norm] at hl
    norm_num
    exact ⟨hl, (norm_sub_le (x i) (x j)).trans (by linarith only [hi, hj])⟩
  | succ k hk ih =>
    obtain ⟨C, _, prev⟩ := ih
    exact one_step h' hk prev

theorem main : H1 → H2 → OMA.R_mo_188161_R1.H2 := by
  intro h h' q hq
  by_cases he : q = 2
  · subst q
    refine ⟨(Real.log 2)⁻¹, inv_pos.mpr (Real.log_pos (by norm_num)), ?_⟩
    intro m n S hn _ hd
    exact binary_grid S (by omega) hd
  have hq3 : 3 ≤ q := by omega
  obtain ⟨C, hC, build⟩ := pack_all h h' (max 4 q) (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro m n S hn hno hd
  have hex : (¬ ∃ (l : ℕ) (V : Submodule ℝ (Fin l → ℝ)) (T : V →ₗ[ℝ] S),
        3 * Module.finrank ℝ ((Fin l → ℝ) ⧸ V) ≤ l ∧
        Module.finrank ℝ S ≤ 2 * Module.finrank ℝ V ∧ ∀ v, ‖T v‖ = ‖v‖) := by
    rintro ⟨l, V, T, hl, hv, hT⟩
    refine hno ⟨l, V, T, hl, hv, fun v => ?_⟩
    rw [hT, add_mul, one_mul]
    exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
  obtain ⟨x, hx⟩ := build m n S hn hd hex
  have hn0 : 0 < n := by omega
  by_cases h4 : 4 ≤ q
  · rw [max_eq_right h4] at hx
    refine grid_of_pack S hq3 hn0 x (fun i j hij => (hx _ _ hij).1) ?_
    intro i j
    by_cases hij : i = j
    · rw [hij, sub_self, norm_zero]
      positivity
    exact (hx _ _ hij).2
  have h3 : q = 3 := by omega
  subst q
  have scaled (i j : Fin n) :
      ‖(5 / 6 : ℝ) • x i - (5 / 6 : ℝ) • x j‖ = 5 / 6 * ‖x i - x j‖ := by
    rw [← smul_sub (5 / 6 : ℝ) (x i) (x j), norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 5/6)]
  have hs (i j) (hij : i ≠ j) : 4 ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 6 := by
    simpa [show max 4 (3 : ℕ) = 4 by decide, show (4 : ℝ) + 2 = 6 by norm_num] using hx i j hij
  refine grid_of_pack S hq3 hn0 (fun i => (5 / 6 : ℝ) • x i) ?_ ?_
  · intro i j hij
    refine le_trans ?_ (scaled i j).ge
    norm_num only [Nat.cast_ofNat]
    linarith only [(hs i j hij).1]
  · intro i j
    refine le_trans (scaled i j).le ?_
    norm_num only [Nat.cast_ofNat]
    by_cases hij : i = j
    · rw [hij, sub_self, norm_zero, mul_zero]; norm_num
    linarith only [(hs i j hij).2]

end OMA.R_mo_188161_R1_H2_R2
