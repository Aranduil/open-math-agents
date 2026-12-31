import OMAStatements.S_mo_216211_c2

namespace OMA.P_mo_216211_c2

open MeasureTheory Set Filter
open scoped BigOperators Topology

private def boxSimplex {n : ℕ} (S : ℝ) (c : Fin (n + 1) → ℝ) : Set (Fin n → ℝ) :=
  {y | (∀ i : Fin n, 0 ≤ y i ∧ y i ≤ c i.castSucc) ∧
       0 ≤ S - ∑ i, y i ∧ S - ∑ i, y i ≤ c (Fin.last n)}

private noncomputable def ieVol {n : ℕ} (S : ℝ) (c : Fin (n + 1) → ℝ) : ℝ :=
  (1 / (n.factorial : ℝ)) *
    ∑ I : Finset (Fin (n + 1)),
      (-1 : ℝ) ^ I.card * (max 0 (S - ∑ i ∈ I, c i)) ^ n

private lemma measurableSet_boxSimplex {n : ℕ} (S : ℝ) (c : Fin (n + 1) → ℝ) :
    MeasurableSet (boxSimplex S c) := by
  have h1 : MeasurableSet {y : Fin n → ℝ | ∀ i : Fin n, 0 ≤ y i ∧ y i ≤ c i.castSucc} := by
    have : {y : Fin n → ℝ | ∀ i : Fin n, 0 ≤ y i ∧ y i ≤ c i.castSucc} =
        ⋂ i : Fin n, (fun y : Fin n → ℝ => y i) ⁻¹' Set.Icc 0 (c i.castSucc) := by
      ext y; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (measurable_pi_apply i)
  have hsum : Measurable (fun y : Fin n → ℝ => S - ∑ i : Fin n, y i) :=
    measurable_const.sub (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  have h2 : MeasurableSet {y : Fin n → ℝ | 0 ≤ S - ∑ i : Fin n, y i ∧ S - ∑ i : Fin n, y i ≤ c (Fin.last n)} :=
    measurableSet_Icc.preimage hsum
  exact h1.inter h2

private lemma hasDerivAt_max_zero_pow (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t) ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * (max 0 x) ^ n) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ => (max 0 t) ^ (n + 1)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_lt_nhds hx] with t ht
      rw [max_eq_left ht.le, zero_pow (Nat.succ_ne_zero n)]
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
    have h := h0.congr_of_eventuallyEq hev
    rwa [max_eq_left hx.le, zero_pow (by omega : n ≠ 0), mul_zero]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [max_self, zero_pow (by omega : n ≠ 0), mul_zero]
    refine squeeze_zero_norm' (a := fun h : ℝ => |h| ^ n) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : h ≠ 0 := hh
      simp only [zero_add, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      rw [zero_pow (Nat.succ_ne_zero n), sub_zero, abs_pow, abs_of_nonneg (le_max_left (0 : ℝ) h)]
      have hmax_le : max 0 h ≤ |h| := by
        rcases le_total 0 h with hle | hle
        · rw [max_eq_right hle, abs_of_nonneg hle]
        · rw [max_eq_left hle]; exact abs_nonneg h
      calc |h|⁻¹ * max 0 h ^ (n + 1)
          ≤ |h|⁻¹ * |h| ^ (n + 1) := by gcongr
        _ = |h| ^ n := by
            rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh0), one_mul]
    · have hcont : Continuous (fun h : ℝ => |h| ^ n) := (continuous_abs).pow n
      have ht : Tendsto (fun h : ℝ => |h| ^ n) (𝓝 0) (𝓝 (|(0 : ℝ)| ^ n)) := hcont.tendsto 0
      rw [abs_zero, zero_pow (by omega : n ≠ 0)] at ht
      exact ht.mono_left nhdsWithin_le_nhds
  · have hev : (fun t : ℝ => (max 0 t) ^ (n + 1)) =ᶠ[𝓝 x] (fun t => t ^ (n + 1)) := by
      filter_upwards [eventually_gt_nhds hx] with t ht
      rw [max_eq_right ht.le]
    have h := (hasDerivAt_pow (n + 1) x).congr_of_eventuallyEq hev
    rwa [max_eq_right hx.le]

private lemma integral_max_zero_sub_pow (n : ℕ) (hn : 1 ≤ n) (u c : ℝ) :
    ∫ t in (0 : ℝ)..c, (max 0 (u - t)) ^ n =
      ((max 0 u) ^ (n + 1) - (max 0 (u - c)) ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) c,
      HasDerivAt (fun s : ℝ => -((max 0 (u - s)) ^ (n + 1)) / ((n + 1 : ℕ) : ℝ))
        ((max 0 (u - t)) ^ n) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => u - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub u
    have h2 := (hasDerivAt_max_zero_pow n hn (u - t)).comp t h1
    have h3 := (h2.neg).div_const ((n + 1 : ℕ) : ℝ)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    refine h3.congr_deriv ?_
    field_simp [hn1]
  have hcont : Continuous (fun t : ℝ => (max 0 (u - t)) ^ n) :=
    ((continuous_const.max (continuous_const.sub continuous_id)).pow n)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [sub_zero]
  ring

private lemma fin2_powerset_sum (f : Finset (Fin 2) → ℝ) :
    ∑ I : Finset (Fin 2), f I = f ∅ + f {0} + f {1} + f {0, 1} := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma ieVol_one_eq (S : ℝ) (c : Fin 2 → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ieVol (n := 1) S c = max 0 (min (c 0) S - max 0 (S - c 1)) := by
  unfold ieVol
  rw [fin2_powerset_sum]
  have hc0 : 0 ≤ c 0 := hc 0
  have hc1 : 0 ≤ c 1 := hc 1
  have h01 : ∑ i ∈ ({0, 1} : Finset (Fin 2)), c i = c 0 + c 1 := by
    rw [Finset.sum_pair (by decide)]
  simp only [Nat.factorial_one, Nat.cast_one, div_one, one_mul, pow_one,
    Finset.card_empty, pow_zero, Finset.sum_empty, sub_zero,
    Finset.card_singleton, Finset.sum_singleton, h01,
    show ({0, 1} : Finset (Fin 2)).card = 2 by decide]
  norm_num
  simp only [max_def, min_def]
  split_ifs <;> linarith

private lemma boxSimplex_vol_one (S : ℝ) (c : Fin 2 → ℝ) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ ieVol (n := 1) S c ∧ volume (boxSimplex (n := 1) S c) = ENNReal.ofReal (ieVol (n := 1) S c) := by
  rw [ieVol_one_eq S c hc]
  refine ⟨le_max_left _ _, ?_⟩
  have hpre : boxSimplex (n := 1) S c =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (max 0 (S - c 1)) (min (c 0) S) := by
    ext y
    simp only [boxSimplex, Set.mem_setOf_eq, Set.mem_preimage, MeasurableEquiv.funUnique_apply,
      Set.mem_Icc, Fin.sum_univ_one, Fin.forall_fin_one, max_le_iff, le_min_iff]
    change (0 ≤ y 0 ∧ y 0 ≤ c 0) ∧ 0 ≤ S - y 0 ∧ S - y 0 ≤ c 1 ↔
      (0 ≤ y 0 ∧ S - c 1 ≤ y 0) ∧ y 0 ≤ c 0 ∧ y 0 ≤ S
    constructor <;> intro h <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [hpre]
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hvol : volume ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (max 0 (S - c 1)) (min (c 0) S)) =
      volume (Set.Icc (max 0 (S - c 1)) (min (c 0) S)) :=
    hmp.measure_preimage_equiv _
  rw [hvol, Real.volume_Icc]
  rcases le_total 0 (min (c 0) S - max 0 (S - c 1)) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]

private lemma powerset_succ_sum {n : ℕ} (f : Finset (Fin (n + 2)) → ℝ) :
    ∑ J : Finset (Fin (n + 2)), f J =
      ∑ I : Finset (Fin (n + 1)), (f (I.map (Fin.succEmb (n + 1))) + f (insert 0 (I.map (Fin.succEmb (n + 1))))) := by
  have hpart : (Finset.univ : Finset (Finset (Fin (n + 2)))) =
      (Finset.univ.filter fun J : Finset (Fin (n + 2)) => (0 : Fin (n + 2)) ∉ J) ∪
      (Finset.univ.filter fun J : Finset (Fin (n + 2)) => (0 : Fin (n + 2)) ∈ J) := by
    ext J; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; tauto
  have hdisj : Disjoint
      (Finset.univ.filter fun J : Finset (Fin (n + 2)) => (0 : Fin (n + 2)) ∉ J)
      (Finset.univ.filter fun J : Finset (Fin (n + 2)) => (0 : Fin (n + 2)) ∈ J) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
  rw [hpart, Finset.sum_union hdisj, Finset.sum_add_distrib]
  congr 1
  · refine (Finset.sum_bij (fun I _ => I.map (Fin.succEmb (n + 1))) ?_ ?_ ?_ ?_).symm
    · intro I _
      simp [Finset.mem_filter, Finset.mem_map]
    · intro I₁ _ I₂ _ h
      exact Finset.map_injective (Fin.succEmb (n + 1)) h
    · intro J hJ
      have h0 : (0 : Fin (n + 2)) ∉ J := (Finset.mem_filter.mp hJ).2
      refine ⟨J.preimage Fin.succ (Fin.succ_injective _).injOn, Finset.mem_univ _, ?_⟩
      ext x
      simp only [Finset.mem_map, Finset.mem_preimage, Fin.succEmb, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · revert x
        refine Fin.cases ?_ (fun a hx => ⟨a, hx, rfl⟩)
        intro hx; exact False.elim (h0 hx)
    · intro _ _; rfl
  · refine (Finset.sum_bij (fun I _ => insert 0 (I.map (Fin.succEmb (n + 1)))) ?_ ?_ ?_ ?_).symm
    · intro I _
      simp [Finset.mem_filter]
    · intro I₁ _ I₂ _ h
      have h01 : (0 : Fin (n + 2)) ∉ I₁.map (Fin.succEmb (n + 1)) := by simp
      have h02 : (0 : Fin (n + 2)) ∉ I₂.map (Fin.succEmb (n + 1)) := by simp
      have heq : I₁.map (Fin.succEmb (n + 1)) = I₂.map (Fin.succEmb (n + 1)) := by
        have := congrArg (fun s => s.erase 0) h
        simpa [Finset.erase_insert, h01, h02] using this
      exact Finset.map_injective (Fin.succEmb (n + 1)) heq
    · intro J hJ
      have h0 : (0 : Fin (n + 2)) ∈ J := (Finset.mem_filter.mp hJ).2
      refine ⟨J.preimage Fin.succ (Fin.succ_injective _).injOn, Finset.mem_univ _, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Fin.succEmb,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact h0
        · exact ha
      · revert x
        exact Fin.cases (fun _ => Or.inl rfl) (fun a hx => Or.inr ⟨a, hx, rfl⟩)
    · intro _ _; rfl

private lemma integral_ieVol_eq {n : ℕ} (hn : 1 ≤ n) (S : ℝ) (c : Fin (n + 2) → ℝ) :
    ∫ t in (0 : ℝ)..(c 0), ieVol (n := n) (S - t) (Fin.tail c) = ieVol (n := n + 1) S c := by
  unfold ieVol
  rw [intervalIntegral.integral_const_mul]
  have hint : ∀ I ∈ (Finset.univ : Finset (Finset (Fin (n + 1)))),
      IntervalIntegrable (fun t : ℝ => (-1 : ℝ) ^ I.card * (max 0 (S - t - ∑ i ∈ I, Fin.tail c i)) ^ n)
        volume 0 (c 0) := by
    intro I _
    refine (Continuous.intervalIntegrable ?_ _ _)
    exact continuous_const.mul ((continuous_const.max ((continuous_const.sub continuous_id).sub continuous_const)).pow n)
  rw [intervalIntegral.integral_finsetSum hint]
  have hterm : ∀ I : Finset (Fin (n + 1)),
      ∫ t in (0 : ℝ)..(c 0), (-1 : ℝ) ^ I.card * (max 0 (S - t - ∑ i ∈ I, Fin.tail c i)) ^ n =
        (1 / ((n + 1 : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ (I.map (Fin.succEmb (n + 1))).card *
              (max 0 (S - ∑ i ∈ I.map (Fin.succEmb (n + 1)), c i)) ^ (n + 1) +
           (-1 : ℝ) ^ (insert 0 (I.map (Fin.succEmb (n + 1)))).card *
              (max 0 (S - ∑ i ∈ insert 0 (I.map (Fin.succEmb (n + 1))), c i)) ^ (n + 1)) := by
    intro I
    rw [intervalIntegral.integral_const_mul]
    have hsub : ∀ t : ℝ, S - t - ∑ i ∈ I, Fin.tail c i = (S - ∑ i ∈ I, Fin.tail c i) - t := fun t => by ring
    simp_rw [hsub]
    rw [integral_max_zero_sub_pow n hn (S - ∑ i ∈ I, Fin.tail c i) (c 0)]
    have h0not : (0 : Fin (n + 2)) ∉ I.map (Fin.succEmb (n + 1)) := by simp
    have hsum1 : ∑ i ∈ I.map (Fin.succEmb (n + 1)), c i = ∑ i ∈ I, Fin.tail c i := by
      rw [Finset.sum_map]; rfl
    have hsum2 : ∑ i ∈ insert 0 (I.map (Fin.succEmb (n + 1))), c i = c 0 + ∑ i ∈ I, Fin.tail c i := by
      rw [Finset.sum_insert h0not, hsum1]
    have hcard1 : (I.map (Fin.succEmb (n + 1))).card = I.card := Finset.card_map _
    have hcard2 : (insert 0 (I.map (Fin.succEmb (n + 1)))).card = I.card + 1 := by
      rw [Finset.card_insert_of_notMem h0not, hcard1]
    rw [hsum1, hsum2, hcard1, hcard2, pow_succ]
    have hsub2 : S - (c 0 + ∑ i ∈ I, Fin.tail c i) = S - ∑ i ∈ I, Fin.tail c i - c 0 := by ring
    rw [hsub2]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum,
      ← powerset_succ_sum (fun J => (-1 : ℝ) ^ J.card * (max 0 (S - ∑ i ∈ J, c i)) ^ (n + 1))]
  rw [← mul_assoc]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

private lemma boxSimplex_vol : ∀ (m : ℕ) (S : ℝ) (c : Fin (m + 2) → ℝ), (∀ i, 0 ≤ c i) →
    0 ≤ ieVol (n := m + 1) S c ∧
    volume (boxSimplex (n := m + 1) S c) = ENNReal.ofReal (ieVol (n := m + 1) S c) := by
  intro m
  induction m with
  | zero => exact boxSimplex_vol_one
  | succ m ih =>
    set n := m + 1
    intro S c hc
    have hn : 1 ≤ n := by omega
    have hctail : ∀ i : Fin (n + 1), 0 ≤ Fin.tail c i := fun i => hc i.succ
    have hnonneg_t : ∀ t : ℝ, 0 ≤ ieVol (n := n) (S - t) (Fin.tail c) :=
      fun t => (ih (S - t) (Fin.tail c) hctail).1
    have hvol_t : ∀ t : ℝ, volume (boxSimplex (n := n) (S - t) (Fin.tail c)) =
        ENNReal.ofReal (ieVol (n := n) (S - t) (Fin.tail c)) :=
      fun t => (ih (S - t) (Fin.tail c) hctail).2
    have hie_eq := integral_ieVol_eq hn S c
    have hnonneg : 0 ≤ ieVol (n := n + 1) S c := by
      rw [← hie_eq]
      exact intervalIntegral.integral_nonneg (hc 0) fun t _ => hnonneg_t t
    refine ⟨hnonneg, ?_⟩
    -- Use MeasurableEquiv.piFinSuccAbove 0 to split Fin (n + 1) → ℝ into ℝ × (Fin n → ℝ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let A : Set (ℝ × (Fin n → ℝ)) :=
      {p | p.1 ∈ Set.Icc 0 (c 0) ∧ p.2 ∈ boxSimplex (n := n) (S - p.1) (Fin.tail c)}
    have hpre : boxSimplex (n := n + 1) S c = e ⁻¹' A := by
      ext y
      simp only [boxSimplex, A, e, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
      have hsum : ∑ i : Fin (n + 1), y i = y 0 + ∑ i : Fin n, y i.succ := Fin.sum_univ_succ y
      have hlast : Fin.last (n + 1) = (Fin.last n).succ := rfl
      have hcast0 : (0 : Fin (n + 1)).castSucc = 0 := rfl
      have hcast_succ : ∀ i : Fin n, i.succ.castSucc = i.castSucc.succ := fun _ => rfl
      have hsub : S - (y 0 + ∑ i : Fin n, y i.succ) = S - y 0 - ∑ i : Fin n, y i.succ := by ring
      rw [hsum, hsub, hlast]
      change (∀ i : Fin (n + 1), 0 ≤ y i ∧ y i ≤ c i.castSucc) ∧
          0 ≤ S - y 0 - ∑ i : Fin n, y i.succ ∧ S - y 0 - ∑ i : Fin n, y i.succ ≤ c (Fin.last n).succ ↔
        (0 ≤ y 0 ∧ y 0 ≤ c 0) ∧
          (∀ i : Fin n, 0 ≤ Fin.tail y i ∧ Fin.tail y i ≤ Fin.tail c i.castSucc) ∧
          0 ≤ S - y 0 - ∑ i : Fin n, Fin.tail y i ∧ S - y 0 - ∑ i : Fin n, Fin.tail y i ≤ Fin.tail c (Fin.last n)
      simp only [Fin.forall_fin_succ, Fin.tail_def, hcast0, hcast_succ]
      tauto
    have hA_meas : MeasurableSet A := by
      have h1 : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Icc 0 (c 0)} :=
        measurableSet_Icc.preimage measurable_fst
      have h2 : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ i : Fin n, 0 ≤ p.2 i ∧ p.2 i ≤ (Fin.tail c) i.castSucc} := by
        have : {p : ℝ × (Fin n → ℝ) | ∀ i : Fin n, 0 ≤ p.2 i ∧ p.2 i ≤ (Fin.tail c) i.castSucc} =
            ⋂ i : Fin n, (fun p : ℝ × (Fin n → ℝ) => p.2 i) ⁻¹' Set.Icc 0 ((Fin.tail c) i.castSucc) := by
          ext p; simp
        rw [this]
        exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage ((measurable_pi_apply i).comp measurable_snd)
      have hsum_m : Measurable (fun p : ℝ × (Fin n → ℝ) => S - p.1 - ∑ i : Fin n, p.2 i) :=
        (measurable_const.sub measurable_fst).sub
          (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd)
      have h3 : MeasurableSet {p : ℝ × (Fin n → ℝ) |
          0 ≤ S - p.1 - ∑ i : Fin n, p.2 i ∧ S - p.1 - ∑ i : Fin n, p.2 i ≤ (Fin.tail c) (Fin.last n)} :=
        measurableSet_Icc.preimage hsum_m
      exact h1.inter (h2.inter h3)
    rw [hpre, hmp.measure_preimage hA_meas.nullMeasurableSet, Measure.prod_apply hA_meas]
    have hfiber : ∀ t : ℝ, volume (Prod.mk t ⁻¹' A) =
        (Set.Icc 0 (c 0)).indicator (fun t => ENNReal.ofReal (ieVol (n := n) (S - t) (Fin.tail c))) t := by
      intro t
      by_cases ht : t ∈ Set.Icc 0 (c 0)
      · rw [Set.indicator_of_mem ht]
        have hset : Prod.mk t ⁻¹' A = boxSimplex (n := n) (S - t) (Fin.tail c) := by
          ext z; simp only [Set.mem_preimage, A, Set.mem_setOf_eq, ht, true_and]
        rw [hset, hvol_t t]
      · rw [Set.indicator_of_notMem ht]
        have hset : Prod.mk t ⁻¹' A = ∅ := by
          ext z; simp only [Set.mem_preimage, A, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          intro h; exact ht h.1
        rw [hset, measure_empty]
    simp_rw [hfiber]
    rw [MeasureTheory.lintegral_indicator measurableSet_Icc]
    have hcont : Continuous (fun t : ℝ => ieVol (n := n) (S - t) (Fin.tail c)) := by
      unfold ieVol
      refine continuous_const.mul (continuous_finsetSum _ fun I _ => ?_)
      exact continuous_const.mul
        ((continuous_const.max ((continuous_const.sub continuous_id).sub continuous_const)).pow n)
    have hint : IntegrableOn (fun t : ℝ => ieVol (n := n) (S - t) (Fin.tail c)) (Set.Icc 0 (c 0)) volume :=
      hcont.continuousOn.integrableOn_Icc
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun t => hnonneg_t t)]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (hc 0), hie_eq]

theorem main : type_of% @OMA.S_mo_216211_c2.main := by
  intro n hn a b hab
  cases n with
  | zero => omega
  | succ m =>
    set S : ℝ := 1 - ∑ i : Fin (m + 2), a i
    set c : Fin (m + 2) → ℝ := fun i => b i - a i
    have hc : ∀ i, 0 ≤ c i := fun i => sub_nonneg.mpr (hab i).2.1
    have hres := boxSimplex_vol m S c hc
    have hvol_eq : OMA.S_mo_216211_c2.simplexBoxVolume a b = ieVol (n := m + 1) S c := rfl
    rw [hvol_eq]
    refine ⟨hres.1, ?_⟩
    rw [← hres.2]
    let shift : Fin (m + 1) → ℝ := fun i => a i.castSucc
    have hmp : MeasurePreserving (fun y : Fin (m + 1) → ℝ => y + shift) volume volume :=
      MeasureTheory.measurePreserving_add_right volume shift
    have hpre : (fun y : Fin (m + 1) → ℝ => y + shift) ⁻¹' OMA.S_mo_216211_c2.feasibleSimplex a b =
        boxSimplex (n := m + 1) S c := by
      ext y
      simp only [Set.mem_preimage, OMA.S_mo_216211_c2.feasibleSimplex, boxSimplex,
        Set.mem_setOf_eq, Pi.add_apply, shift, S, c]
      have hsum_a : ∑ i : Fin (m + 2), a i = (∑ i : Fin (m + 1), a i.castSucc) + a (Fin.last (m + 1)) :=
        Fin.sum_univ_castSucc a
      have hsum_y : ∑ i : Fin (m + 1), (y i + a i.castSucc) =
          (∑ i : Fin (m + 1), y i) + ∑ i : Fin (m + 1), a i.castSucc := Finset.sum_add_distrib
      rw [hsum_a, hsum_y]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun i => ⟨by linarith [(h1 i).1], by linarith [(h1 i).2]⟩,
                by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun i => ⟨by linarith [(h1 i).1], by linarith [(h1 i).2]⟩,
                by linarith, by linarith⟩
    have hmeas : MeasurableSet (OMA.S_mo_216211_c2.feasibleSimplex a b) := by
      have h1 : MeasurableSet {x : Fin (m + 1) → ℝ | ∀ i : Fin (m + 1), a i.castSucc ≤ x i ∧ x i ≤ b i.castSucc} := by
        have : {x : Fin (m + 1) → ℝ | ∀ i : Fin (m + 1), a i.castSucc ≤ x i ∧ x i ≤ b i.castSucc} =
            ⋂ i : Fin (m + 1), (fun x : Fin (m + 1) → ℝ => x i) ⁻¹' Set.Icc (a i.castSucc) (b i.castSucc) := by
          ext x; simp
        rw [this]
        exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (measurable_pi_apply i)
      have hsum_m : Measurable (fun x : Fin (m + 1) → ℝ => 1 - ∑ i : Fin (m + 1), x i) :=
        measurable_const.sub (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
      have h2 : MeasurableSet {x : Fin (m + 1) → ℝ |
          a (Fin.last (m + 1)) ≤ 1 - ∑ i : Fin (m + 1), x i ∧ 1 - ∑ i : Fin (m + 1), x i ≤ b (Fin.last (m + 1))} :=
        measurableSet_Icc.preimage hsum_m
      exact h1.inter h2
    rw [← hpre, hmp.measure_preimage hmeas.nullMeasurableSet]

end OMA.P_mo_216211_c2

theorem OMA.solution : type_of% @OMA.S_mo_216211_c2.main :=
  OMA.P_mo_216211_c2.main
