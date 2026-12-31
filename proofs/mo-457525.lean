import OMAStatements.S_mo_457525

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace OMA
namespace WalkAngles

private def coord {d : ℕ} (i : Fin d) (z : Fin d → ℤ) : ℝ := z i

private lemma measurable_coord {d : ℕ} (i : Fin d) : Measurable (coord i) :=
  Measurable.of_discrete

private lemma coord_memLp {d : ℕ} {ν : Measure (Fin d → ℤ)} [IsProbabilityMeasure ν]
    {s : Finset (Fin d → ℤ)} (hs : ν (s : Set (Fin d → ℤ))ᶜ = 0) (i : Fin d) :
    MemLp (coord i) 2 ν := by
  refine MemLp.of_bound (measurable_coord i).aestronglyMeasurable
    (∑ z ∈ s, ‖coord i z‖) ?_
  have h : ∀ᵐ z ∂ν, z ∈ (s : Set (Fin d → ℤ)) := ae_iff.mpr hs
  filter_upwards [h] with z hz
  exact Finset.single_le_sum (fun w _ => norm_nonneg (coord i w)) hz

private lemma exists_pos_variance {d : ℕ} {ν : Measure (Fin d → ℤ)} [IsProbabilityMeasure ν]
    (hp : ∀ i, MemLp (coord i) 2 ν) (hc : ∀ i, ∫ z, coord i z ∂ν = 0)
    (hn : 0 < ν {z | z ≠ 0}) : ∃ i, 0 < variance (coord i) ν := by
  by_contra! h
  have ha : ∀ᵐ z ∂ν, ∀ i, coord i z = 0 := ae_all_iff.2 fun i => by
    have := ae_eq_integral_of_variance_eq_zero (hp i)
      (le_antisymm (h i) (variance_nonneg _ _))
    simpa [hc i] using this
  have hz : ∀ᵐ z ∂ν, z = 0 := ha.mono fun z hz => by
    funext i
    change z i = 0
    exact_mod_cast (show (z i : ℝ) = 0 from hz i)
  exact hn.ne' (ae_iff.mp hz)

private lemma group_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {I : Type*} {J : I → Type*} {V : Type*} [MeasurableSpace V]
    {Y : (i : I) → J i → Ω → V} (hm : ∀ i j, Measurable (Y i j))
    (hi : iIndepFun (fun (p : Sigma J) => Y p.1 p.2) μ) :
    iIndepFun (fun i ω j => Y i j ω) μ := by
  have he : (MeasurableEquiv.piCurry (fun (i : I) (_ : J i) => V)) ∘ (fun ω (p : Sigma J) =>
      Y p.1 p.2 ω) = fun ω i j => Y i j ω := by
    rfl
  have (i : I) (j : J i) : IsProbabilityMeasure (μ.map (Y i j)) :=
    Measure.isProbabilityMeasure_map (hm i j).aemeasurable
  have hmap := hi.map_fun_eq_infinitePi_map (fun (p : Sigma J) => hm p.1 p.2)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), ← he,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    hmap, Measure.infinitePi_map_piCurry (fun i j => μ.map (Y i j))]
  congr 1
  funext i
  symm
  apply iIndepFun.map_fun_eq_infinitePi_map (fun j => hm i j)
  exact hi.precomp (g := fun j => Sigma.mk i j) (fun _ _ h => by simpa using h)

private lemma sum_stats {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : I → Ω → ℝ} (hi : iIndepFun Y μ)
    (hp : ∀ j, MemLp (Y j) 2 μ) (hc : ∀ j, ∫ ω, Y j ω ∂μ = 0)
    (v : ℝ) (hv : ∀ j, variance (Y j) μ = v) (s : Finset I) :
    MemLp (fun ω => ∑ j ∈ s, Y j ω) 2 μ ∧
    (∫ ω, ∑ j ∈ s, Y j ω ∂μ) = 0 ∧
    variance (fun ω => ∑ j ∈ s, Y j ω) μ = (s.card : ℝ) * v := by
  have he : (fun ω => ∑ j ∈ s, Y j ω) = ∑ j ∈ s, Y j := by ext ω; simp
  refine ⟨he ▸ memLp_finsetSum' s (fun j _ => hp j), ?_, ?_⟩
  · rw [integral_finsetSum]
    · simp [hc]
    · exact fun j _ => (hp j).integrable (by norm_num)
  · rw [he, IndepFun.variance_sum (fun j _ => hp j)
      (fun {_} _ {_} _ hjk => hi.indepFun hjk)]
    simp [hv, nsmul_eq_mul]

private lemma tail_stats {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : I → Ω → ℝ} (hi : iIndepFun Y μ)
    (hp : ∀ j, MemLp (Y j) 2 μ) (hc : ∀ j, ∫ ω, Y j ω ∂μ = 0)
    (v : ℝ) (hv : ∀ j, variance (Y j) μ = v) (s : Finset I)
    {c : ℝ} (h : 0 < c) :
    μ {ω | c ≤ |∑ j ∈ s, Y j ω|} ≤ ENNReal.ofReal ((s.card : ℝ) * v / c ^ 2) := by
  obtain ⟨h₁, h₂, h₃⟩ := sum_stats hi hp hc v hv s
  simpa only [h₂, sub_zero, h₃] using meas_ge_le_variance_div_sq h₁ h

/-- These times make the preceding partial sum small on the next block's scale. -/
private def time (k : ℕ) : ℕ := 4 ^ (k * k)

private lemma time_pos (k : ℕ) : 0 < time k := by unfold time; positivity

private lemma time_succ (k : ℕ) : time (k + 1) = time k * (4 ^ (2 * k) * 4) := by
  unfold time
  rw [show (k + 1) * (k + 1) = k * k + (2 * k + 1) by ring, pow_add, pow_succ]

private def blockSize (k : ℕ) : ℕ := time (k + 1) - time k

private lemma blockSize_ge (k : ℕ) : time k * 4 ^ (2 * k) ≤ blockSize k := by
  unfold blockSize
  rw [time_succ]
  apply Nat.le_sub_of_add_le
  have h : 0 < 4 ^ (2 * k) := by positivity
  calc
    _ = time k * (4 ^ (2 * k) + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private lemma time_strict : StrictMono time := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hp := time_pos k
  have hb := blockSize_ge k
  have : 0 < time k * 4 ^ (2 * k) := by positivity
  unfold blockSize at hb
  omega

private lemma blockSize_pos (k : ℕ) : 0 < blockSize k :=
  Nat.sub_pos_of_lt (time_strict k.lt_succ_self)

private lemma time_add_block (k : ℕ) : time k + blockSize k = time (k + 1) :=
  Nat.add_sub_of_le (time_strict.monotone k.le_succ)

private lemma time_ge (k : ℕ) : k ≤ time k := time_strict.id_le k

private noncomputable def scale (d k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ (1 / (d : ℝ))

private lemma scale_one_le (d k : ℕ) : 1 ≤ scale d k :=
  Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)

private lemma scale_pow {d : ℕ} (hd : 0 < d) (k : ℕ) :
    scale d k ^ d = (k : ℝ) + 1 := by
  have h : (d : ℝ) ≠ 0 := by positivity
  unfold scale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  simp [one_div, h]

private lemma rate_ge {d : ℕ} (hd : 0 < d) (k : ℕ) :
    1 / (4 * scale d k) ≤ S_mo_457525.angleRate d (time (k + 1)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : Real.log ((time (k + 1) : ℝ) + 2) ≤ 16 * ((k : ℝ) + 1) ^ 2 := by
    have ht : (1 : ℝ) ≤ time (k + 1) := by exact_mod_cast time_pos (k + 1)
    calc
      _ ≤ Real.log (4 * (time (k + 1) : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = (1 + ((k : ℝ) + 1) ^ 2) * Real.log 4 := by
        rw [Real.log_mul (by norm_num) (by positivity)]
        simp only [time, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul,
          Nat.cast_add, Nat.cast_one]
        ring
      _ ≤ (1 + ((k : ℝ) + 1) ^ 2) * 3 := by
        gcongr
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ _ := by nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
  have hbase : 0 < Real.log ((time (k + 1) : ℝ) + 2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (time (k + 1))])
  have he : -(1 : ℝ) / (2 * (d : ℝ)) = -(1 / (2 * (d : ℝ))) := by ring
  unfold S_mo_457525.angleRate
  rw [he]
  refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hbase hlog (neg_nonpos.mpr (by positivity)))
  rw [Real.rpow_neg (by positivity), one_div]
  apply inv_anti₀ (by positivity)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have he' : (2 : ℝ) * (1 / (2 * d)) = 1 / (d : ℝ) := by field_simp
  simp only [Nat.cast_ofNat] at *
  rw [he']
  unfold scale
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    (16 : ℝ) ^ (1 / (2 * d : ℝ)) ≤ (16 : ℝ) ^ (1 / 2 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    _ = 4 := by rw [← Real.sqrt_eq_rpow]; norm_num

private def region {d : ℕ} (i : Fin d) (a B : ℝ) : Set (Fin d → ℝ) :=
  {z | a < z i ∧ ∀ j, |z j| < B}

private lemma measurableSet_region {d : ℕ} (i : Fin d) (a B : ℝ) :
    MeasurableSet (region i a B) := by
  have he : region i a B = (fun z : Fin d → ℝ => z i) ⁻¹' Ioi a ∩
      ⋂ j, (fun z : Fin d → ℝ => |z j|) ⁻¹' Iio B := by ext z; simp [region]
  rw [he]
  exact ((measurable_pi_apply i) measurableSet_Ioi).inter
    (MeasurableSet.iInter fun j => (measurable_pi_apply j).abs measurableSet_Iio)

private noncomputable def bin (B h x : ℝ) : ℕ := ⌊(x + B) / h⌋₊

private noncomputable def binCount (B h : ℝ) : ℕ := ⌊2 * B / h⌋₊ + 1

private lemma bin_lt_count {B h x : ℝ} (hh : 0 < h) (hx : |x| < B) :
    bin B h x < binCount B h := by
  have hx' := abs_lt.mp hx
  unfold bin binCount
  exact Nat.lt_succ_of_le (Nat.floor_mono (by gcongr; linarith))

private lemma bin_dist {B h x y : ℝ} (hh : 0 < h) (hx : |x| < B) (hy : |y| < B)
    (he : bin B h x = bin B h y) : |x - y| < h := by
  have h₁ := Nat.floor_le (show 0 ≤ (x + B) / h by
    exact div_nonneg (by linarith [(abs_lt.mp hx).1]) hh.le)
  have h₂ := Nat.floor_le (show 0 ≤ (y + B) / h by
    exact div_nonneg (by linarith [(abs_lt.mp hy).1]) hh.le)
  have h₃ := Nat.lt_floor_add_one ((x + B) / h)
  have h₄ := Nat.lt_floor_add_one ((y + B) / h)
  change ⌊(x + B) / h⌋₊ = ⌊(y + B) / h⌋₊ at he
  rw [he] at h₁ h₃
  have hh₁ := (le_div_iff₀ hh).mp h₁
  have hh₂ := (le_div_iff₀ hh).mp h₂
  have hh₃ := (div_lt_iff₀ hh).mp h₃
  have hh₄ := (div_lt_iff₀ hh).mp h₄
  apply abs_lt.mpr
  constructor <;> nlinarith

private def cell {d : ℕ} (i : Fin d) (a B h : ℝ) (j : Fin d → Fin (binCount B h)) :
    Set (Fin d → ℝ) :=
  region i a B ∩ ⋂ l, (fun z : Fin d → ℝ => bin B h (z l)) ⁻¹' {(j l).val}

private lemma measurableSet_cell {d : ℕ} (i : Fin d) (a B h : ℝ)
    (j : Fin d → Fin (binCount B h)) : MeasurableSet (cell i a B h j) := by
  refine (measurableSet_region i a B).inter (MeasurableSet.iInter fun l => ?_)
  exact ((Nat.measurable_floor.comp ((measurable_id.add_const B).div_const h)).comp
    (measurable_pi_apply l)) (measurableSet_singleton _)

private lemma cell_disjoint {d : ℕ} (i : Fin d) (a B h : ℝ) :
    Pairwise (fun j k => Disjoint (cell i a B h j) (cell i a B h k)) := by
  intro j k hj
  refine Set.disjoint_left.mpr fun z hz hw => hj ?_
  funext l
  exact Fin.ext ((Set.mem_iInter.mp hz.2 l).symm.trans (Set.mem_iInter.mp hw.2 l))

private lemma iUnion_cell {d : ℕ} (i : Fin d) (a B h : ℝ) (hh : 0 < h) :
    (⋃ j, cell i a B h j) = region i a B := by
  ext z
  constructor
  · intro hz
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
    exact hj.1
  · intro hz
    exact Set.mem_iUnion.mpr ⟨fun l => ⟨_, bin_lt_count hh (hz.2 l)⟩, hz,
      Set.mem_iInter.mpr fun _ => rfl⟩

/-- The collision probability is the sum of the squared cell masses. -/
private lemma collision {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {Y Z : Ω → Fin d → ℝ}
    (hy : Measurable Y) (hz : Measurable Z) (hid : IdentDistrib Y Z μ μ)
    (hi : IndepFun Y Z μ) (i : Fin d) (a B h p : ℝ) (hh : 0 < h) (hp : 0 ≤ p)
    (hmass : p ≤ μ.real (Y ⁻¹' region i a B)) :
    p ^ 2 ≤ (binCount B h : ℝ) ^ d *
      μ.real (⋃ j, Y ⁻¹' cell i a B h j ∩ Z ⁻¹' cell i a B h j) := by
  let A := cell i a B h
  let f := fun j => μ.real (Y ⁻¹' A j)
  have hA j : MeasurableSet (A j) := measurableSet_cell i a B h j
  have hd : Pairwise (fun j k => Disjoint (Y ⁻¹' A j) (Y ⁻¹' A k)) :=
    fun j k hjk => (cell_disjoint i a B h hjk).preimage Y
  have hdist j : μ.real (Z ⁻¹' A j) = f j := by
    exact congrArg ENNReal.toReal (hid.measure_mem_eq (hA j)).symm
  have hsum : (∑ j, f j) = μ.real (Y ⁻¹' region i a B) := by
    rw [← iUnion_cell i a B h hh, preimage_iUnion,
      measureReal_iUnion_fintype hd (fun j => hy (hA j))]
  have hsq : μ.real (⋃ j, Y ⁻¹' A j ∩ Z ⁻¹' A j) = ∑ j, f j ^ 2 := by
    rw [measureReal_iUnion_fintype
      (fun j k hjk => (hd hjk).mono inter_subset_left inter_subset_left)
      (fun j => (hy (hA j)).inter (hz (hA j)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [measureReal_def, hi.measure_inter_preimage_eq_mul _ _ (hA j) (hA j),
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hdist, pow_two]
  change p ^ 2 ≤ _ * μ.real (⋃ j, Y ⁻¹' A j ∩ Z ⁻¹' A j)
  rw [hsq]
  calc
    p ^ 2 ≤ (∑ j, f j) ^ 2 := by rw [hsum]; exact pow_le_pow_left₀ hp hmass 2
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) f

private noncomputable def normSum {Ω : Type*} {d : ℕ}
    (Y : ℕ → Ω → Fin d → ℤ) (n : ℕ) (ω : Ω) (i : Fin d) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, coord i (Y j ω)

private lemma measurable_normSum {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {Y : ℕ → Ω → Fin d → ℤ} (hm : ∀ j, Measurable (Y j)) (n : ℕ) :
    Measurable (normSum Y n) := by
  apply measurable_pi_lambda
  intro i
  exact (Finset.measurable_fun_sum _ fun j _ => (measurable_coord i).comp (hm j)).const_mul _

private lemma tail_threshold {a w : ℝ} (ha : 0 < a) (hw : 0 ≤ w) :
    ∃ B : ℝ, 0 < B ∧ w / B ^ 2 ≤ a / 4 := by
  let B := Real.sqrt (4 * w / a + 1)
  have he : B ^ 2 = 4 * w / a + 1 := Real.sq_sqrt (by positivity)
  have hB : 0 < B := Real.sqrt_pos.2 (by positivity)
  refine ⟨B, hB, (div_le_iff₀ (pow_pos hB _)).mpr ?_⟩
  rw [he]
  have hc : a * (4 * w / a) = 4 * w := by field_simp
  nlinarith

set_option maxHeartbeats 800000 in
/-- A coordinate with positive variance gives positive limiting mass away from the origin. -/
private lemma positive_region {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {Y : ℕ → Ω → Fin d → ℤ}
    (hi : iIndepFun Y μ) (hm : ∀ j, Measurable (Y j))
    (hident : ∀ j, IdentDistrib (Y j) (Y 0) μ μ)
    (hp : ∀ i, MemLp (coord i ∘ Y 0) 2 μ)
    (hc : ∀ i, ∫ ω, coord i (Y 0 ω) ∂μ = 0)
    (i : Fin d) (hv : 0 < variance (coord i ∘ Y 0) μ) :
    ∃ B p : ℝ, 0 < B ∧ 0 < p ∧
      ∀ᶠ n in atTop, p ≤ μ.real (normSum Y n ⁻¹' region i 1 B) := by
  let Q : Fin d → ℕ → Ω → ℝ := fun l j => coord l ∘ Y j
  have hQ (l : Fin d) : iIndepFun (Q l) μ :=
    hi.comp (fun _ => coord l) (fun _ => measurable_coord l)
  have hid (l : Fin d) (j : ℕ) : IdentDistrib (Q l j) (Q l 0) μ μ :=
    (hident j).comp (measurable_coord l)
  let v (l : Fin d) := variance (Q l 0) μ
  let G := gaussianReal 0 (v i).toNNReal
  have hv' : (v i).toNNReal ≠ 0 := by
    exact (Real.toNNReal_pos.mpr hv).ne'
  let a := (G (Ioi 1)).toReal
  have ha : 0 < a := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    intro he
    have := gaussianReal_absolutelyContinuous' 0 hv' he
    rw [Real.volume_Ioi] at this
    exact ENNReal.top_ne_zero this
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (HasLaw.id (μ := G)) (hp i) (hQ i) (hid i)
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hclt.tendsto
    (isOpen_Ioi (a := (1 : ℝ)))
  simp only [Measure.map_id, show (∫ ω, Q i 0 ω ∂μ) = 0 from hc i,
    mul_zero, sub_zero] at hl
  change G (Ioi 1) ≤ liminf (fun n => (μ.map (fun ω => normSum Y n ω i)) (Ioi 1)) atTop at hl
  have hlt : ENNReal.ofReal (a / 2) < G (Ioi 1) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top G (Ioi 1))]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
  have hlarge : ∀ᶠ n in atTop, a / 2 < μ.real (normSum Y n ⁻¹' {z | 1 < z i}) := by
    filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hl)] with n hn
    have hm' : Measurable (fun ω => normSum Y n ω i) :=
      (measurable_pi_apply i).comp (measurable_normSum hm n)
    rw [Measure.map_apply hm' measurableSet_Ioi] at hn
    have hh := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hn
    rwa [ENNReal.toReal_ofReal (by positivity)] at hh
  have hnon (l : Fin d) : 0 ≤ v l := variance_nonneg _ _
  have hs : 0 ≤ ∑ l, v l := Finset.sum_nonneg fun l _ => hnon l
  obtain ⟨B, hB, hsmall⟩ := tail_threshold ha hs
  refine ⟨B, a / 4, hB, div_pos ha (by norm_num), ?_⟩
  filter_upwards [hlarge, eventually_gt_atTop 0] with n hn hn₀
  have hroot : 0 < Real.sqrt (n : ℝ) := by positivity
  have htail (l : Fin d) : μ.real {ω | B ≤ |normSum Y n ω l|} ≤ v l / B ^ 2 := by
    have h := tail_stats (hQ l) (fun j => (hid l j).memLp_iff.mpr (hp l))
      (fun j => (hid l j).integral_eq.trans (hc l)) (v l)
      (fun j => (hid l j).variance_eq) (Finset.range n) (mul_pos hB hroot)
    have he : {ω | B ≤ |normSum Y n ω l|} =
        {ω | B * Real.sqrt (n : ℝ) ≤ |∑ j ∈ Finset.range n, Q l j ω|} := by
      ext ω
      change B ≤ |(Real.sqrt (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, Q l j ω| ↔
        B * Real.sqrt (n : ℝ) ≤ |∑ j ∈ Finset.range n, Q l j ω|
      rw [abs_mul, abs_inv, abs_of_pos hroot, inv_mul_eq_div, le_div_iff₀ hroot]
    rw [he]
    have hquot : ((Finset.range n).card : ℝ) * v l / (B * Real.sqrt (n : ℝ)) ^ 2 =
        v l / B ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Finset.card_range]
      have hnr : (n : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hquot] at h
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr h
      |>.trans_eq (ENNReal.toReal_ofReal (div_nonneg (hnon l) (sq_nonneg B)))
  have hiu : μ.real (⋃ l, {ω | B ≤ |normSum Y n ω l|}) ≤ a / 4 := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun l _ => htail l).trans ?_)
    simpa only [Finset.sum_div] using hsmall
  have hsub : normSum Y n ⁻¹' {z | 1 < z i} ⊆
      (normSum Y n ⁻¹' region i 1 B) ∪ ⋃ l, {ω | B ≤ |normSum Y n ω l|} := by
    intro ω hω
    by_cases h : ∀ l, |normSum Y n ω l| < B
    · exact Or.inl ⟨hω, h⟩
    · push Not at h
      exact Or.inr (mem_iUnion.mpr h)
  have hle := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  linarith

private lemma angle_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V} {a : ℝ} (ha : 0 < a) (hx : a ≤ ‖x‖) (hy : a ≤ ‖y‖) :
    InnerProductGeometry.angle x y ≤ 2 * ‖x - y‖ / a := by
  let θ := InnerProductGeometry.angle x y
  have hθ : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
  have hπ := Real.pi_pos
  have hc := Real.cos_le_one_sub_mul_cos_sq
    (by rw [abs_of_nonneg hθ]; exact InnerProductGeometry.angle_le_pi _ _)
  have hc' : 2 * (θ / Real.pi) ^ 2 ≤ 1 - Real.cos θ := by
    rw [show 2 * (θ / Real.pi) ^ 2 = 2 / Real.pi ^ 2 * θ ^ 2 by ring]
    linarith
  have hd : 2 * (‖x‖ * ‖y‖) * (1 - Real.cos θ) ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sub_pow_two_real, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have hp : a * a ≤ ‖x‖ * ‖y‖ := mul_le_mul hx hy ha.le (norm_nonneg _)
  have hsq : (2 * a * (θ / Real.pi)) ^ 2 ≤ ‖x - y‖ ^ 2 := calc
    _ = (2 * (a * a)) * (2 * (θ / Real.pi) ^ 2) := by ring
    _ ≤ 2 * (‖x‖ * ‖y‖) * (1 - Real.cos θ) := by gcongr
    _ ≤ _ := hd
  have he := (sq_le_sq₀ (by positivity) (norm_nonneg (x - y))).mp hsq
  have hm := (div_le_iff₀ hπ).mp (show (2 * a * θ) / Real.pi ≤ ‖x - y‖ by
    simpa only [mul_div_assoc] using he)
  change θ ≤ 2 * ‖x - y‖ / a
  apply (le_div_iff₀ ha).mpr
  nlinarith [mul_nonneg (norm_nonneg (x - y)) (sub_nonneg.mpr Real.pi_lt_four.le)]

private def embed {d : ℕ} (u : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => (u i : ℝ)

private lemma acute_le_angle {d : ℕ} (u v : Fin d → ℤ) :
    S_mo_457525.acuteAngle u v ≤ InnerProductGeometry.angle (embed u) (embed v) := by
  have hd (x y : Fin d → ℤ) : S_mo_457525.dot x y = inner ℝ (embed x) (embed y) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [embed, S_mo_457525.dot, dotProduct, mul_comm]
  unfold S_mo_457525.acuteAngle InnerProductGeometry.angle
  rw [hd, hd, hd, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact Real.arccos_le_arccos (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))

private lemma norm_grid {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hc : 0 ≤ c) (hx : ∀ i, |x.ofLp i| ≤ c) : ‖x‖ ≤ (d : ℝ) * c := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin d, c ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hx i) 2
    _ = (d : ℝ) * c ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hh : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast (show d ≤ d ^ 2 by
        cases d <;> nlinarith)
      calc
        _ ≤ (d : ℝ) ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_right hh (sq_nonneg c)
        _ = _ := by ring

private lemma close_endpoints {d : ℕ} (hd : 0 < d) {u v : Fin d → ℤ} {s h : ℝ}
    (hs : 0 < s) (hh : 0 < h) (hh' : h ≤ 1 / (128 * (d : ℝ)))
    (i : Fin d) (hu : 1 - h < s * (u i : ℝ)) (hv : 1 - h < s * (v i : ℝ))
    (hclose : ∀ i, |s * (u i : ℝ) - s * (v i : ℝ)| ≤ 3 * h) :
    u ≠ 0 ∧ v ≠ 0 ∧ S_mo_457525.acuteAngle u v ≤ 12 * (d : ℝ) * h := by
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : h ≤ 1 / 2 := hh'.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  let x := s • embed u
  let y := s • embed v
  have hxu : x.ofLp i = s * (u i : ℝ) := rfl
  have hyv : y.ofLp i = s * (v i : ℝ) := rfl
  have hxn : 1 / 2 ≤ ‖x‖ := calc
    _ ≤ x.ofLp i := by rw [hxu]; linarith
    _ ≤ ‖x.ofLp i‖ := le_abs_self _
    _ ≤ _ := PiLp.norm_apply_le x i
  have hyn : 1 / 2 ≤ ‖y‖ := calc
    _ ≤ y.ofLp i := by rw [hyv]; linarith
    _ ≤ ‖y.ofLp i‖ := le_abs_self _
    _ ≤ _ := PiLp.norm_apply_le y i
  have hnorm : ‖x - y‖ ≤ (d : ℝ) * (3 * h) := norm_grid (by positivity) hclose
  refine ⟨?_, ?_, ?_⟩
  · intro he
    simp [he] at hu
    linarith
  · intro he
    simp [he] at hv
    linarith
  · calc
      _ ≤ InnerProductGeometry.angle (embed u) (embed v) := acute_le_angle u v
      _ = InnerProductGeometry.angle x y :=
        (InnerProductGeometry.angle_smul_smul hs.ne' _ _).symm
      _ ≤ 2 * ‖x - y‖ / (1 / 2) := angle_bound (by norm_num) hxn hyn
      _ ≤ _ := by linarith

/-- Chebyshev bounds the probability of a large preceding partial sum by a geometric sequence. -/
private lemma past_control {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (hi : iIndepFun Y μ)
    (hp : ∀ j, MemLp (Y j) 2 μ) (hc : ∀ j, ∫ ω, Y j ω ∂μ = 0)
    (v : ℝ) (hv : ∀ j, variance (Y j) μ = v) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop,
      |(Real.sqrt (blockSize k : ℝ))⁻¹ * ∑ j ∈ Finset.range (time k), Y j ω| ≤
        (1 / 2 : ℝ) ^ k := by
  let c (k : ℕ) := Real.sqrt (time k : ℝ) * (2 : ℝ) ^ k
  have hc' k : 0 < c k := by dsimp [c]; have := time_pos k; positivity
  let A (k : ℕ) := {ω | c k ≤ |∑ j ∈ Finset.range (time k), Y j ω|}
  have hv' : 0 ≤ v := hv 0 ▸ variance_nonneg _ _
  have hA k : μ (A k) ≤ ENNReal.ofReal (v * (1 / 4 : ℝ) ^ k) := by
    have h := tail_stats hi hp hc v hv (Finset.range (time k)) (hc' k)
    simp only [Finset.card_range] at h
    convert h using 2
    have ht : (time k : ℝ) ≠ 0 := by exact_mod_cast (time_pos k).ne'
    unfold c
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm k 2, pow_mul,
      show (2 : ℝ) ^ 2 = 4 by norm_num, div_pow, one_pow, mul_div_assoc]
    field_simp
  have hs : (∑' k, μ (A k)) ≠ ∞ := by
    have hs' : Summable (fun k => v * (1 / 4 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have he := ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hv' (by positivity)) hs'
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.tsum_le_tsum hA).trans_eq he.symm)
  filter_upwards [ae_eventually_notMem hs] with ω hω
  filter_upwards [hω] with k hk
  have hb : (0 : ℝ) < Real.sqrt (blockSize k : ℝ) := by have := blockSize_pos k; positivity
  have ht : 0 ≤ Real.sqrt (time k : ℝ) := Real.sqrt_nonneg _
  have hh : Real.sqrt (time k : ℝ) * (4 : ℝ) ^ k ≤ Real.sqrt (blockSize k : ℝ) := by
    apply (sq_le_sq₀ (by positivity) hb.le).mp
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
      ← pow_mul, mul_comm k 2]
    exact_mod_cast blockSize_ge k
  have he : c k = (1 / 2 : ℝ) ^ k * (Real.sqrt (time k : ℝ) * 4 ^ k) := by
    unfold c
    rw [← mul_left_comm, ← mul_pow]
    norm_num
  have hbound : |∑ j ∈ Finset.range (time k), Y j ω| ≤ (1 / 2 : ℝ) ^ k *
      Real.sqrt (blockSize k : ℝ) :=
    (lt_of_not_ge hk).le.trans (he.symm ▸ mul_le_mul_of_nonneg_left hh (by positivity))
  rw [abs_mul, abs_inv, abs_of_pos hb, inv_mul_eq_div]
  exact (div_le_iff₀ hb).mpr hbound

private lemma eventually_past_le_scale (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, (1 / 2 : ℝ) ^ k ≤ δ / scale d k := by
  have ht : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / 2 ^ k) atTop (𝓝 0) := by
    simpa [add_div] using
      (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)).add
        (tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2))
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with k hk
  have hr : 0 < scale d k := lt_of_lt_of_le zero_lt_one (scale_one_le d k)
  have he : scale d k ≤ (k : ℝ) + 1 := by
    unfold scale
    apply Real.rpow_le_self_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    cases d with
    | zero => simp
    | succ d => apply (div_le_iff₀ (by positivity)).mpr; push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]
  apply (le_div_iff₀ hr).mpr
  calc
    _ ≤ (1 / 2 : ℝ) ^ k * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ δ := by rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul]; exact hk.le

private lemma binCount_bound {B δ r : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hr : 1 ≤ r) :
    (binCount B (δ / r) : ℝ) ≤ (2 * B / δ + 1) * r := by
  have hr' : 0 < r := zero_lt_one.trans_le hr
  unfold binCount
  push_cast
  have h := Nat.floor_le (show 0 ≤ 2 * B / (δ / r) by positivity)
  calc
    _ ≤ 2 * B / (δ / r) + 1 := add_le_add_left h _
    _ = (2 * B / δ) * r + 1 := by rw [div_div_eq_mul_div]; ring
    _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
private lemma divergent_of_harmonic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Set Ω} {c : ℝ} (hc : 0 < c)
    (hE : ∀ᶠ (k : ℕ) in atTop, c / ((k : ℝ) + 1) ≤ μ.real (E k)) :
    (∑' k, μ (E k)) = ∞ := by
  by_contra ht
  have hs : Summable (fun k : ℕ => μ.real (E k)) := ENNReal.summable_toReal ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp hE
  have hh : Summable (fun k : ℕ => c / ((k : ℝ) + 1)) := by
    apply (summable_nat_add_iff N).mp
    exact ((summable_nat_add_iff N).mpr hs).of_nonneg_of_le
      (fun k => div_nonneg hc.le (by positivity)) (fun k => hN _ (Nat.le_add_left _ _))
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff 1).mp
  refine (hh.mul_left c⁻¹).congr fun k => ?_
  push_cast
  rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

private noncomputable def normTuple {d n : ℕ} (z : Fin n → Fin d → ℤ) (i : Fin d) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ * ∑ j, coord i (z j)

private lemma normTuple_eq {Ω : Type*} {d : ℕ} (Y : ℕ → Ω → Fin d → ℤ)
    (n : ℕ) (ω : Ω) : normTuple (fun j : Fin n => Y j ω) = normSum Y n ω := by
  funext i
  unfold normTuple normSum
  rw [Fin.sum_univ_eq_sum_range (fun j => coord i (Y j ω)) n]

set_option maxHeartbeats 1500000 in
private lemma measurable_walks {d : ℕ} (hd : 0 < d)
    {ν : Measure (Fin d → ℤ)} [IsProbabilityMeasure ν]
    (hp : ∀ i, MemLp (coord i) 2 ν) (hc : ∀ i, ∫ z, coord i z ∂ν = 0)
    (hn : 0 < ν {z | z ≠ 0})
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Bool × ℕ → Ω → Fin d → ℤ) (hm : ∀ t, Measurable (X t))
    (hl : ∀ t, HasLaw (X t) ν μ) (hi : iIndepFun X μ) :
    ∀ᵐ ω ∂μ, ∀ M : ℕ, ∃ N : ℕ, M < N ∧ ∃ n : ℕ, 0 < n ∧ n ≤ N ∧
        S_mo_457525.position X false ω n ≠ 0 ∧ S_mo_457525.position X true ω n ≠ 0 ∧
        S_mo_457525.acuteAngle (S_mo_457525.position X false ω n)
          (S_mo_457525.position X true ω n) < S_mo_457525.angleRate d N := by
  classical
  let Q (b : Bool) (j : ℕ) (i : Fin d) := coord i ∘ X (b, j)
  let v (i : Fin d) := variance (coord i) ν
  have hX (t u : Bool × ℕ) : IdentDistrib (X t) (X u) μ μ :=
    (hl t).identDistrib (hl u)
  have hcomp (b : Bool) (j : ℕ) (i : Fin d) :
      IdentDistrib (Q b j i) (coord i) μ ν :=
    ((hl (b, j)).identDistrib HasLaw.id).comp (measurable_coord i)
  have hQ (b : Bool) (i : Fin d) : iIndepFun (fun j => Q b j i) μ :=
    (hi.precomp (g := fun j => (b, j)) (fun _ _ h => congrArg Prod.snd h)).comp
      (fun _ => coord i) (fun _ => measurable_coord i)
  obtain ⟨i, hvi⟩ := exists_pos_variance hp hc hn
  obtain ⟨B, p, hB, hpos, hmarg⟩ := positive_region
    (hi.precomp (g := fun j : ℕ => (false, j)) (fun _ _ h => congrArg Prod.snd h))
    (fun j => hm (false, j)) (fun j => hX (false, j) (false, 0))
    (fun i => (hcomp false 0 i).memLp_iff.mpr (hp i))
    (fun i => (hcomp false 0 i).integral_eq.trans (hc i)) i
    (by rw [(hcomp false 0 i).variance_eq]; exact hvi)
  let δ : ℝ := 1 / (128 * (d : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let h (k : ℕ) := δ / scale d k
  have hh (k : ℕ) : 0 < h k := div_pos hδ (zero_lt_one.trans_le (scale_one_le d k))
  let pack (k : ℕ) (ω : Ω) (b : Bool) (j : Fin (blockSize k)) := X (b, time k + j) ω
  let U (k : ℕ) (b : Bool) (ω : Ω) := normTuple (pack k ω b)
  have hmU k b : Measurable (U k b) :=
    (Measurable.of_discrete : Measurable (normTuple (n := blockSize k) (d := d))).comp
      (measurable_pi_lambda _ fun j => hm (b, time k + j))
  have hind (k : ℕ) : iIndepFun (fun b ω => pack k ω b) μ := by
    refine group_indep (fun b j => hm (b, time k + j)) ?_
    exact hi.precomp (g := fun t : Sigma (fun _ : Bool => Fin (blockSize k)) =>
      (t.1, time k + t.2.val)) (by
        rintro ⟨b, j⟩ ⟨b', j'⟩ he
        have hbb := congrArg Prod.fst he
        change b = b' at hbb
        subst b'
        have hj := congrArg Prod.snd he
        change time k + j.val = time k + j'.val at hj
        have : j = j' := Fin.ext (by omega)
        subst j'
        rfl)
  have hindU k : IndepFun (U k false) (U k true) μ :=
    ((hind k).comp (fun _ => normTuple (d := d)) (fun _ => Measurable.of_discrete)).indepFun
      Bool.false_ne_true
  have hidU (k : ℕ) (b : Bool) :
      IdentDistrib (U k b) (normSum (fun j => X (false, j)) (blockSize k)) μ μ := by
    have hh₁ : iIndepFun (fun j : Fin (blockSize k) => X (b, time k + j.val)) μ :=
      hi.precomp (by intro j j' he; exact Fin.ext (by
        have hj := congrArg Prod.snd he
        change time k + j.val = time k + j'.val at hj
        omega))
    have hh₂ : iIndepFun (fun j : Fin (blockSize k) => X (false, j.val)) μ :=
      hi.precomp (by intro j j' he; exact Fin.ext (congrArg Prod.snd he))
    have he := (IdentDistrib.pi (fun j => hX (b, time k + j.val) (false, j.val))
      hh₁ hh₂).comp (Measurable.of_discrete : Measurable (normTuple (d := d)))
    have heq : (fun ω => normTuple (fun j : Fin (blockSize k) => X (false, j.val) ω)) =
        normSum (fun j => X (false, j)) (blockSize k) := by
      funext ω
      exact normTuple_eq (fun j => X (false, j)) (blockSize k) ω
    rw [← heq]
    exact he
  let E (k : ℕ) := ⋃ j, U k false ⁻¹' cell i 1 B (h k) j ∩ U k true ⁻¹' cell i 1 B (h k) j
  let D (k : ℕ) : Set (Bool → Fin (blockSize k) → Fin d → ℤ) :=
    {z | ∃ j, normTuple (z false) ∈ cell i 1 B (h k) j ∧
      normTuple (z true) ∈ cell i 1 B (h k) j}
  have hpre k : E k = pack k ⁻¹' D k := by ext ω; simp [E, D, U]
  have hmD (k : ℕ) : MeasurableSet (D k) := MeasurableSet.of_discrete
  have hmE k : MeasurableSet (E k) := by
    rw [hpre]
    have hmp : Measurable (pack k) := measurable_pi_lambda _ fun b =>
      measurable_pi_lambda _ fun j => hm (b, time k + j)
    exact hmp (hmD k)
  have hindPack : iIndepFun pack μ := by
    refine group_indep (J := fun k => Bool × Fin (blockSize k))
      (Y := fun k j ω => pack k ω j.1 j.2) (fun k j => hm (j.1, time k + j.2)) ?_
      |>.comp (fun k z b j => z (b, j)) (fun _ => by fun_prop)
    refine hi.precomp (g := fun t : Sigma (fun k => Bool × Fin (blockSize k)) =>
      (t.2.1, time t.1 + t.2.2.val)) ?_
    rintro ⟨k, b, j⟩ ⟨l, b', j'⟩ he
    have hb := congrArg Prod.fst he
    change b = b' at hb
    subst b'
    have htime := congrArg Prod.snd he
    change time k + j.val = time l + j'.val at htime
    have hk : time k + j.val < time (k + 1) := by
      rw [← time_add_block]; exact Nat.add_lt_add_left j.isLt _
    have hl' : time l + j'.val < time (l + 1) := by
      rw [← time_add_block]; exact Nat.add_lt_add_left j'.isLt _
    have heq : k = l := by
      rcases lt_trichotomy k l with hkl | hkl | hkl
      · have := time_strict.monotone (show k + 1 ≤ l by omega)
        omega
      · exact hkl
      · have := time_strict.monotone (show l + 1 ≤ k by omega)
        omega
    subst l
    have : j = j' := Fin.ext (by omega)
    subst j'
    rfl
  have hindE : iIndepSet E μ := (iIndepSet_iff_meas_biInter hmE).mpr fun s => by
    simp_rw [hpre]
    exact hindPack.measure_inter_preimage_eq_mul s (fun k _ => hmD k)
  have hsize : Tendsto blockSize atTop atTop := by
    refine tendsto_atTop.mpr fun n => eventually_atTop.mpr ⟨n, fun k hk => ?_⟩
    exact hk.trans ((time_ge k).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
      (blockSize_ge k)))
  -- The number of cells grows at most linearly in the block index.
  let K := 2 * B / δ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hdiv : (∑' k, μ (E k)) = ∞ := by
    apply divergent_of_harmonic (c := p ^ 2 / K ^ d) (by positivity)
    filter_upwards [hsize.eventually hmarg] with k hk
    have hmarg' : p ≤ μ.real (U k false ⁻¹' region i 1 B) := by
      rw [measureReal_def, (hidU k false).measure_mem_eq (measurableSet_region i 1 B)]
      exact hk
    have hcoll := collision (hmU k false) (hmU k true)
      ((hidU k false).trans (hidU k true).symm) (hindU k) i 1 B (h k) p (hh k) hpos.le hmarg'
    have hcnt : (binCount B (h k) : ℝ) ^ d ≤ K ^ d * ((k : ℝ) + 1) := calc
      _ ≤ (K * scale d k) ^ d :=
        pow_le_pow_left₀ (by positivity) (binCount_bound hB hδ (scale_one_le d k)) d
      _ = _ := by rw [mul_pow, scale_pow hd]
    have hle : p ^ 2 ≤ K ^ d * ((k : ℝ) + 1) * μ.real (E k) :=
      hcoll.trans (mul_le_mul_of_nonneg_right hcnt measureReal_nonneg)
    rw [div_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [hle])
  have hfreq : ∀ᵐ ω ∂μ, ∃ᶠ k in atTop, ω ∈ E k := by
    have hmL : MeasurableSet (limsup E atTop) := by
      rw [limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
        MeasurableSet.iUnion fun _ => hmE _
    have hL : ∀ᵐ ω ∂μ, ω ∈ limsup E atTop :=
      (ae_iff_measure_eq hmL.nullMeasurableSet).mpr (by
        change μ (limsup E atTop) = μ univ
        rw [measure_limsup_eq_one hmE hindE hdiv, measure_univ])
    exact hL.mono fun ω hw => mem_limsup_iff_frequently_mem.mp hw
  let R (k : ℕ) (b : Bool) (ω : Ω) (j : Fin d) :=
    (Real.sqrt (blockSize k : ℝ))⁻¹ * ∑ l ∈ Finset.range (time k), Q b l j ω
  have hR : ∀ᵐ ω ∂μ, ∀ b j, ∀ᶠ k in atTop, |R k b ω j| ≤ (1 / 2 : ℝ) ^ k := by
    refine ae_all_iff.mpr fun b => ae_all_iff.mpr fun j => ?_
    exact past_control (hQ b j) (fun l => (hcomp b l j).memLp_iff.mpr (hp j))
      (fun l => (hcomp b l j).integral_eq.trans (hc j)) (v j) (fun l => (hcomp b l j).variance_eq)
  filter_upwards [hR, hfreq] with ω hr hf
  intro M
  have hr' : ∀ᶠ k in atTop, ∀ b j, |R k b ω j| ≤ h k := by
    have hh' : ∀ᶠ k in atTop, ∀ b j, |R k b ω j| ≤ (1 / 2 : ℝ) ^ k :=
      (eventually_all.mpr fun b => eventually_all.mpr fun j => hr b j)
    filter_upwards [hh', eventually_past_le_scale d hδ] with k hk he b j
    exact (hk b j).trans he
  obtain ⟨k, hk, hrk, hkM⟩ :=
    (hf.and_eventually (hr'.and (eventually_gt_atTop M))).exists
  obtain ⟨j, hx, hy⟩ := mem_iUnion.mp hk
  let n := time (k + 1)
  have hnM : M < n := hkM.trans_le (k.le_succ.trans (time_ge _))
  have hn₀ : 0 < n := time_pos _
  let s := (Real.sqrt (blockSize k : ℝ))⁻¹
  have hs : 0 < s := by dsimp [s]; have := blockSize_pos k; positivity
  have hsplit (b : Bool) (l : Fin d) :
      s * (S_mo_457525.position X b ω n l : ℝ) = R k b ω l + U k b ω l := by
    rw [show n = time k + blockSize k from (time_add_block k).symm]
    change _ = _ + normTuple (fun j : Fin (blockSize k) => X (b, time k + j.val) ω) l
    rw [normTuple_eq (fun j ω => X (b, time k + j) ω)]
    simp only [S_mo_457525.position, Finset.sum_apply, Int.cast_sum, Finset.sum_range_add,
      Int.cast_add, R, Q, Function.comp_apply, normSum, coord, s, mul_add]
  have hsmall : h k ≤ δ := (div_le_iff₀ (zero_lt_one.trans_le (scale_one_le d k))).mpr
    (le_mul_of_one_le_right hδ.le (scale_one_le d k))
  have hleft : 1 - h k < s * (S_mo_457525.position X false ω n i : ℝ) := by
    rw [hsplit]
    have h₁ : 1 < U k false ω i := hx.1.1
    linarith [(abs_le.mp (hrk false i)).1]
  have hright : 1 - h k < s * (S_mo_457525.position X true ω n i : ℝ) := by
    rw [hsplit]
    have h₁ : 1 < U k true ω i := hy.1.1
    linarith [(abs_le.mp (hrk true i)).1]
  have hclose (l : Fin d) :
      |s * (S_mo_457525.position X false ω n l : ℝ) -
        s * (S_mo_457525.position X true ω n l : ℝ)| ≤ 3 * h k := by
    have hb := bin_dist (hh k) (hx.1.2 l) (hy.1.2 l)
      ((mem_iInter.mp hx.2 l).trans (mem_iInter.mp hy.2 l).symm)
    have h₁ := abs_le.mp (hrk false l)
    have h₂ := abs_le.mp (hrk true l)
    have h₃ := abs_lt.mp hb
    rw [hsplit, hsplit]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨h₁, h₂, h₃⟩ := close_endpoints hd hs (hh k) hsmall i hleft hright hclose
  refine ⟨n, hnM, n, hn₀, le_rfl, h₁, h₂, h₃.trans_lt (?_ : 12 * (d : ℝ) * h k < _)⟩
  refine lt_of_lt_of_le ?_ (rate_ge hd k)
  have hrpos : 0 < scale d k := zero_lt_one.trans_le (scale_one_le d k)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  calc
    12 * (d : ℝ) * h k = (12 / 128 : ℝ) / scale d k := by
      change 12 * (d : ℝ) * ((1 / (128 * (d : ℝ))) / scale d k) = _
      field_simp
    _ < (1 / 4 : ℝ) / scale d k := div_lt_div_of_pos_right (by norm_num) hrpos
    _ = _ := div_div _ _ _

end WalkAngles
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_457525.main := by
  intro d hd ν _ hfinite hcent hnon Ω _ μ _ X hl hi
  obtain ⟨s, hs⟩ := hfinite
  let Y (t : Bool × ℕ) := (hl t).aemeasurable.mk (X t)
  have hY (t : Bool × ℕ) : Measurable (Y t) := (hl t).aemeasurable.measurable_mk
  have he (t : Bool × ℕ) : X t =ᵐ[μ] Y t := (hl t).aemeasurable.ae_eq_mk
  have hw := WalkAngles.measurable_walks hd (WalkAngles.coord_memLp hs) hcent hnon Y hY
    (fun t => (hl t).congr (he t).symm) (hi.congr he)
  filter_upwards [hw, ae_all_iff.mpr he] with ω hω hEq
  have hpos (b : Bool) (n : ℕ) :
      S_mo_457525.position Y b ω n = S_mo_457525.position X b ω n := by
    unfold S_mo_457525.position
    exact Finset.sum_congr rfl fun j _ => (hEq (b, j)).symm
  simpa only [hpos] using hω
