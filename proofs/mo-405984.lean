import OMAStatements.S_mo_405984

namespace OMA.S_mo_405984

open NumberField Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {P : Set (ι → ℝ)} {w v x : ι → ℝ}

lemma compareCells (hv : lowerBound P v) (hx : x ∈ cell P w) :
    w ⬝ᵥ x ≤ v ⬝ᵥ x ∧ (w ⬝ᵥ x = v ⬝ᵥ x → x ∈ cell P v) := by
  obtain ⟨c, hc, h0, rfl⟩ := PointedCone.mem_hull_set.1 hx
  have h a (ha : a ∈ c.support) : c a * (w ⬝ᵥ a) ≤ c a * (v ⬝ᵥ a) :=
    mul_le_mul_of_nonneg_left ((hc ha).2.trans_le (hv.2 a (hc ha).1)) (h0 a)
  simp only [Finsupp.sum, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  refine ⟨Finset.sum_le_sum h, fun e => sum_mem fun a ha => PointedCone.smul_mem _ (h0 a)
    (PointedCone.subset_hull ⟨(hc ha).1, ?_⟩)⟩
  exact (mul_left_cancel₀ (Finsupp.mem_support_iff.1 ha)
    ((Finset.sum_eq_sum_iff_of_le h).1 e a ha)).symm.trans (hc ha).2

lemma cone_positive (hp : ∀ a ∈ P, ∀ i, 0 < a i) (hx : x ∈ cell P w) :
    x = 0 ∨ ∀ i, 0 < x i := by
  obtain ⟨c, hc, h0, rfl⟩ := PointedCone.mem_hull_set.1 hx
  refine c.support.eq_empty_or_nonempty.imp (fun h => by simp [Finsupp.sum, h]) fun h i => ?_
  rw [Finsupp.sum, Finset.sum_apply]
  exact Finset.sum_pos (fun a ha => mul_pos ((h0 a).lt_of_ne' (Finsupp.mem_support_iff.1 ha))
    (hp a (hc ha).1 i)) h

def unitsOf (P : Set (ι → ℝ)) := {u ∈ P | u⁻¹ ∈ P}

lemma coordinate_bound (hw : 0 ≤ w) (hx : ∀ i, 0 < x i) {B : ℝ}
    (h : w ⬝ᵥ x ≤ B) (i : ι) : w i ≤ B / x i :=
  (le_div_iff₀ (hx i)).2 <| (Finset.single_le_sum (f := fun j => w j * x j)
    (fun j _ => mul_nonneg (hw j) (hx j).le) (Finset.mem_univ i)).trans h

variable (K : Type) [Field K] [NumberField K] [IsTotallyReal K]

lemma finite_below {w : InfinitePlace K → ℝ} (hw : ∀ i, 0 < w i) (B : ℝ) :
    {a ∈ positiveIntegers K | w ⬝ᵥ a ≤ B}.Finite := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => B / w i
  refine ((Embeddings.finite_of_norm_le K ℂ (B / w j)).image (embed K)).subset ?_
  rintro a ⟨⟨ha, c, hc, rfl⟩, hb⟩
  refine ⟨c, ⟨hc, fun φ => ?_⟩, rfl⟩
  exact (InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal (.mk φ)) c).symm.trans_le
    ((Real.norm_of_nonneg (ha _).le).trans_le
      ((coordinate_bound (fun k => (ha k).le) hw (dotProduct_comm w _ ▸ hb) _).trans (hj _)))

lemma square_unit (u : (𝓞 K)ˣ) :
    (fun i : InfinitePlace K => i (u : K) ^ 2) ∈ unitsOf (positiveIntegers K) := by
  have h (u : (𝓞 K)ˣ) : (fun i : InfinitePlace K => i (u : K) ^ 2) ∈ positiveIntegers K :=
    ⟨fun i => pow_pos (Units.pos_at_place u i) _, (u : K) ^ 2, u.val.isIntegral_coe.pow 2,
      funext fun i => by
        rw [← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal i), Real.norm_eq_abs, sq_abs]
        exact map_pow _ _ _⟩
  refine ⟨h u, ?_⟩
  convert h u⁻¹ using 1
  funext i
  simp [map_units_inv (algebraMap (𝓞 K) K)]

-- 若法向量在某处为零，取在其余各处收缩的单位的偶次幂即可违反支撑不等式。
lemma strict_bound {w : InfinitePlace K → ℝ}
    (hw : lowerBound (unitsOf (positiveIntegers K)) w) (i : InfinitePlace K) : 0 < w i := by
  refine (hw.1 i).lt_of_ne fun hi => ?_
  obtain ⟨u, hu⟩ := Units.dirichletUnitTheorem.exists_unit K i
  have hlim : Tendsto (fun n : ℕ => w ⬝ᵥ fun j => j ((u ^ n : (𝓞 K)ˣ) : K) ^ 2)
      atTop (𝓝 (∑ _j : InfinitePlace K, 0)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    by_cases h : j = i
    · simp [h, ← hi]
    have hp := Units.pos_at_place u j
    simpa [Units.coe_pow] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le
      ((Real.log_neg_iff hp).1 (hu j h))).pow 2).const_mul (w j)
  have := ge_of_tendsto' hlim fun n => hw.2 _ (square_unit K (u ^ n))
  norm_num at this

-- 凸几何部分只用到正格点乘法、离散性以及单位给出的严格正性。
structure LatticeData (P : Set (ι → ℝ)) : Prop where
  pos : ∀ a ∈ P, ∀ i, 0 < a i
  one : 1 ∈ P
  mul : ∀ {a b}, a ∈ P → b ∈ P → a * b ∈ P
  finite : ∀ {w : ι → ℝ}, (∀ i, 0 < w i) → ∀ B : ℝ, {a ∈ P | w ⬝ᵥ a ≤ B}.Finite
  strict : ∀ {w}, lowerBound (unitsOf P) w → ∀ i, 0 < w i

lemma lower_units (hw : lowerBound P w) : lowerBound (unitsOf P) w :=
  ⟨hw.1, fun a ha => hw.2 a ha.1⟩

lemma compact_bounds (P : Set (ι → ℝ)) (hx : ∀ i, 0 < x i) (B : ℝ) :
    IsCompact {w | lowerBound P w ∧ w ⬝ᵥ x ≤ B} := by
  refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun i => B / x i)).of_isClosed_subset ?_
    fun w hw => ⟨hw.1.1, coordinate_bound hw.1.1 hx hw.2⟩
  simp only [lowerBound, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_Ici.inter (isClosed_biInter fun _ _ => isClosed_le continuous_const
    (by fun_prop))).inter (isClosed_le (by fun_prop) continuous_const)

lemma least_point (D : LatticeData P) {S : Set (ι → ℝ)} (hs : S ⊆ P) (ho : 1 ∈ S)
    (hw : ∀ i, 0 < w i) : ∃ a ∈ S, ∀ b ∈ S, w ⬝ᵥ a ≤ w ⬝ᵥ b := by
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image {a ∈ S | w ⬝ᵥ a ≤ w ⬝ᵥ 1} (dotProduct w)
    ((D.finite hw _).subset fun _ h => ⟨hs h.1, h.2⟩) ⟨1, ho, le_rfl⟩
  exact ⟨a, ha.1, fun b hb => (le_total (w ⬝ᵥ b) (w ⬝ᵥ 1)).elim (fun h => hmin b ⟨hb, h⟩) ha.2.trans⟩

lemma feasible [Nonempty ι] (D : LatticeData P) : ∃ w, lowerBound P w := by
  obtain ⟨a, ha, hmin⟩ := least_point D Set.Subset.rfl D.one (w := 1) fun _ => zero_lt_one
  have h : 0 < (1 : ι → ℝ) ⬝ᵥ a :=
    Finset.sum_pos (fun i _ => mul_pos zero_lt_one (D.pos a ha i)) Finset.univ_nonempty
  refine ⟨((1 : ι → ℝ) ⬝ᵥ a)⁻¹ • 1, fun i => mul_nonneg (inv_pos.2 h).le zero_le_one,
    fun b hb => ?_⟩
  rw [smul_dotProduct, smul_eq_mul, le_inv_mul_iff₀ h, mul_one]
  exact hmin b hb

lemma best_bound [Nonempty ι] (D : LatticeData P) (hx : ∀ i, 0 < x i) :
    ∃ w, lowerBound P w ∧ ∀ v, lowerBound P v → w ⬝ᵥ x ≤ v ⬝ᵥ x := by
  obtain ⟨z, hz⟩ := feasible D
  obtain ⟨w, hw, hm⟩ := (compact_bounds P hx (z ⬝ᵥ x)).exists_isMinOn
    ⟨z, hz, le_rfl⟩ (f := fun v => v ⬝ᵥ x) (by fun_prop)
  exact ⟨w, hw.1, fun v hv => (le_total (v ⬝ᵥ x) (z ⬝ᵥ x)).elim (fun h => hm ⟨hv, h⟩) hw.2.trans⟩

-- 只需在有限个高度不超过 2 的点上控制扰动，其余点由逐坐标下界控制。
lemma tilt (D : LatticeData P) (hw : lowerBound P w) (d : ι → ℝ)
    (hd : ∀ a ∈ contacts P w, 0 ≤ d ⬝ᵥ a) :
    ∃ t : ℝ, 0 < t ∧ lowerBound P (w + t • d) ∧
      contacts P (w + t • d) = {a ∈ contacts P w | d ⬝ᵥ a = 0} := by
  have hp := D.strict (lower_units hw)
  have ev (c : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (h : c < f 0) : ∀ᶠ t in 𝓝[>] 0, c < f t :=
    ((hf.tendsto 0).eventually_const_lt h).filter_mono nhdsWithin_le_nhds
  have ef : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ {a ∈ P | w ⬝ᵥ a ≤ 2 ∧ 1 < w ⬝ᵥ a}, 1 < (w + t • d) ⬝ᵥ a :=
    ((D.finite hp 2).subset fun _ h => ⟨h.1, h.2.1⟩).eventually_all.2 fun a ha =>
      ev 1 _ (by fun_prop) (by simpa using ha.2.2)
  obtain ⟨t, ⟨hsmall, hfin⟩, ht : 0 < t⟩ := (((eventually_all.2 fun i =>
    ev (w i / 2) (fun t => (w + t • d) i) (by fun_prop) (by simpa using half_lt_self (hp i))).and
    ef).and self_mem_nhdsWithin).exists
  have large (a) (ha : a ∈ P) (h : 1 < w ⬝ᵥ a) : 1 < (w + t • d) ⬝ᵥ a := by
    by_cases h2 : w ⬝ᵥ a ≤ 2
    · exact hfin a ⟨ha, h2, h⟩
    have := dotProduct_le_dotProduct_of_nonneg_right (u := (2 : ℝ)⁻¹ • w) (v := w + t • d)
      (fun i => by simpa [div_eq_inv_mul] using (hsmall i).le) fun i => (D.pos a ha i).le
    rw [smul_dotProduct, smul_eq_mul] at this
    linarith
  refine ⟨t, ht, ⟨fun i => ((half_pos (hp i)).trans (hsmall i)).le, fun a ha => ?_⟩, ?_⟩
  · rcases (hw.2 a ha).eq_or_lt with h | h
    · simpa [add_dotProduct, ← h] using mul_nonneg ht.le (hd a ⟨ha, h.symm⟩)
    · exact (large a ha h).le
  · ext a
    refine ⟨fun ⟨ha, he⟩ => ?_, fun ⟨⟨ha, he⟩, hz⟩ => ⟨ha, by simp [add_dotProduct, he, hz]⟩⟩
    have ha1 := (not_lt.1 fun h => (large a ha h).ne' he).antisymm (hw.2 a ha)
    exact ⟨⟨ha, ha1⟩, by simpa [add_dotProduct, ha1, ht.ne'] using he⟩

lemma finite_contacts (D : LatticeData P) (hw : lowerBound P w) :
    (contacts P w).Finite :=
  (D.finite (D.strict (lower_units hw)) 1).subset fun _ h => ⟨h.1, h.2.le⟩

-- 在给定射线上最小化支撑函数。若归一化的点不在接触点凸包中，
-- 严格分离给出的方向就能降低目标值。
lemma cover [Nonempty ι] (D : LatticeData P) (hx : ∀ i, 0 < x i) :
    ∃ w, lowerBound P w ∧ x ∈ cell P w := by
  classical
  obtain ⟨w, hw, hm⟩ := best_bound D hx
  refine ⟨w, hw, ?_⟩
  have hp : 0 < w ⬝ᵥ x := Finset.sum_pos
    (fun i _ => mul_pos (D.strict (lower_units hw) i) (hx i)) Finset.univ_nonempty
  suffices h : (w ⬝ᵥ x)⁻¹ • x ∈ convexHull ℝ (contacts P w) from
    (PointedCone.smul_mem_iff (cell P w) (inv_pos.2 hp)).1
      (convexHull_min PointedCone.subset_hull (PointedCone.convex _) h)
  by_contra h
  obtain ⟨f, b, hf, hb⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) ((finite_contacts D hw).isClosed_convexHull ℝ) h
  obtain ⟨z, hz⟩ := (dotProductEquiv ℝ ι).surjective f.toLinearMap
  have he (a) : (z - b • w) ⬝ᵥ a = f a - b * w ⬝ᵥ a := by
    simp [sub_dotProduct, ← show z ⬝ᵥ a = f a from LinearMap.congr_fun hz a]
  obtain ⟨t, ht, ht', -⟩ := tilt D hw (z - b • w) fun a ha => by
    rw [he, ha.2, mul_one]
    exact sub_nonneg.2 (hb a (subset_convexHull ℝ _ ha)).le
  have hneg : (z - b • w) ⬝ᵥ x < 0 := by
    rw [map_smul, smul_eq_mul, inv_mul_lt_iff₀ hp, mul_comm] at hf
    rw [he]
    exact sub_neg.2 hf
  have hmin := hm _ ht'
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at hmin
  exact hmin.not_gt (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht hneg))

lemma exposed_face (D : LatticeData P) (hw : lowerBound P w)
    (d : ι → ℝ) (hd : ∀ a ∈ cell P w, 0 ≤ d ⬝ᵥ a) :
    ∃ v, lowerBound P v ∧ ∀ x, x ∈ cell P v ↔ x ∈ cell P w ∧ d ⬝ᵥ x = 0 := by
  obtain ⟨t, ht, hv, he⟩ := tilt D hw d fun a ha => hd a (PointedCone.subset_hull ha)
  refine ⟨_, hv, fun x => ⟨fun hx => ?_, fun hx =>
    (compareCells hv hx.1).2 (by simp [add_dotProduct, hx.2])⟩⟩
  have hx' : x ∈ cell P w := Submodule.span_mono (he.subset.trans (Set.sep_subset _ _)) hx
  exact ⟨hx', by simpa [add_dotProduct, ht.ne'] using
    (compareCells hw hx).1.antisymm (compareCells hv hx').1⟩

-- 一族支撑法向量若在某一正点上有统一的高度上界，
-- 则由紧性可对每个坐标同时给出严格正的下界。
lemma common_floor (D : LatticeData P) (hx : ∀ i, 0 < x i) (B : ℝ) :
    ∃ y : ι → ℝ, (∀ i, 0 < y i) ∧
      ∀ w, lowerBound (unitsOf P) w → w ⬝ᵥ x ≤ B → y ≤ w := by
  rcases Set.eq_empty_or_nonempty {w | lowerBound (unitsOf P) w ∧ w ⬝ᵥ x ≤ B} with hs | hs
  · exact ⟨1, fun _ => zero_lt_one, fun w hw hb => False.elim (hs.subset ⟨hw, hb⟩)⟩
  choose z hz hm using fun i : ι =>
    (compact_bounds (unitsOf P) hx B).exists_isMinOn hs (continuous_apply i).continuousOn
  exact ⟨fun i => z i i, fun i => D.strict (hz i).1 i, fun w hw hb i => hm i ⟨hw, hb⟩⟩

lemma local_finite [Nonempty ι] (D : LatticeData P) (hx : ∀ i, 0 < x i) :
    ∃ F : Set (ι → ℝ), F.Finite ∧
      ∀ᶠ y in 𝓝 x, ∀ w, lowerBound P w → y ∈ cell P w → contacts P w ⊆ F := by
  obtain ⟨z, hz⟩ := feasible D
  obtain ⟨q, hq, hf⟩ := common_floor D hx (4 * (z ⬝ᵥ x))
  refine ⟨_, D.finite hq 1, ?_⟩
  filter_upwards [eventually_all.2 fun i => (continuous_apply i).continuousAt
    (Ioo_mem_nhds (half_lt_self (hx i)) (by linarith [hx i] : x i < 2 * x i))] with y hy w hw hcell a ha
  have h₁ := dotProduct_le_dotProduct_of_nonneg_left (show x ≤ (2 : ℝ) • y from fun i => by
    change x i ≤ 2 * y i; linarith [(hy i).1]) hw.1
  have h₂ := dotProduct_le_dotProduct_of_nonneg_left
    (show y ≤ (2 : ℝ) • x from fun i => (hy i).2.le) hz.1
  rw [dotProduct_smul, smul_eq_mul] at h₁ h₂
  exact ⟨ha.1, (dotProduct_le_dotProduct_of_nonneg_right
    (hf w (lower_units hw) (by linarith [(compareCells hz hcell).1]))
    fun i => (D.pos a ha.1 i).le).trans ha.2.le⟩

lemma shift_dot (w u a : ι → ℝ) : (w * u) ⬝ᵥ a = w ⬝ᵥ (u * a) :=
  Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

lemma shift_bound (D : LatticeData P) (hw : lowerBound P w) {u} (hu : u ∈ P) :
    lowerBound P (w * u) :=
  ⟨fun i => mul_nonneg (hw.1 i) (D.pos _ hu i).le, fun _ ha =>
    shift_dot w u _ ▸ hw.2 _ (D.mul hu ha)⟩

lemma shift_cell (D : LatticeData P) {u} (hu : u ∈ P) (hx : x ∈ cell P (w * u)) :
    u * x ∈ cell P w :=
  Submodule.span_le (p := (cell P w).comap (LinearMap.mulLeft ℝ u)).2
    (fun a ha => PointedCone.subset_hull ⟨D.mul hu ha.1, (shift_dot w u a).symm.trans ha.2⟩) hx

lemma equivariant (D : LatticeData P) (w : ι → ℝ) {u} (hu : u ∈ unitsOf P)
    (x : ι → ℝ) : x ∈ cell P (w * u) ↔ u * x ∈ cell P w := by
  refine ⟨shift_cell D hu.1, fun h => ?_⟩
  have hi : u⁻¹ * u = 1 := funext fun i => inv_mul_cancel₀ (D.pos _ hu.1 i).ne'
  rw [← one_mul x, ← hi, mul_assoc]
  exact shift_cell D hu.2 (by rwa [mul_assoc, mul_comm u u⁻¹, hi, mul_one])

-- 在单位轨道中选使坐标和最小的法向量。将其除以坐标和后，
-- 所有单位的高度仍至少为 1，因而可使用同一个坐标下界。
lemma finite_representatives (D : LatticeData P) :
    ∃ F : Set (ι → ℝ), F.Finite ∧ F ⊆ P ∧
      ∀ w, lowerBound P w → ∃ u ∈ unitsOf P, contacts P (w * u) ⊆ F := by
  obtain ⟨q, hq, hf⟩ := common_floor D (x := 1) (fun _ => zero_lt_one) 1
  refine ⟨_, D.finite hq 1, fun _ h => h.1, fun w hw => ?_⟩
  obtain ⟨u, hu, hmin⟩ := least_point D (S := unitsOf P) (fun _ h => h.1)
    ⟨D.one, by simpa using D.one⟩ (D.strict (lower_units hw))
  have h1 := hw.2 u hu.1
  have ht := zero_lt_one.trans_le h1
  have hn := (shift_bound D hw hu.1).1
  have hz : lowerBound (unitsOf P) ((w ⬝ᵥ u)⁻¹ • (w * u)) := by
    refine ⟨fun i => mul_nonneg (inv_pos.2 ht).le (hn i), fun a ha => ?_⟩
    rw [smul_dotProduct, smul_eq_mul, le_inv_mul_iff₀ ht, mul_one, shift_dot]
    exact hmin _ ⟨D.mul hu.1 ha.1, by rw [mul_inv]; exact D.mul hu.2 ha.2⟩
  refine ⟨u, hu, fun a ha => ⟨ha.1, (dotProduct_le_dotProduct_of_nonneg_right
    ((hf _ hz ?_).trans fun i => mul_le_of_le_one_left (hn i) (inv_le_one_of_one_le₀ h1))
    fun i => (D.pos _ ha.1 i).le).trans ha.2.le⟩⟩
  rw [smul_dotProduct, smul_eq_mul, shift_dot, mul_one, inv_mul_cancel₀ ht.ne']

end OMA.S_mo_405984

open OMA.S_mo_405984 in
theorem OMA.solution : type_of% @OMA.S_mo_405984.main := by
  intro K _ _ _
  have D : LatticeData (positiveIntegers K) :=
    ⟨fun _ h => h.1, ⟨fun _ => zero_lt_one, 1, isIntegral_one, funext fun _ => map_one _⟩,
      fun ⟨ha, c, hc, e⟩ ⟨hb, d, hd, f⟩ => ⟨fun i => mul_pos (ha i) (hb i), c * d, hc.mul hd,
        e ▸ f ▸ funext fun _ => map_mul _ c d⟩,
      finite_below K, strict_bound K⟩
  refine ⟨fun _ hw => ⟨finite_contacts D hw, fun _ => cone_positive D.pos⟩, fun _ => cover D,
    fun _ _ hw hv _ hx => ⟨(compareCells hv hx).1,
      fun h => (compareCells hv hx).1.antisymm (compareCells hw h).1, (compareCells hv hx).2⟩,
    fun _ => exposed_face D, fun _ => local_finite D,
    fun _ hw _ hu => ⟨shift_bound D hw hu.1, equivariant D _ hu⟩, finite_representatives D⟩
