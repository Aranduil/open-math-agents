import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
# Coarse multiplicity of tree-like Katz-Tao families

Take one tube for each cell of the tree at the scale `ρ = δ ^ σ`. `coarse_class` shows that these tubes, with thickness
`4 ρ`, are a tree-like Katz-Tao family. Their shading is the union of the grid cubes that the thin shadings of
the cell meet, and `cubes` shows that it is dense. `coarse_key` applies the estimate at the scale `4 ρ`. If each point
has more than `δ ^ (-ε₁)` separated tubes near it, the coarse tubes have a union that is too small.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1

open MeasureTheory Metric Module
open OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1 (mem_tube near_of_floor piece tube_vol small_pow fin_facts mass_real kt_use)
open OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1 (dbl)

/-- A long thin convex neighbourhood of a unit segment, symmetric about the origin. -/
theorem slab {v : (EuclideanSpace ℝ (Fin 3))} (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ K : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ K ∧ (∀ x ∈ K, -x ∈ K) ∧ volume K ≤ ENNReal.ofReal (160 * s ^ 2) ∧
      ∀ (l : ℝ) (y : (EuclideanSpace ℝ (Fin 3))), -1 ≤ l → l ≤ 1 → ‖y - l • v‖ < s → y ∈ K := by
  refine ⟨{y | ∃ l : ℝ, -1 ≤ l ∧ l ≤ 1 ∧ y - l • v ∈ ball (0 : (EuclideanSpace ℝ (Fin 3))) s}, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨l, l0, l1, hl⟩ z ⟨m, m0, m1, hm⟩ a b ha hb hab
    refine ⟨a * l + b * m, by nlinarith, by nlinarith, ?_⟩
    have h := convex_ball (0 : (EuclideanSpace ℝ (Fin 3))) s hl hm ha hb hab
    have e : a • y + b • z - (a * l + b * m) • v = a • (y - l • v) + b • (z - m • v) := by module
    rw [e]
    exact h
  · rintro y ⟨l, l0, l1, hl⟩
    refine ⟨-l, by linarith, by linarith, ?_⟩
    have e : -y - (-l) • v = -(y - l • v) := by module
    rw [e, mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
    exact hl
  · have hsub : {y | ∃ l : ℝ, -1 ≤ l ∧ l ≤ 1 ∧ y - l • v ∈ ball (0 : (EuclideanSpace ℝ (Fin 3))) s} ⊆
        thickening s (affineSegment ℝ (-v) (-v + v)) ∪ thickening s (affineSegment ℝ 0 (0 + v)) := by
      rintro y ⟨l, l0, l1, hl⟩
      rw [mem_ball_zero_iff] at hl
      rcases le_total 0 l with h | h
      · refine Or.inr (mem_tube.mpr ⟨l, h, l1, ?_⟩)
        rwa [zero_add]
      · refine Or.inl (mem_tube.mpr ⟨l + 1, by linarith, by linarith, ?_⟩)
        have e : y - (-v + (l + 1) • v) = y - l • v := by module
        rwa [e]
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add (tube_vol _ v hv hs hs1) (tube_vol _ v hv hs hs1)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · intro l y l0 l1 h
    exact ⟨l, l0, l1, mem_ball_zero_iff.mpr h⟩

theorem reps {α β : Type*} (V : Finset α) (f : α → β) : ∃ R ⊆ V, (∀ v ∈ V, ∃ t ∈ R, f t = f v) ∧
    ∀ a ∈ R, ∀ b ∈ R, f a = f b → a = b := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | insert a V ha ih =>
    obtain ⟨R, h1, h2, h3⟩ := ih
    by_cases h : ∃ t ∈ R, f t = f a
    · refine ⟨R, h1.trans (Finset.subset_insert _ _), ?_, h3⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact h
      · exact h2 v hv
    · push Not at h
      refine ⟨insert a R, Finset.insert_subset_insert _ h1, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact ⟨v, Finset.mem_insert_self _ _, rfl⟩
        · obtain ⟨t, ht, e⟩ := h2 v hv
          exact ⟨t, Finset.mem_insert_of_mem ht, e⟩
      · intro x hx y hy e
        rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
        · rfl
        · exact absurd e.symm (h y hy')
        · exact absurd e (h x hx')
        · exact h3 x hx' y hy' e

theorem fl_meas (r : ℝ) : Measurable fun (x : (EuclideanSpace ℝ (Fin 3))) (i : Fin 3) => ⌊x i / (r / 2)⌋ := by
  refine measurable_pi_iff.mpr fun i => Int.measurable_floor.comp ?_
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).div_const _

/-- A grid cube contains a ball of radius `r / 4`. -/
theorem cube_vol {r : ℝ} (hr : 0 < r) (q : Fin 3 → ℤ) :
    ENNReal.ofReal (r ^ 3 / 16) ≤ volume {x : (EuclideanSpace ℝ (Fin 3)) | (fun i => ⌊x i / (r / 2)⌋) = q} := by
  obtain ⟨z, hz⟩ : ∃ z : (EuclideanSpace ℝ (Fin 3)), ∀ i, z i = ((q i : ℝ) + 1 / 2) * (r / 2) :=
    ⟨WithLp.toLp 2 fun i => ((q i : ℝ) + 1 / 2) * (r / 2), fun _ => rfl⟩
  have h : ball z (r / 4) ⊆ {x : (EuclideanSpace ℝ (Fin 3)) | (fun i => ⌊x i / (r / 2)⌋) = q} := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    refine funext fun i => ?_
    have h1 := (PiLp.norm_apply_le (x - z) i).trans_lt hx
    rw [PiLp.sub_apply, Real.norm_eq_abs, hz, abs_lt] at h1
    rw [Int.floor_eq_iff, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> nlinarith [h1.1, h1.2]
  refine le_trans ?_ (measure_mono h)
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 0 < r ^ 3 := by positivity
  nlinarith [Real.pi_gt_three, mul_lt_mul_of_pos_left Real.pi_gt_three h3]

/-- The part of a thin tube in one grid cube. -/
theorem tube_cube {d r : ℝ} (hd : 0 < d) (hdr : d ≤ r) {a v : (EuclideanSpace ℝ (Fin 3))} (hv : ‖v‖ = 1) (q : Fin 3 → ℤ) :
    volume (thickening d (affineSegment ℝ a (a + v)) ∩ {x : (EuclideanSpace ℝ (Fin 3)) | (fun i => ⌊x i / (r / 2)⌋) = q}) ≤
      ENNReal.ofReal (280 * d ^ 2 * r) := by
  have hr : 0 < r := hd.trans_le hdr
  rcases Set.eq_empty_or_nonempty
    (thickening d (affineSegment ℝ a (a + v)) ∩ {x : (EuclideanSpace ℝ (Fin 3)) | (fun i => ⌊x i / (r / 2)⌋) = q}) with h | ⟨x₀, h1, h2⟩
  · rw [h, measure_empty]; simp
  · obtain ⟨t₀, _, _, k0⟩ := mem_tube.mp h1
    refine (piece a v hv (L := 2 * (r + 2 * d)) (t0 := t₀ - (r + 2 * d)) hd (by positivity) _ ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · rintro x ⟨g1, g2⟩
      obtain ⟨t, _, _, k1⟩ := mem_tube.mp g1
      have h3 : ‖x - x₀‖ ≤ r := near_of_floor hr fun i => (congrFun h2 i).trans (congrFun g2 i).symm
      have e : (t - t₀) • v = (x - x₀) - (x - (a + t • v)) + (x₀ - (a + t₀ • v)) := by module
      have h4 : |t - t₀| ≤ r + 2 * d := by
        have := congrArg norm e
        rw [norm_smul, hv, mul_one, Real.norm_eq_abs] at this
        rw [this]
        have m1 := norm_add_le ((x - x₀) - (x - (a + t • v))) (x₀ - (a + t₀ • v))
        have m2 := norm_sub_le (x - x₀) (x - (a + t • v))
        linarith
      rw [abs_le] at h4
      exact ⟨t, by linarith, by linarith, k1⟩
    · have : 0 < d ^ 2 := by positivity
      nlinarith

/-- A thin tube takes a small part of a union of grid cubes. -/
theorem cubes {d r : ℝ} (hd : 0 < d) (hdr : d ≤ r) (hr1 : r ≤ 1) {a v : (EuclideanSpace ℝ (Fin 3))} (hv : ‖v‖ = 1) (ha : ‖a‖ ≤ 3)
    (A S : Set (EuclideanSpace ℝ (Fin 3))) (hA : A ⊆ thickening d (affineSegment ℝ a (a + v))) (hS : volume S ≠ ⊤)
    (hAS : ∀ y ∈ A, ∀ x : (EuclideanSpace ℝ (Fin 3)), (∀ i, ⌊y i / (r / 2)⌋ = ⌊x i / (r / 2)⌋) → x ∈ S) :
    volume.real A * r ^ 2 ≤ 4480 * d ^ 2 * volume.real S := by
  classical
  have hr : 0 < r := hd.trans_le hdr
  obtain ⟨fl, hfl⟩ : ∃ fl : (EuclideanSpace ℝ (Fin 3)) → Fin 3 → ℤ, fl = fun x i => ⌊x i / (r / 2)⌋ := ⟨_, rfl⟩
  have hbd : (fl '' A).Finite := by
    refine Set.Finite.subset (Fintype.piFinset fun _ : Fin 3 => Finset.Icc ⌊-(5 : ℝ) / (r / 2)⌋ ⌊(5 : ℝ) / (r / 2)⌋).finite_toSet ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    obtain ⟨t, t0, t1, ht⟩ := mem_tube.mp (hA hx)
    have h1 : ‖x‖ ≤ 5 := by
      have e : x = (x - (a + t • v)) + a + t • v := by module
      have n1 := norm_add₃_le (a := x - (a + t • v)) (b := a) (c := t • v)
      rw [← e, norm_smul, hv, Real.norm_of_nonneg t0] at n1
      linarith
    have h2 := (PiLp.norm_apply_le x i).trans h1
    rw [Real.norm_eq_abs, abs_le] at h2
    rw [hfl, Finset.mem_Icc]
    exact ⟨Int.floor_le_floor (div_le_div_of_nonneg_right h2.1 (by positivity)),
      Int.floor_le_floor (div_le_div_of_nonneg_right h2.2 (by positivity))⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin 3 → ℤ), I = hbd.toFinset := ⟨_, rfl⟩
  have hmI : ∀ q, q ∈ I ↔ ∃ y ∈ A, fl y = q := fun q => by rw [hI, Set.Finite.mem_toFinset]; rfl
  have hQm : ∀ q, MeasurableSet {x : (EuclideanSpace ℝ (Fin 3)) | fl x = q} := fun q => by
    rw [hfl]; exact fl_meas r (measurableSet_singleton q)
  have hsub : (⋃ q ∈ I, {x : (EuclideanSpace ℝ (Fin 3)) | fl x = q}) ⊆ S := by
    refine Set.iUnion₂_subset fun q hq x hx => ?_
    obtain ⟨y, hy, e⟩ := (hmI q).mp hq
    refine hAS y hy x fun i => ?_
    have : fl y = fl x := e.trans (Eq.symm hx)
    rw [hfl] at this
    exact congrFun this i
  have hQf : ∀ q ∈ I, volume {x : (EuclideanSpace ℝ (Fin 3)) | fl x = q} ≠ ⊤ := fun q hq =>
    measure_ne_top_of_subset ((Set.subset_biUnion_of_mem (u := fun q => {x : (EuclideanSpace ℝ (Fin 3)) | fl x = q}) hq).trans hsub) hS
  have h1 : (I.card : ℝ) * (r ^ 3 / 16) ≤ volume.real S := by
    refine le_trans ?_ (measureReal_mono hsub hS)
    rw [measureReal_biUnion_finset (f := fun q => {x : (EuclideanSpace ℝ (Fin 3)) | fl x = q}) (fun q _ q' _ hne => Set.disjoint_left.mpr fun x hx hx' =>
      hne (Eq.trans (Eq.symm hx) hx')) (fun q _ => hQm q) (fun q hq => hQf q hq), ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun q hq => ?_
    have := cube_vol hr q
    rw [ENNReal.ofReal_le_iff_le_toReal (by have := hQf q hq; rwa [hfl] at this)] at this
    rw [hfl]
    exact this
  have h2 : volume.real A ≤ I.card * (280 * d ^ 2 * r) := by
    have hc : A ⊆ ⋃ q ∈ I, (thickening d (affineSegment ℝ a (a + v)) ∩ {x : (EuclideanSpace ℝ (Fin 3)) | fl x = q}) := fun x hx =>
      Set.mem_iUnion₂.mpr ⟨fl x, (hmI _).mpr ⟨x, hx, rfl⟩, hA hx, rfl⟩
    have h3 : volume A ≤ ENNReal.ofReal (I.card * (280 * d ^ 2 * r)) := by
      refine (measure_mono hc).trans ((measure_biUnion_finset_le _ _).trans ?_)
      refine (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal (280 * d ^ 2 * r)) fun q _ => ?_).trans ?_
      · rw [hfl]; exact tube_cube hd hdr hv q
      · rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3
  have hr2 : 0 < r ^ 2 := by positivity
  calc volume.real A * r ^ 2 ≤ (I.card * (280 * d ^ 2 * r)) * r ^ 2 := by gcongr
    _ = 4480 * d ^ 2 * (I.card * (r ^ 3 / 16)) := by ring
    _ ≤ _ := by gcongr

/-- Upper bound for the number of tubes near one tube. -/
theorem near_card {d D ζ : ℝ} (hd : 0 < d) (hD : 0 < D) (hD1 : D ≤ 1) (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
    (hKT : ∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening d (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) * d ^ 2)
        ≤ ENNReal.ofReal (d ^ (-ζ)) * volume K)
    (v : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) (hv : ‖v.2‖ = 1) (T : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (hT : T ⊆ V) {s : ℝ} (hs : d + s + s ≤ D)
    (hTs : ∀ w ∈ T, ‖w - v‖ ≤ s) : (T.card : ℝ) * d ^ 2 ≤ d ^ (-ζ) * (160 * D ^ 2) := by
  obtain ⟨L, l1, l2, l3, l4⟩ := slab hv hD hD1
  refine kt_use (Real.rpow_pos_of_pos hd (-ζ)).le (by positivity) hKT hT v.1 L l1 l2 l3 ?_
  intro w hw y hy
  have e2 := hTs w hw
  have e3 : ‖w.1 - v.1‖ ≤ s := (norm_fst_le (w - v)).trans e2
  have e4 : ‖w.2 - v.2‖ ≤ s := (norm_snd_le (w - v)).trans e2
  obtain ⟨a, a0, a1, ha⟩ := mem_tube.mp hy
  refine l4 a (y - v.1) (by linarith) a1 ?_
  have e : y - v.1 - a • v.2 = (y - (w.1 + a • w.2)) + (w.1 - v.1) + a • (w.2 - v.2) := by module
  have n1 : ‖a • (w.2 - v.2)‖ ≤ 1 * s := by
    rw [norm_smul, Real.norm_of_nonneg a0]; gcongr
  rw [e]
  have m1 := norm_add₃_le (a := y - (w.1 + a • w.2)) (b := w.1 - v.1) (c := a • (w.2 - v.2))
  linarith

/-- One tube for each cell of the tree gives a family of the same class at a coarse scale. -/
theorem coarse_class {d r s D ζ ζ' : ℝ} {J : ℕ} (hd : 0 < d) (hd1 : d ≤ 1) (hdr : d ≤ r) (hs : s = (1 / 2) ^ J)
    (hsr : s < r) (hrs : r ≤ 2 * s) (hD : D = 4 * r) (hD1 : D ≤ 1) (hζ' : 0 < ζ')
    (hz : D ^ ζ' * 160 ≤ d ^ ζ * d ^ ζ) (V R : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
    (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))) (hu : ‖u‖ = 1)
    (hV : ∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3)
    (hKT : ∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening d (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) * d ^ 2)
        ≤ ENNReal.ofReal (d ^ (-ζ)) * volume K)
    (t1 : ∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w)
    (t2 : ∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j)
    (t3 : ∀ j, ∀ v ∈ V, d ^ ζ * ((1 / 2) ^ j / d) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ))
    (hRV : R ⊆ V) (hR1 : ∀ v ∈ V, ∃ t ∈ R, c J t = c J v) (hR2 : ∀ a ∈ R, ∀ b ∈ R, c J a = c J b → a = b) :
    (fun ζ δ V =>
    ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ)
          * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) ζ' D R := by
  classical
  have hs0 : 0 < s := by rw [hs]; positivity
  have hr : 0 < r := hs0.trans hsr
  have hD0 : 0 < D := by rw [hD]; positivity
  have hZ : 0 < d ^ ζ := Real.rpow_pos_of_pos hd _
  have hZ' : 0 < d ^ (-ζ) := Real.rpow_pos_of_pos hd _
  have hZZ : d ^ ζ * d ^ (-ζ) = 1 := by rw [← Real.rpow_add hd, add_neg_cancel, Real.rpow_zero]
  let T : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) := fun t => V.filter fun w => c J w = c J t
  have hTc : ∀ t ∈ V, d ^ ζ * (s / d) ^ 2 ≤ ((T t).card : ℝ) := by
    intro t ht
    have := t3 J t ht
    rw [← hs] at this
    refine this.trans (le_of_eq ?_)
    rw [← Set.ncard_coe_finset]
    congr 2
    ext z
    simp [T]
  have hTn : ∀ t ∈ V, ∀ w ∈ T t, w ∈ V ∧ ‖w - t‖ ≤ s := by
    intro t ht w hw
    obtain ⟨w1, w2⟩ := Finset.mem_filter.mp hw
    refine ⟨w1, ?_⟩
    rw [hs]
    exact t2 J t ht w w1 w2.symm
  have hdisj : ∀ A : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), A ⊆ R → Set.PairwiseDisjoint (↑A) T := by
    intro A hA a ha b hb hne
    refine Finset.disjoint_left.mpr fun w hw hw' => hne ?_
    exact hR2 a (hA ha) b (hA hb) ((Finset.mem_filter.mp hw).2.symm.trans (Finset.mem_filter.mp hw').2)
  have hnest : ∀ i j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c (j + i) v = c (j + i) w → c j v = c j w := by
    intro i j
    induction i with
    | zero => intro v _ w _ h; exact h
    | succ i ih => intro v hv w hw h; exact ih v hv w hw (t1 _ v hv w hw h)
  refine ⟨u, c, hu, fun v hv => hV v (hRV hv), ?_, fun j v hv w hw => t1 j v (hRV hv) w (hRV hw),
    fun j v hv w hw => t2 j v (hRV hv) w (hRV hw), ?_⟩
  · intro p K k1 k2
    obtain ⟨A, hA⟩ : ∃ A, A = R.filter fun t => ∀ x ∈ thickening D (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K :=
      ⟨_, rfl⟩
    have eA : {t | t ∈ R ∧ ∀ x ∈ thickening D (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K} = ↑A := by
      rw [hA]; ext t; simp
    have hAR : A ⊆ R := by rw [hA]; exact Finset.filter_subset _ _
    rw [eA, Set.ncard_coe_finset]
    obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ({t | t ∈ V ∧ ∀ x ∈ thickening d (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) :=
      ⟨_, rfl⟩
    have key := hKT p K k1 k2
    rw [← hn] at key
    have h1 : ((A.biUnion T).card : ℝ) ≤ n := by
      rw [hn, ← Set.ncard_coe_finset]
      refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (V.finite_toSet.subset fun t ht => ht.1))
      intro w hw
      obtain ⟨t, ht, hwt⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hw)
      obtain ⟨w1, w2⟩ := hTn t (hRV (hAR ht)) w hwt
      refine ⟨w1, fun x hx => ?_⟩
      rw [hA] at ht
      refine (Finset.mem_filter.mp ht).2 x ?_
      obtain ⟨a, a0, a1, ha⟩ := mem_tube.mp hx
      refine mem_tube.mpr ⟨a, a0, a1, ?_⟩
      have e3 : ‖w.1 - t.1‖ ≤ s := (norm_fst_le (w - t)).trans w2
      have e4 : ‖w.2 - t.2‖ ≤ s := (norm_snd_le (w - t)).trans w2
      have e : x - (t.1 + a • t.2) = (x - (w.1 + a • w.2)) + (w.1 - t.1) + a • (w.2 - t.2) := by module
      have n1 : ‖a • (w.2 - t.2)‖ ≤ 1 * s := by
        rw [norm_smul, Real.norm_of_nonneg a0]; gcongr
      rw [e]
      have m1 := norm_add₃_le (a := x - (w.1 + a • w.2)) (b := w.1 - t.1) (c := a • (w.2 - t.2))
      linarith
    have h2 : (A.card : ℝ) * (d ^ ζ * (s / d) ^ 2) ≤ n := by
      refine le_trans ?_ h1
      rw [Finset.card_biUnion (hdisj A hAR)]
      push_cast
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun t ht => hTc t (hRV (hAR ht))
    have h3 : (A.card : ℝ) * D ^ 2 ≤ 64 * d ^ (-ζ) * (n * d ^ 2) := by
      have h4 : (A.card : ℝ) * s ^ 2 ≤ d ^ (-ζ) * (n * d ^ 2) := by
        calc (A.card : ℝ) * s ^ 2 = (d ^ ζ * d ^ (-ζ)) * ((A.card : ℝ) * s ^ 2) := by rw [hZZ, one_mul]
          _ = d ^ (-ζ) * (((A.card : ℝ) * (d ^ ζ * (s / d) ^ 2)) * d ^ 2) := by field_simp
          _ ≤ _ := by gcongr
      have h5 : D ^ 2 ≤ 64 * s ^ 2 := by rw [hD]; nlinarith
      have h6 : (A.card : ℝ) * D ^ 2 ≤ (A.card : ℝ) * (64 * s ^ 2) := by gcongr
      linarith
    have h7 : 64 * d ^ (-ζ) * d ^ (-ζ) ≤ D ^ (-ζ') := by
      have p1 : 0 < D ^ ζ' := Real.rpow_pos_of_pos hD0 _
      rw [Real.rpow_neg hD0.le, ← one_div, le_div_iff₀ p1]
      calc 64 * d ^ (-ζ) * d ^ (-ζ) * D ^ ζ' ≤ (d ^ (-ζ) * d ^ (-ζ)) * (D ^ ζ' * 160) := by
            have : 0 < d ^ (-ζ) * d ^ (-ζ) * D ^ ζ' := by positivity
            linarith
        _ ≤ (d ^ (-ζ) * d ^ (-ζ)) * (d ^ ζ * d ^ ζ) := by gcongr
        _ = (d ^ ζ * d ^ (-ζ)) * (d ^ ζ * d ^ (-ζ)) := by ring
        _ = 1 := by rw [hZZ, one_mul]
    calc _ ≤ ENNReal.ofReal (64 * d ^ (-ζ) * (n * d ^ 2)) := ENNReal.ofReal_le_ofReal h3
      _ = ENNReal.ofReal (64 * d ^ (-ζ)) * ENNReal.ofReal (n * d ^ 2) := ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (64 * d ^ (-ζ)) * (ENNReal.ofReal (d ^ (-ζ)) * volume K) := by gcongr
      _ = ENNReal.ofReal (64 * d ^ (-ζ) * d ^ (-ζ)) * volume K := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by gcongr
  · intro j t ht
    obtain ⟨B, hB⟩ : ∃ B, B = R.filter fun w => c j w = c j t := ⟨_, rfl⟩
    have eB : {w | w ∈ R ∧ c j w = c j t} = ↑B := by rw [hB]; ext w; simp
    rw [eB, Set.ncard_coe_finset]
    have hj0 : (0 : ℝ) < (1 / 2) ^ j := by positivity
    have q1 : D ^ ζ' ≤ 1 := Real.rpow_le_one hD0.le hD1 hζ'.le
    have q0 : 0 < D ^ ζ' := Real.rpow_pos_of_pos hD0 _
    rcases le_total J j with hJ | hJ
    · have h1 : (1 / 2 : ℝ) ^ j ≤ s := by
        rw [hs]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ
      have h2 : (1 / 2 : ℝ) ^ j / D ≤ 1 := by rw [div_le_one hD0]; linarith
      have h3 : (1 : ℝ) ≤ B.card := by
        have : 0 < B.card := Finset.card_pos.mpr ⟨t, by rw [hB]; exact Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
        exact_mod_cast this
      have h4 : ((1 / 2 : ℝ) ^ j / D) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h2
      calc _ ≤ (1 : ℝ) * 1 := by gcongr
        _ ≤ _ := by rw [one_mul]; exact h3
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hJ
      have h1 := t3 j t (hRV ht)
      have h2 : ({w | w ∈ V ∧ c j w = c j t}.ncard : ℝ) ≤ ((B.biUnion T).card : ℝ) := by
        rw [← Set.ncard_coe_finset]
        refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (Finset.finite_toSet _))
        rintro w ⟨w1, w2⟩
        obtain ⟨a, ha, e⟩ := hR1 w w1
        rw [Finset.mem_coe, Finset.mem_biUnion]
        refine ⟨a, ?_, Finset.mem_filter.mpr ⟨w1, e.symm⟩⟩
        rw [hB]
        exact Finset.mem_filter.mpr ⟨ha, (hnest i j a (hRV ha) w w1 e).trans w2⟩
      have hBR : B ⊆ R := by rw [hB]; exact Finset.filter_subset _ _
      rw [Finset.card_biUnion (hdisj B hBR)] at h2
      push_cast at h2
      have h3 : (∑ a ∈ B, ((T a).card : ℝ)) * d ^ 2 ≤ B.card * (d ^ (-ζ) * (160 * D ^ 2)) := by
        rw [Finset.sum_mul, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun a ha => ?_
        have haV := hRV (hBR ha)
        exact near_card hd hD0 hD1 V hKT a (hV a haV).1 (T a) (Finset.filter_subset _ _) (s := s)
          (by rw [hD]; linarith) fun w hw => (hTn a haV w hw).2
      have h4 : d ^ ζ * ((1 / 2) ^ j) ^ 2 ≤ B.card * (d ^ (-ζ) * (160 * D ^ 2)) := by
        calc _ = d ^ ζ * ((1 / 2) ^ j / d) ^ 2 * d ^ 2 := by field_simp
          _ ≤ (∑ a ∈ B, ((T a).card : ℝ)) * d ^ 2 := by gcongr; exact h1.trans h2
          _ ≤ _ := h3
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have h5 : (D ^ ζ' * 160) * ((1 / 2 : ℝ) ^ j) ^ 2 ≤ 160 * (B.card * D ^ 2) := by
        calc _ ≤ (d ^ ζ * d ^ ζ) * ((1 / 2 : ℝ) ^ j) ^ 2 := by gcongr
          _ = d ^ ζ * (d ^ ζ * ((1 / 2) ^ j) ^ 2) := by ring
          _ ≤ d ^ ζ * (B.card * (d ^ (-ζ) * (160 * D ^ 2))) := by gcongr
          _ = (d ^ ζ * d ^ (-ζ)) * (160 * (B.card * D ^ 2)) := by ring
          _ = _ := by rw [hZZ, one_mul]
      linarith

set_option maxHeartbeats 1000000 in
/-- The estimate at the coarse scale `D = 4 r` for the union of the grid cubes that a dense shading meets. -/
theorem coarse_key {ε η η' d r s D ζ ζ' : ℝ} {J : ℕ} (hd : 0 < d) (hd1 : d ≤ 1) (hdr : d ≤ r) (hs : s = (1 / 2) ^ J)
    (hsr : s < r) (hrs : r ≤ 2 * s) (hD : D = 4 * r) (hD1 : D ≤ 1) (hζ' : 0 < ζ')
    (hz : D ^ ζ' * 160 ≤ d ^ ζ * d ^ ζ) (hm : D ^ η' * 734003200 ≤ d ^ ζ * d ^ ζ * d ^ η)
    (HQ : ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), (fun ζ δ V =>
    ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ)
          * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) ζ' D V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening D (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (D ^ η' * (V.card : ℝ) * D ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ENNReal.ofReal (D ^ ε * (V.card : ℝ) * D ^ 2) ≤ volume (⋃ v ∈ V, Y v))
    (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (hne : V.Nonempty)
    (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))) (hu : ‖u‖ = 1)
    (hV : ∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3)
    (hKT : ∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening d (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) * d ^ 2)
        ≤ ENNReal.ofReal (d ^ (-ζ)) * volume K)
    (t1 : ∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w)
    (t2 : ∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j)
    (t3 : ∀ j, ∀ v ∈ V, d ^ ζ * ((1 / 2) ^ j / d) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ))
    (hY : ∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening d (affineSegment ℝ v.1 (v.1 + v.2)))
    (hM : d ^ η * (V.card : ℝ) * d ^ 2 ≤ ∑ v ∈ V, volume.real (Y v)) {m : ℝ}
    (hbad : ∀ v ∈ V, ∀ x ∈ Y v, ∃ W ⊆ V, (∀ a ∈ W, ∀ b ∈ W, a ≠ b → r < ‖a - b‖) ∧
      (∀ w ∈ W, ∃ y ∈ Y w, ∀ i, ⌊y i / (r / 2)⌋ = ⌊x i / (r / 2)⌋) ∧ m ≤ (W.card : ℝ)) :
    m * D ^ ε ≤ 80 := by
  classical
  have hs0 : 0 < s := by rw [hs]; positivity
  have hr : 0 < r := hs0.trans hsr
  have hD0 : 0 < D := by rw [hD]; positivity
  have hZ : 0 < d ^ ζ := Real.rpow_pos_of_pos hd _
  have hZ' : 0 < d ^ (-ζ) := Real.rpow_pos_of_pos hd _
  have hZZ : d ^ ζ * d ^ (-ζ) = 1 := by rw [← Real.rpow_add hd, add_neg_cancel, Real.rpow_zero]
  obtain ⟨R, hRV, hR1, hR2⟩ := reps V (c J)
  have hC := coarse_class hd hd1 hdr hs hsr hrs hD hD1 hζ' hz V R u c hu hV hKT t1 t2 t3 hRV hR1 hR2
  obtain ⟨fl, hfl⟩ : ∃ fl : (EuclideanSpace ℝ (Fin 3)) → Fin 3 → ℤ, fl = fun x i => ⌊x i / (r / 2)⌋ := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3)), S = fun t => {x | ∃ v ∈ V, c J v = c J t ∧ ∃ y ∈ Y v, fl y = fl x} :=
    ⟨_, rfl⟩
  have mS : ∀ t x, x ∈ S t ↔ ∃ v ∈ V, c J v = c J t ∧ ∃ y ∈ Y v, fl y = fl x := fun t x => by rw [hS]; rfl
  have hSY : ∀ t ∈ R, MeasurableSet (S t) ∧ S t ⊆ thickening D (affineSegment ℝ t.1 (t.1 + t.2)) := by
    intro t ht
    constructor
    · have e : S t = fl ⁻¹' {q | ∃ v ∈ V, c J v = c J t ∧ ∃ y ∈ Y v, fl y = q} := by rw [hS]; rfl
      rw [e, hfl]
      exact fl_meas r (Set.to_countable _).measurableSet
    · intro x hx
      obtain ⟨v, hv, hvt, y, hy, e⟩ := (mS t x).mp hx
      obtain ⟨a, a0, a1, ha⟩ := mem_tube.mp ((hY v hv).2 hy)
      refine mem_tube.mpr ⟨a, a0, a1, ?_⟩
      have w2 := t2 J t (hRV ht) v hv hvt.symm
      rw [← hs] at w2
      have e3 : ‖v.1 - t.1‖ ≤ s := (norm_fst_le (v - t)).trans w2
      have e4 : ‖v.2 - t.2‖ ≤ s := (norm_snd_le (v - t)).trans w2
      have e5 : ‖x - y‖ ≤ r := by
        rw [hfl] at e
        exact near_of_floor hr fun i => congrFun e i
      have e6 : x - (t.1 + a • t.2) = (x - y) + (y - (v.1 + a • v.2)) + ((v.1 - t.1) + a • (v.2 - t.2)) := by module
      have n1 : ‖a • (v.2 - t.2)‖ ≤ 1 * s := by
        rw [norm_smul, Real.norm_of_nonneg a0]; gcongr
      rw [e6]
      have m1 := norm_add₃_le (a := x - y) (b := y - (v.1 + a • v.2)) (c := (v.1 - t.1) + a • (v.2 - t.2))
      have m2 := norm_add_le (v.1 - t.1) (a • (v.2 - t.2))
      linarith
  obtain ⟨hf, hUf⟩ := fin_facts hD0 hD1 (fun t ht => (hV t (hRV ht)).1) hSY
  let T : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) := fun t => V.filter fun w => c J w = c J t
  have hTn : ∀ t ∈ R, ∀ w ∈ T t, w ∈ V ∧ c J w = c J t ∧ ‖w - t‖ ≤ s := by
    intro t ht w hw
    obtain ⟨w1, w2⟩ := Finset.mem_filter.mp hw
    refine ⟨w1, w2, ?_⟩
    rw [hs]
    exact t2 J t (hRV ht) w w1 w2.symm
  have hTc : ∀ t ∈ R, d ^ ζ * (s / d) ^ 2 ≤ ((T t).card : ℝ) := by
    intro t ht
    have := t3 J t (hRV ht)
    rw [← hs] at this
    refine this.trans (le_of_eq ?_)
    rw [← Set.ncard_coe_finset]
    congr 2
    ext z
    simp [T]
  have hdisj : Set.PairwiseDisjoint (↑R) T := by
    intro a ha b hb hne
    refine Finset.disjoint_left.mpr fun w hw hw' => hne ?_
    exact hR2 a ha b hb ((Finset.mem_filter.mp hw).2.symm.trans (Finset.mem_filter.mp hw').2)
  have hUn : R.biUnion T = V := by
    ext w
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨t, ht, hw⟩; exact (hTn t ht w hw).1
    · intro hw
      obtain ⟨t, ht, e⟩ := hR1 w hw
      exact ⟨t, ht, Finset.mem_filter.mpr ⟨hw, e.symm⟩⟩
  have hsum : ∀ f : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ℝ, ∑ v ∈ V, f v = ∑ t ∈ R, ∑ v ∈ T t, f v := fun f => by
    rw [← Finset.sum_biUnion hdisj, hUn]
  -- the mass of the coarse shading
  have h1 : ∀ t ∈ R, (∑ v ∈ T t, volume.real (Y v)) * r ^ 2 ≤ (d ^ (-ζ) * (160 * D ^ 2)) * (4480 * volume.real (S t)) := by
    intro t ht
    have k1 : ∀ v ∈ T t, volume.real (Y v) * r ^ 2 ≤ 4480 * d ^ 2 * volume.real (S t) := by
      intro v hv
      obtain ⟨v1, v2, _⟩ := hTn t ht v hv
      obtain ⟨g1, _, g2⟩ := hV v v1
      rw [mem_closedBall_zero_iff] at g2
      refine cubes hd hdr (by linarith) g1 g2 (Y v) (S t) (hY v v1).2 (hf t ht) ?_
      intro y hy x hx
      refine (mS t x).mpr ⟨v, v1, v2, y, hy, ?_⟩
      rw [hfl]
      exact funext hx
    have k2 := near_card hd hD0 hD1 V hKT t (hV t (hRV ht)).1 (T t) (Finset.filter_subset _ _) (s := s)
      (by rw [hD]; linarith) fun w hw => (hTn t ht w hw).2.2
    have k3 : 0 ≤ volume.real (S t) := measureReal_nonneg
    rw [Finset.sum_mul]
    calc _ ≤ ∑ _v ∈ T t, 4480 * d ^ 2 * volume.real (S t) := Finset.sum_le_sum k1
      _ = ((T t).card * d ^ 2) * (4480 * volume.real (S t)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by gcongr
  have h2 : (∑ v ∈ V, volume.real (Y v)) ≤ 11468800 * d ^ (-ζ) * ∑ t ∈ R, volume.real (S t) := by
    have k := Finset.sum_le_sum h1
    rw [← Finset.sum_mul, ← hsum, ← Finset.mul_sum, ← Finset.mul_sum, hD] at k
    have k2 : 0 < r ^ 2 := by positivity
    refine le_of_mul_le_mul_right (k.trans (le_of_eq ?_)) k2
    ring
  have h3 : (R.card : ℝ) * (d ^ ζ * (s / d) ^ 2) ≤ V.card := by
    have k := hsum fun _ => 1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at k
    rw [k, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hTc
  have hE : 0 < d ^ η := Real.rpow_pos_of_pos hd _
  have h4 : D ^ η' * (R.card : ℝ) * D ^ 2 ≤ ∑ t ∈ R, volume.real (S t) := by
    have k1 : d ^ η * (R.card * (d ^ ζ * s ^ 2)) ≤ 11468800 * d ^ (-ζ) * ∑ t ∈ R, volume.real (S t) := by
      refine le_trans ?_ (hM.trans h2)
      calc _ = d ^ η * (R.card * (d ^ ζ * (s / d) ^ 2)) * d ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    have k2 : D ^ 2 ≤ 64 * s ^ 2 := by rw [hD]; nlinarith
    have k3 : (R.card : ℝ) * ((D ^ η' * 734003200) * D ^ 2) ≤ 734003200 * ∑ t ∈ R, volume.real (S t) := by
      calc _ ≤ (R.card : ℝ) * ((d ^ ζ * d ^ ζ * d ^ η) * (64 * s ^ 2)) := by gcongr
        _ = 64 * d ^ ζ * (d ^ η * (R.card * (d ^ ζ * s ^ 2))) := by ring
        _ ≤ 64 * d ^ ζ * (11468800 * d ^ (-ζ) * ∑ t ∈ R, volume.real (S t)) := by gcongr
        _ = (d ^ ζ * d ^ (-ζ)) * (734003200 * ∑ t ∈ R, volume.real (S t)) := by ring
        _ = _ := by rw [hZZ, one_mul]
    linarith
  have key := HQ R S hC hSY ((mass_real hf _).mpr h4)
  have key2 : D ^ ε * (R.card : ℝ) * D ^ 2 ≤ volume.real (⋃ t ∈ R, S t) :=
    (ENNReal.ofReal_le_iff_le_toReal hUf).mp key
  -- each point of the coarse union is in many coarse tubes
  choose! f hf1 hf2 using hR1
  have h5 := dbl {()} R (fun _ => ⋃ t ∈ R, S t) S
    (fun _ _ => Finset.measurableSet_biUnion _ fun t ht => (hSY t ht).1) (fun t ht => (hSY t ht).1) (fun _ _ => hUf) hf
    (a := m) (b := 1) (by
      intro x
      by_cases hx : x ∈ ⋃ t ∈ R, S t
      · obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hx
        rw [Finset.filter_true_of_mem fun _ _ => hx, Finset.card_singleton, Nat.cast_one, mul_one, one_mul]
        obtain ⟨v, hv, _, y, hy, e⟩ := (mS t x).mp hxt
        obtain ⟨W, hW, hW1, hW2, hW3⟩ := hbad v hv y hy
        refine hW3.trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn f ?_ ?_))
        · intro w hw
          have hw := Finset.mem_coe.mp hw
          obtain ⟨z, hz, e'⟩ := hW2 w hw
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hf1 w (hW hw), ?_⟩)
          refine (mS _ x).mpr ⟨w, hW hw, (hf2 w (hW hw)).symm, z, hz, ?_⟩
          rw [← e, hfl]
          exact funext e'
        · intro a ha b hb hab
          have ha := Finset.mem_coe.mp ha
          have hb := Finset.mem_coe.mp hb
          by_contra hab'
          have k1 := hW1 a ha b hb hab'
          have k2 := t2 J b (hW hb) a (hW ha)
            (((hf2 b (hW hb)).symm.trans (congrArg (c J) hab.symm)).trans (hf2 a (hW ha)))
          rw [← hs] at k2
          linarith
      · rw [Finset.filter_false_of_mem fun _ _ => hx]
        simp)
  rw [Finset.sum_singleton, one_mul] at h5
  have hup : ∑ t ∈ R, volume.real (S t) ≤ 80 * D ^ 2 * R.card := by
    have : ∑ t ∈ R, volume.real (S t) ≤ ∑ _t ∈ R, 80 * D ^ 2 := by
      refine Finset.sum_le_sum fun v hv => ?_
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      exact (measure_mono (hSY v hv).2).trans (tube_vol v.1 v.2 (hV v (hRV hv)).1 hD0 hD1)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  rcases le_total m 0 with h0 | h0
  · have : 0 < D ^ ε := Real.rpow_pos_of_pos hD0 _
    nlinarith
  obtain ⟨v₀, hv₀⟩ := hne
  have hcp : (0 : ℝ) < R.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hf1 v₀ hv₀⟩)
  have h6 : (m * D ^ ε) * (R.card * D ^ 2) ≤ 80 * (R.card * D ^ 2) := by
    have := mul_le_mul_of_nonneg_left key2 h0
    linarith
  exact le_of_mul_le_mul_right h6 (by positivity)

theorem pw4 {d : ℝ} (hd : 0 < d) (σ t : ℝ) : (4 * d ^ σ) ^ t = 4 ^ t * (d ^ (σ * t / 2) * d ^ (σ * t / 2)) := by
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hd.le _), ← Real.rpow_mul hd.le, ← Real.rpow_add hd]
  congr 2
  ring

set_option maxHeartbeats 1000000 in
theorem coarse (ε : ℝ) (hε : 0 < ε) (hQ : ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), (fun ζ δ V =>
    ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ)
          * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) ζ δ V → (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v))
    (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (ε₁ : ℝ) (hε₁ : σ * ε < ε₁) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), (fun ζ δ V =>
    ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ)
          * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) ζ δ V → (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) → V.Nonempty →
      ∃ v ∈ V, ∃ x ∈ Y v, ∀ W ⊆ V, (∀ a ∈ W, ∀ b ∈ W, a ≠ b → δ ^ σ < ‖a - b‖) →
        (∀ w ∈ W, ∃ y ∈ Y w, ∀ i, ⌊y i / (δ ^ σ / 2)⌋ = ⌊x i / (δ ^ σ / 2)⌋) → (W.card : ℝ) ≤ δ ^ (-ε₁) := by
  obtain ⟨ζ', hζ', η', hη', d', hd', HQ⟩ := hQ
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = ε₁ - σ * ε := ⟨_, rfl⟩
  have hg0 : 0 < g := by linarith
  obtain ⟨d₁, hd₁, G1⟩ := small_pow (c := σ * ζ' / 2) (K := 4 ^ ζ' * 160) (by positivity) (by positivity)
  obtain ⟨d₂, hd₂, G2⟩ := small_pow (c := σ * η' / 2) (K := 4 ^ η' * 734003200) (by positivity) (by positivity)
  obtain ⟨d₃, hd₃, G3⟩ := small_pow (c := g) (K := 160) hg0 (by norm_num)
  obtain ⟨d₄, hd₄, G4⟩ := small_pow (c := σ) (K := 4) hσ (by norm_num)
  obtain ⟨d₅, hd₅, G5⟩ := small_pow (c := σ) (K := 8 / d') hσ (by positivity)
  obtain ⟨ζ, hζd⟩ : ∃ ζ : ℝ, ζ = min (σ * ζ' / 8) (σ * η' / 8) := ⟨_, rfl⟩
  have hζ : 0 < ζ := by rw [hζd]; exact lt_min (by positivity) (by positivity)
  have hζa : ζ ≤ σ * ζ' / 8 := by rw [hζd]; exact min_le_left _ _
  have hζb : ζ ≤ σ * η' / 8 := by rw [hζd]; exact min_le_right _ _
  have hsz : 0 < σ * ζ' := by positivity
  have hsn : 0 < σ * η' := by positivity
  refine ⟨ζ, hζ, σ * η' / 4, by positivity, min 1 (min (min d₁ d₂) (min d₃ (min d₄ d₅))),
    lt_min one_pos (lt_min (lt_min hd₁ hd₂) (lt_min hd₃ (lt_min hd₄ hd₅))), ?_⟩
  rintro d hd hlt V Y ⟨u, c, hu, hV, hKT, t1, t2, t3⟩ hY hM hne
  simp only [lt_min_iff] at hlt
  obtain ⟨hl0, ⟨hl1, hl2⟩, hl3, hl4, hl5⟩ := hlt
  have hd1 : d ≤ 1 := hl0.le
  obtain ⟨hf, hUf⟩ := fin_facts hd hd1 (fun v hv => (hV v hv).1) hY
  rw [mass_real hf] at hM
  by_contra hcon
  push Not at hcon
  have hr0 : 0 < d ^ σ := Real.rpow_pos_of_pos hd _
  have hr4 := G4 d hd hl4
  have hr5 := G5 d hd hl5
  rw [← mul_div_assoc, div_le_one hd'] at hr5
  obtain ⟨M, hM1, hM2⟩ := exists_nat_pow_near_of_lt_one hr0 (by linarith : d ^ σ ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hdr : d ≤ d ^ σ := by
    have := Real.rpow_le_rpow_of_exponent_ge hd hd1 hσ1
    rwa [Real.rpow_one] at this
  have hP : ∀ t : ℝ, 0 < d ^ t := fun t => Real.rpow_pos_of_pos hd _
  have key := coarse_key (ε := ε) (η := σ * η' / 4) (η' := η') (ζ := ζ) (ζ' := ζ') (J := M + 1) (r := d ^ σ)
    (D := 4 * d ^ σ) hd hd1 hdr rfl hM1 (by rw [pow_succ]; linarith) rfl (by linarith) hζ' (by
      have k1 := G1 d hd hl1
      have k2 : d ^ (σ * ζ' / 2) ≤ d ^ ζ * d ^ ζ := by
        rw [← Real.rpow_add hd]
        exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
      rw [pw4 hd]
      calc _ = d ^ (σ * ζ' / 2) * (d ^ (σ * ζ' / 2) * (4 ^ ζ' * 160)) := by ring
        _ ≤ d ^ (σ * ζ' / 2) * 1 := mul_le_mul_of_nonneg_left k1 (hP _).le
        _ ≤ _ := by rw [mul_one]; exact k2) (by
      have k1 := G2 d hd hl2
      have k2 : d ^ (σ * η' / 2) ≤ d ^ ζ * d ^ ζ * d ^ (σ * η' / 4) := by
        rw [← Real.rpow_add hd, ← Real.rpow_add hd]
        exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
      rw [pw4 hd]
      calc _ = d ^ (σ * η' / 2) * (d ^ (σ * η' / 2) * (4 ^ η' * 734003200)) := by ring
        _ ≤ d ^ (σ * η' / 2) * 1 := mul_le_mul_of_nonneg_left k1 (hP _).le
        _ ≤ _ := by rw [mul_one]; exact k2)
    (HQ (4 * d ^ σ) (by positivity) (by linarith)) V Y hne u c hu hV hKT t1 t2 t3 hY hM (m := d ^ (-ε₁)) (by
      intro v hv x hx
      obtain ⟨W, w1, w2, w3, w4⟩ := hcon v hv x hx
      exact ⟨W, w1, w2, w3, w4.le⟩)
  have a1 : d ^ (σ * ε) ≤ (4 * d ^ σ) ^ ε := by
    rw [Real.rpow_mul hd.le]
    exact Real.rpow_le_rpow hr0.le (by linarith) hε.le
  have a2 : d ^ (-ε₁) * d ^ (σ * ε) * d ^ g = 1 := by
    rw [← Real.rpow_add hd, ← Real.rpow_add hd, hg, show -ε₁ + σ * ε + (ε₁ - σ * ε) = 0 by ring, Real.rpow_zero]
  have a3 := G3 d hd hl3
  have a4 : d ^ (-ε₁) * d ^ (σ * ε) ≤ 80 := le_trans (mul_le_mul_of_nonneg_left a1 (hP _).le) key
  have a5 := mul_le_mul_of_nonneg_right a4 (hP g).le
  linarith


end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro ε hε hQ σ hσ hσ1 ε₁ hε₁
  exact OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1.coarse ε hε hQ σ hσ hσ1 ε₁ hε₁
