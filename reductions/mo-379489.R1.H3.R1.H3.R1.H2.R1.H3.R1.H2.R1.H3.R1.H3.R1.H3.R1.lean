import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# Reduction of the broad plany sticky step to extremal families

The target is the exponent gain for strictly plany, broad, sticky families below the Wolff exponent
(Wang-Zahl, arXiv:2210.09581). We replace it by two statements on tree-like Katz-Tao convex families:
- `H1`: the cap estimate, from the induction hypothesis by rescaling of the cells of the tree;
- `H2`: the core for extremal families only. Its multiplicity is known up to `δ ^ (± κ)`, and the number of
  tubes through a point in a cap of radius `ρ` is at most `(ρ / δ) ^ ε δ ^ (-κ)` at all scales `ρ`.

Proof. For each scale `δ ^ (k / K)`, `thin` removes the tubes in thick direction cells. By `H1` a dense
shading cannot be in thick cells only, so the loss of mass is small. `reg` makes the multiplicity constant.
If the multiplicity is below `δ ^ (-(ε - κ))`, the trivial bound `triv` gives an exponent below `ε`. If not,
the family is extremal and `H2` applies. The broadness hypothesis of the target is not necessary: the caps
of extremal families give broadness with the fixed exponent `ε` in place of an arbitrarily small one.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1

open MeasureTheory Metric Module
open OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1 (mem_tube vol_ball_le log_absorb tube_vol small_pow near_of_floor floor_near pat_ex mem_pat bnd_mono mass_real cut mass_pat fin_facts levels kt_use ball_symm)

/-- Cap estimate, from the estimate with loss `δ ^ ε` by rescaling the cells of the tree. In each dense
shading of a tree-like Katz-Tao family there are a tube `v` and a point `x` of its shading such that at most
`δ ^ (-ε₁)` tubes through `x` have a direction within `2 δ ^ σ` of `v`, for each `ε₁` above `(1 - σ) ε`. -/
def H1 : Prop :=
  let X := (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))
  let U (δ : ℝ) (t : X) : Set (EuclideanSpace ℝ (Fin 3)) := thickening δ (affineSegment ℝ t.1 (t.1 + t.2))
  let C : ℝ → ℝ → Finset X → Prop := fun ζ δ V =>
   ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → X → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
   (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
   (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
   ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ U δ t, x - p ∈ K}.ncard : ℝ)
   * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
   (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
   (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
   ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)
  let R : (ℝ → Finset X → (X → Set (EuclideanSpace ℝ (Fin 3))) → Prop) → Prop := fun b =>
   ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
   ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset X) (Y : X → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
   (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ U δ v) →
   ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) → b δ V Y
  ∀ ε : ℝ, 0 < ε → (R fun δ V Y => ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) →
  ∀ σ : ℝ, 0 ≤ σ → σ < 1 → ∀ ε₁ : ℝ, (1 - σ) * ε < ε₁ →
   R fun δ V Y => V.Nonempty → ∃ v ∈ V, ∃ x ∈ Y v,
    ({w | w ∈ V ∧ x ∈ Y w ∧ ‖w.2 - v.2‖ ≤ 2 * δ ^ σ}.ncard : ℝ) ≤ δ ^ (-ε₁)

/-- Extremal plany sticky families (Wang-Zahl core). The estimate holds for all exponents above `ε`. The
tubes through each point are in a plane up to the angle `δ ^ (1 - τ)`. The multiplicity is constant, at least
`δ ^ (-(ε - κ))`, and at most `(ρ / δ) ^ ε δ ^ (-κ)` tubes through a point are in a cap of radius `ρ`, at all
scales `ρ`. Then a smaller exponent `ε₁` is possible. -/
def H2 : Prop :=
  let X := (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))
  let U (δ : ℝ) (t : X) : Set (EuclideanSpace ℝ (Fin 3)) := thickening δ (affineSegment ℝ t.1 (t.1 + t.2))
  let C : ℝ → ℝ → Finset X → Prop := fun ζ δ V =>
   ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → X → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
   (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
   (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
   ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ U δ t, x - p ∈ K}.ncard : ℝ)
   * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
   (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
   (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
   ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)
  let Q : ℝ → (ℝ → Finset X → (X → Set (EuclideanSpace ℝ (Fin 3))) → Prop) → Prop := fun ε b =>
   ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
   ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset X) (Y : X → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
   (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ U δ v) →
   ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
   b δ V Y → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ ε' : ℝ, ε < ε' → Q ε' fun _ _ _ => True) →
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < ε ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ Q ε₁ fun δ V Y =>
   (∃ n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ ∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - τ)) ∧
   (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
    ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤ (ρ / δ) ^ ε * δ ^ (-κ)) ∧
   ∃ μ : ℝ, δ ^ (-(ε - κ)) ≤ μ ∧ ∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧
    ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ

open Classical in
theorem ind_sum {ι : Type*} (A : Finset ι) (F : ι → Set (EuclideanSpace ℝ (Fin 3))) (hF : ∀ i ∈ A, MeasurableSet (F i))
    (fF : ∀ i ∈ A, volume (F i) ≠ ⊤) : Integrable (fun x => ((A.filter fun i => x ∈ F i).card : ℝ)) ∧
      ∫ x, ((A.filter fun i => x ∈ F i).card : ℝ) = ∑ i ∈ A, volume.real (F i) := by
  have e : (fun x => ((A.filter fun i => x ∈ F i).card : ℝ)) =
      fun x => ∑ i ∈ A, (F i).indicator (fun _ => (1 : ℝ)) x := by
    ext x
    simp [Set.indicator_apply, Finset.sum_ite]
  have hi : ∀ i ∈ A, Integrable ((F i).indicator (fun _ => (1 : ℝ))) := fun i hi =>
    (integrable_indicator_iff (hF i hi)).mpr (integrableOn_const (fF i hi))
  rw [e]
  refine ⟨integrable_finset_sum _ hi, ?_⟩
  rw [integral_finset_sum _ hi]
  refine Finset.sum_congr rfl fun i hiA => ?_
  rw [integral_indicator (hF i hiA)]
  simp

open Classical in
/-- Double count: a pointwise comparison of two multiplicities gives a comparison of total masses. -/
theorem dbl {ι κ : Type*} (A : Finset ι) (B : Finset κ) (F : ι → Set (EuclideanSpace ℝ (Fin 3))) (G : κ → Set (EuclideanSpace ℝ (Fin 3)))
    (hF : ∀ i ∈ A, MeasurableSet (F i)) (hG : ∀ j ∈ B, MeasurableSet (G j))
    (fF : ∀ i ∈ A, volume (F i) ≠ ⊤) (fG : ∀ j ∈ B, volume (G j) ≠ ⊤) {a b : ℝ}
    (h : ∀ x, a * ((A.filter fun i => x ∈ F i).card : ℝ) ≤ b * ((B.filter fun j => x ∈ G j).card : ℝ)) :
    a * ∑ i ∈ A, volume.real (F i) ≤ b * ∑ j ∈ B, volume.real (G j) := by
  obtain ⟨i1, e1⟩ := ind_sum A F hF fF
  obtain ⟨i2, e2⟩ := ind_sum B G hG fG
  rw [← e1, ← e2, ← integral_const_mul, ← integral_const_mul]
  exact integral_mono (i1.const_mul a) (i2.const_mul b) h

/-- Common parameters for finitely many cap estimates. -/
theorem unif (C : ℝ → ℝ → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop)
    (hC2 : ∀ ζ ζ' δ V, 0 < δ → δ ≤ 1 → ζ ≤ ζ' → C ζ δ V → C ζ' δ V) (σ e : ℕ → ℝ) (K : ℕ)
    (h : ∀ k < K, ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V → (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) → V.Nonempty →
      ∃ v ∈ V, ∃ x ∈ Y v, ({w | w ∈ V ∧ x ∈ Y w ∧ ‖w.2 - v.2‖ ≤ 2 * δ ^ σ k}.ncard : ℝ) ≤ δ ^ (-e k)) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ k < K,
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V → (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) → V.Nonempty →
      ∃ v ∈ V, ∃ x ∈ Y v, ({w | w ∈ V ∧ x ∈ Y w ∧ ‖w.2 - v.2‖ ≤ 2 * δ ^ σ k}.ncard : ℝ) ≤ δ ^ (-e k) := by
  induction K with
  | zero => exact ⟨1, one_pos, 1, one_pos, 1, one_pos, le_rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ K ih =>
    obtain ⟨ζ, hζ, η, hη, d, hd, hd1, G⟩ := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    obtain ⟨ζ', hζ', η', hη', d', hd', G'⟩ := h K (Nat.lt_succ_self K)
    refine ⟨min ζ ζ', lt_min hζ hζ', min η η', lt_min hη hη', min d d', lt_min hd hd',
      (min_le_left _ _).trans hd1, ?_⟩
    intro k hk δ hδ hlt V Y hC hY hM hne
    obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
    have hδ1 : δ ≤ 1 := l1.le.trans hd1
    have hm : ∀ t : ℝ, min η η' ≤ t → ENNReal.ofReal (δ ^ t * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) :=
      fun t ht => bnd_mono hδ hδ1 ht (Nat.cast_nonneg _) hM
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact G k hk δ hδ l1 V Y (hC2 _ _ _ _ hδ hδ1 (min_le_left _ _) hC) hY (hm _ (min_le_left _ _)) hne
    · exact G' δ hδ l2 V Y (hC2 _ _ _ _ hδ hδ1 (min_le_right _ _) hC) hY (hm _ (min_le_right _ _)) hne

set_option maxHeartbeats 1000000 in
/-- Removal of the thick direction cells at finitely many scales. -/
theorem thin {δ m : ℝ} (hδ : 0 < δ) (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3)))
    (hY : (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2)))) (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (σ e : ℕ → ℝ) (K : ℕ)
    (H : ∀ k < K, ∀ Z : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3)), (∀ v ∈ V, MeasurableSet (Z v) ∧ Z v ⊆ Y v) →
      m ≤ ∑ v ∈ V, volume.real (Z v) →
      ∃ v ∈ V, ∃ x ∈ Z v, ({w | w ∈ V ∧ x ∈ Z w ∧ ‖w.2 - v.2‖ ≤ 2 * δ ^ σ k}.ncard : ℝ) ≤ δ ^ (-e k)) :
    ∃ Z : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3)), (∀ v, Z v ⊆ Y v) ∧ (∀ v ∈ V, MeasurableSet (Z v)) ∧
      ∑ v ∈ V, volume.real (Y v) ≤ ∑ v ∈ V, volume.real (Z v) + K * m ∧
      ∀ k < K, ∀ (x : (EuclideanSpace ℝ (Fin 3))) (q : Fin 3 → ℤ),
        ({w | w ∈ V ∧ x ∈ Z w ∧ (fun i => ⌊w.2 i / (δ ^ σ k / 2)⌋) = q}.ncard : ℝ) ≤ δ ^ (-e k) := by
  classical
  have hm : ∀ v ∈ V, MeasurableSet (Y v) := fun v hv => (hY v hv).1
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Fin 3 → ℤ, ∀ k w, g k w = fun i => ⌊w.2 i / (δ ^ σ k / 2)⌋ :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop, ∀ k v P, B k v P ↔
      δ ^ (-e k) < ((P.filter fun w => g k w = g k v).card : ℝ) := ⟨_, fun _ _ _ => Iff.rfl⟩
  have hcuts := fun k : ℕ => cut V Y hm hf (B k)
  choose T hTY hTm hTi _ using hcuts
  obtain ⟨Z, hZY, hZm, hZi, _⟩ := cut V Y hm hf fun v P => ∀ k < K, ¬ B k v P
  have hsmall : ∀ k < K, ∑ v ∈ V, volume.real (T k v) ≤ m := by
    intro k hk
    by_contra hcon
    obtain ⟨v, hv, x, hx, hc⟩ := H k hk (T k) (fun v hv => ⟨hTm k v hv, hTY k v⟩) (not_le.mp hcon).le
    have h1 := ((hTi k v hv x).mp hx).2
    have h2 := (hB _ _ _).mp h1
    refine absurd hc (not_le.mpr (h2.trans_le (Nat.cast_le.mpr ?_)))
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun w hw => ?_) (V.finite_toSet.subset fun z hz => hz.1)
    obtain ⟨hwP, hwg⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
    obtain ⟨hwV, hwx⟩ := mem_pat.mp hwP
    refine ⟨hwV, (hTi k w hwV x).mpr ⟨hwx, (hB _ _ _).mpr ?_⟩, ?_⟩
    · rw [hwg]; exact h2
    · have hr : 0 < δ ^ σ k := Real.rpow_pos_of_pos hδ _
      rw [hg, hg] at hwg
      have := near_of_floor (x := v.2) (y := w.2) hr fun i => (congrFun hwg i).symm
      linarith
  refine ⟨Z, hZY, hZm, ?_, ?_⟩
  · have hcov : ∀ v ∈ V, volume.real (Y v) ≤ volume.real (Z v) + ∑ k ∈ Finset.range K, volume.real (T k v) := by
      intro v hv
      have fZ : volume (Z v ∪ ⋃ k ∈ Finset.range K, T k v) ≠ ⊤ :=
        measure_ne_top_of_subset (Set.union_subset (hZY v) (Set.iUnion₂_subset fun k _ => hTY k v)) (hf v hv)
      have s : Y v ⊆ Z v ∪ ⋃ k ∈ Finset.range K, T k v := by
        intro x hx
        by_cases hb : ∀ k < K, ¬ B k v (Classical.choose pat_ex V Y x)
        · exact Or.inl ((hZi v hv x).mpr ⟨hx, hb⟩)
        · push Not at hb
          obtain ⟨k, hk, hb⟩ := hb
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, (hTi k v hv x).mpr ⟨hx, hb⟩⟩)
      exact (measureReal_mono s fZ).trans ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))
    refine (Finset.sum_le_sum hcov).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    refine add_le_add le_rfl ((Finset.sum_le_sum fun k hk => hsmall k (Finset.mem_range.mp hk)).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro k hk x q
    rcases Set.eq_empty_or_nonempty {w | w ∈ V ∧ x ∈ Z w ∧ (fun i => ⌊w.2 i / (δ ^ σ k / 2)⌋) = q} with h | ⟨v, hv, hx, hq⟩
    · rw [h, Set.ncard_empty, Nat.cast_zero]
      exact (Real.rpow_pos_of_pos hδ _).le
    have h1 := ((hZi v hv x).mp hx).2 k hk
    rw [hB, not_lt] at h1
    refine le_trans (Nat.cast_le.mpr ?_) h1
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun w hw => ?_) (Finset.finite_toSet _)
    obtain ⟨hwV, hwx, hwq⟩ := hw
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_pat.mpr ⟨hwV, hZY w hwx⟩, ?_⟩)
    rw [hg, hg, hwq, hq]

open Classical in
/-- Few direction cells meet a ball: the count in a cap from the counts in the cells. -/
theorem cap_of_cells {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (P : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop) (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
    (h : ∀ q : Fin 3 → ℤ, ({w | w ∈ V ∧ P w ∧ (fun i => ⌊w.2 i / (r / 2)⌋) = q}.ncard : ℝ) ≤ M)
    (w : (EuclideanSpace ℝ (Fin 3))) : ({v | v ∈ V ∧ P v ∧ ‖v.2 - w‖ ≤ r}.ncard : ℝ) ≤ 125 * M := by
  obtain ⟨R, hR⟩ : ∃ R : Finset (Fin 3 → ℤ), R = Fintype.piFinset fun i =>
    Finset.Icc (⌊w i / (r / 2)⌋ - 2) (⌊w i / (r / 2)⌋ + 2) := ⟨_, rfl⟩
  have hRc : R.card = 125 := by
    rw [hR, Fintype.card_piFinset, Fin.prod_univ_three]
    simp only [Int.card_Icc]
    have : ∀ z : ℤ, (z + 2 + 1 - (z - 2)).toNat = 5 := fun z => by omega
    rw [this, this, this]
    norm_num
  have e : {v | v ∈ V ∧ P v ∧ ‖v.2 - w‖ ≤ r} = ↑(V.filter fun v => P v ∧ ‖v.2 - w‖ ≤ r) := by
    ext v; simp
  rw [e, Set.ncard_coe_finset]
  have hmap : ∀ v ∈ V.filter (fun v => P v ∧ ‖v.2 - w‖ ≤ r), (fun i => ⌊v.2 i / (r / 2)⌋) ∈ R := by
    intro v hv
    obtain ⟨_, _, hv⟩ := Finset.mem_filter.mp hv
    rw [hR, Fintype.mem_piFinset]
    intro i
    exact floor_near hr (by rwa [norm_sub_rev]) i
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  push_cast
  calc _ ≤ ∑ _q ∈ R, M := by
        refine Finset.sum_le_sum fun q _ => le_trans (Nat.cast_le.mpr ?_) (h q)
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard (fun v hv => ?_) (V.finite_toSet.subset fun z hz => hz.1)
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
        obtain ⟨h3, h4, _⟩ := Finset.mem_filter.mp h1
        exact ⟨h3, h4, h2⟩
    _ = 125 * M := by rw [Finset.sum_const, hRc, nsmul_eq_mul]; norm_num

/-- Pigeonhole on the multiplicity. -/
theorem reg {δ η : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} {Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))} (hVne : V.Nonempty)
    (hm : ∀ v ∈ V, MeasurableSet (Y v)) (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤)
    (hN3 : δ ^ 3 * (V.card : ℝ) ≤ 10 ^ 4) (g3 : δ ^ (η / 4) * (4 * (Real.logb 2 (1 / δ) + 1)) ≤ 1)
    (g4 : δ ^ (η / 4) * 4 ≤ 1) (hM : δ ^ (η / 2) * (V.card : ℝ) * δ ^ 2 ≤ ∑ v ∈ V, volume.real (Y v)) :
    ∃ Z : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3)), (∀ v, Z v ⊆ Y v) ∧ (∀ v ∈ V, MeasurableSet (Z v)) ∧
      δ ^ η * (V.card : ℝ) * δ ^ 2 ≤ ∑ v ∈ V, volume.real (Z v) ∧
      ∃ μ : ℝ, 0 < μ ∧ ∀ v ∈ V, ∀ x ∈ Z v, μ ≤ ({w | w ∈ V ∧ x ∈ Z w}.ncard : ℝ) ∧
        ({w | w ∈ V ∧ x ∈ Z w}.ncard : ℝ) ≤ 2 * μ := by
  classical
  have hcuts := fun k : ℕ => cut V Y hm hf fun _ P => Nat.log 2 P.card = k
  choose Z hZY hZm hZi hZs using hcuts
  have htot : ∑ k ∈ Finset.range (Nat.log 2 V.card + 1), ∑ v ∈ V, volume.real (Z k v) =
      ∑ v ∈ V, volume.real (Y v) := by
    rw [mass_pat V Y hm hf, Finset.sum_congr rfl fun k _ => hZs k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hPV := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
    rw [Finset.sum_eq_single_of_mem (Nat.log 2 P.card) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right (Finset.card_le_card hPV))))]
    · simp
    · intro k _ hk
      simp [hk.symm]
  have hlev : δ ^ (η / 4) * ((Nat.log 2 V.card : ℕ) + 1 : ℝ) ≤ 4 := by
    refine levels hδ hδ1 hN3 ?_ (Real.rpow_nonneg hδ.le _) g3
    exact_mod_cast Nat.pow_log_le_self 2 hVne.card_pos.ne'
  obtain ⟨k, _, hk⟩ : ∃ k ∈ Finset.range (Nat.log 2 V.card + 1),
      δ ^ η * (V.card : ℝ) * δ ^ 2 ≤ ∑ v ∈ V, volume.real (Z k v) := by
    refine Finset.exists_le_of_sum_le ⟨0, by simp⟩ ?_
    rw [htot, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine le_trans ?_ hM
    have e : δ ^ η = δ ^ (η / 2) * (δ ^ (η / 4) * δ ^ (η / 4)) := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; congr 1; ring
    have p1 : 0 < δ ^ (η / 2) := Real.rpow_pos_of_pos hδ _
    have p2 : 0 < δ ^ (η / 4) := Real.rpow_pos_of_pos hδ _
    push_cast
    rw [e]
    calc _ = δ ^ (η / 2) * (V.card : ℝ) * δ ^ 2 *
          (δ ^ (η / 4) * (δ ^ (η / 4) * ((Nat.log 2 V.card : ℕ) + 1 : ℝ))) := by ring
      _ ≤ δ ^ (η / 2) * (V.card : ℝ) * δ ^ 2 * (δ ^ (η / 4) * 4) := by gcongr
      _ ≤ δ ^ (η / 2) * (V.card : ℝ) * δ ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  refine ⟨Z k, hZY k, hZm k, hk, 2 ^ k, by positivity, fun v hv x hx => ?_⟩
  have h0 := ((hZi k v hv x).mp hx).2
  have e1 : {w | w ∈ V ∧ x ∈ Z k w} = ↑(Classical.choose pat_ex V Y x) := by
    ext w
    rw [Finset.mem_coe, mem_pat]
    exact and_congr_right fun hw => ⟨fun h => hZY k w h, fun h => (hZi k w hw x).mpr ⟨h, h0⟩⟩
  rw [e1, Set.ncard_coe_finset]
  have hne : (Classical.choose pat_ex V Y x).card ≠ 0 :=
    Finset.card_ne_zero_of_mem (mem_pat.mpr ⟨hv, hZY k v hx⟩)
  have l1 := Nat.pow_log_le_self 2 hne
  have l2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (Classical.choose pat_ex V Y x).card
  rw [h0] at l1 l2
  refine ⟨by exact_mod_cast l1, ?_⟩
  have l3 : ((Classical.choose pat_ex V Y x).card : ℝ) < 2 ^ (k + 1) := by exact_mod_cast l2
  rw [pow_succ] at l3
  linarith

/-- The trivial bound: the union is large when the multiplicity is small. -/
theorem triv {V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} {Z : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))} (hm : ∀ v ∈ V, MeasurableSet (Z v))
    (hf : ∀ v ∈ V, volume (Z v) ≠ ⊤) (hU : volume (⋃ v ∈ V, Z v) ≠ ⊤) {μ : ℝ}
    (h : ∀ v ∈ V, ∀ x ∈ Z v, ({w | w ∈ V ∧ x ∈ Z w}.ncard : ℝ) ≤ 2 * μ) :
    ∑ v ∈ V, volume.real (Z v) ≤ 2 * μ * volume.real (⋃ v ∈ V, Z v) := by
  classical
  have := dbl V {()} Z (fun _ => ⋃ v ∈ V, Z v) hm (fun _ _ => Finset.measurableSet_biUnion _ hm) hf (fun _ _ => hU)
    (a := 1) (b := 2 * μ) (by
      intro x
      by_cases hx : x ∈ ⋃ v ∈ V, Z v
      · obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
        have h1 := h v hv x hxv
        have e : {w | w ∈ V ∧ x ∈ Z w} = ↑(V.filter fun w => x ∈ Z w) := by ext w; simp
        rw [e, Set.ncard_coe_finset] at h1
        rw [Finset.filter_true_of_mem fun _ _ => hx]
        simpa using h1
      · have e : V.filter (fun w => x ∈ Z w) = ∅ := Finset.filter_eq_empty_iff.mpr fun w hw hxw =>
          hx (Set.mem_iUnion₂.mpr ⟨w, hw, hxw⟩)
        rw [e, Finset.filter_false_of_mem fun _ _ => hx]
        simp)
  simpa using this

/-- The scale `ρ` is between two scales of the grid `δ ^ (k / K)`. -/
theorem grid {δ ρ : ℝ} {K : ℕ} (hK : 0 < K) (hδ : 0 < δ) (hδ1 : δ < 1) (h1 : δ ≤ ρ) (h2 : ρ ≤ 1) :
    ∃ k < K, ρ ≤ δ ^ ((k : ℝ) / K) ∧ δ ^ (((k : ℝ) + 1) / K) ≤ ρ := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have ex : ∃ k : ℕ, δ ^ (((k : ℝ) + 1) / K) ≤ ρ := by
    refine ⟨K - 1, ?_⟩
    rw [Nat.cast_sub hK, Nat.cast_one, sub_add_cancel, div_self hK'.ne', Real.rpow_one]
    exact h1
  classical
  refine ⟨Nat.find ex, ?_, ?_, Nat.find_spec ex⟩
  · have : Nat.find ex ≤ K - 1 := Nat.find_min' ex (by
      rw [Nat.cast_sub hK, Nat.cast_one, sub_add_cancel, div_self hK'.ne', Real.rpow_one]
      exact h1)
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find ex) with h | h
    · rw [h]; simpa using h2
    · have := Nat.find_min ex (Nat.sub_one_lt h.ne')
      rw [not_le, Nat.cast_sub h, Nat.cast_one, sub_add_cancel] at this
      exact this.le

set_option maxHeartbeats 2000000 in
theorem core (C : ℝ → ℝ → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop)
    (hC2 : ∀ ζ ζ' δ V, 0 < δ → δ ≤ 1 → ζ ≤ ζ' → C ζ δ V → C ζ' δ V)
    (hC3 : ∀ ζ δ V, 0 < δ → δ ≤ 1 → C ζ δ V → δ ^ 2 * (V.card : ℝ) ≤ 10 ^ 4 * δ ^ (-ζ))
    (hC4 : ∀ ζ δ V, C ζ δ V → ∀ v ∈ V, ‖v.2‖ = 1)
    (ε ε₁ κ τ : ℝ) (hε : 0 < ε) (hκ : 0 < κ)
    (hcap : ∀ σ : ℝ, 0 ≤ σ → σ < 1 → ∀ e : ℝ, (1 - σ) * (ε + κ / 4) < e →
      ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V → (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) → V.Nonempty →
      ∃ v ∈ V, ∃ x ∈ Y v, ({w | w ∈ V ∧ x ∈ Y w ∧ ‖w.2 - v.2‖ ≤ 2 * δ ^ σ}.ncard : ℝ) ≤ δ ^ (-e))
    (hext : ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V → (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ((∃ n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ ∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - τ)) ∧
       (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤ (ρ / δ) ^ ε * δ ^ (-κ)) ∧
       ∃ μ : ℝ, δ ^ (-(ε - κ)) ≤ μ ∧ ∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧
        ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ) →
      ENNReal.ofReal (δ ^ ε₁ * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V → (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      (∃ n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ ∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - τ)) →
      ENNReal.ofReal (δ ^ (max ε₁ (ε - κ / 2)) * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * ε / κ)
  have hK0 : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hKn : 0 < K := Nat.cast_pos.mp hK0
  have hεK : ε / K ≤ κ / 8 := by
    rw [div_lt_iff₀ hκ] at hK
    rw [div_le_iff₀ hK0]
    linarith
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, ∀ k, e k = (1 - (k : ℝ) / K) * (ε + κ / 4) + κ / 8 := ⟨_, fun _ => rfl⟩
  obtain ⟨ζ₁, hζ₁, η₁, hη₁, d₁, hd₁, hd₁1, G₁⟩ := unif C hC2 (fun k => (k : ℝ) / K) e K fun k hk =>
    hcap ((k : ℝ) / K) (by positivity) (by rw [div_lt_one hK0]; exact_mod_cast hk) (e k)
      (by rw [he]; linarith)
  obtain ⟨ζ₂, hζ₂, η₂, hη₂, d₂, hd₂, G₂⟩ := hext
  obtain ⟨η₃, hη₃⟩ : ∃ η₃ : ℝ, η₃ = min η₂ (κ / 4) := ⟨_, rfl⟩
  have h30 : 0 < η₃ := by rw [hη₃]; exact lt_min hη₂ (by linarith)
  have h32 : η₃ ≤ η₂ := by rw [hη₃]; exact min_le_left _ _
  have h3κ : η₃ ≤ κ / 4 := by rw [hη₃]; exact min_le_right _ _
  obtain ⟨d₃, hd₃, _, G₃⟩ := log_absorb (η₃ / 4) (by linarith)
  obtain ⟨d₄, hd₄, G₄⟩ := small_pow (c := η₃ / 4) (K := 4) (by linarith) (by norm_num)
  obtain ⟨d₅, hd₅, G₅⟩ := small_pow (c := η₁ / 2) (K := 2 * K) (by linarith) (by positivity)
  obtain ⟨d₆, hd₆, G₆⟩ := small_pow (c := κ / 4) (K := 125) (by linarith) (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (η₁ / 2) (η₃ / 4) := ⟨_, rfl⟩
  have h0 : 0 < η := by rw [hη]; exact lt_min (by linarith) (by linarith)
  have h01 : η ≤ η₁ / 2 := by rw [hη]; exact min_le_left _ _
  have h03 : η ≤ η₃ / 4 := by rw [hη]; exact min_le_right _ _
  refine ⟨min (min ζ₁ ζ₂) 1, lt_min (lt_min hζ₁ hζ₂) one_pos, η, h0,
    min (min d₁ d₂) (min (min d₃ d₄) (min d₅ d₆)),
    lt_min (lt_min hd₁ hd₂) (lt_min (lt_min hd₃ hd₄) (lt_min hd₅ hd₆)), ?_⟩
  rintro δ hδ hlt V Y hC hY hM ⟨n, hn, hn1, hpl⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, ⟨l3, l4⟩, l5, l6⟩ := hlt
  have hδ1' : δ < 1 := l1.trans_le hd₁1
  have hδ1 : δ ≤ 1 := hδ1'.le
  rcases V.eq_empty_or_nonempty with rfl | hne
  · simp
  have hV1 := hC4 _ _ _ hC
  obtain ⟨hf, hUf⟩ := fin_facts hδ hδ1 hV1 hY
  have hP : ∀ t : ℝ, 0 < δ ^ t := fun t => Real.rpow_pos_of_pos hδ _
  have hmono : ∀ s t : ℝ, s ≤ t → δ ^ t ≤ δ ^ s := fun s t h => Real.rpow_le_rpow_of_exponent_ge hδ hδ1 h
  have hN : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
  rw [mass_real hf] at hM
  -- remove the thick cells
  obtain ⟨T, hTY, hTm, hTs, hTc⟩ := thin (m := δ ^ η₁ * (V.card : ℝ) * δ ^ 2) hδ V Y hY hf
    (fun k => (k : ℝ) / K) e K (by
      intro k hk Z hZ hZs
      have hZf : ∀ v ∈ V, volume (Z v) ≠ ⊤ := fun v hv => measure_ne_top_of_subset (hZ v hv).2 (hf v hv)
      exact G₁ k hk δ hδ l1 V Z (hC2 _ _ _ _ hδ hδ1 ((min_le_left _ _).trans (min_le_left _ _)) hC)
        (fun v hv => ⟨(hZ v hv).1, (hZ v hv).2.trans (hY v hv).2⟩) ((mass_real hZf _).mpr hZs) hne)
  have hTf : ∀ v ∈ V, volume (T v) ≠ ⊤ := fun v hv => measure_ne_top_of_subset (hTY v) (hf v hv)
  have hTM : δ ^ (η₃ / 2) * (V.card : ℝ) * δ ^ 2 ≤ ∑ v ∈ V, volume.real (T v) := by
    have k1 : 2 * (K * δ ^ η₁) ≤ δ ^ η := by
      have a1 : δ ^ η₁ = δ ^ (η₁ / 2) * δ ^ (η₁ / 2) := by rw [← Real.rpow_add hδ]; congr 1; ring
      have a2 := G₅ δ hδ l5
      have a3 := hmono _ _ h01
      calc 2 * (K * δ ^ η₁) = δ ^ (η₁ / 2) * (δ ^ (η₁ / 2) * (2 * K)) := by rw [a1]; ring
        _ ≤ δ ^ (η₁ / 2) * 1 := mul_le_mul_of_nonneg_left a2 (hP _).le
        _ ≤ δ ^ η := by rw [mul_one]; exact a3
    have k2 : 2 * δ ^ (η₃ / 2) ≤ δ ^ η := by
      have a1 : δ ^ (η₃ / 2) = δ ^ (η₃ / 4) * δ ^ (η₃ / 4) := by rw [← Real.rpow_add hδ]; congr 1; ring
      have a2 := G₄ δ hδ l4
      have a3 := hmono _ _ h03
      have a4 := hP (η₃ / 4)
      rw [a1]
      nlinarith
    have k3 : 0 ≤ (V.card : ℝ) * δ ^ 2 := by positivity
    have k4 := mul_le_mul_of_nonneg_right k1 k3
    have k5 := mul_le_mul_of_nonneg_right k2 k3
    linarith
  have hN3 : δ ^ 3 * (V.card : ℝ) ≤ 10 ^ 4 := by
    have k1 := hC3 _ _ _ hδ hδ1 (hC2 _ 1 _ _ hδ hδ1 (min_le_right _ _) hC)
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hδ] at k1
    exact le_trans (le_of_eq (by ring)) k1
  -- constant multiplicity
  obtain ⟨Z, hZT, hZm, hZM, μ, hμ, hμZ⟩ := reg hδ hδ1 hne hTm hTf hN3 (G₃ δ hδ l3) (G₄ δ hδ l4) hTM
  have hZY : ∀ v, Z v ⊆ Y v := fun v => (hZT v).trans (hTY v)
  have hZf : ∀ v ∈ V, volume (Z v) ≠ ⊤ := fun v hv => measure_ne_top_of_subset (hZY v) (hf v hv)
  have hsub : (⋃ v ∈ V, Z v) ⊆ ⋃ v ∈ V, Y v := Set.iUnion₂_mono fun v _ => hZY v
  have hZU : volume (⋃ v ∈ V, Z v) ≠ ⊤ := measure_ne_top_of_subset hsub hUf
  refine le_trans ?_ (measure_mono hsub)
  by_cases hbig : δ ^ (-(ε - κ)) ≤ μ
  · refine bnd_mono hδ hδ1 (le_max_left _ _) hN (G₂ δ hδ l2 V Z
      (hC2 _ _ _ _ hδ hδ1 ((min_le_left _ _).trans (min_le_right _ _)) hC)
      (fun v hv => ⟨hZm v hv, (hZY v).trans (hY v hv).2⟩) ((mass_real hZf _).mpr (le_trans ?_ hZM))
      ⟨⟨n, hn, hn1, fun v hv x hx => hpl v hv x (hZY v hx)⟩, ?_, μ, hbig, hμZ⟩)
    · have := hmono _ _ h32
      gcongr
    · intro x w ρ hρ hρ1
      obtain ⟨k, hk, k1, k2⟩ := grid hKn hδ hδ1' hρ hρ1
      have c1 := cap_of_cells (hP ((k : ℝ) / K)) (hP (-e k)).le (fun v => x ∈ T v) V (hTc k hk x) w
      have c2 : ({v | v ∈ V ∧ x ∈ Z v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤
          ({v | v ∈ V ∧ x ∈ T v ∧ ‖v.2 - w‖ ≤ δ ^ ((k : ℝ) / K)}.ncard : ℝ) :=
        Nat.cast_le.mpr (Set.ncard_le_ncard (fun z hz => ⟨hz.1, hZT z hz.2.1, hz.2.2.trans k1⟩)
          (V.finite_toSet.subset fun z hz => hz.1))
      refine c2.trans (c1.trans ?_)
      have c3 : δ ^ ((((k : ℝ) + 1) / K - 1) * ε) ≤ (ρ / δ) ^ ε := by
        rw [Real.rpow_mul hδ.le, Real.rpow_sub hδ, Real.rpow_one]
        exact Real.rpow_le_rpow (div_nonneg (hP _).le hδ.le) (div_le_div_of_nonneg_right k2 hδ.le) hε.le
      have c4 : δ ^ (-e k) ≤ δ ^ (κ / 4) * (δ ^ ((((k : ℝ) + 1) / K - 1) * ε) * δ ^ (-κ)) := by
        rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
        refine hmono _ _ ?_
        have e1 : (((k : ℝ) + 1) / K - 1) * ε = -(1 - (k : ℝ) / K) * ε + ε / K := by ring
        have e2 : (1 - (k : ℝ) / K) * κ ≤ κ := by
          have : 0 ≤ (k : ℝ) / K * κ := by positivity
          linarith
        rw [e1, he]
        linarith
      have c5 := G₆ δ hδ l6
      have c6 := hP (-κ)
      calc 125 * δ ^ (-e k) ≤ 125 * (δ ^ (κ / 4) * ((ρ / δ) ^ ε * δ ^ (-κ))) := by
            refine mul_le_mul_of_nonneg_left (c4.trans ?_) (by norm_num)
            have := hP (κ / 4)
            gcongr
        _ = (δ ^ (κ / 4) * 125) * ((ρ / δ) ^ ε * δ ^ (-κ)) := by ring
        _ ≤ 1 * ((ρ / δ) ^ ε * δ ^ (-κ)) := by
            have : 0 ≤ (ρ / δ) ^ ε := Real.rpow_nonneg (div_nonneg (hδ.le.trans hρ) hδ.le) _
            gcongr
        _ = _ := one_mul _
  · refine bnd_mono hδ hδ1 (le_max_right _ _) hN ((ENNReal.ofReal_le_iff_le_toReal hZU).mpr ?_)
    change _ ≤ volume.real (⋃ v ∈ V, Z v)
    have t1 := triv hZm hZf hZU fun v hv x hx => (hμZ v hv x hx).2
    have t2 : 0 ≤ volume.real (⋃ v ∈ V, Z v) := ENNReal.toReal_nonneg
    have t3 := hZM.trans (t1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (not_le.mp hbig).le (by norm_num : (0 : ℝ) ≤ 2)) t2))
    have t4 : δ ^ (ε - κ) * δ ^ (-(ε - κ)) = 1 := by rw [← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero]
    have t5 : δ ^ (ε - κ / 2) ≤ δ ^ (κ / 4) * (δ ^ (ε - κ) * δ ^ η₃) := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
      exact hmono _ _ (by linarith)
    have t6 := G₆ δ hδ l6
    have p1 := hP (κ / 4)
    have p2 := hP (ε - κ)
    calc δ ^ (ε - κ / 2) * (V.card : ℝ) * δ ^ 2
        ≤ (δ ^ (κ / 4) * (δ ^ (ε - κ) * δ ^ η₃)) * (V.card : ℝ) * δ ^ 2 := by gcongr
      _ = δ ^ (κ / 4) * δ ^ (ε - κ) * (δ ^ η₃ * (V.card : ℝ) * δ ^ 2) := by ring
      _ ≤ δ ^ (κ / 4) * δ ^ (ε - κ) * (2 * δ ^ (-(ε - κ)) * volume.real (⋃ v ∈ V, Z v)) := by gcongr
      _ = (δ ^ (κ / 4) * 2) * (δ ^ (ε - κ) * δ ^ (-(ε - κ))) * volume.real (⋃ v ∈ V, Z v) := by ring
      _ ≤ 1 * 1 * volume.real (⋃ v ∈ V, Z v) := by rw [t4]; gcongr; linarith
      _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 ε hε hε2 hyp
  obtain ⟨ε₁, a1, a2, κ, hκ, τ, hτ, hτ1, G⟩ := h2 ε hε hε2 hyp
  have hc := core (fun ζ δ V =>
    ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ)
          * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) (by
      rintro ζ ζ' δ V hδ hδ1 hle ⟨u, c, hu, hV, hK, t1, t2, t3⟩
      refine ⟨u, c, hu, hV, fun p K k1 k2 => (hK p K k1 k2).trans ?_, t1, t2, fun j v hv => le_trans ?_ (t3 j v hv)⟩
      · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hle) (by positivity)) (by
      rintro ζ δ V hδ hδ1 ⟨u, c, hu, hV, hK, _⟩
      have h0 : 0 < δ ^ (-ζ) := Real.rpow_pos_of_pos hδ _
      have := kt_use (v := 5 * 5 ^ 3) h0.le (by positivity) hK subset_rfl 0 (ball 0 5) (convex_ball _ _)
        (ball_symm _) (vol_ball_le _ (by positivity)) (by
          intro t ht x hx
          obtain ⟨g1, _, g2⟩ := hV t ht
          rw [mem_closedBall_zero_iff] at g2
          obtain ⟨a, a0, a1, ha⟩ := mem_tube.mp hx
          rw [sub_zero, mem_ball_zero_iff]
          have e : x = (x - (t.1 + a • t.2)) + t.1 + a • t.2 := by module
          have n1 := norm_add₃_le (a := x - (t.1 + a • t.2)) (b := t.1) (c := a • t.2)
          rw [← e, norm_smul, g1, Real.norm_of_nonneg a0] at n1
          linarith)
      nlinarith) (by
      rintro ζ δ V ⟨u, c, hu, hV, _⟩
      exact fun v hv => (hV v hv).1) ε ε₁ κ τ hε hκ (by
      intro σ s0 s1 e he
      refine h1 (ε + κ / 4) (by linarith) ?_ σ s0 s1 e he
      obtain ⟨ζ, hζ, η, hη, d, hd, R⟩ := hyp (ε + κ / 4) (by linarith)
      exact ⟨ζ, hζ, η, hη, d, hd, fun δ hδ hl V Y e1 e2 e3 => R δ hδ hl V Y e1 e2 e3 trivial⟩) G
  obtain ⟨ζ, hζ, η, hη, d, hd, R⟩ := hc
  exact ⟨1, one_pos, le_rfl, max ε₁ (ε - κ / 2), lt_max_of_lt_left a1, max_lt a2 (by linarith), fun θ _ =>
    ⟨τ, hτ, hτ1, ζ, hζ, η, hη, d, hd, fun δ hδ hl V Y e1 e2 e3 hb => R δ hδ hl V Y e1 e2 e3 hb.1⟩⟩

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
