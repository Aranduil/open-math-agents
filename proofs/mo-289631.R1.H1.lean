import OMAReductions.R_mo_289631_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Weak Peter-Weyl and first-countable subgroup trapping adapted from Nearly-spanning-Lovasz
-- (https://github.com/mbucic4/Nearly-spanning-Lovasz, Bucic, Christoph, Pokrovskiy, Steiner,
-- Apache License 2.0; full license included below), extended via Kakutani-Kodaira to arbitrary
-- connected locally compact Hausdorff groups without first-countability.

namespace Lovasz.BGT
def conjSet {G : Type*} [Group G] (S B : Set G) : Set G :=
  {x | ∃ s ∈ S, ∃ b ∈ B, x = b⁻¹ * s * b}
end Lovasz.BGT

/- FiniteTrappingLayers -/
/-!
# Finite-indicator layer functions

For a sequence of sets `L : ℕ → Set G` and `n ≥ 1`, `layerAvg L n x = (1/n) ∑_{j<n} 1_{L j}(x)`.
These are the bounded measurable functions used in the pointwise-integral proof of finite trapping
(`FiniteTrapping.lean`).  The key estimate `abs_layerAvg_sub_le` is the finite-layer counting
lemma: if membership of `x` in a layer forces membership of `x'` in the next layer and vice versa,
then the two averages differ by at most `1/n`.
-/

noncomputable section

open scoped Pointwise

namespace Lovasz.Trapping

variable {α : Type*}

/-- The finite average `(1/n) ∑_{j<n} 1_{L j}` of layer indicators. -/
noncomputable def layerAvg (L : ℕ → Set α) (n : ℕ) (x : α) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (L j).indicator (fun _ => (1 : ℝ)) x

lemma layerAvg_nonneg (L : ℕ → Set α) (n : ℕ) (x : α) : 0 ≤ layerAvg L n x := by
  unfold layerAvg
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma sum_indicator_le_card (L : ℕ → Set α) (n : ℕ) (x : α) :
    ∑ j ∈ Finset.range n, (L j).indicator (fun _ => (1 : ℝ)) x ≤ n := by
  calc ∑ j ∈ Finset.range n, (L j).indicator (fun _ => (1 : ℝ)) x
      ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => Set.indicator_le_self' (fun _ _ => zero_le_one) x
    _ = n := by simp

lemma layerAvg_le_one (L : ℕ → Set α) (n : ℕ) (x : α) : layerAvg L n x ≤ 1 := by
  unfold layerAvg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [inv_mul_le_iff₀ hn', mul_one]
    exact sum_indicator_le_card L n x

lemma abs_layerAvg_le_one (L : ℕ → Set α) (n : ℕ) (x : α) : |layerAvg L n x| ≤ 1 := by
  rw [abs_of_nonneg (layerAvg_nonneg L n x)]; exact layerAvg_le_one L n x

/-- A layer average is `1` at a point lying in all layers `L j`, `j < n`, when `n ≥ 1`. -/
lemma layerAvg_eq_one {L : ℕ → Set α} {n : ℕ} (hn : 1 ≤ n) {x : α}
    (hx : ∀ j < n, x ∈ L j) : layerAvg L n x = 1 := by
  unfold layerAvg
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun j hj =>
    Set.indicator_of_mem (hx j (Finset.mem_range.1 hj)) _]
  simp [hn']

/-- A layer average vanishes at a point lying in none of the layers `L j`, `j < n`. -/
lemma layerAvg_eq_zero {L : ℕ → Set α} {n : ℕ} {x : α}
    (hx : ∀ j < n, x ∉ L j) : layerAvg L n x = 0 := by
  unfold layerAvg
  rw [Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hx j (Finset.mem_range.1 hj)) _]
  simp

lemma mem_of_layerAvg_ne_zero {L : ℕ → Set α} {n : ℕ} {x : α} (hx : layerAvg L n x ≠ 0) :
    ∃ j < n, x ∈ L j := by
  by_contra h
  push_neg at h
  exact hx (layerAvg_eq_zero h)

/-- One-sided finite-layer counting: if `x ∈ L j` forces `x' ∈ L (j+1)`, then the layer count of
`x` exceeds that of `x'` by at most one. -/
lemma sum_indicator_le_succ {L : ℕ → Set α} (n : ℕ) {x x' : α}
    (h : ∀ j, x ∈ L j → x' ∈ L (j + 1)) :
    ∑ j ∈ Finset.range n, (L j).indicator (fun _ => (1 : ℝ)) x ≤
      ∑ j ∈ Finset.range n, (L j).indicator (fun _ => (1 : ℝ)) x' + 1 := by
  have hstep : ∀ j, (L j).indicator (fun _ => (1 : ℝ)) x ≤
      (L (j + 1)).indicator (fun _ => (1 : ℝ)) x' := by
    intro j
    by_cases hj : x ∈ L j
    · rw [Set.indicator_of_mem hj, Set.indicator_of_mem (h j hj)]
    · rw [Set.indicator_of_notMem hj]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h0 : 0 ≤ (L 0).indicator (fun _ => (1 : ℝ)) x' :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hn1 : (L n).indicator (fun _ => (1 : ℝ)) x' ≤ 1 :=
    Set.indicator_le_self' (fun _ _ => zero_le_one) x'
  calc ∑ j ∈ Finset.range n, (L j).indicator (fun _ => (1 : ℝ)) x
      ≤ ∑ j ∈ Finset.range n, (L (j + 1)).indicator (fun _ => (1 : ℝ)) x' :=
        Finset.sum_le_sum fun j _ => hstep j
    _ = ∑ j ∈ Finset.range (n + 1), (L j).indicator (fun _ => (1 : ℝ)) x' -
          (L 0).indicator (fun _ => (1 : ℝ)) x' := by
        rw [Finset.sum_range_succ']; ring
    _ = ∑ j ∈ Finset.range n, (L j).indicator (fun _ => (1 : ℝ)) x' +
          (L n).indicator (fun _ => (1 : ℝ)) x' - (L 0).indicator (fun _ => (1 : ℝ)) x' := by
        rw [Finset.sum_range_succ]
    _ ≤ _ := by linarith

/-- **Finite-layer counting lemma.**  If `x ∈ L j → x' ∈ L (j+1)` and `x' ∈ L j → x ∈ L (j+1)`
for all `j`, then `|layerAvg L n x - layerAvg L n x'| ≤ 1/n`. -/
lemma abs_layerAvg_sub_le {L : ℕ → Set α} (n : ℕ) {x x' : α}
    (h : ∀ j, x ∈ L j → x' ∈ L (j + 1)) (h' : ∀ j, x' ∈ L j → x ∈ L (j + 1)) :
    |layerAvg L n x - layerAvg L n x'| ≤ (n : ℝ)⁻¹ := by
  have h1 := sum_indicator_le_succ n h
  have h2 := sum_indicator_le_succ n h'
  unfold layerAvg
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  calc (n : ℝ)⁻¹ * |_| ≤ (n : ℝ)⁻¹ * 1 := by
        gcongr
        rw [abs_le]; constructor <;> linarith
    _ = _ := mul_one _

/-- Layer averages of measurable layers are measurable. -/
lemma measurable_layerAvg [MeasurableSpace α] {L : ℕ → Set α} (hL : ∀ j, MeasurableSet (L j))
    (n : ℕ) : Measurable (layerAvg L n) := by
  unfold layerAvg
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun j _ => ?_
  exact measurable_const.indicator (hL j)

end Lovasz.Trapping
end

/- NSSTopology -/
/-!
# Elementary no-small-subgroups (NSS) lemmas

* `Lovasz.NSS.HasNoSmallSubgroups`: a topological group is NSS if some identity neighbourhood
  contains no nontrivial subgroup.
* `Lovasz.NSS.exists_power_trapping_of_compact_no_subgroup`: in a Hausdorff topological group, if
  a compact symmetric set `C ∋ 1` contains no nontrivial subgroup, then for every open identity
  neighbourhood `U` there is a finite trapping time `p ≥ 1` such that `g, g², …, g^p ∈ C`
  forces `g ∈ U`.
* `Lovasz.NSS.units_no_small_subgroups`: in the group of units of a real normed algebra, the ball
  `‖u - 1‖ < 1/2` contains no nontrivial subgroup; hence `Eˣ` is NSS
  (`Lovasz.NSS.units_hasNoSmallSubgroups`).
-/

noncomputable section

open scoped Pointwise Topology

namespace Lovasz.NSS

/-- A topological group has **no small subgroups** (is NSS) if some neighbourhood of the identity
contains no nontrivial subgroup. -/
def HasNoSmallSubgroups (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥

section PowerTrapping

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- **Compact power trapping.**  Let `C` be a compact symmetric subset of a Hausdorff topological
group, containing `1`, that contains no nontrivial subgroup.  Then for every open neighbourhood
`U` of the identity there is `p ≥ 1` such that, whenever `g, g², …, g^p ∈ C`, we have `g ∈ U`. -/
theorem exists_power_trapping_of_compact_no_subgroup {C U : Set G} (hC : IsCompact C)
    (hCinv : C⁻¹ = C) (hC1 : (1 : G) ∈ C)
    (hno : ∀ H : Subgroup G, (H : Set G) ⊆ C → H = ⊥) (hU : IsOpen U) (hU1 : (1 : G) ∈ U) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ g : G, (∀ i : ℕ, 1 ≤ i → i ≤ p → g ^ i ∈ C) → g ∈ U := by
  by_contra hcon
  push_neg at hcon
  -- the decreasing closed sets `E n = {g ∉ U : g, …, g^(n+1) ∈ C}`
  set E : ℕ → Set G := fun n => {g | ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → g ^ i ∈ C} ∩ Uᶜ with hE
  have hEmono : ∀ n, E (n + 1) ⊆ E n := fun n g hg =>
    ⟨fun i hi1 hi2 => hg.1 i hi1 (by omega), hg.2⟩
  have hEne : ∀ n, (E n).Nonempty := fun n => by
    obtain ⟨g, hg, hgU⟩ := hcon (n + 1) (by omega)
    exact ⟨g, hg, hgU⟩
  have hCc : IsClosed C := hC.isClosed
  have hEcl : ∀ n, IsClosed (E n) := by
    intro n
    refine IsClosed.inter ?_ hU.isClosed_compl
    have : {g : G | ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → g ^ i ∈ C} =
        ⋂ i : ℕ, ⋂ (_ : 1 ≤ i), ⋂ (_ : i ≤ n + 1), (fun g : G => g ^ i) ⁻¹' C := by
      ext g; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      hCc.preimage (continuous_pow i)
  have hE0 : IsCompact (E 0) :=
    hC.of_isClosed_subset (hEcl 0) fun g hg => by simpa using hg.1 1 le_rfl le_rfl
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed E hEmono
    hEne hE0 hEcl
  rw [Set.mem_iInter] at hg
  have hpos : ∀ n : ℕ, g ^ n ∈ C := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hC1
    · exact (hg n).1 n hn (by omega)
  have hsub : ((Subgroup.zpowers g : Subgroup G) : Set G) ⊆ C := by
    rintro _ ⟨k, rfl⟩
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using hpos n
    · have : (g ^ n)⁻¹ ∈ C⁻¹ := by simpa using hpos n
      rw [hCinv] at this
      simpa using this
  have hbot := hno _ hsub
  have hg1 : g = 1 := by
    have : g ∈ Subgroup.zpowers g := Subgroup.mem_zpowers g
    rw [hbot] at this
    exact (Subgroup.mem_bot).1 this
  exact (hg 0).2 (hg1 ▸ hU1)

end PowerTrapping

section Units

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

/-- The key inequality: if `‖x‖ ≤ 1/2` then `‖(1 + x)² - 1‖ ≥ (3/2) ‖x‖`. -/
lemma norm_sq_sub_one_ge {x : E} (hx : ‖x‖ ≤ 1 / 2) :
    3 / 2 * ‖x‖ ≤ ‖(1 + x) * (1 + x) - 1‖ := by
  have e : (1 + x) * (1 + x) - 1 = (2 : ℝ) • x + x * x := by
    rw [two_smul]; noncomm_ring
  rw [e]
  have h1 : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by rw [norm_smul]; norm_num
  have h2 : ‖x * x‖ ≤ ‖x‖ * ‖x‖ := norm_mul_le _ _
  have h3 : ‖(2 : ℝ) • x‖ - ‖x * x‖ ≤ ‖(2 : ℝ) • x + x * x‖ := by
    have := norm_sub_le ((2 : ℝ) • x + x * x) (x * x)
    rw [add_sub_cancel_right] at this
    linarith
  have h4 : ‖x‖ * ‖x‖ ≤ 1 / 2 * ‖x‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  linarith

/-- **Units of a real normed algebra have no small subgroups.**  A subgroup of `Eˣ` all of whose
elements satisfy `‖u - 1‖ < 1/2` is trivial. -/
theorem units_no_small_subgroups (H : Subgroup Eˣ) (hH : ∀ u ∈ H, ‖(u : E) - 1‖ < 1 / 2) :
    H = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [Subgroup.mem_bot]
  set a : ℕ → ℝ := fun j => ‖((u ^ (2 ^ j) : Eˣ) : E) - 1‖ with ha
  have hlt : ∀ j, a j < 1 / 2 := fun j => hH _ (H.pow_mem hu _)
  have hstep : ∀ j, 3 / 2 * a j ≤ a (j + 1) := by
    intro j
    have := norm_sq_sub_one_ge (x := ((u ^ (2 ^ j) : Eˣ) : E) - 1) (hlt j).le
    simp only [add_sub_cancel] at this
    have e : a (j + 1) = ‖((u ^ (2 ^ j) : Eˣ) : E) * ((u ^ (2 ^ j) : Eˣ) : E) - 1‖ := by
      simp only [ha]; rw [pow_succ, pow_mul, sq, Units.val_mul]
    rw [e]; exact this
  have hgrow : ∀ j, (3 / 2 : ℝ) ^ j * a 0 ≤ a j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc (3 / 2 : ℝ) ^ (j + 1) * a 0 = 3 / 2 * ((3 / 2) ^ j * a 0) := by ring
        _ ≤ 3 / 2 * a j := by gcongr
        _ ≤ a (j + 1) := hstep j
  have ha0 : a 0 = 0 := by
    by_contra hne
    have hpos : 0 < a 0 := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / 2 / a 0) (show (1 : ℝ) < 3 / 2 by norm_num)
    have := hgrow j
    have := hlt j
    rw [div_lt_iff₀ hpos] at hj
    linarith
  have : ((u : Eˣ) : E) - 1 = 0 := by
    simpa [ha] using ha0
  exact Units.ext (sub_eq_zero.1 this)

/-- The group of units of a real normed algebra is NSS. -/
theorem units_hasNoSmallSubgroups : HasNoSmallSubgroups Eˣ := by
  refine ⟨Units.val ⁻¹' {x : E | ‖x - 1‖ < 1 / 2}, ?_, fun H hH =>
    units_no_small_subgroups H fun u hu => hH hu⟩
  apply Units.continuous_val.continuousAt.preimage_mem_nhds
  apply IsOpen.mem_nhds
  · exact isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  · simp

end Units

end Lovasz.NSS
end

/- NSSConj -/
/-!
# Small conjugation-invariant neighbourhoods

`Lovasz.NSS.exists_open_conjSet_pow_subset`: in a topological group, for a compact set `K`, a
neighbourhood `U` of the identity and `N ∈ ℕ`, there is an open symmetric identity neighbourhood
`W` with `(W^K)^N ⊆ U`, where `W^K = {k⁻¹ w k : w ∈ W, k ∈ K}` is `BGT.conjSet W K`.  This is the
topological input for the conjugated-product condition of flexible trapping (step 3 of the
construction of trapping data from an NSS model).
-/

noncomputable section

open scoped Pointwise Topology

namespace Lovasz.NSS

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

/-- For every identity neighbourhood `U` and every `N` there is an identity neighbourhood `V`
with `V^N ⊆ U`. -/
lemma exists_nhds_one_pow_subset (N : ℕ) {U : Set L} (hU : U ∈ 𝓝 (1 : L)) :
    ∃ V ∈ 𝓝 (1 : L), V ^ N ⊆ U := by
  induction N generalizing U with
  | zero => exact ⟨U, hU, by simpa using mem_of_mem_nhds hU⟩
  | succ N ih =>
    obtain ⟨V₁, hV₁o, hV₁1, hV₁⟩ := exists_open_nhds_one_mul_subset hU
    obtain ⟨V₂, hV₂, hV₂N⟩ := ih (hV₁o.mem_nhds hV₁1)
    refine ⟨V₁ ∩ V₂, Filter.inter_mem (hV₁o.mem_nhds hV₁1) hV₂, ?_⟩
    rw [pow_succ]
    refine (Set.mul_subset_mul ((Set.pow_subset_pow_left Set.inter_subset_right).trans hV₂N)
      Set.inter_subset_left).trans hV₁

/-- **Small conjugation-invariant neighbourhoods.**  For compact `K`, an identity neighbourhood
`U` and `N ∈ ℕ`, there is an open symmetric identity neighbourhood `W` with `(W^K)^N ⊆ U`. -/
theorem exists_open_conjSet_pow_subset {K U : Set L} (hK : IsCompact K) (hU : U ∈ 𝓝 (1 : L))
    (N : ℕ) : ∃ W : Set L, IsOpen W ∧ (1 : L) ∈ W ∧ W⁻¹ = W ∧ BGT.conjSet W K ^ N ⊆ U := by
  obtain ⟨U', hU', hU'N⟩ := exists_nhds_one_pow_subset N hU
  set n : Set (L × L) := {p | p.1⁻¹ * p.2 * p.1 ∈ interior U'} with hn
  have hno : IsOpen n := isOpen_interior.preimage
    ((continuous_fst.inv.mul continuous_snd).mul continuous_fst)
  have hsub : K ×ˢ ({1} : Set L) ⊆ n := by
    rintro ⟨k, w⟩ ⟨-, hw⟩
    simp only [Set.mem_singleton_iff] at hw
    subst hw
    simpa [hn] using mem_interior_iff_mem_nhds.2 hU'
  obtain ⟨u, v, -, hv, hKu, h1v, huv⟩ := generalized_tube_lemma hK isCompact_singleton hno hsub
  refine ⟨v ∩ v⁻¹, hv.inter hv.inv, ⟨h1v rfl, by simpa using h1v rfl⟩, by
    rw [Set.inter_inv, inv_inv, Set.inter_comm], ?_⟩
  refine (Set.pow_subset_pow_left ?_).trans hU'N
  rintro _ ⟨w, hw, k, hk, rfl⟩
  exact interior_subset (huv (Set.mk_mem_prod (hKu hk) hw.1))

end Lovasz.NSS
end

/- FiniteTrapping -/
/-!
# Finite trapping by a pointwise integral argument

`Lovasz.Trapping.finite_trapping`: let `G` be a Hausdorff topological group with a left Haar
measure and `U` a symmetric open identity neighbourhood with compact closure.  For every `a ≥ 0`
there is an open identity neighbourhood `V ⊆ U` such that, whenever `Q` is symmetric, contains
`1`, is contained in the union `Q(V)` of all subgroups inside `V`, and `Qⁿ ⊆ U` with `n ≥ 1`, then
`Q^(a n) ⊆ U⁴`.

The proof uses the finite averages of layer indicators
`ψ = (1/n) ∑_{j<n} 1_{Qʲ U}` and `η = (1/M) ∑_{j<M} 1_{Wʲ U}` (`FiniteTrappingLayers.lean`), and
the function `φ(x) = ∫ ψ(y) η(y⁻¹x) dμ(y)`.  All estimates are pointwise; no continuity of the
convolution and no measurability of `Q` is used.
-/

noncomputable section

open scoped Pointwise Topology
open MeasureTheory

namespace Lovasz.Trapping

variable {G : Type*} [Group G]

/-- The union `Q(V)` of all subgroups contained in `V`. -/
def smallSubgroupUnion (V : Set G) : Set G :=
  {g | ∃ H : Subgroup G, (H : Set G) ⊆ V ∧ g ∈ H}

lemma pow_mem_of_mem_smallSubgroupUnion {V : Set G} {g : G} (hg : g ∈ smallSubgroupUnion V)
    (i : ℕ) : g ^ i ∈ V := by
  obtain ⟨H, hHV, hgH⟩ := hg
  exact hHV (H.pow_mem hgH i)

/-! ### Bounded compactly supported integrands -/

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

section Integrals

variable (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

omit [Group G] [IsTopologicalGroup G] in
/-- A measurable function bounded by `c` on a compact set `K` and vanishing off `K` is integrable,
with `|∫ F| ≤ c μ(K)`. -/
lemma integrable_and_abs_integral_le {F : G → ℝ} (hF : Measurable F) {K : Set G}
    (hK : IsCompact K) {c : ℝ} (hbound : ∀ y ∈ K, |F y| ≤ c) (hzero : ∀ y ∉ K, F y = 0) :
    Integrable F μ ∧ |∫ y, F y ∂μ| ≤ c * μ.real K := by
  have hKm : MeasurableSet K := hK.measurableSet
  have hle : ∀ y, ‖F y‖ ≤ K.indicator (fun _ => c) y := by
    intro y
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy, Real.norm_eq_abs]; exact hbound y hy
    · rw [Set.indicator_of_notMem hy, hzero y hy, norm_zero]
  have hint : Integrable (K.indicator fun _ => c) μ :=
    (integrableOn_const (hK.measure_lt_top.ne)).integrable_indicator hKm
  refine ⟨hint.mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall hle), ?_⟩
  have := norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hle)
  rw [integral_indicator_const _ hKm, smul_eq_mul, Real.norm_eq_abs] at this
  linarith

/-- The convolution-type integral `φ(x) = ∫ ψ(y) η(y⁻¹x) dμ(y)`. -/
noncomputable def conv (ψ η : G → ℝ) (x : G) : ℝ := ∫ y, ψ y * η (y⁻¹ * x) ∂μ

variable {μ}

omit [T2Space G] in
lemma measurable_conv_integrand {ψ η : G → ℝ} (hψ : Measurable ψ) (hη : Measurable η) (x : G) :
    Measurable fun y => ψ y * η (y⁻¹ * x) :=
  hψ.mul (hη.comp (continuous_inv.mul continuous_const).measurable)

lemma integrable_conv_integrand {ψ η : G → ℝ} (hψ : Measurable ψ) (hη : Measurable η)
    {K : Set G} (hK : IsCompact K) {A : ℝ} (hψb : ∀ y, |ψ y| ≤ A) (hηb : ∀ z, |η z| ≤ 1)
    (hψK : ∀ y ∉ K, ψ y = 0) (x : G) : Integrable (fun y => ψ y * η (y⁻¹ * x)) μ := by
  refine (integrable_and_abs_integral_le μ (measurable_conv_integrand hψ hη x) hK
    (c := A) (fun y _ => ?_) (fun y hy => by simp [hψK y hy])).1
  rw [abs_mul]
  calc |ψ y| * |η (y⁻¹ * x)| ≤ A * 1 :=
        mul_le_mul (hψb y) (hηb _) (abs_nonneg _) ((abs_nonneg _).trans (hψb y))
    _ = A := mul_one A

/-- Pointwise estimate for differences of `φ`: if the two `η`-values differ by at most `c`
whenever `y ∈ K`, then `|φ(x) - φ(x')| ≤ A c μ(K)`. -/
lemma abs_conv_sub_le {ψ η : G → ℝ} (hψ : Measurable ψ) (hη : Measurable η)
    {K : Set G} (hK : IsCompact K) {A : ℝ} (hψb : ∀ y, |ψ y| ≤ A) (hηb : ∀ z, |η z| ≤ 1)
    (hψK : ∀ y ∉ K, ψ y = 0) (x x' : G) {c : ℝ}
    (hη' : ∀ y ∈ K, |η (y⁻¹ * x) - η (y⁻¹ * x')| ≤ c) :
    |conv μ ψ η x - conv μ ψ η x'| ≤ A * c * μ.real K := by
  unfold conv
  rw [← integral_sub (integrable_conv_integrand hψ hη hK hψb hηb hψK x)
    (integrable_conv_integrand hψ hη hK hψb hηb hψK x')]
  have hm : Measurable fun y => ψ y * η (y⁻¹ * x) - ψ y * η (y⁻¹ * x') :=
    (measurable_conv_integrand hψ hη x).sub (measurable_conv_integrand hψ hη x')
  refine (integrable_and_abs_integral_le μ hm hK (c := A * c) (fun y hy => ?_)
    (fun y hy => by simp [hψK y hy])).2
  rw [← mul_sub, abs_mul]
  exact mul_le_mul (hψb y) (hη' y hy) (abs_nonneg _) ((abs_nonneg _).trans (hψb y))

variable [μ.IsMulLeftInvariant]

/-- Left invariance: `φ(q⁻¹x) - φ` is the convolution of the difference `ψ - ψ(q⁻¹ ·)`. -/
lemma conv_sub_conv_translate {ψ η : G → ℝ} (hψ : Measurable ψ) (hη : Measurable η)
    {K : Set G} (hK : IsCompact K) {A : ℝ} (hψb : ∀ y, |ψ y| ≤ A) (hηb : ∀ z, |η z| ≤ 1)
    (hψK : ∀ y ∉ K, ψ y = 0) (q x : G) {K' : Set G} (hK' : IsCompact K')
    (hψK' : ∀ y ∉ K', ψ (q⁻¹ * y) = 0) :
    conv μ ψ η x - conv μ ψ η (q⁻¹ * x) = conv μ (fun y => ψ y - ψ (q⁻¹ * y)) η x := by
  have htr : conv μ ψ η (q⁻¹ * x) = ∫ y, ψ (q⁻¹ * y) * η (y⁻¹ * x) ∂μ := by
    unfold conv
    rw [← integral_mul_left_eq_self (fun z => ψ (q⁻¹ * z) * η (z⁻¹ * x)) q]
    congr 1; ext y
    simp only [inv_mul_cancel_left, mul_inv_rev, mul_assoc]
  have hψq : Measurable fun y => ψ (q⁻¹ * y) := hψ.comp (measurable_const_mul q⁻¹)
  rw [htr]
  unfold conv
  rw [← integral_sub (integrable_conv_integrand hψ hη hK hψb hηb hψK x)
    (integrable_conv_integrand hψq hη hK' (fun y => hψb _) hηb hψK' x)]
  congr 1; ext y; ring

end Integrals

/-! ### The core estimate -/

section Core

variable (μ : Measure G) [μ.IsHaarMeasure]

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
lemma isCompact_pow {K : Set G} (hK : IsCompact K) : ∀ n : ℕ, IsCompact (K ^ n)
  | 0 => by rw [pow_zero]; exact isCompact_singleton
  | n + 1 => by rw [pow_succ]; exact (isCompact_pow hK n).mul hK

/-- **Core finite-trapping estimate.**  Let `U` be a symmetric open identity neighbourhood, `K` a
compact set containing `U⁴`, `V ⊆ U`, `W = {k⁻¹ v k : v ∈ V, k ∈ K}` and `M ≥ 1` with `W^M ⊆ U`.
If `Q` is symmetric, contains `1`, lies in `Q(V)`, and `Qⁿ ⊆ U` with `n ≥ 1`, then every
`g ∈ Q^k` satisfies `g ∈ U⁴` as soon as `2 k μ(K) / (n M) < μ(U)`. -/
theorem core_trapping {U K V Q : Set G} (hUo : IsOpen U) (hU1 : (1 : G) ∈ U) (hUinv : U⁻¹ = U)
    (hK : IsCompact K) (hUK : U ^ 4 ⊆ K) (hVU : V ⊆ U) (hVinv : V⁻¹ = V) {M : ℕ} (hM : 1 ≤ M)
    (hWM : BGT.conjSet V K ^ M ⊆ U) (hQinv : Q⁻¹ = Q) (hQ1 : (1 : G) ∈ Q)
    (hQV : Q ⊆ smallSubgroupUnion V) {n : ℕ} (hn : 1 ≤ n) (hQn : Q ^ n ⊆ U) {k : ℕ}
    (hk : 2 * k * μ.real K / (n * M) < μ.real U) : Q ^ k ⊆ U ^ 4 := by
  classical
  set W := BGT.conjSet V K with hWdef
  set ψ := layerAvg (fun j => Q ^ j * U) n with hψdef
  set η := layerAvg (fun j => W ^ j * U) M with hηdef
  set b := μ.real K with hb
  have hU2K : U ^ 2 ⊆ K := (Set.pow_subset_pow_right hU1 (by norm_num)).trans hUK
  have hU3K : U ^ 3 ⊆ K := (Set.pow_subset_pow_right hU1 (by norm_num)).trans hUK
  have hqV : ∀ q ∈ Q, ∀ i : ℕ, q ^ i ∈ V := fun q hq i =>
    pow_mem_of_mem_smallSubgroupUnion (hQV hq) i
  have hV1 : (1 : G) ∈ V := by simpa using hqV 1 hQ1 0
  have hQi : ∀ q ∈ Q, q⁻¹ ∈ Q := fun q hq => hQinv ▸ Set.inv_mem_inv.2 hq
  have hVi : ∀ v ∈ V, v⁻¹ ∈ V := fun v hv => hVinv ▸ Set.inv_mem_inv.2 hv
  have hUi : ∀ u ∈ U, u⁻¹ ∈ U := fun u hu => hUinv ▸ Set.inv_mem_inv.2 hu
  have hWmem : ∀ v ∈ V, ∀ y ∈ K, y⁻¹ * v * y ∈ W := fun v hv y hy => ⟨v, hv, y, hy, rfl⟩
  have hWi : ∀ w ∈ W, w⁻¹ ∈ W := by
    rintro _ ⟨v, hv, y, hy, rfl⟩
    exact ⟨v⁻¹, hVi v hv, y, hy, by group⟩
  have hK1 : (1 : G) ∈ K := hUK (Set.one_mem_pow hU1)
  have hW1 : (1 : G) ∈ W := ⟨1, hV1, 1, hK1, by group⟩
  -- the layer function `ψ`
  have hψm : Measurable ψ :=
    measurable_layerAvg (fun j => (hUo.mul_left (s := Q ^ j)).measurableSet) n
  have hψb : ∀ y, |ψ y| ≤ 1 := abs_layerAvg_le_one _ _
  have hψsupp : ∀ y ∉ U ^ 2, ψ y = 0 := by
    intro y hy
    refine layerAvg_eq_zero fun j hj hyj => hy ?_
    rw [pow_two]
    exact Set.mul_subset_mul_right
      ((Set.pow_subset_pow_right hQ1 hj.le).trans hQn) hyj
  have hψK : ∀ y ∉ K, ψ y = 0 := fun y hy => hψsupp y fun h => hy (hU2K h)
  have hψ1 : ∀ y ∈ U, ψ y = 1 := fun y hy =>
    layerAvg_eq_one hn fun j _ => ⟨1, Set.one_mem_pow hQ1, y, hy, one_mul y⟩
  have hψQ : ∀ q ∈ Q, ∀ y, |ψ y - ψ (q⁻¹ * y)| ≤ (n : ℝ)⁻¹ := by
    intro q hq y
    refine abs_layerAvg_sub_le n (fun j hj => ?_) (fun j hj => ?_)
    · rw [pow_succ', mul_assoc]; exact Set.mul_mem_mul (hQi q hq) hj
    · have := Set.mul_mem_mul hq hj
      rw [mul_inv_cancel_left, ← mul_assoc, ← pow_succ'] at this
      exact this
  -- the layer function `η`
  have hηm : Measurable η :=
    measurable_layerAvg (fun j => (hUo.mul_left (s := W ^ j)).measurableSet) M
  have hηb : ∀ z, |η z| ≤ 1 := abs_layerAvg_le_one _ _
  have hηsupp : ∀ z ∉ U ^ 2, η z = 0 := by
    intro z hz
    refine layerAvg_eq_zero fun j hj hzj => hz ?_
    rw [pow_two]
    exact Set.mul_subset_mul_right
      ((Set.pow_subset_pow_right hW1 hj.le).trans hWM) hzj
  have hη1 : ∀ z ∈ U, η z = 1 := fun z hz =>
    layerAvg_eq_one hM fun j _ => ⟨1, Set.one_mem_pow hW1, z, hz, one_mul z⟩
  have hηW : ∀ w ∈ W, ∀ z, |η z - η (w⁻¹ * z)| ≤ (M : ℝ)⁻¹ := by
    intro w hw z
    refine abs_layerAvg_sub_le M (fun j hj => ?_) (fun j hj => ?_)
    · rw [pow_succ', mul_assoc]; exact Set.mul_mem_mul (hWi w hw) hj
    · have := Set.mul_mem_mul hw hj
      rw [mul_inv_cancel_left, ← mul_assoc, ← pow_succ'] at this
      exact this
  have hηconj : ∀ h ∈ V, ∀ y ∈ K, ∀ x,
      |η (y⁻¹ * x) - η (y⁻¹ * (h⁻¹ * x))| ≤ (M : ℝ)⁻¹ := by
    intro h hh y hy x
    have := hηW _ (hWmem h hh y hy) (y⁻¹ * x)
    convert this using 4
    group
  -- the function `φ`
  set φ := conv μ ψ η with hφdef
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hb0 : 0 ≤ b := measureReal_nonneg
  have hφh : ∀ h ∈ V, ∀ x, |φ x - φ (h⁻¹ * x)| ≤ b / M := by
    intro h hh x
    have := abs_conv_sub_le (μ := μ) hψm hηm hK hψb hηb hψK x (h⁻¹ * x)
      (fun y hy => hηconj h hh y hy x)
    calc _ ≤ 1 * (M : ℝ)⁻¹ * b := this
      _ = b / M := by ring
  have hΦ : ∀ q ∈ Q, ∀ h ∈ V, ∀ x,
      |(φ x - φ (q⁻¹ * x)) - (φ (h⁻¹ * x) - φ (q⁻¹ * (h⁻¹ * x)))| ≤ b / (n * M) := by
    intro q hq h hh x
    have hψqK : ∀ y ∉ K, ψ (q⁻¹ * y) = 0 := by
      intro y hy
      refine hψsupp _ fun hy2 => hy (hU3K ?_)
      have := Set.mul_mem_mul (hVU (by simpa using hqV q hq 1)) hy2
      rwa [mul_inv_cancel_left, ← pow_succ'] at this
    rw [conv_sub_conv_translate hψm hηm hK hψb hηb hψK q x hK hψqK,
      conv_sub_conv_translate hψm hηm hK hψb hηb hψK q (h⁻¹ * x) hK hψqK]
    have hDm : Measurable fun y => ψ y - ψ (q⁻¹ * y) :=
      hψm.sub (hψm.comp (measurable_const_mul q⁻¹))
    have hDK : ∀ y ∉ K, ψ y - ψ (q⁻¹ * y) = 0 := fun y hy => by
      rw [hψK y hy, hψqK y hy, sub_zero]
    have := abs_conv_sub_le (μ := μ) hDm hηm hK (hψQ q hq) hηb hDK x (h⁻¹ * x)
      (fun y hy => hηconj h hh y hy x)
    calc _ ≤ (n : ℝ)⁻¹ * (M : ℝ)⁻¹ * b := this
      _ = b / (n * M) := by field_simp
  -- telescoping over the powers of `q`
  have hstep : ∀ q ∈ Q, ∀ x, |φ x - φ (q⁻¹ * x)| ≤ 2 * b / (n * M) := by
    intro q hq x
    set Φ : G → ℝ := fun z => φ z - φ (q⁻¹ * z) with hΦdef
    set f : ℕ → ℝ := fun i => φ ((q ^ i)⁻¹ * x) with hfdef
    have hΦf : ∀ i, Φ ((q ^ i)⁻¹ * x) = f i - f (i + 1) := by
      intro i
      simp only [hΦdef, hfdef, pow_succ, mul_inv_rev, mul_assoc]
    have hkey : (n : ℝ) * Φ x = (f 0 - f n) +
        ∑ i ∈ Finset.range n, (Φ x - Φ ((q ^ i)⁻¹ * x)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.sum_congr rfl fun i _ => hΦf i, Finset.sum_range_sub']
      ring
    have hf0 : f 0 = φ x := by simp [hfdef]
    have h1 : |f 0 - f n| ≤ b / M := by rw [hf0]; exact hφh _ (hqV q hq n) x
    have h2 : |∑ i ∈ Finset.range n, (Φ x - Φ ((q ^ i)⁻¹ * x))| ≤ n * (b / (n * M)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ Finset.range n, |Φ x - Φ ((q ^ i)⁻¹ * x)|
          ≤ ∑ _i ∈ Finset.range n, b / (n * M) :=
            Finset.sum_le_sum fun i _ => hΦ q hq _ (hqV q hq i) x
        _ = n * (b / (n * M)) := by simp
    have h3 : |(n : ℝ) * Φ x| ≤ 2 * b / M := by
      rw [hkey]
      refine (abs_add_le _ _).trans ?_
      calc |f 0 - f n| + |∑ i ∈ Finset.range n, (Φ x - Φ ((q ^ i)⁻¹ * x))|
          ≤ b / M + n * (b / (n * M)) := add_le_add h1 h2
        _ = 2 * b / M := by field_simp; ring
    rw [abs_mul, abs_of_pos hnpos] at h3
    change |Φ x| ≤ _
    rw [le_div_iff₀ (by positivity)]
    calc |Φ x| * (n * M) = (n * |Φ x|) * M := by ring
      _ ≤ (2 * b / M) * M := by gcongr
      _ = 2 * b := by field_simp
  -- words of length `j`
  have hword : ∀ j : ℕ, ∀ g ∈ Q ^ j, ∀ x, |φ x - φ (g⁻¹ * x)| ≤ j * (2 * b / (n * M)) := by
    intro j
    induction j with
    | zero =>
      intro g hg x
      rw [pow_zero, Set.mem_one] at hg
      subst hg
      simp
    | succ j ih =>
      intro g hg x
      rw [pow_succ] at hg
      obtain ⟨g', hg', q, hq, rfl⟩ := hg
      have e : (g' * q)⁻¹ * x = q⁻¹ * (g'⁻¹ * x) := by group
      rw [e]
      calc |φ x - φ (q⁻¹ * (g'⁻¹ * x))|
          ≤ |φ x - φ (g'⁻¹ * x)| + |φ (g'⁻¹ * x) - φ (q⁻¹ * (g'⁻¹ * x))| := abs_sub_le _ _ _
        _ ≤ j * (2 * b / (n * M)) + 2 * b / (n * M) := add_le_add (ih g' hg' x) (hstep q hq _)
        _ = ((j + 1 : ℕ) : ℝ) * (2 * b / (n * M)) := by push_cast; ring
  -- `φ(1) ≥ μ(U)` and the support of `φ`
  have hφ1 : μ.real U ≤ φ 1 := by
    have hint := integrable_conv_integrand (μ := μ) hψm hηm hK hψb hηb hψK 1
    have hUint : Integrable (U.indicator fun _ => (1 : ℝ)) μ :=
      (integrableOn_const ((measure_mono (hU2K.trans' (by
        rw [pow_two]; exact Set.subset_mul_left U hU1))).trans_lt
          hK.measure_lt_top).ne).integrable_indicator hUo.measurableSet
    have := integral_mono hUint hint (fun y => by
      by_cases hy : y ∈ U
      · rw [Set.indicator_of_mem hy, hψ1 y hy, mul_one, hη1 _ (hUi y hy), mul_one]
      · rw [Set.indicator_of_notMem hy]
        exact mul_nonneg (layerAvg_nonneg _ _ _) (layerAvg_nonneg _ _ _))
    rwa [integral_indicator_const _ hUo.measurableSet, smul_eq_mul, mul_one] at this
  have hφsupp : ∀ x, φ x ≠ 0 → x ∈ U ^ 4 := by
    intro x hx
    by_contra hxU
    apply hx
    have : (fun y => ψ y * η (y⁻¹ * x)) = fun _ => 0 := by
      funext y
      by_contra hne
      rcases mul_ne_zero_iff.1 hne with ⟨h1, h2⟩
      have hy := not_not.1 (mt (hψsupp y) h1)
      have hy' := not_not.1 (mt (hηsupp _) h2)
      apply hxU
      have := Set.mul_mem_mul hy hy'
      rwa [mul_inv_cancel_left, ← pow_add] at this
    change ∫ y, ψ y * η (y⁻¹ * x) ∂μ = 0
    rw [this, integral_zero]
  -- conclusion
  intro g hg
  have hbound := hword k g hg 1
  have hlt : (k : ℝ) * (2 * b / (n * M)) < μ.real U := by
    calc (k : ℝ) * (2 * b / (n * M)) = 2 * k * b / (n * M) := by ring
      _ < μ.real U := hk
  have hpos : 0 < φ (g⁻¹ * 1) := by
    have := (abs_le.1 hbound).2
    linarith
  have hmem := hφsupp _ hpos.ne'
  rw [mul_one] at hmem
  have : g ∈ (U ^ 4)⁻¹ := Set.inv_mem_inv.1 (by simpa using hmem)
  rwa [← inv_pow, hUinv] at this

include μ in
/-- **Finite trapping** (measure form).  Let `U` be a symmetric open identity neighbourhood with
compact closure in a Hausdorff topological group carrying a left Haar measure `μ`.  For every `a` there is a
symmetric open identity neighbourhood `V ⊆ U` such that, whenever `Q` is symmetric, contains `1`,
is contained in the union `Q(V)` of all subgroups inside `V`, `n ≥ 1` and `Qⁿ ⊆ U`, one has
`Q^(a n) ⊆ U⁴`. -/
theorem finite_trapping_of_haar {U : Set G} (hUo : IsOpen U) (hU1 : (1 : G) ∈ U) (hUinv : U⁻¹ = U)
    (hUc : IsCompact (closure U)) (a : ℕ) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ V⁻¹ = V ∧ V ⊆ U ∧
      ∀ Q : Set G, Q⁻¹ = Q → (1 : G) ∈ Q → Q ⊆ smallSubgroupUnion V →
        ∀ n : ℕ, 1 ≤ n → Q ^ n ⊆ U → Q ^ (a * n) ⊆ U ^ 4 := by
  set K := closure U ^ 4 with hKdef
  have hK : IsCompact K := isCompact_pow hUc 4
  have hUK : U ^ 4 ⊆ K := Set.pow_subset_pow_left subset_closure
  have hu : 0 < μ.real U := by
    have h1 : 0 < μ U := hUo.measure_pos μ ⟨1, hU1⟩
    have h2 : μ U < ⊤ := (measure_mono subset_closure).trans_lt hUc.measure_lt_top
    exact ENNReal.toReal_pos h1.ne' h2.ne
  set b := μ.real K with hb
  have hb0 : 0 ≤ b := measureReal_nonneg
  set M : ℕ := ⌈2 * a * b / μ.real U⌉₊ + 1 with hMdef
  have hM : 1 ≤ M := by omega
  have hMgt : 2 * a * b / μ.real U < M := by
    rw [hMdef]; push_cast
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  obtain ⟨W, hWo, hW1, hWinv, hWM⟩ :=
    NSS.exists_open_conjSet_pow_subset hK (hUo.mem_nhds hU1) M
  refine ⟨W ∩ U, hWo.inter hUo, ⟨hW1, hU1⟩, by rw [Set.inter_inv, hWinv, hUinv],
    Set.inter_subset_right, ?_⟩
  intro Q hQinv hQ1 hQV n hn hQn
  refine core_trapping μ hUo hU1 hUinv hK hUK Set.inter_subset_right
    (by rw [Set.inter_inv, hWinv, hUinv]) hM ?_ hQinv hQ1 hQV hn hQn ?_
  · refine (Set.pow_subset_pow_left ?_).trans hWM
    rintro _ ⟨v, hv, y, hy, rfl⟩
    exact ⟨v, hv.1, y, hy, rfl⟩
  · have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have : 2 * a * b < μ.real U * M := by rw [div_lt_iff₀ hu] at hMgt; linarith
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith

end Core

/-- **Finite trapping.**  Let `U` be a symmetric open identity neighbourhood with compact closure
in a locally compact Hausdorff group.  For every `a` there is a symmetric open identity
neighbourhood `V ⊆ U` such that, whenever `Q` is symmetric, contains `1`, is contained in the union
`Q(V)` of all subgroups inside `V`, `n ≥ 1` and `Qⁿ ⊆ U`, one has `Q^(a n) ⊆ U⁴`. -/
theorem finite_trapping {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {U : Set G} (hUo : IsOpen U) (hU1 : (1 : G) ∈ U)
    (hUinv : U⁻¹ = U) (hUc : IsCompact (closure U)) (a : ℕ) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ V⁻¹ = V ∧ V ⊆ U ∧
      ∀ Q : Set G, Q⁻¹ = Q → (1 : G) ∈ Q → Q ⊆ smallSubgroupUnion V →
        ∀ n : ℕ, 1 ≤ n → Q ^ n ⊆ U → Q ^ (a * n) ⊆ U ^ 4 := by
  borelize G
  exact finite_trapping_of_haar (Measure.haar : Measure G) hUo hU1 hUinv hUc a

end Lovasz.Trapping
end

/- CompactSetUltralimit -/
/-!
# Ultralimits of sets

For an ultrafilter `𝒰` on an index type `ι` and sets `S i` in a topological space, the
*ultralimit* `ultraLimSet 𝒰 S` is the set of points `x` such that every open neighbourhood of `x`
meets `S i` for `𝒰`-almost every `i`.  (Equivalently it is `⋂_{I ∈ 𝒰} closure (⋃_{i ∈ I} S i)`.)
This replaces Hausdorff-distance limits of compact sets: no hyperspace and no metric are used.

Main facts:
* `ultraLimSet_isClosed`;
* `mem_ultraLimSet_of_tendsto`: ultrafilter limits of points `x i ∈ S i` lie in the ultralimit;
* `ultraLimSet_subset_of_eventually`: if `S i ⊆ C` eventually with `C` closed then the ultralimit
  lies in `C`;
* `eventually_subset_of_ultraLimSet_subset`: if all `S i` lie in a compact `K` and the ultralimit
  lies in an open `O`, then `S i ⊆ O` eventually;
* group facts: `one_mem_ultraLimSet`, `inv_mem_ultraLimSet`, `mul_mem_ultraLimSet`, and
  `ultraLimSet_pow_subset` (`S i ^ j ⊆ C` eventually, `C` closed ⇒ `E ^ j ⊆ C`).
-/

noncomputable section

open scoped Pointwise Topology
open Filter

namespace Lovasz.Ultralimit

variable {ι X : Type*} [TopologicalSpace X]

/-- The ultralimit of a family of sets along an ultrafilter. -/
def ultraLimSet (𝒰 : Ultrafilter ι) (S : ι → Set X) : Set X :=
  {x | ∀ O : Set X, IsOpen O → x ∈ O → ∀ᶠ i in (𝒰 : Filter ι), (S i ∩ O).Nonempty}

variable {𝒰 : Ultrafilter ι} {S : ι → Set X}

lemma ultraLimSet_isClosed (𝒰 : Ultrafilter ι) (S : ι → Set X) :
    IsClosed (ultraLimSet 𝒰 S) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  simp only [ultraLimSet, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall] at hx
  obtain ⟨O, hO, hxO, hev⟩ := hx
  exact ⟨O, fun y hyO hy => hev (hy O hO hyO), hO, hxO⟩

/-- Ultrafilter limits of points of `S i` lie in the ultralimit. -/
lemma mem_ultraLimSet_of_tendsto {x : ι → X} {y : X}
    (hx : ∀ᶠ i in (𝒰 : Filter ι), x i ∈ S i) (hy : Tendsto x (𝒰 : Filter ι) (𝓝 y)) :
    y ∈ ultraLimSet 𝒰 S := by
  intro O hO hyO
  filter_upwards [hx, hy (hO.mem_nhds hyO)] with i hi hi' using ⟨x i, hi, hi'⟩

/-- If eventually `S i ⊆ C` with `C` closed, the ultralimit lies in `C`. -/
lemma ultraLimSet_subset_of_eventually {C : Set X} (hC : IsClosed C)
    (hS : ∀ᶠ i in (𝒰 : Filter ι), S i ⊆ C) : ultraLimSet 𝒰 S ⊆ C := by
  intro x hx
  by_contra hxC
  have := hx Cᶜ hC.isOpen_compl hxC
  obtain ⟨i, hi, hi'⟩ := (this.and hS).exists
  obtain ⟨y, hyS, hyC⟩ := hi
  exact hyC (hi' hyS)

/-- Monotonicity of the ultralimit under eventual inclusion. -/
lemma ultraLimSet_mono {T : ι → Set X} (h : ∀ᶠ i in (𝒰 : Filter ι), S i ⊆ T i) :
    ultraLimSet 𝒰 S ⊆ ultraLimSet 𝒰 T := by
  intro x hx O hO hxO
  filter_upwards [hx O hO hxO, h] with i hi hi'
  obtain ⟨y, hyS, hyO⟩ := hi
  exact ⟨y, hi' hyS, hyO⟩

/-- Points chosen in the `S i` inside a compact set have an ultrafilter limit in the
ultralimit. -/
lemma exists_tendsto_of_isCompact {K : Set X} (hK : IsCompact K) {x : ι → X}
    (hx : ∀ᶠ i in (𝒰 : Filter ι), x i ∈ K) :
    ∃ y ∈ K, Tendsto x (𝒰 : Filter ι) (𝓝 y) := by
  have hle : (𝒰.map x : Filter X) ≤ 𝓟 K := by
    rw [Ultrafilter.coe_map, le_principal_iff]; exact hx
  obtain ⟨y, hyK, hy⟩ := hK.ultrafilter_le_nhds (𝒰.map x) hle
  exact ⟨y, hyK, hy⟩

/-- If the `S i` eventually lie in a compact `K` and the ultralimit lies in an open `O`, then
eventually `S i ⊆ O`. -/
lemma eventually_subset_of_ultraLimSet_subset {K O : Set X} (hK : IsCompact K) (hO : IsOpen O)
    (hSK : ∀ᶠ i in (𝒰 : Filter ι), S i ⊆ K) (hEO : ultraLimSet 𝒰 S ⊆ O) :
    ∀ᶠ i in (𝒰 : Filter ι), S i ⊆ O := by
  by_contra hcon
  have hbad : ∀ᶠ i in (𝒰 : Filter ι), ¬ S i ⊆ O := Ultrafilter.eventually_not.2 hcon
  obtain ⟨i₀, hi₀⟩ := (hbad.and hSK).exists
  have hne : ∀ i, ¬ S i ⊆ O → ∃ z, z ∈ S i ∧ z ∉ O := fun i hi => by
    simpa [Set.not_subset] using hi
  obtain ⟨z₀, -, -⟩ := hne i₀ hi₀.1
  classical
  let x : ι → X := fun i => if h : ¬ S i ⊆ O then (hne i h).choose else z₀
  have hxS : ∀ᶠ i in (𝒰 : Filter ι), x i ∈ S i ∧ x i ∉ O := by
    filter_upwards [hbad] with i hi
    simp only [x, dif_pos hi]
    exact (hne i hi).choose_spec
  have hxK : ∀ᶠ i in (𝒰 : Filter ι), x i ∈ K ∩ Oᶜ := by
    filter_upwards [hxS, hSK] with i hi hi' using ⟨hi' hi.1, hi.2⟩
  obtain ⟨y, hyKO, hy⟩ := exists_tendsto_of_isCompact (hK.inter_right hO.isClosed_compl) hxK
  exact hyKO.2 (hEO (mem_ultraLimSet_of_tendsto (hxS.mono fun i hi => hi.1) hy))

/-! ### Group facts -/

section Group

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {S T : ι → Set G}

omit [IsTopologicalGroup G] in
lemma one_mem_ultraLimSet (h : ∀ᶠ i in (𝒰 : Filter ι), (1 : G) ∈ S i) :
    (1 : G) ∈ ultraLimSet 𝒰 S := fun _ _ h1O => h.mono fun _ hi => ⟨1, hi, h1O⟩

lemma inv_mem_ultraLimSet (h : ∀ᶠ i in (𝒰 : Filter ι), (S i)⁻¹ = S i) {x : G}
    (hx : x ∈ ultraLimSet 𝒰 S) : x⁻¹ ∈ ultraLimSet 𝒰 S := by
  intro O hO hxO
  filter_upwards [hx O⁻¹ hO.inv (by simpa using hxO), h] with i hi hi'
  obtain ⟨y, hyS, hyO⟩ := hi
  refine ⟨y⁻¹, ?_, hyO⟩
  rw [← hi']; simpa using hyS

lemma ultraLimSet_inv_eq (h : ∀ᶠ i in (𝒰 : Filter ι), (S i)⁻¹ = S i) :
    (ultraLimSet 𝒰 S)⁻¹ = ultraLimSet 𝒰 S := by
  ext x
  refine ⟨fun hx => by simpa using inv_mem_ultraLimSet h hx, fun hx => ?_⟩
  simpa using inv_mem_ultraLimSet h hx

lemma mul_mem_ultraLimSet {x y : G} (hx : x ∈ ultraLimSet 𝒰 S) (hy : y ∈ ultraLimSet 𝒰 T) :
    x * y ∈ ultraLimSet 𝒰 (fun i => S i * T i) := by
  intro O hO hxyO
  have hmem : (fun p : G × G => p.1 * p.2) ⁻¹' O ∈ 𝓝 (x, y) :=
    (continuous_mul.isOpen_preimage O hO).mem_nhds hxyO
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hmem
  obtain ⟨A', hA'A, hA'o, hxA'⟩ := mem_nhds_iff.1 hA
  obtain ⟨B', hB'B, hB'o, hyB'⟩ := mem_nhds_iff.1 hB
  filter_upwards [hx A' hA'o hxA', hy B' hB'o hyB'] with i hi hi'
  obtain ⟨a, haS, haA⟩ := hi
  obtain ⟨b, hbT, hbB⟩ := hi'
  exact ⟨a * b, Set.mul_mem_mul haS hbT, hAB (Set.mk_mem_prod (hA'A haA) (hB'B hbB))⟩

lemma ultraLimSet_pow_subset_ultraLimSet_pow (j : ℕ) :
    ultraLimSet 𝒰 S ^ j ⊆ ultraLimSet 𝒰 (fun i => S i ^ j) := by
  induction j with
  | zero =>
    intro x hx
    rw [pow_zero, Set.mem_one] at hx
    subst hx
    exact one_mem_ultraLimSet (Eventually.of_forall fun i => by simp)
  | succ j ih =>
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have := mul_mem_ultraLimSet (ih hx) hy
    simpa [pow_succ] using this

/-- **Power bounds pass to the ultralimit.**  If `S i ^ j ⊆ C` eventually with `C` closed, then
`E ^ j ⊆ C` for the ultralimit `E`. -/
lemma ultraLimSet_pow_subset {C : Set G} (hC : IsClosed C) (j : ℕ)
    (h : ∀ᶠ i in (𝒰 : Filter ι), S i ^ j ⊆ C) : ultraLimSet 𝒰 S ^ j ⊆ C :=
  (ultraLimSet_pow_subset_ultraLimSet_pow j).trans (ultraLimSet_subset_of_eventually hC h)

end Group

end Lovasz.Ultralimit
end

/- NSSAssembly -/
/-!
# From subgroup trapping and an NSS quotient of `H` to an NSS quotient of an open subgroup

This is the algebra/topology assembly step (Section 9 of the NSS-route notes, following the
NSS-reduction part of the Gleason–Yamabe argument).  Its inputs are stated concretely:

* (subgroup trapping) every subgroup contained in `U` lies in the subgroup `H`;
* (NSS quotient of `H`) `N ≤ H` is a compact subgroup normalised by `H`, and every subgroup
  `P ≤ H` contained in an open set `O₁ ⊇ N` (with `O₁ ⊆ U`) lies in `N`.

The conclusion (`exists_open_subgroup_nss_quotient`) is that some open subgroup `L₀ ⊇ N`
normalises `N` and `L₀ ⧸ N` has no small subgroups.  No Lie theory is used.

The inputs are supplied by weak Peter–Weyl (`WeakPeterWeyl.lean`) and subgroup trapping
(`SubgroupTrapping.lean`).
-/

noncomputable section

open scoped Pointwise Topology

namespace Lovasz.NSS

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

/-- If `K` is compact with `K * K ⊆ O` for an open `O`, there is an open `A ⊇ K` with
`A * A ⊆ O`. -/
lemma exists_open_superset_mul_subset {K O : Set L} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K * K ⊆ O) : ∃ A : Set L, IsOpen A ∧ K ⊆ A ∧ A * A ⊆ O := by
  have hn : IsOpen ((fun p : L × L => p.1 * p.2) ⁻¹' O) := hO.preimage continuous_mul
  have hsub : K ×ˢ K ⊆ (fun p : L × L => p.1 * p.2) ⁻¹' O := fun p hp =>
    hKO (Set.mul_mem_mul hp.1 hp.2)
  obtain ⟨u, v, hu, hv, hKu, hKv, huv⟩ := generalized_tube_lemma hK hK hn hsub
  refine ⟨u ∩ v, hu.inter hv, Set.subset_inter hKu hKv, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact huv (Set.mk_mem_prod ha.1 hb.2)

/-- The product `P N` of a subgroup `P` normalising a subgroup `N` is a subgroup. -/
def mulOfNormalizes (P N : Subgroup L) (hPN : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N) :
    Subgroup L where
  carrier := {x | ∃ p ∈ P, ∃ n ∈ N, x = p * n}
  one_mem' := ⟨1, P.one_mem, 1, N.one_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨p₁, hp₁, n₁, hn₁, rfl⟩ ⟨p₂, hp₂, n₂, hn₂, rfl⟩
    refine ⟨p₁ * p₂, P.mul_mem hp₁ hp₂, p₂⁻¹ * n₁ * p₂⁻¹⁻¹ * n₂,
      N.mul_mem (hPN _ (P.inv_mem hp₂) _ hn₁) hn₂, by group⟩
  inv_mem' := by
    rintro _ ⟨p, hp, n, hn, rfl⟩
    exact ⟨p⁻¹, P.inv_mem hp, p * n⁻¹ * p⁻¹, hPN _ hp _ (N.inv_mem hn), by group⟩

omit [TopologicalSpace L] [IsTopologicalGroup L] in
lemma le_mulOfNormalizes (P N : Subgroup L) (hPN : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N) :
    P ≤ mulOfNormalizes P N hPN :=
  fun p hp => ⟨p, hp, 1, N.one_mem, by simp⟩

/-- **Assembly of an NSS quotient.**  Let `U` be a set such that every subgroup contained in `U`
lies in `H` (subgroup trapping).  Let `N ≤ H` be a compact subgroup normalised by `H`, and let
`O₁ ⊆ U` be an open set containing `N` such that every subgroup `P ≤ H` contained in `O₁` lies in
`N` (this is what '`H ⧸ N` is NSS' gives).  Then there is an open subgroup `L₀ ⊇ N` normalising
`N` such that `L₀ ⧸ N` has no small subgroups. -/
theorem exists_open_subgroup_nss_quotient {U O₁ : Set L} {H N : Subgroup L}
    (hNc : IsCompact (N : Set L)) (hNH : N ≤ H) (hNn : ∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N)
    (htrap : ∀ P : Subgroup L, (P : Set L) ⊆ U → P ≤ H)
    (hO₁ : IsOpen O₁) (hNO₁ : (N : Set L) ⊆ O₁) (hO₁U : O₁ ⊆ U)
    (hnss : ∀ P : Subgroup L, P ≤ H → (P : Set L) ⊆ O₁ → P ≤ N) :
    ∃ L₀ : Subgroup L, IsOpen (L₀ : Set L) ∧ N ≤ L₀ ∧
      ∃ _ : (N.subgroupOf L₀).Normal, HasNoSmallSubgroups (L₀ ⧸ N.subgroupOf L₀) := by
  have hNN : (N : Set L) * N ⊆ N := by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact N.mul_mem ha hb
  -- an open symmetric `W ⊇ N` with `W⁴ ⊆ O₁`
  obtain ⟨A, hA, hNA, hAA⟩ := exists_open_superset_mul_subset hNc hO₁ (hNN.trans hNO₁)
  obtain ⟨B, hB, hNB, hBB⟩ := exists_open_superset_mul_subset hNc hA (hNN.trans hNA)
  set W : Set L := B ∩ B⁻¹ with hW
  have hWo : IsOpen W := hB.inter hB.inv
  have hNW : (N : Set L) ⊆ W := fun n hn =>
    ⟨hNB hn, by simpa using hNB (N.inv_mem hn)⟩
  have hWinv : ∀ w ∈ W, w⁻¹ ∈ W := fun w hw => ⟨hw.2, by simpa using hw.1⟩
  have hW1 : (1 : L) ∈ W := hNW N.one_mem
  have hW4 : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, a * b * c * d ∈ O₁ := by
    intro a ha b hb c hc d hd
    have h1 : a * b ∈ A := hBB (Set.mul_mem_mul ha.1 hb.1)
    have h2 : c * d ∈ A := hBB (Set.mul_mem_mul hc.1 hd.1)
    have := hAA (Set.mul_mem_mul h1 h2)
    simpa [mul_assoc] using this
  -- key claim: subgroups inside `W³` lie in `N`
  have hkey : ∀ P : Subgroup L, (∀ x ∈ P, ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, x = a * b * c) → P ≤ N := by
    intro P hP
    have hPO : (P : Set L) ⊆ O₁ := by
      intro x hx
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hP x hx
      simpa using hW4 a ha b hb c hc 1 hW1
    have hPH : P ≤ H := htrap P (hPO.trans hO₁U)
    have hPN : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N := fun p hp n hn => hNn p (hPH hp) n hn
    set Q := mulOfNormalizes P N hPN
    have hQH : Q ≤ H := by
      rintro _ ⟨p, hp, n, hn, rfl⟩; exact H.mul_mem (hPH hp) (hNH hn)
    have hQO : (Q : Set L) ⊆ O₁ := by
      rintro _ ⟨p, hp, n, hn, rfl⟩
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hP p hp
      exact hW4 a ha b hb c hc n (hNW hn)
    exact (le_mulOfNormalizes P N hPN).trans (hnss Q hQH hQO)
  -- elements of `W` normalise `N`
  have hconj : ∀ w ∈ W, ∀ n ∈ N, w * n * w⁻¹ ∈ N := by
    intro w hw n hn
    have hle := hkey (N.map (MulAut.conj w).toMonoidHom) (by
      rintro _ ⟨m, hm, rfl⟩
      exact ⟨w, hw, m, hNW hm, w⁻¹, hWinv w hw, by simp [MulAut.conj_apply]⟩)
    exact hle ⟨n, hn, by simp [MulAut.conj_apply]⟩
  set L₀ := Subgroup.closure W with hL₀
  have hWL₀ : W ⊆ L₀ := Subgroup.subset_closure
  have hL₀o : IsOpen (L₀ : Set L) :=
    Subgroup.isOpen_of_mem_nhds L₀ (g := 1) (Filter.mem_of_superset (hWo.mem_nhds hW1) hWL₀)
  have hNL₀ : N ≤ L₀ := fun n hn => hWL₀ (hNW hn)
  have hnorm : L₀ ≤ Subgroup.normalizer (N : Set L) := by
    rw [hL₀, Subgroup.closure_le]
    intro w hw
    rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
    intro n
    constructor
    · exact hconj w hw n
    · intro h
      have := hconj w⁻¹ (hWinv w hw) _ h
      simpa [mul_assoc] using this
  have hNn₀ : (N.subgroupOf L₀).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hNL₀).2 hnorm
  refine ⟨L₀, hL₀o, hNL₀, hNn₀, ?_⟩
  -- the quotient `L₀ ⧸ N` is NSS
  set N' := N.subgroupOf L₀
  set V : Set (L₀ ⧸ N') := (QuotientGroup.mk : L₀ → L₀ ⧸ N') '' (Subtype.val ⁻¹' W) with hV
  have hVo : IsOpen V :=
    QuotientGroup.isOpenMap_coe _ (hWo.preimage continuous_subtype_val)
  have hV1 : (1 : L₀ ⧸ N') ∈ V := ⟨1, hW1, rfl⟩
  refine ⟨V, hVo.mem_nhds hV1, fun Q hQ => ?_⟩
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  set P : Subgroup L := (Q.comap (QuotientGroup.mk' N')).map L₀.subtype with hP
  have hPN : P ≤ N := hkey P (by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hQ hy
    have hzy' : z⁻¹ * y ∈ N' := QuotientGroup.eq.1 hzy
    refine ⟨z, hz, ((z⁻¹ * y : L₀) : L), hNW hzy', 1, hW1, ?_⟩
    simp)
  have hxP : (x : L) ∈ P := ⟨x, hq, rfl⟩
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  exact hPN hxP

end Lovasz.NSS
end

/- NSSRelativeTrapping -/
/-!
# Buffered relative power trapping

`Lovasz.NSS.exists_buffered_power_trapping`: let `H` be a compact subgroup of a locally compact
Hausdorff group, `N ≤ H` a compact subgroup, `U ⊇ N` open, and `O₁ ⊇ N` open such that every
subgroup `P ≤ H` contained in `O₁` lies in `N` (this is what '`H ⧸ N` is NSS' provides, see
`PeterWeyl.exists_compact_normal_nss_of_compact_subgroup`).  Then there are a symmetric open `R`
with compact closure, `N ⊆ R ⊆ U`, and `k ≥ 1` such that for every `h ∈ H`,
`h, h², …, h^k ∈ closure (R⁸)` implies `h ∈ R`.

The proof chooses `R` with `closure (R⁸) ⊆ O₁` and then finds `k` by a compactness argument
along an ultrafilter: a limit `h` of counterexamples would have all its powers in
`closure (R⁸) ∩ H ⊆ O₁`, so the cyclic group it generates lies in `N ⊆ R`, while `h ∉ R`.
No quotient topology is needed.
-/

noncomputable section

open scoped Pointwise Topology
open Filter

namespace Lovasz.NSS

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma isCompact_set_pow {K : Set G} (hK : IsCompact K) : ∀ n : ℕ, IsCompact (K ^ n)
  | 0 => by rw [pow_zero]; exact isCompact_singleton
  | n + 1 => by rw [pow_succ]; exact (isCompact_set_pow hK n).mul hK

/-- A compact subgroup `N` inside an open set `O` has an open neighbourhood `C ⊇ N` with
`C⁸ ⊆ O`. -/
lemma exists_open_superset_pow_eight_subset {N : Subgroup G} (hNc : IsCompact (N : Set G))
    {O : Set G} (hO : IsOpen O) (hNO : (N : Set G) ⊆ O) :
    ∃ C : Set G, IsOpen C ∧ (N : Set G) ⊆ C ∧ C ^ 8 ⊆ O := by
  have hNN : (N : Set G) * N ⊆ N := by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact N.mul_mem ha hb
  obtain ⟨A, hA, hNA, hAA⟩ := exists_open_superset_mul_subset hNc hO (hNN.trans hNO)
  obtain ⟨B, hB, hNB, hBB⟩ := exists_open_superset_mul_subset hNc hA (hNN.trans hNA)
  obtain ⟨C, hC, hNC, hCC⟩ := exists_open_superset_mul_subset hNc hB (hNN.trans hNB)
  refine ⟨C, hC, hNC, ?_⟩
  have e : C ^ 8 = ((C ^ 2) ^ 2) ^ 2 := by rw [← pow_mul, ← pow_mul]
  have h2 : C ^ 2 ⊆ B := by rw [pow_two]; exact hCC
  have h4 : (C ^ 2) ^ 2 ⊆ A := by
    rw [pow_two]; exact (Set.mul_subset_mul h2 h2).trans hBB
  rw [e, pow_two]
  exact (Set.mul_subset_mul h4 h4).trans hAA

variable [T2Space G] [LocallyCompactSpace G]

/-- **Buffered relative power trapping.**  See the module docstring. -/
theorem exists_buffered_power_trapping {H N : Subgroup G} (hHc : IsCompact (H : Set G))
    (hNc : IsCompact (N : Set G)) {U O₁ : Set G} (hU : IsOpen U) (hNU : (N : Set G) ⊆ U)
    (hO₁ : IsOpen O₁) (hNO₁ : (N : Set G) ⊆ O₁)
    (hnss : ∀ P : Subgroup G, P ≤ H → (P : Set G) ⊆ O₁ → P ≤ N) :
    ∃ R : Set G, IsOpen R ∧ R⁻¹ = R ∧ IsCompact (closure R) ∧ (N : Set G) ⊆ R ∧ R ⊆ U ∧
      ∃ k : ℕ, 1 ≤ k ∧ ∀ h ∈ H,
        (∀ j : ℕ, 1 ≤ j → j ≤ k → h ^ j ∈ closure (R ^ 8)) → h ∈ R := by
  -- the buffer `R`
  obtain ⟨C, hC, hNC, hC8⟩ := exists_open_superset_pow_eight_subset hNc hO₁ hNO₁
  obtain ⟨R₀, hR₀, hNR₀, hR₀cl, hR₀c⟩ :=
    exists_open_between_and_isCompact_closure hNc (hC.inter hU) (Set.subset_inter hNC hNU)
  set R := R₀ ∩ R₀⁻¹ with hRdef
  have hRo : IsOpen R := hR₀.inter hR₀.inv
  have hRinv : R⁻¹ = R := by rw [hRdef, Set.inter_inv, inv_inv, Set.inter_comm]
  have hNR : (N : Set G) ⊆ R := fun n hn => ⟨hNR₀ hn, by simpa using hNR₀ (N.inv_mem hn)⟩
  have hRcl : closure R ⊆ closure R₀ := closure_mono Set.inter_subset_left
  have hRc : IsCompact (closure R) := hR₀c.of_isClosed_subset isClosed_closure hRcl
  have hRU : R ⊆ U := fun x hx => ((hR₀cl (subset_closure hx.1)).2)
  have hR8 : closure (R ^ 8) ⊆ O₁ := by
    have hc8 : IsCompact (closure R ^ 8) := isCompact_set_pow hRc 8
    refine (closure_minimal (Set.pow_subset_pow_left subset_closure) hc8.isClosed).trans ?_
    refine (Set.pow_subset_pow_left (hRcl.trans ?_)).trans hC8
    exact hR₀cl.trans Set.inter_subset_left
  refine ⟨R, hRo, hRinv, hRc, hNR, hRU, ?_⟩
  -- the trapping time `k`, by compactness
  by_contra hcon
  push_neg at hcon
  have hbad : ∀ k : ℕ, ∃ h ∈ H, (∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → h ^ j ∈ closure (R ^ 8)) ∧
      h ∉ R := fun k => hcon (k + 1) (by omega)
  choose x hxH hxpow hxR using hbad
  set 𝒰 := hyperfilter ℕ
  have hle : (𝒰.map x : Filter G) ≤ 𝓟 (H : Set G) := by
    rw [Ultrafilter.coe_map]
    exact le_principal_iff.2 (mem_map.2 (univ_mem' fun k => hxH k))
  obtain ⟨h, hhH, hlim⟩ := hHc.ultrafilter_le_nhds (𝒰.map x) hle
  have hlim' : Tendsto x (𝒰 : Filter ℕ) (𝓝 h) := hlim
  -- `h ∉ R`
  have hhR : h ∉ R := fun hh => by
    obtain ⟨k, hk⟩ := (hlim'.eventually (hRo.mem_nhds hh)).exists
    exact hxR k hk
  -- all positive powers of `h` lie in `closure (R⁸)`
  have hpow : ∀ j : ℕ, 1 ≤ j → h ^ j ∈ closure (R ^ 8) := by
    intro j hj
    have hev : ∀ᶠ k in (𝒰 : Filter ℕ), x k ^ j ∈ closure (R ^ 8) := by
      have : ∀ᶠ k in (cofinite : Filter ℕ), j ≤ k + 1 := by
        rw [Nat.cofinite_eq_atTop]
        exact eventually_atTop.2 ⟨j, fun k hk => by omega⟩
      filter_upwards [hyperfilter_le_cofinite this] with k hk using hxpow k j hj hk
    exact isClosed_closure.mem_of_tendsto (hlim'.pow j) hev
  -- the cyclic group generated by `h` lies in `O₁`, hence in `N`
  have hR8inv : (closure (R ^ 8))⁻¹ = closure (R ^ 8) := by
    rw [inv_closure, ← inv_pow, hRinv]
  have h1R : (1 : G) ∈ R := hNR N.one_mem
  have hzp : (Subgroup.zpowers h : Set G) ⊆ O₁ := by
    rintro _ ⟨m, rfl⟩
    apply hR8
    rcases Int.eq_nat_or_neg m with ⟨j, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp only [Int.natCast_zero, zpow_zero]
        exact subset_closure (Set.one_mem_pow h1R)
      · simpa using hpow j hj
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp only [Int.natCast_zero, neg_zero, zpow_zero]
        exact subset_closure (Set.one_mem_pow h1R)
      · rw [← hR8inv]
        simpa using hpow j hj
  have hzH : Subgroup.zpowers h ≤ H := (Subgroup.zpowers_le).2 hhH
  exact hhR (hNR (hnss _ hzH hzp (Subgroup.mem_zpowers h)))

end Lovasz.NSS
end

/- CompactPositiveEigen -/
/-!
# Two small facts about compact operators

The pinned Mathlib has no spectral theorem for compact operators (in particular neither the
Fredholm alternative `IsCompactOperator.hasEigenvalue_iff_mem_spectrum` nor a real-scalar
spectral-radius/norm identity is available), so the two facts needed for weak Peter–Weyl are proved
directly here.

* `Lovasz.CompactOp.exists_pos_eigenvalue_of_compact_positive`: a compact symmetric operator on a
  real Hilbert space whose quadratic form is nonnegative and somewhere positive has a positive
  eigenvalue (proved with a maximizing sequence for the quadratic form on the unit sphere).
* `Lovasz.CompactOp.finiteDimensional_eigenspace_of_compact_ne_zero`: the eigenspace of a compact
  operator at a nonzero eigenvalue is finite-dimensional.
-/

noncomputable section

open scoped InnerProductSpace Pointwise
open Filter Topology Metric

namespace Lovasz.CompactOp

section Eigenspace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

omit [CompleteSpace 𝕜] in
/-- The eigenspace `{v | T v = c • v}` of a continuous linear map is closed. -/
lemma isClosed_eigenspace (T : E →L[𝕜] E) (c : 𝕜) :
    IsClosed ((Module.End.eigenspace (T : E →ₗ[𝕜] E) c : Submodule 𝕜 E) : Set E) := by
  have : ((Module.End.eigenspace (T : E →ₗ[𝕜] E) c : Submodule 𝕜 E) : Set E) =
      {v | T v = c • v} := by
    ext v; simp
  rw [this]
  exact isClosed_eq T.continuous (continuous_const_smul c)

/-- **A nonzero eigenspace of a compact operator is finite-dimensional.** -/
theorem finiteDimensional_eigenspace_of_compact_ne_zero (T : E →L[𝕜] E)
    (hT : IsCompactOperator T) {c : 𝕜} (hc : c ≠ 0) :
    FiniteDimensional 𝕜 (Module.End.eigenspace (T : E →ₗ[𝕜] E) c) := by
  set V := Module.End.eigenspace (T : E →ₗ[𝕜] E) c
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact (1 : ℝ)
  have hKc : IsCompact (closedBall (0 : E) 1 ∩ (c⁻¹ • K)) :=
    (hK.smul c⁻¹).inter_left isClosed_closedBall
  have hemb : Topology.IsClosedEmbedding (Subtype.val : V → E) :=
    (isClosed_eigenspace T c).isClosedEmbedding_subtypeVal
  have hball : closedBall (0 : V) 1 = Subtype.val ⁻¹' (closedBall (0 : E) 1 ∩ (c⁻¹ • K)) := by
    ext ⟨v, hv⟩
    simp only [mem_closedBall, dist_zero_right, Set.mem_preimage, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨by simpa using h, ?_⟩
      have hTv : T v = c • v := Module.End.mem_eigenspace_iff.1 hv
      refine ⟨T v, hTK ⟨v, by simpa using h, rfl⟩, ?_⟩
      simp [hTv, smul_smul, inv_mul_cancel₀ hc]
    · rintro ⟨h, -⟩
      simpa using h
  have : IsCompact (closedBall (0 : V) 1) := by
    rw [hball]; exact hemb.isCompact_preimage hKc
  exact FiniteDimensional.of_isCompact_closedBall₀ 𝕜 one_pos this

end Eigenspace

section Positive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy–Schwarz for the nonnegative symmetric form `(x, y) ↦ ⟪T x, y⟫`. -/
lemma inner_sq_le_of_nonneg (T : E →L[ℝ] E) (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (x y : E) :
    ⟪T x, y⟫_ℝ ^ 2 ≤ ⟪T x, x⟫_ℝ * ⟪T y, y⟫_ℝ := by
  have key : ∀ t : ℝ, 0 ≤ ⟪T y, y⟫_ℝ * (t * t) + 2 * ⟪T x, y⟫_ℝ * t + ⟪T x, x⟫_ℝ := by
    intro t
    have h := hpos (x + t • y)
    have hyx : ⟪T y, x⟫_ℝ = ⟪T x, y⟫_ℝ := by
      rw [hsym, real_inner_comm]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real] at h
    rw [hyx] at h
    nlinarith [h]
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith [this]

/-- **A positive compact operator with a positive quadratic value has a positive eigenvalue.**

Let `T` be a compact symmetric operator on a real Hilbert space with `⟪T x, x⟫ ≥ 0` for all `x`
and `⟪T x₀, x₀⟫ > 0` for some `x₀`.  Then `T v = c • v` for some `c > 0` and `v ≠ 0`. -/
theorem exists_pos_eigenvalue_of_compact_positive (T : E →L[ℝ] E) (hT : IsCompactOperator T)
    (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ)
    (hx₀ : ∃ x, 0 < ⟪T x, x⟫_ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ v : E, v ≠ 0 ∧ T v = c • v := by
  set q : E → ℝ := fun x => ⟪T x, x⟫_ℝ with hq
  set S : Set ℝ := q '' sphere (0 : E) 1 with hS
  have hqbound : ∀ x, q x ≤ ‖T‖ * ‖x‖ ^ 2 := by
    intro x
    calc q x ≤ ‖T x‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ ‖T‖ * ‖x‖ * ‖x‖ := by gcongr; exact T.le_opNorm x
      _ = ‖T‖ * ‖x‖ ^ 2 := by ring
  have hbdd : BddAbove S := ⟨‖T‖, by
    rintro _ ⟨x, hx, rfl⟩
    have := hqbound x
    rw [mem_sphere_zero_iff_norm] at hx
    simpa [hx] using this⟩
  have hqscale : ∀ (x : E) (t : ℝ), q (t • x) = t ^ 2 * q x := by
    intro x t
    simp only [hq, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  -- normalizing
  have hnorm : ∀ x : E, x ≠ 0 → (‖x‖⁻¹ • x) ∈ sphere (0 : E) 1 := by
    intro x hx
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  obtain ⟨x₀, hx₀⟩ := hx₀
  have hx₀ne : x₀ ≠ 0 := by rintro rfl; simp at hx₀
  set c := sSup S with hc
  have hSne : S.Nonempty := ⟨_, ‖x₀‖⁻¹ • x₀, hnorm x₀ hx₀ne, rfl⟩
  have hcpos : 0 < c := by
    have h1 : q (‖x₀‖⁻¹ • x₀) ≤ c := le_csSup hbdd ⟨_, hnorm x₀ hx₀ne, rfl⟩
    have h2 : 0 < q (‖x₀‖⁻¹ • x₀) := by
      rw [hqscale]
      exact mul_pos (by positivity) hx₀
    linarith
  have hqle : ∀ x : E, q x ≤ c * ‖x‖ ^ 2 := by
    intro x
    by_cases hx : x = 0
    · simp [hq, hx]
    have h1 : q (‖x‖⁻¹ • x) ≤ c := le_csSup hbdd ⟨_, hnorm x hx, rfl⟩
    rw [hqscale] at h1
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [inv_pow] at h1
    have := (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ‖x‖ ^ 2)).1 h1
    linarith
  -- `‖T x‖² ≤ c * q x`
  have hTx : ∀ x : E, ‖T x‖ ^ 2 ≤ c * q x := by
    intro x
    have hcs := inner_sq_le_of_nonneg T hsym hpos x (T x)
    rw [real_inner_self_eq_norm_sq] at hcs
    have h2 := hqle (T x)
    have hq0 := hpos x
    by_cases h0 : ‖T x‖ = 0
    · rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg hcpos.le hq0
    have hpos' : 0 < ‖T x‖ ^ 2 := by positivity
    have : (‖T x‖ ^ 2) ^ 2 ≤ q x * (c * ‖T x‖ ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left h2 hq0)
    nlinarith
  -- the defect estimate on the unit sphere
  have hdefect : ∀ x : E, ‖x‖ = 1 → ‖T x - c • x‖ ^ 2 ≤ c * (c - q x) := by
    intro x hx
    rw [← real_inner_self_eq_norm_sq]
    have hsx : ⟪x, T x⟫_ℝ = q x := by rw [real_inner_comm]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hx, hsx]
    have := hTx x
    simp only [hq] at this ⊢
    nlinarith
  -- a maximizing sequence
  have hseq : ∀ n : ℕ, ∃ x : E, ‖x‖ = 1 ∧ c - 1 / ((n : ℝ) + 1) < q x := by
    intro n
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hSne
      (show c - 1 / ((n : ℝ) + 1) < c by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
    exact ⟨x, by simpa using hx, hlt⟩
  choose x hxn hxq using hseq
  have hdef0 : Tendsto (fun n => T (x n) - c • x n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun n => ‖T (x n) - c • x n‖ ^ 2) atTop (𝓝 0) := by
      have hbnd : Tendsto (fun n : ℕ => c * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul c
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) hbnd
      have h1 := hdefect (x n) (hxn n)
      have h2 : q (x n) ≤ c := le_csSup hbdd ⟨x n, by simpa using hxn n, rfl⟩
      have h3 := hxq n
      calc ‖T (x n) - c • x n‖ ^ 2 ≤ c * (c - q (x n)) := h1
        _ ≤ c * (1 / ((n : ℝ) + 1)) := by gcongr; linarith
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
  -- compactness
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact (1 : ℝ)
  obtain ⟨y, -, φ, hφ, hy⟩ := hK.tendsto_subseq (x := fun n => T (x n))
    (fun n => hTK ⟨x n, by simp [hxn n], rfl⟩)
  set v : E := c⁻¹ • y with hv
  have hxv : Tendsto (fun n => x (φ n)) atTop (𝓝 v) := by
    have h1 : Tendsto (fun n => T (x (φ n)) - (T (x (φ n)) - c • x (φ n))) atTop (𝓝 (y - 0)) :=
      hy.sub (hdef0.comp hφ.tendsto_atTop)
    have h2 : Tendsto (fun n => c⁻¹ • (T (x (φ n)) - (T (x (φ n)) - c • x (φ n)))) atTop
        (𝓝 (c⁻¹ • (y - 0))) := h1.const_smul c⁻¹
    simpa [smul_smul, inv_mul_cancel₀ hcpos.ne', hv] using h2
  have hTv : T v = c • v := by
    have h1 : Tendsto (fun n => T (x (φ n))) atTop (𝓝 (T v)) :=
      (T.continuous.tendsto v).comp hxv
    have h2 : T v = y := tendsto_nhds_unique h1 hy
    rw [h2, hv, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  have hvnorm : ‖v‖ = 1 := by
    have h1 : Tendsto (fun n => ‖x (φ n)‖) atTop (𝓝 ‖v‖) := hxv.norm
    have h2 : Tendsto (fun n => ‖x (φ n)‖) atTop (𝓝 1) := by simp [hxn]
    exact tendsto_nhds_unique h1 h2
  exact ⟨c, hcpos, v, fun h => by rw [h] at hvnorm; simp at hvnorm, hTv⟩

end Positive

end Lovasz.CompactOp
end

/- CompactCovariance -/
/-!
# Covariance operators of an orbit, and detection of a single group element

Let `H` be a compact group with a Haar probability measure `μ`, acting on a real
Hilbert space `E` by linear isometries `π : H →* (E ≃ₗᵢ[ℝ] E)`, assumed only *strongly* continuous
(`h ↦ π h x` continuous for every `x`).

For a vector `v` the covariance operator `covariance μ π v = ∫ h, R (π h v) dμ` averages the
rank-one operators `R w = ⟪w, ·⟫ • w` along the orbit of `v`.  It is compact, symmetric,
nonnegative, positive at `v` (if `v ≠ 0`) and commutes with every `π k`.

The main result is `Lovasz.Covariance.exists_finiteDimensional_invariant_moved`: if `π g ≠ 1`,
there is a finite-dimensional `H`-invariant subspace on which `π g` acts nontrivially.
-/

noncomputable section

open scoped InnerProductSpace
open MeasureTheory Filter Topology Metric

namespace Lovasz.Covariance

section RankOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rank-one operator `x ↦ ⟪w, x⟫ • w`. -/
noncomputable def rankOne (w : E) : E →L[ℝ] E := (innerSL ℝ w).smulRight w

@[simp] lemma rankOne_apply (w x : E) : rankOne w x = ⟪w, x⟫_ℝ • w := by
  simp [rankOne]

lemma continuous_rankOne : Continuous (rankOne : E → E →L[ℝ] E) := by
  unfold rankOne; fun_prop

/-- `‖R a - R b‖ ≤ (‖a‖ + ‖b‖) ‖a - b‖`. -/
lemma rankOne_norm_sub_le (a b : E) : ‖rankOne a - rankOne b‖ ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have e : (rankOne a - rankOne b) x = ⟪a - b, x⟫_ℝ • a + ⟪b, x⟫_ℝ • (a - b) := by
    simp only [ContinuousLinearMap.sub_apply, rankOne_apply, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [e]
  calc ‖⟪a - b, x⟫_ℝ • a + ⟪b, x⟫_ℝ • (a - b)‖
      ≤ ‖⟪a - b, x⟫_ℝ • a‖ + ‖⟪b, x⟫_ℝ • (a - b)‖ := norm_add_le _ _
    _ ≤ (‖a - b‖ * ‖x‖) * ‖a‖ + (‖b‖ * ‖x‖) * ‖a - b‖ := by
        rw [norm_smul, norm_smul]
        gcongr
        · exact abs_real_inner_le_norm _ _
        · exact abs_real_inner_le_norm _ _
    _ = (‖a‖ + ‖b‖) * ‖a - b‖ * ‖x‖ := by ring

/-- Rank-one operators are compact. -/
lemma isCompactOperator_rankOne (w : E) : IsCompactOperator (rankOne w) := by
  refine (isCompactOperator_iff_image_closedBall_subset_compact
    (rankOne w : E →ₗ[ℝ] E) one_pos).2 ?_
  refine ⟨(fun t : ℝ => t • w) '' Set.Icc (-‖w‖) ‖w‖,
    isCompact_Icc.image (continuous_id.smul continuous_const), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff] at hx
  refine ⟨⟪w, x⟫_ℝ, ?_, by simp⟩
  have h1 := abs_real_inner_le_norm w x
  have h2 : ‖w‖ * ‖x‖ ≤ ‖w‖ := by nlinarith [norm_nonneg w]
  exact abs_le.1 (h1.trans h2)

end RankOne

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H]
  (μ : Measure H) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (π : H →* (E ≃ₗᵢ[ℝ] E))

/-- The covariance operator `∫ h, R (π h v) dμ(h)` of the orbit of `v`. -/
noncomputable def covariance (v : E) : E →L[ℝ] E := ∫ h, rankOne (π h v) ∂μ

variable {π}

section Continuity

variable (hπ : ∀ x : E, Continuous fun h => π h x)
include hπ

omit [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H]
  [BorelSpace H] [CompleteSpace E] in
lemma continuous_rankOne_orbit (v : E) : Continuous fun h => rankOne (π h v) :=
  continuous_rankOne.comp (hπ v)

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ]
  [CompleteSpace E] in
lemma integrable_rankOne_orbit (v : E) : Integrable (fun h => rankOne (π h v)) μ :=
  (continuous_rankOne_orbit hπ v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ] [CompleteSpace E] in
lemma covariance_apply (v x : E) :
    covariance μ π v x = ∫ h, ⟪π h v, x⟫_ℝ • π h v ∂μ := by
  rw [covariance, ContinuousLinearMap.integral_apply (integrable_rankOne_orbit μ hπ v)]
  simp

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ] [CompleteSpace E] in
lemma integrable_orbit_smul (v x : E) :
    Integrable (fun h => ⟪π h v, x⟫_ℝ • π h v) μ := by
  have := (integrable_rankOne_orbit μ hπ v).apply_continuousLinearMap x
  simpa using this

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ] in
lemma covariance_inner (v x y : E) :
    ⟪covariance μ π v x, y⟫_ℝ = ∫ h, ⟪π h v, x⟫_ℝ * ⟪π h v, y⟫_ℝ ∂μ := by
  rw [real_inner_comm, covariance_apply μ hπ, ← integral_inner (integrable_orbit_smul μ hπ v x)]
  congr 1
  ext h
  rw [inner_smul_right, real_inner_comm (π h v) y]

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ] in
lemma covariance_isSymmetric (v x y : E) :
    ⟪covariance μ π v x, y⟫_ℝ = ⟪x, covariance μ π v y⟫_ℝ := by
  rw [covariance_inner μ hπ, real_inner_comm, covariance_inner μ hπ]
  congr 1; ext h; ring

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ] in
lemma covariance_nonneg (v x : E) : 0 ≤ ⟪covariance μ π v x, x⟫_ℝ := by
  rw [covariance_inner μ hπ]
  exact integral_nonneg fun h => mul_self_nonneg _

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ] in
lemma covariance_pos_on_self {v : E} (hv : v ≠ 0) : 0 < ⟪covariance μ π v v, v⟫_ℝ := by
  rw [covariance_inner μ hπ]
  have hc : Continuous fun h => ⟪π h v, v⟫_ℝ * ⟪π h v, v⟫_ℝ := by
    have := Continuous.inner (𝕜 := ℝ) (hπ v) (continuous_const (y := v))
    exact this.mul this
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
    (HasCompactSupport.of_compactSpace _) (fun h => mul_self_nonneg _) ?_
  simp only [map_one, LinearIsometryEquiv.coe_one, id_eq, real_inner_self_eq_norm_sq]
  positivity

omit [IsProbabilityMeasure μ] in
lemma covariance_commutes (v x : E) (k : H) :
    π k (covariance μ π v x) = covariance μ π v (π k x) := by
  rw [covariance_apply μ hπ, covariance_apply μ hπ]
  have h1 : π k (∫ h, ⟪π h v, x⟫_ℝ • π h v ∂μ) = ∫ h, π k (⟪π h v, x⟫_ℝ • π h v) ∂μ :=
    ((π k).toLinearIsometry.integral_comp_comm _).symm
  rw [h1, ← integral_mul_left_eq_self (fun h => ⟪π h v, π k x⟫_ℝ • π h v) k]
  congr 1
  ext h
  simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, map_smul,
    LinearIsometryEquiv.inner_map_map]

omit [IsTopologicalGroup H] in
lemma covariance_isCompact (v : E) : IsCompactOperator (covariance μ π v) := by
  have hconv : Convex ℝ {T : E →L[ℝ] E | IsCompactOperator T} := by
    intro S hS T hT a b _ _ _
    exact (hS.smul a).add (hT.smul b)
  exact hconv.integral_mem isClosed_setOf_isCompactOperator
    (Filter.Eventually.of_forall fun h => isCompactOperator_rankOne _)
    (integrable_rankOne_orbit μ hπ v)

include μ in
/-- **Single-element detection.**  If `π g` moves some vector, there is a finite-dimensional
subspace, invariant under every `π h`, on which `π g` acts nontrivially. -/
theorem exists_finiteDimensional_invariant_moved {g : H} {x : E} (hx : π g x ≠ x) :
    ∃ V : Submodule ℝ E, FiniteDimensional ℝ V ∧ (∀ h : H, ∀ y ∈ V, π h y ∈ V) ∧
      ∃ w ∈ V, π g w ≠ w := by
  set U := π g with hU
  -- the fixed space of `U` and its orthogonal complement
  set F : Submodule ℝ E :=
    Module.End.eigenspace ((U.toContinuousLinearEquiv : E →L[ℝ] E) : E →ₗ[ℝ] E) 1 with hF
  have hmemF : ∀ y, y ∈ F ↔ U y = y := by
    intro y; simp [hF]
  set M : Submodule ℝ E := Fᗮ with hM
  set v : E := U x - x with hv
  have hv0 : v ≠ 0 := sub_ne_zero.2 hx
  have hvM : v ∈ M := by
    rw [hM, Submodule.mem_orthogonal]
    intro f hf
    have hUf : U f = f := (hmemF f).1 hf
    have : ⟪f, U x⟫_ℝ = ⟪f, x⟫_ℝ := by
      conv_lhs => rw [← hUf]
      exact U.inner_map_map f x
    rw [hv, inner_sub_right, this, sub_self]
  set C := covariance μ π v with hC
  -- `C` preserves `F`, hence (being symmetric) preserves `M`
  have hCF : ∀ f ∈ F, C f ∈ F := by
    intro f hf
    rw [hmemF] at hf ⊢
    rw [hC, hU, covariance_commutes μ hπ, ← hU, hf]
  have hCM : ∀ y ∈ M, C y ∈ M := by
    intro y hy
    rw [hM, Submodule.mem_orthogonal] at hy ⊢
    intro f hf
    rw [← covariance_isSymmetric μ hπ]
    exact hy _ (hCF f hf)
  -- the restriction of `C` to `M`
  set CM : M →L[ℝ] M := (C.comp M.subtypeL).codRestrict M (fun y => hCM y y.2) with hCMdef
  have hCMapply : ∀ y : M, (CM y : E) = C y := fun y => rfl
  have hCMc : IsCompactOperator CM := by
    have h1 : IsCompactOperator (C.comp M.subtypeL) :=
      (covariance_isCompact μ hπ v).comp_clm M.subtypeL
    exact h1.codRestrict (fun y => hCM y y.2) (Submodule.isClosed_orthogonal F)
  obtain ⟨c, hc, w, hw0, hw⟩ := Lovasz.CompactOp.exists_pos_eigenvalue_of_compact_positive CM
    hCMc
    (fun a b => by
      simp only [Submodule.coe_inner, hCMapply]
      exact covariance_isSymmetric μ hπ v a b)
    (fun a => by
      simp only [Submodule.coe_inner, hCMapply]
      exact covariance_nonneg μ hπ v a)
    ⟨⟨v, hvM⟩, by
      simp only [Submodule.coe_inner, hCMapply]
      exact covariance_pos_on_self μ hπ hv0⟩
  have hCw : C w = c • (w : E) := by
    have := congrArg Subtype.val hw
    simpa [hCMapply] using this
  refine ⟨Module.End.eigenspace (C : E →ₗ[ℝ] E) c,
    Lovasz.CompactOp.finiteDimensional_eigenspace_of_compact_ne_zero C
      (covariance_isCompact μ hπ v) hc.ne', ?_, w, ?_, ?_⟩
  · intro h y hy
    rw [Module.End.mem_eigenspace_iff] at hy ⊢
    change C (π h y) = c • π h y
    change C y = c • y at hy
    rw [hC, ← covariance_commutes μ hπ, ← hC, hy, map_smul]
  · rw [Module.End.mem_eigenspace_iff]; exact hCw
  · intro hUw
    have hwF : (w : E) ∈ F := (hmemF w).2 hUw
    have hwM : (w : E) ∈ M := w.2
    have : ⟪(w : E), (w : E)⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 hwM _ hwF
    rw [inner_self_eq_zero] at this
    exact hw0 (Subtype.ext this)

end Continuity

end Lovasz.Covariance
end

/- WeakPeterWeyl -/
/-!
# Weak Peter–Weyl for compact groups, and compact NSS quotients

* `Lovasz.PeterWeyl.leftReg`: the left regular representation of a compact group on `L²(H, μ)`,
  `(leftReg μ g f)(x) = f (g⁻¹ x)`, by linear isometries.  Its strong continuity is Mathlib's
  continuity of the `Hᵈᵐᵃ`-action on `Lp`.
* `Lovasz.PeterWeyl.leftReg_moves`: the regular representation is faithful.
* `Lovasz.PeterWeyl.exists_invariant_subspace_fixer_subset`: for an open `O ∋ 1` there is a
  finite-dimensional invariant subspace of `L²(H, μ)` whose pointwise fixer lies in `O`
  (covariance operators + single-element detection + compactness of `Oᶜ`).
* `Lovasz.PeterWeyl.weak_peter_weyl`: every compact Hausdorff group has, for each open `O ∋ 1`,
  a continuous orthogonal finite-dimensional representation whose kernel lies in `O`.
* `Lovasz.PeterWeyl.exists_normal_nss_quotient`: there is a closed normal `N ⊆ O` such that `H ⧸ N`
  has no small subgroups, together with the concrete 'subgroups near `N` lie in `N`' form used
  in `NSSAssembly.lean`.
-/

noncomputable section

open scoped ENNReal Pointwise Topology
open MeasureTheory DomMulAct Filter

namespace Lovasz.PeterWeyl

/-! ### Restricting an isometric action to an invariant subspace -/

section Restrict

variable {H : Type*} [Group H] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (π : H →* (E ≃ₗᵢ[ℝ] E)) (V : Submodule ℝ E) (hV : ∀ h : H, ∀ y ∈ V, π h y ∈ V)

/-- The restriction of `π h` to an invariant subspace, as a continuous linear map. -/
noncomputable def restrictCLM (h : H) : V →L[ℝ] V :=
  (((π h).toContinuousLinearEquiv : E →L[ℝ] E).comp V.subtypeL).codRestrict V
    (fun y => hV h y y.2)

@[simp] lemma coe_restrictCLM_apply (h : H) (y : V) :
    ((restrictCLM π V hV h y : V) : E) = π h y := rfl

/-- The restricted representation `H →* (V →L[ℝ] V)ˣ`. -/
noncomputable def restrictRep : H →* (V →L[ℝ] V)ˣ where
  toFun h :=
    { val := restrictCLM π V hV h
      inv := restrictCLM π V hV h⁻¹
      val_inv := by
        ext y
        change π h (π h⁻¹ y) = y
        rw [show π h (π h⁻¹ y) = (π h * π h⁻¹) y from rfl, ← map_mul, mul_inv_cancel, map_one]
        rfl
      inv_val := by
        ext y
        change π h⁻¹ (π h y) = y
        rw [show π h⁻¹ (π h y) = (π h⁻¹ * π h) y from rfl, ← map_mul, inv_mul_cancel, map_one]
        rfl }
  map_one' := by
    ext y
    change π 1 y = y
    rw [map_one]; rfl
  map_mul' g h := by
    ext y
    change π (g * h) y = π g (π h y)
    rw [map_mul]; rfl

lemma restrictRep_apply (h : H) (y : V) :
    (((restrictRep π V hV h : V →L[ℝ] V) y : V) : E) = π h y := rfl

lemma norm_restrictRep_apply (h : H) (y : V) :
    ‖(restrictRep π V hV h : V →L[ℝ] V) y‖ = ‖y‖ := by
  rw [← Submodule.norm_coe, restrictRep_apply, LinearIsometryEquiv.norm_map, Submodule.norm_coe]

lemma restrictRep_eq_one_iff (h : H) :
    restrictRep π V hV h = 1 ↔ ∀ y ∈ V, π h y = y := by
  constructor
  · intro hh y hy
    have := congrArg (fun u : (V →L[ℝ] V)ˣ => (((u : V →L[ℝ] V) ⟨y, hy⟩ : V) : E)) hh
    simpa [restrictRep_apply] using this
  · intro hh
    ext y
    simp [restrictRep_apply, hh y y.2]

lemma continuous_restrictRep [TopologicalSpace H] [IsTopologicalGroup H] [FiniteDimensional ℝ V]
    (hπ : ∀ x : E, Continuous fun h => π h x) : Continuous (restrictRep π V hV) := by
  have hval : ∀ f : H → H, Continuous f →
      Continuous fun h => (restrictCLM π V hV (f h) : V →L[ℝ] V) := by
    intro f hf
    rw [continuous_clm_apply]
    intro y
    exact ((hπ y).comp hf).subtype_mk _
  rw [Units.continuous_iff]
  exact ⟨hval id continuous_id, hval (·⁻¹) continuous_inv⟩

end Restrict

/-! ### The left regular representation -/

section Regular

local instance fact_two_ne_top : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [T2Space H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]

/-- The left regular representation of `H` on `L²(H, μ)`: `(leftReg μ g f)(x) = f (g⁻¹ x)`. -/
noncomputable def leftReg : H →* (Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ) where
  toFun g :=
    { DistribMulAction.toLinearEquiv ℝ (Lp ℝ 2 μ) (mk g⁻¹) with
      norm_map' := norm_smul_Lp _ }
  map_one' := by
    ext1 f
    simp
  map_mul' g h := by
    ext1 f
    simp
    letI : SemigroupAction Hᵈᵐᵃ (Lp ℝ 2 μ) :=
      (inferInstance : MulAction Hᵈᵐᵃ (Lp ℝ 2 μ)).toSemigroupAction
    exact mul_smul ((mk g)⁻¹) ((mk h)⁻¹) f

omit [CompactSpace H] [T2Space H] in
lemma leftReg_apply (g : H) (f : Lp ℝ 2 μ) : leftReg μ g f = mk g⁻¹ • f := rfl

/-- Strong continuity of the left regular representation. -/
lemma continuous_leftReg (f : Lp ℝ 2 μ) : Continuous fun g => leftReg μ g f := by
  simp only [leftReg_apply]
  exact (continuous_mk.comp continuous_inv).smul continuous_const

/-- The left regular representation is faithful. -/
lemma leftReg_moves [IsFiniteMeasure μ] {g : H} (hg : g ≠ 1) : ∃ f, leftReg μ g f ≠ f := by
  obtain ⟨u, hu, hu1, hug⟩ := CompletelyRegularSpace.completely_regular (1 : H) {g⁻¹}
    isClosed_singleton (by simpa [eq_comm] using hg)
  set F : C(H, ℝ) := ⟨fun x => (u x : ℝ), continuous_subtype_val.comp hu⟩ with hF
  set G : C(H, ℝ) := F.comp ⟨fun x => g⁻¹ * x, continuous_const.mul continuous_id⟩ with hG
  refine ⟨ContinuousMap.toLp 2 μ ℝ F, fun heq => ?_⟩
  have htrans : leftReg μ g (ContinuousMap.toLp 2 μ ℝ F) = ContinuousMap.toLp 2 μ ℝ G := by
    apply Lp.ext
    rw [leftReg_apply]
    refine (smul_Lp_ae_eq _ _).trans ?_
    refine EventuallyEq.trans ?_ (ContinuousMap.coeFn_toLp μ G).symm
    have := (measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ F)
    simpa [Function.comp_def, hG] using this
  rw [htrans] at heq
  have hGF : G = F := ContinuousMap.toLp_injective μ heq
  have := congrArg (fun k : C(H, ℝ) => k 1) hGF
  simp only [hG, hF, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_one] at this
  rw [hug (Set.mem_singleton _), hu1] at this
  simp at this

/-- **Finite-dimensional invariant subspace with small fixer.**  For an open `O ∋ 1` there is a
finite-dimensional subspace of `L²(H, μ)`, invariant under the left regular representation,
such that every `h` fixing it pointwise lies in `O`. -/
theorem exists_invariant_subspace_fixer_subset [IsProbabilityMeasure μ] {O : Set H}
    (hO : IsOpen O) (h1 : (1 : H) ∈ O) :
    ∃ V : Submodule ℝ (Lp ℝ 2 μ), FiniteDimensional ℝ V ∧
      (∀ h : H, ∀ y ∈ V, leftReg μ h y ∈ V) ∧
      ∀ h : H, (∀ y ∈ V, leftReg μ h y = y) → h ∈ O := by
  have hdet : ∀ g : (Oᶜ : Set H), ∃ V : Submodule ℝ (Lp ℝ 2 μ), FiniteDimensional ℝ V ∧
      (∀ h : H, ∀ y ∈ V, leftReg μ h y ∈ V) ∧ ∃ w ∈ V, leftReg μ g w ≠ w := by
    intro g
    have hg : (g : H) ≠ 1 := fun h => g.2 (h ▸ h1)
    obtain ⟨f, hf⟩ := leftReg_moves μ hg
    exact Covariance.exists_finiteDimensional_invariant_moved μ (continuous_leftReg μ) hf
  choose V hVfd hVinv hVmove using hdet
  set W : (Oᶜ : Set H) → Set H := fun g => {h | ∃ w ∈ V g, leftReg μ h w ≠ w} with hW
  have hWo : ∀ g, IsOpen (W g) := by
    intro g
    have : W g = ⋃ w ∈ V g, {h | leftReg μ h w ≠ w} := by ext h; simp [hW]
    rw [this]
    exact isOpen_biUnion fun w _ => isOpen_ne_fun (continuous_leftReg μ w) continuous_const
  have hcover : (Oᶜ : Set H) ⊆ ⋃ g, W g := fun g hg =>
    Set.mem_iUnion.2 ⟨⟨g, hg⟩, hVmove ⟨g, hg⟩⟩
  obtain ⟨t, ht⟩ := hO.isClosed_compl.isCompact.elim_finite_subcover W hWo hcover
  haveI : ∀ g, FiniteDimensional ℝ (V g) := hVfd
  refine ⟨t.sup V, Submodule.finiteDimensional_finset_sup t V, ?_, ?_⟩
  · intro h
    have hle : t.sup V ≤ (t.sup V).comap (leftReg μ h).toLinearEquiv.toLinearMap := by
      refine Finset.sup_le fun g hg => ?_
      intro y hy
      exact Finset.le_sup (f := V) hg (hVinv g h y hy)
    exact fun y hy => hle hy
  · intro h hfix
    by_contra hhO
    obtain ⟨g, hgt, hhg⟩ := Set.mem_iUnion₂.1 (ht hhO)
    obtain ⟨w, hwV, hw⟩ := hhg
    exact hw (hfix w (Finset.le_sup (f := V) hgt hwV))

end Regular

/-! ### Weak Peter–Weyl and the compact NSS quotient -/

section Main

universe u

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [T2Space H]

/-- **Weak Peter–Weyl.**  For every open neighbourhood `O` of the identity in a compact Hausdorff
group `H`, there is a continuous orthogonal representation of `H` on a finite-dimensional real
inner product space whose kernel is contained in `O`. -/
theorem weak_peter_weyl {O : Set H} (hO : IsOpen O) (h1 : (1 : H) ∈ O) :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (ρ : H →* (V →L[ℝ] V)ˣ),
      Continuous ρ ∧ (∀ h v, ‖(ρ h : V →L[ℝ] V) v‖ = ‖v‖) ∧ ∀ h, ρ h = 1 → h ∈ O := by
  borelize H
  set μ : Measure H := Measure.haarMeasure ⊤ with hμ
  haveI : IsProbabilityMeasure μ := ⟨by simpa using Measure.haarMeasure_self (G := H) (K₀ := ⊤)⟩
  obtain ⟨V, hfd, hinv, hfix⟩ := exists_invariant_subspace_fixer_subset μ hO h1
  exact ⟨V, inferInstance, inferInstance, hfd, restrictRep (leftReg μ) V hinv,
    continuous_restrictRep _ _ _ (continuous_leftReg μ), norm_restrictRep_apply _ _ _,
    fun h hh => hfix h ((restrictRep_eq_one_iff _ _ _ h).1 hh)⟩

/-- **Compact NSS quotient.**  For every open neighbourhood `O` of the identity in a compact
Hausdorff group `H` there is a closed normal subgroup `N ⊆ O` such that `H ⧸ N` has no small
subgroups.  Concretely, there is an open `O₁` with `N ⊆ O₁ ⊆ O` such that every subgroup contained
in `O₁` lies in `N`. -/
theorem exists_normal_nss_quotient {O : Set H} (hO : IsOpen O) (h1 : (1 : H) ∈ O) :
    ∃ N : Subgroup H, ∃ _ : N.Normal, IsClosed (N : Set H) ∧ (N : Set H) ⊆ O ∧
      NSS.HasNoSmallSubgroups (H ⧸ N) ∧
      ∃ O₁ : Set H, IsOpen O₁ ∧ (N : Set H) ⊆ O₁ ∧ O₁ ⊆ O ∧
        ∀ P : Subgroup H, (P : Set H) ⊆ O₁ → P ≤ N := by
  obtain ⟨V, _, _, _, ρ, hρ, -, hker⟩ := weak_peter_weyl hO h1
  obtain ⟨W, hW, hWsub⟩ := NSS.units_hasNoSmallSubgroups (E := V →L[ℝ] V)
  have hmap : ∀ P : Subgroup H, (P : Set H) ⊆ ρ ⁻¹' W → P ≤ ρ.ker := by
    intro P hP
    have : P.map ρ = ⊥ := hWsub _ (by
      rintro _ ⟨p, hp, rfl⟩
      exact hP hp)
    exact (Subgroup.map_eq_bot_iff P).1 this
  refine ⟨ρ.ker, inferInstance, ?_, fun n hn => hker n hn, ?_, ?_⟩
  · have : (ρ.ker : Set H) = ρ ⁻¹' {1} := by ext; simp
    rw [this]
    exact isClosed_singleton.preimage hρ
  · set ρbar := QuotientGroup.kerLift ρ
    have hρbar : Continuous ρbar :=
      (QuotientGroup.isQuotientMap_mk ρ.ker).continuous_iff.2 hρ
    refine ⟨ρbar ⁻¹' W, hρbar.continuousAt.preimage_mem_nhds (by simpa using hW), ?_⟩
    intro Q hQ
    have : Q.map ρbar = ⊥ := hWsub _ (by
      rintro _ ⟨q, hq, rfl⟩
      exact hQ hq)
    exact (Subgroup.map_eq_bot_iff_of_injective Q (QuotientGroup.kerLift_injective ρ)).1 this
  · refine ⟨ρ ⁻¹' interior W ∩ O, isOpen_interior.preimage hρ |>.inter hO, ?_,
      Set.inter_subset_right, ?_⟩
    · intro n hn
      refine ⟨?_, hker n hn⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker] at hn
      rw [Set.mem_preimage, hn]
      exact mem_interior_iff_mem_nhds.2 hW
    · intro P hP
      exact hmap P fun p hp => interior_subset (s := W) (hP hp).1

end Main

/-! ### Compact subgroups of an ambient group -/

section Ambient

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]

/-- **Compact NSS quotient, ambient form.**  Let `H` be a compact subgroup of a Hausdorff
topological group `L` and `O` an open identity neighbourhood of `L`.  There is a compact subgroup
`N ≤ H`, normalised by `H`, with `N ⊆ O`, and an open `O₁` with `N ⊆ O₁ ⊆ O`, such that every
subgroup `P ≤ H` contained in `O₁` lies in `N` (i.e. `H ⧸ N` has no small subgroups).  This is the
compact-group input of `NSS.exists_open_subgroup_nss_quotient`. -/
theorem exists_compact_normal_nss_of_compact_subgroup {H : Subgroup L}
    (hHc : IsCompact (H : Set L)) {O : Set L} (hO : IsOpen O) (h1 : (1 : L) ∈ O) :
    ∃ N : Subgroup L, N ≤ H ∧ IsCompact (N : Set L) ∧ (∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N) ∧
      (N : Set L) ⊆ O ∧ ∃ O₁ : Set L, IsOpen O₁ ∧ (N : Set L) ⊆ O₁ ∧ O₁ ⊆ O ∧
        ∀ P : Subgroup L, P ≤ H → (P : Set L) ⊆ O₁ → P ≤ N := by
  haveI : CompactSpace H := isCompact_iff_compactSpace.1 hHc
  obtain ⟨N', hN'n, hN'c, hN'O, -, O₁', hO₁'o, hN'O₁', -, hP'⟩ :=
    exists_normal_nss_quotient (H := H) (O := Subtype.val ⁻¹' O)
      (hO.preimage continuous_subtype_val) h1
  obtain ⟨t, ht, htO₁'⟩ := isOpen_induced_iff.1 hO₁'o
  refine ⟨N'.map H.subtype, Subgroup.map_subtype_le N', ?_, ?_, ?_, t ∩ O, ht.inter hO, ?_,
    Set.inter_subset_right, ?_⟩
  · rw [Subgroup.coe_map]
    exact hN'c.isCompact.image continuous_subtype_val
  · rintro h hh _ ⟨n, hn, rfl⟩
    exact ⟨⟨h, hh⟩ * n * ⟨h, hh⟩⁻¹, hN'n.conj_mem n hn _, by simp⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact hN'O hn
  · rintro _ ⟨n, hn, rfl⟩
    refine ⟨?_, hN'O hn⟩
    have : n ∈ Subtype.val ⁻¹' t := htO₁' ▸ hN'O₁' hn
    exact this
  · intro P hPH hPO₁ p hp
    have hle := hP' (P.subgroupOf H) (by
      intro q hq
      rw [← htO₁']
      exact (hPO₁ (Subgroup.mem_subgroupOf.1 hq)).1)
    exact ⟨⟨p, hPH hp⟩, hle (Subgroup.mem_subgroupOf.2 hp), rfl⟩

/-- **NSS quotient from subgroup trapping.**  If every subgroup contained in an open identity
neighbourhood `U` lies in a compact subgroup `H`, then there are a compact subgroup `N ⊆ U` and an
open subgroup `L₀ ⊇ N`, normalising `N`, such that `L₀ ⧸ N` has no small subgroups.  The only
remaining input is the subgroup-trapping hypothesis `htrap`. -/
theorem exists_open_subgroup_nss_quotient_of_trapping {U : Set L} {H : Subgroup L}
    (hHc : IsCompact (H : Set L)) (hU : IsOpen U) (h1 : (1 : L) ∈ U)
    (htrap : ∀ P : Subgroup L, (P : Set L) ⊆ U → P ≤ H) :
    ∃ N : Subgroup L, IsCompact (N : Set L) ∧ (N : Set L) ⊆ U ∧
      ∃ L₀ : Subgroup L, IsOpen (L₀ : Set L) ∧ N ≤ L₀ ∧
        ∃ _ : (N.subgroupOf L₀).Normal, NSS.HasNoSmallSubgroups (L₀ ⧸ N.subgroupOf L₀) := by
  obtain ⟨N, hNH, hNc, hNn, hNU, O₁, hO₁, hNO₁, hO₁U, hnss⟩ :=
    exists_compact_normal_nss_of_compact_subgroup hHc hU h1
  exact ⟨N, hNc, hNU, NSS.exists_open_subgroup_nss_quotient hNc hNH hNn htrap hO₁ hNO₁ hO₁U hnss⟩

end Ambient

end Lovasz.PeterWeyl
end

/- SubgroupTrapping -/
/-!
# Subgroup trapping

Let `G` be a locally compact Hausdorff group with a countable neighbourhood basis at the identity.

* `Lovasz.Trapping.exists_smallSubgroups_closure_subset`: for every symmetric open identity
  neighbourhood `U` with compact closure there is an open identity neighbourhood `V` such that the
  subgroup generated by all subgroups contained in `V` lies in `U`.
* `Lovasz.Trapping.subgroup_trapping`: for every open `O ∋ 1` there are an open `V ∋ 1` and a
  compact subgroup `H ⊆ O` containing every subgroup contained in `V`.
* `Lovasz.Trapping.exists_open_subgroup_nss_quotient`: for every open `U ∋ 1` there are a compact
  subgroup `N ⊆ U` and an open subgroup `L₀ ⊇ N` normalising `N` with `L₀ ⧸ N` NSS.  This is
  `PeterWeyl.exists_open_subgroup_nss_quotient_of_trapping` with its trapping hypothesis
  discharged.

The proof follows the ultrafilter/buffer argument: the first-exit powers `S i = Q(V i)^(r i)` have
an ultralimit `E` whose powers stay in `closure U ^ 4` (finite trapping), so `E` generates a
compact subgroup `H`; the compact NSS quotient of `H` gives a buffer `R`; the first exits `g i`
from `R` converge to `h ∈ H \ R`, while finite trapping at `R` forces all small powers of `h` into
`closure (R⁸)`, whence `h ∈ R` by buffered power trapping.  No metric and no Hausdorff distance
is used.
-/

noncomputable section

open scoped Pointwise Topology
open Filter

namespace Lovasz.Trapping

variable {G : Type*} [Group G]

lemma smallSubgroupUnion_mono {V V' : Set G} (h : V ⊆ V') :
    smallSubgroupUnion V ⊆ smallSubgroupUnion V' := by
  rintro g ⟨H, hHV, hgH⟩; exact ⟨H, hHV.trans h, hgH⟩

lemma one_mem_smallSubgroupUnion {V : Set G} (h1 : (1 : G) ∈ V) :
    (1 : G) ∈ smallSubgroupUnion V :=
  ⟨⊥, by simpa using h1, Subgroup.one_mem _⟩

lemma smallSubgroupUnion_inv (V : Set G) : (smallSubgroupUnion V)⁻¹ = smallSubgroupUnion V := by
  ext g
  constructor
  · rintro ⟨H, hHV, hgH⟩; exact ⟨H, hHV, by simpa using H.inv_mem hgH⟩
  · rintro ⟨H, hHV, hgH⟩; exact ⟨H, hHV, H.inv_mem hgH⟩

lemma smallSubgroupUnion_subset (V : Set G) : smallSubgroupUnion V ⊆ V := by
  rintro _ ⟨H, hHV, hgH⟩; exact hHV hgH

lemma subgroup_subset_smallSubgroupUnion {V : Set G} (P : Subgroup G) (hP : (P : Set G) ⊆ V) :
    (P : Set G) ⊆ smallSubgroupUnion V := fun _ hg => ⟨P, hP, hg⟩

/-- The subgroup generated by a symmetric set `Q` is `⋃ₙ Qⁿ`; in particular it lies in `U`
if all powers do. -/
lemma closure_subset_of_pow_subset {Q U : Set G} (hQinv : Q⁻¹ = Q)
    (h : ∀ n : ℕ, Q ^ n ⊆ U) : (Subgroup.closure Q : Set G) ⊆ U := by
  let P : Subgroup G :=
    { carrier := {g | ∃ n : ℕ, g ∈ Q ^ n}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro a b ⟨m, ha⟩ ⟨n, hb⟩
        exact ⟨m + n, by rw [pow_add]; exact Set.mul_mem_mul ha hb⟩
      inv_mem' := by
        rintro a ⟨n, ha⟩
        refine ⟨n, ?_⟩
        rw [← hQinv, inv_pow]
        exact Set.inv_mem_inv.2 ha }
  have hle : Subgroup.closure Q ≤ P :=
    (Subgroup.closure_le P).2 fun q hq => ⟨1, by simpa using hq⟩
  rintro g hg
  obtain ⟨n, hn⟩ := hle hg
  exact h n hn

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
/-- A shrinking sequence of open identity neighbourhoods inside `U`: for a first-countable group,
every identity neighbourhood eventually contains `V i`. -/
lemma exists_shrinking_open_nhds [FirstCountableTopology G] {U : Set G} (hUo : IsOpen U)
    (hU1 : (1 : G) ∈ U) :
    ∃ V : ℕ → Set G, (∀ i, IsOpen (V i)) ∧ (∀ i, (1 : G) ∈ V i) ∧ (∀ i, V i ⊆ U) ∧
      ∀ W ∈ 𝓝 (1 : G), ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), V i ⊆ W := by
  obtain ⟨x, hx⟩ := (𝓝 (1 : G)).exists_antitone_basis
  refine ⟨fun i => interior (x i) ∩ U, fun i => isOpen_interior.inter hUo,
    fun i => ⟨mem_interior_iff_mem_nhds.2 (hx.mem i), hU1⟩, fun i => Set.inter_subset_right, ?_⟩
  intro W hW
  obtain ⟨i₀, -, hi₀⟩ := hx.1.mem_iff.1 hW
  have : ∀ᶠ i in (cofinite : Filter ℕ), interior (x i) ∩ U ⊆ W := by
    rw [Nat.cofinite_eq_atTop]
    exact eventually_atTop.2 ⟨i₀, fun i hi =>
      Set.inter_subset_left.trans (interior_subset.trans ((hx.antitone hi).trans hi₀))⟩
  exact hyperfilter_le_cofinite this

/-- **Subgroup trapping, core form.**  In a first-countable locally compact Hausdorff group, for
every symmetric open identity neighbourhood `U` with compact closure there is an open identity
neighbourhood `V` such that the subgroup generated by all subgroups contained in `V` lies in
`U`. -/
theorem exists_smallSubgroups_closure_subset [FirstCountableTopology G] {U : Set G}
    (hUo : IsOpen U) (hU1 : (1 : G) ∈ U) (hUinv : U⁻¹ = U) (hUc : IsCompact (closure U)) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      (Subgroup.closure (smallSubgroupUnion V) : Set G) ⊆ U := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨V, hVo, hV1, hVU, hVev⟩ := exists_shrinking_open_nhds hUo hU1
  set 𝒰 := hyperfilter ℕ with h𝒰
  set Q : ℕ → Set G := fun i => smallSubgroupUnion (V i) with hQdef
  have hQinv : ∀ i, (Q i)⁻¹ = Q i := fun i => smallSubgroupUnion_inv _
  have hQ1 : ∀ i, (1 : G) ∈ Q i := fun i => one_mem_smallSubgroupUnion (hV1 i)
  have hQV : ∀ i, Q i ⊆ V i := fun i => smallSubgroupUnion_subset _
  have hQU : ∀ i, Q i ⊆ U := fun i => (hQV i).trans (hVU i)
  -- eventual trapping inside any neighbourhood
  have hQev : ∀ W ∈ 𝓝 (1 : G), ∀ᶠ i in (𝒰 : Filter ℕ),
      Q i ⊆ smallSubgroupUnion W := fun W hW =>
    (hVev W hW).mono fun i hi => smallSubgroupUnion_mono hi
  -- first exit from `U`
  have hexit : ∀ i, ∃ n : ℕ, ¬ Q i ^ n ⊆ U := by
    intro i
    by_contra h
    push_neg at h
    exact hcon (V i) (hVo i) (hV1 i) (closure_subset_of_pow_subset (hQinv i) h)
  set e : ℕ → ℕ := fun i => Nat.find (hexit i) with hedef
  have he0 : ∀ i, e i ≠ 0 := by
    intro i h0
    have : ¬ Q i ^ e i ⊆ U := Nat.find_spec (hexit i)
    rw [h0] at this
    exact this (by simpa using hU1)
  have he1 : ∀ i, e i ≠ 1 := by
    intro i h1
    have : ¬ Q i ^ e i ⊆ U := Nat.find_spec (hexit i)
    rw [h1, pow_one] at this
    exact this (hQU i)
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, ∀ i, r i = e i - 1 := ⟨fun i => e i - 1, fun _ => rfl⟩
  have hr1 : ∀ i, 1 ≤ r i := fun i => by have := he0 i; have := he1 i; have := hr i; omega
  have hrU : ∀ i, Q i ^ r i ⊆ U := fun i => by
    have := Nat.find_min (hexit i) (show r i < e i by have := he0 i; have := hr i; omega)
    simpa using this
  have hrexit : ∀ i, ¬ Q i ^ (r i + 1) ⊆ U := fun i => by
    have : ¬ Q i ^ e i ⊆ U := Nat.find_spec (hexit i)
    rwa [show r i + 1 = e i by have := he0 i; have := hr i; omega]
  set S : ℕ → Set G := fun i => Q i ^ r i with hSdef
  have hS1 : ∀ i, (1 : G) ∈ S i := fun i => Set.one_mem_pow (hQ1 i)
  have hSinv : ∀ i, (S i)⁻¹ = S i := fun i => by
    simp only [hSdef]; rw [← inv_pow, hQinv]
  have hSU : ∀ i, S i ⊆ U := hrU
  -- the ultralimit `E` and the compact subgroup `H` it generates
  set E := Ultralimit.ultraLimSet 𝒰 S with hEdef
  have hE1 : (1 : G) ∈ E := Ultralimit.one_mem_ultraLimSet (Eventually.of_forall hS1)
  have hEinv : E⁻¹ = E := Ultralimit.ultraLimSet_inv_eq (Eventually.of_forall hSinv)
  set C := closure U ^ 4 with hCdef
  have hCc : IsCompact C := isCompact_pow hUc 4
  have hEpow : ∀ a : ℕ, E ^ a ⊆ C := by
    intro a
    obtain ⟨V', hV'o, hV'1, -, -, htrap⟩ := finite_trapping hUo hU1 hUinv hUc a
    refine Ultralimit.ultraLimSet_pow_subset hCc.isClosed a ?_
    filter_upwards [hQev V' (hV'o.mem_nhds hV'1)] with i hi
    have := htrap (Q i) (hQinv i) (hQ1 i) hi (r i) (hr1 i) (hrU i)
    simp only [hSdef]
    rw [← pow_mul, mul_comm]
    exact this.trans (Set.pow_subset_pow_left subset_closure)
  set H := (Subgroup.closure E).topologicalClosure with hHdef
  have hHC : (H : Set G) ⊆ C := by
    rw [hHdef, Subgroup.topologicalClosure_coe]
    exact closure_minimal (closure_subset_of_pow_subset hEinv hEpow) hCc.isClosed
  have hHc : IsCompact (H : Set G) :=
    hCc.of_isClosed_subset (Subgroup.isClosed_topologicalClosure _) hHC
  have hEH : E ⊆ H := fun x hx =>
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
  -- the compact NSS quotient of `H` and the buffer `R`
  obtain ⟨N, hNH, hNc, -, hNU, O₁, hO₁, hNO₁, -, hnss⟩ :=
    PeterWeyl.exists_compact_normal_nss_of_compact_subgroup hHc hUo hU1
  obtain ⟨R, hRo, hRinv, hRc, hNR, hRU, k, hk, htrapR⟩ :=
    NSS.exists_buffered_power_trapping hHc hNc hUo hNU hO₁ hNO₁ hnss
  have h1R : (1 : G) ∈ R := hNR N.one_mem
  -- first exit from `R`
  have hexitR : ∀ i, ∃ t : ℕ, ¬ Q i ^ t ⊆ R := fun i =>
    ⟨r i + 1, fun h => hrexit i (h.trans hRU)⟩
  set t : ℕ → ℕ := fun i => Nat.find (hexitR i) with htdef
  have ht0 : ∀ i, t i ≠ 0 := by
    intro i h0
    have : ¬ Q i ^ t i ⊆ R := Nat.find_spec (hexitR i)
    rw [h0] at this
    exact this (by simpa using h1R)
  have htr : ∀ i, t i ≤ r i + 1 := fun i =>
    Nat.find_min' (hexitR i) (fun h => hrexit i (h.trans hRU))
  have htR : ∀ i, Q i ^ (t i - 1) ⊆ R := fun i => by
    have := Nat.find_min (hexitR i) (show t i - 1 < t i by have := ht0 i; omega)
    simpa using this
  have hg : ∀ i, ∃ g, g ∈ Q i ^ t i ∧ g ∉ R := fun i => by
    have := Nat.find_spec (hexitR i)
    exact Set.not_subset.1 this
  choose g hgQ hgR using hg
  have hgSS : ∀ i, ∃ a ∈ S i, ∃ b ∈ S i, a * b = g i := by
    intro i
    have hsub : Q i ^ t i ⊆ S i * S i := by
      simp only [hSdef]
      rw [← pow_add]
      exact Set.pow_subset_pow_right (hQ1 i) (by have := htr i; have := hr1 i; omega)
    exact hsub (hgQ i)
  choose a ha b hb hab using hgSS
  -- limits
  have hUcl : ∀ i, S i ⊆ closure U := fun i => (hSU i).trans subset_closure
  obtain ⟨α, -, hα⟩ := Ultralimit.exists_tendsto_of_isCompact (𝒰 := 𝒰) hUc
    (Eventually.of_forall fun i => hUcl i (ha i))
  obtain ⟨β, -, hβ⟩ := Ultralimit.exists_tendsto_of_isCompact (𝒰 := 𝒰) hUc
    (Eventually.of_forall fun i => hUcl i (hb i))
  have hαE : α ∈ E := Ultralimit.mem_ultraLimSet_of_tendsto (Eventually.of_forall ha) hα
  have hβE : β ∈ E := Ultralimit.mem_ultraLimSet_of_tendsto (Eventually.of_forall hb) hβ
  have hglim : Tendsto g (𝒰 : Filter ℕ) (𝓝 (α * β)) := by
    have : g = fun i => a i * b i := funext fun i => (hab i).symm
    rw [this]; exact hα.mul hβ
  have hhH : α * β ∈ H := H.mul_mem (hEH hαE) (hEH hβE)
  have hhR : α * β ∉ R := fun hh => by
    obtain ⟨i, hi⟩ := (hglim.eventually (hRo.mem_nhds hh)).exists
    exact hgR i hi
  -- finite trapping at `R` forces the small powers of `α β` into `closure (R⁸)`
  obtain ⟨V'', hV''o, hV''1, -, -, htrap2⟩ := finite_trapping hRo h1R hRinv hRc (2 * k)
  have hevR : ∀ᶠ i in (𝒰 : Filter ℕ), Q i ⊆ R :=
    (hVev R (hRo.mem_nhds h1R)).mono fun i hi => (hQV i).trans hi
  have hpow : ∀ j : ℕ, 1 ≤ j → j ≤ k → (α * β) ^ j ∈ closure (R ^ 8) := by
    intro j hj hjk
    have hev : ∀ᶠ i in (𝒰 : Filter ℕ), g i ^ j ∈ closure (R ^ 8) := by
      filter_upwards [hevR, hQev V'' (hV''o.mem_nhds hV''1)] with i hiR hiV
      have ht2 : 2 ≤ t i := by
        by_contra hlt
        have h1 : t i = 1 := by have := ht0 i; omega
        have : ¬ Q i ^ t i ⊆ R := Nat.find_spec (hexitR i)
        rw [h1, pow_one] at this
        exact this hiR
      have hsub := htrap2 (Q i) (hQinv i) (hQ1 i) hiV (t i - 1) (by omega) (htR i)
      have hmem : g i ^ j ∈ Q i ^ (t i * j) := by
        rw [pow_mul]; exact Set.pow_mem_pow (hgQ i)
      have hle : t i * j ≤ 2 * k * (t i - 1) := by
        obtain ⟨s, hs⟩ : ∃ s, t i = s + 2 := ⟨t i - 2, by omega⟩
        rw [hs, show s + 2 - 1 = s + 1 by omega]
        nlinarith
      have h48 : R ^ 4 ⊆ R ^ 8 := Set.pow_subset_pow_right h1R (by norm_num)
      exact subset_closure (h48 (hsub (Set.pow_subset_pow_right (hQ1 i) hle hmem)))
    exact isClosed_closure.mem_of_tendsto (hglim.pow j) hev
  exact hhR (htrapR _ hhH hpow)

/-- **Subgroup trapping.**  In a first-countable locally compact Hausdorff group, for every open
`O ∋ 1` there are an open `V ∋ 1` and a compact subgroup `H ⊆ O` such that every subgroup contained
in `V` lies in `H`. -/
theorem subgroup_trapping [FirstCountableTopology G] {O : Set G} (hO : IsOpen O)
    (h1 : (1 : G) ∈ O) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ V ⊆ O ∧ ∃ H : Subgroup G, IsCompact (H : Set G) ∧
      (H : Set G) ⊆ O ∧ ∀ P : Subgroup G, (P : Set G) ⊆ V → P ≤ H := by
  obtain ⟨W, hWo, h1W, hWcl, hWc⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hO
      (Set.singleton_subset_iff.2 h1)
  set U := W ∩ W⁻¹ with hUdef
  have hUo : IsOpen U := hWo.inter hWo.inv
  have hU1 : (1 : G) ∈ U := ⟨h1W rfl, by simpa using h1W rfl⟩
  have hUinv : U⁻¹ = U := by rw [hUdef, Set.inter_inv, inv_inv, Set.inter_comm]
  have hUcl : closure U ⊆ closure W := closure_mono Set.inter_subset_left
  have hUc : IsCompact (closure U) := hWc.of_isClosed_subset isClosed_closure hUcl
  obtain ⟨V, hVo, hV1, hVsub⟩ := exists_smallSubgroups_closure_subset hUo hU1 hUinv hUc
  set H := (Subgroup.closure (smallSubgroupUnion V)).topologicalClosure with hHdef
  have hHU : (H : Set G) ⊆ closure U := by
    rw [hHdef, Subgroup.topologicalClosure_coe]; exact closure_mono hVsub
  refine ⟨V ∩ O, hVo.inter hO, ⟨hV1, h1⟩, Set.inter_subset_right, H,
    hUc.of_isClosed_subset (Subgroup.isClosed_topologicalClosure _) hHU,
    hHU.trans (hUcl.trans hWcl), ?_⟩
  intro P hP p hp
  exact Subgroup.le_topologicalClosure _
    (Subgroup.subset_closure (subgroup_subset_smallSubgroupUnion P
      (hP.trans Set.inter_subset_left) hp))

/-- **Locally compact NSS quotient.**  In a first-countable locally compact Hausdorff group, for
every open `U ∋ 1` there are a compact subgroup `N ⊆ U` and an open subgroup `L₀ ⊇ N` normalising
`N` such that `L₀ ⧸ N` has no small subgroups.  (No trapping hypothesis remains.) -/
theorem exists_open_subgroup_nss_quotient [FirstCountableTopology G] {U : Set G}
    (hU : IsOpen U) (h1 : (1 : G) ∈ U) :
    ∃ N : Subgroup G, IsCompact (N : Set G) ∧ (N : Set G) ⊆ U ∧
      ∃ L₀ : Subgroup G, IsOpen (L₀ : Set G) ∧ N ≤ L₀ ∧
        ∃ _ : (N.subgroupOf L₀).Normal, NSS.HasNoSmallSubgroups (L₀ ⧸ N.subgroupOf L₀) := by
  obtain ⟨V, hVo, hV1, hVU, H, hHc, -, htrap⟩ := subgroup_trapping hU h1
  obtain ⟨N, hNc, hNV, hrest⟩ :=
    PeterWeyl.exists_open_subgroup_nss_quotient_of_trapping hHc hVo hV1 htrap
  exact ⟨N, hNc, hNV.trans hVU, hrest⟩

end Lovasz.Trapping
end

namespace OMA.P_mo_289631_R1_H1

open scoped Topology Pointwise
open Filter

private lemma isCompact_pow_set {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {C : Set G} (hC : IsCompact C) : ∀ n : ℕ, IsCompact (C ^ n)
  | 0 => by rw [pow_zero]; exact isCompact_singleton
  | n + 1 => by rw [pow_succ]; exact (isCompact_pow_set hC n).mul hC

private lemma sigmaCompact_of_connected (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [ConnectedSpace G] :
    SigmaCompactSpace G := by
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let W : Set G := interior K₀ ∩ (interior K₀)⁻¹
  have hWo : IsOpen W := isOpen_interior.inter isOpen_interior.inv
  have h1W : (1 : G) ∈ W := ⟨mem_interior_iff_mem_nhds.mpr hK₀_nhds,
    by simpa using mem_interior_iff_mem_nhds.mpr hK₀_nhds⟩
  have hWinv : W⁻¹ = W := by ext x; simp [W, and_comm]
  let L : Subgroup G :=
    { carrier := ⋃ n : ℕ, W ^ n
      one_mem' := Set.mem_iUnion.mpr ⟨0, by simp⟩
      mul_mem' := by
        rintro a b ha hb
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨m + n, by rw [pow_add]; exact Set.mul_mem_mul hm hn⟩
      inv_mem' := by
        rintro a ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        rw [← hWinv, inv_pow]
        exact Set.inv_mem_inv.mpr hn }
  have hW_sub_L : W ⊆ (L : Set G) := fun x hx =>
    Set.mem_iUnion.mpr ⟨1, by rw [pow_one]; exact hx⟩
  have hLo : IsOpen (L : Set G) :=
    L.isOpen_of_mem_nhds (Filter.mem_of_superset (hWo.mem_nhds h1W) hW_sub_L)
  have hL_univ : (L : Set G) = Set.univ :=
    IsClopen.eq_univ ⟨L.isClosed_of_isOpen hLo, hLo⟩ ⟨1, L.one_mem⟩
  have hW_sub_K₀ : W ⊆ K₀ := Set.inter_subset_left.trans interior_subset
  refine ⟨⟨fun n => K₀ ^ n, isCompact_pow_set hK₀_comp, ?_⟩⟩
  refine Set.Subset.antisymm (Set.subset_univ _) ?_
  rw [← hL_univ]
  exact Set.iUnion_mono fun n => Set.pow_subset_pow_left hW_sub_K₀

private structure KKStep (G : Type*) [Group G] [TopologicalSpace G] (C : Set G) (prev : Set G) where
  set : Set G
  isOpen_set : IsOpen set
  one_mem : (1 : G) ∈ set
  symm_set : set⁻¹ = set
  closure_sub : closure set ⊆ prev
  isCompact_closure : IsCompact (closure set)
  mul_sub : set * set ⊆ prev
  conj_sub : ∀ x ∈ C, ∀ y ∈ set, x * y * x⁻¹ ∈ prev

private lemma exists_kkStep {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {C prev : Set G} (hCc : IsCompact C)
    (hpo : IsOpen prev) (hp1 : (1 : G) ∈ prev) : Nonempty (KKStep G C prev) := by
  have hmul_nhds : (fun p : G × G => p.1 * p.2) ⁻¹' prev ∈ 𝓝 ((1 : G), (1 : G)) :=
    continuous_mul.continuousAt.preimage_mem_nhds (hpo.mem_nhds (by simpa using hp1))
  rw [nhds_prod_eq] at hmul_nhds
  obtain ⟨A₁, hA₁, A₂, hA₂, hAprod⟩ := Filter.mem_prod_iff.mp hmul_nhds
  let Wmul : Set G := interior A₁ ∩ interior A₂
  have hWmul_o : IsOpen Wmul := isOpen_interior.inter isOpen_interior
  have hWmul_1 : (1 : G) ∈ Wmul :=
    ⟨mem_interior_iff_mem_nhds.mpr hA₁, mem_interior_iff_mem_nhds.mpr hA₂⟩
  have hWmul_sub : Wmul * Wmul ⊆ prev := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hAprod (show (a, b) ∈ A₁ ×ˢ A₂ from ⟨interior_subset ha.1, interior_subset hb.2⟩)
  let Ω : Set (G × G) := {p : G × G | p.1 * p.2 * p.1⁻¹ ∈ prev}
  have hΩo : IsOpen Ω :=
    hpo.preimage ((continuous_fst.mul continuous_snd).mul continuous_fst.inv)
  have hΩsub : C ×ˢ ({1} : Set G) ⊆ Ω := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    have hy1 : y = 1 := Set.mem_singleton_iff.mp hy
    show x * y * x⁻¹ ∈ prev
    rw [hy1]
    simpa using hp1
  obtain ⟨u, Wconj, _, hWconj_o, hCu, h1Wconj, hconj_prod⟩ :=
    generalized_tube_lemma hCc isCompact_singleton hΩo hΩsub
  let Unext : Set G := Wmul ∩ Wconj ∩ prev
  have hUnext_o : IsOpen Unext := (hWmul_o.inter hWconj_o).inter hpo
  have hUnext_1 : (1 : G) ∈ Unext := ⟨⟨hWmul_1, h1Wconj (Set.mem_singleton 1)⟩, hp1⟩
  obtain ⟨B, hBo, h1B, hBcl, hBc⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hUnext_o
      (Set.singleton_subset_iff.mpr hUnext_1)
  let V : Set G := B ∩ B⁻¹
  have hVo : IsOpen V := hBo.inter hBo.inv
  have h1V : (1 : G) ∈ V := ⟨h1B (Set.mem_singleton 1), by simpa using h1B (Set.mem_singleton 1)⟩
  have hVinv : V⁻¹ = V := by ext x; simp [V, and_comm]
  have hVcl_sub_B : closure V ⊆ closure B := closure_mono Set.inter_subset_left
  have hVcl_U : closure V ⊆ Unext := hVcl_sub_B.trans hBcl
  have hVU : V ⊆ Unext := subset_closure.trans hVcl_U
  refine ⟨{
    set := V
    isOpen_set := hVo
    one_mem := h1V
    symm_set := hVinv
    closure_sub := hVcl_U.trans Set.inter_subset_right
    isCompact_closure := hBc.of_isClosed_subset isClosed_closure hVcl_sub_B
    mul_sub := fun z hz => by
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      exact hWmul_sub ⟨a, (hVU ha).1.1, b, (hVU hb).1.1, rfl⟩
    conj_sub := fun x hx y hy =>
      show (x, y) ∈ Ω from hconj_prod ⟨hCu hx, (hVU hy).1.2⟩
  }⟩

private noncomputable def kkSeq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (Cseq : ℕ → Set G) (hCc : ∀ n, IsCompact (Cseq n))
    (U₀ : Set G) (hU₀ : IsOpen U₀) (h1U₀ : (1 : G) ∈ U₀) :
    (n : ℕ) → {S : Set G // IsOpen S ∧ (1 : G) ∈ S ∧ S⁻¹ = S ∧ IsCompact (closure S)}
  | 0 =>
    let step := Classical.choice (exists_kkStep (hCc 0) hU₀ h1U₀)
    ⟨step.set, step.isOpen_set, step.one_mem, step.symm_set, step.isCompact_closure⟩
  | n + 1 =>
    let prev := kkSeq Cseq hCc U₀ hU₀ h1U₀ n
    let step := Classical.choice (exists_kkStep (hCc n) prev.2.1 prev.2.2.1)
    ⟨step.set, step.isOpen_set, step.one_mem, step.symm_set, step.isCompact_closure⟩

private lemma kakutani_kodaira {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    {U₀ : Set G} (hU₀ : IsOpen U₀) (h1U₀ : (1 : G) ∈ U₀) :
    ∃ N₀ : Subgroup G, N₀.Normal ∧ IsCompact (N₀ : Set G) ∧ (N₀ : Set G) ⊆ U₀ ∧
      FirstCountableTopology (G ⧸ N₀) := by
  obtain ⟨⟨Kseq, hKcomp, hKcov⟩⟩ := (inferInstance : SigmaCompactSpace G)
  let Cseq : ℕ → Set G := fun n => ⋃ k ∈ Finset.range (n + 1), Kseq k
  have hCc : ∀ n, IsCompact (Cseq n) := fun n =>
    Finset.isCompact_biUnion _ fun k _ => hKcomp k
  have hC_exhaust : ∀ x : G, ∃ k₀ : ℕ, ∀ m ≥ k₀, x ∈ Cseq m := by
    intro x
    have hx : x ∈ ⋃ k, Kseq k := hKcov ▸ Set.mem_univ x
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hx
    refine ⟨k₀, fun m hm => Set.mem_iUnion₂.mpr ⟨k₀, Finset.mem_range.mpr (by omega), hk₀⟩⟩
  let seq := kkSeq Cseq hCc U₀ hU₀ h1U₀
  let V : ℕ → Set G := fun n => (seq n).1
  have hVo : ∀ n, IsOpen (V n) := fun n => (seq n).2.1
  have h1V : ∀ n, (1 : G) ∈ V n := fun n => (seq n).2.2.1
  have hVinv : ∀ n, (V n)⁻¹ = V n := fun n => (seq n).2.2.2.1
  have hVcomp : ∀ n, IsCompact (closure (V n)) := fun n => (seq n).2.2.2.2
  have hV0_sub : closure (V 0) ⊆ U₀ :=
    (Classical.choice (exists_kkStep (hCc 0) hU₀ h1U₀)).closure_sub
  have hVcl_step : ∀ n, closure (V (n + 1)) ⊆ V n := fun n =>
    (Classical.choice (exists_kkStep (hCc n) (seq n).2.1 (seq n).2.2.1)).closure_sub
  have hVmul_step : ∀ n, V (n + 1) * V (n + 1) ⊆ V n := fun n =>
    (Classical.choice (exists_kkStep (hCc n) (seq n).2.1 (seq n).2.2.1)).mul_sub
  have hVconj_step : ∀ n, ∀ x ∈ Cseq n, ∀ y ∈ V (n + 1), x * y * x⁻¹ ∈ V n := fun n =>
    (Classical.choice (exists_kkStep (hCc n) (seq n).2.1 (seq n).2.2.1)).conj_sub
  have hVsub_step : ∀ n, V (n + 1) ⊆ V n := fun n => subset_closure.trans (hVcl_step n)
  have hV_anti : Antitone V := antitone_nat_of_succ_le hVsub_step
  let N₀ : Subgroup G :=
    { carrier := ⋂ n : ℕ, V n
      one_mem' := Set.mem_iInter.mpr h1V
      mul_mem' := fun {a b} ha hb => Set.mem_iInter.mpr fun n =>
        hVmul_step n ⟨a, Set.mem_iInter.mp ha (n + 1), b, Set.mem_iInter.mp hb (n + 1), rfl⟩
      inv_mem' := fun {a} ha => Set.mem_iInter.mpr fun n => by
        rw [← hVinv n]; exact Set.inv_mem_inv.mpr (Set.mem_iInter.mp ha n) }
  have hN₀_eq_cl : (N₀ : Set G) = ⋂ n : ℕ, closure (V n) := by
    ext x
    simp only [N₀, Subgroup.coe_set_mk, Submonoid.coe_set_mk, Subsemigroup.coe_set_mk,
      Set.mem_iInter]
    exact ⟨fun h n => subset_closure (h n), fun h n => hVcl_step n (h (n + 1))⟩
  have hN₀_closed : IsClosed (N₀ : Set G) := by
    rw [hN₀_eq_cl]; exact isClosed_iInter fun _ => isClosed_closure
  have hN₀_comp : IsCompact (N₀ : Set G) :=
    (hVcomp 0).of_isClosed_subset hN₀_closed
      (by rw [hN₀_eq_cl]; exact Set.iInter_subset (fun n => closure (V n)) 0)
  have hN₀_sub : (N₀ : Set G) ⊆ U₀ := by
    refine (show (N₀ : Set G) ⊆ closure (V 0) from ?_).trans hV0_sub
    rw [hN₀_eq_cl]; exact Set.iInter_subset (fun n => closure (V n)) 0
  have hN₀_norm : N₀.Normal := by
    refine ⟨fun y hy x => Set.mem_iInter.mpr fun n => ?_⟩
    obtain ⟨k₀, hk₀⟩ := hC_exhaust x
    let m := max n k₀
    have hxm : x ∈ Cseq m := hk₀ m (le_max_right n k₀)
    have hym1 : y ∈ V (m + 1) := Set.mem_iInter.mp hy (m + 1)
    exact hV_anti (le_max_left n k₀) (hVconj_step m x hxm y hym1)
  haveI : N₀.Normal := hN₀_norm
  -- Prove FirstCountableTopology (G ⧸ N₀)
  let π : G → G ⧸ N₀ := QuotientGroup.mk
  have hbasis : (𝓝 (1 : G ⧸ N₀)).HasBasis (fun _ : ℕ => True) (fun n => π '' V n) := by
    rw [Filter.hasBasis_iff]
    intro O
    constructor
    · intro hO
      obtain ⟨O', hO'sub, hO'open, h1O'⟩ := mem_nhds_iff.mp hO
      let W : Set G := π ⁻¹' O'
      have hWo : IsOpen W := hO'open.preimage QuotientGroup.continuous_mk
      have hNW : (N₀ : Set G) ⊆ W := by
        intro x hx
        show (QuotientGroup.mk x : G ⧸ N₀) ∈ O'
        rw [(QuotientGroup.eq_one_iff x).mpr hx]
        exact h1O'
      have hex_n : ∃ n : ℕ, closure (V n) ⊆ W := by
        by_contra hnot
        push Not at hnot
        have hne_diff : ∀ n : ℕ, (closure (V n) \ W).Nonempty := fun n =>
          Set.nonempty_iff_ne_empty.mpr fun he => hnot n (Set.sdiff_eq_empty.mp he)
        have hdir_diff : Directed (· ⊇ ·) (fun n : ℕ => closure (V n) \ W) := by
          intro i j
          refine ⟨max i j, ?_, ?_⟩
          · exact Set.sdiff_subset_sdiff_left (closure_mono (hV_anti (le_max_left i j)))
          · exact Set.sdiff_subset_sdiff_left (closure_mono (hV_anti (le_max_right i j)))
        have hcomp_diff : ∀ n : ℕ, IsCompact (closure (V n) \ W) :=
          fun n => (hVcomp n).diff hWo
        obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
          (fun n : ℕ => closure (V n) \ W) hdir_diff hne_diff hcomp_diff
          (fun n => (hcomp_diff n).isClosed)
        have hxN : x ∈ (N₀ : Set G) := by
          rw [hN₀_eq_cl]
          exact Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hx n).1
        have hxnotW : x ∉ W := (Set.mem_iInter.mp hx 0).2
        exact hxnotW (hNW hxN)
      obtain ⟨n, hnW⟩ := hex_n
      refine ⟨n, trivial, ?_⟩
      rintro _ ⟨x, hxV, rfl⟩
      exact hO'sub (hnW (subset_closure hxV))
    · rintro ⟨n, -, hnO⟩
      have hopen_img : IsOpen (π '' V n) := QuotientGroup.isOpenMap_coe (N := N₀) (V n) (hVo n)
      have h1_img : (1 : G ⧸ N₀) ∈ π '' V n := ⟨1, h1V n, rfl⟩
      exact Filter.mem_of_superset (hopen_img.mem_nhds h1_img) hnO
  have h1_cg : (𝓝 (1 : G ⧸ N₀)).IsCountablyGenerated := hbasis.isCountablyGenerated
  have hfc : FirstCountableTopology (G ⧸ N₀) := by
    refine ⟨fun q => ?_⟩
    have heq : 𝓝 q = Filter.map (Homeomorph.mulLeft q) (𝓝 (1 : G ⧸ N₀)) := by
      rw [(Homeomorph.mulLeft q).map_nhds_eq (1 : G ⧸ N₀)]
      simp
    rw [heq]
    infer_instance
  exact ⟨N₀, hN₀_norm, hN₀_comp, hN₀_sub, hfc⟩

theorem h1_proof : OMA.R_mo_289631_R1.H1 := by
  unfold OMA.R_mo_289631_R1.H1
  intro G _ _ _ _ _ _ U hUo h1U
  haveI : SigmaCompactSpace G := sigmaCompact_of_connected G
  obtain ⟨C₀, hC₀_nhds, hC₀_sub, hC₀_comp⟩ := local_compact_nhds (hUo.mem_nhds h1U)
  have hmul_nhds : (fun p : G × G => p.1 * p.2) ⁻¹' interior C₀ ∈ 𝓝 ((1 : G), (1 : G)) :=
    continuous_mul.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (by simpa using mem_interior_iff_mem_nhds.mpr hC₀_nhds))
  rw [nhds_prod_eq] at hmul_nhds
  obtain ⟨A₁, hA₁, A₂, hA₂, hAprod⟩ := Filter.mem_prod_iff.mp hmul_nhds
  let W₁ : Set G := interior A₁ ∩ interior A₂
  have hW₁_o : IsOpen W₁ := isOpen_interior.inter isOpen_interior
  have h1W₁ : (1 : G) ∈ W₁ :=
    ⟨mem_interior_iff_mem_nhds.mpr hA₁, mem_interior_iff_mem_nhds.mpr hA₂⟩
  have hW₁_mul : W₁ * W₁ ⊆ C₀ := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact interior_subset (hAprod (show (a, b) ∈ A₁ ×ˢ A₂ from ⟨interior_subset ha.1, interior_subset hb.2⟩))
  obtain ⟨N₀, hN₀_norm, hN₀_comp, hN₀_sub, hN₀_fc⟩ := kakutani_kodaira hW₁_o h1W₁
  haveI : N₀.Normal := hN₀_norm
  have : IsClosed (N₀ : Set G) := hN₀_comp.isClosed
  let Q := G ⧸ N₀
  have : FirstCountableTopology Q := hN₀_fc
  have : ConnectedSpace Q :=
    QuotientGroup.isOpenQuotientMap_mk.surjective.connectedSpace QuotientGroup.continuous_mk
  let π₀ : G →* Q := QuotientGroup.mk' N₀
  let UQ : Set Q := (QuotientGroup.mk : G → Q) '' W₁
  have hUQ_o : IsOpen UQ := QuotientGroup.isOpenMap_coe (N := N₀) W₁ hW₁_o
  have h1UQ : (1 : Q) ∈ UQ := ⟨1, h1W₁, rfl⟩
  obtain ⟨M, hMc, hM_sub, L₀, hL₀_o, hML₀, hM_norm_L₀, hQ_nss⟩ :=
    Lovasz.Trapping.exists_open_subgroup_nss_quotient (G := Q) hUQ_o h1UQ
  haveI : (M.subgroupOf L₀).Normal := hM_norm_L₀
  have hL₀_univ : (L₀ : Set Q) = Set.univ :=
    IsClopen.eq_univ ⟨L₀.isClosed_of_isOpen hL₀_o, hL₀_o⟩ ⟨1, L₀.one_mem⟩
  have hM_norm : M.Normal := by
    refine ⟨fun m hm q => ?_⟩
    have hqL : q ∈ L₀ := show q ∈ (L₀ : Set Q) by rw [hL₀_univ]; trivial
    have hmL : m ∈ L₀ := hML₀ hm
    have hconj := hM_norm_L₀.conj_mem ⟨m, hmL⟩ hm ⟨q, hqL⟩
    exact Subgroup.mem_subgroupOf.mp hconj
  haveI : M.Normal := hM_norm
  let N : Subgroup G := M.comap π₀
  have hN_norm : N.Normal :=
    ⟨fun n hn g => by
      show π₀ (g * n * g⁻¹) ∈ M
      simpa only [map_mul, map_inv] using hM_norm.conj_mem (π₀ n) hn (π₀ g)⟩
  haveI : N.Normal := hN_norm
  have hN_sub_C₀ : (N : Set G) ⊆ C₀ := by
    intro g hg
    have hmk_in : (QuotientGroup.mk g : Q) ∈ UQ := hM_sub hg
    obtain ⟨w, hwW₁, hweq⟩ := hmk_in
    have hn₀ : w⁻¹ * g ∈ N₀ := QuotientGroup.eq.mp hweq
    have hprod : w * (w⁻¹ * g) ∈ C₀ := hW₁_mul ⟨w, hwW₁, w⁻¹ * g, hN₀_sub hn₀, rfl⟩
    simpa using hprod
  have hN_closed : IsClosed (N : Set G) :=
    hMc.isClosed.preimage QuotientGroup.continuous_mk
  have hN_comp : IsCompact (N : Set G) := hC₀_comp.of_isClosed_subset hN_closed hN_sub_C₀
  -- Map G ⧸ N continuously and injectively into L₀ ⧸ M.subgroupOf L₀
  let toL₀ : G →* L₀ :=
    { toFun := fun g => ⟨π₀ g, show π₀ g ∈ (L₀ : Set Q) by rw [hL₀_univ]; trivial⟩
      map_one' := Subtype.ext (map_one π₀)
      map_mul' := fun a b => Subtype.ext (map_mul π₀ a b) }
  have htoL₀_cont : Continuous toL₀ := QuotientGroup.continuous_mk.subtype_mk _
  let toQuotL : G →* (L₀ ⧸ M.subgroupOf L₀) :=
    (QuotientGroup.mk' (M.subgroupOf L₀)).comp toL₀
  have htoQuotL_cont : Continuous toQuotL := QuotientGroup.continuous_mk.comp htoL₀_cont
  have hker_eq : ∀ g : G, g ∈ N ↔ toQuotL g = 1 := by
    intro g
    change π₀ g ∈ M ↔ (QuotientGroup.mk (toL₀ g) : L₀ ⧸ M.subgroupOf L₀) = 1
    rw [QuotientGroup.eq_one_iff (toL₀ g)]
    rfl
  let Φ : (G ⧸ N) →* (L₀ ⧸ M.subgroupOf L₀) :=
    QuotientGroup.lift N toQuotL fun g hg => (hker_eq g).mp hg
  have hΦ_cont : Continuous Φ := by
    rw [QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff]
    exact htoQuotL_cont
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    have h1 : Φ (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, hab, inv_mul_cancel]
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (a⁻¹ * b)
    rw [← hg] at h1
    have hgN : g ∈ N := (hker_eq g).mpr h1
    have hab1 : a⁻¹ * b = 1 := hg.symm.trans ((QuotientGroup.eq_one_iff g).mpr hgN)
    exact inv_mul_eq_one.mp hab1
  obtain ⟨WL, hWL_nhds, hWL_sub⟩ := hQ_nss
  refine ⟨N, hN_norm, hN_comp, hN_sub_C₀.trans hC₀_sub,
    Φ ⁻¹' WL, hΦ_cont.continuousAt.preimage_mem_nhds (by simpa using hWL_nhds), ?_⟩
  intro P hP
  have hmap : P.map Φ = ⊥ := hWL_sub _ (by rintro _ ⟨p, hp, rfl⟩; exact hP hp)
  exact (Subgroup.map_eq_bot_iff_of_injective P hΦ_inj).mp hmap

end OMA.P_mo_289631_R1_H1

theorem OMA.solution : OMA.R_mo_289631_R1.H1 :=
  OMA.P_mo_289631_R1_H1.h1_proof

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      'License' shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      'Licensor' shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      'Legal Entity' shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      'control' means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      'You' (or 'Your') shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      'Source' form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      'Object' form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      'Work' shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      'Derivative Works' shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      'Contribution' shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to the Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, 'submitted'
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purposes of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as 'Not a Contribution.'

      'Contributor' shall mean Licensor and any individual or Legal Entity
      authorized to submit on behalf of the Contributor and whose
      Contribution has been incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) were submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or indirect patent infringement, then any patent licenses
      granted to You under this License under this License for that Work
      shall terminate as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright notices, patent notices,
          and trademarks that are in the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Work; and

      (d) If the Work includes a 'NOTICE' text file as part of its
          distribution, You must retain, in any Derivative Works that
          You distribute, a readable copy of the attribution notices
          contained within such NOTICE file, excluding those notices
          that do not pertain to any part of the Work, in at least one
          of the following places: within a NOTICE file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own NOTICE
          notices within Derivative Works, alongside or as a separate
          text file from the Work, provided that such additional
          notices cannot be construed as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, or distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor for inclusion in the Work shall be under the
      terms and conditions of this License, without any additional terms
      or conditions. Notwithstanding the above, nothing herein shall
      supersede or modify the terms of any separate license agreement you
      may have executed with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, or service marks of the Licensor, except as required
      for reasonable and customary use in describing the origin of the Work
      and reproducing the content of the Work.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contribution) on an 'AS IS' BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of the Work and carrying out the License.

   8. Limitation of Liability. In no event and under no Legal Entity
      shall any Contributor be liable to You for damages, including any
      direct, indirect, incidental, or consequential damages of any
      character arising as of this License or out of the use or inability
      to use the Work (including but not limited to damages for loss of
      profit, loss of goodwill, loss of data or work stoppage, computer
      failure or malfunction, or any other commercial damages or losses),
      even if such Contributor has been advised of the possibility of
      such damages.

   9. Accepting Warranty or Liability. While redistributing
      the Work or Derivative Works thereof, You may act only on Your own
      basis, and not on behalf of any Contributor. You may accept
      support, warranty, or indemnity obligations for any such
      obligations, and only if You agree to indemnify, defend, and
      hold each Contributor harmless for any liability incurred by, or
      claims asserted against, such Contributor by reason of your accepting
      any such warranty or liability.

   END OF TERMS AND CONDITIONS

   Copyright 2026 Nearly-spanning-Lovasz contributors (Bucic, Christoph, Pokrovskiy, Steiner)

   Licensed under the Apache License, Version 2.0 (the 'License');
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an 'AS IS' BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
