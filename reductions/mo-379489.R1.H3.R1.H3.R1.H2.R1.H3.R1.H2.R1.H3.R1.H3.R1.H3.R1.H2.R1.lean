import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# Reduction of the extremal plany sticky core: coarse multiplicity at all scales

The target is the exponent gain for extremal plany sticky families (Wang-Zahl, arXiv:2210.09581). We replace it by
two statements on tree-like Katz-Tao convex families:
- `H1`: the coarse multiplicity bound, from the induction hypothesis at the scale `ρ = δ ^ σ`;
- `H2`: the core for families that are extremal at all scales. In addition to the hypotheses of the target, at most
  `ρ ^ (-ε) δ ^ (-κ)` tubes with mutual distance above `ρ` meet a ball of radius `ρ`, for all `ρ` in `[δ, 1]`.

Proof. For each scale `δ ^ ((k + 1) / K)`, `thin'` removes the grid cubes that meet too many separated tubes. This is
a property of the cube, so the removed shadings have many separated tubes at each point, and `H1` makes their mass
small. `reg` makes the multiplicity constant again. If it is below `δ ^ (-(ε - κ))`, the trivial bound `triv`
gives an exponent below `ε`. If not, `ball_of_cubes` goes from the finite grid to all balls, and `H2` applies.
Together with the cap bound, the new bound fixes the branching of the tubes through a point at all scales, up to
`δ ^ (-κ)`: this is the input for the grain structure in the paper.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1

open MeasureTheory Metric Module
open OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1 (mem_tube vol_ball_le log_absorb small_pow bnd_mono mass_real fin_facts kt_use ball_symm)
open OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1 (reg triv grid)

/-- Coarse multiplicity, from the estimate with loss `δ ^ ε` at the scale `ρ = δ ^ σ`. In each dense shading of a
tree-like Katz-Tao family there are a tube `v` and a point `x` of its shading such that at most `δ ^ (-ε₁)`
tubes with mutual distance above `ρ` meet the grid cube of side `ρ / 2` of `x`, for each `ε₁` above `σ ε`. -/
def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let X := E × E
  let U (δ : ℝ) (t : X) : Set E := thickening δ (affineSegment ℝ t.1 (t.1 + t.2))
  let C : ℝ → ℝ → Finset X → Prop := fun ζ δ V =>
   ∃ (u : E) (c : ℕ → X → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
   (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
   (∀ (p : E) (K : Set E), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
   ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ U δ t, x - p ∈ K}.ncard : ℝ)
   * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
   (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
   (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
   ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)
  let R : (ℝ → Finset X → (X → Set E) → Prop) → Prop := fun b =>
   ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
   ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset X) (Y : X → Set E), C ζ δ V →
   (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ U δ v) →
   ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) → b δ V Y
  ∀ ε : ℝ, 0 < ε → (R fun δ V Y => ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) →
  ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ ε₁ : ℝ, σ * ε < ε₁ →
   R fun δ V Y => V.Nonempty → ∃ v ∈ V, ∃ x ∈ Y v, ∀ W ⊆ V, (∀ a ∈ W, ∀ b ∈ W, a ≠ b → δ ^ σ < ‖a - b‖) →
    (∀ w ∈ W, ∃ y ∈ Y w, ∀ i, ⌊y i / (δ ^ σ / 2)⌋ = ⌊x i / (δ ^ σ / 2)⌋) → (W.card : ℝ) ≤ δ ^ (-ε₁)

/-- Plany sticky families that are extremal at all scales (Wang-Zahl core). The estimate holds for all exponents
above `ε`. The tubes through each point are in a plane up to the angle `δ ^ (1 - τ)`. The multiplicity is constant
and at least `δ ^ (-(ε - κ))`. For all scales `ρ`, at most `(ρ / δ) ^ ε δ ^ (-κ)` tubes through a point are in a cap of
radius `ρ`, and at most `ρ ^ (-ε) δ ^ (-κ)` tubes with mutual distance above `ρ` meet a ball of radius `ρ`.
Then a smaller exponent `ε₁` is possible. -/
def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let X := E × E
  let U (δ : ℝ) (t : X) : Set E := thickening δ (affineSegment ℝ t.1 (t.1 + t.2))
  let C : ℝ → ℝ → Finset X → Prop := fun ζ δ V =>
   ∃ (u : E) (c : ℕ → X → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
   (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
   (∀ (p : E) (K : Set E), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
   ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ U δ t, x - p ∈ K}.ncard : ℝ)
   * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
   (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
   (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
   ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)
  let Q : ℝ → (ℝ → Finset X → (X → Set E) → Prop) → Prop := fun ε b =>
   ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
   ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset X) (Y : X → Set E), C ζ δ V →
   (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ U δ v) →
   ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
   b δ V Y → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ ε' : ℝ, ε < ε' → Q ε' fun _ _ _ => True) →
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < ε ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ Q ε₁ fun δ V Y =>
   (∃ n : E → E, Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ ∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - τ)) ∧
   (∀ (x w : E) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
    ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤ (ρ / δ) ^ ε * δ ^ (-κ)) ∧
   (∀ (x : E) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 → ∀ W ⊆ V, (∀ a ∈ W, ∀ b ∈ W, a ≠ b → ρ < ‖a - b‖) →
    (∀ w ∈ W, ∃ y ∈ Y w, ‖y - x‖ ≤ ρ) → (W.card : ℝ) ≤ ρ ^ (-ε) * δ ^ (-κ)) ∧
   ∃ μ : ℝ, δ ^ (-(ε - κ)) ≤ μ ∧ ∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧
    ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ

/-- A ball of radius `ρ` is covered by at most `(6 ρ / r) ^ 3` cubes of the grid with side `r / 2`. -/
theorem ball_of_cubes {r ρ M : ℝ} (hr : 0 < r) (h : r ≤ ρ) (hM : 0 ≤ M) (W : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3)))
    (hc : ∀ (q : Fin 3 → ℤ), ∀ S ⊆ W, (∀ w ∈ S, ∃ y ∈ Y w, (fun i => ⌊y i / (r / 2)⌋) = q) → (S.card : ℝ) ≤ M)
    (x : (EuclideanSpace ℝ (Fin 3))) (hW : ∀ w ∈ W, ∃ y ∈ Y w, ‖y - x‖ ≤ ρ) : (W.card : ℝ) ≤ (6 * ρ / r) ^ 3 * M := by
  classical
  have hρ : 0 < ρ := hr.trans_le h
  obtain ⟨I, hI⟩ : ∃ I : Fin 3 → Finset ℤ, I = fun i => Finset.Icc ⌊(x i - ρ) / (r / 2)⌋ ⌊(x i + ρ) / (r / 2)⌋ := ⟨_, rfl⟩
  have hIc : ∀ i, ((I i).card : ℝ) ≤ 6 * ρ / r := by
    intro i
    have h1 : ⌊(x i - ρ) / (r / 2)⌋ ≤ ⌊(x i + ρ) / (r / 2)⌋ :=
      Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have h2 := Int.floor_le ((x i + ρ) / (r / 2))
    have h3 := Int.lt_floor_add_one ((x i - ρ) / (r / 2))
    have h4 : ((I i).card : ℝ) = (⌊(x i + ρ) / (r / 2)⌋ : ℝ) + 1 - ⌊(x i - ρ) / (r / 2)⌋ := by
      have : ((I i).card : ℤ) = ⌊(x i + ρ) / (r / 2)⌋ + 1 - ⌊(x i - ρ) / (r / 2)⌋ := by
        rw [hI, Int.card_Icc, Int.toNat_of_nonneg (by linarith)]
      exact_mod_cast this
    have h5 : (x i + ρ) / (r / 2) - (x i - ρ) / (r / 2) = 4 * ρ / r := by field_simp; ring
    have h6 : 1 ≤ ρ / r := by rwa [le_div_iff₀ hr, one_mul]
    have h7 : 6 * ρ / r = 4 * ρ / r + 2 * (ρ / r) := by ring
    rw [h4, h7]
    linarith
  choose! y hy1 hy2 using hW
  have hmap : ∀ w ∈ W, (fun i => ⌊y w i / (r / 2)⌋) ∈ Fintype.piFinset I := by
    intro w hw
    rw [Fintype.mem_piFinset]
    intro i
    have h1 := (PiLp.norm_apply_le (y w - x) i).trans (hy2 w hw)
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le] at h1
    rw [hI, Finset.mem_Icc]
    exact ⟨Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) (by positivity)),
      Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  push_cast
  calc _ ≤ ∑ _q ∈ Fintype.piFinset I, M := by
        refine Finset.sum_le_sum fun q _ => hc q _ (Finset.filter_subset _ _) fun w hw => ?_
        obtain ⟨w1, w2⟩ := Finset.mem_filter.mp hw
        exact ⟨y w, hy1 w w1, w2⟩
    _ = ((I 0).card * (I 1).card * (I 2).card : ℝ) * M := by
        rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset, Fin.prod_univ_three]; push_cast; ring
    _ ≤ (6 * ρ / r) * (6 * ρ / r) * (6 * ρ / r) * M := by
        have h0 := hIc 0
        have h1 := hIc 1
        have h2 := hIc 2
        have h6 : 0 ≤ 6 * ρ / r := by positivity
        gcongr
    _ = _ := by ring

/-- Common parameters for finitely many statements on dense shadings. -/
theorem unif' (C : ℝ → ℝ → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop)
    (hC2 : ∀ ζ ζ' δ V, 0 < δ → δ ≤ 1 → ζ ≤ ζ' → C ζ δ V → C ζ' δ V)
    (b : ℕ → ℝ → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → (((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) → Prop) (K : ℕ)
    (h : ∀ k < K, ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V → (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) → b k δ V Y) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ k < K,
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V → (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) → b k δ V Y := by
  induction K with
  | zero => exact ⟨1, one_pos, 1, one_pos, 1, one_pos, le_rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ K ih =>
    obtain ⟨ζ, hζ, η, hη, d, hd, hd1, G⟩ := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    obtain ⟨ζ', hζ', η', hη', d', hd', G'⟩ := h K (Nat.lt_succ_self K)
    refine ⟨min ζ ζ', lt_min hζ hζ', min η η', lt_min hη hη', min d d', lt_min hd hd',
      (min_le_left _ _).trans hd1, ?_⟩
    intro k hk δ hδ hlt V Y hC hY hM
    obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
    have hδ1 : δ ≤ 1 := l1.le.trans hd1
    have hm : ∀ t : ℝ, min η η' ≤ t → ENNReal.ofReal (δ ^ t * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) :=
      fun t ht => bnd_mono hδ hδ1 ht (Nat.cast_nonneg _) hM
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact G k hk δ hδ l1 V Y (hC2 _ _ _ _ hδ hδ1 (min_le_left _ _) hC) hY (hm _ (min_le_left _ _))
    · exact G' δ hδ l2 V Y (hC2 _ _ _ _ hδ hδ1 (min_le_right _ _) hC) hY (hm _ (min_le_right _ _))

/-- Remove the grid cubes that meet too many separated tubes, at finitely many scales. -/
theorem thin' {m : ℝ} (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3)))
    (hm : ∀ v ∈ V, MeasurableSet (Y v)) (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (r M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k) (K : ℕ)
    (H : ∀ k < K, ∀ Z : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3)), (∀ v ∈ V, MeasurableSet (Z v) ∧ Z v ⊆ Y v) →
      m ≤ ∑ v ∈ V, volume.real (Z v) →
      ∃ v ∈ V, ∃ x ∈ Z v, ∀ W ⊆ V, (∀ a ∈ W, ∀ b ∈ W, a ≠ b → r k < ‖a - b‖) →
        (∀ w ∈ W, ∃ y ∈ Z w, ∀ i, ⌊y i / (r k / 2)⌋ = ⌊x i / (r k / 2)⌋) → (W.card : ℝ) ≤ M k) :
    ∃ Z : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3)), (∀ v, Z v ⊆ Y v) ∧ (∀ v ∈ V, MeasurableSet (Z v)) ∧
      ∑ v ∈ V, volume.real (Y v) ≤ ∑ v ∈ V, volume.real (Z v) + K * m ∧
      ∀ k < K, ∀ (q : Fin 3 → ℤ), ∀ W ⊆ V, (∀ a ∈ W, ∀ b ∈ W, a ≠ b → r k < ‖a - b‖) →
        (∀ w ∈ W, ∃ y ∈ Z w, (fun i => ⌊y i / (r k / 2)⌋) = q) → (W.card : ℝ) ≤ M k := by
  classical
  obtain ⟨fl, hfl⟩ : ∃ fl : ℕ → (EuclideanSpace ℝ (Fin 3)) → Fin 3 → ℤ, fl = fun k x i => ⌊x i / (r k / 2)⌋ := ⟨_, rfl⟩
  have hflm : ∀ k, Measurable (fl k) := by
    intro k
    rw [hfl]
    refine measurable_pi_iff.mpr fun i => Int.measurable_floor.comp ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).div_const _
  obtain ⟨B, hB⟩ : ∃ B : ℕ → (Fin 3 → ℤ) → Prop, ∀ k q, B k q ↔ ∃ W ⊆ V, (∀ a ∈ W, ∀ b ∈ W, a ≠ b → r k < ‖a - b‖) ∧
      (∀ w ∈ W, ∃ y ∈ Y w, fl k y = q) ∧ M k < (W.card : ℝ) := ⟨_, fun _ _ => Iff.rfl⟩
  have hBm : ∀ k, MeasurableSet {x | B k (fl k x)} := fun k => hflm k (Set.to_countable {q | B k q}).measurableSet
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3)), T = fun k v => Y v ∩ {x | B k (fl k x)} := ⟨_, rfl⟩
  have hTY : ∀ k v, T k v ⊆ Y v := fun k v => by rw [hT]; exact Set.inter_subset_left
  have hsmall : ∀ k < K, ∑ v ∈ V, volume.real (T k v) ≤ m := by
    intro k hk
    by_contra hcon
    obtain ⟨v, hv, x, hx, hc⟩ := H k hk (T k) (fun v hv => ⟨by rw [hT]; exact (hm v hv).inter (hBm k), hTY k v⟩)
      (not_le.mp hcon).le
    have hxB : B k (fl k x) := by rw [hT] at hx; exact hx.2
    obtain ⟨W, w1, w2, w3, w4⟩ := (hB _ _).mp hxB
    refine absurd (hc W w1 w2 fun w hw => ?_) (not_le.mpr w4)
    obtain ⟨y, hy, e⟩ := w3 w hw
    refine ⟨y, ?_, ?_⟩
    · rw [hT]
      refine ⟨hy, ?_⟩
      change B k (fl k y)
      rw [e]
      exact hxB
    · rw [hfl] at e
      exact congrFun e
  refine ⟨fun v => Y v \ ⋃ k ∈ Finset.range K, T k v, fun v => Set.diff_subset, fun v hv => (hm v hv).diff
    (Finset.measurableSet_biUnion _ fun k _ => by rw [hT]; exact (hm v hv).inter (hBm k)), ?_, ?_⟩
  · have hcov : ∀ v ∈ V, volume.real (Y v) ≤
        volume.real (Y v \ ⋃ k ∈ Finset.range K, T k v) + ∑ k ∈ Finset.range K, volume.real (T k v) := by
      intro v hv
      have s : Y v ⊆ (Y v \ ⋃ k ∈ Finset.range K, T k v) ∪ ⋃ k ∈ Finset.range K, T k v := by
        rw [Set.diff_union_self]; exact Set.subset_union_left
      have fZ : volume ((Y v \ ⋃ k ∈ Finset.range K, T k v) ∪ ⋃ k ∈ Finset.range K, T k v) ≠ ⊤ :=
        measure_ne_top_of_subset (Set.union_subset Set.diff_subset (Set.iUnion₂_subset fun k _ => hTY k v)) (hf v hv)
      exact (measureReal_mono s fZ).trans ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))
    refine (Finset.sum_le_sum hcov).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    refine add_le_add le_rfl ?_
    refine (Finset.sum_le_sum fun k hk => hsmall k (Finset.mem_range.mp hk)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro k hk q W w1 w2 w3
    rcases W.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · simpa using hM k
    · by_contra hcon
      obtain ⟨y, hy, e⟩ := w3 w hw
      refine hy.2 (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, ?_⟩)
      rw [hT]
      refine ⟨hy.1, (hB _ _).mpr ⟨W, w1, w2, fun a ha => ?_, not_le.mp hcon⟩⟩
      obtain ⟨z, hz, e'⟩ := w3 a ha
      refine ⟨z, hz.1, ?_⟩
      rw [hfl]
      exact e'.trans e.symm

set_option maxHeartbeats 1000000 in
theorem core (C : ℝ → ℝ → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop)
    (hC2 : ∀ ζ ζ' δ V, 0 < δ → δ ≤ 1 → ζ ≤ ζ' → C ζ δ V → C ζ' δ V)
    (hC3 : ∀ ζ δ V, 0 < δ → δ ≤ 1 → C ζ δ V → δ ^ 2 * (V.card : ℝ) ≤ 10 ^ 4 * δ ^ (-ζ))
    (hC4 : ∀ ζ δ V, C ζ δ V → ∀ v ∈ V, ‖v.2‖ = 1)
    (ε ε₁ κ τ : ℝ) (hε : 0 < ε) (hκ : 0 < κ)
    (hco : ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ e : ℝ, σ * (ε + κ / 4) < e →
      ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V → (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) → V.Nonempty →
      ∃ v ∈ V, ∃ x ∈ Y v, ∀ W ⊆ V, (∀ a ∈ W, ∀ b ∈ W, a ≠ b → δ ^ σ < ‖a - b‖) →
        (∀ w ∈ W, ∃ y ∈ Y w, ∀ i, ⌊y i / (δ ^ σ / 2)⌋ = ⌊x i / (δ ^ σ / 2)⌋) → (W.card : ℝ) ≤ δ ^ (-e))
    (hext : ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V → (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ((∃ n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ ∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - τ)) ∧
       (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤ (ρ / δ) ^ ε * δ ^ (-κ)) ∧
       (∀ (x : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 → ∀ W ⊆ V, (∀ a ∈ W, ∀ b ∈ W, a ≠ b → ρ < ‖a - b‖) →
        (∀ w ∈ W, ∃ y ∈ Y w, ‖y - x‖ ≤ ρ) → (W.card : ℝ) ≤ ρ ^ (-ε) * δ ^ (-κ)) ∧
       ∃ μ : ℝ, δ ^ (-(ε - κ)) ≤ μ ∧ ∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧
        ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ) →
      ENNReal.ofReal (δ ^ ε₁ * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V → (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) → (∃ n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ ∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - τ)) → (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤ (ρ / δ) ^ ε * δ ^ (-κ)) →
      ENNReal.ofReal (δ ^ (max ε₁ (ε - κ / 2)) * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * (3 + ε) / κ)
  have hK0 : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hKn : 0 < K := Nat.cast_pos.mp hK0
  have hεK : (3 + ε) / K ≤ κ / 8 := by
    rw [div_lt_iff₀ hκ] at hK
    rw [div_le_iff₀ hK0]
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ k, s k = ((k : ℝ) + 1) / K := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, ∀ k, e k = s k * (ε + κ / 4) + κ / 8 := ⟨_, fun _ => rfl⟩
  have hs0 : ∀ k, 0 < s k := fun k => by rw [hs]; positivity
  have hs1 : ∀ k < K, s k ≤ 1 := fun k hk => by
    rw [hs, div_le_one hK0]; exact_mod_cast hk
  obtain ⟨ζ₁, hζ₁, η₁, hη₁, d₁, hd₁, hd₁1, G₁⟩ := unif' C hC2 (fun k δ V Y => V.Nonempty →
      ∃ v ∈ V, ∃ x ∈ Y v, ∀ W ⊆ V, (∀ a ∈ W, ∀ b ∈ W, a ≠ b → δ ^ s k < ‖a - b‖) →
        (∀ w ∈ W, ∃ y ∈ Y w, ∀ i, ⌊y i / (δ ^ s k / 2)⌋ = ⌊x i / (δ ^ s k / 2)⌋) → (W.card : ℝ) ≤ δ ^ (-e k)) K
    fun k hk => hco (s k) (hs0 k) (hs1 k hk) (e k) (by rw [he]; linarith)
  obtain ⟨ζ₂, hζ₂, η₂, hη₂, d₂, hd₂, G₂⟩ := hext
  obtain ⟨η₃, hη₃⟩ : ∃ η₃ : ℝ, η₃ = min η₂ (κ / 4) := ⟨_, rfl⟩
  have h30 : 0 < η₃ := by rw [hη₃]; exact lt_min hη₂ (by linarith)
  have h32 : η₃ ≤ η₂ := by rw [hη₃]; exact min_le_left _ _
  have h3κ : η₃ ≤ κ / 4 := by rw [hη₃]; exact min_le_right _ _
  obtain ⟨d₃, hd₃, _, G₃⟩ := log_absorb (η₃ / 4) (by linarith)
  obtain ⟨d₄, hd₄, G₄⟩ := small_pow (c := η₃ / 4) (K := 4) (by linarith) (by norm_num)
  obtain ⟨d₅, hd₅, G₅⟩ := small_pow (c := η₁ / 2) (K := 2 * K) (by linarith) (by positivity)
  obtain ⟨d₆, hd₆, G₆⟩ := small_pow (c := κ / 4) (K := 216) (by linarith) (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (η₁ / 2) (η₃ / 4) := ⟨_, rfl⟩
  have h0 : 0 < η := by rw [hη]; exact lt_min (by linarith) (by linarith)
  have h01 : η ≤ η₁ / 2 := by rw [hη]; exact min_le_left _ _
  have h03 : η ≤ η₃ / 4 := by rw [hη]; exact min_le_right _ _
  refine ⟨min (min ζ₁ ζ₂) 1, lt_min (lt_min hζ₁ hζ₂) one_pos, η, h0,
    min (min d₁ d₂) (min (min d₃ d₄) (min d₅ d₆)),
    lt_min (lt_min hd₁ hd₂) (lt_min (lt_min hd₃ hd₄) (lt_min hd₅ hd₆)), ?_⟩
  rintro δ hδ hlt V Y hC hY hM ⟨n, hn, hn1, hpl⟩ hcap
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
  -- remove the grid cubes with high coarse multiplicity
  obtain ⟨T, hTY, hTm, hTs, hTc⟩ := thin' (m := δ ^ η₁ * (V.card : ℝ) * δ ^ 2) V Y (fun v hv => (hY v hv).1) hf
    (fun k => δ ^ s k) (fun k => δ ^ (-e k)) (fun k => (hP _).le) K (by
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
      ⟨⟨n, hn, hn1, fun v hv x hx => hpl v hv x (hZY v hx)⟩, ?_, ?_, μ, hbig, hμZ⟩)
    · have := hmono _ _ h32
      gcongr
    · intro x w ρ hρ hρ1
      have c0 : ({v | v ∈ V ∧ x ∈ Z v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤
          ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) :=
        Nat.cast_le.mpr (Set.ncard_le_ncard (fun z hz => ⟨hz.1, hZY z hz.2.1, hz.2.2⟩)
          (V.finite_toSet.subset fun z hz => hz.1))
      exact c0.trans (hcap x w ρ hρ hρ1)
    · intro x ρ hρ hρ1 W hW hW1 hW2
      have hρ0 : 0 < ρ := hδ.trans_le hρ
      obtain ⟨k, hk, k1, k2⟩ := grid hKn hδ hδ1' hρ hρ1
      rw [← hs] at k2
      have c1 := ball_of_cubes (hP (s k)) k2 (hP (-e k)).le W Z (fun q S hS hSq =>
        hTc k hk q S (hS.trans hW) (fun a ha b hb hab => k2.trans_lt (hW1 a (hS ha) b (hS hb) hab))
          (fun w hw => by obtain ⟨y, hy, e⟩ := hSq w hw; exact ⟨y, hZT w hy, e⟩)) x hW2
      refine c1.trans ?_
      have c2 : 6 * ρ / δ ^ s k ≤ 6 * δ ^ (-(1 / K) : ℝ) := by
        rw [div_le_iff₀ (hP _), mul_assoc, ← Real.rpow_add hδ]
        have : (-(1 / K) + s k : ℝ) = k / K := by rw [hs]; ring
        rw [this]
        linarith
      have c3 : (6 * ρ / δ ^ s k) ^ 3 ≤ 216 * δ ^ (-(3 / K) : ℝ) := by
        refine (pow_le_pow_left₀ (div_nonneg (by linarith) (hP _).le) c2 3).trans (le_of_eq ?_)
        rw [mul_pow, ← Real.rpow_natCast (δ ^ (-(1 / K) : ℝ)) 3, ← Real.rpow_mul hδ.le]
        norm_num
        congr 1
        push_cast
        ring
      have c4 : δ ^ (-((k : ℝ) / K * ε)) ≤ ρ ^ (-ε) := by
        have := Real.rpow_le_rpow_of_nonpos hρ0 k1 (by linarith : -ε ≤ 0)
        rw [← Real.rpow_mul hδ.le] at this
        rwa [mul_neg] at this
      have c5 : δ ^ (-(3 / K) : ℝ) * δ ^ (-e k) ≤ δ ^ (κ / 4) * (δ ^ (-((k : ℝ) / K * ε)) * δ ^ (-κ)) := by
        rw [← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
        refine hmono _ _ ?_
        have e1 : s k * κ ≤ κ := by
          have := mul_le_mul_of_nonneg_right (hs1 k hk) hκ.le
          linarith
        have e2 : (3 + ε) / K = 3 / K + ε / K := by ring
        have e3 : s k * ε = (k : ℝ) / K * ε + ε / K := by rw [hs]; ring
        have e4 : s k * (ε + κ / 4) = s k * ε + s k * κ / 4 := by ring
        rw [he, e4, e3]
        linarith
      have c6 := G₆ δ hδ l6
      have c7 := hP (-κ)
      have c8 := hP (κ / 4)
      have c9 : 0 < ρ ^ (-ε) := Real.rpow_pos_of_pos hρ0 _
      calc (6 * ρ / δ ^ s k) ^ 3 * δ ^ (-e k) ≤ (216 * δ ^ (-(3 / K) : ℝ)) * δ ^ (-e k) :=
            mul_le_mul_of_nonneg_right c3 (hP _).le
        _ = 216 * (δ ^ (-(3 / K) : ℝ) * δ ^ (-e k)) := by ring
        _ ≤ 216 * (δ ^ (κ / 4) * (ρ ^ (-ε) * δ ^ (-κ))) := by
            refine mul_le_mul_of_nonneg_left (c5.trans ?_) (by norm_num)
            gcongr
        _ = (δ ^ (κ / 4) * 216) * (ρ ^ (-ε) * δ ^ (-κ)) := by ring
        _ ≤ 1 * (ρ ^ (-ε) * δ ^ (-κ)) := by gcongr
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
theorem main : H1 → H2 → OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  exact ⟨max ε₁ (ε - κ / 2), lt_max_of_lt_left a1, max_lt a2 (by linarith), κ, hκ, τ, hτ, hτ1,
    ζ, hζ, η, hη, d, hd, fun δ hδ hl V Y e1 e2 e3 hb => R δ hδ hl V Y e1 e2 e3 hb.1 hb.2.1⟩

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
