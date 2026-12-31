import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
# Reduction of the core at all scales to families with a nearly Lipschitz plane map

The target is the exponent gain for plany sticky families that are extremal at all scales (Wang-Zahl,
arXiv:2210.09581). We replace it by two statements:
- `H1`: a counting lemma at one scale. A ball of radius `r` has few points with transverse normals, because each point
  sees a large part of the separated tubes that meet the ball, and two transverse planes have few common tubes;
- `H2`: the core for families whose plane map `n` is Lipschitz with constant `δ ^ (-κ)` at all scales above `δ`, up to sign.

Proof. Fix the scale `r = δ ^ (k / K)`. By `H1` the normals in a grid cube of side `r / 2` are near at most `δ ^ (-4 κ')`
centres. `pick2` selects the best centre in each cube and `pick1` one residue class of cubes modulo 3, so two near points
are in the same cube (`trim`). The selection is a set `A` of points, so the multiplicity and all other conditions stay
true for `Y v ∩ A`. After `K` scales (`trims`) the loss of mass is `δ ^ (-4 κ' K)`, and `κ'` is selected after the
parameters of `H2`. `near_lip` goes from the finite grid of scales to all distances.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

open MeasureTheory Metric Module
open OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1 (small_pow)
open OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1 (grid)

/-- Planes in one ball. Let the tubes through each point `x` be in the plane normal to `n x` up to the angle `r`, with
at least `μ` tubes through each point, at most `a` of them in a cap of radius `r`, at most `b` of them in a cap of
radius `20 r / θ`, and at most `N` tubes with mutual distance above `r` that meet a ball of radius `r`. If `b` is small,
then a ball of radius `r` has at most `4 a N / μ` points whose normals have mutual distance above `θ` up to sign. -/
def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let X := E × E
  ∀ (V : Finset X) (Y : X → Set E) (n : E → E) (r θ a b N μ : ℝ), 0 < r → 0 < θ → 0 < μ →
   (∀ v ∈ V, ‖v.2‖ = 1) → (∀ x, ‖n x‖ = 1) → (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ r) →
   (∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ)) →
   (∀ x w : E, ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ r}.ncard : ℝ) ≤ a) →
   (∀ x w : E, ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ 20 * r / θ}.ncard : ℝ) ≤ b) →
   (∀ x : E, ∀ W ⊆ V, (∀ v ∈ W, ∀ w ∈ W, v ≠ w → r < ‖v - w‖) →
    (∀ w ∈ W, ∃ y ∈ Y w, ‖y - x‖ ≤ r) → (W.card : ℝ) ≤ N) →
   160 * a ^ 2 * N ^ 2 * b ≤ μ ^ 3 →
   ∀ (z : E) (S : Finset E), (∀ x ∈ S, ‖x - z‖ ≤ r ∧ ∃ v ∈ V, x ∈ Y v) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → θ < ‖n x - n y‖ ∧ θ < ‖n x + n y‖) → (S.card : ℝ) * μ ≤ 4 * a * N

/-- Plany sticky families that are extremal at all scales and have a nearly Lipschitz plane map (Wang-Zahl core). The
estimate holds for all exponents above `ε`. The tubes through each point `x` are in the plane normal to `n x` up to the
angle `δ ^ (1 - τ)`, and up to sign `n` is Lipschitz with constant `δ ^ (-κ)` at all scales above `δ`. The multiplicity is
constant and at least `δ ^ (-(ε - κ))`. For all scales `ρ`, at most `(ρ / δ) ^ ε δ ^ (-κ)` tubes through a point are in a
cap of radius `ρ`, and at most `ρ ^ (-ε) δ ^ (-κ)` tubes with mutual distance above `ρ` meet a ball of radius `ρ`.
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
   (∃ n : E → E, Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - τ)) ∧
     ∀ v ∈ V, ∀ x ∈ Y v, ∀ w ∈ V, ∀ y ∈ Y w,
      ‖n x - n y‖ ≤ δ ^ (-κ) * (‖x - y‖ + δ) ∨ ‖n x + n y‖ ≤ δ ^ (-κ) * (‖x - y‖ + δ)) ∧
   (∀ (x w : E) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
    ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤ (ρ / δ) ^ ε * δ ^ (-κ)) ∧
   (∀ (x : E) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 → ∀ W ⊆ V, (∀ a ∈ W, ∀ b ∈ W, a ≠ b → ρ < ‖a - b‖) →
    (∀ w ∈ W, ∃ y ∈ Y w, ‖y - x‖ ≤ ρ) → (W.card : ℝ) ≤ ρ ^ (-ε) * δ ^ (-κ)) ∧
   ∃ μ : ℝ, δ ^ (-(ε - κ)) ≤ μ ∧ ∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧
    ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ

/-- A maximal separated set gives finitely many centres. -/
theorem centres {n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} {θ : ℝ} (hθ : 0 < θ) (P : Set (EuclideanSpace ℝ (Fin 3))) (m : ℕ)
    (h : ∀ S : Finset (EuclideanSpace ℝ (Fin 3)), (∀ x ∈ S, x ∈ P) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → θ < ‖n x - n y‖ ∧ θ < ‖n x + n y‖) → S.card ≤ m) :
    ∃ c : ℕ → (EuclideanSpace ℝ (Fin 3)), ∀ x ∈ P, ∃ i < m, ‖n x - c i‖ ≤ θ ∨ ‖n x + c i‖ ≤ θ := by
  classical
  obtain ⟨k, hk, S, hS1, hS2, hSk, hmax⟩ : ∃ k ≤ m, ∃ S : Finset (EuclideanSpace ℝ (Fin 3)), (∀ x ∈ S, x ∈ P) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → θ < ‖n x - n y‖ ∧ θ < ‖n x + n y‖) ∧ S.card = k ∧
      ∀ T : Finset (EuclideanSpace ℝ (Fin 3)), (∀ x ∈ T, x ∈ P) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → θ < ‖n x - n y‖ ∧ θ < ‖n x + n y‖) → T.card ≤ k := by
    have ex : ∃ k : ℕ, ∀ T : Finset (EuclideanSpace ℝ (Fin 3)), (∀ x ∈ T, x ∈ P) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → θ < ‖n x - n y‖ ∧ θ < ‖n x + n y‖) → T.card ≤ k := ⟨m, h⟩
    refine ⟨Nat.find ex, Nat.find_min' ex h, ?_⟩
    by_contra hcon
    push Not at hcon
    rcases Nat.eq_zero_or_pos (Nat.find ex) with h0 | h0
    · obtain ⟨T, t1, t2, t3⟩ := hcon ∅ (by simp) (by simp) (by simp [h0])
      exact absurd (Nat.find_spec ex T t1 t2) (not_le.mpr t3)
    · refine Nat.find_min ex (Nat.sub_lt h0 one_pos) fun T t1 t2 => ?_
      have t3 := Nat.find_spec ex T t1 t2
      by_contra t4
      have t5 : T.card = Nat.find ex := by omega
      obtain ⟨T', t1', t2', t3'⟩ := hcon T t1 t2 t5
      exact absurd (Nat.find_spec ex T' t1' t2') (not_le.mpr t3')
  refine ⟨fun i => if hi : i < S.card then n (S.equivFin.symm ⟨i, hi⟩ : (EuclideanSpace ℝ (Fin 3))) else 0, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ S, ‖n x - n y‖ ≤ θ ∨ ‖n x + n y‖ ≤ θ := by
    by_contra hcon
    push Not at hcon
    have hxS : x ∉ S := fun hxS => by
      have := (hcon x hxS).1
      rw [sub_self, norm_zero] at this
      linarith
    have := hmax (insert x S) (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · exact hS1 z hz) (by
      intro z hz w hw hzw
      rcases Finset.mem_insert.mp hz with e1 | hz'
      · rcases Finset.mem_insert.mp hw with e2 | hw'
        · exact absurd (e1.trans e2.symm) hzw
        · rw [e1]; exact hcon w hw'
      · rcases Finset.mem_insert.mp hw with e2 | hw'
        · have := hcon z hz'
          rw [e2, norm_sub_rev, add_comm]
          exact this
        · exact hS2 z hz' w hw' hzw)
    rw [Finset.card_insert_of_notMem hxS] at this
    omega
  refine ⟨S.equivFin ⟨y, hy⟩, lt_of_lt_of_le (S.equivFin ⟨y, hy⟩).2 (hSk ▸ hk), ?_⟩
  simpa using hxy

/-- Pigeonhole for a map with finitely many values. -/
theorem pick1 {β : Type*} (ν : Measure (EuclideanSpace ℝ (Fin 3))) (f : (EuclideanSpace ℝ (Fin 3)) → β) (F : Finset β) (hF : F.Nonempty)
    (h : ν {x | f x ∉ F} = 0) : ∃ b ∈ F, ν Set.univ ≤ F.card * ν {x | f x = b} := by
  obtain ⟨b, hb, hmax⟩ := F.exists_max_image (fun b => ν {x | f x = b}) hF
  refine ⟨b, hb, ?_⟩
  have s : (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ⊆ {x | f x ∉ F} ∪ ⋃ b ∈ F, {x | f x = b} := by
    intro x _
    by_cases hx : f x ∈ F
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨f x, hx, rfl⟩)
    · exact Or.inl hx
  calc ν Set.univ ≤ ν {x | f x ∉ F} + ν (⋃ b ∈ F, {x | f x = b}) := (measure_mono s).trans (measure_union_le _ _)
    _ ≤ 0 + ∑ b ∈ F, ν {x | f x = b} := add_le_add h.le (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _b ∈ F, ν {x | f x = b} := by rw [zero_add]; exact Finset.sum_le_sum fun c hc => hmax c hc
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Pigeonhole in each cell of a countable partition. -/
theorem pick2 (ν : Measure (EuclideanSpace ℝ (Fin 3))) (q : (EuclideanSpace ℝ (Fin 3)) → (Fin 3 → ℤ)) (hq : Measurable q) (f : (EuclideanSpace ℝ (Fin 3)) → ℕ) (hf : Measurable f) (m : ℕ)
    (hm : 0 < m) (h : ν {x | ¬ f x < m} = 0) :
    ∃ I : (Fin 3 → ℤ) → ℕ, ν Set.univ ≤ m * ν {x | f x = I (q x)} := by
  have hc : ∀ k, MeasurableSet (q ⁻¹' {k}) := fun k => hq (measurableSet_singleton k)
  have key : ∀ k : Fin 3 → ℤ, ∃ i, ν (q ⁻¹' {k}) ≤ m * ν (q ⁻¹' {k} ∩ {x | f x = i}) := by
    intro k
    obtain ⟨i, _, hi⟩ := pick1 (ν.restrict (q ⁻¹' {k})) f (Finset.range m) (Finset.nonempty_range_iff.mpr hm.ne') (by
      refine le_antisymm ((Measure.restrict_apply_le _ _).trans ?_) bot_le
      simpa using h.le)
    refine ⟨i, ?_⟩
    rw [Measure.restrict_apply_univ, Finset.card_range,
      Measure.restrict_apply (show MeasurableSet {x | f x = i} from hf (measurableSet_singleton i)), Set.inter_comm] at hi
    exact hi
  choose I hI using key
  refine ⟨I, ?_⟩
  have hI' : Measurable fun x => I (q x) := (measurable_of_countable I).comp hq
  have hG : MeasurableSet {x | f x = I (q x)} := measurableSet_eq_fun hf hI'
  have e1 : ν Set.univ = ∑' k, ν (q ⁻¹' {k}) := by
    rw [← measure_iUnion (fun i j hij => ?_) hc]
    · congr 1; ext x; simp
    · exact Set.disjoint_left.mpr fun x hx hy => hij (hx.symm.trans hy)
  have e2 : ν {x | f x = I (q x)} = ∑' k, ν (q ⁻¹' {k} ∩ {x | f x = I k}) := by
    rw [← measure_iUnion (fun i j hij => ?_) fun k => (hc k).inter (show MeasurableSet {x | f x = I k} from hf (measurableSet_singleton _))]
    · congr 1; ext x; simp
    · exact Set.disjoint_left.mpr fun x hx hy => hij (hx.1.symm.trans hy.1)
  rw [e1, e2, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum hI

/-- One scale: keep a set of points on which the normal is almost constant in each ball of radius `r / 2`. -/
theorem trim {n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} (hn : Measurable n) {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (ν : Measure (EuclideanSpace ℝ (Fin 3))) (P : Set (EuclideanSpace ℝ (Fin 3)))
    (hP : ν Pᶜ = 0) (m : ℕ) (hm : 0 < m)
    (h : ∀ (z : (EuclideanSpace ℝ (Fin 3))) (S : Finset (EuclideanSpace ℝ (Fin 3))), (∀ x ∈ S, ‖x - z‖ ≤ r ∧ x ∈ P) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → θ < ‖n x - n y‖ ∧ θ < ‖n x + n y‖) → S.card ≤ m) :
    ∃ G : Set (EuclideanSpace ℝ (Fin 3)), MeasurableSet G ∧ ν Set.univ ≤ (27 * m : ℕ) * ν G ∧
      ∀ x ∈ G ∩ P, ∀ y ∈ G ∩ P, ‖x - y‖ ≤ r / 2 → ‖n x - n y‖ ≤ 2 * θ ∨ ‖n x + n y‖ ≤ 2 * θ := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : (EuclideanSpace ℝ (Fin 3)) → Fin 3 → ℤ, q = fun x i => ⌊x i / (r / 2)⌋ := ⟨_, rfl⟩
  have hqm : Measurable q := by
    rw [hq]
    refine measurable_pi_iff.mpr fun i => Int.measurable_floor.comp ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).div_const _
  have hc : ∀ k : Fin 3 → ℤ, ∃ c : ℕ → (EuclideanSpace ℝ (Fin 3)), ∀ x ∈ {x | x ∈ P ∧ q x = k}, ∃ i < m, ‖n x - c i‖ ≤ θ ∨ ‖n x + c i‖ ≤ θ := by
    intro k
    refine centres hθ _ m fun S hS hs => h (WithLp.toLp 2 fun i => (k i : ℝ) * (r / 2)) S (fun x hx => ⟨?_, (hS x hx).1⟩) hs
    have hk := (hS x hx).2
    have hi : ∀ i, |x i - (k i : ℝ) * (r / 2)| ≤ r / 2 := by
      intro i
      have e : ⌊x i / (r / 2)⌋ = k i := by rw [← hk, hq]
      have h1 := Int.floor_le (x i / (r / 2))
      have h2 := Int.lt_floor_add_one (x i / (r / 2))
      rw [e, le_div_iff₀ (by positivity)] at h1
      rw [e, div_lt_iff₀ (by positivity)] at h2
      rw [abs_le]
      constructor <;> nlinarith
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left hr.le, Fin.sum_univ_three]
    have hsq : ∀ i, ‖(x - WithLp.toLp 2 fun i => (k i : ℝ) * (r / 2)) i‖ ^ 2 ≤ (r / 2) ^ 2 := by
      intro i
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hi i) 2
    have := hsq 0
    have := hsq 1
    have := hsq 2
    nlinarith [sq_nonneg r]
  choose c hc using hc
  have hcm : ∀ i, Measurable fun x => c (q x) i := fun i =>
    (measurable_of_countable fun k => c k i).comp hqm
  obtain ⟨p, hp⟩ : ∃ p : (EuclideanSpace ℝ (Fin 3)) → ℕ → Prop, ∀ x i, p x i ↔ (‖n x - c (q x) i‖ ≤ θ ∨ ‖n x + c (q x) i‖ ≤ θ) ∨ m ≤ i :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hpe : ∀ x, ∃ i, p x i := fun x => ⟨m, (hp _ _).mpr (Or.inr le_rfl)⟩
  have hpm : ∀ i, MeasurableSet {x | p x i} := by
    intro i
    have e : {x | p x i} = ({x | ‖n x - c (q x) i‖ ≤ θ} ∪ {x | ‖n x + c (q x) i‖ ≤ θ}) ∪ {_x | m ≤ i} := by
      ext x; exact hp x i
    rw [e]
    exact ((measurableSet_le (hn.sub (hcm i)).norm measurable_const).union
      (measurableSet_le (hn.add (hcm i)).norm measurable_const)).union (MeasurableSet.const _)
  have hfm : Measurable fun x => Nat.find (hpe x) := measurable_find hpe hpm
  obtain ⟨I, hI⟩ := pick2 ν q hqm _ hfm m hm (by
    refine measure_mono_null (t := Pᶜ) (fun x (hx : ¬ _) (hxP : x ∈ P) => hx ?_) hP
    obtain ⟨i, hi, hi'⟩ := hc (q x) x ⟨hxP, rfl⟩
    exact lt_of_le_of_lt (Nat.find_min' (hpe x) ((hp _ _).mpr (Or.inl hi'))) hi)
  have hG : MeasurableSet {x | Nat.find (hpe x) = I (q x)} :=
    measurableSet_eq_fun hfm ((measurable_of_countable I).comp hqm)
  obtain ⟨res, hres⟩ : ∃ res : (EuclideanSpace ℝ (Fin 3)) → Fin 3 → ℤ, res = fun x i => q x i % 3 := ⟨_, rfl⟩
  have hresm : Measurable res := by
    rw [hres]
    exact (measurable_of_countable fun (k : Fin 3 → ℤ) i => k i % 3).comp hqm
  obtain ⟨b, _, hb⟩ := pick1 (ν.restrict {x | Nat.find (hpe x) = I (q x)}) res
    (Fintype.piFinset fun _ : Fin 3 => Finset.Ico (0 : ℤ) 3) (by decide) (by
      have : {x | res x ∉ Fintype.piFinset fun _ : Fin 3 => Finset.Ico (0 : ℤ) 3} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not, Fintype.mem_piFinset, Finset.mem_Ico]
        intro i
        rw [hres]
        exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
      rw [this, measure_empty])
  have hbm : MeasurableSet {x | res x = b} := hresm (measurableSet_singleton b)
  rw [Measure.restrict_apply_univ, Measure.restrict_apply hbm, Fintype.card_piFinset] at hb
  refine ⟨{x | res x = b} ∩ {x | Nat.find (hpe x) = I (q x)}, hbm.inter hG, ?_, ?_⟩
  · refine hI.trans ((mul_le_mul_right hb _).trans (le_of_eq ?_))
    have e : ∏ _i : Fin 3, (Finset.Ico (0 : ℤ) 3).card = 27 := by decide
    rw [e, Nat.cast_mul, ← mul_assoc]
    congr 1
    exact mul_comm _ _
  · rintro x ⟨⟨x1, x2⟩, x3⟩ y ⟨⟨y1, y2⟩, y3⟩ hxy
    have hqq : q x = q y := by
      funext i
      have h1 : q x i % 3 = q y i % 3 := by
        have := congrFun (x1.trans y1.symm) i
        rw [hres] at this
        exact this
      have h2 := (PiLp.norm_apply_le (x - y) i).trans hxy
      rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le] at h2
      have h3 : q x i ≤ q y i + 1 := by
        rw [hq]
        change ⌊x i / (r / 2)⌋ ≤ ⌊y i / (r / 2)⌋ + 1
        rw [← Int.floor_add_one]
        refine Int.floor_le_floor ?_
        rw [div_add_one (by positivity)]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h4 : q y i ≤ q x i + 1 := by
        rw [hq]
        change ⌊y i / (r / 2)⌋ ≤ ⌊x i / (r / 2)⌋ + 1
        rw [← Int.floor_add_one]
        refine Int.floor_le_floor ?_
        rw [div_add_one (by positivity)]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      omega
    have near : ∀ x ∈ P, Nat.find (hpe x) = I (q x) → ‖n x - c (q x) (I (q x))‖ ≤ θ ∨ ‖n x + c (q x) (I (q x))‖ ≤ θ := by
      intro x hx e
      obtain ⟨i, hi, hi'⟩ := hc (q x) x ⟨hx, rfl⟩
      have h1 := Nat.find_min' (hpe x) ((hp _ _).mpr (Or.inl hi'))
      have h2 := (hp _ _).mp (Nat.find_spec (hpe x))
      rw [e] at h1 h2
      rcases h2 with h2 | h2
      · exact h2
      · omega
    have a1 := near x x3 x2
    have a2 := near y y3 y2
    rw [← hqq] at a2
    generalize c (q x) (I (q x)) = w at a1 a2
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
    · left
      rw [show n x - n y = (n x - w) - (n y - w) by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    · right
      rw [show n x + n y = (n x - w) + (n y + w) by abel]
      exact (norm_add_le _ _).trans (by linarith)
    · right
      rw [show n x + n y = (n x + w) + (n y - w) by abel]
      exact (norm_add_le _ _).trans (by linarith)
    · left
      rw [show n x - n y = (n x + w) - (n y + w) by abel]
      exact (norm_sub_le _ _).trans (by linarith)

/-- Finitely many scales. -/
theorem trims {n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} (hn : Measurable n) (r θ : ℕ → ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 3))) (P : Set (EuclideanSpace ℝ (Fin 3)))
    (hP : ν Pᶜ = 0) (m : ℕ) (hm : 0 < m) (K : ℕ) (hr : ∀ k < K, 0 < r k) (hθ : ∀ k < K, 0 < θ k)
    (h : ∀ k < K, ∀ (z : (EuclideanSpace ℝ (Fin 3))) (S : Finset (EuclideanSpace ℝ (Fin 3))), (∀ x ∈ S, ‖x - z‖ ≤ r k ∧ x ∈ P) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → θ k < ‖n x - n y‖ ∧ θ k < ‖n x + n y‖) → S.card ≤ m) :
    ∃ G : Set (EuclideanSpace ℝ (Fin 3)), MeasurableSet G ∧ ν Set.univ ≤ ((27 * m : ℕ) : ENNReal) ^ K * ν G ∧
      ∀ k < K, ∀ x ∈ G ∩ P, ∀ y ∈ G ∩ P, ‖x - y‖ ≤ r k / 2 → ‖n x - n y‖ ≤ 2 * θ k ∨ ‖n x + n y‖ ≤ 2 * θ k := by
  induction K with
  | zero => exact ⟨Set.univ, MeasurableSet.univ, by simp, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ K ih =>
    obtain ⟨G, g1, g2, g3⟩ := ih (fun k hk => hr k (Nat.lt_succ_of_lt hk)) (fun k hk => hθ k (Nat.lt_succ_of_lt hk))
      fun k hk => h k (Nat.lt_succ_of_lt hk)
    obtain ⟨G', g1', g2', g3'⟩ := trim hn (hr K (Nat.lt_succ_self K)) (hθ K (Nat.lt_succ_self K)) (ν.restrict G) P
      (le_antisymm ((Measure.restrict_apply_le _ _).trans hP.le) bot_le) m hm (h K (Nat.lt_succ_self K))
    rw [Measure.restrict_apply_univ, Measure.restrict_apply g1'] at g2'
    refine ⟨G' ∩ G, g1'.inter g1, ?_, ?_⟩
    · refine g2.trans ((mul_le_mul_right g2' _).trans (le_of_eq ?_))
      rw [pow_succ, mul_assoc]
    · intro k hk x hx y hy
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact g3 k hk x ⟨hx.1.2, hx.2⟩ y ⟨hy.1.2, hy.2⟩
      · exact g3' x ⟨hx.1.1, hx.2⟩ y ⟨hy.1.1, hy.2⟩

/-- The parameters: all numerical conditions for small `δ`. -/
theorem numer {ε lam κ : ℝ} (hε : 0 < ε) (hl : 0 < lam) (hκ : 0 < κ) (h : κ ≤ lam * ε / 16)
    (small_pow : ∀ {c K : ℝ}, 0 < c → 0 < K → ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d → δ ^ c * K ≤ 1) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ < d → 20 * δ ^ lam ≤ 1 ∧
      (∀ r : ℝ, 0 < r → 160 * ((r / δ) ^ ε * δ ^ (-κ)) ^ 2 * (r ^ (-ε) * δ ^ (-κ)) ^ 2 *
        ((20 * δ ^ lam / δ) ^ ε * δ ^ (-κ)) ≤ (δ ^ (-(ε - κ))) ^ 3) ∧
      ∃ m : ℕ, 0 < m ∧ ((27 * m : ℕ) : ℝ) ≤ δ ^ (-(4 * κ)) ∧
        ∀ r : ℝ, 0 < r → ∀ s : ℕ, (s : ℝ) * δ ^ (-(ε - κ)) ≤
          4 * ((r / δ) ^ ε * δ ^ (-κ)) * (r ^ (-ε) * δ ^ (-κ)) → s ≤ m := by
  obtain ⟨d₁, hd₁, g1⟩ := small_pow hl (by norm_num : (0 : ℝ) < 20)
  obtain ⟨d₂, hd₂, g2⟩ := small_pow (c := 8 * κ) (K := 160 * 20 ^ ε) (by linarith) (by positivity)
  obtain ⟨d₃, hd₃, g3⟩ := small_pow hκ (by norm_num : (0 : ℝ) < 135)
  refine ⟨min 1 (min d₁ (min d₂ d₃)), lt_min one_pos (lt_min hd₁ (lt_min hd₂ hd₃)), min_le_left _ _, ?_⟩
  intro δ hδ hlt
  simp only [lt_min_iff] at hlt
  obtain ⟨l0, l1, l2, l3⟩ := hlt
  have hP : ∀ t : ℝ, 0 < δ ^ t := fun t => Real.rpow_pos_of_pos hδ _
  have hmono : ∀ s t : ℝ, s ≤ t → δ ^ t ≤ δ ^ s := fun s t h => Real.rpow_le_rpow_of_exponent_ge hδ l0.le h
  have key : ∀ r : ℝ, 0 < r → ((r / δ) ^ ε * δ ^ (-κ)) * (r ^ (-ε) * δ ^ (-κ)) = δ ^ (-ε - 2 * κ) := by
    intro r hr
    have e1 : r ^ ε * r ^ (-ε) = 1 := by rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
    have e2 : δ ^ (-ε - 2 * κ) = δ ^ (-ε) * δ ^ (-κ) * δ ^ (-κ) := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; congr 1; ring
    rw [Real.div_rpow hr.le hδ.le, div_eq_mul_inv, ← Real.rpow_neg hδ.le, e2]
    calc _ = (r ^ ε * r ^ (-ε)) * (δ ^ (-ε) * δ ^ (-κ) * δ ^ (-κ)) := by ring
      _ = _ := by rw [e1, one_mul]
  refine ⟨by have := g1 δ hδ l1; linarith, fun r hr => ?_, ?_⟩
  · have e1 : (20 * δ ^ lam / δ) ^ ε = 20 ^ ε * δ ^ (lam * ε) * δ ^ (-ε) := by
      rw [Real.div_rpow (by positivity) hδ.le, Real.mul_rpow (by norm_num) (hP _).le, ← Real.rpow_mul hδ.le,
        div_eq_mul_inv, ← Real.rpow_neg hδ.le]
    have e2 : (δ ^ (-ε - 2 * κ)) ^ 2 * (δ ^ (lam * ε) * δ ^ (-ε) * δ ^ (-κ)) = δ ^ (lam * ε - 3 * ε - 5 * κ) := by
      rw [pow_two, ← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ]; congr 1; ring
    have e3 : (δ ^ (-(ε - κ))) ^ 3 = δ ^ (-3 * ε + 3 * κ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; congr 1; push_cast; ring
    have e4 : δ ^ (lam * ε - 3 * ε - 5 * κ) ≤ δ ^ (8 * κ) * δ ^ (-3 * ε + 3 * κ) := by
      rw [← Real.rpow_add hδ]; exact hmono _ _ (by linarith)
    have g := g2 δ hδ l2
    have hk := key r hr
    have p := hP (-3 * ε + 3 * κ)
    have p20 : (0 : ℝ) < 20 ^ ε := by positivity
    calc _ = 160 * (((r / δ) ^ ε * δ ^ (-κ)) * (r ^ (-ε) * δ ^ (-κ))) ^ 2 *
          ((20 * δ ^ lam / δ) ^ ε * δ ^ (-κ)) := by ring
      _ = 160 * 20 ^ ε * ((δ ^ (-ε - 2 * κ)) ^ 2 * (δ ^ (lam * ε) * δ ^ (-ε) * δ ^ (-κ))) := by rw [hk, e1]; ring
      _ ≤ 160 * 20 ^ ε * (δ ^ (8 * κ) * δ ^ (-3 * ε + 3 * κ)) := by rw [e2]; gcongr
      _ = (δ ^ (8 * κ) * (160 * 20 ^ ε)) * δ ^ (-3 * ε + 3 * κ) := by ring
      _ ≤ 1 * δ ^ (-3 * ε + 3 * κ) := by gcongr
      _ = _ := by rw [one_mul, e3]
  · have q1 : 1 ≤ δ ^ (-(3 * κ)) := by
      have := hmono (-(3 * κ)) 0 (by linarith)
      rwa [Real.rpow_zero] at this
    refine ⟨⌊4 * δ ^ (-(3 * κ))⌋₊ + 1, Nat.succ_pos _, ?_, fun r hr s hs => ?_⟩
    · have h1 := Nat.floor_le (by positivity : 0 ≤ 4 * δ ^ (-(3 * κ)))
      have e : δ ^ (-(3 * κ)) = δ ^ κ * δ ^ (-(4 * κ)) := by rw [← Real.rpow_add hδ]; congr 1; ring
      have g := mul_le_mul_of_nonneg_right (g3 δ hδ l3) (hP (-(4 * κ))).le
      push_cast
      nlinarith
    · refine Nat.le_succ_of_le (Nat.le_floor ?_)
      have e : δ ^ (-ε - 2 * κ) = δ ^ (-(3 * κ)) * δ ^ (-(ε - κ)) := by rw [← Real.rpow_add hδ]; congr 1; ring
      rw [mul_assoc, key r hr, e, ← mul_assoc] at hs
      exact le_of_mul_le_mul_right hs (hP _)

/-- The constant shape of the hypotheses for all points. -/
theorem near_lip {δ κ lam : ℝ} {K : ℕ} {n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} (hδ : 0 < δ) (hδ1 : δ < 1) (hK : 0 < K) (hn : ∀ x, ‖n x‖ = 1)
    (hκ : 0 < κ) (h1 : 1 / K + lam ≤ κ / 2) (h4 : δ ^ (κ / 2) * 4 ≤ 1)
    (grid : ∀ {ρ : ℝ}, δ ≤ ρ → ρ ≤ 1 → ∃ k < K, ρ ≤ δ ^ ((k : ℝ) / K) ∧ δ ^ (((k : ℝ) + 1) / K) ≤ ρ) (x y : (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ k < K, ‖x - y‖ ≤ δ ^ ((k : ℝ) / K) / 2 → ‖n x - n y‖ ≤ 2 * (δ ^ ((k : ℝ) / K) * δ ^ (-lam)) ∨
      ‖n x + n y‖ ≤ 2 * (δ ^ ((k : ℝ) / K) * δ ^ (-lam))) :
    ‖n x - n y‖ ≤ δ ^ (-κ) * (‖x - y‖ + δ) ∨ ‖n x + n y‖ ≤ δ ^ (-κ) * (‖x - y‖ + δ) := by
  have hP : ∀ t : ℝ, 0 < δ ^ t := fun t => Real.rpow_pos_of_pos hδ _
  have hmono : ∀ s t : ℝ, s ≤ t → δ ^ t ≤ δ ^ s := fun s t h => Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le h
  have h0 := norm_nonneg (x - y)
  have k4 : 4 * δ ^ (-(κ / 2)) ≤ δ ^ (-κ) := by
    have e : δ ^ (-(κ / 2)) = δ ^ (κ / 2) * δ ^ (-κ) := by rw [← Real.rpow_add hδ]; congr 1; ring
    have := mul_le_mul_of_nonneg_right h4 (hP (-κ)).le
    rw [e]; linarith
  rcases le_total (2 * (‖x - y‖ + δ)) 1 with h2 | h2
  · obtain ⟨k, hk, a1, a2⟩ := grid (ρ := 2 * (‖x - y‖ + δ)) (by linarith) h2
    have b : 2 * (δ ^ ((k : ℝ) / K) * δ ^ (-lam)) ≤ δ ^ (-κ) * (‖x - y‖ + δ) := by
      have c1 : δ ^ ((k : ℝ) / K) * δ ^ (-lam) ≤ δ ^ (((k : ℝ) + 1) / K) * δ ^ (-(κ / 2)) := by
        rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
        refine hmono _ _ ?_
        rw [add_div]; linarith
      have c2 := mul_le_mul_of_nonneg_right a2 (hP (-(κ / 2))).le
      have c3 := mul_le_mul_of_nonneg_right k4 (by linarith : 0 ≤ ‖x - y‖ + δ)
      linarith
    exact (h k hk (by linarith)).imp (fun h => h.trans b) fun h => h.trans b
  · left
    have c1 := norm_sub_le (n x) (n y)
    rw [hn, hn] at c1
    have c2 : 1 ≤ δ ^ (-(κ / 2)) := by
      have := hmono (-(κ / 2)) 0 (by linarith)
      rwa [Real.rpow_zero] at this
    have c3 := mul_le_mul_of_nonneg_right (k4.trans' (by linarith : (4 : ℝ) ≤ 4 * δ ^ (-(κ / 2)))) (by linarith : 0 ≤ ‖x - y‖ + δ)
    linarith

set_option maxHeartbeats 1000000 in
/-- The gain for families with a nearly Lipschitz plane map gives the gain for all extremal plany families. -/
theorem core (C : ℝ → ℝ → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop)
    (hC2 : ∀ ζ ζ' δ V, 0 < δ → δ ≤ 1 → ζ ≤ ζ' → C ζ δ V → C ζ' δ V)
    (hC4 : ∀ ζ δ V, C ζ δ V → ∀ v ∈ V, ‖v.2‖ = 1)
    (ε ε₁ κ τ : ℝ) (hε : 0 < ε) (hκ : 0 < κ) (hτ : 0 < τ) (hτ1 : τ < 1) (h1 : H1)
    (hext : ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V → (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ((∃ n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - τ)) ∧
         ∀ v ∈ V, ∀ x ∈ Y v, ∀ w ∈ V, ∀ y ∈ Y w,
          ‖n x - n y‖ ≤ δ ^ (-κ) * (‖x - y‖ + δ) ∨ ‖n x + n y‖ ≤ δ ^ (-κ) * (‖x - y‖ + δ)) ∧
       (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤ (ρ / δ) ^ ε * δ ^ (-κ)) ∧
       (∀ (x : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 → ∀ W ⊆ V, (∀ a ∈ W, ∀ b ∈ W, a ≠ b → ρ < ‖a - b‖) →
        (∀ w ∈ W, ∃ y ∈ Y w, ‖y - x‖ ≤ ρ) → (W.card : ℝ) ≤ ρ ^ (-ε) * δ ^ (-κ)) ∧
       ∃ μ : ℝ, δ ^ (-(ε - κ)) ≤ μ ∧ ∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧
        ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ) →
      ENNReal.ofReal (δ ^ ε₁ * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) :
    ∃ κ' : ℝ, 0 < κ' ∧ ∃ τ' : ℝ, 0 < τ' ∧ τ' < 1 ∧ ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V → (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ((∃ n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ ∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - τ')) ∧
       (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤ (ρ / δ) ^ ε * δ ^ (-κ')) ∧
       (∀ (x : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 → ∀ W ⊆ V, (∀ a ∈ W, ∀ b ∈ W, a ≠ b → ρ < ‖a - b‖) →
        (∀ w ∈ W, ∃ y ∈ Y w, ‖y - x‖ ≤ ρ) → (W.card : ℝ) ≤ ρ ^ (-ε) * δ ^ (-κ')) ∧
       ∃ μ : ℝ, δ ^ (-(ε - κ')) ≤ μ ∧ ∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧
        ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ) →
      ENNReal.ofReal (δ ^ ε₁ * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v) := by
  obtain ⟨ζ, hζ, η, hη, d₀, hd₀, G⟩ := hext
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / κ)
  have hK0 : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hKn : 0 < K := Nat.cast_pos.mp hK0
  have hKκ : 1 / (K : ℝ) ≤ κ / 4 := by
    rw [div_lt_iff₀ hκ] at hK
    rw [div_le_iff₀ hK0]
    linarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = min (κ / 4) (1 / 2) := ⟨_, rfl⟩
  have hl0 : 0 < lam := by rw [hlam]; exact lt_min (by linarith) (by norm_num)
  have hl1 : lam ≤ κ / 4 := by rw [hlam]; exact min_le_left _ _
  have hl2 : lam ≤ 1 / 2 := by rw [hlam]; exact min_le_right _ _
  obtain ⟨κ', hk'⟩ : ∃ κ' : ℝ, κ' = min (lam * ε / 16) (min κ (η / (8 * K))) := ⟨_, rfl⟩
  have k0 : 0 < κ' := by rw [hk']; exact lt_min (by positivity) (lt_min hκ (by positivity))
  have k1 : κ' ≤ lam * ε / 16 := by rw [hk']; exact min_le_left _ _
  have k2 : κ' ≤ κ := by rw [hk']; exact (min_le_right _ _).trans (min_le_left _ _)
  have k3 : 4 * κ' * K ≤ η / 2 := by
    have : κ' ≤ η / (8 * K) := by rw [hk']; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨d₁, hd₁, hd₁1, G₁⟩ := numer hε hl0 k0 k1 small_pow
  obtain ⟨d₂, hd₂, G₂⟩ := small_pow (c := κ / 2) (K := 4) (by linarith) (by norm_num)
  refine ⟨κ', k0, min τ (1 / K), lt_min hτ (by positivity), (min_le_left _ _).trans_lt hτ1, ζ, hζ, η / 2, by linarith,
    min d₀ (min d₁ d₂), lt_min hd₀ (lt_min hd₁ hd₂), ?_⟩
  rintro δ hδ hlt V Y hC hY hM ⟨⟨n, hn, hn1, hpl⟩, hcap, hco, μ, hμ, hμY⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨l0, l1, l2⟩ := hlt
  have hδ1' : δ < 1 := l1.trans_le hd₁1
  have hδ1 : δ ≤ 1 := hδ1'.le
  have hP : ∀ t : ℝ, 0 < δ ^ t := fun t => Real.rpow_pos_of_pos hδ _
  have hmono : ∀ s t : ℝ, s ≤ t → δ ^ t ≤ δ ^ s := fun s t h => Real.rpow_le_rpow_of_exponent_ge hδ hδ1 h
  obtain ⟨n20, nn, m, hm, hm27, hms⟩ := G₁ δ hδ l1
  have hgrid : ∀ {ρ : ℝ}, δ ≤ ρ → ρ ≤ 1 → ∃ k < K, ρ ≤ δ ^ ((k : ℝ) / K) ∧ δ ^ (((k : ℝ) + 1) / K) ≤ ρ :=
    fun a b => grid hKn hδ hδ1' a b
  obtain ⟨P, hPd⟩ : ∃ P : Set (EuclideanSpace ℝ (Fin 3)), P = ⋃ v ∈ V, Y v := ⟨_, rfl⟩
  have hPm : ∀ x, x ∈ P ↔ ∃ v ∈ V, x ∈ Y v := fun x => by rw [hPd]; simp
  obtain ⟨ν, hν⟩ : ∃ ν : Measure (EuclideanSpace ℝ (Fin 3)), ν = ∑ v ∈ V, volume.restrict (Y v) := ⟨_, rfl⟩
  have hνa : ∀ A, MeasurableSet A → ν A = ∑ v ∈ V, volume (Y v ∩ A) := by
    intro A hA
    rw [hν, Measure.finsetSum_apply]
    exact Finset.sum_congr rfl fun v _ => by rw [Measure.restrict_apply hA, Set.inter_comm]
  have hPme : MeasurableSet P := by rw [hPd]; exact Finset.measurableSet_biUnion _ fun v hv => (hY v hv).1
  have hrk : ∀ k < K, δ ^ (1 - 1 / (K : ℝ)) ≤ δ ^ ((k : ℝ) / K) := by
    intro k hk
    refine hmono _ _ ?_
    have : ((k : ℝ) + 1) / K ≤ 1 := by rw [div_le_one hK0]; exact_mod_cast hk
    rw [add_div] at this
    linarith
  obtain ⟨A, a1, a2, a3⟩ := trims hn (fun k => δ ^ ((k : ℝ) / K)) (fun k => δ ^ ((k : ℝ) / K) * δ ^ (-lam)) ν P (by
      rw [hνa _ hPme.compl]
      refine Finset.sum_eq_zero fun v hv => ?_
      have : Y v ∩ Pᶜ = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        exact fun hx => (hPm x).mpr ⟨v, hv, hx⟩
      rw [this, measure_empty]) m hm K (fun k _ => hP _) (fun k _ => mul_pos (hP _) (hP _)) (by
      intro k hk z S hS hs
      have hr1 : δ ^ ((k : ℝ) / K) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by positivity)
      have hr2 : δ ≤ δ ^ ((k : ℝ) / K) := by
        refine le_trans ?_ (hrk k hk)
        have := hmono (1 - 1 / (K : ℝ)) 1 (by have : 0 < 1 / (K : ℝ) := by positivity
                                              linarith)
        rwa [Real.rpow_one] at this
      have e : 20 * δ ^ ((k : ℝ) / K) / (δ ^ ((k : ℝ) / K) * δ ^ (-lam)) = 20 * δ ^ lam := by
        have := hP ((k : ℝ) / K)
        rw [Real.rpow_neg hδ.le]
        have := hP lam
        field_simp
      have hd20 : δ ≤ 20 * δ ^ lam := by
        have := hmono lam 1 (by linarith)
        rw [Real.rpow_one] at this
        have := hP lam
        linarith
      refine hms _ (hP ((k : ℝ) / K)) S.card (h1 V Y n (δ ^ ((k : ℝ) / K)) (δ ^ ((k : ℝ) / K) * δ ^ (-lam))
        ((δ ^ ((k : ℝ) / K) / δ) ^ ε * δ ^ (-κ')) ((20 * δ ^ lam / δ) ^ ε * δ ^ (-κ'))
        ((δ ^ ((k : ℝ) / K)) ^ (-ε) * δ ^ (-κ')) (δ ^ (-(ε - κ'))) (hP _) (mul_pos (hP _) (hP _)) (hP _)
        (hC4 _ _ _ hC) hn1 (fun v hv x hx => (hpl v hv x hx).trans ?_) (fun v hv x hx => hμ.trans (hμY v hv x hx).1)
        (fun x w => hcap x w _ hr2 hr1) (fun x w => ?_) (fun x => hco x _ hr2 hr1) (nn _ (hP _)) z S
        (fun x hx => ⟨(hS x hx).1, (hPm x).mp (hS x hx).2⟩) hs)
      · refine (hmono _ _ ?_).trans (hrk k hk)
        have := min_le_right τ (1 / (K : ℝ))
        linarith
      · rw [e]
        exact hcap x w _ hd20 n20)
  have hsub : (⋃ v ∈ V, Y v ∩ A) ⊆ ⋃ v ∈ V, Y v := Set.iUnion₂_mono fun v _ => Set.inter_subset_left
  refine le_trans ?_ (measure_mono hsub)
  have hmul : ∀ v ∈ V, ∀ x ∈ Y v ∩ A, {w | w ∈ V ∧ x ∈ Y w ∩ A} = {w | w ∈ V ∧ x ∈ Y w} := by
    intro v _ x hx
    ext w
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hx.2⟩⟩
  have hκκ : δ ^ (-κ') ≤ δ ^ (-κ) := hmono _ _ (by linarith)
  refine G δ hδ l0 V (fun v => Y v ∩ A) hC (fun v hv => ⟨(hY v hv).1.inter a1, Set.inter_subset_left.trans (hY v hv).2⟩) ?_
    ⟨⟨n, hn, hn1, fun v hv x hx => (hpl v hv x hx.1).trans (hmono _ _ ?_), fun v hv x hx w hw y hy => ?_⟩, ?_, ?_, μ,
      (hmono _ _ (by linarith)).trans hμ, fun v hv x hx => ?_⟩
  · rw [hνa _ MeasurableSet.univ, hνa _ a1] at a2
    simp only [Set.inter_univ] at a2
    have b1 : ((27 * m : ℕ) : ENNReal) ^ K ≤ ENNReal.ofReal (δ ^ (-(η / 2))) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (Nat.cast_nonneg _) hm27 K).trans ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
      exact hmono _ _ (by linarith)
    have b2 := (hM.trans a2).trans (mul_le_mul_left b1 _)
    have b3 : ENNReal.ofReal (δ ^ (η / 2)) * ENNReal.ofReal (δ ^ (-(η / 2))) = 1 := by
      rw [← ENNReal.ofReal_mul (hP _).le, ← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    calc ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2)
        = ENNReal.ofReal (δ ^ (η / 2)) * ENNReal.ofReal (δ ^ (η / 2) * (V.card : ℝ) * δ ^ 2) := by
          rw [← ENNReal.ofReal_mul (hP _).le]
          congr 1
          have : δ ^ η = δ ^ (η / 2) * δ ^ (η / 2) := by rw [← Real.rpow_add hδ]; congr 1; ring
          rw [this]; ring
      _ ≤ ENNReal.ofReal (δ ^ (η / 2)) * (ENNReal.ofReal (δ ^ (-(η / 2))) * ∑ v ∈ V, volume (Y v ∩ A)) :=
          mul_le_mul_right b2 _
      _ = _ := by rw [← mul_assoc, b3, one_mul]
  · have := min_le_left τ (1 / (K : ℝ))
    linarith
  · exact near_lip (lam := lam) hδ hδ1' hKn hn1 hκ (by linarith) (G₂ δ hδ l2) hgrid x y fun k hk hxy =>
      a3 k hk x ⟨hx.2, (hPm x).mpr ⟨v, hv, hx.1⟩⟩ y ⟨hy.2, (hPm y).mpr ⟨w, hw, hy.1⟩⟩ hxy
  · intro x w ρ hρ hρ1
    have c0 : ({v | v ∈ V ∧ x ∈ Y v ∩ A ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard (fun z hz => ⟨hz.1, hz.2.1.1, hz.2.2⟩)
        (V.finite_toSet.subset fun z hz => hz.1))
    exact (c0.trans (hcap x w ρ hρ hρ1)).trans (mul_le_mul_of_nonneg_left hκκ
      (Real.rpow_nonneg (div_nonneg (hδ.le.trans hρ) hδ.le) _))
  · intro x ρ hρ hρ1 W hW hW1 hW2
    exact (hco x ρ hρ hρ1 W hW hW1 fun w hw => by obtain ⟨y, hy, e⟩ := hW2 w hw; exact ⟨y, hy.1, e⟩).trans
      (mul_le_mul_of_nonneg_left hκκ (Real.rpow_nonneg (hδ.le.trans hρ) _))
  · rw [hmul v hv x hx]
    exact hμY v hv x hx.1

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 ε hε hε2 hyp
  obtain ⟨ε₁, a1, a2, κ, hκ, τ, hτ, hτ1, G⟩ := h2 ε hε hε2 hyp
  obtain ⟨κ', hκ', τ', hτ', hτ1', ζ, hζ, η, hη, d, hd, R⟩ := core (fun ζ δ V =>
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
      rintro ζ δ V ⟨u, c, hu, hV, _⟩
      exact fun v hv => (hV v hv).1) ε ε₁ κ τ hε hκ hτ hτ1 h1 G
  exact ⟨ε₁, a1, a2, κ', hκ', τ', hτ', hτ1', ζ, hζ, η, hη, d, hd, fun δ hδ hl V Y e1 e2 e3 hb => R δ hδ hl V Y e1 e2 e3 hb⟩

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
