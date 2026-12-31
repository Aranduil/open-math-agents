import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Reduction of the core with a nearly Lipschitz plane map to families made of local grains

The target is the exponent gain for plany sticky families that are extremal at all scales and have a nearly Lipschitz
plane map (Wang-Zahl, arXiv:2210.09581). We replace it by two statements:
- `H1`: one dense grain. In each dense shading there is a point `x` such that the union fills a large part of the slab
  with sides `δ ^ (1 / 2)`, `δ ^ (1 / 2)`, `δ` that is normal to `n x`;
- `H2`: the core for families that have such a grain at EACH point of the union.

Proof. `slabs` cuts the space into cubes of side `δ ^ (1 / 2) / 2`, and each cube into slabs normal to the value of `n` at
one point of the cube. The points in cells with a small part of the union are a set of points, so all hypotheses pass to
this set. By `H1` it cannot have a large part of the mass: a dense grain has only 375 cells, so one of them is not small.
The points in the other cells satisfy the hypotheses of `H2`, because a full cell stays in the union.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

open MeasureTheory Metric Module
open OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1 (small_pow near_of_floor floor_near)

/-- One dense grain. Let the tubes through each point `x` be in the plane normal to `n x` up to the angle `δ ^ (1 - κ)`,
let `n` be Lipschitz with constant `δ ^ (-κ)` up to sign, let the multiplicity be almost constant and at least
`δ ^ (-(ε - κ))`, and let each cap of radius `ρ` have at most `(ρ / δ) ^ ε δ ^ (-κ)` of the tubes through a point. If `κ` is
small, then the union of a dense shading fills a part `δ ^ κ₁` of the slab with sides `δ ^ (1 / 2)`, `δ ^ (1 / 2)`, `δ`
that is normal to `n x` at some point `x` of the union. -/
def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let X := E × E
  ∀ ε : ℝ, 0 < ε → ∀ κ₁ : ℝ, 0 < κ₁ → ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
   ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset X) (Y : X → Set E) (n : E → E) (μ : ℝ), V.Nonempty →
   (∀ v ∈ V, ‖v.2‖ = 1) → (∀ v ∈ V, ∀ w ∈ V, ‖v.2 - w.2‖ ≤ 1) →
   (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
   ENNReal.ofReal (δ ^ κ * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
   (∀ x, ‖n x‖ = 1) → (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - κ)) →
   (∀ v ∈ V, ∀ x ∈ Y v, ∀ w ∈ V, ∀ y ∈ Y w,
    ‖n x - n y‖ ≤ δ ^ (-κ) * (‖x - y‖ + δ) ∨ ‖n x + n y‖ ≤ δ ^ (-κ) * (‖x - y‖ + δ)) →
   (∀ (x w : E) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
    ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤ (ρ / δ) ^ ε * δ ^ (-κ)) →
   δ ^ (-(ε - κ)) ≤ μ → (∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧
    ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ) →
   ∃ v ∈ V, ∃ x ∈ Y v, ENNReal.ofReal (δ ^ (2 + κ₁)) ≤
    volume ((⋃ v ∈ V, Y v) ∩ {y | ‖y - x‖ ≤ δ ^ (1 / 2 : ℝ) ∧ |inner ℝ (y - x) (n x)| ≤ δ ^ (1 - κ₁)})

/-- Plany sticky families that are extremal at all scales, have a nearly Lipschitz plane map and are made of local grains
(Wang-Zahl core). All conditions of the target stay, and one is new: for each point `x` of the union, the union fills a
part `δ ^ κ` of the slab with sides `δ ^ (1 / 2)`, `δ ^ (1 / 2)`, `δ` that is normal to `n x` at `x`. Then a smaller
exponent `ε₁` is possible. -/
def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let X := E × E
  let o := ENNReal.ofReal
  let L (r : ℝ) (a b : E) := ‖a - b‖ ≤ r ∨ ‖a + b‖ ≤ r
  let U δ (t : X) := thickening δ (affineSegment ℝ t.1 (t.1 + t.2))
  let C (ζ δ : ℝ) (V : Finset X) := ∃ (u : E) (c : ℕ → X → (Fin 3 → ℤ) × (Fin 3 → ℤ)), ‖u‖ = 1 ∧
 (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10) ∧ v.1 ∈ closedBall 0 3) ∧
 (∀ p (K : Set E), Convex ℝ K → (∀ x ∈ K, -x ∈ K) → o (({t | t ∈ V ∧ ∀ x ∈ U δ t, x - p ∈ K}.ncard : ℝ)
 * δ ^ 2) ≤ o (δ ^ (-ζ)) * volume K) ∧ (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
 (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
 ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)
  let Q : ℝ → (ℝ → Finset X → (X → Set E) → Prop) → Prop := fun ε b =>
 ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
 ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset X) (Y : X → Set E), C ζ δ V → (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ U δ v) →
 o (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
 b δ V Y → o (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ ε' > ε, Q ε' fun _ _ _ => True) →
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < ε ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ Q ε₁ fun δ V Y =>
 (∃ n : E → E, Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - τ)) ∧
 (∀ v ∈ V, ∀ x ∈ Y v, ∀ w ∈ V, ∀ y ∈ Y w, L (δ ^ (-κ) * (‖x - y‖ + δ)) (n x) (n y)) ∧
 ∀ v ∈ V, ∀ x ∈ Y v, o (δ ^ (2 + κ)) ≤ volume ((⋃ v ∈ V, Y v) ∩
 {y | ‖y - x‖ ≤ δ ^ (1 / 2 : ℝ) ∧ |inner ℝ (y - x) (n x)| ≤ δ ^ (1 - κ)})) ∧ (∀ x w (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
 ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤ (ρ / δ) ^ ε * δ ^ (-κ)) ∧
 (∀ x (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 → ∀ W ⊆ V, (∀ a ∈ W, ∀ b ∈ W, a ≠ b → ρ < ‖a - b‖) →
 (∀ w ∈ W, ∃ y ∈ Y w, ‖y - x‖ ≤ ρ) → (W.card : ℝ) ≤ ρ ^ (-ε) * δ ^ (-κ)) ∧
 ∃ μ : ℝ, δ ^ (-(ε - κ)) ≤ μ ∧ ∀ v ∈ V, ∀ x ∈ Y v,
  let m : ℝ := {w | w ∈ V ∧ x ∈ Y w}.ncard; μ ≤ m ∧ m ≤ 2 * μ

/-- The inner product changes little when the normal is changed up to sign. -/
theorem inner_flip (a n m : (EuclideanSpace ℝ (Fin 3))) {t : ℝ} (h : ‖n - m‖ ≤ t ∨ ‖n + m‖ ≤ t) : |inner ℝ a m| ≤ |inner ℝ a n| + ‖a‖ * t := by
  rcases h with h | h
  · have e : (inner ℝ a m : ℝ) = inner ℝ a n - inner ℝ a (n - m) := by rw [inner_sub_right]; ring
    have b := (abs_real_inner_le_norm a (n - m)).trans (mul_le_mul_of_nonneg_left h (norm_nonneg a))
    rw [e]
    exact (abs_sub _ _).trans (by linarith)
  · have e : (inner ℝ a m : ℝ) = inner ℝ a (n + m) - inner ℝ a n := by rw [inner_add_right]; ring
    have b := (abs_real_inner_le_norm a (n + m)).trans (mul_le_mul_of_nonneg_left h (norm_nonneg a))
    rw [e]
    exact (abs_sub _ _).trans (by linarith)

/-- A countable measurable partition into slabs: cubes of side `r / 2`, each cut in the direction of its own normal. -/
theorem slabs {n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} {P : Set (EuclideanSpace ℝ (Fin 3))} {r h L δ : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hL0 : 0 ≤ L) (hL : ∀ x ∈ P, ∀ y ∈ P, ‖n x - n y‖ ≤ L * (‖x - y‖ + δ) ∨ ‖n x + n y‖ ≤ L * (‖x - y‖ + δ)) :
    ∃ g : (EuclideanSpace ℝ (Fin 3)) → (Fin 3 → ℤ) × ℤ, Measurable g ∧
      (∀ x ∈ P, ∀ y ∈ P, g y = g x → ‖y - x‖ ≤ r ∧ |inner ℝ (y - x) (n x)| ≤ h + r * (L * (r + δ))) ∧
      ∀ h' : ℝ, 2 * h' + 2 * r * (L * (2 * r + δ)) ≤ h → ∀ x ∈ P, ∀ A ⊆ P,
        (∀ y ∈ A, ‖y - x‖ ≤ r ∧ |inner ℝ (y - x) (n x)| ≤ h') → ∀ M : ENNReal,
        (∀ k, volume (A ∩ g ⁻¹' {k}) ≤ M) → volume A ≤ 375 * M := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : (EuclideanSpace ℝ (Fin 3)) → Fin 3 → ℤ, q = fun x i => ⌊x i / (r / 2)⌋ := ⟨_, rfl⟩
  have hqm : Measurable q := by
    rw [hq]
    refine measurable_pi_iff.mpr fun i => Int.measurable_floor.comp ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).div_const _
  have hqn : ∀ x y, q x = q y → ‖y - x‖ ≤ r := fun x y e => near_of_floor hr fun i => by
    have := congrFun e i
    rw [hq] at this
    exact this
  have hN : ∀ k : Fin 3 → ℤ, ∃ m : (EuclideanSpace ℝ (Fin 3)), (∃ x ∈ P, q x = k) → ∃ p ∈ P, q p = k ∧ n p = m := by
    intro k
    by_cases hk : ∃ x ∈ P, q x = k
    · obtain ⟨p, hp, e⟩ := hk
      exact ⟨n p, fun _ => ⟨p, hp, e, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose N hN using hN
  have hNm : Measurable fun x => N (q x) := (measurable_of_countable N).comp hqm
  refine ⟨fun x => (q x, ⌊inner ℝ x (N (q x)) / h⌋), hqm.prodMk (Int.measurable_floor.comp
    ((measurable_id.inner hNm).div_const _)), ?_, ?_⟩
  · intro x hx y hy e
    have e1 : q y = q x := congrArg Prod.fst e
    have e2 : ⌊inner ℝ y (N (q y)) / h⌋ = ⌊inner ℝ x (N (q x)) / h⌋ := congrArg Prod.snd e
    have a1 := hqn x y e1.symm
    refine ⟨a1, ?_⟩
    obtain ⟨p, hp, p1, p2⟩ := hN (q x) ⟨x, hx, rfl⟩
    have a2 := Int.abs_sub_lt_one_of_floor_eq_floor e2
    rw [e1, ← sub_div, ← inner_sub_left, abs_div, abs_of_pos hh, div_lt_one hh, ← p2] at a2
    have a3 := hqn x p p1.symm
    have a4 := inner_flip (y - x) (n p) (n x) (t := L * (r + δ)) ((hL p hp x hx).imp
      (fun h => h.trans (by gcongr)) (fun h => h.trans (by gcongr)))
    have a5 : 0 ≤ L * (r + δ) := by
      rcases hL p hp x hx with h | h <;> exact (norm_nonneg _).trans (h.trans (by gcongr))
    have a6 := mul_le_mul_of_nonneg_right a1 a5
    linarith
  · intro h' hh' x hx A hA hAx M hM
    obtain ⟨g, hg⟩ : ∃ g : (EuclideanSpace ℝ (Fin 3)) → (Fin 3 → ℤ) × ℤ, g = fun x => (q x, ⌊inner ℝ x (N (q x)) / h⌋) := ⟨_, rfl⟩
    have key : ∀ k : Fin 3 → ℤ, ∃ J : ℤ, ∀ y ∈ A, q y = k → (g y).2 ∈ Finset.Icc (J - 1) (J + 1) := by
      intro k
      by_cases hk : ∃ y ∈ A, q y = k
      · obtain ⟨z, hz, e⟩ := hk
        refine ⟨(g z).2, fun y hy ey => ?_⟩
        obtain ⟨p, hp, p1, p2⟩ := hN k ⟨z, hA hz, e⟩
        have b1 : ‖p - x‖ ≤ 2 * r := by
          have := hqn z p (e.trans p1.symm)
          have := (hAx z hz).1
          calc ‖p - x‖ = ‖(p - z) + (z - x)‖ := by congr 1; abel
            _ ≤ _ := (norm_add_le _ _).trans (by linarith)
        have b2 : ‖y - z‖ ≤ r := hqn z y (e.trans ey.symm)
        have b3 := inner_flip (y - z) (n x) (n p) (t := L * (2 * r + δ)) ((hL x hx p hp).imp
          (fun h => h.trans (by rw [norm_sub_rev x p]; gcongr)) (fun h => h.trans (by rw [norm_sub_rev x p]; gcongr)))
        have b4 : |inner ℝ (y - z) (n x)| ≤ 2 * h' := by
          have e : (inner ℝ (y - z) (n x) : ℝ) = inner ℝ (y - x) (n x) - inner ℝ (z - x) (n x) := by
            rw [← inner_sub_left]; congr 1; abel
          rw [e]
          have := (hAx y hy).2
          have := (hAx z hz).2
          exact (abs_sub _ _).trans (by linarith)
        have b5 : 0 ≤ L * (2 * r + δ) := by
          rcases hL x hx p hp with h | h <;>
            exact (norm_nonneg _).trans (h.trans (by rw [norm_sub_rev x p]; gcongr))
        have b6 := mul_le_mul_of_nonneg_right b2 b5
        have b7 : 0 ≤ r * (L * (2 * r + δ)) := mul_nonneg hr.le b5
        have b8 : |inner ℝ y (N k) / h - inner ℝ z (N k) / h| ≤ 1 := by
          rw [← sub_div, ← inner_sub_left, abs_div, abs_of_pos hh, div_le_one hh, ← p2]
          linarith
        rw [abs_le] at b8
        rw [hg]
        simp only [ey, e]
        have c1 := Int.floor_le (inner ℝ y (N k) / h)
        have c2 := Int.lt_floor_add_one (inner ℝ y (N k) / h)
        have c3 := Int.floor_le (inner ℝ z (N k) / h)
        have c4 := Int.lt_floor_add_one (inner ℝ z (N k) / h)
        rw [Finset.mem_Icc]
        constructor
        · have : ((⌊inner ℝ z (N k) / h⌋ : ℤ) : ℝ) < ((⌊inner ℝ y (N k) / h⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
          have := Int.cast_lt.mp this
          omega
        · have : ((⌊inner ℝ y (N k) / h⌋ : ℤ) : ℝ) < ((⌊inner ℝ z (N k) / h⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
          have := Int.cast_lt.mp this
          omega
      · exact ⟨0, fun y hy e => absurd ⟨y, hy, e⟩ hk⟩
    choose J hJ using key
    obtain ⟨B, hB, hBc⟩ : ∃ B : Finset (Fin 3 → ℤ), (∀ y ∈ A, q y ∈ B) ∧ B.card = 125 := by
      refine ⟨Fintype.piFinset fun i => Finset.Icc (q x i - 2) (q x i + 2), fun y hy => ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        have := floor_near (x := y) (y := x) hr (by rw [norm_sub_rev]; exact (hAx y hy).1) i
        rw [hq]
        exact this
      · rw [Fintype.card_piFinset, Fin.prod_univ_three]
        simp only [Int.card_Icc]
        have : ∀ a : ℤ, (a + 2 + 1 - (a - 2)).toNat = 5 := fun a => by
          rw [show a + 2 + 1 - (a - 2) = 5 by ring]; rfl
        rw [this, this, this]
        norm_num
    have cov : A ⊆ ⋃ k ∈ B, ⋃ j ∈ Finset.Icc (J k - 1) (J k + 1), A ∩ g ⁻¹' {(k, j)} := by
      intro y hy
      refine Set.mem_iUnion₂.mpr ⟨q y, hB y hy, Set.mem_iUnion₂.mpr ⟨(g y).2, hJ _ y hy rfl, hy, ?_⟩⟩
      rw [hg]
      rfl
    calc volume A ≤ ∑ k ∈ B, volume (⋃ j ∈ Finset.Icc (J k - 1) (J k + 1), A ∩ g ⁻¹' {(k, j)}) :=
          (measure_mono cov).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _k ∈ B, 3 * M := by
          refine Finset.sum_le_sum fun k _ => (measure_biUnion_finset_le _ _).trans ?_
          refine (Finset.sum_le_card_nsmul _ _ M fun j _ => by rw [hg]; exact hM _).trans (le_of_eq ?_)
          rw [Int.card_Icc, show J k + 1 + 1 - (J k - 1) = 3 by ring, nsmul_eq_mul]
          rfl
      _ = 375 * M := by
          rw [Finset.sum_const, hBc, nsmul_eq_mul, ← mul_assoc]
          congr 1
          norm_num

set_option maxHeartbeats 1000000 in
/-- The gain for families with local grains gives the gain for all families with a nearly Lipschitz plane map. -/
theorem core (C : ℝ → ℝ → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop)
    (hC4 : ∀ ζ δ V, C ζ δ V → (∀ v ∈ V, ‖v.2‖ = 1) ∧ ∀ v ∈ V, ∀ w ∈ V, ‖v.2 - w.2‖ ≤ 1)
    (ε ε₁ κ τ : ℝ) (hε : 0 < ε) (hκ : 0 < κ) (hτ : 0 < τ) (hτ1 : τ < 1) (h1 : H1)
    (hext : ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V → (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ((∃ n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - τ)) ∧
         (∀ v ∈ V, ∀ x ∈ Y v, ∀ w ∈ V, ∀ y ∈ Y w,
          ‖n x - n y‖ ≤ δ ^ (-κ) * (‖x - y‖ + δ) ∨ ‖n x + n y‖ ≤ δ ^ (-κ) * (‖x - y‖ + δ)) ∧
         ∀ v ∈ V, ∀ x ∈ Y v, ENNReal.ofReal (δ ^ (2 + κ)) ≤ volume ((⋃ v ∈ V, Y v) ∩
          {y | ‖y - x‖ ≤ δ ^ (1 / 2 : ℝ) ∧ |inner ℝ (y - x) (n x)| ≤ δ ^ (1 - κ)})) ∧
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
      ((∃ n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ (1 - τ')) ∧
         ∀ v ∈ V, ∀ x ∈ Y v, ∀ w ∈ V, ∀ y ∈ Y w,
          ‖n x - n y‖ ≤ δ ^ (-κ') * (‖x - y‖ + δ) ∨ ‖n x + n y‖ ≤ δ ^ (-κ') * (‖x - y‖ + δ)) ∧
       (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤ (ρ / δ) ^ ε * δ ^ (-κ')) ∧
       (∀ (x : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 → ∀ W ⊆ V, (∀ a ∈ W, ∀ b ∈ W, a ≠ b → ρ < ‖a - b‖) →
        (∀ w ∈ W, ∃ y ∈ Y w, ‖y - x‖ ≤ ρ) → (W.card : ℝ) ≤ ρ ^ (-ε) * δ ^ (-κ')) ∧
       ∃ μ : ℝ, δ ^ (-(ε - κ')) ≤ μ ∧ ∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧
        ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ) →
      ENNReal.ofReal (δ ^ ε₁ * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v) := by
  obtain ⟨ζ, hζ, η, hη, d₀, hd₀, G⟩ := hext
  obtain ⟨κ₀, hκ₀, hκ₀1, d₁, hd₁, R⟩ := h1 ε hε (κ / 4) (by linarith)
  obtain ⟨κ', hk'⟩ : ∃ κ' : ℝ, κ' = min κ₀ (κ / 4) := ⟨_, rfl⟩
  have k0 : 0 < κ' := by rw [hk']; exact lt_min hκ₀ (by linarith)
  have k1 : κ' ≤ κ₀ := by rw [hk']; exact min_le_left _ _
  have k2 : κ' ≤ κ / 4 := by rw [hk']; exact min_le_right _ _
  obtain ⟨η', he'⟩ : ∃ η' : ℝ, η' = min η κ₀ / 2 := ⟨_, rfl⟩
  have e0 : 0 < η' := by rw [he']; exact half_pos (lt_min hη hκ₀)
  have e1 : 2 * η' ≤ η := by rw [he']; linarith [min_le_left η κ₀]
  have e2 : 2 * η' ≤ κ₀ := by rw [he']; linarith [min_le_right η κ₀]
  obtain ⟨d₂, hd₂, G₂⟩ := small_pow (c := η') (K := 2) e0 (by norm_num)
  obtain ⟨d₃, hd₃, G₃⟩ := small_pow (c := κ / 4) (K := 400) (by linarith) (by norm_num)
  refine ⟨κ', k0, min τ κ₀, lt_min hτ hκ₀, (min_le_left _ _).trans_lt hτ1, ζ, hζ, η', e0,
    min (min d₀ d₁) (min d₂ (min d₃ 1)), lt_min (lt_min hd₀ hd₁) (lt_min hd₂ (lt_min hd₃ one_pos)), ?_⟩
  rintro δ hδ hlt V Y hC hY hM ⟨⟨n, hn, hn1, hpl, hlip⟩, hcap, hco, μ, hμ, hμY⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨l0, l1⟩, l2, l3, hδ1'⟩ := hlt
  have hδ1 : δ ≤ 1 := hδ1'.le
  have hP : ∀ t : ℝ, 0 < δ ^ t := fun t => Real.rpow_pos_of_pos hδ _
  have hmono : ∀ s t : ℝ, s ≤ t → δ ^ t ≤ δ ^ s := fun s t h => Real.rpow_le_rpow_of_exponent_ge hδ hδ1 h
  rcases V.eq_empty_or_nonempty with rfl | hne
  · simp
  have g2 := G₂ δ hδ l2
  have g3 := G₃ δ hδ l3
  obtain ⟨P, hPd⟩ : ∃ P : Set (EuclideanSpace ℝ (Fin 3)), P = ⋃ v ∈ V, Y v := ⟨_, rfl⟩
  have hPm : ∀ x, x ∈ P ↔ ∃ v ∈ V, x ∈ Y v := fun x => by rw [hPd]; simp
  -- numerical facts
  have hr2 : δ ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) = δ := by
    rw [← Real.rpow_add hδ, add_halves, Real.rpow_one]
  have hrδ : δ ≤ δ ^ (1 / 2 : ℝ) := by
    have := hmono (1 / 2) 1 (by norm_num)
    rwa [Real.rpow_one] at this
  have hq : δ ^ (1 / 2 : ℝ) * δ ^ (-κ') * δ ^ (1 / 2 : ℝ) ≤ δ ^ (1 - κ / 4) := by
    rw [mul_right_comm, hr2]
    calc δ * δ ^ (-κ') = δ ^ (1 : ℝ) * δ ^ (-κ') := by rw [Real.rpow_one]
      _ = δ ^ (1 - κ') := by rw [← Real.rpow_add hδ]; rfl
      _ ≤ _ := hmono _ _ (by linarith)
  have hq1 : δ ^ (1 / 2 : ℝ) * δ ^ (-κ') * δ ≤ δ ^ (1 / 2 : ℝ) * δ ^ (-κ') * δ ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_left hrδ (by positivity)
  have hs1 : 400 * δ ^ (1 - κ / 4) ≤ δ ^ (1 - κ / 2) := by
    have e : δ ^ (1 - κ / 4) = δ ^ (κ / 4) * δ ^ (1 - κ / 2) := by rw [← Real.rpow_add hδ]; congr 1; ring
    have := mul_le_mul_of_nonneg_right g3 (hP (1 - κ / 2)).le
    rw [e]; linarith
  have hs2 : 400 * δ ^ (1 - κ / 2) ≤ δ ^ (1 - κ) := by
    have e : δ ^ (1 - κ / 2) = δ ^ (κ / 2) * δ ^ (1 - κ) := by rw [← Real.rpow_add hδ]; congr 1; ring
    have e' := hmono (κ / 4) (κ / 2) (by linarith)
    have := mul_le_mul_of_nonneg_right g3 (hP (1 - κ)).le
    have := mul_le_mul_of_nonneg_right e' (hP (1 - κ)).le
    rw [e]; linarith
  have p1 := hP (1 - κ / 4)
  have p2 := hP (1 - κ / 2)
  obtain ⟨g, hgm, hg1, hg2⟩ := slabs (n := n) (P := P) (δ := δ) (L := δ ^ (-κ')) (hP (1 / 2)) p2 (hP _).le
    (fun x hx y hy => by
      obtain ⟨v, hv, hx⟩ := (hPm x).mp hx
      obtain ⟨w, hw, hy⟩ := (hPm y).mp hy
      exact hlip v hv x hx w hw y hy)
  obtain ⟨D, hD⟩ : ∃ D : Set (EuclideanSpace ℝ (Fin 3)), D = g ⁻¹' {k | ENNReal.ofReal (δ ^ (2 + κ)) ≤ volume (P ∩ g ⁻¹' {k})} := ⟨_, rfl⟩
  have hDm : MeasurableSet D := by rw [hD]; exact hgm (Set.to_countable _).measurableSet
  have hDx : ∀ x, x ∈ D ↔ ENNReal.ofReal (δ ^ (2 + κ)) ≤ volume (P ∩ g ⁻¹' {g x}) := fun x => by rw [hD]; rfl
  -- all conditions pass to `Y v ∩ A` for a set `A` of points
  have hsub : ∀ A : Set (EuclideanSpace ℝ (Fin 3)), (⋃ v ∈ V, Y v ∩ A) ⊆ ⋃ v ∈ V, Y v := fun A => Set.iUnion₂_mono fun v _ => Set.inter_subset_left
  have hmul : ∀ A : Set (EuclideanSpace ℝ (Fin 3)), ∀ v ∈ V, ∀ x ∈ Y v ∩ A, {w | w ∈ V ∧ x ∈ Y w ∩ A} = {w | w ∈ V ∧ x ∈ Y w} := by
    intro A v _ x hx
    ext w
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hx.2⟩⟩
  have hcapA : ∀ A : Set (EuclideanSpace ℝ (Fin 3)), ∀ s : ℝ, κ' ≤ s → ∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
      ({v | v ∈ V ∧ x ∈ Y v ∩ A ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤ (ρ / δ) ^ ε * δ ^ (-s) := by
    intro A s hs x w ρ hρ hρ1
    have c0 : ({v | v ∈ V ∧ x ∈ Y v ∩ A ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard (fun z hz => ⟨hz.1, hz.2.1.1, hz.2.2⟩)
        (V.finite_toSet.subset fun z hz => hz.1))
    exact (c0.trans (hcap x w ρ hρ hρ1)).trans (mul_le_mul_of_nonneg_left (hmono _ _ (by linarith))
      (Real.rpow_nonneg (div_nonneg (hδ.le.trans hρ) hδ.le) _))
  have hlipA : ∀ A : Set (EuclideanSpace ℝ (Fin 3)), ∀ s : ℝ, κ' ≤ s → ∀ v ∈ V, ∀ x ∈ Y v ∩ A, ∀ w ∈ V, ∀ y ∈ Y w ∩ A,
      ‖n x - n y‖ ≤ δ ^ (-s) * (‖x - y‖ + δ) ∨ ‖n x + n y‖ ≤ δ ^ (-s) * (‖x - y‖ + δ) := by
    intro A s hs v hv x hx w hw y hy
    have : δ ^ (-κ') * (‖x - y‖ + δ) ≤ δ ^ (-s) * (‖x - y‖ + δ) :=
      mul_le_mul_of_nonneg_right (hmono _ _ (by linarith)) (by positivity)
    exact (hlip v hv x hx.1 w hw y hy.1).imp (fun h => h.trans this) fun h => h.trans this
  by_cases H : ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v ∩ D)
  · refine le_trans ?_ (measure_mono (hsub D))
    refine G δ hδ l0 V (fun v => Y v ∩ D) hC (fun v hv => ⟨(hY v hv).1.inter hDm, Set.inter_subset_left.trans (hY v hv).2⟩) H
      ⟨⟨n, hn, hn1, fun v hv x hx => (hpl v hv x hx.1).trans (hmono _ _ (by linarith [min_le_left τ κ₀])),
        hlipA D κ (by linarith), fun v hv x hx => ?_⟩, hcapA D κ (by linarith), ?_, μ,
        (hmono _ _ (by linarith)).trans hμ, fun v hv x hx => ?_⟩
    · have hxP : x ∈ P := (hPm x).mpr ⟨v, hv, hx.1⟩
      refine ((hDx x).mp hx.2).trans (measure_mono ?_)
      rintro y ⟨hy, hyx⟩
      have hyx : g y = g x := hyx
      obtain ⟨w, hw, hyw⟩ := (hPm y).mp hy
      obtain ⟨a1, a2⟩ := hg1 x hxP y hy hyx
      refine ⟨Set.mem_iUnion₂.mpr ⟨w, hw, hyw, (hDx y).mpr ?_⟩, a1, a2.trans ?_⟩
      · rw [hyx]; exact (hDx x).mp hx.2
      · linarith
    · intro x ρ hρ hρ1 W hW hW1 hW2
      exact (hco x ρ hρ hρ1 W hW hW1 fun w hw => by obtain ⟨y, hy, e⟩ := hW2 w hw; exact ⟨y, hy.1, e⟩).trans
        (mul_le_mul_of_nonneg_left (hmono _ _ (by linarith)) (Real.rpow_nonneg (hδ.le.trans hρ) _))
    · rw [hmul D v hv x hx]
      exact hμY v hv x hx.1
  · exfalso
    have hN0 : 0 ≤ (V.card : ℝ) * δ ^ 2 := by positivity
    have H2 : ENNReal.ofReal (δ ^ κ₀ * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v ∩ Dᶜ) := by
      by_contra H2
      have a1 := ENNReal.add_lt_add (not_le.mp H) (not_le.mp H2)
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun v _ => show volume (Y v ∩ D) + volume (Y v ∩ Dᶜ) = volume (Y v) by
          rw [← Set.sdiff_eq]; exact measure_inter_add_sdiff (Y v) hDm,
        ← ENNReal.ofReal_add (by positivity) (by positivity)] at a1
      refine absurd (hM.trans_lt a1) (not_lt.mpr (ENNReal.ofReal_le_ofReal ?_))
      have b1 := hmono _ _ e1
      have b2 := hmono _ _ e2
      have b3 : δ ^ (2 * η') = δ ^ η' * δ ^ η' := by rw [← Real.rpow_add hδ]; congr 1; ring
      have b4 := mul_le_mul_of_nonneg_right g2 (hP η').le
      have b5 : δ ^ η + δ ^ κ₀ ≤ δ ^ η' := by linarith
      have b6 := mul_le_mul_of_nonneg_right b5 hN0
      linarith
    obtain ⟨v, hv, x, hx, hvol⟩ := R δ hδ l1 V (fun v => Y v ∩ Dᶜ) n μ hne (hC4 _ _ _ hC).1 (hC4 _ _ _ hC).2
      (fun v hv => ⟨(hY v hv).1.inter hDm.compl, Set.inter_subset_left.trans (hY v hv).2⟩) H2 hn1
      (fun v hv x hx => (hpl v hv x hx.1).trans (hmono _ _ (by linarith [min_le_right τ κ₀])))
      (hlipA Dᶜ κ₀ k1) (hcapA Dᶜ κ₀ k1) ((hmono _ _ (by linarith)).trans hμ)
      (fun v hv x hx => by rw [hmul Dᶜ v hv x hx]; exact hμY v hv x hx.1)
    have hxP : x ∈ P := (hPm x).mpr ⟨v, hv, hx.1⟩
    have b := hvol.trans (hg2 (δ ^ (1 - κ / 4)) (by linarith) x hxP _ (fun y hy => by
        rw [hPd]; exact hsub Dᶜ hy.1) (fun y hy => hy.2) (ENNReal.ofReal (δ ^ (2 + κ))) (fun k => ?_))
    · rw [show (375 : ENNReal) = ENNReal.ofReal 375 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at b
      have e : δ ^ (2 + κ) = δ ^ (3 * κ / 4) * δ ^ (2 + κ / 4) := by rw [← Real.rpow_add hδ]; congr 1; ring
      have e' := hmono (κ / 4) (3 * κ / 4) (by linarith)
      have p := hP (2 + κ / 4)
      have c1 := mul_le_mul_of_nonneg_right g3 p.le
      have c2 := mul_le_mul_of_nonneg_right e' p.le
      rw [e] at b
      linarith
    · rcases Set.eq_empty_or_nonempty (((⋃ v ∈ V, Y v ∩ Dᶜ) ∩ {y | ‖y - x‖ ≤ δ ^ (1 / 2 : ℝ) ∧
        |inner ℝ (y - x) (n x)| ≤ δ ^ (1 - κ / 4)}) ∩ g ⁻¹' {k}) with h | ⟨y, hy, hyk⟩
      · rw [h, measure_empty]; exact zero_le
      · have hyk : g y = k := hyk
        obtain ⟨w, _, hw⟩ := Set.mem_iUnion₂.mp hy.1
        have hw2 : ¬ y ∈ D := hw.2
        have := not_le.mp fun h => hw2 ((hDx y).mpr h)
        rw [hyk] at this
        refine le_trans (measure_mono ?_) this.le
        rintro z ⟨⟨hz, _⟩, hz2⟩
        refine ⟨?_, hz2⟩
        rw [hPd]; exact hsub Dᶜ hz

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
      rintro ζ δ V ⟨u, c, hu, hV, _⟩
      refine ⟨fun v hv => (hV v hv).1, fun v hv w hw => ?_⟩
      have a1 := mem_closedBall_iff_norm.mp (hV v hv).2.1
      have a2 := mem_closedBall_iff_norm.mp (hV w hw).2.1
      calc ‖v.2 - w.2‖ = ‖(v.2 - u) - (w.2 - u)‖ := by congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith)) ε ε₁ κ τ hε hκ hτ hτ1 h1 G
  exact ⟨ε₁, a1, a2, κ', hκ', τ', hτ', hτ1', ζ, hζ, η, hη, d, hd, fun δ hδ hl V Y e1 e2 e3 hb => R δ hδ hl V Y e1 e2 e3 hb⟩

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
