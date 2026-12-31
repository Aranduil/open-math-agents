import OMAReductions.R_Erdos99_erdos_99_R2_H2_R1
import Mathlib

-- Credit: @Qwert-ly
-- Credit: @sanchan

/-!
# Reduction `Erdos99.erdos_99.R2.H2.R1.H3.R1`

The residual planar cut and second-variation count statements imply step
`Erdos99.erdos_99.R2.H2.R1.H3`.
-/

namespace OMA.R_Erdos99_erdos_99_R2_H2_R1_H3_R1

open EuclideanGeometry Metric Filter
open scoped InnerProductSpace Topology
open OMA.R_Erdos99_erdos_99_R2 (no_separated_improvement exists_dist_eq_diam
  unit_segments_disjoint)

/- The two residual questions concern a finite plane framework alone. Neither
uses minimization, auxiliary free points, or comparisons of contact counts. -/

/-- A planar cut problem. Each unit component meets the diameter boundary.
If there are several components, find a unit-closed block whose incident
diameters all point strictly into a common half-plane, viewed from the block.
The direction translates the block and shortens every such diameter. -/
def H1 : Prop :=
  ∀ X : Finset ℝ²,
    let D := diam (X : Set ℝ²)
    let closed := fun C : Finset ℝ² =>
      ∀ p ∈ C, ∀ q ∈ X, dist p q = 1 → q ∈ C
    1 < D → ¬ Collinear ℝ (X : Set ℝ²) →
    (∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q) →
    (∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, ∀ s ∈ X, dist p q = 1 → dist r s = 1 →
      p ≠ r → p ≠ s → q ≠ r → q ≠ s → Disjoint (segment ℝ p q) (segment ℝ r s)) →
    (∀ C : Finset ℝ², C ⊆ X → C.Nonempty → closed C →
      ∃ p ∈ C, ∃ q ∈ X, dist p q = D) →
    ¬ (SimpleGraph.fromRel (fun x y : X => dist (x : ℝ²) y = 1)).Connected →
    ∃ C : Finset ℝ², C ⊆ X ∧ C.Nonempty ∧ closed C ∧
      ∃ ν : ℝ², ∀ p ∈ C, ∀ q ∈ X, dist p q = D →
        q ∉ C ∧ inner ℝ (p - q) ν < 0

/-- The count problem in the form of a second variation. In a deficient
connected framework, find velocities and quadratic corrections opening
at least one active edge. On an unchanged edge both differences vanish.
The coefficient of the quadratic correction uses the convention t² w. -/
def H2 : Prop :=
  ∀ X : Finset ℝ²,
    let D := diam (X : Set ℝ²)
    let m := (((X ×ˢ X).filter (fun z => dist z.1 z.2 = 1)).image
      (fun z => s(z.1, z.2))).card
    let d := (((X ×ˢ X).filter (fun z => z.1 ≠ z.2 ∧ dist z.1 z.2 = D)).image
      (fun z => s(z.1, z.2))).card
    1 < D → ¬ Collinear ℝ (X : Set ℝ²) →
    (∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q) →
    (¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, dist a b = 1 ∧ dist b c = 1 ∧ dist a c = 1) →
    (∀ x ∈ X, x ∉ Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²)) →
      ∀ ν : ℝ², ν ≠ 0 → ∃ y ∈ X, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν) →
    (SimpleGraph.fromRel (fun x y : X => dist (x : ℝ²) y = 1)).Connected →
    m + d + 2 < 2 * X.card →
    ∃ v w : ℝ² → ℝ²,
      (∀ p ∈ X, ∀ q ∈ X, dist p q = 1 ∨ dist p q = D →
        let b := v p - v q
        let c := w p - w q
        let σ : ℝ := if dist p q = 1 then 1 else -1
        (b = 0 ∧ c = 0) ∨ 0 < σ * inner ℝ (p - q) b ∨
          (inner ℝ (p - q) b = 0 ∧ 0 < σ * (2 * inner ℝ (p - q) c + ‖b‖ ^ 2))) ∧
      ∃ p ∈ X, ∃ q ∈ X, (dist p q = 1 ∨ dist p q = D) ∧
        (v p ≠ v q ∨ w p ≠ w q)

section Helpers
noncomputable section

private abbrev width (A : Finset ℝ²) := diam (A : Set ℝ²)

private def pairs (A : Finset ℝ²) (f : ℝ² → ℝ²) (r : ℝ) :=
  (A ×ˢ A).filter fun z => dist (f z.1) (f z.2) = r

private def clean (A : Finset ℝ²) : Prop :=
  ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1

private def best (n : ℕ) (A : Finset ℝ²) : Prop :=
  A.card = n ∧ Erdos99.HasMinDist1 A ∧
    IsMinOn width {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A ∧ clean A

private def optimal (A : Finset ℝ²) : Prop :=
  best A.card A ∧ ∀ B : Finset ℝ², best A.card B →
    (pairs A id 1).card ≤ (pairs B id 1).card ∧
    ((pairs B id 1).card = (pairs A id 1).card →
      (pairs A id (width A)).card ≤ (pairs B id (width B)).card)

private def corePts (A : Finset ℝ²) : Finset ℝ² :=
  A.filter fun p => ∃ q ∈ A, dist p q = 1

private def fan (X : Finset ℝ²) : Prop :=
  ∀ x ∈ X, x ∉ Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²)) →
    ∀ ν : ℝ², ν ≠ 0 → ∃ y ∈ X, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν

variable {A X : Finset ℝ²} {p q : ℝ²}

private lemma bound (hp : p ∈ A) (hq : q ∈ A) : dist p q ≤ width A :=
  dist_le_diam_of_mem A.finite_toSet.isBounded hp hq

private lemma of_core (hp : p ∈ corePts A) : p ∈ A :=
  (Finset.mem_filter.mp hp).1

private lemma of_unit (hp : p ∈ A) (hq : q ∈ A) (h : dist p q = 1) :
    p ∈ corePts A :=
  Finset.mem_filter.mpr ⟨hp, q, hq, h⟩

private lemma unit_ne (h : dist p q = 1) : p ≠ q := by
  rintro rfl
  simp at h

private lemma wide (ha : optimal A) (hn : 3 ≤ A.card) : 1 < width A := by
  by_contra! h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hn
  have all : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → dist a b = 1 := fun a ha' b hb hab =>
    le_antisymm ((bound ha' hb).trans h) (ha.1.2.1.1 a ha' b hb hab)
  exact ha.1.2.2.2 ⟨x, hx, y, hy, z, hz, all x hx y hy hxy,
    all y hy z hz hyz, all x hx z hz hxz⟩

/- Rigidity of both active levels. Moving points is allowed to lose all
contacts a priori. In that case divide by the new shortest distance before
invoking diameter minimality. -/

private lemma retains_unit (ha : optimal A) (hd : 1 < width A) (f : ℝ² → ℝ²)
    (lo : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist (f x) (f y))
    (hi : ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) ≤ width A) :
    ∃ x ∈ A, ∃ y ∈ A, dist (f x) (f y) = 1 := by
  obtain ⟨p, hp, q, hq, hpq⟩ := ha.1.2.1.2
  let E := (A ×ˢ A).filter fun z => z.1 ≠ z.2
  have he : E.Nonempty :=
    ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, unit_ne hpq⟩⟩
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image E (fun a => dist (f a.1) (f a.2)) he
  obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hz
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hm
  let r := dist (f z.1) (f z.2)
  have hr : 1 ≤ r := lo _ hx _ hy hn
  rcases hr.eq_or_lt with h | h
  · exact ⟨_, hx, _, hy, h.symm⟩
  have hr0 : 0 < r := zero_lt_one.trans h
  let g := fun x => r⁻¹ • f x
  have hg (x y : ℝ²) : dist (g x) (g y) = r⁻¹ * dist (f x) (f y) := by
    dsimp only [g]
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
  exfalso
  apply no_separated_improvement ha.1.2.1 ha.1.2.2.1 g
  · intro x hxa y hya hne
    rw [hg, le_inv_mul_iff₀ hr0, mul_one]
    exact hmin (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxa, hya⟩, hne⟩)
  · intro x hxa y hya
    rw [hg, inv_mul_lt_iff₀ hr0]
    exact lt_of_le_of_lt (hi x hxa y hya) (lt_mul_of_one_lt_left (zero_lt_one.trans hd) h)

private def safe (D : ℝ) (f : ℝ² → ℝ²) (x y : ℝ²) : Prop :=
  (x ≠ y → 1 ≤ dist (f x) (f y)) ∧ dist (f x) (f y) ≤ D ∧
  (dist (f x) (f y) = 1 → dist x y = 1) ∧
  (dist (f x) (f y) = D → dist x y = D)

private lemma pair_count (A : Finset ℝ²) (f : ℝ² → ℝ²) (r : ℝ) :
    (pairs (A.image f) id r).card ≤ (pairs A f r).card := by
  have he : pairs (A.image f) id r = (pairs A f r).image (Prod.map f f) := by
    unfold pairs
    rw [← Finset.prodMap_image_product, Finset.filter_image]
    rfl
  rw [he]
  exact Finset.card_image_le

private lemma keep_level {f : ℝ² → ℝ²} {r : ℝ}
    (back : ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) = r → dist x y = r)
    (hc : (pairs A id r).card ≤ (pairs (A.image f) id r).card) :
    pairs A f r = pairs A id r := by
  apply Finset.eq_of_subset_of_card_le _ (hc.trans (pair_count A f r))
  intro z hz
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp hz
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hm
  exact Finset.mem_filter.mpr ⟨hm, back _ hx _ hy he⟩

private lemma preserve (ha : optimal A) (hd : 1 < width A) (f : ℝ² → ℝ²)
    (hs : ∀ x ∈ A, ∀ y ∈ A, safe (width A) f x y) :
    ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 ∨ dist x y = width A →
      dist (f x) (f y) = dist x y := by
  let B := A.image f
  have hinj : Set.InjOn f (A : Set ℝ²) := by
    intro x hx y hy h
    by_contra hne
    have hle := (hs x hx y hy).1 hne
    rw [h, dist_self] at hle
    exact (zero_lt_one : (0 : ℝ) < 1).not_ge hle
  have hcard : B.card = A.card := Finset.card_image_of_injOn hinj
  have hb : Erdos99.HasMinDist1 B := by
    constructor
    · intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      exact (hs x hx y hy).1 (fun h => huv (congrArg f h))
    · obtain ⟨x, hx, y, hy, he⟩ := retains_unit ha hd f
        (fun x hx y hy => (hs x hx y hy).1) (fun x hx y hy => (hs x hx y hy).2.1)
      exact ⟨_, Finset.mem_image_of_mem f hx, _, Finset.mem_image_of_mem f hy, he⟩
  have hD : width B = width A := by
    refine le_antisymm (diam_le_of_forall_dist_le diam_nonneg ?_)
      (isMinOn_iff.mp ha.1.2.2.1 B ⟨hcard, hb⟩)
    intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    exact (hs x hx y hy).2.1
  have hbest : best A.card B := by
    refine ⟨hcard, hb, isMinOn_iff.mpr ?_, ?_⟩
    · intro C hc
      rw [hD]
      exact isMinOn_iff.mp ha.1.2.2.1 C hc
    · rintro ⟨u, hu, v, hv, w, hw, huv, hvw, huw⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact ha.1.2.2.2 ⟨x, hx, y, hy, z, hz, (hs x hx y hy).2.2.1 huv,
        (hs y hy z hz).2.2.1 hvw, (hs x hx z hz).2.2.1 huw⟩
  obtain ⟨hu, hdiam⟩ := ha.2 B hbest
  have eu := keep_level (A := A) (f := f) (r := 1)
    (fun x hx y hy => (hs x hx y hy).2.2.1) hu
  have heq : (pairs B id 1).card = (pairs A id 1).card :=
    le_antisymm ((pair_count A f 1).trans_eq (congrArg Finset.card eu)) hu
  specialize hdiam heq
  rw [hD] at hdiam
  have ed := keep_level (A := A) (f := f) (r := width A)
    (fun x hx y hy => (hs x hx y hy).2.2.2) hdiam
  intro x hx y hy h
  have hm : (x, y) ∈ pairs A id (dist x y) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  have e : pairs A f (dist x y) = pairs A id (dist x y) := by
    rcases h with h | h
    · rwa [h]
    · rwa [h]
  rw [← e] at hm
  exact (Finset.mem_filter.mp hm).2

/- Exact second variation. The signed change of squared length factors
as t times a continuous expression. If its constant term vanishes, factor
out one more t. This retains the positive squared velocity term even at
diameters, where a perpendicular first derivative alone would fail. -/

private def allowed (σ : ℝ) (e b c : ℝ²) : Prop :=
  (b = 0 ∧ c = 0) ∨ 0 < σ * inner ℝ e b ∨
    (inner ℝ e b = 0 ∧ 0 < σ * (2 * inner ℝ e c + ‖b‖ ^ 2))

private def signAt (x y : ℝ²) : ℝ := if dist x y = 1 then 1 else -1

private def motion (v w : ℝ² → ℝ²) (t : ℝ) (x : ℝ²) :=
  x + t • (v x + t • w x)

private lemma positive_near {g : ℝ → ℝ} (hg : Continuous g) (h : 0 < g 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t :=
  ((hg.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
    (Ioi_mem_nhds h)

private lemma variation {σ : ℝ} {e b c : ℝ²} (h : allowed σ e b c) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (b = 0 ∧ c = 0) ∨ 0 < σ * (‖e + t • (b + t • c)‖ ^ 2 - ‖e‖ ^ 2) := by
  let g : ℝ → ℝ := fun t => σ * (2 * inner ℝ e c + ‖b + t • c‖ ^ 2)
  have gc : Continuous g := by unfold g; fun_prop
  have factor (t : ℝ) :
      σ * (‖e + t • (b + t • c)‖ ^ 2 - ‖e‖ ^ 2) =
        t * (2 * (σ * inner ℝ e b) + t * g t) := by
    unfold g
    rw [norm_add_sq_real, real_inner_smul_right, inner_add_right,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rcases h with h | h | ⟨hz, h⟩
  · exact Eventually.of_forall fun _ => Or.inl h
  · have hp := positive_near (g := fun t => 2 * (σ * inner ℝ e b) + t * g t)
      (by fun_prop) (by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) h)
    filter_upwards [self_mem_nhdsWithin, hp] with t ht hpos
    right
    rw [factor]
    exact mul_pos ht hpos
  · have hp := positive_near gc (by simpa [g] using h)
    filter_upwards [self_mem_nhdsWithin, hp] with t ht hpos
    right
    rw [factor, hz, mul_zero, mul_zero, zero_add]
    exact mul_pos ht (mul_pos ht hpos)

private lemma active_move {v w : ℝ² → ℝ²} {σ : ℝ}
    (h : allowed σ (p - q) (v p - v q) (w p - w q)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (v p = v q ∧ w p = w q ∧ dist (motion v w t p) (motion v w t q) = dist p q) ∨
      0 < σ * (dist (motion v w t p) (motion v w t q) ^ 2 - dist p q ^ 2) := by
  filter_upwards [variation h] with t ht
  have he : motion v w t p - motion v w t q =
      (p - q) + t • ((v p - v q) + t • (w p - w q)) := by
    unfold motion
    simp only [smul_sub, smul_add]
    abel
  rw [dist_eq_norm, dist_eq_norm, he]
  rcases ht with ⟨hb, hc⟩ | hpos
  · exact Or.inl ⟨sub_eq_zero.mp hb, sub_eq_zero.mp hc, by simp [hb, hc]⟩
  · exact Or.inr hpos

private def admissible (A : Finset ℝ²) (v w : ℝ² → ℝ²) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 ∨ dist x y = width A →
    allowed (signAt x y) (x - y) (v x - v y) (w x - w y)

private lemma pair_motion (ha : optimal A) (hd : 1 < width A)
    {v w : ℝ² → ℝ²} (hv : admissible A v w) (hp : p ∈ A) (hq : q ∈ A) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), safe (width A) (motion v w t) p q ∧
      ((dist p q = 1 ∨ dist p q = width A) →
        dist (motion v w t p) (motion v w t q) = dist p q → v p = v q ∧ w p = w q) := by
  let d := fun t => dist (motion v w t p) (motion v w t q)
  have hc : Continuous d := by unfold d motion; fun_prop
  have lim : Tendsto d (𝓝[>] (0 : ℝ)) (𝓝 (dist p q)) := by
    have h := (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [d, motion] using h
  by_cases he : p = q
  · subst q
    have hd0 : 0 < width A := zero_lt_one.trans hd
    exact Eventually.of_forall fun t => by simp [safe, hd0.le, hd0.ne]
  rcases (show 1 ≤ dist p q from ha.1.2.1.1 p hp q hq he).eq_or_lt with hu | hu
  · have htop : dist p q < width A := hu.symm.trans_lt hd
    have h := hv p hp q hq (Or.inl hu.symm)
    rw [signAt, if_pos hu.symm] at h
    filter_upwards [active_move h, lim.eventually (Iio_mem_nhds htop)] with t ht ht'
    have hupp : d t < width A := ht'
    rcases ht with ⟨h₁, h₂, h₃⟩ | hpos
    · exact ⟨⟨fun _ => (h₃.trans hu.symm).ge, hupp.le, fun _ => hu.symm,
        fun h' => (hupp.ne h').elim⟩, fun _ _ => ⟨h₁, h₂⟩⟩
    · rw [one_mul] at hpos
      have hlt : dist p q < d t :=
        (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (sub_pos.mp hpos)
      exact ⟨⟨fun _ => hu.le.trans hlt.le, hupp.le, fun _ => hu.symm,
        fun h' => (hupp.ne h').elim⟩, fun _ h' => (hlt.ne' h').elim⟩
  rcases (bound hp hq).eq_or_lt with heq | hlt
  · have h := hv p hp q hq (Or.inr heq)
    rw [signAt, if_neg hu.ne'] at h
    filter_upwards [active_move h, lim.eventually (Ioi_mem_nhds hu)] with t ht ht'
    have hlo : 1 < d t := ht'
    rcases ht with ⟨h₁, h₂, h₃⟩ | hpos
    · exact ⟨⟨fun _ => hlo.le, (h₃.trans heq).le, fun h' => (hlo.ne' h').elim,
        fun _ => heq⟩, fun _ _ => ⟨h₁, h₂⟩⟩
    · rw [neg_one_mul, neg_pos, sub_neg] at hpos
      have hlt : d t < dist p q := (sq_lt_sq₀ dist_nonneg dist_nonneg).mp hpos
      exact ⟨⟨fun _ => hlo.le, hlt.le.trans heq.le, fun h' => (hlo.ne' h').elim,
        fun _ => heq⟩, fun _ h' => (hlt.ne h').elim⟩
  · filter_upwards [lim.eventually (Ioo_mem_nhds hu hlt)] with t ht
    have hmid : 1 < d t ∧ d t < width A := ht
    refine ⟨⟨fun _ => hmid.1.le, hmid.2.le, fun h => (hmid.1.ne' h).elim,
      fun h => (hmid.2.ne h).elim⟩, ?_⟩
    rintro (h | h)
    · exact (hu.ne' h).elim
    · exact (hlt.ne h).elim

private lemma locked (ha : optimal A) (hd : 1 < width A)
    {v w : ℝ² → ℝ²} (hv : admissible A v w) :
    ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 ∨ dist x y = width A →
      v x = v y ∧ w x = w y := by
  have all : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ A, ∀ y ∈ A,
      safe (width A) (motion v w t) x y ∧
      ((dist x y = 1 ∨ dist x y = width A) →
        dist (motion v w t x) (motion v w t y) = dist x y → v x = v y ∧ w x = w y) :=
    (Finset.eventually_all A).mpr fun _ hx =>
      (Finset.eventually_all A).mpr fun _ hy => pair_motion ha hd hv hx hy
  obtain ⟨t, ht⟩ := all.exists
  have hh := preserve ha hd (motion v w t) (fun x hx y hy => (ht x hx y hy).1)
  exact fun x hx y hy h => (ht x hx y hy).2 h (hh x hx y hy h)

/-- A straight velocity may be tangent on units. Tangency on a diameter
requires equality of the endpoint velocities for this argument. -/
private lemma straight (ha : optimal A) (hd : 1 < width A) (v : ℝ² → ℝ²)
    (hu : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 ≤ inner ℝ (x - y) (v x - v y))
    (hb : ∀ x ∈ A, ∀ y ∈ A, dist x y = width A →
      v x = v y ∨ inner ℝ (x - y) (v x - v y) < 0) :
    ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 ∨ dist x y = width A → v x = v y := by
  have h : admissible A v (fun _ => 0) := by
    intro x hx y hy he
    rw [sub_self]
    by_cases hxy : v x = v y
    · exact Or.inl ⟨sub_eq_zero.mpr hxy, rfl⟩
    rcases he with he | he
    · rw [signAt, if_pos he]
      rcases (hu x hx y hy he).eq_or_lt with hz | hp
      · refine Or.inr (Or.inr ⟨hz.symm, ?_⟩)
        rw [inner_zero_right, mul_zero, zero_add, one_mul]
        exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) 2
      · exact Or.inr (Or.inl (by rwa [one_mul]))
    · have hn : dist x y ≠ 1 := (hd.trans_eq he.symm).ne'
      rw [signAt, if_neg hn]
      exact Or.inr (Or.inl (by rw [neg_one_mul, neg_pos]; exact (hb x hx y hy he).resolve_left hxy))
  exact fun x hx y hy he => (locked ha hd h x hx y hy he).1

private lemma swap_work (x y a b : ℝ²) :
    inner ℝ (x - y) (a - b) = inner ℝ (y - x) (b - a) := by
  rw [show x - y = -(y - x) by abel, show a - b = -(b - a) by abel, inner_neg_neg]

private lemma single_move (ha : optimal A) (hd : 1 < width A) (hp : p ∈ A)
    (u : ℝ²) (hu : u ≠ 0)
    (lo : ∀ y ∈ A, dist p y = 1 → 0 ≤ inner ℝ (p - y) u)
    (hi : ∀ y ∈ A, dist p y = width A → inner ℝ (p - y) u < 0) :
    ∀ y ∈ A, ¬ (dist p y = 1 ∨ dist p y = width A) := by
  let v : ℝ² → ℝ² := fun x => if x = p then u else 0
  have low : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 ≤ inner ℝ (x - y) (v x - v y) := by
    intro x hx y hy he
    by_cases h : x = p
    · subst x
      simpa [v, (unit_ne he).symm] using lo y hy he
    by_cases k : y = p
    · subst y
      rw [swap_work]
      simpa [v, h] using lo x hx ((dist_comm _ _).trans he)
    simp [v, h, k]
  have high : ∀ x ∈ A, ∀ y ∈ A, dist x y = width A →
      v x = v y ∨ inner ℝ (x - y) (v x - v y) < 0 := by
    intro x hx y hy he
    have hne : x ≠ y := dist_pos.mp ((zero_lt_one.trans hd).trans_eq he.symm)
    by_cases h : x = p
    · subst x
      right
      simpa [v, hne.symm] using hi y hy he
    by_cases k : y = p
    · subst y
      right
      rw [swap_work]
      simpa [v, h] using hi x hx ((dist_comm _ _).trans he)
    exact Or.inl (by simp [v, h, k])
  intro y hy he
  have hne : y ≠ p := by
    rintro rfl
    simp [show (0 : ℝ) ≠ width A from (zero_lt_one.trans hd).ne] at he
  have h := straight ha hd v low high p hp y hy he
  exact hu (by simpa [v, hne] using h)


/- Geometry of the skeleton. -/

private lemma ends_in_core (ha : optimal A) (hd : 1 < width A)
    (hp : p ∈ A) (hq : q ∈ A) (he : dist p q = width A) : p ∈ corePts A := by
  by_contra hf
  have hne : p ≠ q := dist_pos.mp ((zero_lt_one.trans hd).trans_eq he.symm)
  have hu : q - p ≠ 0 := sub_ne_zero.mpr hne.symm
  have lo : ∀ y ∈ A, dist p y = 1 → 0 ≤ inner ℝ (p - y) (q - p) :=
    fun _ hy h => (hf (of_unit hp hy h)).elim
  have hi : ∀ y ∈ A, dist p y = width A → inner ℝ (p - y) (q - p) < 0 := by
    intro y hy h
    have hle : dist q y ≤ dist p y := (bound hq hy).trans_eq h.symm
    have hs := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hle
    rw [dist_eq_norm, dist_eq_norm, show q - y = (p - y) + (q - p) by abel,
      norm_add_sq_real] at hs
    linarith [pow_pos (norm_pos_iff.mpr hu) 2]
  exact single_move ha hd hp _ hu lo hi q hq (Or.inr he)

private lemma core_width (ha : optimal A) (hd : 1 < width A) :
    width (corePts A) = width A := by
  obtain ⟨a, ha', _⟩ := ha.1.2.1.2
  obtain ⟨x, hx, y, hy, he⟩ := exists_dist_eq_diam A ⟨a, ha'⟩
  have h₁ := ends_in_core ha hd hx hy he
  have h₂ := ends_in_core ha hd hy hx ((dist_comm _ _).trans he)
  exact le_antisymm (diam_mono (fun _ h => of_core h) A.finite_toSet.isBounded)
    (he.symm.trans_le (bound h₁ h₂))

private lemma extreme_end (hd : 1 < width X) (hp : p ∈ X) (hq : q ∈ X)
    (he : dist p q = width X) :
    p ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²)) := by
  have hsub : convexHull ℝ (X : Set ℝ²) ⊆ closedBall q (width X) :=
    convexHull_min (fun _ hx => Metric.mem_closedBall.mpr (bound hx hq)) (convex_closedBall _ _)
  apply inter_extremePoints_subset_extremePoints_of_subset hsub
  exact ⟨subset_convexHull ℝ _ hp,
    StrictConvexSpace.sphere_subset_extremePoints_closedBall q
      (zero_lt_one.trans hd).ne' (Metric.mem_sphere.mpr he)⟩

private lemma core_fan (ha : optimal A) (hd : 1 < width A) : fan (corePts A) := by
  intro x hx hn ν hν
  by_contra hf
  have lo : ∀ y ∈ A, dist x y = 1 → 0 ≤ inner ℝ (x - y) ν := by
    intro y hy he
    have hys := of_unit hy (of_core hx) ((dist_comm _ _).trans he)
    have h : inner ℝ (y - x) ν ≤ 0 := le_of_not_gt fun h => hf ⟨y, hys, he, h⟩
    rw [show x - y = -(y - x) by abel, inner_neg_left]
    exact neg_nonneg.mpr h
  have hi : ∀ y ∈ A, dist x y = width A → inner ℝ (x - y) ν < 0 := by
    intro y hy he
    have hys := ends_in_core ha hd hy (of_core hx) ((dist_comm _ _).trans he)
    have hw := core_width ha hd
    exact (hn (extreme_end (hd.trans_eq hw.symm) hx hys (he.trans hw.symm))).elim
  obtain ⟨y, hy, he⟩ := (Finset.mem_filter.mp hx).2
  exact single_move ha hd (of_core hx) ν hν lo hi y hy (Or.inl he)

private lemma fan_on_line (hf : fan X) (hc : Collinear ℝ (X : Set ℝ²))
    (hp : p ∈ X) (hq : q ∈ X) (hne : p ≠ q) :
    p ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²)) := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show p ∈ (X : Set ℝ²) from hp)).mp hc
  have h0 : v ≠ 0 := by
    obtain ⟨r, hr⟩ := hv q hq
    intro h
    exact hne (by simpa [h] using hr.symm)
  let o : Orientation ℝ ℝ² (Fin 2) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  let _ : Fact (Module.finrank ℝ ℝ² = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hj : o.rightAngleRotation v ≠ 0 := by
    intro h
    exact h0 (o.rightAngleRotation.injective (h.trans (map_zero o.rightAngleRotation).symm))
  by_contra hn
  obtain ⟨y, hy, _, hpos⟩ := hf p hp hn _ hj
  obtain ⟨r, hr⟩ := hv y hy
  change y = r • v + p at hr
  rw [hr, add_sub_cancel_right, real_inner_smul_left, real_inner_comm,
    o.inner_rightAngleRotation_self, mul_zero] at hpos
  exact lt_irrefl _ hpos

private lemma off_line (ha : optimal A) (hd : 1 < width A) (hf : fan (corePts A)) :
    ¬ Collinear ℝ (corePts A : Set ℝ²) := by
  intro hc
  obtain ⟨a, ha', _⟩ := ha.1.2.1.2
  obtain ⟨x, hx, z, hz, he⟩ := exists_dist_eq_diam A ⟨a, ha'⟩
  have hxs := ends_in_core ha hd hx hz he
  have hzs := ends_in_core ha hd hz hx ((dist_comm _ _).trans he)
  obtain ⟨y, hy, hu⟩ := (Finset.mem_filter.mp hxs).2
  have hys := of_unit hy hx ((dist_comm _ _).trans hu)
  have hxy := unit_ne hu
  have hzy : z ≠ y := by
    intro h
    subst z
    exact hd.ne (hu.symm.trans he)
  have htr : Collinear ℝ ({x, y, z} : Set ℝ²) := by
    apply hc.subset
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hxs, hys, hzs⟩
  have hbt : Wbtw ℝ x y z := by
    rcases htr.wbtw_or_wbtw_or_wbtw with h | h | h
    · exact h
    · have h' := h.dist_add_dist
      rw [dist_comm z x, dist_comm y x] at h'
      linarith [dist_nonneg (x := y) (y := z)]
    · have h' := h.dist_add_dist
      rw [dist_comm z x] at h'
      linarith [bound hz hy]
  have hop := mem_openSegment_of_ne_left_right hxy hzy hbt.mem_segment
  have hex := fan_on_line hf hc hys hxs hxy.symm
  exact hxy ((mem_extremePoints_iff_left.mp hex).2 x (subset_convexHull ℝ _ hxs)
    z (subset_convexHull ℝ _ hzs) hop)


/- Each unit-closed block meets the diameter boundary. Dilation of a
block missing that boundary would increase its internal unit lengths.
A block cut off by H1 instead moves by pure translation. -/

private def block (X C : Finset ℝ²) : Prop :=
  ∀ x ∈ C, ∀ y ∈ X, dist x y = 1 → y ∈ C

private lemma block_move (ha : optimal A) (hd : 1 < width A)
    {C : Finset ℝ²} (hc : block (corePts A) C) (f : ℝ² → ℝ²)
    (lo : ∀ x y : ℝ², 0 ≤ inner ℝ (x - y) (f x - f y))
    (hi : ∀ x ∈ C, ∀ y ∈ corePts A, dist x y = width (corePts A) →
      y ∉ C ∧ inner ℝ (x - y) (f x) < 0) :
    ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 ∨ dist x y = width A →
      (if x ∈ C then f x else 0) = (if y ∈ C then f y else 0) := by
  apply straight ha hd (fun x => if x ∈ C then f x else 0)
  · intro x hx y hy he
    have he' := (dist_comm y x).trans he
    have iffC : x ∈ C ↔ y ∈ C :=
      ⟨fun h => hc x h y (of_unit hy hx he') he,
       fun h => hc y h x (of_unit hx hy he) he'⟩
    by_cases h : x ∈ C
    · simpa only [if_pos h, if_pos (iffC.mp h)] using lo x y
    · simp [h, mt iffC.mpr h]
  · intro x hx y hy he
    have he' := (dist_comm y x).trans he
    have hw := core_width ha hd
    by_cases h : x ∈ C
    · obtain ⟨hn, hlt⟩ := hi x h y (ends_in_core ha hd hy hx he') (he.trans hw.symm)
      right
      simpa [h, hn] using hlt
    by_cases k : y ∈ C
    · obtain ⟨_, hlt⟩ := hi y k x (ends_in_core ha hd hx hy he) (he'.trans hw.symm)
      right
      rw [swap_work]
      simpa [h, k] using hlt
    exact Or.inl (by simp [h, k])

private lemma touches (ha : optimal A) (hd : 1 < width A)
    (C : Finset ℝ²) (hs : C ⊆ corePts A) (hne : C.Nonempty) (hc : block (corePts A) C) :
    ∃ x ∈ C, ∃ y ∈ corePts A, dist x y = width (corePts A) := by
  by_contra hn
  have h := block_move ha hd hc id
    (fun x y => by simp only [id_eq, real_inner_self_eq_norm_sq]; exact sq_nonneg _)
    (fun x hx y hy he => (hn ⟨x, hx, y, hy, he⟩).elim)
  obtain ⟨x, hx⟩ := hne
  have hxa := of_core (hs hx)
  obtain ⟨y, hy, he⟩ := (Finset.mem_filter.mp (hs hx)).2
  have hyc := hc x hx y (of_unit hy hxa ((dist_comm _ _).trans he)) he
  exact unit_ne he (by simpa [hx, hyc] using h x hxa y hy (Or.inl he))

private lemma connected_core (cut : H1) (ha : optimal A) (hd : 1 < width A)
    (hn : ¬ Collinear ℝ (corePts A : Set ℝ²)) :
    (SimpleGraph.fromRel (fun x y : corePts A => dist (x : ℝ²) y = 1)).Connected := by
  have hs : corePts A ⊆ A := Finset.filter_subset _ _
  have sep := OMA.R_Erdos99_erdos_99_R2_H2_R1.separated_of_subset hs ha.1.2.1
  have tri := OMA.R_Erdos99_erdos_99_R2_H2_R1.no_unit_triangle_of_subset hs ha.1.2.2.2
  have hw := core_width ha hd
  by_contra hg
  obtain ⟨C, hC, hne, hc, ν, hν⟩ := cut (corePts A) (hd.trans_eq hw.symm) hn sep
    (fun _ hp _ hq _ hr _ hs' => unit_segments_disjoint (corePts A) sep tri hp hq hr hs')
    (touches ha hd) hg
  obtain ⟨x, hx, y, hy, he⟩ := touches ha hd C hC hne hc
  obtain ⟨hyc, hneg⟩ := hν x hx y hy he
  have h := block_move ha hd hc (fun _ => ν) (by intro a b; simp) hν
    x (of_core (hC hx)) y (of_core hy) (Or.inr (he.trans hw))
  have hz : ν = 0 := by simpa [hx, hyc] using h
  rw [hz, inner_zero_right] at hneg
  exact lt_irrefl _ hneg

/- Active constraints on A are all supported on its skeleton. Thus the
fields supplied on the plane by H2 require no conditions at free points. -/

private lemma lift_motion (ha : optimal A) (hd : 1 < width A) {v w : ℝ² → ℝ²}
    (hv : admissible (corePts A) v w) : admissible A v w := by
  intro x hx y hy he
  rcases he with h | h
  · exact hv x (of_unit hx hy h) y (of_unit hy hx ((dist_comm _ _).trans h)) (Or.inl h)
  · exact hv x (ends_in_core ha hd hx hy h) y
      (ends_in_core ha hd hy hx ((dist_comm _ _).trans h))
      (Or.inr (h.trans (core_width ha hd).symm))

private lemma enough_edges (count : H2) (ha : optimal A) (hd : 1 < width A)
    (hn : ¬ Collinear ℝ (corePts A : Set ℝ²)) (hf : fan (corePts A))
    (hg : (SimpleGraph.fromRel (fun x y : corePts A => dist (x : ℝ²) y = 1)).Connected) :
    let S := corePts A
    2 * S.card ≤
      (((S ×ˢ S).filter (fun z => dist z.1 z.2 = 1)).image (fun z => s(z.1, z.2))).card +
      (((S ×ˢ S).filter (fun z => z.1 ≠ z.2 ∧ dist z.1 z.2 = width S)).image
        (fun z => s(z.1, z.2))).card + 2 := by
  have hs : corePts A ⊆ A := Finset.filter_subset _ _
  have sep := OMA.R_Erdos99_erdos_99_R2_H2_R1.separated_of_subset hs ha.1.2.1
  have tri := OMA.R_Erdos99_erdos_99_R2_H2_R1.no_unit_triangle_of_subset hs ha.1.2.2.2
  have hw := core_width ha hd
  apply le_of_not_gt
  intro hlt
  obtain ⟨v, w, hv, x, hx, y, hy, he, hne⟩ :=
    count (corePts A) (hd.trans_eq hw.symm) hn sep tri hf hg hlt
  have hv' : admissible (corePts A) v w := hv
  have h := locked ha hd (lift_motion ha hd hv') x (of_core hx) y (of_core hy)
    (he.imp_right fun e => e.trans hw)
  exact hne.elim (fun h' => h' h.1) (fun h' => h' h.2)

end
end Helpers

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R2_H2_R1.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos99_erdos_99_R2_H2_R1.H3
  intro n hn A
  dsimp only
  intro h
  have hc : A.card = n := h.1.1
  subst n
  have ha : optimal A := h
  have hd := wide ha hn
  have hf := core_fan ha hd
  have hl := off_line ha hd hf
  have hg := connected_core h1 ha hd hl
  exact ⟨hl, hf, hg, enough_edges h2 ha hd hl hf hg⟩

end OMA.R_Erdos99_erdos_99_R2_H2_R1_H3_R1
