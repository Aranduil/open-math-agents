import OMAReductions.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1

/-!
# Separation of the partial matching tests on a finite poset

Use one coordinate for each partial matching along the order. The vector
associated to a pair of prices is its matching score minus the required
score. A distribution over matchings yields a candidate transport after
scaling by the cardinality of the poset. If no transport works, every
distribution has negative average against at least one price pair.

Separating the convex hull of these vectors from the open negative
orthant would produce a distribution violating that fact. Thus a finite
convex combination is strictly negative in every coordinate. Linearity
turns this combination into a single pair of antitone prices. A common
floor approximation followed by rescaling makes both prices integral.
-/

namespace Price

theorem alternative {A : Type} [Fintype A] {T : Type} (g : T → A → ℝ)
    (h : ∀ w ∈ stdSimplex ℝ A, ∃ t, (∑ a, w a * g t a) < 0) [Nonempty A] :
    ∃ n : ℕ, ∃ t : Fin n → T, ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧
      ∀ a, (∑ i, c i * g (t i) a) < 0 := by
  classical
  let N : Set (A → ℝ) := {x | ∀ a, x a < 0}
  have hN : Convex ℝ N := by
    intro x hx y hy r s hr hs hrs a
    exact convex_Iio (𝕜 := ℝ) (0 : ℝ) (hx a) (hy a) hr hs hrs
  have ho : IsOpen N := by
    have e : N = ⋂ a : A, {x : A → ℝ | x a < 0} := by
      ext x
      simp [N]
    rw [e]
    exact isOpen_iInter_of_finite fun a => isOpen_lt (continuous_apply a) continuous_const
  have hit : ¬ Disjoint N (convexHull ℝ (Set.range g)) := by
    intro hd
    obtain ⟨f, u, left, right⟩ :=
      geometric_hahn_banach_open hN ho (convex_convexHull _ _) hd
    let w : A → ℝ := fun a => f (Pi.single a 1)
    have expand (x : A → ℝ) : f x = ∑ a, w a * x a := by
      have e : x = ∑ a, x a • (Pi.single a (1 : ℝ) : A → ℝ) := by
        ext a
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [e, map_sum]
      simp [w, mul_comm]
    have hw (a : A) : 0 ≤ w a := by
      by_contra! ha
      let r := (u - f (-1)) / w a
      have hr : r < 0 := div_neg_of_pos_of_neg
        (sub_pos.mpr (left (-1) (by intro i; simp))) ha
      have hn : (-1 : A → ℝ) + r • Pi.single a (1 : ℝ) ∈ N := by
        intro i
        by_cases hi : i = a
        · subst i
          simp
          linarith
        · simp [hi]
      have bad := left _ hn
      rw [map_add, map_smul, smul_eq_mul] at bad
      change f (-1) + r * w a < u at bad
      have e : r * w a = u - f (-1) := div_mul_cancel₀ _ ha.ne
      linarith
    have bound (t : T) : u ≤ f (g t) :=
      right _ (subset_convexHull ℝ _ (Set.mem_range_self t))
    have total : 0 < ∑ a, w a := by
      by_contra! he
      have hz := he.antisymm (Finset.sum_nonneg (fun a _ => hw a))
      have wz (a : A) : w a = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hw b)).mp hz a (Finset.mem_univ _)
      obtain ⟨t, _⟩ := h _ (single_mem_stdSimplex ℝ (Classical.arbitrary A))
      have bad := (left (-1) (by intro i; simp)).trans_le (bound t)
      simp [expand, wz] at bad
    obtain ⟨t, ht⟩ := h (fun a => w a / ∑ b, w b)
      ⟨fun a => div_nonneg (hw a) total.le, by
        rw [← Finset.sum_div, div_self total.ne']⟩
    simp_rw [div_mul_eq_mul_div] at ht
    rw [← Finset.sum_div, ← expand] at ht
    have bad := (left (fun _ => f (g t) / ∑ a, w a) (fun _ => ht)).trans_le (bound t)
    rw [expand (fun _ => _), ← Finset.sum_mul, mul_div_cancel₀ _ total.ne'] at bad
    exact lt_irrefl _ bad
  obtain ⟨x, hx, hg⟩ := Set.not_disjoint_iff.mp hit
  obtain ⟨ι, hι, w, z, hw, _, hz, e⟩ := mem_convexHull_iff_exists_fintype.mp hg
  choose t ht using hz
  let E := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, t ∘ E, w ∘ E, fun i => hw _, fun a => ?_⟩
  have hxa := hx a
  rw [← e, Finset.sum_apply] at hxa
  simpa [Function.comp_def, ht, E] using
    (Equiv.sum_comp E (fun i => w i * g (t i) a)).trans_lt
      (show ∑ i, w i * g (t i) a < 0 by simpa [ht] using hxa)

end Price

namespace Price
open Finset Filter Topology

/-- One grid works for both labels because strict feasibility is open. -/
theorem roundPrices {X : Type} [Fintype X] (U : Set ((X → ℝ) × (X → ℝ)))
    (hu : IsOpen U) (scale : ∀ p ∈ U, ∀ r : ℝ, 0 < r → r • p ∈ U)
    [PartialOrder X] (d v : X → ℝ) (hd : Antitone d) (hv : Antitone v)
    (hd0 : ∀ x, 0 ≤ d x) (hv0 : ∀ x, 0 ≤ v x) (hp : (d, v) ∈ U) :
    ∃ d v : X → ℕ, Antitone d ∧ Antitone v ∧
      ((fun x => (d x : ℝ)), (fun x => (v x : ℝ))) ∈ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hu (d, v) hp
  let grid (f : X → ℝ) (x : X) := ⌊f x / δ⌋₊
  let lift (f : X → ℝ) (x : X) := (grid f x : ℝ)
  have anti (f : X → ℝ) (hf : Antitone f) : Antitone (grid f) := by
    intro x y hxy
    exact Nat.floor_mono (div_le_div_of_nonneg_right (hf hxy) hδ.le)
  have approx (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) : dist (δ • lift f) f < δ := by
    refine (dist_pi_lt_iff hδ).mpr fun x => ?_
    have lo : lift f x * δ ≤ f x :=
      (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (hf x) hδ.le))
    have hi : f x < (lift f x + 1) * δ :=
      (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (f x / δ))
    rw [Real.dist_eq, Pi.smul_apply, smul_eq_mul, abs_lt]
    constructor <;> linarith
  have hin : δ • (lift d, lift v) ∈ U := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (approx d hd0) (approx v hv0)
  refine ⟨grid d, grid v, anti d hd, anti v hv, ?_⟩
  have h := scale _ hin δ⁻¹ (inv_pos.mpr hδ)
  rw [inv_smul_smul₀ hδ.ne'] at h
  exact h

end Price

open Finset Filter Topology

namespace Price
noncomputable section

variable {X : Type} [Fintype X] [PartialOrder X]

def Matches (X : Type) [PartialOrder X] :=
  { P : X → X → Bool //
    (∀ i j, P i j = true → i ≤ j) ∧
    (∀ i j k, P i j = true → P i k = true → j = k) ∧
    (∀ i j k, P i k = true → P j k = true → i = j) }

instance : Fintype (Matches X) := by
  classical
  unfold Matches
  infer_instance

instance : Nonempty (Matches X) :=
  ⟨⟨fun _ _ => false, by simp⟩⟩

/-- Each occupied slot contributes one unit after taking the row or column mean. -/
def entry (P : Matches X) (i j : X) : ℝ :=
  if P.val i j then Fintype.card X else 0

def blend (w : Matches X → ℝ) (i j : X) : ℝ :=
  ∑ P, w P * entry P i j

/-- The required double sum in factored form. -/
def fee (f z : X → ℝ) : ℝ :=
  (∑ i, f i) * (∑ i, z i) - Fintype.card X * ∑ i, f i * z i

def pay (W h : X → X → ℝ) (f : X → ℝ) : ℝ :=
  ∑ i, ∑ j, W i j * ((f i - f j) * h i j)

def gap (b m : X → ℝ) (p : (X → ℝ) × (X → ℝ)) (P : Matches X) : ℝ :=
  pay (entry P) (fun _ j => m j) p.1 - pay (entry P) (fun i _ => b i) p.2 -
    (fee p.1 (m - b) + fee p.2 b)

omit [PartialOrder X] in
lemma fee_eq (f z : X → ℝ) :
    fee f z = ∑ i, ∑ j, f i * (z j - z i) := by
  simp only [fee, mul_sub, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    ← sum_mul]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma pay_blend (w : Matches X → ℝ) (h : X → X → ℝ) (f : X → ℝ) :
    (∑ P, w P * pay (entry P) h f) = pay (blend w) h f := by
  simp only [pay, blend, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma gap_blend (b m : X → ℝ) (p : (X → ℝ) × (X → ℝ))
    {w : Matches X → ℝ} (hw : w ∈ stdSimplex ℝ (Matches X)) :
    (∑ P, w P * gap b m p P) =
      pay (blend w) (fun _ j => m j) p.1 - pay (blend w) (fun i _ => b i) p.2 -
        (fee p.1 (m - b) + fee p.2 b) := by
  simp only [gap, mul_sub, sum_sub_distrib, pay_blend, ← sum_mul, hw.2, one_mul]

omit [PartialOrder X] in
lemma one_slot (u : X → Bool) (hu : ∀ i j, u i = true → u j = true → i = j) :
    (∑ i, if u i then (Fintype.card X : ℝ) else 0) ≤ Fintype.card X := by
  classical
  by_cases h : ∃ i, u i = true
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      simp [show u j ≠ true from fun he => hj (hu j i he hi)]
    · simp
  push Not at h
  simp [h]

omit [PartialOrder X] in
lemma budget {A : Type} [Fintype A] {w : A → ℝ} (hw : w ∈ stdSimplex ℝ A)
    (a : A → X → ℝ) (ha : ∀ p, (∑ i, a p i) ≤ Fintype.card X) :
    (∑ i, ∑ p, w p * a p i) ≤ Fintype.card X := by
  rw [sum_comm]
  simp only [← mul_sum]
  refine le_trans (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (ha p) (hw.1 p)) ?_
  rw [← sum_mul, hw.2, one_mul]

omit [PartialOrder X] in
lemma fee_add_const (f z : X → ℝ) (r : ℝ) :
    fee (fun i => f i + r) z = fee f z := by
  simp only [fee, add_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  ring

omit [PartialOrder X] in
lemma pay_add_const (W h : X → X → ℝ) (f : X → ℝ) (r : ℝ) :
    pay W h (fun i => f i + r) = pay W h f := by
  simp only [pay, add_sub_add_right_eq_sub]

-- Adding a constant to a test preserves its score and makes it possible
-- to test all antitone functions with nonnegative prices.
lemma gap_zero_left (b m f : X → ℝ) {w : Matches X → ℝ} (hw : w ∈ stdSimplex ℝ (Matches X))
    (r : ℝ) : (∑ P, w P * gap b m (0, fun i => f i + r) P) =
      -pay (blend w) (fun i _ => b i) f - fee f b := by
  rw [gap_blend b m _ hw]
  simp only [pay_add_const, fee_add_const]
  simp [pay, fee]

lemma gap_zero_right (b m f : X → ℝ) {w : Matches X → ℝ} (hw : w ∈ stdSimplex ℝ (Matches X))
    (r : ℝ) : (∑ P, w P * gap b m (fun i => f i + r, 0) P) =
      pay (blend w) (fun _ j => m j) f - fee f (m - b) := by
  rw [gap_blend b m _ hw]
  simp only [pay_add_const, fee_add_const]
  simp [pay, fee]

def Tests (X : Type) [PartialOrder X] :=
  {p : (X → ℝ) × (X → ℝ) // Antitone p.1 ∧ Antitone p.2 ∧
    (∀ i, 0 ≤ p.1 i) ∧ (∀ i, 0 ≤ p.2 i)}

omit [PartialOrder X] in
lemma pay_scale (W h : X → X → ℝ) (f : X → ℝ) (r : ℝ) :
    pay W h (r • f) = r * pay W h f := by
  simp only [pay, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

omit [PartialOrder X] in
lemma fee_scale (f z : X → ℝ) (r : ℝ) :
    fee (r • f) z = r * fee f z := by
  simp only [fee_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

def linearGap (b m : X → ℝ) (P : Matches X) : ((X → ℝ) × (X → ℝ)) →ₗ[ℝ] ℝ where
  toFun p := gap b m p P
  map_add' p q := by
    simp only [gap, pay, fee, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      add_sub_add_comm, add_mul, mul_add, sum_add_distrib]
    ring
  map_smul' r p := by
    simp only [gap, Prod.smul_fst, Prod.smul_snd, pay_scale, fee_scale,
      RingHom.id_apply, smul_eq_mul]
    ring

/-- Aggregate the finitely many tests in the strict convex certificate. -/
lemma combine {n : ℕ} (t : Fin n → Tests X) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (b m : X → ℝ)
    (h : ∀ P, (∑ i, c i * gap b m (t i).val P) < 0) :
    ∃ d v : X → ℝ, Antitone d ∧ Antitone v ∧ (∀ x, 0 ≤ d x) ∧ (∀ x, 0 ≤ v x) ∧
      ∀ P, gap b m (d,v) P < 0 := by
  let p := ∑ i, c i • (t i).val
  have e (x : X) : p.1 x = ∑ i, c i * (t i).val.1 x ∧
      p.2 x = ∑ i, c i * (t i).val.2 x := by
    simp [p, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
  refine ⟨p.1,p.2,?_,?_,?_,?_,?_⟩
  · intro x y hxy
    rw [(e x).1, (e y).1]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((t i).property.1 hxy) (hc i)
  · intro x y hxy
    rw [(e x).2, (e y).2]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((t i).property.2.1 hxy) (hc i)
  · intro x
    rw [(e x).1]
    exact sum_nonneg fun i _ => mul_nonneg (hc i) ((t i).property.2.2.1 x)
  · intro x
    rw [(e x).2]
    exact sum_nonneg fun i _ => mul_nonneg (hc i) ((t i).property.2.2.2 x)
  · intro P
    change linearGap b m P p < 0
    unfold p
    simp only [map_sum, map_smul, smul_eq_mul]
    exact h P

lemma priced (b m : X → ℝ) (p : (X → ℝ) × (X → ℝ)) (P : Matches X)
    (h : gap b m p P < 0) :
    (Fintype.card X : ℝ) * (∑ i, ∑ j, if P.val i j then
      (p.1 i - p.1 j) * m j - (p.2 i - p.2 j) * b i else 0) <
    ∑ i, ∑ j, (p.1 i * ((m - b) j - (m - b) i) + p.2 i * (b j - b i)) := by
  apply sub_neg.mp
  convert h using 1
  unfold gap
  rw [fee_eq, fee_eq]
  simp only [pay, sum_add_distrib, mul_sum]
  congr 1
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold entry
  split <;> ring

lemma strict {X : Type} [Fintype X] [PartialOrder X] (b m : X → ℝ)
    (h : ∀ w ∈ stdSimplex ℝ (Matches X), ∃ t : Tests X, (∑ P, w P * gap b m t.val P) < 0) :
    ∃ d v : X → ℕ, Antitone d ∧ Antitone v ∧
      ∀ P, gap b m ((fun i => (d i : ℝ)), (fun i => (v i : ℝ))) P < 0 := by
  obtain ⟨n,t,c,hc,hneg⟩ := alternative (fun t : Tests X => gap b m t.val) h
  obtain ⟨d,v,hd,hv,hd0,hv0,hgood⟩ := combine t c hc b m hneg
  let U : Set ((X → ℝ) × (X → ℝ)) := {p | ∀ P, linearGap b m P p < 0}
  have ho : IsOpen U := by
    have e : U = ⋂ P, {p | linearGap b m P p < 0} := by
      ext p
      simp [U]
    rw [e]
    exact isOpen_iInter_of_finite fun P =>
      isOpen_lt (linearGap b m P).continuous_of_finiteDimensional continuous_const
  have hs : ∀ p ∈ U, ∀ r : ℝ, 0 < r → r • p ∈ U := by
    intro p hp r hr P
    rw [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hr (hp P)
  exact roundPrices U ho hs d v hd hv hd0 hv0 hgood

end
end Price

open Price

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro X _ _ _ E b m _ _ _ _ infeasible k
  have N : (0 : ℝ) < Fintype.card X := by positivity
  -- Test the blended matrix once in each price component.
  have fails : ∀ w ∈ stdSimplex ℝ (Matches X),
      ∃ t : Tests X, (∑ P, w P * gap b m t.val P) < 0 := by
    intro w hw
    by_contra! valid
    apply infeasible
    refine ⟨blend w, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      apply sum_nonneg
      intro P _
      apply mul_nonneg (hw.1 P)
      unfold entry
      split <;> positivity
    · intro i j hij
      apply sum_eq_zero
      intro P _
      simp [entry, show P.val i j ≠ true from fun he => hij (P.property.1 i j he)]
    · intro i
      apply (div_le_one N).mpr
      exact budget hw (fun P => entry P i) fun P => one_slot (P.val i) (P.property.2.1 i)
    · intro j
      apply (div_le_one N).mpr
      exact budget hw (fun P i => entry P i j) fun P =>
        one_slot (fun i => P.val i j) (fun i k => P.property.2.2 i k j)
    · intro f hf
      obtain ⟨x, _, hx⟩ := exists_min_image univ f univ_nonempty
      let t : Tests X := ⟨(fun i => f i + -f x, 0), fun _ _ e => add_le_add_left (hf e) _,
        fun _ _ _ => le_rfl, fun i => by simpa only [← sub_eq_add_neg, sub_nonneg] using hx i (mem_univ i), fun _ => le_rfl⟩
      have a := valid t
      change 0 ≤ ∑ P, w P * gap b m (fun i => f i + -f x, 0) P at a
      rw [gap_zero_right b m f hw] at a
      simp only [pay, fee, Pi.sub_apply, mul_sub, sum_sub_distrib] at a
      dsimp only [E]
      simp only [← sum_div]
      field_simp
      simp only [mul_assoc]
      linarith only [a]
    · intro f hf
      obtain ⟨x, _, hx⟩ := exists_min_image univ f univ_nonempty
      let t : Tests X := ⟨(0, fun i => f i + -f x), fun _ _ _ => le_rfl,
        fun _ _ e => add_le_add_left (hf e) _, fun _ => le_rfl,
        fun i => by simpa only [← sub_eq_add_neg, sub_nonneg] using hx i (mem_univ i)⟩
      have a := valid t
      change 0 ≤ ∑ P, w P * gap b m (0, fun i => f i + -f x) P at a
      rw [gap_zero_left b m f hw] at a
      dsimp only [pay, fee] at a
      dsimp only [E]
      simp only [← sum_div]
      field_simp
      simp only [mul_assoc]
      linarith only [a]
  obtain ⟨d,v,hd,hv,h⟩ := Price.strict b m fails
  refine ⟨d,v,hd,hv,?_⟩
  intro P hp hr hc
  exact priced b m ((fun i => (d i : ℝ)), (fun i => (v i : ℝ))) ⟨P,hp,hr,hc⟩ (h ⟨P,hp,hr,hc⟩)
