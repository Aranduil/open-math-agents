import OMAStatements.S_neural_code_closed_dimension_exceeds_neurons
import Mathlib

-- Credit: @Qwert-ly

namespace BinaryPetal

open Set Filter Topology
open OMA.S_neural_code_closed_dimension_exceeds_neurons
noncomputable section

section Geometry
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A B : Set E} {x y z : E}

private def step (x y : E) (t : ℝ) := x + t • (y - x)

@[simp] private lemma step_zero (x y : E) : step x y 0 = x := by simp [step]
@[simp] private lemma step_one (x y : E) : step x y 1 = y := by simp [step]

private lemma step_mem (h : Convex ℝ A) (hx : x ∈ A) (hy : y ∈ A)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : step x y t ∈ A := by
  rw [show step x y t = (1 - t) • x + t • y by unfold step; module]
  exact h hx hy (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)

-- All targets one can move towards by a positive fraction.
private def reach (A : Set E) (x : E) : Set E :=
  {y | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ step x y t ∈ A}

private lemma reach_self (A : Set E) (x : E) : A ⊆ reach A x := by
  intro y hy
  exact ⟨1, one_pos, le_rfl, by simpa using hy⟩

private lemma reach_mono (h : A ⊆ B) (x : E) : reach A x ⊆ reach B x := by
  rintro y ⟨t, ht, ht', hmem⟩
  exact ⟨t, ht, ht', h hmem⟩

private lemma reach_inter (h : Convex ℝ B) (hx : x ∈ B) (hy : y ∈ B)
    (hr : y ∈ reach A x) : y ∈ reach (A ∩ B) x := by
  obtain ⟨t, ht, ht', hmem⟩ := hr
  exact ⟨t, ht, ht', hmem, step_mem h hx hy ht.le ht'⟩

private lemma shorter (h : Convex ℝ A) (hx : x ∈ A) {u t : ℝ}
    (hu : 0 < u) (hy : step x y u ∈ A) (ht : 0 ≤ t) (htu : t ≤ u) :
    step x y t ∈ A := by
  have H := step_mem h hx hy (div_nonneg ht hu.le) ((div_le_one hu).mpr htu)
  simpa only [step, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hu.ne'] using H

private lemma reach_convex (h : Convex ℝ A) (hx : x ∈ A) : Convex ℝ (reach A x) := by
  rintro y ⟨u, hu, hu', hy⟩ z ⟨v, hv, hv', hz⟩ a b ha hb hab
  have ht := lt_min hu hv
  refine ⟨min u v, ht, (min_le_left _ _).trans hu', ?_⟩
  have H := h (shorter h hx hu hy ht.le (min_le_left u v))
    (shorter h hx hv hz ht.le (min_le_right u v)) ha hb hab
  rw [show step x (a • y + b • z) (min u v) =
      a • step x y (min u v) + b • step x z (min u v) by
        rw [show a = 1 - b by linarith]; unfold step; module]
  exact H

-- Propagation along a segment, strictly before its far endpoint.
private lemma propagate (h : Convex ℝ A) (hx : x ∈ A) (hz : z ∈ A)
    (hy : y ∈ reach A x) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    y ∈ reach A (step x z t) := by
  obtain ⟨u, hu, hu', hyu⟩ := hy
  let w := step x z t
  have hw : w ∈ A := step_mem h hx hz ht ht'.le
  -- Average a step parallel to xy with a step back to x.
  let v := (1 - t) * u
  have hv : 0 < v := mul_pos (sub_pos.mpr ht') hu
  have hv' : v ≤ 1 := (mul_le_of_le_one_left hu.le (by linarith : 1 - t ≤ 1)).trans hu'
  refine ⟨v / 2, half_pos hv, by linarith, ?_⟩
  have mid := h.midpoint_mem (step_mem h hyu hz ht ht'.le) (step_mem h hw hx hv.le hv')
  convert mid using 1
  simp only [midpoint_eq_smul_add, invOf_eq_inv]
  unfold w v step
  module

-- If every point before the endpoint permits a further step, the endpoint belongs.
private lemma advance (h : IsClosed A) (hx : x ∈ A)
    (go : ∀ t : ℝ, 0 ≤ t → t < 1 → step x y t ∈ A → y ∈ reach A (step x y t)) :
    y ∈ A := by
  let S := Icc (0 : ℝ) 1 ∩ (step x y ⁻¹' A)
  have cont : Continuous (step x y) := by unfold step; fun_prop
  have hc : IsCompact S := isCompact_Icc.inter_right (h.preimage cont)
  obtain ⟨t, ⟨⟨ht, ht'⟩, hb⟩, hmax⟩ := hc.exists_isMaxOn
    (show S.Nonempty from ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hx⟩) continuous_id.continuousOn
  rcases ht'.eq_or_lt with h1 | h1
  · subst t
    exact (step_one x y) ▸ (show step x y 1 ∈ A from hb)
  obtain ⟨u, hu, hu', huA⟩ := go t ht h1 hb
  have hlt : t < t + u * (1-t) := lt_add_of_pos_right _ (mul_pos hu (sub_pos.mpr h1))
  exact (hlt.not_ge (hmax (a := t + u * (1-t)) (by
    refine ⟨⟨ht.trans hlt.le, by nlinarith⟩, ?_⟩
    change step x y (t + u * (1-t)) ∈ A
    rwa [show step x y (t + u * (1-t)) = step (step x y t) y u by unfold step; module]))).elim

private lemma short_outside (h : Convex ℝ A) (hx : x ∈ A)
    (hy : y ∈ A) (hc : IsClosed B) (hout : x ∉ B) : y ∈ reach (A ∩ Bᶜ) x := by
  have cont : Continuous (step x y) := by unfold step; fun_prop
  have near : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), step x y t ∈ Bᶜ :=
    mem_nhdsWithin_of_mem_nhds ((hc.isOpen_compl.preimage cont).mem_nhds (by simpa using hout))
  obtain ⟨t, hb, ht, ht'⟩ := (near.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ⟨t, ht, ht'.le, step_mem h hx hy ht.le ht'.le, hb⟩

-- A Radon point can be obtained even after any one point is omitted.
private lemma radon_target {I : Type} {p : I → E} (dep : ¬ AffineIndependent ℝ p)
    (hB : Convex ℝ B) (hp : ∀ i, p i ∈ B) :
    ∃ q ∈ B, ∀ i : I, ∀ S : Set E, Convex ℝ S → (∀ j, i ≠ j → p j ∈ S) → q ∈ S := by
  obtain ⟨J, q, hq, hq'⟩ := Convex.radon_partition dep
  refine ⟨q, convexHull_min ?_ hB hq, ?_⟩
  · rintro _ ⟨j, _, rfl⟩
    exact hp j
  intro i S hS h
  by_cases hi : i ∈ J
  · refine convexHull_min ?_ hS hq'
    rintro _ ⟨j, hj, rfl⟩
    exact h j (fun e => hj (e ▸ hi))
  · refine convexHull_min ?_ hS hq
    rintro _ ⟨j, hj, rfl⟩
    exact h j (fun e => hi (e.symm ▸ hj))

-- A common center with short initial segments excludes any Radon partition
-- of the chosen points in a disjoint convex transversal.
private theorem petals_independent {I : Type} [Nonempty I]
    {P : I → Set E} {K T : Set E} {o : E} {p : I → E}
    (hP : ∀ i, Convex ℝ (P i)) (hK : Convex ℝ K) (hcl : IsClosed K)
    (hsub : ∀ i, K ⊆ P i) (hpair : ∀ i j, i ≠ j → P i ∩ P j ⊆ K)
    (ho : o ∈ K) (hp : ∀ i, p i ∈ P i) (hstart : ∀ i, p i ∈ reach K o)
    (hT : Convex ℝ T) (ht : ∀ i, p i ∈ T) (hdis : ∀ a ∈ K, a ∉ T) :
    AffineIndependent ℝ p := by
  by_contra dep
  obtain ⟨q, hqT, hq⟩ := radon_target dep hT ht
  let D := convexHull ℝ (insert q K)
  have hD : Convex ℝ D := convex_convexHull _ _
  have hKD : K ⊆ D := (subset_insert _ _).trans (subset_convexHull ℝ _)
  have hqD : q ∈ D := subset_convexHull ℝ _ (mem_insert _ _)
  have cut : ∀ i, D ∩ P i ⊆ K := by
    rintro i z ⟨hzD, hzi⟩
    apply advance hcl ho
    intro t ht₀ ht₁ hb
    have hsee : q ∈ reach K (step o z t) := by
      apply hq i _ (reach_convex hK hb)
      intro j hij
      have hji := propagate (hP i) (hsub i ho) hzi
        (reach_mono (hsub i) o (hstart j)) ht₀ ht₁
      exact reach_mono (hpair i j hij) _ (reach_inter (hP j) (hsub j hb) (hp j) hji)
    exact convexHull_min (insert_subset hsee (reach_self K _)) (reach_convex hK hb) hzD
  refine hdis q ?_ hqT
  apply advance hcl ho
  intro t ht₀ ht₁ hb
  obtain ⟨i⟩ := ‹Nonempty I›
  apply hq i _ (reach_convex hK hb)
  intro j _
  have hj := propagate hD (hKD ho) hqD (reach_mono hKD o (hstart j)) ht₀ ht₁
  exact reach_mono (cut j) _ (reach_inter (hP j) (hsub j hb) (hp j) hj)

end Geometry

-- Ten neurons. Two measure the sum, and eight test position/value pairs.
private abbrev Coord := Fin 16
private abbrev Posn := Fin 4
private abbrev Neuron := Option (Option (Posn × Bool))
private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def bits : Coord ≃ (Posn → Bool) :=
  Fintype.equivOfCardEq (by simp [Coord, Posn])

private def number : Neuron ≃ Fin 10 :=
  Fintype.equivOfCardEq (by simp [Neuron, Posn])

private def test (k : Posn) (b : Bool) : Neuron := some (some (k,b))
private def gate : Neuron := some none
private def barrier : Neuron := none

private def petal {E : Type} (V : Neuron → Set E) (i : Coord) :=
  ⋂ k : Posn, V (test k (bits i k))

private def core {E : Type} (V : Neuron → Set E) :=
  ⋂ k : Posn, ⋂ b : Bool, V (test k b)

private lemma core_sub {E : Type} (V : Neuron → Set E) (i : Coord) :
    core V ⊆ petal V i := by
  intro x hx
  exact mem_iInter.mpr fun k => mem_iInter.mp (mem_iInter.mp hx k) (bits i k)

private def box (k : Posn) (b : Bool) : Set (Space 16) :=
  ⋂ j : Coord, ({x : Space 16 | 0 ≤ x j} ∩
    ⋂ (_ : bits j k ≠ b), {x : Space 16 | x j ≤ 1})

private def level (a : ℝ) : Set (Space 16) :=
  {x | a ≤ ∑ j : Coord, x j}

private def model : Neuron → Set (Space 16)
  | none => level 17
  | some none => level 1
  | some (some (k,b)) => box k b

private lemma box_ok (k : Posn) (b : Bool) :
    IsClosed (box k b) ∧ Convex ℝ (box k b) := by
  constructor
  · exact isClosed_iInter fun j => (isClosed_le continuous_const
      (EuclideanSpace.proj j).continuous).inter (isClosed_iInter fun _ =>
        isClosed_le (EuclideanSpace.proj j).continuous continuous_const)
  · exact convex_iInter fun j => (convex_halfSpace_ge
      (EuclideanSpace.proj j).isLinear 0).inter (convex_iInter fun _ =>
        convex_halfSpace_le (EuclideanSpace.proj j).isLinear 1)

private lemma level_ok (a : ℝ) : IsClosed (level a) ∧ Convex ℝ (level a) := by
  let L : Space 16 →L[ℝ] ℝ := ∑ j : Coord, EuclideanSpace.proj j
  have e : level a = {x | a ≤ L x} := by
    ext x
    simp [level,L,ContinuousLinearMap.sum_apply]
  rw [e]
  exact ⟨isClosed_le continuous_const L.continuous,convex_halfSpace_ge L.isLinear a⟩

private lemma model_ok (a : Neuron) : IsClosed (model a) ∧ Convex ℝ (model a) := by
  rcases a with _ | (_ | ⟨k,b⟩)
  · exact level_ok 17
  · exact level_ok 1
  · exact box_ok k b

private lemma in_box {x : Space 16} {k : Posn} {b : Bool} :
    x ∈ model (test k b) ↔ ∀ j : Coord, 0 ≤ x j ∧ (bits j k ≠ b → x j ≤ 1) := by
  simp [model, test, box]

private lemma in_core {x : Space 16} :
    x ∈ core model ↔ ∀ j : Coord, 0 ≤ x j ∧ x j ≤ 1 := by
  constructor
  · intro hx j
    have hj := in_box.mp (mem_iInter.mp (mem_iInter.mp hx 0) (!(bits j 0))) j
    exact ⟨hj.1, hj.2 (by cases bits j 0 <;> decide)⟩
  · intro hx
    exact mem_iInter.mpr fun _ => mem_iInter.mpr fun _ =>
      in_box.mpr fun j => ⟨(hx j).1, fun _ => (hx j).2⟩

private lemma model_pair (i j : Coord) (h : i ≠ j) :
    petal model i ∩ petal model j ⊆ core model := by
  rintro x ⟨hi,hj⟩
  apply in_core.mpr
  intro l
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (bits.injective.ne h)
  have a := in_box.mp (mem_iInter.mp hi k) l
  have b := in_box.mp (mem_iInter.mp hj k) l
  exact ⟨a.1, (ne_or_eq (bits l k) (bits i k)).elim a.2 fun e => b.2 (e.symm ▸ hk)⟩

private lemma model_start (i : Coord) :
    petal model i ∩ (model gate)ᶜ ⊆ core model := by
  rintro x ⟨hx, hxg⟩
  have hn : ∀ l : Coord, 0 ≤ x l := fun l => (in_box.mp (mem_iInter.mp hx 0) l).1
  have hsum : ∑ l : Coord, x l < 1 := lt_of_not_ge hxg
  apply in_core.mpr
  intro j
  exact ⟨hn j, (Finset.single_le_sum (f := fun l => x l)
    (fun l _ => hn l) (Finset.mem_univ j)).trans hsum.le⟩

private lemma model_disjoint (x : Space 16) (hx : x ∈ core model) :
    x ∉ model barrier := by
  have hsum : ∑ j : Coord, x j ≤ ∑ _j : Coord, (1 : ℝ) :=
    Finset.sum_le_sum fun j _ => (in_core.mp hx j).2
  change ¬ (17 : ℝ) ≤ ∑ j : Coord, x j
  norm_num [Coord] at hsum
  linarith

private lemma model_origin : (0 : Space 16) ∈ core model ∩ (model gate)ᶜ := by
  refine ⟨in_core.mpr (by simp), ?_⟩
  simp [gate, model, level]

private lemma model_tip (i : Coord) :
    (EuclideanSpace.single i 17 : Space 16) ∈ petal model i ∩ model barrier := by
  constructor
  · apply mem_iInter.mpr
    intro k
    apply in_box.mpr
    intro j
    by_cases h : j = i
    · subst j
      norm_num [PiLp.single_apply]
    · simp [h]
  · simp [barrier, model, level]

private lemma model_empty : ∃ x : Space 16, ∀ a : Neuron, x ∉ model a := by
  refine ⟨EuclideanSpace.single 0 (-1), ?_⟩
  rintro (_ | (_ | ⟨k,b⟩))
  · norm_num [model, level]
  · norm_num [model, level]
  · intro h
    have hn := ((in_box (k := k) (b := b)).mp h 0).1
    norm_num [PiLp.single_apply] at hn

-- The code is specified by concrete inequalities, including every boundary point.
private def code : Finset (Finset (Fin 10)) := by
  classical
  exact Finset.univ.filter fun σ =>
    ∃ x : Space 16, ∀ i : Fin 10, x ∈ model (number.symm i) ↔ i ∈ σ

private lemma code_spec (σ : Finset (Fin 10)) :
    σ ∈ code ↔ ∃ x : Space 16, ∀ i : Fin 10, x ∈ model (number.symm i) ↔ i ∈ σ := by
  classical
  simp [code]

private lemma code_zero : ∅ ∈ code := by
  obtain ⟨x, hx⟩ := model_empty
  exact (code_spec _).mpr ⟨x, fun i => by simp [hx]⟩

private lemma code_realized : ClosedConvexRealizable code 16 :=
  ⟨fun i => model (number.symm i), fun i => model_ok (number.symm i), code_spec⟩

-- Equality of codes lets us transfer complete point labels both ways.
private lemma labels {X Y : Type} {U : Fin 10 → Set X} {V : Fin 10 → Set Y}
    (h : ∀ σ : Finset (Fin 10),
      (∃ x, ∀ i, x ∈ U i ↔ i ∈ σ) → (∃ y, ∀ i, y ∈ V i ↔ i ∈ σ)) (x : X) :
    ∃ y, ∀ a, x ∈ U (number a) ↔ y ∈ V (number a) := by
  classical
  let σ := Finset.univ.filter (fun i => x ∈ U i)
  have hx : ∀ i, x ∈ U i ↔ i ∈ σ := by simp [σ]
  obtain ⟨y, hy⟩ := h σ ⟨x,hx⟩
  exact ⟨y, fun a => (hx _).trans (hy _).symm⟩

private lemma transfer {X Y : Type} {U : Neuron → Set X} {V : Neuron → Set Y}
    {x : X} {y : Y} (h : ∀ a, x ∈ U a ↔ y ∈ V a) :
    (∀ i, x ∈ petal U i ↔ y ∈ petal V i) ∧ (x ∈ core U ↔ y ∈ core V) := by
  simp only [petal, core, mem_iInter, h, iff_self, implies_true, and_self]

private theorem dimension_bound {d : ℕ} (realized : ClosedConvexRealizable code d) :
    16 ≤ d + 1 := by
  obtain ⟨U, hU, hcode⟩ := realized
  let V := fun a => U (number a)
  have fwd (x : Space 16) : ∃ y, ∀ a, x ∈ model a ↔ y ∈ V a := by
    simpa [V] using labels (U := fun i => model (number.symm i)) (V := U)
      (fun σ h => (hcode σ).mp ((code_spec σ).mpr h)) x
  have bwd (y : Space d) : ∃ x, ∀ a, y ∈ V a ↔ x ∈ model a := by
    simpa [V] using labels (U := U) (V := fun i => model (number.symm i))
      (fun σ h => (code_spec σ).mp ((hcode σ).mpr h)) y
  obtain ⟨o, ho⟩ := fwd 0
  have hoK := ((transfer ho).2).mp model_origin.1
  have hog : o ∉ V gate := fun h => model_origin.2 ((ho gate).mpr h)
  have tips : ∀ i, ∃ y, y ∈ petal V i ∩ V barrier := by
    intro i
    obtain ⟨y, hy⟩ := fwd (EuclideanSpace.single i 17)
    exact ⟨y, ((transfer hy).1 i).mp (model_tip i).1, (hy barrier).mp (model_tip i).2⟩
  choose p hp using tips
  have hP : ∀ i, Convex ℝ (petal V i) := fun i =>
    convex_iInter fun k => (hU (number (test k (bits i k)))).2
  have hK : Convex ℝ (core V) := convex_iInter fun k =>
    convex_iInter fun b => (hU (number (test k b))).2
  have hcl : IsClosed (core V) := isClosed_iInter fun k =>
    isClosed_iInter fun b => (hU (number (test k b))).1
  have pair : ∀ i j, i ≠ j → petal V i ∩ petal V j ⊆ core V := by
    rintro i j hij y ⟨hi,hj⟩
    obtain ⟨x, hx⟩ := bwd y
    exact ((transfer hx).2).mpr (model_pair i j hij
      ⟨((transfer hx).1 i).mp hi, ((transfer hx).1 j).mp hj⟩)
  have start : ∀ i, p i ∈ reach (core V) o := by
    intro i
    refine reach_mono ?_ o (short_outside (hP i) (core_sub V i hoK) (hp i).1
      (hU (number gate)).1 hog)
    rintro y ⟨hi,hg⟩
    obtain ⟨x, hx⟩ := bwd y
    exact ((transfer hx).2).mpr (model_start i
      ⟨((transfer hx).1 i).mp hi, fun h => hg ((hx gate).mpr h)⟩)
  have dis : ∀ y ∈ core V, y ∉ V barrier := by
    intro y hy h
    obtain ⟨x, hx⟩ := bwd y
    exact model_disjoint x (((transfer hx).2).mp hy) ((hx barrier).mp h)
  have ind := petals_independent hP hK hcl (core_sub V) pair hoK (fun i => (hp i).1)
    start (hU (number barrier)).2 (fun i => (hp i).2) dis
  have bound := ind.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  simpa [Coord, Space, finrank_euclideanSpace_fin] using bound

end
end BinaryPetal

open BinaryPetal

theorem OMA.solution : type_of% @OMA.S_neural_code_closed_dimension_exceeds_neurons.main := by
  refine ⟨10, 16, code, code_zero, by decide, code_realized, ?_⟩
  intro h
  have bad := dimension_bound h
  norm_num at bad
