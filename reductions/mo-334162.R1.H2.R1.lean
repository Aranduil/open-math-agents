import OMAReductions.R_mo_334162_R1

-- Credit: @grosslynne397-ai
-- Source: https://mathoverflow.net/questions/334162
-- From finite configurations to light atoms in a shell of volume ratio two.
namespace OMA.R_mo_334162_R1_H2_R1
open MeasureTheory Metric Set OMA.S_mo_334162
open scoped ENNReal

-- A purely finite selection lemma. The costs need not be distinct.
theorem shell_select {m : ℕ} (c w : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (s : Finset (Fin m)) (hs : s.Nonempty)
    (bad : ∀ i ∈ s, c i < ∑ j ∈ s, w j) (light : ∀ i, 8*w i ≤ c i) :
    ∃ u : Finset (Fin m), u.Nonempty ∧
      (∀ i ∈ u, ∀ j ∈ u, c i ≤ 2 * c j) ∧
      (∀ i ∈ u, 4*w i < ∑ j ∈ u, w j) ∧
      (∀ i ∈ u, c i < 2 * ∑ j ∈ u, w j) := by
  classical
  let B := s.powerset.filter fun v => v.Nonempty ∧ ∀ i ∈ v, c i < ∑ j ∈ v, w j
  have mem : s ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl,hs,bad⟩
  obtain ⟨v,hv,hmin⟩ := B.exists_min_image Finset.card ⟨s,mem⟩
  obtain ⟨sub,ne,hv'⟩ := Finset.mem_filter.mp hv
  obtain ⟨a,ha,hm⟩ := v.exists_max_image c ne
  let L := v.filter fun i => 2 * c i < c a
  let U := v.filter fun i => ¬ 2 * c i < c a
  have memU : a ∈ U := Finset.mem_filter.mpr ⟨ha,by linarith [hc a]⟩
  have low : 2 * (∑ i ∈ L, w i) ≤ c a := by
    by_contra! high
    have ss : L ⊆ v := Finset.filter_subset _ _
    have hL : L.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at high
      linarith [hc a]
    have hLB : L ∈ B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (ss.trans (Finset.mem_powerset.mp sub)), hL, ?_⟩
      intro i hi
      linarith [(Finset.mem_filter.mp hi).2]
    have eq : L = v := Finset.eq_of_subset_of_card_le ss (hmin L hLB)
    have h := (Finset.mem_filter.mp (show a ∈ L from eq.symm ▸ ha)).2
    linarith [hc a]
  have part : (∑ i ∈ L, w i) + (∑ i ∈ U, w i) = ∑ i ∈ v, w i :=
    Finset.sum_filter_add_sum_filter_not v (fun i => 2*c i < c a) w
  have high : c a < 2 * ∑ i ∈ U, w i := by linarith [hv' a ha]
  refine ⟨U, ⟨a,memU⟩, ?_, ?_, ?_⟩
  · intro i hi j hj
    exact (hm i (Finset.mem_filter.mp hi).1).trans (not_lt.mp (Finset.mem_filter.mp hj).2)
  · intro i hi
    linarith [light i,hm i (Finset.mem_filter.mp hi).1]
  · intro i hi
    exact (hm i (Finset.mem_filter.mp hi).1).trans_lt high

-- Singleton cost is dimension independent. Use a monotone union rather
-- than dividing by the volume of a unit ball or extracting a d-th root.
theorem one_atom {d : ℕ} (hd : 0 < d) (p : Space d) (w : ℝ≥0∞) (hw : w ≠ ⊤)
    (t : ℝ) (ht : 0 < t) :
    volume {x : Space d | t * (volume (ball (0 : Space d) (dist x p))).toReal <
      8 * w.toReal} ≤ ENNReal.ofReal (8 / t) * w := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let R := {r : ℝ | t * (volume (ball (0 : Space d) r)).toReal < 8 * w.toReal}
  have lower : IsLowerSet R := by
    intro a b h hb
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball h))) ht.le) hb
  have : R.OrdConnected := lower.ordConnected
  let F : R → Set (Space d) := fun r => closedBall p r.val
  have mono : Monotone F := fun _ _ h => closedBall_subset_closedBall h
  have sub : {x : Space d | t * (volume (ball (0 : Space d) (dist x p))).toReal <
      8 * w.toReal} ⊆ ⋃ r, F r := fun x hx =>
    mem_iUnion.mpr ⟨⟨dist x p,hx⟩,mem_closedBall.mpr le_rfl⟩
  apply (measure_mono sub).trans
  rw [mono.measure_iUnion]
  apply iSup_le
  intro r
  have eq : volume (F r) = volume (ball (0 : Space d) r.val) := by
    rw [show F r = closedBall p r.val from rfl, EuclideanSpace.volume_closedBall,
      EuclideanSpace.volume_ball]
  rw [eq, ← ENNReal.ofReal_toReal hw, ← ENNReal.ofReal_mul (by positivity)]
  have h : (volume (ball (0 : Space d) r.val)).toReal ≤ 8 / t * w.toReal := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm]
    exact le_of_lt r.property
  exact (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm.trans_le (ENNReal.ofReal_le_ofReal h)

def H1 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (p : Space d) (w : ℝ≥0∞), w ≠ ⊤ → ∀ (t : ℝ), 0 < t →
    volume {x : Space d | t * (volume (ball (0 : Space d) (dist x p))).toReal <
      8 * w.toReal} ≤ ENNReal.ofReal (8 / t) * w

def H2 : Prop :=
  ∃ (D : ℕ) (A : ℝ), 0 < A ∧ ∀ d : ℕ, 0 < d → D ≤ d →
    ∀ (m : ℕ) (p : Fin m → Space d) (w : Fin m → ℝ≥0∞), (∀ i, w i ≠ ⊤) →
    ∀ t : ℝ, 0 < t →
    volume {x : Space d |
      let c := fun i => t * (volume (ball (0 : Space d) (dist x (p i)))).toReal
      ∃ u : Finset (Fin m), u.Nonempty ∧
        (∀ i ∈ u, ∀ j ∈ u, c i ≤ 2 * c j) ∧
        (∀ i ∈ u, 4*(w i).toReal < ∑ j ∈ u, (w j).toReal) ∧
        (∀ i ∈ u, c i < 2 * ∑ j ∈ u, (w j).toReal)} ≤
        ENNReal.ofReal (A / t) * ∑ i, w i

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_mo_334162_R1.H2 := by
  classical
  rintro single ⟨D,A,hA,shell⟩
  refine ⟨D,8+A,by positivity,?_⟩
  intro d hd hdD m p w hw t ht
  let c := fun (x : Space d) i => t * (volume (ball (0 : Space d) (dist x (p i)))).toReal
  let F := fun i => {x : Space d | c x i < 8*(w i).toReal}
  let S := {x : Space d | ∃ u : Finset (Fin m), u.Nonempty ∧
        (∀ i ∈ u, ∀ j ∈ u, c x i ≤ 2 * c x j) ∧
        (∀ i ∈ u, 4*(w i).toReal < ∑ j ∈ u, (w j).toReal) ∧
        (∀ i ∈ u, c x i < 2 * ∑ j ∈ u, (w j).toReal)}
  have hf : volume (⋃ i, F i) ≤ ENNReal.ofReal (8/t) * ∑ i, w i := by
    rw [Finset.mul_sum]
    exact (measure_iUnion_le F).trans (by
      rw [tsum_fintype]
      exact Finset.sum_le_sum (fun i _ => single d hd (p i) (w i) (hw i) t ht))
  have hs : volume S ≤ ENNReal.ofReal (A/t) * ∑ i, w i := shell d hd hdD m p w hw t ht
  rw [add_div, ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  apply le_trans _ (add_le_add hf hs)
  apply le_trans _ (measure_union_le (⋃ i, F i) S)
  apply measure_mono
  rintro x ⟨s,hx⟩
  by_cases h : x ∈ ⋃ i, F i
  · exact Or.inl h
  have light (i) : 8*(w i).toReal ≤ c x i :=
    not_lt.mp (fun he => h (mem_iUnion.mpr ⟨i,he⟩))
  have ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hx
    exact (not_lt_of_ge bot_le) hx
  refine Or.inr (shell_select (c x) (fun i => (w i).toReal)
    (fun i => mul_nonneg ht.le ENNReal.toReal_nonneg) s ne ?_ light)
  intro i hi
  have hw' : (∑ j ∈ s, w j) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun j _ => hw j)
  have H := (ENNReal.toReal_lt_toReal (ne_top_of_lt hx) hw').mpr hx
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le, ENNReal.toReal_sum (fun j _ => hw j)] at H
  apply lt_of_le_of_lt _ H
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono measure_ball_lt_top.ne
    (measure_mono (ball_subset_ball ?_))) ht.le
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j => nndist x (p j)) hi)

end OMA.R_mo_334162_R1_H2_R1
