import OMAReductions.R_mo_334162_R1_H2_R1

-- Credit: @artnoage
-- Quantize arbitrary masses by rounding up and using repeated points.
-- The two remaining tests only count points in a full annulus. Its outer
-- volume, times the threshold, is below or above the population divided by d.
namespace OMA.R_mo_334162_R1_H2_R1_H2_R1
open MeasureTheory Metric OMA.S_mo_334162
open scoped ENNReal Classical

lemma discretize {m : ℕ} (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ (C : ℝ) (n : Fin m → ℕ), 0 < C ∧
      ∀ i, C * a i ≤ n i ∧ (n i : ℝ) ≤ 2 * C * a i := by
  let C := 1 + ∑ i, (a i)⁻¹
  have hn : ∀ i, 0 ≤ (a i)⁻¹ := fun i ↦ inv_nonneg.mpr (ha i)
  have hc : 0 < C := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ ↦ hn i)
  refine ⟨C, fun i ↦ ⌈C * a i⌉₊, hc, fun i ↦ ⟨Nat.le_ceil _, ?_⟩⟩
  rcases (ha i).eq_or_lt with h | h
  · simp [← h]
  have hi : (a i)⁻¹ ≤ ∑ j, (a j)⁻¹ :=
    Finset.single_le_sum (f := fun j ↦ (a j)⁻¹) (fun j _ ↦ hn j) (Finset.mem_univ i)
  have hl : 1 ≤ C * a i := by
    rw [← div_le_iff₀ h, one_div]
    exact hi.trans (le_add_of_nonneg_left zero_le_one)
  exact (Nat.ceil_lt_add_one (mul_nonneg hc.le h.le)).le.trans (by linarith)

def H1 : Prop :=
  ∃ (D : ℕ) (A : ℝ), 0 < A ∧ ∀ d : ℕ, 0 < d → D ≤ d →
    ∀ (ι : Type) [Fintype ι] (q : ι → Space d) (s : ℝ), 0 < s →
    volume {x : Space d |
      let c := fun j ↦ s * (volume (ball (0 : Space d) (dist x (q j)))).toReal
      ∃ r : ℝ, 0 ≤ r ∧ d * r ≤ (Fintype.card ι : ℝ) ∧
        r < ((Finset.univ.filter fun j ↦ r ≤ 2 * c j ∧ c j ≤ r).card : ℝ)} ≤
      ENNReal.ofReal (A * Fintype.card ι / s)

def H2 : Prop :=
  ∃ (D : ℕ) (A : ℝ), 0 < A ∧ ∀ d : ℕ, 0 < d → D ≤ d →
    ∀ (ι : Type) [Fintype ι] (q : ι → Space d) (s : ℝ), 0 < s →
    volume {x : Space d |
      let c := fun j ↦ s * (volume (ball (0 : Space d) (dist x (q j)))).toReal
      ∃ r : ℝ, 0 ≤ r ∧ (Fintype.card ι : ℝ) < d * r ∧
        r < ((Finset.univ.filter fun j ↦ r ≤ 2 * c j ∧ c j ≤ r).card : ℝ)} ≤
      ENNReal.ofReal (A * Fintype.card ι / s)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_mo_334162_R1_H2_R1.H2 := by
  rintro ⟨D, A, ha, small⟩ ⟨E, B, hb, large⟩
  refine ⟨max D E, 4 * (A+B), by positivity, ?_⟩
  intro d hd hde m p w hw t ht
  obtain ⟨C, n, hc, hn⟩ := discretize (fun i ↦ (w i).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
  let J := Σ i : Fin m, Fin (n i)
  let q : J → Space d := fun j ↦ p j.1
  let s := C * t / 2
  have hs : 0 < s := by unfold s; positivity
  have hN : (Fintype.card J : ℝ) ≤ 2 * C * ∑ i, (w i).toReal := by
    unfold J
    rw [Fintype.card_sigma, Nat.cast_sum, Finset.mul_sum]
    simp only [Fintype.card_fin]
    exact Finset.sum_le_sum fun i _ ↦ (hn i).2
  have budget :
      ENNReal.ofReal (A * Fintype.card J / s) + ENNReal.ofReal (B * Fintype.card J / s) ≤
        ENNReal.ofReal (4 * (A+B) / t) * ∑ i, w i := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, ← add_mul,
      ← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr (fun i _ ↦ hw i)),
      ENNReal.toReal_sum (fun i _ ↦ hw i), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hN (show 0 ≤ A+B by positivity)) hs.le).trans
    unfold s
    apply le_of_eq
    field_simp
    ring
  refine le_trans ?_ budget
  refine le_trans ?_ (add_le_add (small d hd (le_max_left _ _ |>.trans hde) J q s hs)
    (large d hd (le_max_right _ _ |>.trans hde) J q s hs))
  refine le_trans ?_ (measure_union_le _ _)
  apply measure_mono
  rintro x ⟨u, hu, hcomp, _, hcost⟩
  let v (i : Fin m) := (volume (ball (0 : Space d) (dist x (p i)))).toReal
  obtain ⟨a, ha', hmax⟩ := u.exists_max_image v hu
  let r := s * v a
  have hr : 0 ≤ r := mul_nonneg hs.le ENNReal.toReal_nonneg
  let T := u.sigma fun i ↦ (Finset.univ : Finset (Fin (n i)))
  have htcard : r < (T.card : ℝ) := by
    unfold T
    rw [Finset.card_sigma, Nat.cast_sum]
    simp only [Finset.card_univ, Fintype.card_fin]
    have h : t * v a < 2 * ∑ i ∈ u, (w i).toReal := hcost a ha'
    calc
      r = C / 2 * (t * v a) := by unfold r s; ring
      _ < C / 2 * (2 * ∑ i ∈ u, (w i).toReal) :=
        mul_lt_mul_of_pos_left h (by positivity)
      _ = ∑ i ∈ u, C * (w i).toReal := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ (hn i).1
  have sub : T ⊆ Finset.univ.filter (fun j : J ↦
      r ≤ 2 * (s * v j.1) ∧ s * v j.1 ≤ r) := by
    intro j hj
    have hj' := (Finset.mem_sigma.mp hj).1
    have h : t * v a ≤ 2 * (t * v j.1) := hcomp a ha' j.1 hj'
    rw [mul_left_comm] at h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, mul_le_mul_of_nonneg_left
      (hmax _ hj') hs.le⟩
    rw [mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h ht) hs.le
  have hlt := htcard.trans_le (Nat.cast_le.mpr (Finset.card_le_card sub))
  rcases le_or_gt ((d : ℝ) * r) (Fintype.card J : ℝ) with h | h
  · exact Or.inl ⟨r, hr, h, hlt⟩
  · exact Or.inr ⟨r, hr, h, hlt⟩

end OMA.R_mo_334162_R1_H2_R1_H2_R1
