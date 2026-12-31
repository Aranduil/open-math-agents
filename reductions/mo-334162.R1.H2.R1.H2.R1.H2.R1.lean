import OMAReductions.R_mo_334162_R1_H2_R1_H2_R1

-- Credit: @artnoage
-- Source: https://mathoverflow.net/questions/334162
-- Sample d points with replacement. A dense annulus survives on at least
-- a quarter of all samples after reducing the threshold by a factor of four.
namespace OMA.R_mo_334162_R1_H2_R1_H2_R1_H2_R1
open MeasureTheory Metric OMA.S_mo_334162
open scoped ENNReal Classical

private lemma averaging {X J : Type} [MeasurableSpace X] (μ : Measure X)
    [Fintype J] [Nonempty J] (E : Set X) (U : J → Set X) (b : ℝ≥0∞)
    (bound : ∀ j, μ (U j) ≤ b)
    (cover : ∀ x ∈ E, Fintype.card J ≤ 4 * (Finset.univ.filter fun j ↦ x ∈ U j).card) :
    μ E ≤ 4 * b := by
  let f (j : J) := (toMeasurable μ (U j)).indicator (1 : X → ℝ≥0∞)
  have mf (j : J) : Measurable (f j) :=
    measurable_const.indicator (measurableSet_toMeasurable _ _)
  have total : Measurable (fun x ↦ 4 * ∑ j, f j x) :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦ mf j)
  have sub : E ⊆ {x | (Fintype.card J : ℝ≥0∞) ≤ 4 * ∑ j, f j x} := by
    intro x hx
    have hc : (Fintype.card J : ℝ≥0∞) ≤
        4 * ((Finset.univ.filter fun j ↦ x ∈ U j).card : ℝ≥0∞) := by
      exact_mod_cast cover x hx
    apply hc.trans
    apply mul_le_mul_right
    rw [← Finset.sum_boole]
    apply Finset.sum_le_sum
    intro j _
    split
    · rename_i h
      simp [f, Set.indicator_of_mem (subset_toMeasurable μ (U j) h)]
    · exact zero_le
  apply (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    (ENNReal.natCast_ne_top (Fintype.card J))).mp
  refine (mul_le_mul_right (measure_mono sub) _).trans ((mul_meas_ge_le_lintegral total _).trans ?_)
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_finsetSum _ (fun j _ ↦ mf j)]
  have he (j : J) : ∫⁻ x, f j x ∂μ ≤ b := by
    unfold f
    rw [lintegral_indicator_one (measurableSet_toMeasurable _ _),measure_toMeasurable]
    exact bound j
  calc
    _ ≤ 4 * ∑ _j : J, b := mul_le_mul_right (Finset.sum_le_sum (fun j _ ↦ he j)) _
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_left_comm]

-- A second moment estimate for the number of hits in d independent draws.
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (d : ℕ) (T : Finset ι),
    Fintype.card ι < d * T.card →
    Fintype.card (Fin d → ι) ≤ 4 * (Finset.univ.filter fun w : Fin d → ι ↦
      (d:ℝ) * T.card / (4 * Fintype.card ι) <
        ((Finset.univ.filter fun i ↦ w i ∈ T).card : ℝ)).card

-- The geometric estimate now needs exactly d points, with repetitions allowed.
def H2 : Prop :=
  ∃ (D : ℕ) (A : ℝ), 0 < A ∧ ∀ d : ℕ, 0 < d → D ≤ d →
    ∀ (q : Fin d → Space d) (s : ℝ), 0 < s →
    volume {x : Space d |
      let c := fun j ↦ s * (volume (ball (0 : Space d) (dist x (q j)))).toReal
      ∃ r : ℝ, 1/4 < r ∧
        r < ((Finset.univ.filter fun j ↦ r ≤ 2 * c j ∧ c j ≤ r).card : ℝ)} ≤
      ENNReal.ofReal (A * d / s)

theorem main : H1 → H2 → OMA.R_mo_334162_R1_H2_R1_H2_R1.H2 := by
  rintro sample ⟨D,A,ha,geo⟩
  refine ⟨D,16*A,by positivity,?_⟩
  intro d hd hD ι fi q s hs
  cases isEmpty_or_nonempty ι with
  | inl h =>
    refine le_trans (measure_mono (t := ∅) ?_) (by simp)
    rintro x ⟨r,hr,_,h⟩
    simp at h
    exact (hr.not_gt h).elim
  | inr h =>
    have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    let a := (d:ℝ) / (4 * Fintype.card ι)
    have pa : 0 < a := by unfold a; positivity
    let U (w : Fin d → ι) := {x : Space d |
      let c := fun j ↦ (a*s) * (volume (ball (0 : Space d) (dist x (q (w j))))).toReal
      ∃ r : ℝ, 1/4 < r ∧
        r < ((Finset.univ.filter fun j ↦ r ≤ 2 * c j ∧ c j ≤ r).card : ℝ)}
    have hu (w) : volume (U w) ≤ ENNReal.ofReal (A*d/(a*s)) :=
      geo d hd hD (fun j ↦ q (w j)) _ (mul_pos pa hs)
    refine (averaging volume _ U _ hu ?_).trans ?_
    · rintro x ⟨r,_,dr,hit⟩
      let c (j : ι) := s * (volume (ball (0 : Space d) (dist x (q j)))).toReal
      let T := Finset.univ.filter fun j ↦ r ≤ 2*c j ∧ c j ≤ r
      change r < (T.card : ℝ) at hit
      have den : (Fintype.card ι : ℝ) < d * (T.card:ℝ) :=
        dr.trans (mul_lt_mul_of_pos_left hit (by positivity))
      refine (sample ι d T (by exact_mod_cast den)).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
      intro w hw
      obtain ⟨_,hh⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,a*r,?_,?_⟩
      · unfold a
        rw [div_mul_eq_mul_div]
        apply (lt_div_iff₀ (by positivity)).mpr
        linarith
      · have lt : a*r < (d:ℝ) * T.card / (4 * Fintype.card ι) := by
          unfold a
          rw [div_mul_eq_mul_div]
          exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hit (by positivity)) (by positivity)
        apply (lt.trans hh).trans_le
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro j hj
        have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        change a*r ≤ 2*(a*s*_ ) ∧ a*s*_ ≤ a*r
        rw [mul_assoc a s,mul_left_comm (2:ℝ)]
        exact ⟨mul_le_mul_of_nonneg_left hmem.1 pa.le,mul_le_mul_of_nonneg_left hmem.2 pa.le⟩
    · rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
      apply le_of_eq
      congr 1
      unfold a
      field_simp
      ring

end OMA.R_mo_334162_R1_H2_R1_H2_R1_H2_R1
