import OMAReductions.R_b2_tcs_6728_R1
open Finset
open scoped Classical

namespace CoverCount

lemma contribution {n q : ℕ} (U : Finset (Fin n)) (Y : Fin q → Finset (Fin n)) :
    (∑ D ∈ U.powerset, (-1 : ℤ)^D.card *
      ∏ i, if Disjoint D (Y i) then (1 : ℤ) else 0) =
    if ∀ v ∈ U, ∃ i, v ∈ Y i then 1 else 0 := by
  let R := U.filter fun v => ∀ i, v ∉ Y i
  have he : (U.powerset.filter fun D => ∀ i, Disjoint D (Y i)) = R.powerset := by
    ext D
    simp only [R, mem_filter, mem_powerset, subset_iff, disjoint_left]
    constructor
    · rintro ⟨h,h'⟩ v hv
      exact ⟨h hv, fun i => h' i hv⟩
    · intro h
      exact ⟨fun v hv => (h hv).1, fun i v hv => (h hv).2 i⟩
  have hr : R = ∅ ↔ ∀ v ∈ U, ∃ i, v ∈ Y i := by
    simp [R, Finset.filter_eq_empty_iff]
  simp only [Fintype.prod_boole, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, he, sum_powerset_neg_one_pow_card, if_congr hr rfl rfl]

end CoverCount

theorem OMA.solution : OMA.R_b2_tcs_6728_R1.H1 := by
  intro n q U F
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (g : ∀ i, ↥(F i)) := CoverCount.contribution U (fun i => (g i).val)
  simp_rw [h]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp [Finset.card_pos, Finset.Nonempty]
