import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
open Filter Real Finset
open scoped Classical

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro a b ha hb
  let d := min a 100 / 2
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_ge_atTop (1/d),eventually_ge_atTop (1/(b/2))] with t ht ht'
  have ht₀ : 0 < t := (by positivity : 0 < 1/d).trans_le ht
  have cut (z:ℝ) (hz:2*d ≤ z) : 2*exp (-z*t) ≤ exp (-d*t) := by
    have hx := (div_le_iff₀' hd).mp ht
    have he := add_one_le_exp (d*t)
    apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp (d*t) by linarith) (exp_pos _).le).trans
    rw [←exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hz ht₀.le]
  have hc : exp (-a*t) + exp (-100*t) ≤ exp (-d*t) := by
    have h1 := cut a (by unfold d; linarith [min_le_left a (100:ℝ)])
    have h2 := cut 100 (by unfold d; linarith [min_le_right a (100:ℝ)])
    linarith
  have he : exp (exp (b/2*t))*exp (exp (b/2*t)) ≤ exp (exp (b*t)) := by
    have ht'' := (div_le_iff₀' (by positivity : 0 < b/2)).mp ht'
    have hu : 2 ≤ exp (b/2*t) := by linarith [add_one_le_exp (b/2*t)]
    rw [←exp_add,exp_le_exp,←two_mul]
    apply (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans
    rw [←exp_add]
    exact le_of_eq (congrArg exp (by ring))
  intro P E A B w hw hA hB hca hcb L I J K hi f
  dsimp only
  intro hj hk
  constructor
  · have hs : E \ (A∩B) ⊆ (E\A)∪(E\B) := by grind
    apply (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))).trans
    rw [Nat.cast_add]
    refine (add_le_add hca hcb).trans ?_
    rw [←add_mul,←add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hw.le) (sq_nonneg _)
  intro S hS x hx
  have hsa : S ⊆ A := hS.trans inter_subset_left
  have hsb : S ⊆ B := hS.trans inter_subset_right
  let r (X:Finset L) (s:ℂ × ℂ) (i:X) := f s i
  have ha' : ((S.image (r J)).card:ℝ) ≤ exp (exp (b/2*t)) :=
    (Nat.cast_le.mpr (card_le_card (image_mono (r J) hsa))).trans hj
  have hprod : (S.image (r I)).card ≤ (S.image (r J)).card * (S.image (r K)).card := by
    let g (z:(J→WithZero (Multiplicative ℤ)) × (K→WithZero (Multiplicative ℤ))) (i:I) :=
      if h:i.val∈J then z.1 ⟨i.val,h⟩ else z.2 ⟨i.val,(mem_union.mp (hi i.property)).resolve_left h⟩
    have hs : S.image (r I) ⊆ ((S.image (r J)) ×ˢ (S.image (r K))).image g := by
      intro y hy
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨(r J s,r K s),mem_product.mpr
        ⟨mem_image_of_mem _ hs,mem_image_of_mem _ hs⟩,?_⟩
      funext i
      unfold g
      split <;> rfl
    simpa only [card_product] using (card_le_card hs).trans card_image_le
  apply (Nat.cast_le.mpr hprod).trans
  rw [Nat.cast_mul]
  exact (mul_le_mul ha' (hk S hsb x hx) (Nat.cast_nonneg _) (exp_pos _).le).trans he
