import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# Primitive labels by a largest common divisor
Original degree-seven statement by @thatoneguy006.
-/

open Finset
open scoped Classical
namespace TwoOrigins

lemma divide (T : Fin 7 → Fin 463) (r : Fin 7) (q : ℕ)
    (low : ∀ i, T r ≤ T i) (pos : 0 < q)
    (dvd : ∀ i, q ∣ (T i).val-(T r).val) :
    ∃ U : Fin 7 → Fin 463, U r=0 ∧
      (∀ i, q*(U i).val=(T i).val-(T r).val) ∧
      (∀ i, ((U i).val:ℚ) = (1/(q:ℚ))*(T i).val - (T r).val/(q:ℚ)) ∧
      (StrictMono T → StrictMono U) := by
  let U := fun i => (⟨((T i).val-(T r).val)/q, lt_of_le_of_lt
    ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) (T i).isLt⟩ : Fin 463)
  have eq (i) : q*(U i).val=(T i).val-(T r).val := Nat.mul_div_cancel' (dvd i)
  refine ⟨U,Fin.ext (by simp [U]),eq,?_,?_⟩
  · intro i
    have e : (q:ℚ)*(U i).val=(T i).val-(T r).val := by
      rw [← Nat.cast_mul,eq,Nat.cast_sub (show (T r).val ≤ (T i).val from low i)]
    have nz : (q:ℚ) ≠ 0 := by positivity
    field_simp
    linarith
  · intro strict i j ij
    have a : (T r).val ≤ (T i).val := low i
    have b : (T i).val < (T j).val := strict ij
    change (U i).val < (U j).val
    exact lt_of_mul_lt_mul_left (show q*(U i).val < q*(U j).val by rw [eq,eq]; omega)
      (Nat.zero_le _)

end TwoOrigins

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro A B inj
  let p := Tuple.sort A
  let T := A ∘ p
  let R := B ∘ p
  have mono : StrictMono T := (Tuple.monotone_sort A).strictMono_of_injective (inj.comp p.injective)
  obtain ⟨j,_,lo⟩ := exists_min_image univ R univ_nonempty
  let Q := (range 463).filter fun q => ∀ i, q ∣ (T i).val-(T 0).val ∧ q ∣ (R i).val-(R j).val
  have one : 1 ∈ Q := by simp [Q]
  obtain ⟨q,hq,large⟩ := exists_max_image Q id ⟨1,one⟩
  have pos : 0 < q := large 1 one
  have both := (mem_filter.mp hq).2
  obtain ⟨U,hU,eqU,castU,inc⟩ := TwoOrigins.divide T 0 q
    (fun i => mono.monotone (Fin.zero_le _)) pos (fun i => (both i).1)
  obtain ⟨V,hV,eqV,castV,_⟩ := TwoOrigins.divide R j q
    (fun i => lo i (mem_univ i)) pos (fun i => (both i).2)
  refine ⟨U,V,p,1/(q:ℚ),-((T 0).val/(q:ℚ)),-((R j).val/(q:ℚ)),by positivity,
    (by simpa only [sub_eq_add_neg,T,Function.comp_apply] using castU),
    (by simpa only [sub_eq_add_neg,R,Function.comp_apply] using castV),inc mono,hU,⟨j,hV⟩,?_⟩
  intro t gt div
  have witness : ∀ i, q*t.val ∣ (T i).val-(T 0).val ∧ q*t.val ∣ (R i).val-(R j).val := by
    intro i
    rw [← eqU,← eqV]
    exact ⟨mul_dvd_mul_left q (div i).1,mul_dvd_mul_left q (div i).2⟩
  have small : q*t.val < 463 := by
    have p6 : (T 0).val < (T 6).val := mono (show (0:Fin 7)<6 by decide)
    exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt p6) (witness 6).1)
      (lt_of_le_of_lt (Nat.sub_le _ _) (T 6).isLt)
  have le : q*t.val ≤ q := large _ (mem_filter.mpr ⟨mem_range.mpr small,witness⟩)
  exact (lt_mul_of_one_lt_right pos gt).not_ge le
