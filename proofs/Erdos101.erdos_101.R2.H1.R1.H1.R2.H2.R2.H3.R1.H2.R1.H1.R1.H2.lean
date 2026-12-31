import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1
open Finset

-- Credit: @BAIPIAOKER
open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1.H2 := by
  classical
  intro S U key R hsize hkey
  let count (x : S) (v : ℝ) : ℕ :=
    (U.filter fun f => f.1 = x ∧ key f = v).card
  let values : Finset ℝ := insert 0 (U.image key)
  have hval : values.Nonempty := insert_nonempty _ _
  have hex (x : S) := exists_max_image values (count x) hval
  choose mode _hmode hmax using hex
  refine ⟨mode, ?_⟩
  let W := U.filter fun e => key e = mode e.1
  have hslice (x : S) :
      (U.filter fun e => e.1 = x ∧ key e = mode x) =
        W.filter (fun e => e.1 = x) := by
    ext e
    simp only [W, mem_filter]
    constructor
    · rintro ⟨he, hx, hk⟩
      exact ⟨⟨he, by simpa only [hx] using hk⟩, hx⟩
    · rintro ⟨⟨he, hk⟩, hx⟩
      exact ⟨he, hx, by simpa only [hx] using hk⟩
  have hsum : (∑ x : S, count x (mode x)) = W.card := by
    simp only [count, hslice]
    simpa using sum_card_fiberwise_eq_card_filter W univ (fun e => e.1)
  have hlocal (x : S) :
      (∑ e ∈ U.filter (fun e => e.1 = x),
        (U.filter fun f => f.1 = x ∧ R e f).card) ≤ S.card * count x (mode x) := by
    calc
      _ ≤ ∑ _e ∈ U.filter (fun e => e.1 = x), count x (mode x) := by
        apply sum_le_sum
        intro e he
        obtain ⟨heU, hex⟩ := mem_filter.mp he
        have hkv : key e ∈ values :=
          mem_insert_of_mem (mem_image_of_mem key heU)
        refine le_trans ?_ (hmax x (key e) hkv)
        apply card_le_card
        intro f hf
        obtain ⟨hfU, hfx, hef⟩ := mem_filter.mp hf
        exact mem_filter.mpr
          ⟨hfU, hfx, (hkey e heU f hfU (hex.trans hfx.symm) hef).symm⟩
      _ = (U.filter fun e => e.1 = x).card * count x (mode x) :=
        sum_const_nat (fun _ _ => rfl)
      _ ≤ S.card * count x (mode x) := Nat.mul_le_mul_right _ (hsize x)
  calc
    _ ≤ ∑ x : S, S.card * count x (mode x) := sum_le_sum fun x _ => hlocal x
    _ = S.card * W.card := by rw [← mul_sum, hsum]
