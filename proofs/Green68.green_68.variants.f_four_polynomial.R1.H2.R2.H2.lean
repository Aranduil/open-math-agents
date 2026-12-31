import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_Green68_R1_H2_R2_H2

open Finset

private lemma geom_sum_eighth (K : ℕ) :
    (∑ k ∈ range K, ((1 : ℝ) / 8) ^ k) < 8 / 7 := by
  have h : (7 / 8 : ℝ) * ∑ k ∈ range K, ((1 : ℝ) / 8) ^ k = 1 - ((1 : ℝ) / 8) ^ K := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hpos : (0 : ℝ) < ((1 : ℝ) / 8) ^ K := by positivity
  linarith

private lemma solve_H2 :
    ∀ {α : Type} (S : Finset α) (f : α → ℤ) (b : ℤ), 0 < b → b ≤ ∑ x ∈ S, f x →
      ∃ s : ℤ, 0 < s ∧
        b ^ 4 ≤ 32 * (S.card : ℤ) ^ 3 * ((S.filter fun x => s ≤ f x).card : ℤ) * s ^ 4 := by
  intro α S f b hb hsum
  classical
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    simp at hsum
    omega
  have hN_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS_ne)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  by_contra hno
  push Not at hno
  have hreal_bound : ∀ y : ℝ, 0 < y →
      ((S.filter fun x => y ≤ (f x : ℝ)).card : ℝ) ≤
        (b : ℝ) ^ 4 / (32 * (S.card : ℝ) ^ 3 * y ^ 4) := by
    intro y hy
    let s : ℤ := ⌈y⌉
    have hs_pos : 0 < s := Int.ceil_pos.mpr hy
    have hys : y ≤ (s : ℝ) := Int.le_ceil y
    have hfilt : (S.filter fun x => y ≤ (f x : ℝ)) = S.filter fun x => s ≤ f x := by
      ext x
      simp only [mem_filter, s, Int.ceil_le]
    have hlt_int : 32 * (S.card : ℤ) ^ 3 * ((S.filter fun x => s ≤ f x).card : ℤ) * s ^ 4 <
        b ^ 4 := hno s hs_pos
    have hlt_real : 32 * (S.card : ℝ) ^ 3 * ((S.filter fun x => s ≤ f x).card : ℝ) * (s : ℝ) ^ 4 <
        (b : ℝ) ^ 4 := by exact_mod_cast hlt_int
    have hpow : y ^ 4 ≤ (s : ℝ) ^ 4 := by gcongr
    have hle1 : 32 * (S.card : ℝ) ^ 3 * ((S.filter fun x => y ≤ (f x : ℝ)).card : ℝ) * y ^ 4 ≤
        (b : ℝ) ^ 4 := by
      rw [hfilt]
      have hcard_nn : (0 : ℝ) ≤ ((S.filter fun x => s ≤ f x).card : ℝ) := Nat.cast_nonneg _
      have hmul : 32 * (S.card : ℝ) ^ 3 * ((S.filter fun x => s ≤ f x).card : ℝ) * y ^ 4 ≤
          32 * (S.card : ℝ) ^ 3 * ((S.filter fun x => s ≤ f x).card : ℝ) * (s : ℝ) ^ 4 := by
        gcongr
      linarith
    have hden_pos : (0 : ℝ) < 32 * (S.card : ℝ) ^ 3 * y ^ 4 := by positivity
    rw [le_div_iff₀ hden_pos]
    linarith
  let t : ℝ := 2 * (b : ℝ) / (3 * (S.card : ℝ))
  have ht_pos : 0 < t := by positivity
  let M : ℤ := S.sup' hS_ne f
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (M : ℝ) < (2 : ℝ) ^ K * t := by
    have hdiv : ∃ K : ℕ, (M : ℝ) / t < (2 : ℝ) ^ K := by
      obtain ⟨K, hK'⟩ := exists_nat_gt ((M : ℝ) / t)
      refine ⟨K, lt_of_lt_of_le hK' ?_⟩
      have hnat : K ≤ 2 ^ K := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast hnat
    obtain ⟨K, hK'⟩ := hdiv
    exact ⟨K, (div_lt_iff₀ ht_pos).mp hK'⟩
  have hbelow : (∑ x ∈ S.filter (fun x => (f x : ℝ) < t), (f x : ℝ)) ≤ 2 * (b : ℝ) / 3 := by
    calc
      (∑ x ∈ S.filter (fun x => (f x : ℝ) < t), (f x : ℝ))
          ≤ ∑ _x ∈ S.filter (fun x => (f x : ℝ) < t), t :=
        sum_le_sum fun x hx => le_of_lt (mem_filter.mp hx).2
      _ = ((S.filter (fun x => (f x : ℝ) < t)).card : ℝ) * t := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * t := by
        gcongr
        exact filter_subset _ _
      _ = 2 * (b : ℝ) / 3 := by
        dsimp only [t]
        field_simp
  have habove_ge : (b : ℝ) / 3 ≤ ∑ x ∈ S.filter (fun x => t ≤ (f x : ℝ)), (f x : ℝ) := by
    have hsplit : (∑ x ∈ S, (f x : ℝ)) =
        (∑ x ∈ S.filter (fun x => t ≤ (f x : ℝ)), (f x : ℝ)) +
          ∑ x ∈ S.filter (fun x => (f x : ℝ) < t), (f x : ℝ) := by
      have h := sum_filter_add_sum_filter_not S (fun x => t ≤ (f x : ℝ)) (fun x => (f x : ℝ))
      simpa only [not_le] using h.symm
    have hsum_r : (b : ℝ) ≤ ∑ x ∈ S, (f x : ℝ) := by exact_mod_cast hsum
    linarith
  let shell (k : ℕ) : Finset α :=
    S.filter (fun x => (2 : ℝ) ^ k * t ≤ (f x : ℝ) ∧ (f x : ℝ) < (2 : ℝ) ^ (k + 1) * t)
  have hpart : S.filter (fun x => t ≤ (f x : ℝ)) = (range K).biUnion shell := by
    ext x
    simp only [mem_filter, mem_biUnion, mem_range, shell]
    constructor
    · rintro ⟨hxS, hxt⟩
      have hxM : (f x : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_sup' f hxS
      have hxK : (f x : ℝ) < (2 : ℝ) ^ K * t := lt_of_le_of_lt hxM hK
      have hex_k : ∃ k : ℕ, (f x : ℝ) < (2 : ℝ) ^ k * t := ⟨K, hxK⟩
      let m := Nat.find hex_k
      have hm_lt : (f x : ℝ) < (2 : ℝ) ^ m * t := Nat.find_spec hex_k
      have hm_le : m ≤ K := Nat.find_min' hex_k hxK
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, pow_zero, one_mul] at hm_lt
        linarith
      refine ⟨m - 1, by omega, hxS, ?_, ?_⟩
      · have hnot := Nat.find_min hex_k (show m - 1 < m by omega)
        push Not at hnot
        exact hnot
      · rwa [show m - 1 + 1 = m by omega]
    · rintro ⟨k, _, hxS, hge, _⟩
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      exact ⟨hxS, le_trans (by nlinarith) hge⟩
  have hdisj : Set.PairwiseDisjoint (range K : Set ℕ) shell := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (mem_filter.mp hx1).2
    have h2 := (mem_filter.mp hx2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have : (2 : ℝ) ^ (k₁ + 1) * t ≤ (2 : ℝ) ^ k₂ * t := by gcongr
      linarith
    · have hpow : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have : (2 : ℝ) ^ (k₂ + 1) * t ≤ (2 : ℝ) ^ k₁ * t := by gcongr
      linarith
  have habove_le : (∑ x ∈ S.filter (fun x => t ≤ (f x : ℝ)), (f x : ℝ)) ≤
      (27 / 128 : ℝ) * (b : ℝ) * ∑ k ∈ range K, ((1 : ℝ) / 8) ^ k := by
    rw [hpart, sum_biUnion hdisj, mul_sum]
    apply sum_le_sum
    intro k _
    have hsub : shell k ⊆ S.filter (fun x => (2 : ℝ) ^ k * t ≤ (f x : ℝ)) := by
      intro x hx
      have hx' := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx'.1, hx'.2.1⟩
    have hcard_le : ((shell k).card : ℝ) ≤
        (b : ℝ) ^ 4 / (32 * (S.card : ℝ) ^ 3 * ((2 : ℝ) ^ k * t) ^ 4) := by
      have hcard_nat : (shell k).card ≤
          (S.filter (fun x => (2 : ℝ) ^ k * t ≤ (f x : ℝ))).card := card_le_card hsub
      refine le_trans (Nat.cast_le.mpr hcard_nat) ?_
      exact hreal_bound ((2 : ℝ) ^ k * t) (by positivity)
    have hshell_sum : (∑ x ∈ shell k, (f x : ℝ)) ≤
        ((shell k).card : ℝ) * ((2 : ℝ) ^ (k + 1) * t) := by
      calc
        (∑ x ∈ shell k, (f x : ℝ))
            ≤ ∑ _x ∈ shell k, ((2 : ℝ) ^ (k + 1) * t) :=
          sum_le_sum fun x hx => le_of_lt (mem_filter.mp hx).2.2
        _ = ((shell k).card : ℝ) * ((2 : ℝ) ^ (k + 1) * t) := by
          rw [sum_const, nsmul_eq_mul]
    refine le_trans hshell_sum ?_
    have hmul_le : ((shell k).card : ℝ) * ((2 : ℝ) ^ (k + 1) * t) ≤
        ((b : ℝ) ^ 4 / (32 * (S.card : ℝ) ^ 3 * ((2 : ℝ) ^ k * t) ^ 4)) *
          ((2 : ℝ) ^ (k + 1) * t) := by gcongr
    refine le_trans hmul_le ?_
    have hident :
        ((b : ℝ) ^ 4 / (32 * (S.card : ℝ) ^ 3 * ((2 : ℝ) ^ k * t) ^ 4)) *
          ((2 : ℝ) ^ (k + 1) * t) =
        (27 / 128 : ℝ) * (b : ℝ) * ((1 : ℝ) / 8) ^ k := by
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      have h8k : ((1 : ℝ) / 8) ^ k = ((2 : ℝ) ^ k)⁻¹ ^ 3 := by
        calc
          ((1 : ℝ) / 8) ^ k = ((2 : ℝ)⁻¹ ^ 3) ^ k := by norm_num
          _ = ((2 : ℝ)⁻¹) ^ (k * 3) := by rw [← pow_mul, mul_comm]
          _ = ((2 : ℝ) ^ k)⁻¹ ^ 3 := by rw [pow_mul, inv_pow]
      rw [h8k]
      dsimp only [t]
      field_simp
      ring
    exact le_of_eq hident
  have hgeom := geom_sum_eighth K
  have hstrict : (27 / 128 : ℝ) * (b : ℝ) * (∑ k ∈ range K, ((1 : ℝ) / 8) ^ k) <
      (27 / 128 : ℝ) * (b : ℝ) * (8 / 7) := by
    have hpos : (0 : ℝ) < (27 / 128 : ℝ) * (b : ℝ) := by positivity
    exact mul_lt_mul_of_pos_left hgeom hpos
  linarith

end OMA.P_Green68_R1_H2_R2_H2

theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2.H2 :=
  OMA.P_Green68_R1_H2_R2_H2.solve_H2
