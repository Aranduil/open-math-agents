import OMAReductions.R_oeis_a377903_R1

namespace OMA.Proof_oeis_a377903_R1_H1

open OMA.S_oeis_a377903

private lemma decimal_lt_ten (x d : ℕ) (hd : d ∈ decimal x) : d < 10 :=
  Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)

private lemma decimal_head_ne_zero (x : ℕ) : (decimal x).head? ≠ some 0 := by
  rcases eq_or_ne x 0 with rfl | hx <;>
    simp [decimal, List.getLast?_eq_some_getLast, Nat.digits_ne_nil_iff_ne_zero,
      Nat.getLast_digit_ne_zero, *]

private lemma decimal_ofDigits_reverse (l : List ℕ) (hlt : ∀ d ∈ l, d < 10)
    (hhead : l.head? ≠ some 0) : decimal (Nat.ofDigits 10 l.reverse) = l := by
  rw [decimal, Nat.digits_ofDigits 10 (by norm_num) _ (by simpa using hlt)
    (fun h e => hhead (by rw [← List.getLast?_reverse, List.getLast?_eq_some_getLast h, e])),
    List.reverse_reverse]

private lemma decimal_length_mono {x y : ℕ} (h : x ≤ y) :
    (decimal x).length ≤ (decimal y).length := by
  simpa [decimal] using Nat.le_length_digits_le 10 x y h

private lemma canAppend_iff {xs p : List ℕ}
    (hflat : xs.flatMap decimal = xs.flatMap (fun y => decimal (decimal y).sum) ++ p) (y : ℕ) :
    canAppend xs y = true ↔
      0 < y ∧ y ∉ xs ∧
      decimal (decimal y).sum <+: p ++ decimal y ∧
      ((p ++ decimal y).drop (decimal (decimal y).sum).length).head? ≠ some 0 := by
  simp only [canAppend, List.flatMap_append, List.flatMap_singleton, hflat]
  generalize xs.flatMap (fun y => decimal (decimal y).sum) = S
  simp [and_assoc]

end OMA.Proof_oeis_a377903_R1_H1

theorem OMA.solution : OMA.R_oeis_a377903_R1.H1 := by
  open OMA.S_oeis_a377903 OMA.Proof_oeis_a377903_R1_H1 in
  intro xs p ⟨hflat, hp_len, hp_head, hp_lt, hxs_len⟩
  set V := Nat.ofDigits 10 p.reverse with hV
  have hdecV : decimal V = p := decimal_ofDigits_reverse p hp_lt hp_head
  have hV_pos : 0 < V := Nat.pos_of_ne_zero fun h => by
    rw [h] at hdecV
    simp [← hdecV, decimal] at hp_len
  have hV_ge : 10 ^ (p.length - 1) ≤ V := by
    have h : p.length = Nat.log 10 V + 1 := by
      simp [← hdecV, decimal, Nat.length_digits, hV_pos.ne']
    rw [h]
    exact Nat.pow_log_le_self 10 hV_pos.ne'
  obtain ⟨R, hdecR⟩ : ∃ R, decimal R = List.replicate V 1 :=
    ⟨_, decimal_ofDigits_reverse _ (by simp) (by simp [List.head?_replicate])⟩
  have hcanR : canAppend xs R = true := by
    refine (canAppend_iff hflat R).2 ⟨Nat.pos_of_ne_zero ?_, fun h => ?_, by simp [hdecR, hdecV],
      by simp [hdecR, hdecV, List.head?_replicate, hV_pos.ne']⟩
    · rintro rfl
      simp [decimal] at hdecR
      omega
    · have := hxs_len R h
      simp [hdecR] at this
      omega
  set x := sInf {y | canAppend xs y = true}
  have hx_le_R : x ≤ R := Nat.sInf_le hcanR
  have hx_can : canAppend xs x = true :=
    Nat.sInf_mem (s := {y | canAppend xs y = true}) ⟨R, hcanR⟩
  have hcan_of_prefix : ∀ y, 0 < y → y ∉ xs →
      (∃ r, p = decimal (decimal y).sum ++ r ∧ r.head? ≠ some 0) → canAppend xs y = true := by
    intro y hy_pos hy_notMem ⟨r, hp_eq, hr_head⟩
    exact (canAppend_iff hflat y).2 ⟨hy_pos, hy_notMem, by simp [hp_eq],
      by simp [hp_eq, Option.or_eq_some_iff, hr_head, decimal_head_ne_zero]⟩
  have hno_lookahead : ∀ y ≤ R, canAppend xs y = true →
      ∃ r, p = decimal (decimal y).sum ++ r ∧ r.head? ≠ some 0 := by
    intro y hy_le hcan
    obtain ⟨-, -, ⟨t, ht⟩, hdrop⟩ := (canAppend_iff hflat y).1 hcan
    rcases List.append_eq_append_iff.mp ht with ⟨r, hp_eq, -⟩ | ⟨q, hdy_eq, -⟩
    · rw [hp_eq, List.append_assoc, List.drop_left] at hdrop
      exact ⟨r, hp_eq, fun h => hdrop (by simp [h])⟩
    · rcases eq_or_ne q [] with rfl | hq
      · exact ⟨[], by simpa using hdy_eq.symm, by simp⟩
      · have hn : Nat.ofDigits 10 (p ++ q).reverse = (decimal y).sum := by
          simp [← hdy_eq, decimal, Nat.ofDigits_digits]
        rw [List.reverse_append, Nat.ofDigits_append, List.length_reverse, ← hV] at hn
        have := Nat.mul_le_mul_right V (Nat.le_self_pow (List.length_pos_iff.mpr hq).ne' 10)
        have : (decimal y).sum ≤ (decimal y).length * 9 :=
          List.sum_le_card_nsmul _ _ fun d hd => Nat.le_of_lt_succ (decimal_lt_ten y d hd)
        have := decimal_length_mono hy_le
        simp [hdecR] at this
        omega
  obtain ⟨hx_pos, hx_notMem, -⟩ := (canAppend_iff hflat x).1 hx_can
  obtain ⟨r, hp_eq, hr_head⟩ := hno_lookahead x hx_le_R hx_can
  refine ⟨⟨⟨hx_pos, hx_notMem, ⟨r, hp_eq, hr_head⟩, fun y hy_pos hy_lt hds_eq => ?_⟩,
    fun y ⟨hy_pos, hy_notMem, hpref, _⟩ => Nat.sInf_le (hcan_of_prefix y hy_pos hy_notMem hpref)⟩,
    (decimal_length_mono hx_le_R).trans_eq (by simp [hdecR]), ?_⟩
  · by_contra hy_notMem
    exact hy_lt.not_ge (Nat.sInf_le (hcan_of_prefix y hy_pos hy_notMem ⟨r, by simpa [hds_eq] using hp_eq, hr_head⟩))
  · rw [show p.drop (decimal (decimal x).sum).length = r by rw [hp_eq, List.drop_left]]
    simp only [List.length_append]
    have hk := decimal_length_mono
      (show (decimal x).sum ≤ x by simpa [decimal] using Nat.digit_sum_le 10 x)
    have hL := (congrArg List.length hp_eq).trans List.length_append
    have : p.length ≤ r.length + (decimal x).length := by omega
    refine ⟨by simp [hflat, hp_eq], by omega,
      by simp [Option.or_eq_some_iff, hr_head, decimal_head_ne_zero], fun d hd => ?_, fun y hy => ?_⟩
    · rcases List.mem_append.mp hd with h | h
      exacts [hp_lt d (by simp [hp_eq, h]), decimal_lt_ten x d h]
    · rcases List.mem_append.mp hy with h | h
      · exact (hxs_len y h).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      · rw [List.mem_singleton.mp h]
        have : 1 + (r.length + (decimal x).length - 1) * 9 ≤
            10 ^ (r.length + (decimal x).length - 1) :=
          one_add_le_pow_of_two_add_nonneg (Nat.zero_le _) _
        omega
