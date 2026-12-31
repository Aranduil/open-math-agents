import OMAStatements.S_oeis_a328544
import Mathlib

open OMA.S_oeis_a328544

set_option maxRecDepth 100000 in
private lemma small_case : ∀ k < 1000, (∀ d ∈ dec k, List.IsInfix (dec k) (dec (k * d))) →
    k = 0 ∨ k = 1 ∨ k = 5 ∨ k = 6 ∨ k = 11 ∨ k = 111 := by decide +kernel

private lemma dec_pos {k : ℕ} (hk : k ≠ 0) : dec k = (Nat.digits 10 k).reverse := by simp [dec, hk]

private lemma big_case {k : ℕ} (hg : good k) (hk : 1000 ≤ k) : ∀ d ∈ Nat.digits 10 k, d = 1 := by
  have hk0 : k ≠ 0 := by omega
  have h0 : 0 ∉ Nat.digits 10 k := fun h0 => by
    have hi := hg 0 (by rw [dec_pos hk0]; exact List.mem_reverse.2 h0)
    rw [Nat.mul_zero] at hi
    have hl := hi.length_le; rw [dec_pos hk0, List.length_reverse] at hl; simp [dec] at hl
    have := Nat.lt_base_pow_length_digits (b := 10) (m := k) (by norm_num)
    have : (10 : ℕ) ^ (Nat.digits 10 k).length ≤ 10 ^ 1 := Nat.pow_le_pow_right (by norm_num) hl
    omega
  intro d hd; by_contra hne
  have hd0 : d ≠ 0 := by rintro rfl; exact h0 hd
  have hd9 : d < 10 := Nat.digits_lt_base (by norm_num) hd
  have hi := hg d (by rw [dec_pos hk0]; exact List.mem_reverse.2 hd)
  rw [dec_pos hk0, dec_pos (Nat.mul_ne_zero hk0 hd0), List.reverse_infix] at hi
  obtain ⟨s, t, hst⟩ := hi; rw [List.append_assoc] at hst
  have hval := congrArg (Nat.ofDigits 10) hst
  rw [Nat.ofDigits_digits, Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_digits] at hval
  set L := (Nat.digits 10 k).length
  have hkL : k < 10 ^ L := Nat.lt_base_pow_length_digits (by norm_num)
  have hL4 : 4 ≤ L := by
    by_contra hL3; have : (10 : ℕ) ^ L ≤ 10 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
  have hs : s.length = 0 := by
    by_contra hs
    have h10 : 10 ≤ 10 ^ s.length := (by norm_num : 10 = 10 ^ 1) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 10 * k ≤ 10 ^ s.length * (k + 10 ^ L * Nat.ofDigits 10 t) :=
      (Nat.mul_le_mul_right k h10).trans (Nat.mul_le_mul_left _ (by omega))
    have : k * d ≤ k * 9 := Nat.mul_le_mul_left _ (by omega); omega
  obtain rfl : s = [] := List.length_eq_zero_iff.1 hs
  simp only [List.length_nil, pow_zero, one_mul, Nat.ofDigits_nil, zero_add] at hval
  obtain ⟨q, hq⟩ : 10000 ∣ 10 ^ L := by simpa using Nat.pow_dvd_pow 10 hL4
  have hkey : k * d = k + 10000 * (q * Nat.ofDigits 10 t) := by rw [← hval, hq]; ring
  have hk10 : k % 10 = 0 := by interval_cases d <;> omega
  exact h0 (by rw [Nat.digits_def' (by norm_num) (by omega), hk10]; exact List.mem_cons_self)

theorem OMA.solution : type_of% @OMA.S_oeis_a328544.main := fun k => by
  constructor
  · intro hg; by_cases hk : k < 1000
    · rcases small_case k hk hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exacts [⟨1, by norm_num, by decide⟩, ⟨2, by norm_num, by decide⟩, ⟨3, by norm_num, by decide⟩]
    · refine .inr (.inr (.inr ⟨(Nat.digits 10 k).length, List.length_pos_iff.2 (Nat.digits_ne_nil_iff_ne_zero.2 (by omega)), ?_⟩))
      unfold repunit; rw [← List.eq_replicate_iff.2 ⟨rfl, big_case hg (by omega)⟩, Nat.ofDigits_digits]
  · rintro (rfl | rfl | rfl | ⟨m, hm, rfl⟩)
    · unfold good; decide
    · unfold good; decide
    · unfold good; decide
    · have hdg : Nat.digits 10 (repunit m) = List.replicate m 1 := by
        unfold repunit
        exact Nat.digits_ofDigits 10 (by norm_num) (List.replicate m 1)
          (fun x hx => by rw [List.eq_of_mem_replicate hx]; norm_num)
          (fun _ => by rw [List.getLast_replicate]; norm_num)
      have hne : repunit m ≠ 0 := fun h => by
        have := congrArg List.length hdg; rw [h, Nat.digits_zero] at this; simp at this; omega
      intro d hd; rw [dec_pos hne, List.mem_reverse, hdg] at hd; rw [List.eq_of_mem_replicate hd, Nat.mul_one]
