import OMAStatements.S_oeis_a059894
import Mathlib
open Nat (log ofDigits ofDigits_append ofDigits_singleton)
open List

namespace R059894
open OMA.S_oeis_a059894

def M (n : ℕ) : List ℕ := (((Nat.digits 2 n).dropLast).map (1 - ·)).reverse

lemma lenM {n : ℕ} (hn : n ≠ 0) : (M n).length = log 2 n := by
  simp [M, Nat.length_digits 2 n (by decide) hn]

lemma M_step {n x : ℕ} (hn : n ≠ 0) (hx : x < 2) : M (2 * n + x) = M n ++ [1 - x] := by
  unfold M
  rw [show 2 * n + x = x + 2 * n by ring, Nat.digits_add 2 (by decide) x n hx (Or.inr hn),
    dropLast_cons_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.2 hn), map_cons, reverse_cons]

lemma a_split {n : ℕ} (hn : n ≠ 0) : a n = ofDigits 2 (M n) + 2 ^ log 2 n := by
  show ofDigits 2 (M n ++ [1]) = _
  rw [ofDigits_append, lenM hn, ofDigits_singleton, mul_one]

lemma a_step {n x : ℕ} (hn : n ≠ 0) (hx : x < 2) :
    a (2 * n + x) = ofDigits 2 (M n) + 2 ^ log 2 n * (1 - x) + 2 ^ (log 2 n + 1) := by
  show ofDigits 2 (M (2 * n + x) ++ [1]) = _
  rw [M_step hn hx, ofDigits_append, ofDigits_append, length_append,
    lenM hn, ofDigits_singleton, ofDigits_singleton, length_singleton, mul_one]

lemma pair : ∀ D : List ℕ, (∀ d ∈ D, d < 2) →
    ofDigits 2 D + ofDigits 2 (D.map (1 - ·)) + 1 = 2 ^ D.length ∧
      (D.map (1 - ·)).sum = D.count 0
  | [], _ => by simp [ofDigits]
  | d :: D, hD => by
    have hd : d < 2 := hD d (mem_cons_self ..)
    obtain ⟨h1, h2⟩ := pair D fun e he => hD e (mem_cons_of_mem d he)
    simp only [map_cons, Nat.ofDigits_cons, length_cons, sum_cons, count_cons]
    exact ⟨by rw [pow_succ, ← h1]; omega, by rw [h2]; interval_cases d <;> simp <;> omega⟩

lemma wt_bits (L : List ℕ) (hL : ∀ l ∈ L, l < 2) : wt (ofDigits 2 (L ++ [1])) = L.sum + 1 := by
  unfold wt
  rw [Nat.digits_ofDigits 2 (by decide) _ (fun l hl => by
    rcases mem_append.1 hl with h | h; exact hL l h; simp at h; omega) (by simp),
    sum_append, sum_singleton]

end R059894

open OMA.S_oeis_a059894 R059894 in
theorem OMA.solution : type_of% @OMA.S_oeis_a059894.main := by
  refine ⟨by rw [a_split one_ne_zero]; unfold M; rw [Nat.digits_of_lt 2 1 one_ne_zero one_lt_two]; simp,
    fun n hn => ⟨?_, ?_⟩, fun n hn => ?_⟩
  · have h := a_step (n := n) (x := 0) (by omega) (by decide)
    simp only [add_zero, Nat.sub_zero, mul_one] at h
    rw [h, a_split (by omega)]
  · rw [a_step (n := n) (x := 1) (by omega) (by decide), a_split (by omega), pow_succ]; simp; ring
  · have hn0 : n ≠ 0 := by omega
    have hne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 hn0
    have hl : (Nat.digits 2 n).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 2 hn0
    have hlt : (Nat.digits 2 n).getLast hne < 2 := Nat.digits_lt_base (by decide) (getLast_mem hne)
    have hsplit : Nat.digits 2 n = (Nat.digits 2 n).dropLast ++ [1] := by
      have := dropLast_concat_getLast hne; rw [show (Nat.digits 2 n).getLast hne = 1 by omega] at this
      exact this.symm
    have hM : M n = ((Nat.digits 2 n).dropLast.map (1 - ·)).reverse := rfl
    generalize (Nat.digits 2 n).dropLast = D at hsplit hM
    have hDb : ∀ d ∈ D, d < 2 := fun d hd =>
      Nat.digits_lt_base (by decide) (hsplit ▸ mem_append_left _ hd)
    have hlen : D.length = log 2 n := by
      have := congrArg length hsplit
      rw [length_append, length_singleton, Nat.length_digits 2 n (by decide) hn0] at this; omega
    obtain ⟨p1, p2⟩ := pair D hDb; rw [hlen] at p1
    have hnD : n = ofDigits 2 D + 2 ^ log 2 n := by
      have := Nat.ofDigits_digits 2 n
      rw [hsplit, ofDigits_append, hlen, ofDigits_singleton, mul_one] at this; omega
    have hrev : rev n = ofDigits 2 (D.map (1 - ·) ++ [1]) := by
      rw [ofDigits_append, length_map, hlen, ofDigits_singleton, mul_one]
      unfold rev; rw [pow_succ]; omega
    have bm : ∀ l ∈ D.map (1 - ·), l < 2 := fun l hl => by obtain ⟨b, _, rfl⟩ := mem_map.1 hl; omega
    refine ⟨?_, ?_⟩
    · show wt (ofDigits 2 (M n ++ [1])) = _
      rw [hM, hrev, wt_bits _ (fun l hl => bm l (mem_reverse.1 hl)), wt_bits _ bm, sum_reverse]
    · rw [hrev, wt_bits _ bm, p2]; unfold zeros; rw [hsplit, count_append]; simp
