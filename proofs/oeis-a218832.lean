import OMAStatements.S_oeis_a218832
import Mathlib

namespace OMA.P218832
open OMA.S_oeis_a218832 Finset PowerSeries

def S (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 m ×ˢ Icc 1 m ×ˢ Icc 1 m).filter fun p => p.1 + p.2.1 + 2 * p.2.2 = m

lemma a_eq (n : ℕ) : a n = (S (n ^ 2)).card := by
  unfold a
  rw [show {p : ℕ × ℕ × ℕ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + 2 * p.2.2 = n ^ 2} =
    ↑(S (n ^ 2)) by ext ⟨x, y, z⟩; simp [S]; omega, Set.ncard_coe_finset]

lemma card_step (m : ℕ) (hm : 1 ≤ m) : (S (m + 2)).card = (S m).card + (m - 1) := by
  rw [← card_filter_add_card_filter_not (fun p : ℕ × ℕ × ℕ => p.2.2 = 1), add_comm]
  congr 1
  · refine card_nbij' (fun p => (p.1, p.2.1, p.2.2 - 1)) (fun p => (p.1, p.2.1, p.2.2 + 1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [mem_coe, S, mem_filter, mem_product, mem_Icc] at hp ⊢; omega
    · intro p hp; simp only [mem_coe, S, mem_filter, mem_product, mem_Icc] at hp ⊢; omega
    · intro p hp; simp only [mem_coe, S, mem_filter, mem_product, mem_Icc] at hp; ext <;> simp; omega
    · intro p _; simp
  · rw [show m - 1 = (Icc 1 (m - 1)).card by simp]
    refine card_nbij' (fun p => p.1) (fun x => (x, m - x, 1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [mem_coe, S, mem_filter, mem_product, mem_Icc] at hp ⊢; omega
    · intro x hx; simp only [mem_coe, S, mem_filter, mem_product, mem_Icc, and_true] at hx ⊢; omega
    · intro p hp; simp only [mem_coe, S, mem_filter, mem_product, mem_Icc] at hp; ext <;> simp <;> omega
    · intro x _; simp

lemma key (m : ℕ) (hm : 1 ≤ m) :
    8 * ((S m).card : ℤ) = 2 * (m : ℤ) ^ 2 - 8 * m + 7 + (-1) ^ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | _ | k
    · omega
    · rw [show (S 1).card = 0 by decide]; norm_num
    · rw [show (S 2).card = 0 by decide]; norm_num
    · have h := ih (k + 1) (by omega) (by omega)
      rw [show k + 1 + 1 + 1 = (k + 1) + 2 by ring, card_step (k + 1) (by omega),
        show k + 1 - 1 = k by omega]
      push_cast at h ⊢; linear_combination h

lemma closed (n : ℕ) (hn : 1 ≤ n) :
    8 * (a n : ℤ) = 7 + (-1) ^ n - 8 * (n : ℤ) ^ 2 + 2 * (n : ℤ) ^ 4 := by
  have hp : (-1 : ℤ) ^ (n ^ 2) = (-1) ^ n := by
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow, (Nat.even_pow.2 ⟨h, two_ne_zero⟩).neg_one_pow]
    · rw [h.neg_one_pow, h.pow.neg_one_pow]
  rw [a_eq, key (n ^ 2) (Nat.one_le_pow _ _ hn), hp]; push_cast; ring

end OMA.P218832

open OMA.S_oeis_a218832 OMA.P218832 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a218832.main := by
  have q (n : ℕ) (hn : 1 ≤ n) :
      (a n : ℚ) = (7 + (-1)^n - 8 * (n : ℚ)^2 + 2 * (n : ℚ)^4) / 8 := by
    have h := closed n hn
    qify at h
    linarith
  refine ⟨q, ?_⟩
  have z : a 0 = 0 := by rw [a_eq]; decide
  ring_nf
  ext (_ | _ | _ | _ | _ | _ | _ | m) <;>
    simp [← map_ofNat C, -eq_intCast, coeff_X_pow_mul', coeff_X_pow, coeff_succ_X_mul, coeff_X, z] <;>
    qify <;> simp (disch := omega) [q, pow_add] <;> ring
