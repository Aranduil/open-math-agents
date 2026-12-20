import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R2.H2.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R2.H2.R2
-- Credit: @muhuuh
-- Each odd prime q of c contributes an even factor 1 + q^e to the first product, and each p ∈ S (an odd
-- prime) an even factor 1 + p to the second. So 2^(ω(c) + |S|) divides the left side of the balance,
-- which is 2^(a+1) times the odd number c · ∏ p.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H2_R2.H3 := by
  intro c a S hc ha hS heq
  have h (p) (hp : p ∈ S) : p % 2 = 1 := (hS p hp).1.eq_two_or_odd.resolve_left fun h =>
    (hS p hp).2 (h ▸ (dvd_pow_self 2 (by omega : a ≠ 0)).mul_right c)
  have := mul_dvd_mul ((Finset.prod_dvd_prod_of_dvd (fun _ => 2)
      (fun p => 1 + p ^ (2 ^ a * c).factorization p) fun q hq =>
      (odd_one.add_odd (hc.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)).pow).two_dvd).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (dvd_mul_left c (2 ^ a))
      (mul_ne_zero (by positivity) hc.pos.ne'))))
    (Finset.prod_dvd_prod_of_dvd (fun _ => 2) (fun p => 1 + p) fun p hp => by
      have := h p hp
      omega)
  rw [heq, Finset.prod_const, Finset.prod_const, ← pow_add, show 2 * (2 ^ a * c) * ∏ p ∈ S, p =
    2 ^ (a + 1) * (c * ∏ p ∈ S, p) by ring] at this
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (((Nat.coprime_two_left.2 hc).mul_right
    (Nat.Coprime.prod_right fun p hp => Nat.coprime_two_left.2
      (Nat.odd_iff.2 (h p hp)))).pow_left _ |>.dvd_of_dvd_mul_right this)
