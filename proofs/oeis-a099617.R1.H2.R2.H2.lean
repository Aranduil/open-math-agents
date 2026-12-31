import OMAReductions.R_oeis_a099617_R1_H2_R2

-- Credit: @thematthewdunlop-cpu

/-!
A cubic test for every odd-index multiple of an odd prime.
The binomial theorem makes each p-term block affine in its shift.
Reflection identifies shifts -1 and 0, so it is constant. Euler's
theorem modulo p² then gives affine dependence on the cofactor.
-/

section
open Finset

variable {R : Type*} [CommRing R] {p n : ℕ}

private lemma collapse (op : Odd p) (hn : Odd n) (hn3 : 3 ≤ n) (h2 : (n : R) * (2*p)^2 = 0)
    (h3 : (2 * (p : R))^3 = 0) :
    (∑ j ∈ range (p^3), (-1 : R)^j * (2*j)^n) = ∑ j ∈ range p, (-1 : R)^j * (2*j)^n := by
  have b (x t : R) : (x + t*(2*p))^n = x^n + n*(t*(2*p))*x^(n-1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn3
    have hc : ((d+3).choose 2 : R) * (2*p)^2 = 0 := by
      rw [Nat.choose_two_right, Nat.mul_div_assoc _ (hn.tsub_odd odd_one).two_dvd, Nat.cast_mul,
        mul_right_comm, h2, zero_mul]
    rw [add_comm, add_pow, sum_range_succ', sum_range_succ', sum_range_succ', sum_eq_zero fun i _ => by
      rw [mul_pow, pow_eq_zero_of_le (Nat.le_add_left 3 i) h3]; simp]
    simp
    linear_combination t^2 * x^(d+1) * hc
  have hr : (∑ j ∈ range (p+1), (-1 : R)^j * (2*j - 2*p)^n) =
      ∑ j ∈ range (p+1), (-1 : R)^j * (2*j)^n := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range_succ_iff.mp hj
    rw [Nat.add_sub_cancel, Nat.cast_sub hj,
      neg_one_pow_congr ((Nat.even_sub hj).trans Nat.even_add.symm), pow_add, op.neg_one_pow,
      mul_sub, sub_sub_cancel_left, hn.neg_pow]
    ring
  simp [sum_range_succ, hn.pos.ne', pow_eq_zero_of_le hn3 h3] at hr
  have e (t : R) : (∑ j ∈ range p, (-1 : R)^j * (2*j + t*(2*p))^n) =
      ∑ j ∈ range p, (-1 : R)^j * (2*j)^n := by
    have a (x : R) : (x + t*(2*p))^n = x^n + t*(x^n - (x - 2*p)^n) := by
      rw [b, show x - 2*p = x + -1*(2*p) by ring, b]; ring
    simp [a, mul_add, mul_sub, mul_left_comm _ t, sum_add_distrib, sum_sub_distrib, ← mul_sum, hr]
  have hs (k : ℕ) : (∑ j ∈ range (k*p), (-1 : R)^j * (2*j)^n) =
      (∑ t ∈ range k, (-1 : R)^t) * ∑ j ∈ range p, (-1 : R)^j * (2*j)^n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ _ k, add_mul]
      congr 1
      rw [← e k, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [pow_add, pow_mul', op.neg_one_pow]
      push_cast
      ring
  rw [pow_succ, hs]
  simp [Nat.even_pow, Nat.not_even_iff_odd.2 op]

private lemma lin (y z : R) (h : z * (y-1)^2 = 0) (t : ℕ) : z * y^t = z + t * (z*y - z) := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, Nat.cast_succ]; linear_combination y * ih + (t : R) * h

theorem OMA.solution : OMA.R_oeis_a099617_R1_H2_R2.H2 := by
  intro p m hp op om
  have hp3 : 3 ≤ p := hp.two_le.lt_of_ne' fun h => by simp [h, Nat.odd_iff] at op
  have hr := (om.mod_even (op.tsub_odd odd_one)).pos
  have c : (p : ZMod (p^3))^3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  dsimp only
  rw [collapse op (op.mul om) (hp3.trans (Nat.le_mul_of_pos_right p om.pos))
    (by push_cast; linear_combination 4 * (m : ZMod (p^3)) * c)
    (by rw [mul_pow, c, mul_zero]), ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have e (a : ℕ) : (a : ZMod (p^3))^(p*(m%(p-1))) * ((a : ZMod (p^3))^(p*(p-1)) - 1)^2 = 0 := by
    by_cases ha : p ∣ a
    · obtain ⟨q, rfl⟩ := ha
      simp [mul_pow, pow_eq_zero_of_le (hp3.trans (Nat.le_mul_of_pos_right p hr)) c]
    · have h := (Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.mpr ha).symm.pow_right 2)).symm.dvd
      simp [Nat.totient_prime_pow hp two_pos] at h
      obtain ⟨d, hd⟩ := map_dvd (Int.castRingHom (ZMod (p^3))) h
      simp at hd
      rw [hd]
      linear_combination (a : ZMod (p^3))^(p*(m%(p-1))) * p * d^2 * c
  have f := e (2*j)
  push_cast at f
  conv_lhs => rw [← Nat.mod_add_div m (p-1), mul_add p, ← mul_assoc, pow_add, pow_mul _ (p*(p-1))]
  rw [lin _ _ f, mul_add p _ (p-1), pow_add]
  ring

end
