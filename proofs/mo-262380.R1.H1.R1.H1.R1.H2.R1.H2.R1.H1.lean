import OMAReductions.R_mo_262380_R1_H1_R1_H1_R1_H2_R1_H2_R1
-- Credit: @Qwert-ly

open Finset Polynomial

namespace PrefixMask

def rot (p k x : ℕ) : ℕ := ((x <<< k) % (1 <<< p)) ^^^ (x >>> (p-k))

def nextP (p j x : ℕ) := rot p 1 x ^^^ rot p ((2*j+1)%p) x

-- A prefix passes when its mask changes under a one-place rotation.
def check (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n+1, j, x, s =>
    let a := s ^^^ x
    (a != rot p 1 a) && check p n (j+1) (nextP p j x) a

def good (p : ℕ) := check p (p-4) 1 1 0

noncomputable section

abbrev P := Polynomial (ZMod 2)

def rep (p x : ℕ) : P :=
  ∑ i ∈ range p, if x.testBit i then X ^ i else 0

def modulus (p : ℕ) : P := X ^ p - 1

abbrev reduce (p : ℕ) := AdjoinRoot.mk (modulus p)

def val (p x : ℕ) := reduce p (rep p x)

variable {p x y k : ℕ}

theorem rep_coeff (hx : x < 2 ^ p) (i : ℕ) :
    (rep p x).coeff i = if x.testBit i then 1 else 0 := by
  unfold rep
  rw [finsetSum_coeff]
  by_cases h : i < p
  · rw [sum_eq_single_of_mem i (mem_range.mpr h)]
    · split <;> simp [coeff_X_pow]
    · intro j _ hj
      split <;> simp [coeff_X_pow, Ne.symm hj]
  · have hz := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt h)))
    rw [hz, if_neg (by decide)]
    apply sum_eq_zero
    intro j hj
    have hij : i ≠ j := ne_of_gt ((mem_range.mp hj).trans_le (le_of_not_gt h))
    split <;> simp [coeff_X_pow, hij]

theorem rep_degree (hx : x < 2 ^ p) : (rep p x).degree < (p : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  have hz := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hi))
  simp [rep_coeff hx, hz]

theorem val_inj (hp : 0 < p) (hx : x < 2 ^ p) (hy : y < 2 ^ p)
    (h : val p x = val p y) : x = y := by
  have hd : modulus p ∣ rep p x - rep p y := AdjoinRoot.mk_eq_mk.mp h
  have he : rep p x = rep p y := by
    by_contra hn
    have hl := degree_le_of_dvd hd (sub_ne_zero.mpr hn)
    have hm : (modulus p).degree = (p : WithBot ℕ) := by
      simpa [modulus] using degree_X_pow_sub_C hp (1 : ZMod 2)
    rw [hm] at hl
    exact (not_lt_of_ge hl) ((degree_sub_le _ _).trans_lt (max_lt (rep_degree hx) (rep_degree hy)))
  apply Nat.eq_of_testBit_eq
  intro i
  have he' := congrArg (fun f : P => f.coeff i) he
  simp only [rep_coeff hx, rep_coeff hy] at he'
  cases hxi : x.testBit i <;> cases hyi : y.testBit i <;> simp_all

theorem val_xor (p x y : ℕ) : val p (x ^^^ y) = val p x + val p y := by
  unfold val
  rw [← map_add]
  congr 1
  unfold rep
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> simp [CharTwo.add_self_eq_zero]

theorem val_one (hp : 0 < p) : val p 1 = 1 := by
  have he : rep p 1 = 1 := by
    ext i
    rw [rep_coeff (Nat.one_lt_two_pow hp.ne'), coeff_one]
    have ht : Nat.testBit 1 i = decide (0 = i) := Nat.testBit_two_pow (n := 0)
    simp [ht, eq_comm]
  simp [val, he]

theorem val_zero (p : ℕ) : val p 0 = 0 := by
  simp [val, rep]

theorem pow_p (p : ℕ) : (reduce p X) ^ p = 1 := by
  apply sub_eq_zero.mp
  rw [← map_pow, ← map_one (reduce p), ← map_sub]
  exact AdjoinRoot.mk_self

theorem rot_lt (hx : x < 2 ^ p) (k : ℕ) : rot p k x < 2 ^ p := by
  unfold rot
  rw [Nat.one_shiftLeft]
  exact Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos p))
    ((Nat.shiftRight_le _ _).trans_lt hx)

theorem val_split (p x k : ℕ) (hk : k ≤ p) :
    val p x =
      (∑ i ∈ range k, if x.testBit i then reduce p X ^ i else 0) +
      ∑ i ∈ range (p-k), if x.testBit (k+i) then reduce p X ^ (k+i) else 0 := by
  unfold val rep
  simp only [map_sum, apply_ite (reduce p), map_pow, map_zero]
  exact (congrArg (fun n => ∑ i ∈ range n, if x.testBit i then reduce p X ^ i else 0)
    (Nat.add_sub_of_le hk).symm).trans (sum_range_add _ _ _)

theorem val_rot (hx : x < 2 ^ p) (hk : k ≤ p) :
    val p (rot p k x) = reduce p X ^ k * val p x := by
  rw [val_split p _ k hk, val_split p x (p-k) (Nat.sub_le ..),
    Nat.sub_sub_self hk, mul_add, mul_sum, mul_sum, add_comm]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hz := Nat.testBit_lt_two_pow (hx.trans_le
      (Nat.pow_le_pow_right (by decide) (show p ≤ p-k+(k+i) by omega)))
    simp [rot, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, show k+i < p by omega, hz, pow_add]
  · apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have ht : (rot p k x).testBit i = x.testBit (p-k+i) := by
      simp [rot, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.not_le.mpr hi']
    rw [ht]
    split
    · rw [← pow_add, ← add_assoc, Nat.add_sub_of_le hk, pow_add, pow_p, one_mul]
    · rw [mul_zero]

def factor (j : ℕ) : P := X * (1 + X ^ j) ^ 2

def term (n : ℕ) : P := ∏ j ∈ Icc 1 n, factor j

def total (t : ℕ) : P := ∑ n ∈ range t, term n

theorem val_next (hp : 0 < p) (hx : x < 2 ^ p) (j : ℕ) :
    val p (nextP p j x) = val p x * reduce p (factor j) := by
  have hpow (m : ℕ) : reduce p X ^ (m % p) = reduce p X ^ m := by
    calc
      _ = reduce p X ^ (m % p + p * (m / p)) := by
        rw [pow_add, pow_mul, pow_p, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  have hf : factor j = X + X ^ (2*j+1) := by
    unfold factor
    rw [CharTwo.add_sq, one_pow, mul_add, mul_one, pow_succ X (2*j), mul_comm 2 j,
      pow_mul, mul_comm X]
  unfold nextP
  rw [val_xor, val_rot hx hp, val_rot hx (Nat.mod_lt _ hp).le,
    hpow, pow_one, hf, map_add, map_pow, ← add_mul, mul_comm]

-- At index n, x encodes the product through n and s the sum up to but excluding n.
theorem check_sound {t : ℕ} (hp : 0 < p) (count n x s : ℕ)
    (hx : x < 2 ^ p) (hs : s < 2 ^ p)
    (ht : val p x = reduce p (term n)) (ha : val p s = reduce p (total n))
    (hc : check p count (n+1) x s = true) (hl : n < t) (hu : t ≤ n+count) :
    reduce p X * reduce p (total t) ≠ reduce p (total t) := by
  induction count generalizing n x s with
  | zero => omega
  | succ count ih =>
    rw [check, Bool.and_eq_true] at hc
    have hb := Nat.xor_lt_two_pow hs hx
    have hsum : val p (s ^^^ x) = reduce p (total (n+1)) := by
      rw [val_xor, ha, ht, ← map_add]
      unfold total
      rw [sum_range_succ]
    by_cases h : t = n+1
    · subst t
      rw [← hsum, ← pow_one (reduce p X), ← val_rot hb hp]
      intro he
      exact (bne_iff_ne.mp hc.1) (val_inj hp hb (rot_lt hb 1) he.symm)
    · apply ih (n+1) (nextP p (n+1) x) (s ^^^ x) _ hb _ hsum hc.2 (by omega) (by omega)
      · exact Nat.xor_lt_two_pow (rot_lt hx _) (rot_lt hx _)
      · rw [val_next hp hx, ht, ← map_mul]
        unfold term
        rw [prod_Icc_succ_top (by omega : 1 ≤ n+1)]

-- If the cyclotomic divides the prefix, multiplying by X - 1 kills it modulo X^p - 1.
theorem excludes {t : ℕ} (hp : p.Prime) (hg : good p = true) (hl : 0 < t)
    (hu : t + 4 ≤ p) : ¬ (cyclotomic p (ZMod 2)) ^ 2 ∣ total t := by
  have ht : val p 1 = reduce p (term 0) := by
    simp [val_one hp.pos, term]
  have ha : val p 0 = reduce p (total 0) := by simp [total, val_zero]
  have hn := check_sound hp.pos (p-4) 0 1 0 (Nat.one_lt_two_pow hp.ne_zero)
    (Nat.two_pow_pos p) ht ha hg hl (by omega)
  intro hd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := dvd_trans (dvd_pow_self (cyclotomic p (ZMod 2)) (by decide : 2 ≠ 0)) hd
  apply hn
  apply sub_eq_zero.mp
  rw [← map_mul, ← map_sub, ← sub_one_mul, hq, ← mul_assoc, cyclotomic_prime,
    mul_geom_sum, map_mul]
  change reduce p (modulus p) * reduce p q = 0
  rw [show reduce p (modulus p) = 0 from AdjoinRoot.mk_self, zero_mul]

end

variable {p : ℕ}

-- A small proper divisor lets us skip a composite without testing its prefixes.
def batch (l n : ℕ) : Bool :=
  (List.range' l n).all fun p =>
    [2, 3, 5, 7, 11, 13, 17, 19, 23].any (fun d => p % d == 0) || good p

theorem batch_good {l n : ℕ} (hb : batch l n = true)
    (hl : l ≤ p) (hu : p < l+n) (hp : p.Prime) (h : 300 < p) : good p = true := by
  have ht := List.all_eq_true.mp hb p (List.mem_range'_1.mpr ⟨hl, hu⟩)
  rcases Bool.or_eq_true_iff.mp ht with hd | hg
  · obtain ⟨d, hm, he⟩ := List.any_eq_true.mp hd
    have hf := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero (eq_of_beq he))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  · exact hg

theorem batch301 : batch 301 50 = true := by decide +kernel
theorem batch351 : batch 351 50 = true := by decide +kernel
theorem batch401 : batch 401 50 = true := by decide +kernel
theorem batch451 : batch 451 50 = true := by decide +kernel
theorem batch501 : batch 501 50 = true := by decide +kernel
theorem batch551 : batch 551 50 = true := by decide +kernel

theorem all_good (hl : 300 < p) (hu : p ≤ 600) (hp : p.Prime) : good p = true := by
  by_cases h301 : p < 351
  · exact batch_good batch301 (by omega) h301 hp hl
  by_cases h351 : p < 401
  · exact batch_good batch351 (by omega) h351 hp hl
  by_cases h401 : p < 451
  · exact batch_good batch401 (by omega) h401 hp hl
  by_cases h451 : p < 501
  · exact batch_good batch451 (by omega) h451 hp hl
  by_cases h501 : p < 551
  · exact batch_good batch501 (by omega) h501 hp hl
  exact batch_good batch551 (by omega) (by omega) hp hl

end PrefixMask

theorem OMA.solution : OMA.R_mo_262380_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p t hlo hhi hp _ ht hu _ _
  exact PrefixMask.excludes hp (PrefixMask.all_good hlo hhi hp) (by omega) hu
