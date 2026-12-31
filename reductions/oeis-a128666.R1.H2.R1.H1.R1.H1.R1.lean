import OMAReductions.R_oeis_a128666_R1_H2_R1_H1_R1

-- Reduction oeis-a128666.R1.H2.R1.H1.R1.H1.R1 of step oeis-a128666.R1.H2.R1.H1.R1.H1
-- Credit: @oneski

/-!
# Generalized Wilson primes, orders 8 to 28

We prove 15 of the 21 orders using the primes recorded at
https://oeis.org/A128666 . The largest witness is 13151527.
Products of consecutive integers are computed by binary splitting
with leaves of size 32, pairing factors from the two ends.

For the remaining six orders we give the exact congruences for the
Wilson quotient, clearing the denominators of the harmonic numbers.
The imported factorial equivalence is LTS Wiki declaration 1020821.
-/

namespace OMA.R_oeis_a128666_R1_H2_R1_H1_R1_H1_R1

-- Orders 8 and 12.
def H1 : Prop :=
  (∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ ((p-1).factorial + 1) * 140 ≡ p * 363 [MOD p*p]) ∧
  (∃ p : ℕ, p.Prime ∧ 12 ≤ p ∧ ((p-1).factorial + 1) * 27720 ≡ p * 83711 [MOD p*p])

-- Orders 14 and 22.
def H2 : Prop :=
  (∃ p : ℕ, p.Prime ∧ 14 ≤ p ∧ ((p-1).factorial + 1) * 360360 ≡ p * 1145993 [MOD p*p]) ∧
  (∃ p : ℕ, p.Prime ∧ 22 ≤ p ∧ ((p-1).factorial + 1) * 5173168 ≡ p * 18858053 [MOD p*p])

-- Orders 23 and 25.
def H3 : Prop :=
  (∃ p : ℕ, p.Prime ∧ 23 ≤ p ∧ ((p-1).factorial + 1) * 5173168 ≡ p * 19093197 [MOD p*p]) ∧
  (∃ p : ℕ, p.Prime ∧ 25 ≤ p ∧ ((p-1).factorial + 1) * 356948592 ≡ p * 1347822955 [MOD p*p])

theorem extend (m a b u v c : ℕ) (hc : c = a+b) (h : a.factorial % m = u)
    (h' : u * (a+1).ascFactorial b % m = v) : c.factorial % m = v := by
  rw [hc]
  rw [← Nat.factorial_mul_ascFactorial]
  have hm : a.factorial ≡ u [MOD m] := by
    rw [← h]
    exact (Nat.mod_modEq _ _).symm
  exact (show (a.factorial * (a+1).ascFactorial b) % m =
      (u * (a+1).ascFactorial b) % m from hm.mul_right _).trans h'

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem advance (m a d u v c : ℕ) (hc : c = a+32*2^d)
    (h : a.factorial % m = u) (h' :
    let box : ℕ → ℕ := fun a =>
      let z := a * (a + 33)
      (((((z + 32) * (z + 62)) * ((z + 90) * (z + 116))) * (((z + 140) * (z + 162)) * ((z + 182) * (z + 200)))) * ((((z + 216) * (z + 230)) * ((z + 242) * (z + 252))) * (((z + 260) * (z + 266)) * ((z + 270) * (z + 272)))))
    let tree : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) box
        (fun i f a => f a * f (a + 32 * 2^i))
    u * tree d a % m = v) : c.factorial % m = v := by
  let box : ℕ → ℕ := fun a =>
    let z := a * (a + 33)
    (((((z + 32) * (z + 62)) * ((z + 90) * (z + 116))) * (((z + 140) * (z + 162)) * ((z + 182) * (z + 200)))) * ((((z + 216) * (z + 230)) * ((z + 242) * (z + 252))) * (((z + 260) * (z + 266)) * ((z + 270) * (z + 272)))))
  let tree : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) box
      (fun i f a => f a * f (a + 32 * 2^i))
  have base (x : ℕ) : box x = (x+1).ascFactorial 32 := by
    norm_num [box, Nat.ascFactorial]
    ring
  have blocks (i x : ℕ) : tree i x = (x+1).ascFactorial (32 * 2^i) := by
    induction i generalizing x with
    | zero =>
      rw [pow_zero, mul_one]
      exact base x
    | succ j ih =>
      change tree j x * tree j (x + 32*2^j) = _
      rw [ih, ih, Nat.add_right_comm x _ 1, Nat.ascFactorial_mul_ascFactorial]
      rw [pow_succ, ← mul_assoc, mul_two]
  change u * tree d a % m = v at h'
  rw [blocks] at h'
  exact extend m a _ u v c hc h h'

theorem of_residue (n p v : ℕ) (hn : 1 ≤ n) (hnp : n ≤ p) (hp : p.Prime)
    (c m : ℕ) (hc : c = p-n) (hm : m = p*p) (h : c.factorial % m = v)
    (hd : (p : ℤ)^2 ∣ ((n-1).factorial : ℤ) * v - (-1 : ℤ)^n) :
    ∃ p : ℕ, p.Prime ∧ n ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^n * ((p-1).choose (n-1) : ℤ)) := by
  refine ⟨p, hp, hnp, (OMA.R_oeis_a128666_R1.factorial_divisibility_iff hn hnp hp).mp ?_⟩
  rw [hc, hm] at h
  have hv : v ≡ (p-n).factorial [MOD p*p] := by rw [← h]; exact Nat.mod_modEq _ _
  have he : (v : ℤ) ≡ ((p-n).factorial : ℤ) [ZMOD (p : ℤ)^2] := by
    rw [pow_two, ← Nat.cast_mul]
    exact Int.natCast_modEq_iff.mpr hv
  apply Int.modEq_iff_dvd.mp
  exact (Int.modEq_iff_dvd.mpr hd).trans (he.mul_left _)

theorem first_order (lin : ℕ → ℕ) (hzero : lin 0 = 0)
    (hnext : ∀ k, lin (k+1) = (k+1)*lin k + k.factorial) {p k : ℕ} (h : k < p) :
    ((-1:ℤ)^k * ((p-1).descFactorial k : ℤ)) ≡ ((k.factorial : ℤ) - p * lin k) [ZMOD (p:ℤ)^2] := by
  induction k with
  | zero => simp [hzero, Nat.descFactorial_zero]
  | succ k ih =>
    have expand : ((-1:ℤ)^(k+1) * ((p-1).descFactorial (k+1) : ℤ)) = ((k:ℤ)+1-p) * ((-1:ℤ)^k * ((p-1).descFactorial k : ℤ)) := by
      rw [Nat.descFactorial_succ, Nat.cast_mul,
        Nat.cast_sub (show k ≤ p-1 by omega), Nat.cast_sub (show 1 ≤ p by omega), pow_succ]
      push_cast
      ring
    rw [expand]
    refine ((ih (by omega)).mul_left _).trans ?_
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(lin k : ℤ), ?_⟩
    rw [hnext, Nat.factorial_succ]
    push_cast
    ring

theorem necessary (lin : ℕ → ℕ) (hzero : lin 0 = 0)
    (hnext : ∀ k, lin (k+1) = (k+1)*lin k + k.factorial) {p k : ℕ} (h : k < p)
    (hd : (p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1:ℤ)^(k+1)*((p-1).choose k : ℤ)) :
    ((p-1).factorial + 1) * k.factorial ≡ p * lin k [MOD p*p] := by
  obtain ⟨w,hw⟩ := (first_order lin hzero hnext h).dvd
  obtain ⟨b,hb⟩ := hd
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hw
  rw [pow_succ] at hb
  apply Int.natCast_modEq_iff.mp
  push_cast
  rw [← pow_two, Int.modEq_iff_dvd]
  refine ⟨-(w + (k.factorial : ℤ)*b), ?_⟩
  linear_combination -hw - (k.factorial : ℤ)*hb


/-- For a prime modulus the congruence used by the computation is exact. -/
theorem criterion (lin : ℕ → ℕ) (hzero : lin 0 = 0)
    (hnext : ∀ k, lin (k+1) = (k+1)*lin k + k.factorial) {p k : ℕ} (h : k < p) (hp : p.Prime) :
    (p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1:ℤ)^(k+1)*((p-1).choose k : ℤ) ↔
      ((p-1).factorial + 1) * k.factorial ≡ p * lin k [MOD p*p] := by
  refine ⟨necessary lin hzero hnext h, fun hd => ?_⟩
  have hc : IsCoprime ((p:ℤ)^2) (k.factorial : ℤ) :=
    (hp.coprime_factorial_of_lt h).isCoprime.pow_left
  apply hc.dvd_of_dvd_mul_right
  obtain ⟨w,hw⟩ := (first_order lin hzero hnext h).dvd
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hw
  have hd' := Int.natCast_modEq_iff.mpr hd
  push_cast at hd'
  rw [← pow_two] at hd'
  obtain ⟨b,hb⟩ := hd'.symm.dvd
  refine ⟨b-w,?_⟩
  rw [pow_succ]
  linear_combination hb - hw

theorem harmonic_iff (k a b c : ℕ) (hb : k.factorial = b*c)
    (ha : Nat.rec (motive := fun _ => ℕ) 0 (fun j v => (j+1)*v + j.factorial) k = a*c) :
    (∃ p : ℕ, p.Prime ∧ k+1 ≤ p ∧
      ((p:ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1:ℤ)^(k+1) * ((p-1).choose k : ℤ))) ↔
    (∃ p : ℕ, p.Prime ∧ k+1 ≤ p ∧ ((p-1).factorial + 1) * b ≡ p * a [MOD p*p]) := by
  let L : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun j v => (j+1)*v + j.factorial)
  change L k = a*c at ha
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  apply and_congr_right
  intro h
  rw [criterion L rfl (fun j => rfl) h hp, hb, ha, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have hc : Nat.Coprime p c :=
    Nat.Coprime.of_dvd_right (by rw [hb]; exact dvd_mul_left _ _) (hp.coprime_factorial_of_lt h)
  exact ⟨Nat.ModEq.cancel_right_of_coprime (hc.mul_left hc), fun e => e.mul_right c⟩

theorem residual_8 :
    (∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^8 * ((p-1).choose (8-1) : ℤ))) ↔
    (∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ ((p-1).factorial + 1) * 140 ≡ p * 363 [MOD p*p]) :=
  harmonic_iff 7 363 140 36 (by decide +kernel) (by decide +kernel)

theorem residual_12 :
    (∃ p : ℕ, p.Prime ∧ 12 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^12 * ((p-1).choose (12-1) : ℤ))) ↔
    (∃ p : ℕ, p.Prime ∧ 12 ≤ p ∧ ((p-1).factorial + 1) * 27720 ≡ p * 83711 [MOD p*p]) :=
  harmonic_iff 11 83711 27720 1440 (by decide +kernel) (by decide +kernel)

theorem residual_14 :
    (∃ p : ℕ, p.Prime ∧ 14 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^14 * ((p-1).choose (14-1) : ℤ))) ↔
    (∃ p : ℕ, p.Prime ∧ 14 ≤ p ∧ ((p-1).factorial + 1) * 360360 ≡ p * 1145993 [MOD p*p]) :=
  harmonic_iff 13 1145993 360360 17280 (by decide +kernel) (by decide +kernel)

theorem residual_22 :
    (∃ p : ℕ, p.Prime ∧ 22 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^22 * ((p-1).choose (22-1) : ℤ))) ↔
    (∃ p : ℕ, p.Prime ∧ 22 ≤ p ∧ ((p-1).factorial + 1) * 5173168 ≡ p * 18858053 [MOD p*p]) :=
  harmonic_iff 21 18858053 5173168 9876142080000 (by decide +kernel) (by decide +kernel)

theorem residual_23 :
    (∃ p : ℕ, p.Prime ∧ 23 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^23 * ((p-1).choose (23-1) : ℤ))) ↔
    (∃ p : ℕ, p.Prime ∧ 23 ≤ p ∧ ((p-1).factorial + 1) * 5173168 ≡ p * 19093197 [MOD p*p]) :=
  harmonic_iff 22 19093197 5173168 217275125760000 (by decide +kernel) (by decide +kernel)

theorem residual_25 :
    (∃ p : ℕ, p.Prime ∧ 25 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^25 * ((p-1).choose (25-1) : ℤ))) ↔
    (∃ p : ℕ, p.Prime ∧ 25 ≤ p ∧ ((p-1).factorial + 1) * 356948592 ≡ p * 1347822955 [MOD p*p]) :=
  harmonic_iff 24 1347822955 356948592 1738201006080000 (by decide +kernel) (by decide +kernel)

-- Order 9, using p = 541.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_9_1 : Nat.factorial 512 % 292681 = 112544 :=
  advance 292681 0 4 1 112544 512 rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_9_2 : Nat.factorial 532 % 292681 = 195999 :=
  extend 292681 512 20 112544 195999 532 rfl fact_9_1 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem order_9 : ∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^9 * ((p-1).choose (9-1) : ℤ)) :=
  of_residue 9 541 195999 (by decide) (by decide) (by norm_num) 532 292681 rfl rfl
    fact_9_2 (by decide +kernel)

-- Order 10, using p = 11.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_10_1 : Nat.factorial 1 % 121 = 1 :=
  extend 121 0 1 1 1 1 rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem order_10 : ∃ p : ℕ, p.Prime ∧ 10 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^10 * ((p-1).choose (10-1) : ℤ)) :=
  of_residue 10 11 1 (by decide) (by decide) (by norm_num) 1 121 rfl rfl
    fact_10_1 (by decide +kernel)

-- Order 11, using p = 17.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_11_1 : Nat.factorial 6 % 289 = 142 :=
  extend 289 0 6 1 142 6 rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem order_11 : ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^11 * ((p-1).choose (11-1) : ℤ)) :=
  of_residue 11 17 142 (by decide) (by decide) (by norm_num) 6 289 rfl rfl
    fact_11_1 (by decide +kernel)

-- Order 13, using p = 13.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem order_13 : ∃ p : ℕ, p.Prime ∧ 13 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^13 * ((p-1).choose (13-1) : ℤ)) :=
  of_residue 13 13 1 (by decide) (by decide) (by norm_num) 0 169 rfl rfl
    (by decide +kernel) (by decide +kernel)

-- Order 15, using p = 349.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_15_1 : Nat.factorial 256 % 121801 = 6615 :=
  advance 121801 0 3 1 6615 256 rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_15_2 : Nat.factorial 320 % 121801 = 102658 :=
  advance 121801 256 1 6615 102658 320 rfl fact_15_1 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_15_3 : Nat.factorial 334 % 121801 = 85200 :=
  extend 121801 320 14 102658 85200 334 rfl fact_15_2 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem order_15 : ∃ p : ℕ, p.Prime ∧ 15 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^15 * ((p-1).choose (15-1) : ℤ)) :=
  of_residue 15 349 85200 (by decide) (by decide) (by norm_num) 334 121801 rfl rfl
    fact_15_3 (by decide +kernel)

-- Order 16, using p = 31.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_16_1 : Nat.factorial 15 % 961 = 1 :=
  extend 961 0 15 1 1 15 rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem order_16 : ∃ p : ℕ, p.Prime ∧ 16 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^16 * ((p-1).choose (16-1) : ℤ)) :=
  of_residue 16 31 1 (by decide) (by decide) (by norm_num) 15 961 rfl rfl
    fact_16_1 (by decide +kernel)

-- Order 17, using p = 61.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_17_1 : Nat.factorial 32 % 3721 = 603 :=
  advance 3721 0 0 1 603 32 rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_17_2 : Nat.factorial 44 % 3721 = 489 :=
  extend 3721 32 12 603 489 44 rfl fact_17_1 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem order_17 : ∃ p : ℕ, p.Prime ∧ 17 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^17 * ((p-1).choose (17-1) : ℤ)) :=
  of_residue 17 61 489 (by decide) (by decide) (by norm_num) 44 3721 rfl rfl
    fact_17_2 (by decide +kernel)

-- Order 18, using p = 13151527.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_1 : Nat.factorial 262144 % 172962662431729 = 90331149092306 :=
  advance 172962662431729 0 13 1 90331149092306 262144 rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_2 : Nat.factorial 524288 % 172962662431729 = 165805228924679 :=
  advance 172962662431729 262144 13 90331149092306 165805228924679 524288 rfl fact_18_1 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_3 : Nat.factorial 786432 % 172962662431729 = 136070488524968 :=
  advance 172962662431729 524288 13 165805228924679 136070488524968 786432 rfl fact_18_2 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_4 : Nat.factorial 1048576 % 172962662431729 = 14735899659259 :=
  advance 172962662431729 786432 13 136070488524968 14735899659259 1048576 rfl fact_18_3 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_5 : Nat.factorial 1310720 % 172962662431729 = 20477910908548 :=
  advance 172962662431729 1048576 13 14735899659259 20477910908548 1310720 rfl fact_18_4 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_6 : Nat.factorial 1572864 % 172962662431729 = 46604160313134 :=
  advance 172962662431729 1310720 13 20477910908548 46604160313134 1572864 rfl fact_18_5 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_7 : Nat.factorial 1835008 % 172962662431729 = 82858031940818 :=
  advance 172962662431729 1572864 13 46604160313134 82858031940818 1835008 rfl fact_18_6 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_8 : Nat.factorial 2097152 % 172962662431729 = 52373146751966 :=
  advance 172962662431729 1835008 13 82858031940818 52373146751966 2097152 rfl fact_18_7 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_9 : Nat.factorial 2359296 % 172962662431729 = 45608523106788 :=
  advance 172962662431729 2097152 13 52373146751966 45608523106788 2359296 rfl fact_18_8 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_10 : Nat.factorial 2621440 % 172962662431729 = 125192407740004 :=
  advance 172962662431729 2359296 13 45608523106788 125192407740004 2621440 rfl fact_18_9 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_11 : Nat.factorial 2883584 % 172962662431729 = 166971018474016 :=
  advance 172962662431729 2621440 13 125192407740004 166971018474016 2883584 rfl fact_18_10 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_12 : Nat.factorial 3145728 % 172962662431729 = 157502491266423 :=
  advance 172962662431729 2883584 13 166971018474016 157502491266423 3145728 rfl fact_18_11 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_13 : Nat.factorial 3407872 % 172962662431729 = 14339997067390 :=
  advance 172962662431729 3145728 13 157502491266423 14339997067390 3407872 rfl fact_18_12 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_14 : Nat.factorial 3670016 % 172962662431729 = 122759967570955 :=
  advance 172962662431729 3407872 13 14339997067390 122759967570955 3670016 rfl fact_18_13 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_15 : Nat.factorial 3932160 % 172962662431729 = 431514866743 :=
  advance 172962662431729 3670016 13 122759967570955 431514866743 3932160 rfl fact_18_14 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_16 : Nat.factorial 4194304 % 172962662431729 = 52414002036073 :=
  advance 172962662431729 3932160 13 431514866743 52414002036073 4194304 rfl fact_18_15 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_17 : Nat.factorial 4456448 % 172962662431729 = 141548501860571 :=
  advance 172962662431729 4194304 13 52414002036073 141548501860571 4456448 rfl fact_18_16 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_18 : Nat.factorial 4718592 % 172962662431729 = 156037904263926 :=
  advance 172962662431729 4456448 13 141548501860571 156037904263926 4718592 rfl fact_18_17 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_19 : Nat.factorial 4980736 % 172962662431729 = 94936621196799 :=
  advance 172962662431729 4718592 13 156037904263926 94936621196799 4980736 rfl fact_18_18 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_20 : Nat.factorial 5242880 % 172962662431729 = 105481492261979 :=
  advance 172962662431729 4980736 13 94936621196799 105481492261979 5242880 rfl fact_18_19 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_21 : Nat.factorial 5505024 % 172962662431729 = 71673588874245 :=
  advance 172962662431729 5242880 13 105481492261979 71673588874245 5505024 rfl fact_18_20 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_22 : Nat.factorial 5767168 % 172962662431729 = 1224286169580 :=
  advance 172962662431729 5505024 13 71673588874245 1224286169580 5767168 rfl fact_18_21 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_23 : Nat.factorial 6029312 % 172962662431729 = 82242878757258 :=
  advance 172962662431729 5767168 13 1224286169580 82242878757258 6029312 rfl fact_18_22 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_24 : Nat.factorial 6291456 % 172962662431729 = 108221696879832 :=
  advance 172962662431729 6029312 13 82242878757258 108221696879832 6291456 rfl fact_18_23 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_25 : Nat.factorial 6553600 % 172962662431729 = 78393858495335 :=
  advance 172962662431729 6291456 13 108221696879832 78393858495335 6553600 rfl fact_18_24 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_26 : Nat.factorial 6815744 % 172962662431729 = 147520575520058 :=
  advance 172962662431729 6553600 13 78393858495335 147520575520058 6815744 rfl fact_18_25 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_27 : Nat.factorial 7077888 % 172962662431729 = 104845044913594 :=
  advance 172962662431729 6815744 13 147520575520058 104845044913594 7077888 rfl fact_18_26 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_28 : Nat.factorial 7340032 % 172962662431729 = 139493871932002 :=
  advance 172962662431729 7077888 13 104845044913594 139493871932002 7340032 rfl fact_18_27 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_29 : Nat.factorial 7602176 % 172962662431729 = 28404991093769 :=
  advance 172962662431729 7340032 13 139493871932002 28404991093769 7602176 rfl fact_18_28 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_30 : Nat.factorial 7864320 % 172962662431729 = 13473704129102 :=
  advance 172962662431729 7602176 13 28404991093769 13473704129102 7864320 rfl fact_18_29 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_31 : Nat.factorial 8126464 % 172962662431729 = 85732543034773 :=
  advance 172962662431729 7864320 13 13473704129102 85732543034773 8126464 rfl fact_18_30 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_32 : Nat.factorial 8388608 % 172962662431729 = 148901406432069 :=
  advance 172962662431729 8126464 13 85732543034773 148901406432069 8388608 rfl fact_18_31 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_33 : Nat.factorial 8650752 % 172962662431729 = 127642061201959 :=
  advance 172962662431729 8388608 13 148901406432069 127642061201959 8650752 rfl fact_18_32 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_34 : Nat.factorial 8912896 % 172962662431729 = 57908256568028 :=
  advance 172962662431729 8650752 13 127642061201959 57908256568028 8912896 rfl fact_18_33 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_35 : Nat.factorial 9175040 % 172962662431729 = 22492515261211 :=
  advance 172962662431729 8912896 13 57908256568028 22492515261211 9175040 rfl fact_18_34 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_36 : Nat.factorial 9437184 % 172962662431729 = 9075921811216 :=
  advance 172962662431729 9175040 13 22492515261211 9075921811216 9437184 rfl fact_18_35 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_37 : Nat.factorial 9699328 % 172962662431729 = 118564354334013 :=
  advance 172962662431729 9437184 13 9075921811216 118564354334013 9699328 rfl fact_18_36 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_38 : Nat.factorial 9961472 % 172962662431729 = 140036992071149 :=
  advance 172962662431729 9699328 13 118564354334013 140036992071149 9961472 rfl fact_18_37 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_39 : Nat.factorial 10223616 % 172962662431729 = 104329257680523 :=
  advance 172962662431729 9961472 13 140036992071149 104329257680523 10223616 rfl fact_18_38 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_40 : Nat.factorial 10485760 % 172962662431729 = 41220412011573 :=
  advance 172962662431729 10223616 13 104329257680523 41220412011573 10485760 rfl fact_18_39 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_41 : Nat.factorial 10747904 % 172962662431729 = 95661959998407 :=
  advance 172962662431729 10485760 13 41220412011573 95661959998407 10747904 rfl fact_18_40 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_42 : Nat.factorial 11010048 % 172962662431729 = 95409439950569 :=
  advance 172962662431729 10747904 13 95661959998407 95409439950569 11010048 rfl fact_18_41 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_43 : Nat.factorial 11272192 % 172962662431729 = 129878360493115 :=
  advance 172962662431729 11010048 13 95409439950569 129878360493115 11272192 rfl fact_18_42 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_44 : Nat.factorial 11534336 % 172962662431729 = 156633878644479 :=
  advance 172962662431729 11272192 13 129878360493115 156633878644479 11534336 rfl fact_18_43 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_45 : Nat.factorial 11796480 % 172962662431729 = 46856800084146 :=
  advance 172962662431729 11534336 13 156633878644479 46856800084146 11796480 rfl fact_18_44 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_46 : Nat.factorial 12058624 % 172962662431729 = 167059775571925 :=
  advance 172962662431729 11796480 13 46856800084146 167059775571925 12058624 rfl fact_18_45 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_47 : Nat.factorial 12320768 % 172962662431729 = 114538193705390 :=
  advance 172962662431729 12058624 13 167059775571925 114538193705390 12320768 rfl fact_18_46 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_48 : Nat.factorial 12582912 % 172962662431729 = 23867363801570 :=
  advance 172962662431729 12320768 13 114538193705390 23867363801570 12582912 rfl fact_18_47 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_49 : Nat.factorial 12845056 % 172962662431729 = 61174848261066 :=
  advance 172962662431729 12582912 13 23867363801570 61174848261066 12845056 rfl fact_18_48 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_50 : Nat.factorial 13107200 % 172962662431729 = 172824554420051 :=
  advance 172962662431729 12845056 13 61174848261066 172824554420051 13107200 rfl fact_18_49 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_51 : Nat.factorial 13139968 % 172962662431729 = 65665776512347 :=
  advance 172962662431729 13107200 10 172824554420051 65665776512347 13139968 rfl fact_18_50 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_52 : Nat.factorial 13148160 % 172962662431729 = 162822876182365 :=
  advance 172962662431729 13139968 8 65665776512347 162822876182365 13148160 rfl fact_18_51 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_53 : Nat.factorial 13150208 % 172962662431729 = 32359527376075 :=
  advance 172962662431729 13148160 6 162822876182365 32359527376075 13150208 rfl fact_18_52 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_54 : Nat.factorial 13151232 % 172962662431729 = 46375726185507 :=
  advance 172962662431729 13150208 5 32359527376075 46375726185507 13151232 rfl fact_18_53 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_55 : Nat.factorial 13151488 % 172962662431729 = 163228764513054 :=
  advance 172962662431729 13151232 3 46375726185507 163228764513054 13151488 rfl fact_18_54 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_18_56 : Nat.factorial 13151509 % 172962662431729 = 102916827478264 :=
  extend 172962662431729 13151488 21 163228764513054 102916827478264 13151509 rfl fact_18_55 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem order_18 : ∃ p : ℕ, p.Prime ∧ 18 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^18 * ((p-1).choose (18-1) : ℤ)) :=
  of_residue 18 13151527 102916827478264 (by decide) (by decide) (by norm_num) 13151509 172962662431729 rfl rfl
    fact_18_56 (by decide +kernel)

-- Order 19, using p = 71.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_19_1 : Nat.factorial 32 % 5041 = 629 :=
  advance 5041 0 0 1 629 32 rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_19_2 : Nat.factorial 52 % 5041 = 1439 :=
  extend 5041 32 20 629 1439 52 rfl fact_19_1 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem order_19 : ∃ p : ℕ, p.Prime ∧ 19 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^19 * ((p-1).choose (19-1) : ℤ)) :=
  of_residue 19 71 1439 (by decide) (by decide) (by norm_num) 52 5041 rfl rfl
    fact_19_2 (by decide +kernel)

-- Order 20, using p = 59.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_20_1 : Nat.factorial 32 % 3481 = 2797 :=
  advance 3481 0 0 1 2797 32 rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_20_2 : Nat.factorial 39 % 3481 = 1562 :=
  extend 3481 32 7 2797 1562 39 rfl fact_20_1 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem order_20 : ∃ p : ℕ, p.Prime ∧ 20 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^20 * ((p-1).choose (20-1) : ℤ)) :=
  of_residue 20 59 1562 (by decide) (by decide) (by norm_num) 39 3481 rfl rfl
    fact_20_2 (by decide +kernel)

-- Order 21, using p = 217369.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_21_1 : Nat.factorial 131072 % 47249282161 = 26946963530 :=
  advance 47249282161 0 12 1 26946963530 131072 rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_21_2 : Nat.factorial 196608 % 47249282161 = 26850064157 :=
  advance 47249282161 131072 11 26946963530 26850064157 196608 rfl fact_21_1 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_21_3 : Nat.factorial 212992 % 47249282161 = 31958045500 :=
  advance 47249282161 196608 9 26850064157 31958045500 212992 rfl fact_21_2 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_21_4 : Nat.factorial 217088 % 47249282161 = 27187862433 :=
  advance 47249282161 212992 7 31958045500 27187862433 217088 rfl fact_21_3 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_21_5 : Nat.factorial 217344 % 47249282161 = 23713069823 :=
  advance 47249282161 217088 3 27187862433 23713069823 217344 rfl fact_21_4 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_21_6 : Nat.factorial 217348 % 47249282161 = 2341055632 :=
  extend 47249282161 217344 4 23713069823 2341055632 217348 rfl fact_21_5 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem order_21 : ∃ p : ℕ, p.Prime ∧ 21 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^21 * ((p-1).choose (21-1) : ℤ)) :=
  of_residue 21 217369 2341055632 (by decide) (by decide) (by norm_num) 217348 47249282161 rfl rfl
    fact_21_6 (by decide +kernel)

-- Order 24, using p = 47.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_24_1 : Nat.factorial 23 % 2209 = 2208 :=
  extend 2209 0 23 1 2208 23 rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem order_24 : ∃ p : ℕ, p.Prime ∧ 24 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^24 * ((p-1).choose (24-1) : ℤ)) :=
  of_residue 24 47 2208 (by decide) (by decide) (by norm_num) 23 2209 rfl rfl
    fact_24_1 (by decide +kernel)

-- Order 26, using p = 97579.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_26_1 : Nat.factorial 65536 % 9521661241 = 6417108940 :=
  advance 9521661241 0 11 1 6417108940 65536 rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_26_2 : Nat.factorial 81920 % 9521661241 = 1376914765 :=
  advance 9521661241 65536 9 6417108940 1376914765 81920 rfl fact_26_1 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_26_3 : Nat.factorial 90112 % 9521661241 = 551457706 :=
  advance 9521661241 81920 8 1376914765 551457706 90112 rfl fact_26_2 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_26_4 : Nat.factorial 94208 % 9521661241 = 5521286104 :=
  advance 9521661241 90112 7 551457706 5521286104 94208 rfl fact_26_3 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_26_5 : Nat.factorial 96256 % 9521661241 = 6134834214 :=
  advance 9521661241 94208 6 5521286104 6134834214 96256 rfl fact_26_4 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_26_6 : Nat.factorial 97280 % 9521661241 = 6905274669 :=
  advance 9521661241 96256 5 6134834214 6905274669 97280 rfl fact_26_5 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_26_7 : Nat.factorial 97536 % 9521661241 = 1909427545 :=
  advance 9521661241 97280 3 6905274669 1909427545 97536 rfl fact_26_6 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_26_8 : Nat.factorial 97553 % 9521661241 = 8153772929 :=
  extend 9521661241 97536 17 1909427545 8153772929 97553 rfl fact_26_7 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem order_26 : ∃ p : ℕ, p.Prime ∧ 26 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^26 * ((p-1).choose (26-1) : ℤ)) :=
  of_residue 26 97579 8153772929 (by decide) (by decide) (by norm_num) 97553 9521661241 rfl rfl
    fact_26_8 (by decide +kernel)

-- Order 27, using p = 53.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_27_1 : Nat.factorial 26 % 2809 = 500 :=
  extend 2809 0 26 1 500 26 rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem order_27 : ∃ p : ℕ, p.Prime ∧ 27 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^27 * ((p-1).choose (27-1) : ℤ)) :=
  of_residue 27 53 500 (by decide) (by decide) (by norm_num) 26 2809 rfl rfl
    fact_27_1 (by decide +kernel)

-- Order 28, using p = 347.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_28_1 : Nat.factorial 256 % 120409 = 56409 :=
  advance 120409 0 3 1 56409 256 rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_28_2 : Nat.factorial 288 % 120409 = 39474 :=
  advance 120409 256 0 56409 39474 288 rfl fact_28_1 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem fact_28_3 : Nat.factorial 319 % 120409 = 107784 :=
  extend 120409 288 31 39474 107784 319 rfl fact_28_2 (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
theorem order_28 : ∃ p : ℕ, p.Prime ∧ 28 ≤ p ∧
    ((p : ℤ)^2 ∣ ((p-1).factorial : ℤ) - (-1 : ℤ)^28 * ((p-1).choose (28-1) : ℤ)) :=
  of_residue 28 347 107784 (by decide) (by decide) (by norm_num) 319 120409 rfl rfl
    fact_28_3 (by decide +kernel)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a128666_R1_H2_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃ n hl hu
  interval_cases n
  · exact residual_8.mpr h₁.1
  · exact order_9
  · exact order_10
  · exact order_11
  · exact residual_12.mpr h₁.2
  · exact order_13
  · exact residual_14.mpr h₂.1
  · exact order_15
  · exact order_16
  · exact order_17
  · exact order_18
  · exact order_19
  · exact order_20
  · exact order_21
  · exact residual_22.mpr h₂.2
  · exact residual_23.mpr h₃.1
  · exact order_24
  · exact residual_25.mpr h₃.2
  · exact order_26
  · exact order_27
  · exact order_28

-- The reduced conditions are necessary as well as sufficient.
theorem exact_split : OMA.R_oeis_a128666_R1_H2_R1_H1_R1.H1 ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun h => ?_, fun z => main z.1 z.2.1 z.2.2⟩
  exact ⟨⟨residual_8.mp (h 8 (by decide) (by decide)), residual_12.mp (h 12 (by decide) (by decide))⟩,
    ⟨residual_14.mp (h 14 (by decide) (by decide)), residual_22.mp (h 22 (by decide) (by decide))⟩,
    ⟨residual_23.mp (h 23 (by decide) (by decide)), residual_25.mp (h 25 (by decide) (by decide))⟩⟩

end OMA.R_oeis_a128666_R1_H2_R1_H1_R1_H1_R1
