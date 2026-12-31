import OMAStatements.S_oeis_a307684

open Finset OMA.S_oeis_a307684 PowerSeries

private def B (n k u : ℚ) : ℚ :=
  k*((n-k)*(u*(u+1)-(k-1)*k)/2-(u*(u+1)*(2*u+1)-(k-1)*k*(2*k-1))/6)

private def Q (v b j : ℚ) : ℚ := B (2*v+b) (2*j+1) (v-j-1+b)+B (2*v+b) (2*j+2) (v-j-1)

private def P (v b j : ℚ) : ℚ :=
  let f := Q v b
  j*f 0+j*(j-1)/2*(f 1-f 0)+j*(j-1)*(j-2)/6*(f 2-2*f 1+f 0)+j*(j-1)*(j-2)*(j-3)/24*(f 3-3*f 2+3*f 1-f 0)
    +j*(j-1)*(j-2)*(j-3)*(j-4)/120*(f 4-4*f 3+6*f 2-4*f 1+f 0)

private def G (s : ℕ) (t : ℚ) : ℚ :=
  P (3*t+(s/2:ℕ)) (s%2:ℕ) t + if s<3 then 0 else B (6*t+s) (2*t+1) (2*t+((s-1)/2:ℕ))

private def R (n k : ℕ) : ℕ := ∑ i ∈ Icc k ((n-k)/2), i*k*(n-i-k)

private lemma I (n k : ℕ) (_ : 1 ≤ k) (_ : 3*k ≤ n) : (R n k : ℚ) = B n k ((n-k)/2 : ℕ) := by
  have (u : ℕ) (hu : k ≤ u) : ∑ i ∈ Icc k u, (i : ℚ)*k*(n-i-k) = B n k u := by
    induction u, hu using Nat.le_induction with
    | base => simp [B]; ring
    | succ u hu ih => rw [sum_Icc_succ_top (by omega), ih]; simp [B]; ring
  rw [R, Nat.cast_sum, ← this _ (by omega)]
  refine sum_congr rfl fun i hi => ?_
  simp at hi
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n-i), Nat.cast_sub (by omega : i ≤ n)]

private lemma P1 (v b j : ℚ) : P v b (j+1) = P v b j + Q v b j := by
  simp only [P, Q, B]; ring

private lemma S (v b j : ℕ) (hb : b < 2) (hj : 3*j ≤ v) :
    ∑ k ∈ Icc 1 (2*j), (R (2*v+b) k : ℚ) = P v b j := by
  induction j with
  | zero => simp [P]
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by omega, sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega),
      ih (by omega), I _ _ (by omega) (by omega), I _ _ (by omega) (by omega),
      show (2*v+b-(2*j+1))/2 = v-(j+1)+b by omega, show (2*v+b-(2*j+1+1))/2 = v-(j+1) by omega]
    push_cast [Nat.cast_sub (by omega : j+1 ≤ v), P1, Q]
    ring

private lemma F (n : ℕ) : (a n : ℚ) = G (n%6) (n/6 : ℕ) := by
  obtain ⟨t, s, hs, rfl⟩ : ∃ t s, s < 6 ∧ n = 6*t+s := ⟨n/6, n%6, by omega, by omega⟩
  have h := S (3*t+s/2) (s%2) t (by omega) (by omega)
  rw [show 2*(3*t+s/2)+s%2=6*t+s by omega] at h
  have e : (a (6*t+s) : ℚ) = ∑ k ∈ Icc 1 ((6*t+s)/3), (R (6*t+s) k : ℚ) := by simp [a, R]
  rw [e, G, show (6*t+s)%6 = s by omega, show (6*t+s)/6 = t by omega]
  split_ifs
  · rw [show (6*t+s)/3 = 2*t by omega, h]; push_cast; ring
  · rw [show (6*t+s)/3 = 2*t+1 by omega, sum_Icc_succ_top (by omega), h, I _ _ (by omega) (by omega),
      show (6*t+s-(2*t+1))/2 = 2*t+(s-1)/2 by omega]
    push_cast; ring

private def c (r : ℕ) : ℚ := [1,1,-2,-6,-3,9,14,2,-16,-16,2,14,9,-3,-6,-2,1,1].getD r 0

private def W (w : ℕ → ℚ) : ℚ := ∑ r ∈ range 18, c r * w r

set_option maxHeartbeats 4000000 in
private lemma Z (s : ℕ) (hs : s < 6) (q : ℚ) :
    W (fun r => G ((s+18-r)%6) (q + ((s+18-r)/6 : ℕ))) = 0 := by
  interval_cases s <;> simp [W, G, c, sum_range_succ] <;> simp only [P, Q, B] <;> ring

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a307684.main := by
  have hrec (n : ℕ) (hn : 17 < n) : W (fun r => (a (n-r) : ℚ)) = 0 := by
    rw [← Z _ (Nat.mod_lt (n-18) (by decide)) ((n-18)/6 : ℕ), W, W]
    refine sum_congr rfl fun r hr => ?_
    simp at hr; rw [F, show (n-r)%6 = ((n-18)%6+18-r)%6 by omega,
      show (n-r)/6 = (n-18)/6 + ((n-18)%6+18-r)/6 by omega, Nat.cast_add]
  refine ⟨?_, fun n hn => ?_⟩
  · ring_nf
    ext (_ | n) <;>
      simp [← map_ofNat (C : ℚ →+* _), coeff_mul_X_pow', coeff_X]
    · norm_num [a]
    by_cases h : 17 < n + 1
    · have e := hrec (n + 1) h
      simp [W, sum_range_succ, c] at e
      simp (disch := omega) [if_pos, if_neg]
      linarith
    · have : n ≤ 16 := by omega
      interval_cases n <;> decide +kernel
  · have := hrec n hn; simp [W, sum_range_succ, c] at this
    apply Int.cast_injective (α := ℚ); push_cast; linarith
