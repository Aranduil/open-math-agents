import OMAReductions.R_oeis_a237657_R1_H4_R1_H1_R1

-- Step oeis-a237657.R1.H4.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a237657.R1.H4.R1.H1.R1
-- Credit: @Falcury
-- H1 := ∀ n : ℕ, 20 < n → n ≤ 170 → ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting (p ^ 2)).Prime


namespace SunCounts

-- For numbers above 263 up to 263², trial division by all primes ≤ 263
-- is equivalent to one gcd test with 263 factorial.
def screen (d p : ℕ) : Bool :=
  if p ≤ d then decide p.Prime else Nat.gcd p (Nat.factorial d) == 1

theorem screen_ok {d p : ℕ} (hd : 1 ≤ d) (hp : p < (d+1)*(d+1)) : screen d p = true ↔ p.Prime := by
  unfold screen
  split
  · simp
  next h =>
    rw [beq_iff_eq]
    change p.Coprime (Nat.factorial d) ↔ _
    refine ⟨fun hc => ?_, fun hpr => hpr.coprime_factorial_of_lt (by omega)⟩
    have hm := (Nat.coprime_factorial_iff (m := p) (by omega)).mp hc
    by_contra hn
    have hb := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    rw [pow_two] at hb
    exact (Nat.not_le_of_lt hp) ((Nat.mul_le_mul (show d+1 ≤ p.minFac by omega)
      (show d+1 ≤ p.minFac by omega)).trans hb)

def block (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => block lo n + if screen 263 (lo+n) then 1 else 0

theorem block_ok (lo len : ℕ) (h : lo+len ≤ 264*264) :
    Nat.count Nat.Prime (lo+len) = Nat.count Nat.Prime lo + block lo len := by
  induction len with
  | zero => simp [block]
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega), block, Nat.add_assoc]
    simp only [screen_ok (d := 263) (p := lo+n) (by decide) (by omega)]

theorem extend {lo len b c : ℕ} (prev : Nat.count Nat.Prime lo = b)
    (bound : lo + len ≤ 264*264) (check : b + block lo len = c) :
    Nat.count Nat.Prime (lo+len) = c := by
  rw [block_ok lo len bound, prev, check]

theorem count0 : Nat.count Nat.Prime 0 = 0 := by simp

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count1536 : Nat.count Nat.Prime 1536 = 242 :=
  extend (len := 1536) count0 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count1682 : Nat.count Nat.Prime 1682 = 263 :=
  extend (len := 146) count1536 (by decide) (by decide +kernel)

theorem witness41 : Nat.Prime 41 ∧ (Nat.primeCounting (41^2)).Prime := by
  have he : Nat.primeCounting (41^2) = 263 := count1682
  rw [he]
  exact ⟨by decide +kernel, (screen_ok (d := 263) (by decide) (by decide)).mp (by decide +kernel)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count3218 : Nat.count Nat.Prime 3218 = 455 :=
  extend (len := 1536) count1682 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count4754 : Nat.count Nat.Prime 4754 = 640 :=
  extend (len := 1536) count3218 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count6242 : Nat.count Nat.Prime 6242 = 811 :=
  extend (len := 1488) count4754 (by decide) (by decide +kernel)

theorem witness79 : Nat.Prime 79 ∧ (Nat.primeCounting (79^2)).Prime := by
  have he : Nat.primeCounting (79^2) = 811 := count6242
  rw [he]
  exact ⟨by decide +kernel, (screen_ok (d := 263) (by decide) (by decide)).mp (by decide +kernel)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count7778 : Nat.count Nat.Prime 7778 = 985 :=
  extend (len := 1536) count6242 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count9314 : Nat.count Nat.Prime 9314 = 1152 :=
  extend (len := 1536) count7778 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count10850 : Nat.count Nat.Prime 10850 = 1318 :=
  extend (len := 1536) count9314 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count12386 : Nat.count Nat.Prime 12386 = 1478 :=
  extend (len := 1536) count10850 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count13922 : Nat.count Nat.Prime 13922 = 1646 :=
  extend (len := 1536) count12386 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count15458 : Nat.count Nat.Prime 15458 = 1805 :=
  extend (len := 1536) count13922 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count16994 : Nat.count Nat.Prime 16994 = 1960 :=
  extend (len := 1536) count15458 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count18530 : Nat.count Nat.Prime 18530 = 2122 :=
  extend (len := 1536) count16994 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count20066 : Nat.count Nat.Prime 20066 = 2269 :=
  extend (len := 1536) count18530 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count21602 : Nat.count Nat.Prime 21602 = 2426 :=
  extend (len := 1536) count20066 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count23138 : Nat.count Nat.Prime 23138 = 2582 :=
  extend (len := 1536) count21602 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count24650 : Nat.count Nat.Prime 24650 = 2729 :=
  extend (len := 1512) count23138 (by decide) (by decide +kernel)

theorem witness157 : Nat.Prime 157 ∧ (Nat.primeCounting (157^2)).Prime := by
  have he : Nat.primeCounting (157^2) = 2729 := count24650
  rw [he]
  exact ⟨by decide +kernel, (screen_ok (d := 263) (by decide) (by decide)).mp (by decide +kernel)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count26186 : Nat.count Nat.Prime 26186 = 2878 :=
  extend (len := 1536) count24650 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count27722 : Nat.count Nat.Prime 27722 = 3022 :=
  extend (len := 1536) count26186 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count29258 : Nat.count Nat.Prime 29258 = 3180 :=
  extend (len := 1536) count27722 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count30794 : Nat.count Nat.Prime 30794 = 3319 :=
  extend (len := 1536) count29258 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count32330 : Nat.count Nat.Prime 32330 = 3468 :=
  extend (len := 1536) count30794 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count33866 : Nat.count Nat.Prime 33866 = 3627 :=
  extend (len := 1536) count32330 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count35402 : Nat.count Nat.Prime 35402 = 3770 :=
  extend (len := 1536) count33866 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count36938 : Nat.count Nat.Prime 36938 = 3918 :=
  extend (len := 1536) count35402 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count38474 : Nat.count Nat.Prime 38474 = 4058 :=
  extend (len := 1536) count36938 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count40010 : Nat.count Nat.Prime 40010 = 4204 :=
  extend (len := 1536) count38474 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count41546 : Nat.count Nat.Prime 41546 = 4345 :=
  extend (len := 1536) count40010 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count43082 : Nat.count Nat.Prime 43082 = 4502 :=
  extend (len := 1536) count41546 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count44618 : Nat.count Nat.Prime 44618 = 4636 :=
  extend (len := 1536) count43082 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count46154 : Nat.count Nat.Prime 46154 = 4775 :=
  extend (len := 1536) count44618 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count47690 : Nat.count Nat.Prime 47690 = 4915 :=
  extend (len := 1536) count46154 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count49226 : Nat.count Nat.Prime 49226 = 5061 :=
  extend (len := 1536) count47690 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count50762 : Nat.count Nat.Prime 50762 = 5200 :=
  extend (len := 1536) count49226 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count52298 : Nat.count Nat.Prime 52298 = 5346 :=
  extend (len := 1536) count50762 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count53834 : Nat.count Nat.Prime 53834 = 5484 :=
  extend (len := 1536) count52298 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count55370 : Nat.count Nat.Prime 55370 = 5623 :=
  extend (len := 1536) count53834 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count56906 : Nat.count Nat.Prime 56906 = 5769 :=
  extend (len := 1536) count55370 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count58442 : Nat.count Nat.Prime 58442 = 5918 :=
  extend (len := 1536) count56906 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count59978 : Nat.count Nat.Prime 59978 = 6055 :=
  extend (len := 1536) count58442 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count61514 : Nat.count Nat.Prime 61514 = 6188 :=
  extend (len := 1536) count59978 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count63050 : Nat.count Nat.Prime 63050 = 6322 :=
  extend (len := 1536) count61514 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count64586 : Nat.count Nat.Prime 64586 = 6458 :=
  extend (len := 1536) count63050 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count66122 : Nat.count Nat.Prime 66122 = 6602 :=
  extend (len := 1536) count64586 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count67658 : Nat.count Nat.Prime 67658 = 6740 :=
  extend (len := 1536) count66122 (by decide) (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem count69170 : Nat.count Nat.Prime 69170 = 6869 :=
  extend (len := 1512) count67658 (by decide) (by decide +kernel)

theorem witness263 : Nat.Prime 263 ∧ (Nat.primeCounting (263^2)).Prime := by
  have he : Nat.primeCounting (263^2) = 6869 := count69170
  rw [he]
  exact ⟨by decide +kernel, (screen_ok (d := 263) (by decide) (by decide)).mp (by decide +kernel)⟩

theorem cover (n : ℕ) (lo : 20 < n) (hi : n < 263) :
    ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting (p ^ 2)).Prime := by
  by_cases a : n < 41
  · exact ⟨41, witness41.1, a, by omega, witness41.2⟩
  by_cases b : n < 79
  · exact ⟨79, witness79.1, b, by omega, witness79.2⟩
  by_cases c : n < 157
  · exact ⟨157, witness157.1, c, by omega, witness157.2⟩
  exact ⟨263, witness263.1, hi, by omega, witness263.2⟩

end SunCounts

theorem OMA.solution : OMA.R_oeis_a237657_R1_H4_R1_H1_R1.H1 := by
  intro n hn h
  exact SunCounts.cover n hn (by omega)
