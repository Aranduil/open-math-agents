import OMAReductions.R_oeis_a237657_R1_H4_R1_H1_R1

-- Step oeis-a237657.R1.H4.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a237657.R1.H4.R1.H1.R1
-- Credit: @Falcury
-- H2 := ∀ n : ℕ, 170 < n → n ≤ 320 → ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting (p ^ 2)).Prime

namespace SunHigher

-- Adapted from my H1 proof (#404967), with a second tier of blocks.

-- For numbers above 593 up to 593², trial division by all primes ≤ 593
-- is equivalent to one gcd test with 593 factorial.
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
  | n+1 => block lo n + if screen 593 (lo+n) then 1 else 0

theorem block_ok (lo len : ℕ) (h : lo+len ≤ 594*594) :
    Nat.count Nat.Prime (lo+len) = Nat.count Nat.Prime lo + block lo len := by
  induction len with
  | zero => simp [block]
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega), block, Nat.add_assoc]
    simp only [screen_ok (d := 593) (p := lo+n) (by decide) (by omega)]

def chunks (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => chunks lo k + block (lo + k * 1024) 1024

theorem chunks_ok (lo k : ℕ) (h : lo + k*1024 ≤ 594*594) :
    Nat.count Nat.Prime (lo + k*1024) = Nat.count Nat.Prime lo + chunks lo k := by
  induction k with
  | zero => simp [chunks]
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at h ⊢
    have prev := ih ((Nat.le_add_right _ _).trans h)
    have step := block_ok (lo + k*1024) 1024 h
    exact step.trans ((congrArg (· + block (lo + k*1024) 1024) prev).trans
      (Nat.add_assoc (Nat.count Nat.Prime lo) (chunks lo k) (block (lo + k*1024) 1024)))

theorem extend {lo k r b c : ℕ} (prev : Nat.count Nat.Prime lo = b)
    (bound : lo + k*1024 + r ≤ 594*594)
    (check : b + chunks lo k + block (lo + k*1024) r = c) :
    Nat.count Nat.Prime (lo + k*1024 + r) = c := by
  rw [block_ok _ _ bound, chunks_ok _ _ (by omega), prev, check]

theorem count0 : Nat.count Nat.Prime 0 = 0 := by simp


set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count16384 : Nat.count Nat.Prime 16384 = 1900 :=
  extend (k := 16) (r := 0) count0 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count32768 : Nat.count Nat.Prime 32768 = 3512 :=
  extend (k := 16) (r := 0) count16384 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count49152 : Nat.count Nat.Prime 49152 = 5051 :=
  extend (k := 16) (r := 0) count32768 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count65536 : Nat.count Nat.Prime 65536 = 6542 :=
  extend (k := 16) (r := 0) count49152 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count81920 : Nat.count Nat.Prime 81920 = 8009 :=
  extend (k := 16) (r := 0) count65536 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count98304 : Nat.count Nat.Prime 98304 = 9439 :=
  extend (k := 16) (r := 0) count81920 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count100490 : Nat.count Nat.Prime 100490 = 9631 :=
  extend (k := 2) (r := 138) count98304 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem witness317 : Nat.Prime 317 ∧ (Nat.primeCounting (317^2)).Prime := by
  have he : Nat.primeCounting (317^2) = 9631 := count100490
  rw [he]
  exact ⟨by decide +kernel, (screen_ok (d := 593) (by decide) (by decide)).mp (by decide +kernel)⟩

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count116874 : Nat.count Nat.Prime 116874 = 11032 :=
  extend (k := 16) (r := 0) count100490 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count133258 : Nat.count Nat.Prime 133258 = 12435 :=
  extend (k := 16) (r := 0) count116874 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count149642 : Nat.count Nat.Prime 149642 = 13820 :=
  extend (k := 16) (r := 0) count133258 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count166026 : Nat.count Nat.Prime 166026 = 15175 :=
  extend (k := 16) (r := 0) count149642 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count182410 : Nat.count Nat.Prime 182410 = 16528 :=
  extend (k := 16) (r := 0) count166026 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count198794 : Nat.count Nat.Prime 198794 = 17885 :=
  extend (k := 16) (r := 0) count182410 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count215178 : Nat.count Nat.Prime 215178 = 19222 :=
  extend (k := 16) (r := 0) count198794 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count231562 : Nat.count Nat.Prime 231562 = 20566 :=
  extend (k := 16) (r := 0) count215178 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count247946 : Nat.count Nat.Prime 247946 = 21871 :=
  extend (k := 16) (r := 0) count231562 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count264330 : Nat.count Nat.Prime 264330 = 23176 :=
  extend (k := 16) (r := 0) count247946 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count280714 : Nat.count Nat.Prime 280714 = 24492 :=
  extend (k := 16) (r := 0) count264330 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count297098 : Nat.count Nat.Prime 297098 = 25781 :=
  extend (k := 16) (r := 0) count280714 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count313482 : Nat.count Nat.Prime 313482 = 27071 :=
  extend (k := 16) (r := 0) count297098 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count329866 : Nat.count Nat.Prime 329866 = 28392 :=
  extend (k := 16) (r := 0) count313482 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count346250 : Nat.count Nat.Prime 346250 = 29675 :=
  extend (k := 16) (r := 0) count329866 (by decide) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem count351650 : Nat.count Nat.Prime 351650 = 30103 :=
  extend (k := 5) (r := 280) count346250 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem witness593 : Nat.Prime 593 ∧ (Nat.primeCounting (593^2)).Prime := by
  have he : Nat.primeCounting (593^2) = 30103 := count351650
  rw [he]
  exact ⟨by decide +kernel, (screen_ok (d := 593) (by decide) (by decide)).mp (by decide +kernel)⟩

theorem cover (n : ℕ) (lo : 158 < n) (hi : n < 593) :
    ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting (p ^ 2)).Prime := by
  by_cases a : n < 317
  · exact ⟨317, witness317.1, a, by omega, witness317.2⟩
  exact ⟨593, witness593.1, hi, by omega, witness593.2⟩

end SunHigher

theorem OMA.solution : OMA.R_oeis_a237657_R1_H4_R1_H1_R1.H2 := by
  intro n hn h
  exact SunHigher.cover n (by omega) (by omega)
