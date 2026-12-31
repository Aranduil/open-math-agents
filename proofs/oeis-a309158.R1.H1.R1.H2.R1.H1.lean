import OMAReductions.R_oeis_a309158_R1_H1_R1_H2_R1

/-!
A309158. Every prime 3 ≤ p ≤ 659 admits every required even difference
in [p, 2p+99]. The constant 99 is necessary at 439 and fails at 661.

For all p in a block [a,b], it suffices to form the differences of primes
in the common interval [b,2a+99]. One bit per prime position and a union
of translated copies give all differences simultaneously. Only 21 masks
are needed. The two uncovered starting values 437 and 438 are composite.
-/

namespace PrimeRuler

-- Between b and b² one gcd tests all possible small prime factors.
private lemma window {b n : ℕ} (hb : 1 ≤ b) (lo : b < n) (hi : n ≤ b*b) :
    n.gcd b.factorial = 1 ↔ n.Prime := by
  constructor
  · intro h
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    rw [sq] at hsq
    have hle : n.minFac ≤ b := by
      by_contra! big
      exact (Nat.not_lt_of_ge (hsq.trans hi)) (Nat.mul_self_lt_mul_self big)
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hp.pos hle)
    rw [h] at hd
    exact hp.not_dvd_one hd
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => lo.not_ge (hp.dvd_factorial.mp h))

private def test (n : ℕ) : Bool :=
  if n ≤ 100 then decide n.Prime else decide (n.gcd (Nat.factorial 100) = 1)

private lemma test_iff {n : ℕ} (h : n ≤ 10000) : test n = true ↔ n.Prime := by
  unfold test
  split
  · exact decide_eq_true_iff
  · rw [decide_eq_true_eq]
    exact window (b := 100) (by decide) (by omega) h

-- Position i stands for the candidate b+i.
private def row (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => row b i ||| (if test (b+i) then 2^i else 0)

private theorem marked {b n i : ℕ} (hi : b+n ≤ 10001)
    (h : (row b n).testBit i = true) : i < n ∧ (b+i).Prime := by
  induction n with
  | zero => simp [row] at h
  | succ n ih =>
    rw [row, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · have t := ih (by omega) h
      exact ⟨by omega, t.2⟩
    · split at h
      next he =>
        rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
        subst i
        exact ⟨Nat.lt_succ_self _, (test_iff (by omega)).mp he⟩
      next => simp at h

private def diffs (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => diffs m i ||| (if m.testBit i then m >>> i else 0)

private theorem lift {m n d : ℕ} (h : (diffs m n).testBit d = true) :
    ∃ i, m.testBit i = true ∧ m.testBit (i+d) = true := by
  induction n with
  | zero => simp [diffs] at h
  | succ n ih =>
    rw [diffs, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    · split at h
      next he => exact ⟨n, he, by simpa only [Nat.testBit_shiftRight] using h⟩
      next => simp at h

private def required : ℕ → ℕ
  | 0 => 0
  | n+1 => required n ||| 2^(2*n+2)

private lemma need {n j : ℕ} (h : j < n) : (required n).testBit (2*j+2) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [required, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|hl
    · exact Or.inr rfl
    · exact Or.inl (ih hl)

private def check (a b : ℕ) : Bool :=
  let len := 2*a+100-b
  let want := required ((b-1)/2)
  Nat.beq (diffs (row b len) len &&& want) want

def Covers (p limit : ℕ) : Prop :=
  ∀ d, 2 ≤ d → d ≤ p-1 → Even d →
    ∃ r, p ≤ r ∧ r+d ≤ limit ∧ Nat.Prime r ∧ Nat.Prime (r+d)

private theorem block {a b p : ℕ} (lo : a ≤ p) (hi : p ≤ b) (small : b ≤ 659)
    (ok : check a b = true) : Covers p (2*p+99) := by
  intro d hl hu he
  have hd := Nat.even_iff.mp he
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < (b-1)/2 ∧ d = 2*j+2 := ⟨d/2-1, by omega, by omega⟩
  let len := 2*a+100-b
  simp only [check, Nat.beq_eq] at ok
  have hit := congrArg (fun t : ℕ => t.testBit (2*j+2)) ok
  have good : (diffs (row b len) len).testBit (2*j+2) = true := by
    simpa only [Nat.testBit_and, need hj, Bool.and_true] using hit
  obtain ⟨i,h₁,h₂⟩ := lift good
  have top : b+len ≤ 10001 := by unfold len; omega
  have l := marked top h₁
  have u := marked top h₂
  refine ⟨b+i, by omega, ?_, l.2, ?_⟩
  · unfold len at u
    omega
  · rw [Nat.add_assoc]
    exact u.2

private theorem c3 : check 3 46 = true := by decide +kernel
private theorem c47 : check 47 97 = true := by decide +kernel
private theorem c98 : check 98 139 = true := by decide +kernel
private theorem c140 : check 140 173 = true := by decide +kernel
private theorem c174 : check 174 199 = true := by decide +kernel
private theorem c200 : check 200 232 = true := by decide +kernel
private theorem c233 : check 233 262 = true := by decide +kernel
private theorem c263 : check 263 293 = true := by decide +kernel
private theorem c294 : check 294 332 = true := by decide +kernel
private theorem c333 : check 333 358 = true := by decide +kernel
private theorem c359 : check 359 382 = true := by decide +kernel
private theorem c383 : check 383 412 = true := by decide +kernel
private theorem c413 : check 413 436 = true := by decide +kernel
private theorem c439 : check 439 461 = true := by decide +kernel
private theorem c462 : check 462 499 = true := by decide +kernel
private theorem c500 : check 500 532 = true := by decide +kernel
private theorem c533 : check 533 568 = true := by decide +kernel
private theorem c569 : check 569 602 = true := by decide +kernel
private theorem c603 : check 603 643 = true := by decide +kernel
private theorem c644 : check 644 656 = true := by decide +kernel
private theorem c657 : check 657 659 = true := by decide +kernel

set_option maxHeartbeats 700000 in
theorem uniform {p : ℕ} (lo : 3 ≤ p) (hi : p ≤ 659) (hp : p.Prime) :
    Covers p (2*p+99) := by
  have u : p ≠ 437 := fun h => (by decide +kernel : ¬ Nat.Prime 437) (h ▸ hp)
  have v : p ≠ 438 := fun h => (by decide +kernel : ¬ Nat.Prime 438) (h ▸ hp)
  by_cases h3 : p ≤ 46
  · exact block (by omega) h3 (by decide) c3
  by_cases h47 : p ≤ 97
  · exact block (by omega) h47 (by decide) c47
  by_cases h98 : p ≤ 139
  · exact block (by omega) h98 (by decide) c98
  by_cases h140 : p ≤ 173
  · exact block (by omega) h140 (by decide) c140
  by_cases h174 : p ≤ 199
  · exact block (by omega) h174 (by decide) c174
  by_cases h200 : p ≤ 232
  · exact block (by omega) h200 (by decide) c200
  by_cases h233 : p ≤ 262
  · exact block (by omega) h233 (by decide) c233
  by_cases h263 : p ≤ 293
  · exact block (by omega) h263 (by decide) c263
  by_cases h294 : p ≤ 332
  · exact block (by omega) h294 (by decide) c294
  by_cases h333 : p ≤ 358
  · exact block (by omega) h333 (by decide) c333
  by_cases h359 : p ≤ 382
  · exact block (by omega) h359 (by decide) c359
  by_cases h383 : p ≤ 412
  · exact block (by omega) h383 (by decide) c383
  by_cases h413 : p ≤ 436
  · exact block (by omega) h413 (by decide) c413
  by_cases h439 : p ≤ 461
  · exact block (by omega) h439 (by decide) c439
  by_cases h462 : p ≤ 499
  · exact block (by omega) h462 (by decide) c462
  by_cases h500 : p ≤ 532
  · exact block (by omega) h500 (by decide) c500
  by_cases h533 : p ≤ 568
  · exact block (by omega) h533 (by decide) c533
  by_cases h569 : p ≤ 602
  · exact block (by omega) h569 (by decide) c569
  by_cases h603 : p ≤ 643
  · exact block (by omega) h603 (by decide) c603
  by_cases h644 : p ≤ 656
  · exact block (by omega) h644 (by decide) c644
  exact block (by omega) hi (by decide) c657

private lemma completeness {b n i : ℕ} (top : b+n ≤ 10001)
    (hi : i < n) (hp : (b+i).Prime) : (row b n).testBit i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [row, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · right
      rw [if_pos ((test_iff (by omega)).mpr hp), Nat.testBit_two_pow, decide_eq_true_eq]
    · exact Or.inl (ih (by omega) hlt)

-- The reverse implication for the same bit mask rules out an entire gap.
private lemma absent {b n d r : ℕ} (top : b+n ≤ 10001)
    (h : row b n &&& (row b n >>> d) = 0) (lo : b ≤ r)
    (hi : r+d < b+n) (pr : r.Prime) (pr' : (r+d).Prime) : False := by
  have h₁ := completeness (i := r-b) top (by omega) (by rwa [Nat.add_sub_of_le lo])
  have h₂ := completeness (i := r-b+d) top (by omega)
    (by rwa [← Nat.add_assoc, Nat.add_sub_of_le lo])
  have bit := congrArg (fun m : ℕ => m.testBit (r-b)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm d (r-b),
    h₁, h₂, Nat.zero_testBit, Bool.true_and, Bool.true_eq_false] at bit

theorem sharp : IsLeast {c : ℕ | ∀ p : ℕ, 3 ≤ p → p ≤ 659 →
    p.Prime → Covers p (2*p+c)} 99 := by
  constructor
  · exact fun _ lo hi hp => uniform lo hi hp
  · intro c h
    obtain ⟨r,lo,hi,hr,hr'⟩ := h 439 (by decide) (by decide) (by decide +kernel)
      436 (by decide) (by decide) ⟨218, rfl⟩
    by_contra! hlt
    exact absent (b := 439) (n := 538) (d := 436) (by decide)
      (by decide +kernel) lo (by omega) hr hr'

theorem boundary : Nat.Prime 661 ∧ ¬ Covers 661 (2*661+99) := by
  refine ⟨by decide +kernel, ?_⟩
  intro h
  obtain ⟨r,lo,hi,hr,hr'⟩ := h 632 (by decide) (by decide) ⟨316, rfl⟩
  exact absent (b := 661) (n := 761) (d := 632) (by decide)
    (by decide +kernel) lo (by omega) hr hr'

end PrimeRuler

theorem OMA.solution : OMA.R_oeis_a309158_R1_H1_R1_H2_R1.H1 := by
  intro p hlo hi hp lo d hd
  obtain ⟨r,hr,hu,pr,pr'⟩ := PrimeRuler.uniform lo (by omega) hp d hd.1 hd.2.1 hd.2.2
  exact ⟨r,hr,by omega,pr,pr'⟩
