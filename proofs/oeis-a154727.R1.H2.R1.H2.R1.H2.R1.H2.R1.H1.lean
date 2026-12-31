import OMAReductions.R_oeis_a154727_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Previous solution by @KoaOkano: https://github.com/lefttosolve2/open-math-agents/pull/353788
-- Credit: @jmillertasirio
-- Extend to 1400..2800; p ≤ 139, with obstruction to any smaller bound at 2686.

namespace DistinctPair

-- For numbers above b, one gcd excludes every candidate divisor ≤ b.
private def test (b n : ℕ) : Bool :=
  if n ≤ b then decide n.Prime
  else decide (2 ≤ n ∧ n < (b+1)*(b+1) ∧ n.gcd b.factorial = 1)

private theorem sound {b n : ℕ} (h : test b n = true) : n.Prime := by
  unfold test at h
  split at h
  · exact of_decide_eq_true h
  rw [decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hs hdv
  have hl := Nat.sqrt_lt.mpr h.2.1
  have hfac : d ∣ b.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hg := Nat.dvd_gcd hdv hfac
  rw [h.2.2] at hg
  have := Nat.eq_one_of_dvd_one hg
  omega

private def verify (n : ℕ) : Bool :=
  if n ≤ 74 then test 65 n else test 74 n

private theorem verify_sound {n : ℕ} (h : verify n = true) : n.Prime := by
  unfold verify at h
  split at h <;> exact sound h

private def valid (n p : ℕ) : Bool :=
  let q := 2*n-p
  decide (p ≤ 139 ∧ p < n ∧ n < q ∧ p + q = 2*n) &&
    (verify (p) && (verify (q)))

-- The next 8 bits give a candidate, not an assumption.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, i, a => valid i (a &&& 255) && scan k (i+1) (a >>> 8)

private theorem extract {k i a : ℕ} (h : scan k i a = true) :
    ∀ j, i ≤ j → j < i + k → ∃ w, valid j w = true := by
  induction k generalizing i a with
  | zero => intros; omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    intro j lo hi
    rcases eq_or_ne i j with rfl | hn
    · exact ⟨_, h.1⟩
    · exact ih h.2 j (by omega) (by omega)

private def data : ℕ :=
  0x130705030b110705030d07050305030705030705031f1d171f1311130d0b0d0705030503070503030d0b0d0705030503031311130d0b0d070503050303070503171d1311170d0b110705030705030305030705030d0b0b0705030305030705033d0705030705030705030705031f1d1f1d178b1311130d0b0d0705030503430d0b130705030b170705032b0d0b2507050307050307050311110d0b0b070503030705030d0b250705031d171f1311130d0b0d07050305030305031311350d0b1d0705030d0b11070503130705030b110705030d07050305033d0d0b2b0705030705031d2f1f172913112f0d0b1d070503070503070503070503030d0b1307050307050305031311170d0b11070503250705030d0b2507050311110d0b0b070503030b0b070503030705030503070503070503130d0b0d0705030503030b17070503070503130705030705030503030d0b130705030b1d0705030705032b0d0b250705030d0b490705030705030b350705031f1d292b173513111d0d0b17070503130d0b0d07050305030d0b0b0705030307050305030305033d171d1311170d0b110705031f0705031311130d0b0d07050305030705030313113d0d0b3d0705030d0b250705030d0b1f0705030705030b170705030705030705030307050305030311350d0b2f0705031311470d0b1d0705030705030705031f070503113b0d0b1d0705030705030d0b0b070503031d171f1311130d0b0d07050305030305030705033d0d0b130705030b0b0705030313111f0d0b1f07050307050307050305030705031311110d0b0b070503030d0b3d0705030d0b2b07050307050313111f0d0b130705030b17070503070503130705030b0b070503030b2f0705031f1d293d171d1311170d0b11070503250705030705030b0b070503030b0b070503030705030b0b070503030b0b070503030b0b070503030705030b350705032b17291311350d0b1d0705031311110d0b0b0705030305032b0d0b13070503070503050303112f0d0b1d0705030d0b11070503070503030d0b1f07050307050311170d0b1107050307050303171d1311170d0b11070503070503030705030705030503030d0b1f07050317291311350d0b1d070503251311130d0b0d07050305030d0b0b0705030307050305030307050305031311170d0b110705030d07050305031f0d0b130705030b0b0705030305034f0d0b130705030b0b0705030313114f0d0b1307050307050305033d0d0b130705030b0b0705030307050317291311350d0b1d070503070503070503130705030b110705030d0705030503070503130d0b0d0705030503030d0b1f07050311290d0b1d070503070503070503130705030705030503070503250d0b130705030b0b070503030b170705030d0b0b070503030b11070503070503030705030503030b3b0705030705030d0b110705031f07050317171311110d0b0b0705030305030305034307050311290d0b1d0705032b1311250d0b1f07050307050311110d0b0b0705030311110d0b0b070503030b0b070503030d0b0d07050305030d0b0b070503030705030503070503070503070503031d2925172913111d0d0b170705030d0b0b07050303050303171d1311170d0b110705030d07050305031f0705030705030d0b0d07050305030705030d0b0b0705030305032b29172513111f0d0b2507050311110d0b0b070503030b1d0705031f1311250d0b1307050307050305030d0b350705030705030d0b110705030d0705030503130d0b0d0705030503130705030b0b070503031d1d2b17171311110d0b0b070503030705030705030503250d0b1f0705030d0b130705030b110705031f0705030705030705030b110705031f0705031311130d0b0d07050305030705031307050307050305031f0d0b1f07050311110d0b0b070503030503

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem checked : scan 1401 1400 data = true := by decide +kernel

-- At n = 2686, the defining relation determines the remaining expression(s).
private abbrev candidate (p : ℕ) : Prop :=
  let q := 2*2686-p
  Nat.Prime (p) ∧ Nat.Prime (q)

-- To exclude smaller witnesses we need only a necessary test, not a primality proof.
private def sieve (z : ℕ) : Bool :=
  if z ≤ 65 then decide z.Prime
  else decide (z.gcd (if z ≤ 73 then 65 else 73).factorial = 1)

private theorem passes {z : ℕ} (hz : z.Prime) : sieve z = true := by
  unfold sieve
  split
  · exact decide_eq_true hz
  · apply decide_eq_true
    exact hz.coprime_factorial_of_lt (by split <;> omega)

private def possible (p : ℕ) : Bool :=
  let q := 2*2686-p
  sieve (p) && sieve (q)

private def exclude : ℕ → Bool
  | 0 => true
  | k+1 => !possible k && exclude k

private theorem ruledOut {k z : ℕ} (h : exclude k = true) (lt : z < k) : possible z ≠ true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [exclude, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases eq_or_ne z k with rfl | hn
    · simp [h.1]
    · exact ih h.2 (by omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem sharp (p : ℕ) (lt : p < 139) : ¬candidate p := by
  intro h
  apply ruledOut (k := 139) (by decide +kernel) lt
  obtain ⟨h0, h1⟩ := h
  simp only [possible, Bool.and_eq_true]
  exact ⟨passes h0, passes h1⟩

private theorem extended (n : ℕ) (lo : 1400 ≤ n) (hi : n ≤ 2800) :
    ∃ p q : ℕ, p ≤ 139 ∧ p < n ∧ n < q ∧ p + q = 2*n ∧
      Nat.Prime (p) ∧ Nat.Prime (q) := by
  obtain ⟨p, h⟩ := extract checked n lo (by omega)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨bound, h0, h1, h2⟩, hp0, hp1⟩ := h
  exact ⟨p, (2*n-p), bound, h0, h1, h2, verify_sound hp0, verify_sound hp1⟩

end DistinctPair

theorem OMA.solution : OMA.R_oeis_a154727_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨p, q, _, h0, h1, h2, hp0, hp1⟩ := DistinctPair.extended n (by omega) (by omega)
  exact ⟨p, q, hp0, hp1, h0, h1, h2⟩
