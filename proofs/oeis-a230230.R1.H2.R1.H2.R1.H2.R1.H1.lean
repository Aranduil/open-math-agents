import OMAReductions.R_oeis_a230230_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Previous solution by @KoaOkano: https://github.com/lefttosolve2/open-math-agents/pull/353851
-- Credit: @jmillertasirio
-- Extend to 1024..2048; p ≤ 751, with obstruction to any smaller bound at 1486.

namespace ShiftedTriples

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
  if n ≤ 110 then test 65 n else test 110 n

private theorem verify_sound {n : ℕ} (h : verify n = true) : n.Prime := by
  unfold verify at h
  split at h <;> exact sound h

private def valid (n p : ℕ) : Bool :=
  let q := 2*n-p
  decide (p ≤ 751 ∧ p + q = 2*n) &&
    (verify (p) && (verify (q) && (verify (3*p-10) && (verify (3*q+10)))))

-- The next 10 bits give a candidate, not an assumption.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, i, a => valid i (a &&& 1023) && scan k (i+1) (a >>> 10)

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
  0x2f25c290a425094ad07c1f29ce505c1704c110440d02c0b01c050141f094892741720c13044170340b044070140b13c070146d1ac5910c6114c3d0ec591b43514cdf0be5713c290ec2510c3507c3d0bc3d05c2904c110bc0d02c2901c0505c2504c1107c0d02ca301c0504c0d02c0d01c0501c053ec13044890340b20c07014bf31c29434252fdaf07c6b1ace505c6504c114340d02c5901c0514c4f13cfb25cdf2244310c830f43b0ecc10d4357242f0bd1b0a429094251941f07c8925c1705c13044110340b02c070140513c431ac9d0f43b10c610d43d0ec2f31c350a4610955b28c1f2242510c1707c130446d0340b04c070140d02c2901c051943d07c6b13c2905c2504c1107c0d02c2501c0504c110a40d02c3b01c050d40d02c1701c050443d0340b04c070140d02c1701c05044250340b07c07014250340b04c070140d02c2901c054f40d02d0d01c0505c0d02c1101c0502c1301c050340b164070145310c4f2243d0ec8327435404970bc3b28c290d4251b42f07c830a4e505d3d04c111640d02c1701c05044970340b184070146d0f43b304530d44f20c2f6c4590a443094a70f41f3ec610d41710c130443d0340b094070141f0bc5910c1714c13044ad0340b29c070146b04c110ec0d02c3501c050bc1f05c2904c1120c0d02cbf01c0505c070141101c0502c4f01c05304290a4250945907c1f14c1f05c1704c110440d02c0b01c050140701435094170bc13044290340b19407014bf0340b05c07014111b40d02ca301c05184252fc9707c3b3045305c4f04c1128c0d02c4301c050f41f29ca30d4171b413044970340b094070141f1642f28c170a413044530340b1ac07014170f413045c90340b13c07015750a42f094530a41f094a7274170ec13044170340b044070140b07c07014c105c2904c1105c0d02c1101c0502c1301c050340b02c070140507c531644f05c5304c1114c0d02c6501c0520eef0d43b1b42f0d46d0a42f094650a41f0942937c170ec13044170340b044070140b0f4070143d01c0537c2f05c6104c110940d02c1f01c0507c170a413044350340b05c070141101c0502d4b01c0513c070142504c1107c0d02c3d01c0504c1177c0d02c1701c05044250340b07c070146d05c2f04c110a40d02c1701c050454b0340b13c07014250340b07c070143d05c2f04c110a40d02c6b01c05194251841707c130443d0340b04c070140d02cfb01c0556c250f43b07c530d44f05c2f04c110a40d02d0101c051ad8d0d4176dc130444f0340b094070141f13c590f41714c13044a70340b0ec07014350943d0bc1f4e4290f4170bc13044290340b05c07014110940d02c1f01c0513c0d02c1301c050340b14c07014536c4351ac4f0bc6537c290ec250f43507c3b0bc6d05c2904c110a40d02c8901c0505c1f04c1113c0d02c1301c0503407014070142925c2505ce504c110940d02c1f01c0507c0d02c1301c050340b0ec070143501c050bc611b429274251949707d0113d1505c6d04c1110c0d02c3d01c0528c353ec9d0bc3b13c290d4251942f07c890a43d05daf04c112b40d02c1701c05044250340b07c070146105d9104c112240d02c6b01c051941f0bc8910c1716413044530340b194070148904c111640d02c3b01c050d44305c2f04c110a40d02c3b01c050d5b70a417094130441f0340b25c0701413044170340b044070140b4cc070154b04c110940d02c1f01c0546c1705c13044110340b02c070140513c130451b0340b10c070143d01c0510c252fc3d07c6b37c2905c25

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem checked : scan 1025 1024 data = true := by decide +kernel

-- At n = 1486, the defining relation determines the remaining expression(s).
private abbrev candidate (p : ℕ) : Prop :=
  let q := 2*1486-p
  Nat.Prime (p) ∧ Nat.Prime (q) ∧ Nat.Prime (3*p-10) ∧ Nat.Prime (3*q+10)

-- To exclude smaller witnesses we need only a necessary test, not a primality proof.
private def sieve (z : ℕ) : Bool :=
  if z ≤ 65 then decide z.Prime
  else decide (z.gcd (if z ≤ 53 then 65 else 53).factorial = 1)

private theorem passes {z : ℕ} (hz : z.Prime) : sieve z = true := by
  unfold sieve
  split
  · exact decide_eq_true hz
  · apply decide_eq_true
    exact hz.coprime_factorial_of_lt (by split <;> omega)

private def possible (p : ℕ) : Bool :=
  let q := 2*1486-p
  sieve (p) && sieve (q) && sieve (3*p-10) && sieve (3*q+10)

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
private theorem sharp (p : ℕ) (lt : p < 751) : ¬candidate p := by
  intro h
  apply ruledOut (k := 751) (by decide +kernel) lt
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [possible, Bool.and_eq_true]
  exact ⟨⟨⟨passes h0, passes h1⟩, passes h2⟩, passes h3⟩

private theorem extended (n : ℕ) (lo : 1024 ≤ n) (hi : n ≤ 2048) :
    ∃ p q : ℕ, p ≤ 751 ∧ p + q = 2*n ∧
      Nat.Prime (p) ∧ Nat.Prime (q) ∧ Nat.Prime (3*p-10) ∧ Nat.Prime (3*q+10) := by
  obtain ⟨p, h⟩ := extract checked n lo (by omega)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨bound, h0⟩, hp0, hp1, hp2, hp3⟩ := h
  exact ⟨p, (2*n-p), bound, h0, verify_sound hp0, verify_sound hp1, verify_sound hp2, verify_sound hp3⟩

end ShiftedTriples

theorem OMA.solution : OMA.R_oeis_a230230_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  obtain ⟨p, q, _, h0, hp0, hp1, hp2, hp3⟩ := ShiftedTriples.extended n (by omega) (by omega)
  exact ⟨p, q, h0, hp0, hp1, hp2, hp3⟩
