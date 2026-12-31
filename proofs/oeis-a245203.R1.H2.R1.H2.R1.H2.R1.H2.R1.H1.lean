import OMAReductions.R_oeis_a245203_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Previous solution by @KoaOkano: https://github.com/lefttosolve2/open-math-agents/pull/353844
-- Credit: @jmillertasirio
-- Extend to 1024..2048; k ≤ 135, with obstruction to any smaller bound at 1936.

namespace SymmetricClass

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
  if n ≤ 91 then test 65 n else test 91 n

private theorem verify_sound {n : ℕ} (h : verify n = true) : n.Prime := by
  unfold verify at h
  split at h <;> exact sound h

private def valid (n k : ℕ) : Bool :=
  decide (k ≤ 135 ∧ k ≤ n) &&
    (verify (4*(n-k)+3) && (verify (4*(n+k)+3)))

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
  0x60013090001000004034507004507032d0a000f0e00270b031508003311091b0e0600172a1e140006141e2411180014154e0b4b060e0f361624000d2100104b03041b0001000935000605032a050000020c002c3f18073c15143f2119000f171b1e131b12081815160c2d280f00112a87042d210700002803030400000100000a3915070606110c0c0a00000d126004120607000002030001001e0403270a000c0d00510d031205002a02030001002408000605061e0e2d0001003c281b0605182d111500191830100f781312210a15240d240010271e1d00152203181900540d034b0b0012080f3c050c180800001c0c0304420001000004032737000607122d0a150001004204031b0700150a033c14000f0e031e0b001508151805122a0e00000203000100060709090706000100030200000100120a004207060f05060c08000001000302060016120001002a070c06050f120a000020036c04001b0800150500180233001109120b15210b12091a001b0227000518001d1e00041b180e00090d270905150f1051000b0c000100060745090706000100030200001d2d150a091807330f0e360c11000f1d1e180551150818001a1e030e1e001f210923150626182d102d000d390001000302240007061e04000c0700090a000c050015020300010003020c000b3f090815061112000100000d66060521060709001c1b0001000f110009132d0905180f080c000b2d00110f000412030a000007182d041e2d0700001003120d000f19091e0a061b084e1810001b02000011032114001b0703090a000c08002d020300010000020c00041b06070006020300010000082106050c120a090016240c04150f100015141b0c0d180008090304240001000001000302270007060c04332d10000f0e0f0c0d1500080912043c1b070000010003020000050303040000010009050f06050f00080900136000040f0001000c0a000907060c05454b080000100f0319060016092114001e1f030f1a000c2b091516061213242d1100000e211b174206071b210a180001000004032a20000608094b0506000e0f0001001214000605060c14060001000f0b0006020600051200010000020c00040f0607000f02030001002d04000605001502090011060f04151e0b0009140f1805180f1409000b1e2a040f06190009020000050603042d000100150a0c180706000a090c04000f0e00090500150206000521000100000b0c060512060715000d0c00010003021b000a780908000635031b050000023c00050c0307090007330c040021020000054e03170900072112041e2a0e000f192a0c1c15000818031333001d0f000a393307360f07270c13000c100027050039020900050600044b000100271f0f090d18270a090f134b000e0f180400061400180206001a0600

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem checked : scan 1025 1024 data = true := by decide +kernel

-- At n = 1936, the defining relation determines the remaining expression(s).
private abbrev candidate (k : ℕ) : Prop :=
  Nat.Prime (4*(1936-k)+3) ∧ Nat.Prime (4*(1936+k)+3)

-- To exclude smaller witnesses we need only a necessary test, not a primality proof.
private def sieve (z : ℕ) : Bool :=
  if z ≤ 65 then decide z.Prime
  else decide (z.gcd (if z ≤ 67 then 65 else 67).factorial = 1)

private theorem passes {z : ℕ} (hz : z.Prime) : sieve z = true := by
  unfold sieve
  split
  · exact decide_eq_true hz
  · apply decide_eq_true
    exact hz.coprime_factorial_of_lt (by split <;> omega)

private def possible (k : ℕ) : Bool :=
  sieve (4*(1936-k)+3) && sieve (4*(1936+k)+3)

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
private theorem sharp (k : ℕ) (lt : k < 135) : ¬candidate k := by
  intro h
  apply ruledOut (k := 135) (by decide +kernel) lt
  obtain ⟨h0, h1⟩ := h
  simp only [possible, Bool.and_eq_true]
  exact ⟨passes h0, passes h1⟩

private theorem extended (n : ℕ) (lo : 1024 ≤ n) (hi : n ≤ 2048) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧
      Nat.Prime (4*(n-k)+3) ∧ Nat.Prime (4*(n+k)+3) := by
  obtain ⟨k, h⟩ := extract checked n lo (by omega)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨bound, h0⟩, hp0, hp1⟩ := h
  exact ⟨k, bound, h0, verify_sound hp0, verify_sound hp1⟩

end SymmetricClass

theorem OMA.solution : OMA.R_oeis_a245203_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨k, _, h0, hp0, hp1⟩ := SymmetricClass.extended n (by omega) (by omega)
  exact ⟨k, h0, hp0, hp1⟩
