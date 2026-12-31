import OMAReductions.R_oeis_a230252_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Previous solution by @KoaOkano: https://github.com/lefttosolve2/open-math-agents/pull/353871
-- Credit: @jmillertasirio
-- Extend to 800..1824; x ≤ 329, with obstruction to any smaller bound at 1330.

namespace CyclotomicPair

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
  if n ≤ 1818 then test 65 n else test 1818 n

private theorem verify_sound {n : ℕ} (h : verify n = true) : n.Prime := by
  unfold verify at h
  split at h <;> exact sound h

private def valid (n x : ℕ) : Bool :=
  let y := n-x
  decide (x ≤ 329 ∧ 0 < x ∧ 0 < y ∧ x + y = n) &&
    (verify (2*x+1) && (verify (x^2+x+1) && (verify (y^2+y+1))))

-- The next 9 bits give a candidate, not an assumption.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, i, a => valid i (a &&& 511) && scan k (i+1) (a >>> 9)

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
  0x6028200602009bc06020080c0401010040602008180a770180802212d0a4b4083b8180ab00180802150a3081e0e6b83c1d251082028060296406020080c04010a8501045030141e030100452081b0180a06018080202008d864b02708452210a8502a14190841e0e0783828150a020420602818060200808020f030140c03010040401030140a030100402050700c0401018080221030148a03010042808108180a0f0180802bd4d83c100e030158403010040c050280c0401008205206028200602008180602008080221258c82a083b8180a14018080215078384208568180a080180802360180802052c80c0401078385245078381e080a0180a08018080206018080202008d80c050300c0401010041e0e0a1a41e08078180a060180802020081806020080802010a20c2a08040180a05018080201040500c050700c040101808021503014b403010040602008180a4b0180802050700c04010a8501045030141e03010042a141b0201c06028380602008540c052280c0401018080229040840c050300c0401010044232190541e0e10b08640f070202a060283c0602008140a030100402050280c0401008080206029640602008840c055400c0401028140602008040c051080c0401070a42a144da2810d7030145203010041e08190180ac2018080206028a40602008180a1401808020f030146c03010041008030140a030100402050700c0401270180a21018080203010040c051080c04010180802770403c0c050a80c0401045240c054180c040103014ee03010040602008180a77018080221108c84229040540c052280c0401070502a142c83c100e03014b203010040c050280c040100808025a040380c051900c040101808020601808020200884b4320a850ee631b0c81e0e1485428ad2d0202806028a40602008541083030141003010042a0301004100e03014280301004de060281806020080802360180802030100404012582010060281406020080442321083c1c45108a49636040540c050a80c0401070381e0e148841008030140a03010040202008540602008c8100f030142a0301004060200815360301004420602818060200808024b0426c0c050700c0401078201006028140602008040a05018080201070501e0e0a054100e030141c030100406020088406020080c0401010046c0602854060200964520f0726c4229190541029030153603010042a142c914100e030145203010048a060281806020080802210180802050400c04010a80c0401028140602008041008030140a030100402020080c0401030155a03010042a0602a640602008141c03010046c08040180a0501808020114820de060296806020092c64150a164b4214183c1c140a850ee15040380c050a00c0401108180a060180802020080c04010a80c0401070501e0e041a40c050300c04010100406020091406020083c1c21148202a060296806020080c0401078386c08070180a0801808028a0180802030100404011b0201c06028380602008540c052580c04010180802360403c0c050300c0401010040c050280c0401008180a0f01808020e1912c1083030142803010040602

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem checked : scan 1025 800 data = true := by decide +kernel

-- At n = 1330, the defining relation determines the remaining expression(s).
private abbrev candidate (x : ℕ) : Prop :=
  let y := 1330-x
  Nat.Prime (2*x+1) ∧ Nat.Prime (x^2+x+1) ∧ Nat.Prime (y^2+y+1)

-- To exclude smaller witnesses we need only a necessary test, not a primality proof.
private def sieve (z : ℕ) : Bool :=
  if z ≤ 65 then decide z.Prime
  else decide (z.gcd (if z ≤ 541 then 65 else 541).factorial = 1)

private theorem passes {z : ℕ} (hz : z.Prime) : sieve z = true := by
  unfold sieve
  split
  · exact decide_eq_true hz
  · apply decide_eq_true
    exact hz.coprime_factorial_of_lt (by split <;> omega)

private def possible (x : ℕ) : Bool :=
  let y := 1330-x
  sieve (2*x+1) && sieve (x^2+x+1) && sieve (y^2+y+1)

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
private theorem sharp (x : ℕ) (lt : x < 329) : ¬candidate x := by
  intro h
  apply ruledOut (k := 329) (by decide +kernel) lt
  obtain ⟨h0, h1, h2⟩ := h
  simp only [possible, Bool.and_eq_true]
  exact ⟨⟨passes h0, passes h1⟩, passes h2⟩

private theorem extended (n : ℕ) (lo : 800 ≤ n) (hi : n ≤ 1824) :
    ∃ x y : ℕ, x ≤ 329 ∧ 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (2*x+1) ∧ Nat.Prime (x^2+x+1) ∧ Nat.Prime (y^2+y+1) := by
  obtain ⟨x, h⟩ := extract checked n lo (by omega)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨bound, h0, h1, h2⟩, hp0, hp1, hp2⟩ := h
  exact ⟨x, (n-x), bound, h0, h1, h2, verify_sound hp0, verify_sound hp1, verify_sound hp2⟩

end CyclotomicPair

theorem OMA.solution : OMA.R_oeis_a230252_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  obtain ⟨x, y, _, h0, h1, h2, hp0, hp1, hp2⟩ := CyclotomicPair.extended n (by omega) (by omega)
  exact ⟨x, y, h0, h1, h2, hp0, hp1, hp2⟩
