import OMAReductions.R_oeis_a143226_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Previous solution by @KoaOkano: https://github.com/lefttosolve2/open-math-agents/pull/353880
-- Credit: @jmillertasirio
-- Extend to 512..1600; d ≤ 108, with obstruction to any smaller bound at 1165.

namespace SquareGap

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
  if n ≤ 1600 then test 65 n else test 1600 n

private theorem verify_sound {n : ℕ} (h : verify n = true) : n.Prime := by
  unfold verify at h
  split at h <;> exact sound h

private def valid (n d : ℕ) : Bool :=
  let p := n^2+d
  decide (d ≤ 108 ∧ n^2 < p ∧ p < (n+1)^2 ∧ p = n^2+d) &&
    (verify (p))

-- The next 7 bits give a candidate, not an assumption.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, i, a => valid i (a &&& 127) && scan k (i+1) (a >>> 7)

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
  0x15041ce1f0834207187430310042051824801241cb014cb5b110c044091404301049491f0c1c50118146132804305300470708149090435507440c2070c2c509083c201080ca150c4c2251064505201c119081cc012824b0d255c1070c0511928ccb11141c40d141c503201c505080ca0d1434e21083c311241c401201c2011c64b0d0c4c509081d2070895d01201c1210c0490f280490d14541070844801380c501086c20d0c043034404219243c409541c91f08042230c1c419184460d080ce07140c2010c04b1304c480d080420708c43092c3cc050c042190c0491b081c20524244010c4c2071c3cc175c0c113241c2012c3c8010c944010804203040c60544048072414e092864e0b0c05d0f3c04e0d1ce4229183c51f2c8d10108045050c0c4071414803082450b1824203081510910343050804101141c307040c207083410d205ce09443c9252c1c10d5414507041ce05180410d2414b03081c50b0c3c203083450f1424e192434201081c807041c2010804407241c80f1c1f605380c8152444201400ce07240450d1804201040c301181c7072c34607040cf19181c701081491b203c2175c0c109191c8131404205140ca0350146011c0450514c4409081c60f080dd01182530f081c207040460d3c0471b2c1490138642350804425185c907141c805180c41f0c14b01043d80d2094a09084430738645072c0ca032014e070404505181c401185c803101c205183c2130c1ce0310043070824113244c507107c2130c0c1070804607080c901140c1070c14209500430d380420f183430d103ce01083410f200430740948113024501501490f400cc07380410d2404215042490d14ac10d185cc031004305441c11908d461b1034905300dd1b3c4c503043cc012c0c8010c44b0d10342051424e0f082c2031c3c60d2c341034415b0f2c1d207080440d0874827040c60124542092c34507040c2053824b072c15407083c605204c4030814201101c9010c641030c2c519100c8050834d01084c6011085a05081c1031804907100c2070834401201c903101c9190c1c8033c1480d103cb0b183c2011804213040c307080c801088c801041c5010c0d3072004807380420b3824101141c2030404c11201c40308142070825213183c407240460304943112c05701181c909200c6012004709144c809100cb05080c8031434903083c20d0c1c109081c20d040c507141d02d0c0422714c4605243c401241cb0310242012034109200430328546072c1c103381cc01040c605181c10d0894c01140c6130c2470124142031424311187c8032c5c507204c5050c3c103

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem checked : scan 1089 512 data = true := by decide +kernel

-- At n = 1165, the defining relation determines the remaining expression(s).
private abbrev candidate (d : ℕ) : Prop :=
  let p := 1165^2+d
  Nat.Prime p

-- To exclude smaller witnesses we need only a necessary test, not a primality proof.
private def sieve (z : ℕ) : Bool :=
  if z ≤ 65 then decide z.Prime
  else decide (z.gcd (if z ≤ 727 then 65 else 727).factorial = 1)

private theorem passes {z : ℕ} (hz : z.Prime) : sieve z = true := by
  unfold sieve
  split
  · exact decide_eq_true hz
  · apply decide_eq_true
    exact hz.coprime_factorial_of_lt (by split <;> omega)

private def possible (d : ℕ) : Bool :=
  let p := 1165^2+d
  sieve (p)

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
private theorem sharp (d : ℕ) (lt : d < 108) : ¬candidate d := by
  intro h
  apply ruledOut (k := 108) (by decide +kernel) lt
  exact passes h

private theorem extended (n : ℕ) (lo : 512 ≤ n) (hi : n ≤ 1600) :
    ∃ d p : ℕ, d ≤ 108 ∧ n^2 < p ∧ p < (n+1)^2 ∧ p = n^2+d ∧
      Nat.Prime (p) := by
  obtain ⟨d, h⟩ := extract checked n lo (by omega)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨bound, h0, h1, _⟩, hp0⟩ := h
  exact ⟨d, (n^2+d), bound, h0, h1, rfl, verify_sound hp0⟩

end SquareGap

theorem OMA.solution : OMA.R_oeis_a143226_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨d, p, _, h0, h1, h2, hp0⟩ := SquareGap.extended n (by omega) (by omega)
  exact ⟨p, hp0, h0, h1⟩
