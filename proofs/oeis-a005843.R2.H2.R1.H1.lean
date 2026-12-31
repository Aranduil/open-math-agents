import OMAReductions.R_oeis_a005843_R2_H2_R1
import Mathlib
-- Credit: @mattdax
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249422 (via LTS Wiki)
-- Credit: @NickPlaysCrypto for checkTree and its soundness proof.
-- Credit: @kent234535
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/218150 (via LTS Wiki)
-- Previous solution by @mattdax: https://github.com/lefttosolve2/open-math-agents/pull/360550
-- Credit: @jmillertasirio
-- Extend to midpoints 51..700: primes strictly on opposite sides within 87, sharp at 526.

namespace NearTwice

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

private def valid (n k : ℕ) : Bool :=
  decide (0 < k ∧ k ≤ 87 ∧ k < n) && test 27 (n-k) && test 27 (n+k)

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
  0x4a82a902b042404923a3168442603a412501b00a6078236d858c4e204860e3168a1e780921e101a40e1848806a82861e0819e02a8a882a18292363878c163078e36183981250a8c026018236182aa06204860e301841e780aa2a101920e18796063059e1e207a40a310881279b8c061079e02c168406a83861e9818c169078842d82aa36213982e601942b388924e88d8c1a6048a36a89a4ae4109802a8a9c4e78386362848c16c229006482b64e084aa161a5841e18e8c4208ab62e19f842a4898c2a2878c1a187881278598420819802481821350386421048c0e4848e06302982a084920a181841e6008c12293860a1879a2a3009e2a407860a7968a123059836107862648a825a606861e104920e7848e06302a41e08a9e0a601881e18c8c062879e0e487848a303aa12281920a1878206480a442225860ac04882a78b9206407922248a8a423039e1228d8c469108206900aa06093983230d8a12783921e3878c1a607942a482865a20db602301821e1828606104aa023138406a83862a28192261878e066058c2a204980a1908e127808c4e101860a1848206c009e0608dbc16784882a188921e3878c1a4879036183981228daa027818206780aa12204860a18d8a124808c1e101920e18488063029e1e087a40a301881218392061078c024848a42182861e2848c0278d8406182922a08a981a3078e124838c122878c1a6078206780860608186023018212783861e1048c0e4848e06302981e084920a181841e1808c06087860a18184124808c1e1018c0e18488

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem checked : scan 650 51 data = true := by decide +kernel

-- At this midpoint, no smaller distance works, even allowing zero.
private abbrev candidate (k : ℕ) : Prop :=
  Nat.Prime (526-k) ∧ Nat.Prime (526+k)

-- To exclude smaller witnesses we need only a necessary test, not a primality proof.
private def sieve (z : ℕ) : Bool :=
  if z ≤ 65 then decide z.Prime
  else decide (z.gcd (if z ≤ 24 then 65 else 24).factorial = 1)

private theorem passes {z : ℕ} (hz : z.Prime) : sieve z = true := by
  unfold sieve
  split
  · exact decide_eq_true hz
  · apply decide_eq_true
    exact hz.coprime_factorial_of_lt (by split <;> omega)

private def possible (k : ℕ) : Bool :=
  sieve (526-k) && sieve (526+k)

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
private theorem sharp (k : ℕ) (lt : k < 87) : ¬candidate k := by
  intro h
  apply ruledOut (k := 87) (by decide +kernel) lt
  obtain ⟨h0, h1⟩ := h
  simp only [possible, Bool.and_eq_true]
  exact ⟨passes h0, passes h1⟩

private theorem nearby (n : ℕ) (lo : 51 ≤ n) (hi : n ≤ 700) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 87 ∧ k < n ∧ (n-k).Prime ∧ (n+k).Prime := by
  obtain ⟨k, h⟩ := extract checked n lo (by omega)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk, hb, lt⟩, p⟩, q⟩ := h
  exact ⟨k, hk, hb, lt, sound p, sound q⟩

end NearTwice

theorem OMA.solution : OMA.R_oeis_a005843_R2_H2_R1.H1 := by
  intro n lo hi
  let u := n
  obtain ⟨k, _, _, lt, p, q⟩ := NearTwice.nearby u (by omega) (by omega)
  exact ⟨u-k, u+k, p, q, by omega⟩
