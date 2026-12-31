import OMAReductions.R_oeis_a218825_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Previous solution by @KoaOkano: https://github.com/lefttosolve2/open-math-agents/pull/353879
-- Credit: @jmillertasirio
-- Extend to 400..1400; q ≤ 499, with obstruction to any smaller bound at 1285.

namespace WeightedSquare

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
  if n ≤ 4172 then test 65 n else test 4172 n

private theorem verify_sound {n : ℕ} (h : verify n = true) : n.Prime := by
  unfold verify at h
  split at h <;> exact sound h

private def valid (n q : ℕ) : Bool :=
  let p := 2*n-1-2*q
  decide (q ≤ 499 ∧ p + 2*q + 1 = 2*n) &&
    (verify (p) && (verify (q) && (verify (p^2+60*q^2))))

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
  0x17159944a071a94cfe031284c0a110f808b213088143e470980c0405878740443028341a17010f42e070380826a30884c1a2f05b1c3a832782c0e0301044062f03a5c040b219941a1f0185c4a17149b55a11018089207448143e170b81fa64f1580c5203011644a0b0122c6a1d0394c16030e894926b0284c221f4e82c2e433881fe62f0680c3a05018440a43298340e530287d2a1d128149e2b0e85c7a5929894ca11018442e67088744a1d1781c8e1709b14161f028a43ea70283406253f8ec0a25148741a052c924040b0994c5261018140e11028342e112482c2661178083e0b0100c0a05098bc26252382c06290681c16110380c040d5980806020280c223d2180c1a3d058443e35098340a0b1285c1a07838143e890107c04070680852070107c0e472492422115a8d41ab50285c9e2f0381ca605699accb753882c7a050680c5e2b6380cb22538809a6170f8f47649218a43e8b0e844065309834a613218a41a61058144a0b0103416130181404252391c0603389b5060706afc16c10100a2a291e90c0607458d40b4b0102c3e020b81cca2b0380c0a4f0181c1a83308acb21312844264f0881cfead0684c0402278141a030102c06290887c061d019ac04b50282c0e6509e3406051280c042b2382c7a110381c0a17638082e7f1481c0e050880c6a115a8743a130b9c58e030281c2e0b098d404070882c562f039843a070182c0e030291c3e650580c523d038d40a4f018081a71088f452710691c4ac7018acda530899c220d3f81416670101cda0b0393c0a136985c1a1f7185cc20b038942e074e8140e1f0105c06020698452111e85c04130282c3e03068f4160d2480c56970b9ac0611010acd61d158bc3fb1058344a05248940a0201b8c5e032c82c26110884c162f12844040d0282c1a110e894520503814040701014561d0100c76530994c0a970e8080e11029240a0b018082607148084a03128f4048906808167f0285cfe170884c6a1733a24222b088080e6b05a8c06050f80c1a2b05808260201304ca17099c42213238bc06110293c0a020382c16c101816ba050280c04026f8083a07058158e11039846a0d15808230f1781c56053280c3a35038a43a25178951653098943a13128744a3d1d834262f0984c0a11038082603010440e29028ac1611018d42e070107c26470f894061d0f844162b0b8752e0b0299c220d128d41a1f0101c56050580c040515a5404131a834c2051d80ca6071e874260301014fe03069b416020680c04b5178ac56170287d7e43128140a03178ac86110b8ac520d098ec220d0281c9e2f0980c52050382c3e7f0e80916030280c0411128743a0d05844c2050381c2205098441a07028140617010943a2f03814161f0100856110981c04022180c2e030587426590980c040b018084a13148d427071284c760206844162b0b8340e030109406020f80c041f058141a350b8940a17038bc261f0887c4a02068ac160b0382c3a070181492110134c160b2782c22611481406020584c2e0d068a40a2501808c2050281c0405518740e1f0287c06030684c16350f844040d

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem checked : scan 1001 400 data = true := by decide +kernel

-- At n = 1285, the defining relation determines the remaining expression(s).
private abbrev candidate (q : ℕ) : Prop :=
  let p := 2*1285-1-2*q
  Nat.Prime (p) ∧ Nat.Prime (q) ∧ Nat.Prime (p^2+60*q^2)

-- To exclude smaller witnesses we need only a necessary test, not a primality proof.
private def sieve (z : ℕ) : Bool :=
  if z ≤ 65 then decide z.Prime
  else decide (z.gcd (if z ≤ 2539 then 65 else 2539).factorial = 1)

private theorem passes {z : ℕ} (hz : z.Prime) : sieve z = true := by
  unfold sieve
  split
  · exact decide_eq_true hz
  · apply decide_eq_true
    exact hz.coprime_factorial_of_lt (by split <;> omega)

private def possible (q : ℕ) : Bool :=
  let p := 2*1285-1-2*q
  sieve (p) && sieve (q) && sieve (p^2+60*q^2)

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
private theorem sharp (q : ℕ) (lt : q < 499) : ¬candidate q := by
  intro h
  apply ruledOut (k := 499) (by decide +kernel) lt
  obtain ⟨h0, h1, h2⟩ := h
  simp only [possible, Bool.and_eq_true]
  exact ⟨⟨passes h0, passes h1⟩, passes h2⟩

private theorem extended (n : ℕ) (lo : 400 ≤ n) (hi : n ≤ 1400) :
    ∃ p q : ℕ, q ≤ 499 ∧ p + 2*q + 1 = 2*n ∧
      Nat.Prime (p) ∧ Nat.Prime (q) ∧ Nat.Prime (p^2+60*q^2) := by
  obtain ⟨q, h⟩ := extract checked n lo (by omega)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨bound, h0⟩, hp0, hp1, hp2⟩ := h
  exact ⟨(2*n-1-2*q), q, bound, h0, verify_sound hp0, verify_sound hp1, verify_sound hp2⟩

end WeightedSquare

theorem OMA.solution : OMA.R_oeis_a218825_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  obtain ⟨p, q, _, h0, hp0, hp1, hp2⟩ := WeightedSquare.extended n (by omega) (by omega)
  exact ⟨p, q, h0, hp0, hp1, hp2⟩
