import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos677.erdos_677.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2
-- Credit: @thatoneguy006
-- Source: Erdős Problem 677, https://www.erdosproblems.com/677
-- The length range is from @phase-shift-lab's branch and the cutoff
-- 150 < m ≤ 300 from @walterreade's bisection.
-- Adapted from my proof of H1, https://lefttosolve.com/r/187239.

namespace OMA.MiddleInterval677

/-- Compute the LCM without constructing a Finset in the kernel check. -/
def window (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => Nat.lcm (m+k+1) (window m k)

lemma window_eq (m k : ℕ) : Finset.lcmInterval m k = window m k := by
  induction k with
  | zero => simp [Finset.lcmInterval, window]
  | succ k ih =>
    have hs : Finset.Ioc m (m+(k+1)) =
        insert (m+k+1) (Finset.Ioc m (m+k)) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [Finset.lcmInterval, hs, Finset.lcm_insert]
    change Nat.lcm (m+k+1) (Finset.lcmInterval m k) = _
    rw [ih]
    rfl

/-- The moduli are indexed by length. Only the forward implication
    from equality to congruence is used. -/
def modulus (k : ℕ) : ℕ :=
  ([8369, 10993, 7193, 6529, 8753, 7703, 5741, 4969, 7019, 6569,
    5273, 7681, 4231, 6883, 8929, 5801, 4241, 4999, 5573, 6763,
    4637, 4339] : List ℕ).getD (k-7) 1

def residue (m k : ℕ) : ℕ := window m k % modulus k

/-- Scan n downwards. At n = i, enter the residue at i+k before testing
    i. This compares only separated windows and permits overlapping ties. -/
def sweep (k : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | i+1, bits =>
    let newer := bits ||| (2 ^ residue (i+k) k)
    (!(newer.testBit (residue i k))) && sweep k i newer

lemma sweep_sound (k r bits : ℕ) (ok : sweep k r bits = true) :
    ∀ n < r, bits.testBit (residue n k) = false ∧
      ∀ m, n+k ≤ m → m < r+k → residue m k ≠ residue n k := by
  induction r generalizing bits with
  | zero => intro n hn; omega
  | succ i ih =>
    let newer := bits ||| (2 ^ residue (i+k) k)
    change ((!(newer.testBit (residue i k))) && sweep k i newer) = true at ok
    obtain ⟨here, later⟩ := Bool.and_eq_true_iff.mp ok
    intro n hn
    have step : newer.testBit (residue n k) = false ∧
        ∀ m, n+k ≤ m → m < i+k → residue m k ≠ residue n k := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | lt
      · exact ⟨by simpa using here, fun _ _ _ => by omega⟩
      · exact ih newer later n lt
    obtain ⟨miss, rest⟩ := step
    unfold newer at miss
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at miss
    refine ⟨miss.1, ?_⟩
    intro m sep top
    by_cases h : m < i+k
    · exact rest m sep h
    have edge : m = i+k := by omega
    subst m
    intro collision
    have bad := miss.2
    rw [collision, Nat.testBit_two_pow_self] at bad
    contradiction

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
lemma checked : (List.range 22).all (fun d => sweep (d+7) (301-(d+7)) 0) = true := by
  decide +kernel

lemma checked_length {k : ℕ} (lo : 7 ≤ k) (hi : k ≤ 28) :
    sweep k (301-k) 0 = true := by
  have h := List.all_eq_true.mp checked (k-7) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel lo] using h

end OMA.MiddleInterval677

open OMA.MiddleInterval677

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro m n k _ hm lo hi sep _ _ eq
  have h := sweep_sound k (301-k) 0 (checked_length lo hi) n (by omega)
  apply h.2 m sep (by omega)
  unfold residue
  rw [← window_eq, ← window_eq, eq]
