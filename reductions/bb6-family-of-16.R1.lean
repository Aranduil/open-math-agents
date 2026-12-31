import OMAStatements.S_bb6_family_of_16

-- Reduction bb6-family-of-16.R1 of One orbit, sixteen undecided 6-state machines
-- Credit: @thatoneguy006
-- mxdys: https://wiki.bbchallenge.org/wiki/1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC
-- Thanks to @SirMacke and @perturbedmuffin for the prefix costs and initial traces.
-- Trace induction and absorption adapted from our bb6-reset-counter.R1,
-- https://lefttosolve.com/r/186838

namespace OMA.R_bb6_family_of_16_R1

open OMA.S_bb6_family_of_16

-- N is the common arithmetic orbit and B the accumulated cost. A phase
-- starting with m resets after v transitions when B v = m + 1. Both reset
-- branches then give the same next budget 2 * N v + 2. The first hit is v = 3.

/-- After an even reset, the next target is 3 modulo 6. Show that the
increasing sequence B attains it for every such finite chain. -/
def H1 : Prop :=
  ∀ N B : ℕ → ℕ,
    N 0 = 4 → (∀ k, N (k + 1) = (3 * N k + 6) / 2) →
    B 0 = 0 → (∀ k, B (k + 1) = B k + 2 - N k % 2) →
    ∀ j : ℕ → ℕ, j 0 = 3 → ∀ i,
      (∀ l, l < i → B (j (l + 1)) = 2 * N (j l) + 3) →
      N (j i) % 3 = 0 → ∃ v, B v = 2 * N (j i) + 3

/-- After an odd reset, the next target is 5 modulo 6. Show that B
attains this target along every such finite chain. -/
def H2 : Prop :=
  ∀ N B : ℕ → ℕ,
    N 0 = 4 → (∀ k, N (k + 1) = (3 * N k + 6) / 2) →
    B 0 = 0 → (∀ k, B (k + 1) = B k + 2 - N k % 2) →
    ∀ j : ℕ → ℕ, j 0 = 3 → ∀ i,
      (∀ l, l < i → B (j (l + 1)) = 2 * N (j l) + 3) →
      N (j i) % 3 = 1 → ∃ v, B v = 2 * N (j i) + 3

/-- Affordable prefixes occur literally in the original run. In particular,
an odd counter with one unit left takes another ordinary transition. -/
lemma drain_trace (N B : ℕ → ℕ) (init : N 0 = 4)
    (advance : ∀ k, N (k + 1) = (3 * N k + 6) / 2) (zero : B 0 = 0)
    (cost : ∀ k, B (k + 1) = B k + 2 - N k % 2)
    (m t k : ℕ) (start : run t = some (4, m)) (ok : B k ≤ m) :
    run (t + k) = some (N k, m - B k) := by
  induction k with
  | zero => simpa [init, zero] using start
  | succ k ih =>
    have hn := advance k
    have hb := cost k
    have prev := ih (by omega)
    rw [show t + (k + 1) = t + k + 1 by omega, run, prev]
    change step (N k, m - B k) = some (N (k + 1), m - B (k + 1))
    by_cases even : N k % 2 = 0
    · have large : 2 ≤ m - B k := by omega
      have x : N (k + 1) = 3 * (N k / 2) + 3 := by omega
      have y : m - B (k + 1) = m - B k - 2 := by omega
      rw [x, y]
      simp [step, large, even]
    · have large : 1 ≤ m - B k := by omega
      have x : N (k + 1) = 3 * (N k / 2) + 4 := by omega
      have y : m - B (k + 1) = m - B k - 1 := by omega
      rw [x, y]
      simp [step, large, even]

/-- Hitting m + 1 spends exactly one unit beyond the available budget
in the arithmetic sequence. That last transition is a reset in the real run. -/
lemma phase (N B : ℕ → ℕ) (init : N 0 = 4)
    (advance : ∀ k, N (k + 1) = (3 * N k + 6) / 2) (zero : B 0 = 0)
    (cost : ∀ k, B (k + 1) = B k + 2 - N k % 2)
    (m t v : ℕ) (start : run t = some (4, m)) (hit : B v = m + 1) :
    0 < v ∧ run (t + v) = some (4, 2 * N v + 2) := by
  cases v with
  | zero => omega
  | succ k =>
    have hn := advance k
    have hb := cost k
    have prev := drain_trace N B init advance zero cost m t k start (by omega)
    refine ⟨by omega, ?_⟩
    rw [show t + (k + 1) = t + k + 1 by omega, run, prev]
    change step (N k, m - B k) = some (4, 2 * N (k + 1) + 2)
    by_cases even : N k % 2 = 0
    · have rem : m - B k = 1 := by omega
      have next : 2 * N (k + 1) + 2 = 3 * N k + 8 := by omega
      rw [rem, next]
      simp [step, even]
    · have rem : m - B k = 0 := by omega
      have next : 2 * N (k + 1) + 2 = 3 * N k + 7 := by omega
      rw [rem, next]
      simp [step, even]

lemma residues (N : ℕ → ℕ) (init : N 0 = 4)
    (advance : ∀ k, N (k + 1) = (3 * N k + 6) / 2) (k : ℕ) :
    N k % 3 = 0 ∨ N k % 3 = 1 := by
  cases k with
  | zero => omega
  | succ k =>
    have := advance k
    by_cases even : N k % 2 = 0 <;> omega

/-- Only the prefix j 0 through j i is constrained. Extend it by one
arithmetic hit, recording a strictly later actual time at every extension. -/
lemma chains (h₁ : H1) (h₂ : H2) (N B : ℕ → ℕ) (init : N 0 = 4)
    (advance : ∀ k, N (k + 1) = (3 * N k + 6) / 2) (zero : B 0 = 0)
    (cost : ∀ k, B (k + 1) = B k + 2 - N k % 2) (i : ℕ) :
    ∃ j : ℕ → ℕ, j 0 = 3 ∧ (∀ l, l < i → B (j (l + 1)) = 2 * N (j l) + 3) ∧
      ∃ t, i ≤ t ∧ run t = some (4, 2 * N (j i) + 2) := by
  induction i with
  | zero =>
    have first : B 3 = 5 := by
      have n₁ : N 1 = 9 := by rw [show N 1 = _ from advance 0, init]
      have n₂ : N 2 = 16 := by rw [show N 2 = _ from advance 1, n₁]
      have b₁ : B 1 = 2 := by rw [show B 1 = _ from cost 0, zero, init]
      have b₂ : B 2 = 3 := by rw [show B 2 = _ from cost 1, b₁, n₁]
      rw [show B 3 = _ from cost 2, b₂, n₂]
    have base := phase N B init advance zero cost 4 0 3 rfl first
    exact ⟨fun _ => 3, rfl, fun l hl => by omega, 3, by omega, base.2⟩
  | succ i ih =>
    obtain ⟨j, root, earlier, t, ht, start⟩ := ih
    have hit : ∃ v, B v = 2 * N (j i) + 3 := by
      rcases residues N init advance (j i) with r | r
      · exact h₁ N B init advance zero cost j root i earlier r
      · exact h₂ N B init advance zero cost j root i earlier r
    obtain ⟨v, hv⟩ := hit
    obtain ⟨pos, next⟩ := phase N B init advance zero cost (2 * N (j i) + 2) t v start hv
    let extend := fun l : ℕ => if l ≤ i then j l else v
    have last : extend (i + 1) = v := if_neg (by omega : ¬ i + 1 ≤ i)
    refine ⟨extend, ?_, ?_, t + v, by omega, ?_⟩
    · simp [extend, root]
    · intro l hl
      by_cases eq : l = i
      · subst l
        rw [last, show extend i = j i by simp [extend]]
        exact hv
      · have le : l ≤ i := by omega
        have lt : l + 1 ≤ i := by omega
        simp only [extend, if_pos le, if_pos lt]
        exact earlier l (by omega)
    · rw [last]
      exact next

theorem main : H1 → H2 → type_of% @OMA.S_bb6_family_of_16.main := by
  intro h₁ h₂ n stop
  let N : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 4 (fun _ x => (3 * x + 6) / 2)
  let B : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun k b => b + 2 - N k % 2)
  obtain ⟨_, _, _, t, ht, hit⟩ := chains h₁ h₂ N B rfl (fun _ => rfl) rfl (fun _ => rfl) n
  have stays (k : ℕ) : run (n + k) = none := by
    induction k with
    | zero => exact stop
    | succ k ih =>
      rw [show n + (k + 1) = n + k + 1 by omega, run, ih]
      rfl
  have dead := stays (t - n)
  rw [show n + (t - n) = t by omega, hit] at dead
  cases dead

end OMA.R_bb6_family_of_16_R1
