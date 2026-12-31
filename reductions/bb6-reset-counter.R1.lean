import OMAStatements.S_bb6_reset_counter

-- Reduction bb6-reset-counter.R1 of A counter with resets whose fate is unknown
-- Credit: @thatoneguy006
-- Racheline's analysis: https://wiki.bbchallenge.org/wiki/1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE
-- Thanks to @tygyh, @everysinglething and @perturbedmuffin for prior trajectory and scope checks.

namespace OMA.R_bb6_reset_counter_R1

open OMA.S_bb6_reset_counter

-- N and B are a single sequence of counter values and their cumulative costs,
-- independent of the starting size m. K m is the first index with B k + 2 ≥ m.
-- A is the total arithmetic continuation of reset sizes. Earlier odd tests
-- restrict each question to an endpoint actually reached by the process.

/-- At a remaining size of two, exclude the halt branch. -/
def H1 : Prop :=
  ∀ N B K A : ℕ → ℕ,
    N 0 = 0 → (∀ k, N (k + 1) = (3 * N k + 6) / 2) →
    B 0 = 0 → (∀ k, B (k + 1) = B k + 3 - N k % 2) →
    (∀ m, B (K m) ≤ m ∧ m ≤ B (K m) + 2 ∧ ∀ j, j < K m → B j + 3 ≤ m) →
    A 0 = 3 → (∀ i, A (i + 1) =
      3 * (N (K (A i)) + (A i - B (K (A i)))) - (A i - B (K (A i))) / 2) →
    ∀ i, (∀ j, j < i → (N (K (A j)) + (A j - B (K (A j)))) % 2 = 1) →
      A i - B (K (A i)) = 2 → N (K (A i)) % 2 = 1

/-- At a remaining size of zero or one, exclude entry into a translated cycle. -/
def H2 : Prop :=
  ∀ N B K A : ℕ → ℕ,
    N 0 = 0 → (∀ k, N (k + 1) = (3 * N k + 6) / 2) →
    B 0 = 0 → (∀ k, B (k + 1) = B k + 3 - N k % 2) →
    (∀ m, B (K m) ≤ m ∧ m ≤ B (K m) + 2 ∧ ∀ j, j < K m → B j + 3 ≤ m) →
    A 0 = 3 → (∀ i, A (i + 1) =
      3 * (N (K (A i)) + (A i - B (K (A i)))) - (A i - B (K (A i))) / 2) →
    ∀ i, (∀ j, j < i → (N (K (A j)) + (A j - B (K (A j)))) % 2 = 1) →
      A i - B (K (A i)) ≤ 1 → (N (K (A i)) + (A i - B (K (A i)))) % 2 = 1

/-- A first crossing exists for every size. The last subtraction cannot
overshoot, since a step costs at most three and starts with at least three. -/
lemma crossing (N B : ℕ → ℕ) (zero : B 0 = 0)
    (cost : ∀ k, B (k + 1) = B k + 3 - N k % 2) (m : ℕ) :
    ∃ k, B k ≤ m ∧ m ≤ B k + 2 ∧ ∀ j, j < k → B j + 3 ≤ m := by
  have growth (k : ℕ) : k ≤ B k := by
    induction k with
    | zero => omega
    | succ k ih =>
      have := cost k
      omega
  have scan (k : ℕ) :
      (∃ i, B i ≤ m ∧ m ≤ B i + 2 ∧ ∀ j, j < i → B j + 3 ≤ m) ∨
      (B k ≤ m ∧ ∀ j, j < k → B j + 3 ≤ m) := by
    induction k with
    | zero =>
      right
      exact ⟨by omega, fun j hj => by omega⟩
    | succ k ih =>
      rcases ih with hit | ⟨lo, prev⟩
      · exact Or.inl hit
      by_cases close : m ≤ B k + 2
      · exact Or.inl ⟨k, lo, close, prev⟩
      right
      have := cost k
      refine ⟨by omega, ?_⟩
      intro j hj
      by_cases eq : j = k
      · rw [eq]
        omega
      · exact prev j (by omega)
  rcases scan (m + 1) with hit | ⟨lo, _⟩
  · exact hit
  · have := growth (m + 1)
    omega

/-- Before the crossing, elapsed time is the index k, and the remaining
second counter is exactly m minus the accumulated cost. -/
lemma drain_trace (N B : ℕ → ℕ) (init : N 0 = 0)
    (advance : ∀ k, N (k + 1) = (3 * N k + 6) / 2) (zero : B 0 = 0)
    (cost : ∀ k, B (k + 1) = B k + 3 - N k % 2)
    (m t k : ℕ) (start : run t = some (0, m))
    (prior : ∀ j, j < k → B j + 3 ≤ m) :
    run (t + k) = some (N k, m - B k) := by
  induction k with
  | zero => simpa [init, zero] using start
  | succ k ih =>
    have prev := ih (fun j hj => prior j (by omega))
    have ok := prior k (by omega)
    have large : 3 ≤ m - B k := by omega
    rw [show t + (k + 1) = t + k + 1 by omega, run, prev]
    change step (N k, m - B k) = some (N (k + 1), m - B (k + 1))
    have hn := advance k
    have hb := cost k
    by_cases even : N k % 2 = 0
    · have x : N (k + 1) = 3 * N k / 2 + 3 := by omega
      have y : m - B (k + 1) = m - B k - 3 := by omega
      rw [x, y]
      simp [step, large, even]
    · have x : N (k + 1) = (3 * N k + 5) / 2 := by omega
      have y : m - B (k + 1) = m - B k - 2 := by omega
      rw [x, y]
      simp [step, large, even]

lemma reset_odd (n r : ℕ) (small : r ≤ 2) (odd : (n + r) % 2 = 1) :
    step (n, r) = some (0, 3 * (n + r) - r / 2) := by
  have low : ¬ 3 ≤ r := by omega
  by_cases two : r = 2
  · have hn : n % 2 = 1 := by omega
    rw [show 3 * (n + r) - r / 2 = 3 * n + 5 by omega]
    simp [step, two, hn]
  · have hr : r / 2 = 0 := by omega
    simp [step, low, two, odd, hr]

lemma epochs (h₁ : H1) (h₂ : H2) (N B K A : ℕ → ℕ) (init : N 0 = 0)
    (advance : ∀ k, N (k + 1) = (3 * N k + 6) / 2) (zero : B 0 = 0)
    (cost : ∀ k, B (k + 1) = B k + 3 - N k % 2)
    (cut : ∀ m, B (K m) ≤ m ∧ m ≤ B (K m) + 2 ∧ ∀ j, j < K m → B j + 3 ≤ m)
    (first : A 0 = 3) (reset : ∀ i, A (i + 1) =
      3 * (N (K (A i)) + (A i - B (K (A i)))) - (A i - B (K (A i))) / 2)
    (i : ℕ) :
    (∀ j, j < i → (N (K (A j)) + (A j - B (K (A j)))) % 2 = 1) ∧
    ∃ t, i ≤ t ∧ run t = some (0, A i) := by
  induction i with
  | zero =>
    refine ⟨?_, 0, Nat.le_refl 0, ?_⟩
    · intro j hj
      omega
    · rw [first]
      rfl
  | succ i ih =>
    obtain ⟨past, t, ht, start⟩ := ih
    obtain ⟨_, hi, prior⟩ := cut (A i)
    have small : A i - B (K (A i)) ≤ 2 := by omega
    have odd : (N (K (A i)) + (A i - B (K (A i)))) % 2 = 1 := by
      by_cases two : A i - B (K (A i)) = 2
      · have := h₁ N B K A init advance zero cost cut first reset i past two
        omega
      · exact h₂ N B K A init advance zero cost cut first reset i past (by omega)
    have hit := drain_trace N B init advance zero cost (A i) t (K (A i)) start prior
    refine ⟨?_, t + K (A i) + 1, by omega, ?_⟩
    · intro j hj
      by_cases eq : j = i
      · rw [eq]
        exact odd
      · exact past j (by omega)
    · rw [run, hit, reset i]
      exact reset_odd _ _ small odd

theorem main : H1 → H2 → type_of% @OMA.S_bb6_reset_counter.main := by
  intro h₁ h₂ n stop
  let N : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ x => (3 * x + 6) / 2)
  let B : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun k b => b + 3 - N k % 2)
  have cost : ∀ k, B (k + 1) = B k + 3 - N k % 2 := fun _ => rfl
  let K : ℕ → ℕ := fun m => Classical.choose (crossing N B rfl cost m)
  have cut : ∀ m, B (K m) ≤ m ∧ m ≤ B (K m) + 2 ∧ ∀ j, j < K m → B j + 3 ≤ m :=
    fun m => Classical.choose_spec (crossing N B rfl cost m)
  let A : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 3
    (fun _ m => 3 * (N (K m) + (m - B (K m))) - (m - B (K m)) / 2)
  obtain ⟨_, t, ht, hit⟩ := epochs h₁ h₂ N B K A rfl (fun _ => rfl) rfl cost cut rfl
    (fun _ => rfl) n
  have stays (k : ℕ) : run (n + k) = none := by
    induction k with
    | zero => exact stop
    | succ k ih =>
      rw [show n + (k + 1) = n + k + 1 by omega, run, ih]
      rfl
  have dead := stays (t - n)
  rw [show n + (t - n) = t by omega, hit] at dead
  cases dead

end OMA.R_bb6_reset_counter_R1
