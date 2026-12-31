import OMAStatements.S_bb6_triple_counter

-- Reduction bb6-triple-counter.R1 of Three counters with resets: does the machine stop?
-- Credit: @thatoneguy006
-- Analysis by mxdys: https://wiki.bbchallenge.org/wiki/1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE
-- Thanks to @perturbedmuffin and @tygyh for the accelerated recurrence and endpoint tests.

namespace OMA.R_bb6_triple_counter_R1

open OMA.S_bb6_triple_counter

-- C k is the third counter after k decrements and all their drains.
-- A i is a fresh first counter. Only indices with successful earlier resets
-- are tested. The final bit is the second-lowest bit of C (A i - 2).

/-- Exclude low bits 00 on the penultimate input to the recurrence. -/
def H1 : Prop :=
  ∀ C A : ℕ → ℕ, C 0 = 0 →
    (∀ k, C (k + 1) = 2 + 4 * (C (k - 1) % 2) + 3 * (C k / 2)) →
    A 0 = 3 → (∀ i, A (i + 1) = 2 * C (A i) + 9) →
    ∀ i, (∀ j, j < i → C (A j - 1) % 2 = 1) → C (A i - 2) % 4 ≠ 0

/-- Exclude low bits 01 on the same reachable inputs. -/
def H2 : Prop :=
  ∀ C A : ℕ → ℕ, C 0 = 0 →
    (∀ k, C (k + 1) = 2 + 4 * (C (k - 1) % 2) + 3 * (C k / 2)) →
    A 0 = 3 → (∀ i, A (i + 1) = 2 * C (A i) + 9) →
    ∀ i, (∀ j, j < i → C (A j - 1) % 2 = 1) → C (A i - 2) % 4 ≠ 1

/-- Each pair removed from the second counter costs one literal transition. -/
lemma drain (a r q c t : ℕ) (h : run t = some (a, 2 * q + r, c)) :
    run (t + q) = some (a, r, c + 3 * q) := by
  induction q generalizing c t with
  | zero => simpa using h
  | succ q ih =>
    rw [show 2 * (q + 1) + r = 2 * q + r + 2 by omega] at h
    have next : run (t + 1) = some (a, 2 * q + r, c + 3) := by
      rw [run, h]
      rfl
    rw [show t + (q + 1) = t + 1 + q by omega,
        show c + 3 * (q + 1) = c + 3 + 3 * q by omega]
    exact ih (c + 3) (t + 1) next

/-- Every compressed state occurs in the actual run. Truncated subtraction gives
C 0 for the missing predecessor in the first round, whose bit is zero. -/
lemma trace_rounds (C : ℕ → ℕ) (init : C 0 = 0)
    (update : ∀ k, C (k + 1) = 2 + 4 * (C (k - 1) % 2) + 3 * (C k / 2))
    (a t : ℕ) (start : run t = some (a, 0, 0)) (k : ℕ) (hk : k ≤ a) :
    ∃ s, t ≤ s ∧ run s = some (a - k, C (k - 1) % 2, C k) := by
  induction k with
  | zero =>
    refine ⟨t, Nat.le_refl t, ?_⟩
    simpa [init] using start
  | succ k ih =>
    obtain ⟨s, ts, hit⟩ := ih (by omega)
    rw [show a - k = a - (k + 1) + 1 by omega] at hit
    have next : run (s + 1) = some (a - (k + 1), C k, 2 + 4 * (C (k - 1) % 2)) := by
      have bit : C (k - 1) % 2 = 0 ∨ C (k - 1) % 2 = 1 := by omega
      rcases bit with bit | bit
      · rw [bit] at hit ⊢
        rw [run, hit]
        rfl
      · rw [bit] at hit ⊢
        rw [run, hit]
        rfl
    have lifted : run (s + 1) = some (a - (k + 1), 2 * (C k / 2) + C k % 2,
        2 + 4 * (C (k - 1) % 2)) := by
      rw [show 2 * (C k / 2) + C k % 2 = C k by omega]
      exact next
    refine ⟨s + 1 + C k / 2, by omega, ?_⟩
    rw [show k + 1 - 1 = k by omega, update k]
    exact drain _ _ _ _ _ lifted

lemma endpoint_bit (C : ℕ → ℕ)
    (update : ∀ k, C (k + 1) = 2 + 4 * (C (k - 1) % 2) + 3 * (C k / 2))
    (a : ℕ) (ha : 2 ≤ a) (h₀ : C (a - 2) % 4 ≠ 0) (h₁ : C (a - 2) % 4 ≠ 1) :
    C (a - 1) % 2 = 1 := by
  rw [show a - 1 = a - 2 + 1 by omega, update (a - 2)]
  omega

/-- One more successful endpoint gives a strictly later epoch in literal time. -/
lemma epochs (h₀ : H1) (h₁ : H2) (C A : ℕ → ℕ) (init : C 0 = 0)
    (update : ∀ k, C (k + 1) = 2 + 4 * (C (k - 1) % 2) + 3 * (C k / 2))
    (first : A 0 = 3) (reset : ∀ i, A (i + 1) = 2 * C (A i) + 9) (i : ℕ) :
    (∀ j, j < i → C (A j - 1) % 2 = 1) ∧ ∃ t, i ≤ t ∧ run t = some (A i, 0, 0) := by
  induction i with
  | zero =>
    refine ⟨?_, 0, Nat.le_refl 0, ?_⟩
    · intro j hj
      omega
    · rw [first]
      rfl
  | succ i ih =>
    obtain ⟨past, t, ht, start⟩ := ih
    have len : 2 ≤ A i := by
      cases i with
      | zero => omega
      | succ j => rw [reset j]; omega
    have bit := endpoint_bit C update (A i) len
      (h₀ C A init update first reset i past) (h₁ C A init update first reset i past)
    obtain ⟨s, ts, hit⟩ := trace_rounds C init update (A i) t start (A i) (Nat.le_refl _)
    rw [Nat.sub_self, bit] at hit
    refine ⟨?_, s + 1, by omega, ?_⟩
    · intro j hj
      by_cases eq : j = i
      · rw [eq]
        exact bit
      · exact past j (by omega)
    · rw [run, hit, reset i]
      rfl

theorem main : H1 → H2 → type_of% @OMA.S_bb6_triple_counter.main := by
  intro h₀ h₁ n stop
  let pair : ℕ → ℕ × ℕ := Nat.rec (motive := fun _ => ℕ × ℕ) (0, 0)
    (fun _ p => (p.2, 2 + 4 * (p.1 % 2) + 3 * (p.2 / 2)))
  let C : ℕ → ℕ := fun k => (pair k).2
  let A : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 3 (fun _ a => 2 * C a + 9)
  have update : ∀ k, C (k + 1) = 2 + 4 * (C (k - 1) % 2) + 3 * (C k / 2) := by
    intro k
    cases k <;> rfl
  obtain ⟨_, t, ht, hit⟩ := epochs h₀ h₁ C A rfl update rfl (fun _ => rfl) n
  have stays (k : ℕ) : run (n + k) = none := by
    induction k with
    | zero => exact stop
    | succ k ih =>
      rw [show n + (k + 1) = n + k + 1 by omega, run, ih]
      rfl
  have dead := stays (t - n)
  rw [show n + (t - n) = t by omega, hit] at dead
  cases dead

end OMA.R_bb6_triple_counter_R1
