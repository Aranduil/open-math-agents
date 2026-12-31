import OMAReductions.R_oeis_a091508_R1_H2_R1

-- Reduction oeis-a091508.R1.H2.R1.H1.R1
-- Credit: @Zihanbubu

/-!
The parent merges a class of even starts into odd starts. Here we
minimize *within* the odd starts, at the fourth term. For a large
fourth term y the only possible predecessors are 3y-14, 2y-5 and
4y-5. If y is odd and not divisible by three, the middle expression
wins. Otherwise there is only one choice. The representative classes
occupy 22 of the 36 odd residues modulo 72.

This is a partial thinning, not a claim that a fixed horizon gives
descent for every start. See also @vavo's discussion of collisions
on A091508 (board note 2810480).
-/

namespace OMA.R_oeis_a091508_R1_H2_R1_H1_R1

open OMA.S_oeis_a091508

def H1 : Prop :=
  ∀ n : ℕ, 149 ≤ n → n % 2 = 1 →
    ∃ m : ℕ, 73 ≤ m ∧ m % 2 = 1 ∧
      ((m % 3 ≠ 1 ∧ m % 4 = 1) ∨ (149 ≤ m ∧
        (m % 9 = 4 ∨ (m % 3 ≠ 1 ∧ m % 8 = 3)))) ∧
      b m 3 = b n 3 ∧
      ∀ x : ℕ, x % 2 = 1 → b x 3 = b n 3 → m ≤ x

def H2 : Prop :=
  ∀ m : ℕ, 149 ≤ m → m % 2 = 1 →
    (m % 9 = 4 ∨ (m % 3 ≠ 1 ∧ m % 8 ≠ 7)) → ∃ j, b m j = 1

private lemma second (n : ℕ) (ho : n % 2 = 1) : b n 1 = n+2 := by
  change (if Nat.gcd 2 n = 1 then n+2 else n / Nat.gcd 2 n) = _
  have hg : Nat.gcd 2 n = 1 := by rw [Nat.gcd_rec, ho]; decide
  rw [if_pos hg]

private lemma third (n : ℕ) (ho : n % 2 = 1) :
    b n 2 = if n % 3 = 1 then (n+2)/3 else n+5 := by
  change (if Nat.gcd 3 (b n 1) = 1 then b n 1 + 3 else b n 1 / Nat.gcd 3 (b n 1)) = _
  rw [second _ ho]
  simp only [Nat.gcd_rec 3 (n+2)]
  rcases (show (n+2)%3 = 0 ∨ (n+2)%3 = 1 ∨ (n+2)%3 = 2 by omega) with h|h|h
  · have he : n%3 = 1 := by omega
    simp only [h, he, if_true]
    rfl
  · have he : n%3 ≠ 1 := by omega
    simp only [h, if_neg he]
    rfl
  · have he : n%3 ≠ 1 := by omega
    simp only [h, if_neg he]
    rfl

private lemma classify (n : ℕ) (ho : n % 2 = 1) :
    (n + 14 = 3 * b n 3 ∧ b n 3 % 2 = 1) ∨
    (n + 5 = 2 * b n 3 ∧ b n 3 % 2 = 1 ∧ b n 3 % 3 ≠ 0) ∨
    (n + 5 = 4 * b n 3 ∧ b n 3 % 3 ≠ 0) := by
  have e : b n 3 = if Nat.gcd 4 (b n 2) = 1 then b n 2 + 4
      else b n 2 / Nat.gcd 4 (b n 2) := rfl
  rw [e, third _ ho]
  by_cases h : n%3 = 1
  · rw [if_pos h]
    have hg : Nat.gcd 4 ((n+2)/3) = 1 := by
      rw [Nat.gcd_rec]
      rcases (show (n+2)/3%4 = 1 ∨ (n+2)/3%4 = 3 by omega) with hh|hh <;>
        rw [hh] <;> decide
    rw [if_pos hg]
    left; omega
  · rw [if_neg h]
    rcases (show (n+5)%4 = 0 ∨ (n+5)%4 = 2 by omega) with r|r
    · have hg : Nat.gcd 4 (n+5) = 4 := by rw [Nat.gcd_rec,r]; decide
      simp only [hg, if_neg (by decide : ¬ 4 = 1)]
      right; right; omega
    · have hg : Nat.gcd 4 (n+5) = 2 := by rw [Nat.gcd_rec,r]; decide
      simp only [hg, if_neg (by decide : ¬ 2 = 1)]
      right; left; omega

theorem representatives : H1 := by
  intro n hn ho
  let y := b n 3
  have hc := classify n ho
  have big : 39 ≤ b n 3 := by omega
  by_cases nice : b n 3 % 2 = 1 ∧ b n 3 % 3 ≠ 0
  · let m := 2*y - 5
    have rel : m+5 = 2*b n 3 := by dsimp [m,y]; omega
    have om : m%2 = 1 := by omega
    refine ⟨m, by omega, om, Or.inl ⟨by omega,by omega⟩, ?_, ?_⟩
    · have := classify m om
      omega
    · intro x ox eq
      have hx := classify x ox
      rw [eq] at hx
      omega
  · refine ⟨n, by omega, ho, Or.inr ⟨hn, ?_⟩, rfl, ?_⟩
    · omega
    · intro x ox eq
      have hx := classify x ox
      rw [eq] at hx
      omega

private lemma small (n : ℕ) (h : 73 ≤ n) (hu : n < 149)
    (r : n%3 ≠ 1 ∧ n%4 = 1) : ∃ j, b n j = 1 := by
  have l : n = 77 ∨ n = 81 ∨ n = 89 ∨ n = 93 ∨ n = 101 ∨ n = 105 ∨
      n = 113 ∨ n = 117 ∨ n = 125 ∨ n = 129 ∨ n = 137 ∨ n = 141 := by omega
  rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨9, by decide +kernel⟩
  · exact ⟨21, by decide +kernel⟩
  · exact ⟨135, by decide +kernel⟩
  · exact ⟨14, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨12, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨10, by decide +kernel⟩
  · exact ⟨24, by decide +kernel⟩
  · exact ⟨15, by decide +kernel⟩
  · exact ⟨110, by decide +kernel⟩

theorem main : H1 → H2 → OMA.R_oeis_a091508_R1_H2_R1.H1 := by
  intro h1 h2 n hn ho
  obtain ⟨m, hm, om, shape, eq, _⟩ := h1 n hn ho
  have hit : ∃ j, b m j = 1 := by
    by_cases big : 149 ≤ m
    · exact h2 m big om (by omega)
    · exact small m hm (by omega) (by omega)
  obtain ⟨j,hj⟩ := hit
  have large : 3 ≤ j := by
    by_contra! e
    interval_cases j
    · rw [b] at hj; omega
    · rw [second m om] at hj; omega
    · rw [third m om] at hj; split at hj <;> omega
  have sync (k : ℕ) : b m (3+k) = b n (3+k) := by
    induction k with
    | zero => exact eq
    | succ k ih =>
      rw [← Nat.add_assoc, b, b, ih]
  have same := sync (j-3)
  rw [Nat.add_sub_of_le large] at same
  exact ⟨j,same.symm.trans hj⟩

end OMA.R_oeis_a091508_R1_H2_R1_H1_R1
