import OMAReductions.R_oeis_a306698_R1_H2_R1

-- Reduction of oeis-a306698.R1.H2.R1.H2
-- Credit: @xiao212o
-- Only two kinds of persistent gaps need attention. Both are detected
-- from a finite prefix. Their repair is a collision on one of two lines
-- in the stream of fresh subtraction outputs, without searching additions.
namespace OMA.R_oeis_a306698_R1_H2_R1_H2_R1

open OMA.S_oeis_a306698

/-- A subtraction immediately after the upper neighbour. -/
def H1 : Prop :=
  ∀ m n : ℕ, m % 3 = 1 → n ≤ m + 3 → sequence n = m + 3 →
    m ∉ (state (m + 6)).2 →
    sequence (n + 1) < sequence n →
    ∃ t : ℕ, m + 3 < t ∧ sequence t < sequence (t - 1) ∧
      (sequence t = m + t + 3 ∨ sequence t = m + 2*t + 2)

/-- The upper neighbour is followed by an addition and a subtraction. -/
def H2 : Prop :=
  ∀ m n : ℕ, m % 3 = 1 → n ≤ m + 3 → sequence n = m + 3 →
    m ∉ (state (m + 6)).2 →
    sequence (n + 1) = sequence n + (n + 1) →
    sequence (n + 2) < sequence (n + 1) →
    ∃ t : ℕ, m + 3 < t ∧ sequence t < sequence (t - 1) ∧
      (sequence t = m + t + 3 ∨ sequence t = m + 2*t + 2)

lemma step_eq (n : ℕ) :
    sequence (n+1) =
      if 2*(n+1) < sequence n ∧ sequence n - 2*(n+1) ∉ (state n).2
      then sequence n - 2*(n+1) else sequence n + (n+1) := by
  simp only [sequence, state] <;>
    first
    | rfl
    | split <;> first | rfl | (split <;> first | rfl | contradiction)

lemma hist (n m : ℕ) :
    m ∈ (state n).2 ↔ ∃ i ≤ n, sequence i = m := by
  induction n with
  | zero =>
    simp [sequence, state, eq_comm]
  | succ n ih =>
    have h : (state (n+1)).2 = insert (sequence (n+1)) (state n).2 := by
      simp only [sequence, state]
    rw [h, Finset.mem_insert, ih]
    constructor
    · rintro (e | ⟨i, hi, he⟩)
      · exact ⟨n+1, le_rfl, e.symm⟩
      · exact ⟨i, by omega, he⟩
    · rintro ⟨i, hi, he⟩
      by_cases h : i = n+1
      · subst i
        exact Or.inl he.symm
      · exact Or.inr ⟨i, by omega, he⟩

lemma move_step (n : ℕ) :
    sequence (n+1) + 2*(n+1) = sequence n ∨
    sequence (n+1) = sequence n + (n+1) := by
  rw [step_eq n]
  split <;> omega

-- Every bounded set is eventually left forever. A late occurrence
-- must be a subtraction, so it cannot repeat any earlier occurrence.
lemma eventual_lower (b : ℕ) : ∃ N : ℕ, ∀ i ≥ N, b ≤ sequence i := by
  induction b with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases occurs : ∃ j, sequence j = b
    · obtain ⟨j,hj⟩ := occurs
      refine ⟨N+j+b+1, ?_⟩
      intro i hi
      have lo := hN i (by omega)
      suffices sequence i ≠ b by omega
      intro eq
      cases i with
      | zero => omega
      | succ i =>
        have old := (hist i b).mpr ⟨j, by omega, hj⟩
        rw [step_eq i] at eq
        split at eq
        · rename_i h
          apply h.2
          rw [eq]
          exact old
        · omega
    · refine ⟨N, ?_⟩
      intro i hi
      have lo := hN i hi
      have ne : sequence i ≠ b := fun e => occurs ⟨i,e⟩
      omega

lemma residue (j : ℕ) : sequence (3*j+1) % 3 = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have a := move_step (3*j+1)
    have b := move_step (3*j+2)
    have c := move_step (3*j+3)
    rw [show 3*j+1+1 = 3*j+2 by omega] at a
    rw [show 3*j+2+1 = 3*j+3 by omega] at b
    rw [show 3*j+3+1 = 3*j+4 by omega] at c
    rw [show 3*(j+1)+1 = 3*j+4 by omega]
    rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;> omega

lemma force_hit (m i : ℕ) (pos : 0 < m)
    (e : sequence i = m + 2*(i+1)) : m ∈ Set.range sequence := by
  by_cases old : m ∈ (state i).2
  · obtain ⟨j,_,hj⟩ := (hist i m).mp old
    exact ⟨j,hj⟩
  · refine ⟨i+1, ?_⟩
    have sub : sequence i - 2*(i+1) = m := by omega
    have ok : 2*(i+1) < sequence i ∧ sequence i - 2*(i+1) ∉ (state i).2 := by
      rw [sub]
      exact ⟨by omega,old⟩
    rw [step_eq i, if_pos ok, sub]

lemma descend (h1 : H1) (h2 : H2) (m : ℕ) (hm : m % 3 = 1)
    (upper : m+3 ∈ Set.range sequence) : m ∈ Set.range sequence := by
  obtain ⟨n,hn⟩ := upper
  by_cases old : m ∈ (state (m+6)).2
  · obtain ⟨j,_,hj⟩ := (hist _ _).mp old
    exact ⟨j,hj⟩
  have repair : (∃ t : ℕ, m + 3 < t ∧ sequence t < sequence (t - 1) ∧
      (sequence t = m + t + 3 ∨ sequence t = m + 2*t + 2)) →
      m ∈ Set.range sequence := by
    rintro ⟨t,ht,_,e|e⟩
    · apply force_hit m (t+1) (by omega)
      rcases move_step t with u|u <;> omega
    · exact force_hit m t (by omega) (by omega)
  rcases move_step n with a|a
  · exact repair (h1 m n hm (by omega) hn old (by omega))
  · have nextMove := move_step (n+1)
    rw [show n+1+1 = n+2 by omega] at nextMove
    rcases nextMove with b|b
    · exact repair (h2 m n hm (by omega) hn old a (by omega))
    · exact force_hit m (n+2) (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a306698_R1_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨N,hN⟩ := eventual_lower (3*k+1)
  have big := hN (3*N+1) (by omega)
  have rem := residue N
  have down (d : ℕ) (h : 3*(k+d)+1 ∈ Set.range sequence) :
      3*k+1 ∈ Set.range sequence := by
    induction d with
    | zero => exact h
    | succ d ih =>
      apply ih
      apply descend h1 h2 (3*(k+d)+1) (by omega)
      rw [show 3*(k+d)+1+3 = 3*(k+(d+1))+1 by omega]
      exact h
  apply down (sequence (3*N+1) / 3 - k)
  exact ⟨3*N+1, by omega⟩

end OMA.R_oeis_a306698_R1_H2_R1_H2_R1
