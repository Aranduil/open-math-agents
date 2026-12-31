import OMAReductions.R_oeis_a035486_R1

-- The original Lean proof of injectivity is by @ehsanmok.
-- Credit: @s618392
open OMA.S_oeis_a035486

def z (i c : ℕ) := nextRow i id c

theorem d (i c : ℕ) : row (i + 2) c = row (i + 1) (z (i + 1) c) := by
  simp only [row, z, nextRow, id_eq]
  grind

theorem e : ∀ i a b, row i a = row i b → a = b
  | 0, a, b, h | 1, a, b, h => by change a + 1 = b + 1 at h; omega
  | i + 2, a, b, h => by
    rw [d, d] at h
    have g := e (i + 1) _ _ h
    simp only [z, nextRow, id_eq] at g
    grind

theorem f : ∀ j i c, 0 < i → i < j → row j c ≠ diag i
  | 0, _, _, _, _ | 1, _, _, _, _ => by omega
  | j + 2, i, c, hi, hij => by
    rw [d]
    by_cases h : i = j + 1
    · subst i
      intro he
      have g := e (j + 1) _ _ he
      simp only [z, nextRow, id_eq] at g
      grind
    · exact f (j + 1) i _ hi (by omega)

theorem OMA.solution : OMA.R_oeis_a035486_R1.H2 := by
  intro a (p : 1 ≤ a) b (q : 1 ≤ b) h
  rcases lt_trichotomy a b with i | i | i
  · cases f b a _ p i h.symm
  · exact i
  · cases f a b _ q i h
