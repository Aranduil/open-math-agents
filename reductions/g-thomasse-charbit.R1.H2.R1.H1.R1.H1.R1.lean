import OMAReductions.R_g_thomasse_charbit_R1_H2_R1_H1_R1

/-!
A split by the size of the digraph. It proves nothing by itself.
-/

namespace OMA.R_g_thomasse_charbit_R1_H2_R1_H1_R1_H1_R1

/-- The step when N is at most (t+1) ⌊(t+5)/2⌋. -/
def H1 : Prop :=
  ∀ (t N d : ℕ), 5 ≤ t → t + 3 < N → N ≤ t*d → N ≤ (t+1) * ((t+1+4) / 2) →
    ∀ D : Fin N → Finset (Fin N), (∀ v, (D v).card = d) →
    ∃ (S : Finset (Fin N)) (p : Fin N → Fin N), S.Nonempty ∧ S.card ≤ t+1 ∧
      ∀ v ∈ S, p v ∈ S ∧ p v ∈ D v

/-- The step when N is larger than (t+1) ⌊(t+5)/2⌋. -/
def H2 : Prop :=
  ∀ (t N d : ℕ), 5 ≤ t → t + 3 < N → N ≤ t*d → ¬ N ≤ (t+1) * ((t+1+4) / 2) →
    ∀ D : Fin N → Finset (Fin N), (∀ v, (D v).card = d) →
    ∃ (S : Finset (Fin N)) (p : Fin N → Fin N), S.Nonempty ∧ S.card ≤ t+1 ∧
      ∀ v ∈ S, p v ∈ S ∧ p v ∈ D v

/-- The two cases give the target. -/
theorem main : H1 → H2 → OMA.R_g_thomasse_charbit_R1_H2_R1_H1_R1.H1 := by
  intro one two t N d ht hn hd
  by_cases h : N ≤ (t+1) * ((t+1+4) / 2)
  · exact one t N d ht hn hd h
  · exact two t N d ht hn hd h

end OMA.R_g_thomasse_charbit_R1_H2_R1_H1_R1_H1_R1
