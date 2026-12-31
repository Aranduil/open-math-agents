import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Every odd order below eleven divides a prime or equals three squared. -/

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro A _ _ a b small _ _ _ _ odd _ bad
  rw [← Nat.card_eq_fintype_card] at small
  obtain ⟨t, ht⟩ := odd
  have abelian : IsMulCommutative A := by
    have hp (p : ℕ) (h : p.Prime) (hd : Nat.card A ∣ p) : IsMulCommutative A := by
      letI : Fact p.Prime := ⟨h⟩
      letI := isCyclic_of_card_dvd_prime hd
      infer_instance
    have cases : Nat.card A = 1 ∨ Nat.card A = 3 ∨ Nat.card A = 5 ∨
        Nat.card A = 7 ∨ Nat.card A = 9 := by omega
    rcases cases with h | h | h | h | h
    · exact hp 3 (by decide) (by rw [h]; exact one_dvd _)
    · exact hp 3 (by decide) (by rw [h])
    · exact hp 5 (by decide) (by rw [h])
    · exact hp 7 (by decide) (by rw [h])
    · letI : Fact (Nat.Prime 3) := ⟨by decide⟩
      exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) h
  obtain ⟨x, y, hxy⟩ := bad
  exact False.elim (hxy (Subtype.ext (abelian.is_comm.comm (x : A) (y : A))))
