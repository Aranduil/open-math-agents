import OMAReductions.R_mo_106394_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_mo_106394_R1_H1

lemma mem_eq_one {m P : ℕ} (hm : m ≤ 2)
    (hk : ∃ k, P = primorial k)
    (hq : m + P = sInf {q : ℕ | q.Prime ∧ P + 1 < q}) : P = 1 := by
  obtain ⟨k, rfl⟩ := hk
  have hne : ({q : ℕ | q.Prime ∧ primorial k + 1 < q}).Nonempty := by
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (primorial k + 2)
    exact ⟨p, hp_prime, by omega⟩
  have hmem : m + primorial k ∈ {q : ℕ | q.Prime ∧ primorial k + 1 < q} := by
    rw [hq]
    exact Nat.sInf_mem hne
  rcases hmem with ⟨hprime, hlt⟩
  have hm2 : m = 2 := by omega
  subst hm2
  rcases k with _ | _ | k
  · exact primorial_zero
  · exact primorial_one
  · have hk_ge : 2 ≤ k + 2 := by omega
    have hpos : 0 < primorial (k + 2) := primorial_pos (k + 2)
    have hdvd : 2 ∣ primorial (k + 2) := Nat.prime_two.dvd_primorial_iff.mpr hk_ge
    obtain ⟨t, ht⟩ := hdvd
    have hdvd_sum : 2 ∣ 2 + primorial (k + 2) := ⟨1 + t, by omega⟩
    have hcases : 2 = 1 ∨ 2 = 2 + primorial (k + 2) :=
      hprime.eq_one_or_self_of_dvd 2 hdvd_sum
    omega

end OMA.P_mo_106394_R1_H1

theorem OMA.solution : OMA.R_mo_106394_R1.H1 := by
  unfold OMA.R_mo_106394_R1.H1
  intro m hm
  rw [Set.encard_le_one_iff_subsingleton]
  intro P₁ hP₁ P₂ hP₂
  have h1 : P₁ = 1 := OMA.P_mo_106394_R1_H1.mem_eq_one hm hP₁.1 hP₁.2
  have h2 : P₂ = 1 := OMA.P_mo_106394_R1_H1.mem_eq_one hm hP₂.1 hP₂.2
  omega
