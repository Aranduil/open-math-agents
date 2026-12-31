import OMAReductions.R_mo_106394_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_106394_R1_H2

lemma h2_holds : OMA.R_mo_106394_R1.H2 := by
  intro m hm k hk
  have hne : ({q : ℕ | q.Prime ∧ primorial k + 1 < q} : Set ℕ).Nonempty := by
    obtain ⟨q, hle, hqp⟩ := Nat.exists_infinite_primes (primorial k + 2)
    exact ⟨q, hqp, by omega⟩
  have hmem : sInf {q : ℕ | q.Prime ∧ primorial k + 1 < q} ∈
      ({q : ℕ | q.Prime ∧ primorial k + 1 < q} : Set ℕ) :=
    Nat.sInf_mem hne
  rw [← hk] at hmem
  rcases hmem with ⟨hq_prime, _⟩
  have hp_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
  by_contra hlt
  have hle : m.minFac ≤ k := by omega
  have hdvd_prim : m.minFac ∣ primorial k := hp_prime.dvd_primorial_iff.2 hle
  have hdvd_sum : m.minFac ∣ m + primorial k := dvd_add (Nat.minFac_dvd m) hdvd_prim
  have heq : m.minFac = m + primorial k :=
    (Nat.dvd_prime_two_le hq_prime hp_prime.two_le).1 hdvd_sum
  have hpos : 0 < primorial k := primorial_pos k
  have hmin_le : m.minFac ≤ m := Nat.minFac_le (by omega)
  omega

end OMA.P_mo_106394_R1_H2

theorem OMA.solution : OMA.R_mo_106394_R1.H2 :=
  OMA.P_mo_106394_R1_H2.h2_holds
