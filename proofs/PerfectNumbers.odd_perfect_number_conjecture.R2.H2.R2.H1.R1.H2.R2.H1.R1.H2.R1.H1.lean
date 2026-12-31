import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H1_R1_H2_R1

-- Credit: @s618392
-- Vacuous: the smallest prime factor r of D satisfies r^4 ≤ D ≤ 1850, so r ≤ 6; D odd and
-- prime to 3 forces r = 5, hence 625 ∣ D, and no odd multiple of 625 lies in (925, 1850].

namespace OMA.OPN1850Vac

theorem vac (D : ℕ) (h1 : 925 < D) (h2 : D ≤ 1850) (ho : Odd D) (h3 : ¬ 3 ∣ D)
    (h4 : ∀ r : ℕ, r.Prime → r ∣ D → r ^ 4 ∣ D) : False := by
  have hp : D.minFac.Prime := Nat.minFac_prime (by omega)
  have hd : D.minFac ∣ D := Nat.minFac_dvd D
  have h44 := h4 _ hp hd
  have hle : D.minFac ^ 4 ≤ D := Nat.le_of_dvd (by omega) h44
  obtain ⟨k, hk⟩ := ho
  generalize D.minFac = r at hp hd h44 hle
  have h2le := hp.two_le
  have hr : r ≤ 6 := by
    by_contra h
    push_neg at h
    have : 7 ^ 4 ≤ r ^ 4 := Nat.pow_le_pow_left h 4
    omega
  interval_cases r
  · omega
  · exact h3 hd
  · norm_num at hp
  · norm_num at h44; omega
  · norm_num at hp

end OMA.OPN1850Vac

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro D h1 h2 ho h3 h4
  exact (OMA.OPN1850Vac.vac D h1 h2 ho h3 h4).elim
