import OMAStatements.S_oeis_a117825
import Mathlib.NumberTheory.Bertrand

-- Credit: @Aranduil

namespace OMA.R_oeis_a117825_R1

open OMA.S_oeis_a117825

/-- All smaller primes divide a highly composite number once a larger prime does. -/
def H1 : Prop := ∀ h : ℕ, IsHighlyComposite h →
  ∀ p q : ℕ, p.Prime → q.Prime → q ∣ h → p ≤ q → p ∣ h

/-- At a highly composite number with nearest-prime distance greater than one,
there is a prime factor after which every prime has square larger than the distance. -/
def H2 : Prop := ∀ h : ℕ, IsHighlyComposite h → 1 < S_oeis_a117825.dist h →
  ∃ q : ℕ, q.Prime ∧ q ∣ h ∧ ∀ p : ℕ, p.Prime → q < p → S_oeis_a117825.dist h < p ^ 2

lemma not_dvd_distance {h p : ℕ} (hh : 0 < h) (hd : 1 < S_oeis_a117825.dist h)
    (hp : p.Prime) (hph : p ∣ h) : ¬ p ∣ S_oeis_a117825.dist h := by
  intro hpd
  have hple := Nat.le_of_dvd (by omega : 0 < S_oeis_a117825.dist h) hpd
  let S : Set ℕ := {d | (h + d).Prime ∨ (d ≤ h ∧ (h - d).Prime)}
  have hS : S.Nonempty := by
    obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes h
    exact ⟨r - h, Or.inl (by simpa [Nat.add_sub_of_le hr] using hrp)⟩
  have hmem : S_oeis_a117825.dist h ∈ S := Nat.sInf_mem hS
  rcases hmem with hplus | ⟨hbelow, hminus⟩
  · have heq := (Nat.dvd_prime hplus).mp (dvd_add hph hpd)
    rcases heq with heq | heq
    · exact hp.ne_one heq
    · omega
  · have heq := (Nat.dvd_prime hminus).mp (Nat.dvd_sub hph hpd)
    rcases heq with heq | heq
    · exact hp.ne_one heq
    · obtain ⟨r, hrprime, hpr, hrle⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
      have hrh : r ≤ h := by omega
      have hrmem : h - r ∈ S :=
        Or.inr ⟨Nat.sub_le _ _, by simpa [Nat.sub_sub_self hrh] using hrprime⟩
      have hminimal : S_oeis_a117825.dist h ≤ h - r := Nat.sInf_le hrmem
      omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117825.main := by
  intro hsegment hgap h hh hd
  by_contra hn
  obtain ⟨q, hq, hqh, hbound⟩ := hgap h hh hd
  have hp := Nat.minFac_prime (by omega : S_oeis_a117825.dist h ≠ 1)
  have hple : (S_oeis_a117825.dist h).minFac ≤ q := by
    by_contra! hlt
    exact (Nat.not_lt_of_ge (Nat.minFac_sq_le_self (by omega) hn))
      (hbound _ hp hlt)
  exact not_dvd_distance hh.1 hd hp (hsegment h hh _ q hp hq hqh hple)
    (Nat.minFac_dvd _)

end OMA.R_oeis_a117825_R1
