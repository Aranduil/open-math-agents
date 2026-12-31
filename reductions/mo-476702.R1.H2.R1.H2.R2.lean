import OMAReductions.R_mo_476702_R1_H2_R1
import Mathlib

/-!
# One-block reduction of a square divisor of a factorial sum

Source: https://mathoverflow.net/questions/476702
Credit: @retiredrats
Based on @MBimrose's reduction mo-476702.R1 (freezing at 2p-1)
and @walterreade's small-prime split. Put A(n) = 1! + ... + n!.

H1 uses the gcd of A(n) with a shorter factorial to treat all n
at once. H2 gives the exact square-divisibility test for every n at least 2p.
It eliminates the second block p!, ..., (2p-1)! using Wilson.
H3 only concerns primes with A(p-1) equal to p modulo p^2.
For each of those exceptional primes it suffices to find one larger
prime divisor at each n from 2p onwards.
-/

namespace OMA.R_mo_476702_R1_H2_R1_H2_R2
open Finset OMA.R_mo_476702_R1

def H1 : Prop :=
  ∀ k n : ℕ, 11 ≤ k → k ≤ 65536 → k ≤ n →
    Nat.gcd (∑ j ∈ Icc 1 n, j.factorial) k.factorial = 99

def H2 : Prop :=
  ∀ p n : ℕ, p.Prime → 2*p ≤ n →
    (p^2 ∣ ∑ j ∈ Icc 1 n, j.factorial ↔
      (∑ j ∈ Icc 1 (p-1), j.factorial) ≡ p [MOD p^2])

def H3 : Prop :=
  ∀ p : ℕ, 65536 < p → p.Prime →
    (∑ j ∈ Icc 1 (p-1), j.factorial) ≡ p [MOD p^2] →
    ∀ n : ℕ, 2*p ≤ n →
      ∃ q : ℕ, p < q ∧ q.Prime ∧ q ∣ ∑ j ∈ Icc 1 n, j.factorial

theorem main : H1 → H2 → H3 → OMA.R_mo_476702_R1_H2_R1.H2 := by
  intro h1 h2 h3 p h300 hp n _ hn hd hmax
  have hb : 65536 < p := by
    by_contra! small
    have common := Nat.dvd_gcd hd (Nat.dvd_factorial hp.pos le_rfl)
    rw [h1 p n (by omega) small (by omega)] at common
    have := Nat.le_of_dvd (by decide : 0 < 99) common
    omega
  rw [← factorization_A_eq_one_iff_two_p_sub_one hp hn,
      factorization_eq_one_iff hp (A_ne_zero (by omega))]
  refine ⟨hd, ?_⟩
  intro twice
  have special := (h2 p n hp hn).mp twice
  obtain ⟨q,hpq,hq,hdiv⟩ := h3 p hb hp special n hn
  exact (Nat.not_le.mpr hpq) (hmax q hq hdiv)

end OMA.R_mo_476702_R1_H2_R1_H2_R2
