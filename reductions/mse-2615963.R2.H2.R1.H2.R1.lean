import OMAReductions.R_mse_2615963_R2_H2_R1
import Mathlib.Algebra.BigOperators.ModEq

/-!
Pedja's Chebyshev congruence. In the mixed-sign cofactor formulation of
@physbuzz and @givanse, the signed sum is 1 modulo n. H1 bounds its
absolute value tightly enough to turn that congruence into equality.
Parity then eliminates four, six and eight distinct prime factors.

Source: https://github.com/seanm27lol/left-to-solve-research/blob/0777dbe2a910c5564e13c2278bae6547f2ace5be/notes/17-chebyshev.md
The sum and parity arguments adapt @e-zl's work on a different branch.
Source: https://github.com/lefttosolve2/open-math-agents/pull/134657
-/

namespace OMA.R_mse_2615963_R2_H2_R1_H2_R1
open Finset

/-- A strict bound on the sum of all prime cofactors, independent of the signs. -/
def H1 : Prop := ∀ n : ℕ, Odd n → Squarefree n →
    4 ≤ n.primeFactors.card → n.primeFactors.card ≤ 8 →
    (∑ p ∈ n.primeFactors, n/p) + 1 < n

/-- The small residual case is an exact signed Diophantine equation. -/
def H2 : Prop := ∀ n : ℕ, 1<n → Odd n → ¬n.Prime → Squarefree n →
    (n.primeFactors.card = 5 ∨ n.primeFactors.card = 7) →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ¬(r:ℤ)*((r:ℤ)-1) ∣ ((n/r:ℕ):ℤ)-1) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1 ∨ (p:ℤ)*((p:ℤ)+1) ∣ ((n/p:ℕ):ℤ)+1) →
    (∑ p ∈ n.primeFactors, (if (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1 then (1:ℤ) else -1) * (n/p:ℕ)) = 1 →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p-1 ∣ n-1 ∧ p+1 ∣ n-1

/-- The large residual case retains squarefreeness and the signed congruence. -/
def H3 : Prop := ∀ n : ℕ, 1<n → Odd n → ¬n.Prime → Squarefree n →
    9 ≤ n.primeFactors.card →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ¬(r:ℤ)*((r:ℤ)-1) ∣ ((n/r:ℕ):ℤ)-1) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1 ∨ (p:ℤ)*((p:ℤ)+1) ∣ ((n/p:ℕ):ℤ)+1) →
    (n:ℤ) ∣ (∑ p ∈ n.primeFactors, (if (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1 then (1:ℤ) else -1) * (n/p:ℕ)) - 1 →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p-1 ∣ n-1 ∧ p+1 ∣ n-1

theorem main : H1 → H2 → H3 → OMA.R_mse_2615963_R2_H2_R1.H2 := by
  intro bound small large n hn ho hnp hc hex hloc
  let f := fun p : ℕ => (if (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1 then (1:ℤ) else -1) * (n/p:ℕ)
  have unit (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : (p:ℤ) ∣ f p - 1 := by
    dsimp only [f]
    split_ifs with h
    · rw [one_mul]
      exact dvd_trans (dvd_mul_right _ _) h
    · have hv := (hloc p hp hd).resolve_left h
      rw [neg_one_mul, show -((n/p:ℕ):ℤ) - 1 = -(((n/p:ℕ):ℤ) + 1) by ring]
      exact dvd_neg.mpr (dvd_trans (dvd_mul_right _ _) hv)
  have sq : Squarefree n := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp h
    have hd : p ∣ n := dvd_trans (dvd_mul_right _ _) h
    have hd' : p ∣ n/p := Nat.dvd_div_of_mul_dvd h
    have hf : (p:ℤ) ∣ f p := dvd_mul_of_dvd_right (show (p:ℤ) ∣ ((n/p:ℕ):ℤ) by exact_mod_cast hd') _
    have hone : (p:ℤ) ∣ 1 := (dvd_sub_right hf).mp (unit p hp hd)
    exact hp.not_dvd_one (by exact_mod_cast hone)
  let z := ∑ p ∈ n.primeFactors, f p
  have dv : (n:ℤ) ∣ z - 1 := by
    apply ChebyshevTest.squarefree_dvd_int sq
    intro p hp hd
    have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
    unfold z
    rw [← sum_erase_add _ f hm, add_sub_assoc]
    refine dvd_add (dvd_sum ?_) (unit p hp hd)
    intro q hq
    obtain ⟨hne,hmem⟩ := mem_erase.mp hq
    have cp := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hmem) hp).mpr hne
    have hdiv : p ∣ n/q := Nat.dvd_div_of_mul_dvd
      (cp.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hmem) hd)
    exact dvd_mul_of_dvd_right (show (p:ℤ) ∣ ((n/q:ℕ):ℤ) by exact_mod_cast hdiv) _
  by_cases h8 : n.primeFactors.card ≤ 8
  · have hbound := bound n ho sq hc h8
    have hh : |z| ≤ ((∑ p ∈ n.primeFactors, n/p : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro p _
      dsimp only [f]
      have hpos : 0 ≤ ((n/p:ℕ):ℤ) := Int.natCast_nonneg _
      split_ifs <;> simp only [one_mul, neg_one_mul, abs_neg, abs_of_nonneg hpos, le_refl]
    have hz : z = 1 := by
      obtain ⟨_,_⟩ := abs_le.mp hh
      rcases lt_trichotomy z 1 with h|h|h
      · have := Int.le_of_dvd (by omega : 0 < -(z-1)) (dvd_neg.mpr dv)
        omega
      · exact h
      · have := Int.le_of_dvd (by omega : 0 < z-1) dv
        omega
    have term (p : ℕ) (hp : p ∈ n.primeFactors) : Int.ModEq 2 (f p) 1 := by
      have h : Odd (n/p*p) := (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)).symm ▸ ho
      obtain ⟨t,ht⟩ := (Nat.odd_mul.mp h).1
      unfold Int.ModEq f
      split_ifs <;> rw [ht] <;> push_cast <;> omega
    have tot := Int.ModEq.sum term
    unfold z at hz
    rw [hz] at tot
    simp only [sum_const,nsmul_eq_mul,mul_one] at tot
    change (1:ℤ)%2 = (n.primeFactors.card:ℤ)%2 at tot
    exact small n hn ho hnp sq (by omega) hex hloc hz
  · exact large n hn ho hnp sq (by omega) hex hloc dv

end OMA.R_mse_2615963_R2_H2_R1_H2_R1
