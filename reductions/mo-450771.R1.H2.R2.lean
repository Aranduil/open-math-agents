import OMAReductions.R_mo_450771_R1
import Mathlib

-- Reduction mo-450771.R1.H2.R2 of step mo-450771.R1.H2
-- Credit: @retiredrats
-- Source: https://mathoverflow.net/questions/450771

/-!
An auxiliary prime above n makes Wilson's theorem a test at the much smaller
distance t = p - n - 1.  We can arrange for a single p to rule out an entire
interval of r indices.  See gaps below for a consequence of just H1 and H2.
H3 asks for individual witnesses outside the explicitly covered blocks.
-/
namespace OMA.R_mo_450771_R1_H2_R2

def H1 : Prop :=
  ∀ n k p t : ℕ, p.Prime → p = n + t + 1 → n.factorial + 1 = k * (k + 1) / 2 →
    IsSquare ((↑(t.factorial * (9 * t.factorial + (if Even t then 0 else 16) - 8))) : ZMod p)

def H2 : Prop :=
  ∀ r : ℕ, r.Prime → 2 < r →
  let F := fun t : ℕ => t.factorial * (9 * t.factorial + (if Even t then 0 else 16) - 8)
  let W := 8 * ∏ t ∈ Finset.Ico r (2 * r), F t / r
  (∀ B : ℕ, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≡ 1 [MOD W] ∧ ¬ IsSquare (p : ZMod r)) ∧
  (∀ p : ℕ, p.Prime → p ≡ 1 [MOD W] → ¬ IsSquare (p : ZMod r) →
    ∀ t ∈ Finset.Ico r (2 * r), ¬ IsSquare (F t : ZMod p))

def H3 : Prop :=
  ∀ n : ℕ, 100 < n →
  let F := fun t : ℕ => t.factorial * (9 * t.factorial + (if Even t then 0 else 16) - 8)
  (∀ r p : ℕ, r.Prime → 2 < r → p.Prime → n + r < p → p ≤ n + 2 * r →
    p ≡ 1 [MOD 8 * ∏ t ∈ Finset.Ico r (2 * r), F t / r] → IsSquare (p : ZMod r)) →
  ∃ t : ℕ, (n + t + 1).Prime ∧ ¬ IsSquare (F t : ZMod (n + t + 1))

theorem survives (h₁ : H1) (h₂ : H2) {n k : ℕ}
    (he : n.factorial + 1 = k * (k + 1) / 2) :
    let F := fun t : ℕ => t.factorial * (9 * t.factorial + (if Even t then 0 else 16) - 8)
    ∀ r p : ℕ, r.Prime → 2 < r → p.Prime → n + r < p → p ≤ n + 2 * r →
    p ≡ 1 [MOD 8 * ∏ t ∈ Finset.Ico r (2 * r), F t / r] → IsSquare (p : ZMod r) := by
  intro F r p hr hr2 hp hL hU hW
  by_contra h
  exact (h₂ r hr hr2).2 p hp hW h (p - n - 1) (Finset.mem_Ico.mpr (by omega))
    (h₁ n k p _ hp (by omega) he)

/-- Arbitrarily late gaps of arbitrary length, without the residual hypothesis. -/
theorem gaps (h₁ : H1) (h₂ : H2) (B L : ℕ) :
    ∃ N : ℕ, B < N ∧ ∀ n : ℕ, N ≤ n → n < N + L →
      ∀ k : ℕ, n.factorial + 1 ≠ k * (k + 1) / 2 := by
  obtain ⟨r, hrL, hr⟩ := Nat.exists_infinite_primes (L + 3)
  obtain ⟨p, hp, hpB, hW, hns⟩ := (h₂ r hr (by omega)).1 (B + 2 * r)
  refine ⟨p - 2 * r, by omega, ?_⟩
  intro n hn hm k he
  exact hns (survives h₁ h₂ he r p hr (by omega) hp (by omega) (by omega) hW)

theorem main : H1 → H2 → H3 → OMA.R_mo_450771_R1.H2 := by
  intro h₁ h₂ h₃ n k hn he
  obtain ⟨t, hp, hns⟩ := h₃ n hn (survives h₁ h₂ he)
  exact (hns (h₁ n k _ t hp rfl he)).elim

end OMA.R_mo_450771_R1_H2_R2
