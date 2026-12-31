import OMAReductions.R_mo_461569_R1_H1_R2_H2_R1
import Mathlib

/-
# A large exponent modulus and a decimal fixed point

Credit: @retiredrats
Source: https://mathoverflow.net/questions/461569
This continues @PythonProgrammer77's joint branch in PR #403629.
For the exponent a=r+840t, the modular certificate forces
a-r to be a multiple of 148414762696200, on either allocation.

On the joint side put B=10^(2r), s=a-4r and U=1+Bv.
The real size bound identifies U with floor(sqrt(10^s)).
But U+B*U^2 = 1+B*10^s also determines U by contraction
modulo successive powers of 10. We compare these two integers
at the first precision wide enough to contain the whole root.
-/

namespace OMA.R_mo_461569_R1_H1_R2_H2_R1_H2_R1

/-- An allocation-independent necessary condition. -/
def H1 : Prop :=
  ∀ k r t : ℕ, r%2=1 → k*(k+1) = 10^(r+840*t)+10^(2*r) →
    176684241305 ∣ t

/-- A necessary equality with no unknown cofactor. -/
def H2 : Prop :=
  ∀ r s v : ℕ, 0 < r → 0 < s → (1+10^(2*r)*v)^2+v = 10^s →
    let h := s/2+1
    let M := 10^h
    let F := fun z : ℕ => (1+10^(2*r)*(M-z^2%M))%M
    Nat.sqrt (10^s) = F^[s/2/(2*r)+1] 0

/-- The remaining comparison between the integer part of a scaled
square root and its candidate obtained entirely by modular arithmetic. -/
def H3 : Prop :=
  ∀ r j : ℕ, 1 < r → Odd r → 0 < j → r*10^r < r+148414762696200*j →
    let s := 148414762696200*j-3*r
    let h := s/2+1
    let M := 10^h
    let F := fun z : ℕ => (1+10^(2*r)*(M-z^2%M))%M
    Nat.sqrt (10^s) ≠ F^[s/2/(2*r)+1] 0

theorem main : H1 → H2 → H3 → OMA.R_mo_461569_R1_H1_R2_H2_R1.H2 := by
  intro modulus unique apart r t v hr odd tp big eq
  have lt : 10*r ≤ r*10^r := by
    rw [mul_comm 10]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ r by omega))
  let s := 840*t-3*r
  let B := (10:ℕ)^(2*r)
  let k := B*(1+B*v)
  have pos : 0 < s := by unfold s;omega
  have needed : k*(k+1) = 10^(r+840*t)+10^(2*r) := by
    have high : 10^(r+840*t) = B*B*10^s := by
      unfold s B
      rw [← pow_add,← pow_add,show 2*r+2*r+(840*t-3*r) = r+840*t by omega]
    change (1+B*v)^2+v = 10^s at eq
    rw [high,← eq]
    change B*(1+B*v)*(B*(1+B*v)+1) = B*B*((1+B*v)^2+v)+B
    ring
  obtain ⟨j,hj⟩ := modulus k r t (Nat.odd_iff.mp odd) needed
  have u := unique r s v (by omega) pos eq
  rw [show s=148414762696200*j-3*r by unfold s;omega] at u
  exact apart r j hr odd (by omega) (by omega) u

end OMA.R_mo_461569_R1_H1_R2_H2_R1_H2_R1
