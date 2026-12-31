import OMAReductions.R_mo_191889_R1_H3_R1

/-! Small Gaussian cofactor norms can be exhausted with periodic square-residue sieves. The lower cutoff then yields a smaller uniform bound for the squarefree part. Based on the Gaussian descent and grid sieve of @wtho704 and the fixed-cofactor certificate of @Kay0k1. Credit: @Oceanswave. -/

namespace OMA.R_mo_191889_R1_H3_R1_H2_R3
def H1 : Prop := ∀ b k x y : ℕ, 337≤k → k<697 → (∀ p∈k.primeFactors,p%8=1) → x.Coprime y → x^4+y^4=b^3*k^2 → b^3*k^2<3088257489493360278725196965477359217 → False

def H2 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 18524620330 → Squarefree b →
    (∀ p ∈ b.primeFactors, p % 8 = 1) → 697 ≤ k →
    (∀ p ∈ k.primeFactors, p % 8 = 1) → 
    (b%16=1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2+d^2=c^2 ∧ a*d=4*(b:ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4+y^4=b^3*k^2 → b^3*k^2 < 3088257489493360278725196965477359217 → False

theorem main : H1 → H2 → OMA.R_mo_191889_R1_H3_R1.H2 := by
  intro lower upper b k x y lo hi sq bp hk kp top filt tri xp xy yp cop eq small
  by_cases cut : k<697
  · exact lower b k x y hk cut kp cop eq small
  have large : 697≤k := by omega
  have bound : b≤18524620330 := by
    by_contra! no
    have e := Nat.mul_le_mul (Nat.pow_le_pow_left (show 18524620331≤b by omega) 3) (Nat.pow_le_pow_left large 2)
    exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤18524620331^3*697^2) e)) small
  exact upper b k x y lo bound sq bp large kp filt tri xp xy yp cop eq small
end OMA.R_mo_191889_R1_H3_R1_H2_R3
