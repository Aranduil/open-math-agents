import OMAReductions.R_oeis_a175403_R1_H2_R1
import Mathlib

/-
# Explicit forbidden digit for a power of three
Credit: @retiredrats
Source: https://oeis.org/A030700
-/

namespace InverseLift

lemma solve (x c u v : ℕ) (h : u*v%10=1) :
    (c+x*u)%10=0 ↔ x%10=((10-c%10)*(v%10))%10 := by
  have eq (a b : ℕ) : a%10=b%10 ↔ a*v%10=b*v%10 := by
    constructor
    · intro e;rw [Nat.mul_mod a,Nat.mul_mod b,e]
    · intro e
      have w (j : ℕ) : j*v*u%10=j%10 := by
        rw [mul_assoc,mul_comm v u,Nat.mul_mod j,h,mul_one,Nat.mod_mod]
      have a' := w a
      have b' := w b
      rw [← a',← b',Nat.mul_mod (a*v),Nat.mul_mod (b*v),e]
  have b : (x*u)*v%10=x%10 := by
    rw [mul_assoc,Nat.mul_mod x,h,mul_one,Nat.mod_mod]
  have t := eq (x*u) (10-c%10)
  rw [b,Nat.mul_mod (10-c%10),← Nat.mul_mod (10-c%10) v] at t
  have w : ((10-c%10)*(v%10))%10 = (10-c%10)*v%10 := Nat.mul_mod_mod _ _ _
  rw [w,← t]
  omega

end InverseLift

theorem OMA.solution : OMA.R_oeis_a175403_R1_H2_R1.H3 := by
  intro w r j
  have h : 3^r * 3^(3*r)%10=1 := by
    rw [← pow_add,show r+3*r=4*r by omega,pow_mul,Nat.pow_mod]
    simp
  rw [Nat.add_mul_div_left _ _ (by positivity : 0 < 10^w)]
  exact InverseLift.solve _ _ _ _ h
