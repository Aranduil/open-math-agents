import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

private lemma deg096_even_is_rep {u c q a k j r p y s x T w m : ℤ}
    (hu : 2*(3*u-1)=c*q^2*a^3)
    (hqw : q*w=T*(c*T^8+k*T^6+j*T^4+r*T^2+p))
    (h1 : 2*a*k+3*y=0)
    (h2 : 2*a^2*c*j+a^2*k^2+3*a*c*s-3*y^2=0)
    (h3 : 2*a^3*c^2*r+2*a^3*c*j*k+3*a^2*c^2*x-a^2*c^2-6*a*c*s*y+y^3=0)
    (h4 : 2*a^3*c^2*p+a^3*c*j^2+2*a^3*c*k*r-3*a*c*s^2-6*a*c*x*y+2*a*c*y+3*s*y^2=0)
    (h5 : 2*a^3*c*j*r+2*a^3*c*k*p-6*a*c*s*x+2*a*c*s+3*s^2*y+3*x*y^2-y^2=0)
    (hm : 2*m=2*g u+(2*a^3*c*j*p+a^3*c*r^2-3*a*c*x^2+2*a*c*x+s^3+6*s*x*y-2*s*y)*T^6+(2*a^3*c*p*r+3*s^2*x-s^2+3*x^2*y-2*x*y)*T^4+(a^3*c*p^2+3*s*x^2-2*s*x)*T^2+g x) :
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2 := by
  refine ⟨-c*a*T^6+y*T^4+s*T^2+x, u, w, ?_⟩
  have hsq : 2*(3*u-1)*w^2 = c*a^3*(q*w)^2 := by rw [hu]; ring
  rw [hm, hsq, hqw]
  unfold g
  linear_combination -(a^2*c^2*T^16*h1 + a*c*T^14*h2 + T^12*h3 + T^10*h4 + T^8*h5)

private lemma deg096_odd_is_rep {u c q a k j r p y s x T w m : ℤ}
    (hu : 6*u+1=c*q^2*a^3)
    (hqw : q*(2*w+1)=T*(2*c*T^8+k*T^6+j*T^4+r*T^2+p))
    (h1 : a*k+3*y=0)
    (h2 : 4*a^2*c*j+a^2*k^2+12*a*c*s-12*y^2=0)
    (h3 : 2*a^3*c^2*r+a^3*c*j*k+6*a^2*c^2*x-2*a^2*c^2-12*a*c*s*y+2*y^3=0)
    (h4 : 4*a^3*c^2*p+a^3*c*j^2+2*a^3*c*k*r-12*a*c*s^2-24*a*c*x*y+8*a*c*y+12*s*y^2=0)
    (h5 : a^3*c*j*r+a^3*c*k*p-12*a*c*s*x+4*a*c*s+6*s^2*y+6*x*y^2-2*y^2=0)
    (hm : 8*m=4*g (u+1)+4*g u-(6*u+1)+(2*a^3*c*j*p+a^3*c*r^2-12*a*c*x^2+8*a*c*x+4*s^3+24*s*x*y-8*s*y)*T^6+2*(a^3*c*p*r+6*s^2*x-2*s^2+6*x^2*y-4*x*y)*T^4+(a^3*c*p^2+12*s*x^2-8*s*x)*T^2+4*g x) :
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2 := by
  apply (rep_iff_same_parity m).mp
  refine ⟨u+1+w, u-w, -c*a*T^6+y*T^4+s*T^2+x, ?_⟩
  have h4' : 4*(g (u+1+w) + g (u-w)) =
      4*g (u+1) + 4*g u - (6*u+1) + (6*u+1)*(2*w+1)^2 := by
    unfold g; ring
  have hsq : (6*u+1)*(2*w+1)^2 = c*a^3*(q*(2*w+1))^2 := by rw [hu]; ring
  have h8 : 8*m = 4*(g (u+1+w) + g (u-w) + g (-c*a*T^6+y*T^4+s*T^2+x)) := by
    rw [mul_add, h4', hsq, hqw, hm]
    unfold g
    linear_combination -(4*a^2*c^2*T^16*h1 + a*c*T^14*h2 + 2*T^12*h3 + T^10*h4 + 2*T^8*h5)
  omega

end OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  open OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3 in
  refine ⟨?_, ?_⟩
  · intro u c q a k j r p y s x T w m hu hqw e1 e2 e3 e4 e5 hm
    exact deg096_even_is_rep hu hqw e1 e2 e3 e4 e5 hm
  · intro u c q a k j r p y s x T w m hu hqw e1 e2 e3 e4 e5 hm
    exact deg096_odd_is_rep hu hqw e1 e2 e3 e4 e5 hm
