import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

private lemma deg064_even_is_rep {u c q a j r l n p s t x T w m : ℤ}
    (hu : 2*(3*u-1)=c*q^2*a^3)
    (hqw : q*w=c*T^6+j*T^4+r*T^3+l*T^2+n*T+p)
    (h1 : 2*a*j+3*s=0)
    (h2 : 2*a*r+3*t=0)
    (h3 : 2*a^2*c*l+a^2*j^2+3*a*c*x-a*c-3*s^2=0)
    (h4 : a^2*c*n+a^2*j*r-3*s*t=0)
    (h5 : 2*a^3*c^2*p+2*a^3*c*j*l+a^3*c*r^2-6*a*c*s*x+2*a*c*s-3*a*c*t^2+s^3=0)
    (hm : 2*m=2*g u+(2*a^3*c*j*n+2*a^3*c*l*r-6*a*c*t*x+2*a*c*t+3*s^2*t)*T^5+(2*a^3*c*j*p+a^3*c*l^2+2*a^3*c*n*r-3*a*c*x^2+2*a*c*x+3*s^2*x-s^2+3*s*t^2)*T^4+(2*a^3*c*l*n+2*a^3*c*p*r+6*s*t*x-2*s*t+t^3)*T^3+(2*a^3*c*l*p+a^3*c*n^2+3*s*x^2-2*s*x+3*t^2*x-t^2)*T^2+(2*a^3*c*n*p+3*t*x^2-2*t*x)*T+a^3*c*p^2+g x) :
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2 := by
  refine ⟨-c*a*T^4+s*T^2+t*T+x, u, w, ?_⟩
  have hsq : 2*(3*u-1)*w^2 = c*a^3*(q*w)^2 := by
    linear_combination w^2*hu
  rw [hm, hsq, hqw]
  unfold g
  linear_combination -(a^2*c^2*T^10*h1 + a^2*c^2*T^9*h2 + a*c*T^8*h3 + 2*a*c*T^7*h4 + T^6*h5)

private lemma deg064_odd_is_rep {u c q a j r l n p s t x T w m : ℤ}
    (hu : 6*u+1=c*q^2*a^3)
    (hqw : q*(2*w+1)=2*c*T^6+j*T^4+r*T^3+l*T^2+n*T+p)
    (h1 : a*j+3*s=0)
    (h2 : a*r+3*t=0)
    (h3 : 4*a^2*c*l+a^2*j^2+12*a*c*x-4*a*c-12*s^2=0)
    (h4 : 2*a^2*c*n+a^2*j*r-12*s*t=0)
    (h5 : 4*a^3*c^2*p+2*a^3*c*j*l+a^3*c*r^2-24*a*c*s*x+8*a*c*s-12*a*c*t^2+4*s^3=0)
    (hm : 8*m=4*g (u+1)+4*g u-(6*u+1)+(2*a^3*c*j*n+2*a^3*c*l*r-24*a*c*t*x+8*a*c*t+12*s^2*t)*T^5+(2*a^3*c*j*p+a^3*c*l^2+2*a^3*c*n*r-12*a*c*x^2+8*a*c*x+12*s^2*x-4*s^2+12*s*t^2)*T^4+(2*a^3*c*l*n+2*a^3*c*p*r+24*s*t*x-8*s*t+4*t^3)*T^3+(2*a^3*c*l*p+a^3*c*n^2+12*s*x^2-8*s*x+12*t^2*x-4*t^2)*T^2+(2*a^3*c*n*p+12*t*x^2-8*t*x)*T+a^3*c*p^2+4*g x) :
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2 := by
  apply (rep_iff_same_parity m).mp
  refine ⟨u+1+w, u-w, -c*a*T^4+s*T^2+t*T+x, ?_⟩
  have h4' : 4*(g (u+1+w) + g (u-w)) = 4*g (u+1) + 4*g u - (6*u+1) + (6*u+1)*(2*w+1)^2 := by
    unfold g; ring
  have hsq : (6*u+1)*(2*w+1)^2 = c*a^3*(q*(2*w+1))^2 := by
    linear_combination (2*w+1)^2*hu
  have h8 : 8*m = 4*(g (u+1+w) + g (u-w) + g (-c*a*T^4+s*T^2+t*T+x)) := by
    rw [mul_add, h4', hsq, hqw, hm]
    unfold g
    linear_combination -(4*a^2*c^2*T^10*h1 + 4*a^2*c^2*T^9*h2 + a*c*T^8*h3 + 2*a*c*T^7*h4 + T^6*h5)
  omega

end OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  open OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3 in
  refine ⟨?_, ?_⟩
  · intro u c q a j r l n p s t x T w m hu hqw e1 e2 e3 e4 e5 hm
    exact deg064_even_is_rep hu hqw e1 e2 e3 e4 e5 hm
  · intro u c q a j r l n p s t x T w m hu hqw e1 e2 e3 e4 e5 hm
    exact deg064_odd_is_rep hu hqw e1 e2 e3 e4 e5 hm
