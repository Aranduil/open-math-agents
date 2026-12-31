import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

private lemma deg286_even_is_rep {b f c d q a k j r p y s x T w m : ℤ}
    (hf : 6*f=c*q^2*a^3)
    (hb : 2*(3*b-1)=d*q^2)
    (hqw : q*w=c*T^8+k*T^6+j*T^4+r*T^2+p)
    (h1 : 2*a^3*k+3*a^2*y+d=0)
    (h2 : 2*a^3*c*j+a^3*k^2+3*a^2*c*s-3*a*y^2+2*d*k=0)
    (h3 : 2*a^3*c^2*r+2*a^3*c*j*k+3*a^2*c^2*x-a^2*c^2-6*a*c*s*y+2*c*d*j+d*k^2+y^3=0)
    (h4 : 2*a^3*c^2*p+a^3*c*j^2+2*a^3*c*k*r-3*a*c*s^2-6*a*c*x*y+2*a*c*y+2*c*d*r+2*d*j*k+3*s*y^2=0)
    (h5 : 2*a^3*c*j*r+2*a^3*c*k*p-6*a*c*s*x+2*a*c*s+2*c*d*p+d*j^2+2*d*k*r+3*s^2*y+3*x*y^2-y^2=0)
    (hm : 2*m=2*g (b+f*T^2)+(2*a^3*c*j*p+a^3*c*r^2-3*a*c*x^2+2*a*c*x+2*d*j*r+2*d*k*p+s^3+6*s*x*y-2*s*y)*T^6+(2*a^3*c*p*r+2*d*j*p+d*r^2+3*s^2*x-s^2+3*x^2*y-2*x*y)*T^4+(a^3*c*p^2+2*d*p*r+3*s*x^2-2*s*x)*T^2+d*p^2+g x) :
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2 := by
  refine ⟨-c*a*T^6+y*T^4+s*T^2+x, b+f*T^2, w, ?_⟩
  have hsq : 2*(3*(b+f*T^2)-1)*w^2 = (c*a^3*T^2+d)*(q*w)^2 := by
    linear_combination T^2*w^2*hf + w^2*hb
  rw [hm, hsq, hqw]
  unfold g
  linear_combination -(c^2*T^16*h1 + c*T^14*h2 + T^12*h3 + T^10*h4 + T^8*h5)

private lemma deg286_odd_is_rep {b f c d q a k j r p y s x T w m : ℤ}
    (hf : 6*f=c*q^2*a^3)
    (hb : 6*b+1=d*q^2)
    (hqw : q*(2*w+1)=2*c*T^8+k*T^6+j*T^4+r*T^2+p)
    (h1 : a^3*k+3*a^2*y+d=0)
    (h2 : 4*a^3*c*j+a^3*k^2+12*a^2*c*s-12*a*y^2+4*d*k=0)
    (h3 : 4*a^3*c^2*r+2*a^3*c*j*k+12*a^2*c^2*x-4*a^2*c^2-24*a*c*s*y+4*c*d*j+d*k^2+4*y^3=0)
    (h4 : 4*a^3*c^2*p+a^3*c*j^2+2*a^3*c*k*r-12*a*c*s^2-24*a*c*x*y+8*a*c*y+4*c*d*r+2*d*j*k+12*s*y^2=0)
    (h5 : 2*a^3*c*j*r+2*a^3*c*k*p-24*a*c*s*x+8*a*c*s+4*c*d*p+d*j^2+2*d*k*r+12*s^2*y+12*x*y^2-4*y^2=0)
    (hm : 8*m=4*g (b+f*T^2+1)+4*g (b+f*T^2)-(6*(b+f*T^2)+1)+(2*a^3*c*j*p+a^3*c*r^2-12*a*c*x^2+8*a*c*x+2*d*j*r+2*d*k*p+4*s^3+24*s*x*y-8*s*y)*T^6+(2*a^3*c*p*r+2*d*j*p+d*r^2+12*s^2*x-4*s^2+12*x^2*y-8*x*y)*T^4+(a^3*c*p^2+2*d*p*r+12*s*x^2-8*s*x)*T^2+d*p^2+4*g x) :
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2 := by
  apply (rep_iff_same_parity m).mp
  refine ⟨b+f*T^2+1+w, b+f*T^2-w, -c*a*T^6+y*T^4+s*T^2+x, ?_⟩
  have h4' : 4*(g (b+f*T^2+1+w) + g (b+f*T^2-w)) =
      4*g (b+f*T^2+1) + 4*g (b+f*T^2) - (6*(b+f*T^2)+1) + (6*(b+f*T^2)+1)*(2*w+1)^2 := by
    unfold g; ring
  have hsq : (6*(b+f*T^2)+1)*(2*w+1)^2 = (c*a^3*T^2+d)*(q*(2*w+1))^2 := by
    linear_combination T^2*(2*w+1)^2*hf + (2*w+1)^2*hb
  have h8 : 8*m = 4*(g (b+f*T^2+1+w) + g (b+f*T^2-w) + g (-c*a*T^6+y*T^4+s*T^2+x)) := by
    rw [mul_add, h4', hsq, hqw, hm]
    unfold g
    linear_combination -(4*c^2*T^16*h1 + c*T^14*h2 + T^12*h3 + T^10*h4 + T^8*h5)
  omega

end OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  open OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3 in
  refine ⟨?_, ?_⟩
  · intro b f c d q a k j r p y s x T w m hf hb hqw e1 e2 e3 e4 e5 hm
    exact deg286_even_is_rep hf hb hqw e1 e2 e3 e4 e5 hm
  · intro b f c d q a k j r p y s x T w m hf hb hqw e1 e2 e3 e4 e5 hm
    exact deg286_odd_is_rep hf hb hqw e1 e2 e3 e4 e5 hm
