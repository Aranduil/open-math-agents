import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

private lemma deg64_even_is_rep {u c q a j r p y x T w m : ℤ}
    (hu : 2*(3*u-1)=c*q^2*a^3)
    (hqw : q*w=c*T^6+j*T^4+r*T^2+p)
    (h1 : 2*a*j+3*y=0) (h2 : 2*a^2*c*r+a^2*j^2+3*a*c*x-a*c-3*y^2=0) (h3 : 2*a^3*c^2*p+2*a^3*c*j*r-6*a*c*x*y+2*a*c*y+y^3=0)
    (hm : 2*m=2*g u+(2*a^3*c*j*p+a^3*c*r^2-3*a*c*x^2+2*a*c*x+3*x*y^2-y^2)*T^4+(2*a^3*c*p*r+3*x^2*y-2*x*y)*T^2+a^3*c*p^2+g x) :
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2 := by
  refine ⟨-c*a*T^4+y*T^2+x, u, w, ?_⟩
  have hsq : 2*(3*u-1)*w^2 = c*a^3*(q*w)^2 := by rw [hu]; ring
  rw [hm, hsq, hqw]
  unfold g
  linear_combination -(a^2*c^2*T^10*h1 + a*c*T^8*h2 + T^6*h3)

private lemma deg64_odd_is_rep {u c q a j r p y x T w m : ℤ}
    (hu : 6*u+1=c*q^2*a^3)
    (hqw : q*(2*w+1)=2*c*T^6+j*T^4+r*T^2+p)
    (h1 : a*j+3*y=0) (h2 : 4*a^2*c*r+a^2*j^2+12*a*c*x-4*a*c-12*y^2=0) (h3 : 4*a^3*c^2*p+2*a^3*c*j*r-24*a*c*x*y+8*a*c*y+4*y^3=0)
    (hm : 8*m=4*g (u+1)+4*g u-(6*u+1)+(2*a^3*c*j*p+a^3*c*r^2-12*a*c*x^2+8*a*c*x+12*x*y^2-4*y^2)*T^4+(2*a^3*c*p*r+12*x^2*y-8*x*y)*T^2+a^3*c*p^2+4*g x) :
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2 := by
  apply (rep_iff_same_parity m).mp
  refine ⟨u+1+w, u-w, -c*a*T^4+y*T^2+x, ?_⟩
  have h4' : 4*(g (u+1+w) + g (u-w)) =
      4*g (u+1) + 4*g u - (6*u+1) + (6*u+1)*(2*w+1)^2 := by
    unfold g; ring
  have hsq : (6*u+1)*(2*w+1)^2 = c*a^3*(q*(2*w+1))^2 := by rw [hu]; ring
  have h8 : 8*m = 4*(g (u+1+w) + g (u-w) + g (-c*a*T^4+y*T^2+x)) := by
    rw [mul_add, h4', hsq, hqw, hm]
    unfold g
    linear_combination -(4*a^2*c^2*T^10*h1 + a*c*T^8*h2 + T^6*h3)
  omega

private lemma deg54_even_is_rep {b f c d q a j r y x T w m : ℤ}
    (hu2 : 6*f=c*q^2*a^3) (hu0 : 2*(3*b-1)=d*q^2)
    (hqw : q*w=c*T^5+j*T^3+r*T)
    (h1 : 2*a^3*j+3*a^2*y+d=0) (h2 : 2*a^3*c*r+a^3*j^2+3*a^2*c*x-a^2*c-3*a*y^2+2*d*j=0) (h3 : 2*a^3*c*j*r-6*a*c*x*y+2*a*c*y+2*c*d*r+d*j^2+y^3=0)
    (hm : 2*m=2*g (b+f*T^2)+(a^3*c*r^2-3*a*c*x^2+2*a*c*x+2*d*j*r+3*x*y^2-y^2)*T^4+(d*r^2+3*x^2*y-2*x*y)*T^2+g x) :
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2 := by
  refine ⟨-c*a*T^4+y*T^2+x, b+f*T^2, w, ?_⟩
  have hsq : 2*(3*(b+f*T^2)-1)*w^2 = (c*a^3*T^2+d)*(q*w)^2 := by
    have hq2 : 2*(3*(b+f*T^2)-1) = (c*a^3*T^2+d)*q^2 := by
      linear_combination T^2*hu2 + hu0
    rw [hq2]; ring
  rw [hm, hsq, hqw]
  unfold g
  linear_combination -(c^2*T^10*h1 + c*T^8*h2 + T^6*h3)

private lemma deg54_odd_is_rep {b f c d q a j r y x T w m : ℤ}
    (hu2 : 6*f=c*q^2*a^3) (hu0 : 6*b+1=d*q^2)
    (hqw : q*(2*w+1)=2*c*T^5+j*T^3+r*T)
    (h1 : a^3*j+3*a^2*y+d=0) (h2 : 4*a^3*c*r+a^3*j^2+12*a^2*c*x-4*a^2*c-12*a*y^2+4*d*j=0) (h3 : 2*a^3*c*j*r-24*a*c*x*y+8*a*c*y+4*c*d*r+d*j^2+4*y^3=0)
    (hm : 8*m=4*g (b+f*T^2+1)+4*g (b+f*T^2)-(6*(b+f*T^2)+1)+(a^3*c*r^2-12*a*c*x^2+8*a*c*x+2*d*j*r+12*x*y^2-4*y^2)*T^4+(d*r^2+12*x^2*y-8*x*y)*T^2+4*g x) :
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2 := by
  apply (rep_iff_same_parity m).mp
  refine ⟨b+f*T^2+1+w, b+f*T^2-w, -c*a*T^4+y*T^2+x, ?_⟩
  have h4' : 4*(g (b+f*T^2+1+w) + g (b+f*T^2-w)) =
      4*g (b+f*T^2+1) + 4*g (b+f*T^2) - (6*(b+f*T^2)+1) +
        (6*(b+f*T^2)+1)*(2*w+1)^2 := by
    unfold g; ring
  have hsq : (6*(b+f*T^2)+1)*(2*w+1)^2 = (c*a^3*T^2+d)*(q*(2*w+1))^2 := by
    have hq2 : 6*(b+f*T^2)+1 = (c*a^3*T^2+d)*q^2 := by
      linear_combination T^2*hu2 + hu0
    rw [hq2]; ring
  have h8 : 8*m = 4*(g (b+f*T^2+1+w) + g (b+f*T^2-w) + g (-c*a*T^4+y*T^2+x)) := by
    rw [mul_add, h4', hsq, hqw, hm]
    unfold g
    linear_combination -(4*c^2*T^10*h1 + c*T^8*h2 + T^6*h3)
  omega

end OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := by
  open OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u c q a j r p y x T w m hu hqw e1 e2 e3 hm
    exact deg64_even_is_rep hu hqw e1 e2 e3 hm
  · intro u c q a j r p y x T w m hu hqw e1 e2 e3 hm
    exact deg64_odd_is_rep hu hqw e1 e2 e3 hm
  · intro b f c d q a j r y x T w m hf hb hqw e1 e2 e3 hm
    exact deg54_even_is_rep hf hb hqw e1 e2 e3 hm
  · intro b f c d q a j r y x T w m hf hb hqw e1 e2 e3 hm
    exact deg54_odd_is_rep hf hb hqw e1 e2 e3 hm
