import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

private lemma deg254_even_is_rep {b e f c h d q a k j r n y s x T w m : ℤ}
    (hf : 6*f=c*q^2*a^3) (he : 6*e=h*q^2) (hb : 2*(3*b-1)=d*q^2)
    (hqw : q*w=T*(c*T^4+k*T^3+j*T^2+r*T+n))
    (h1 : 2*a^3*k+3*a^2*y+h=0) (h2 : 2*a^3*c*j+a^3*k^2+3*a^2*c*s-3*a*y^2+c*d+2*h*k=0) (h3 : 2*a^3*c^2*r+2*a^3*c*j*k-6*a*c*s*y+2*c*d*k+2*c*h*j+h*k^2+y^3=0)
    (h4 : 2*a^3*c^2*n+a^3*c*j^2+2*a^3*c*k*r+3*a^2*c^2*x-a^2*c^2-3*a*c*s^2+2*c*d*j+2*c*h*r+d*k^2+2*h*j*k+3*s*y^2=0) (h5 : 2*a^3*c*j*r+2*a^3*c*k*n-6*a*c*x*y+2*a*c*y+2*c*d*r+2*c*h*n+2*d*j*k+h*j^2+2*h*k*r+3*s^2*y=0) (h6 : 2*a^3*c*j*n+a^3*c*r^2-6*a*c*s*x+2*a*c*s+2*c*d*n+d*j^2+2*d*k*r+2*h*j*r+2*h*k*n+s^3+3*x*y^2-y^2=0)
    (hm : 2*m=2*g (f*T^2+e*T+b)+(2*a^3*c*n*r+2*d*j*r+2*d*k*n+2*h*j*n+h*r^2+6*s*x*y-2*s*y)*T^5+(a^3*c*n^2-3*a*c*x^2+2*a*c*x+2*d*j*n+d*r^2+2*h*n*r+3*s^2*x-s^2)*T^4+(2*d*n*r+h*n^2+3*x^2*y-2*x*y)*T^3+(d*n^2+3*s*x^2-2*s*x)*T^2+g x) :
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2 := by
  refine ⟨-c*a*T^4+y*T^3+s*T^2+x, f*T^2+e*T+b, w, ?_⟩
  have hsq : 2*(3*(f*T^2+e*T+b)-1)*w^2 = (c*a^3*T^2+h*T+d)*(q*w)^2 := by
    linear_combination T^2*w^2*hf + T*w^2*he + w^2*hb
  rw [hm, hsq, hqw]
  unfold g
  linear_combination -(c^2*T^11*h1 + c*T^10*h2 + T^9*h3 + T^8*h4 + T^7*h5 + T^6*h6)

private lemma deg254_odd_is_rep {b e f c h d q a k j r n y s x T w m : ℤ}
    (hf : 6*f=c*q^2*a^3) (he : 6*e=h*q^2) (hb : 6*b+1=d*q^2)
    (hqw : q*(2*w+1)=T*(2*c*T^4+k*T^3+j*T^2+r*T+n))
    (h1 : a^3*k+3*a^2*y+h=0) (h2 : 4*a^3*c*j+a^3*k^2+12*a^2*c*s-12*a*y^2+4*c*d+4*h*k=0) (h3 : 4*a^3*c^2*r+2*a^3*c*j*k-24*a*c*s*y+4*c*d*k+4*c*h*j+h*k^2+4*y^3=0)
    (h4 : 4*a^3*c^2*n+a^3*c*j^2+2*a^3*c*k*r+12*a^2*c^2*x-4*a^2*c^2-12*a*c*s^2+4*c*d*j+4*c*h*r+d*k^2+2*h*j*k+12*s*y^2=0) (h5 : 2*a^3*c*j*r+2*a^3*c*k*n-24*a*c*x*y+8*a*c*y+4*c*d*r+4*c*h*n+2*d*j*k+h*j^2+2*h*k*r+12*s^2*y=0) (h6 : 2*a^3*c*j*n+a^3*c*r^2-24*a*c*s*x+8*a*c*s+4*c*d*n+d*j^2+2*d*k*r+2*h*j*r+2*h*k*n+4*s^3+12*x*y^2-4*y^2=0)
    (hm : 8*m=4*g (f*T^2+e*T+b+1)+4*g (f*T^2+e*T+b)-(6*(f*T^2+e*T+b)+1)+(2*a^3*c*n*r+2*d*j*r+2*d*k*n+2*h*j*n+h*r^2+24*s*x*y-8*s*y)*T^5+(a^3*c*n^2-12*a*c*x^2+8*a*c*x+2*d*j*n+d*r^2+2*h*n*r+12*s^2*x-4*s^2)*T^4+(2*d*n*r+h*n^2+12*x^2*y-8*x*y)*T^3+(d*n^2+12*s*x^2-8*s*x)*T^2+4*g x) :
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2 := by
  apply (rep_iff_same_parity m).mp
  let u := f*T^2+e*T+b
  refine ⟨u+1+w, u-w, -c*a*T^4+y*T^3+s*T^2+x, ?_⟩
  have h4' : 4*(g (u+1+w) + g (u-w)) = 4*g (u+1) + 4*g u - (6*u+1) + (6*u+1)*(2*w+1)^2 := by
    unfold g; ring
  have hsq : (6*u+1)*(2*w+1)^2 = (c*a^3*T^2+h*T+d)*(q*(2*w+1))^2 := by
    dsimp [u]
    linear_combination T^2*(2*w+1)^2*hf + T*(2*w+1)^2*he + (2*w+1)^2*hb
  have h8 : 8*m = 4*(g (u+1+w) + g (u-w) + g (-c*a*T^4+y*T^3+s*T^2+x)) := by
    rw [mul_add, h4', hsq, hqw, hm]
    dsimp [u]
    unfold g
    linear_combination -(4*c^2*T^11*h1 + c*T^10*h2 + T^9*h3 + T^8*h4 + T^7*h5 + T^6*h6)
  omega

end OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  open OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3 in
  refine ⟨?_, ?_⟩
  · intro b e f c h d q a k j r n y s x T w m hf he hb hqw e1 e2 e3 e4 e5 e6 hm
    exact deg254_even_is_rep hf he hb hqw e1 e2 e3 e4 e5 e6 hm
  · intro b e f c h d q a k j r n y s x T w m hf he hb hqw e1 e2 e3 e4 e5 e6 hm
    exact deg254_odd_is_rep hf he hb hqw e1 e2 e3 e4 e5 e6 hm
