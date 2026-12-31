import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H3

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

private lemma lin_u_even_pell_is_rep {b e c d q a x y s p r j k T w m : ℤ}
    (hu1 : 6*e=c*q^2*a^3) (hu0 : 2*(3*b-1)=d*q^2)
    (hqw : q*w=c*T^4+k*T^3+j*T^2+r*T+p)
    (h1 : 2*a^3*k+3*a^2*s+d=0)
    (h2 : 2*a^3*c*j+a^3*k^2+3*a^2*c*y-3*a*s^2+2*d*k=0)
    (h3 : 2*a^3*c^2*r+2*a^3*c*j*k+3*a^2*c^2*x-a^2*c^2-6*a*c*y*s+2*c*d*j+d*k^2+s^3=0)
    (h4 : 2*a^3*c^2*p+2*a^3*c*r*k+a^3*c*j^2-6*a*c*x*s-3*a*c*y^2+2*a*c*s+2*c*d*r+2*d*j*k+3*y*s^2=0)
    (h5 : 2*a^3*c*p*k+2*a^3*c*r*j-6*a*c*x*y+2*a*c*y+2*c*d*p+2*d*r*k+d*j^2+3*x*s^2+3*y^2*s-s^2=0)
    (hm : 2*m=2*g (b+e*T)+(2*a^3*c*p*j+a^3*c*r^2-3*a*c*x^2+2*a*c*x+2*d*p*k+2*d*r*j+6*x*y*s+y^3-2*y*s)*T^3+(2*a^3*c*p*r+2*d*p*j+d*r^2+3*x^2*s+3*x*y^2-2*x*s-y^2)*T^2+(a^3*c*p^2+2*d*p*r+3*x^2*y-2*x*y)*T+d*p^2+g x) :
    ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2 := by
  refine ⟨x + y * T + s * T ^ 2 - c * a * T ^ 3, b + e * T, w, ?_⟩
  have hsq : 2 * (3 * (b + e * T) - 1) * w ^ 2 = (c * a ^ 3 * T + d) * (q * w) ^ 2 := by
    have hlin : 2 * (3 * (b + e * T) - 1) = (c * a ^ 3 * T + d) * q ^ 2 := by
      linear_combination T * hu1 + hu0
    rw [hlin]
    ring
  rw [hm, hsq, hqw]
  unfold g
  linear_combination -(c ^ 2 * T ^ 8 * h1 + c * T ^ 7 * h2 + T ^ 6 * h3 + T ^ 5 * h4 + T ^ 4 * h5)

private lemma lin_u_odd_pell_is_rep {b e c d q a x y s p r j k T w m : ℤ}
    (hu1 : 6*e=c*q^2*a^3) (hu0 : 6*b+1=d*q^2)
    (hqw : q*(2*w+1)=2*c*T^4+k*T^3+j*T^2+r*T+p)
    (h1 : a^3*k+3*a^2*s+d=0)
    (h2 : 4*a^3*c*j+a^3*k^2+12*a^2*c*y-12*a*s^2+4*d*k=0)
    (h3 : 4*a^3*c^2*r+2*a^3*c*j*k+12*a^2*c^2*x-4*a^2*c^2-24*a*c*y*s+4*c*d*j+d*k^2+4*s^3=0)
    (h4 : 4*a^3*c^2*p+2*a^3*c*r*k+a^3*c*j^2-24*a*c*x*s-12*a*c*y^2+8*a*c*s+4*c*d*r+2*d*j*k+12*y*s^2=0)
    (h5 : 2*a^3*c*p*k+2*a^3*c*r*j-24*a*c*x*y+8*a*c*y+4*c*d*p+2*d*r*k+d*j^2+12*x*s^2+12*y^2*s-4*s^2=0)
    (hm : 8*m=4*g (b+e*T+1)+4*g (b+e*T)-(6*(b+e*T)+1)+(2*a^3*c*p*j+a^3*c*r^2-12*a*c*x^2+8*a*c*x+2*d*p*k+2*d*r*j+24*x*y*s+4*y^3-8*y*s)*T^3+(2*a^3*c*p*r+2*d*p*j+d*r^2+12*x^2*s+12*x*y^2-8*x*s-4*y^2)*T^2+(a^3*c*p^2+2*d*p*r+12*x^2*y-8*x*y)*T+d*p^2+4*g x) :
    ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2 := by
  apply (rep_iff_same_parity m).mp
  refine ⟨b + e * T + 1 + w, b + e * T - w, x + y * T + s * T ^ 2 - c * a * T ^ 3, ?_⟩
  have h4' : 4 * (g (b + e * T + 1 + w) + g (b + e * T - w)) =
      4 * g (b + e * T + 1) + 4 * g (b + e * T) - (6 * (b + e * T) + 1) +
        (6 * (b + e * T) + 1) * (2 * w + 1) ^ 2 := by
    unfold g
    ring
  have hsq : (6 * (b + e * T) + 1) * (2 * w + 1) ^ 2 =
      (c * a ^ 3 * T + d) * (q * (2 * w + 1)) ^ 2 := by
    have hlin : 6 * (b + e * T) + 1 = (c * a ^ 3 * T + d) * q ^ 2 := by
      linear_combination T * hu1 + hu0
    rw [hlin]
    ring
  have h8 : 8 * m = 4 * (g (b + e * T + 1 + w) + g (b + e * T - w) +
      g (x + y * T + s * T ^ 2 - c * a * T ^ 3)) := by
    rw [mul_add, h4', hsq, hqw, hm]
    unfold g
    linear_combination -(4 * c ^ 2 * T ^ 8 * h1 + c * T ^ 7 * h2 + T ^ 6 * h3 + T ^ 5 * h4 + T ^ 4 * h5)
  omega

end OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1.H3 := by
  open OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H3 in
  refine ⟨?_, ?_⟩
  · intro b e c d q a x y s p r j k T w m ha hb hc hd he hf hg hh hm
    exact lin_u_even_pell_is_rep ha hb hc hd he hf hg hh hm
  · intro b e c d q a x y s p r j k T w m ha hb hc hd he hf hg hh hm
    exact lin_u_odd_pell_is_rep ha hb hc hd he hf hg hh hm
