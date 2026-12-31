import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1

-- Credit: @bigdegenenergy

/-!
Further reduction of mo-366273.R1.H2.R2.H3.R1.H3.R1.H4.R1.H4.

We split the remaining generic integers into four parts:
- H1: the extended finite base 6000 < |m| <= 10000 excluding m = -7013 (7999 integers).
- H2: eleven unified small-parameter, fixed-difference, linear-relation, and
  unbounded square-coefficient infinite families (|d| <= 40, |z| <= 50 even/odd,
  |u| <= 30 even/odd, |x + y + z| <= 30, |x + y - z| <= 30, y = 2*x + r with |r| <= 20,
  and unbounded u with 3*u-1 = 2*k^2, 3*u-1 = -k^2, or 6*u+1 = k^2).
- H3: two full degree-(4,4,3) linear-u polynomial-Pell master families (even-sum
  and odd-sum, with non-constant u(T) = b + e*T, quartic w(T), and cubic z(T)).
- H4: the strictly smaller generic residual (m in {-1058, -5090, 3565, 5320, -7013}
  or |m| > 10000) outside all expanded and new infinite families.
-/

namespace OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

/-- Extended finite base covering 6000 < |m| <= 10000 except m = -7013. -/
def H1 : Prop :=
  ∀ m : ℤ, 6000 < |m| → |m| ≤ 10000 → m ≠ -7013 →
    ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2

/-- Expanded small-parameter, linear-relation, and square-coefficient infinite families. -/
def H2 : Prop :=
  (∀ z x d m : ℤ, |d| ≤ 40 → 2*m = g z+g x+g (x+d) →
    ∃ z' u' v' : ℤ, 2*m = g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u v m : ℤ, |z| ≤ 50 → 2*m = g z+2*g u+2*(3*u-1)*v^2 →
    ∃ z' u' v' : ℤ, 2*m = g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u w m : ℤ, |z| ≤ 50 → 2*m = g z+g (u+1)+g u+(6*u+1)*w*(w+1) →
    ∃ z' u' v' : ℤ, 2*m = g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u v m : ℤ, |u| ≤ 30 → 2*m = g z+2*g u+2*(3*u-1)*v^2 →
    ∃ z' u' v' : ℤ, 2*m = g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u w m : ℤ, |u| ≤ 30 → 2*m = g z+g (u+1)+g u+(6*u+1)*w*(w+1) →
    ∃ z' u' v' : ℤ, 2*m = g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ c x y m : ℤ, |c| ≤ 30 → 2*m = g x+g y+g (c-x-y) →
    ∃ z' u' v' : ℤ, 2*m = g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ k x y m : ℤ, |k| ≤ 30 → 2*m = g x+g y+g (x+y-k) →
    ∃ z' u' v' : ℤ, 2*m = g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z x r m : ℤ, |r| ≤ 20 → 2*m = g z+g x+g (2*x+r) →
    ∃ z' u' v' : ℤ, 2*m = g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u k v m : ℤ, 3*u-1 = 2*k^2 → 2*m = g z+2*g u+4*k^2*v^2 →
    ∃ z' u' v' : ℤ, 2*m = g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u k v m : ℤ, 3*u-1 = -k^2 → 2*m = g z+2*g u-2*k^2*v^2 →
    ∃ z' u' v' : ℤ, 2*m = g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u k w m : ℤ, 6*u+1 = k^2 → 2*m = g z+g (u+1)+g u+k^2*w*(w+1) →
    ∃ z' u' v' : ℤ, 2*m = g z'+2*g u'+2*(3*u'-1)*v'^2)

/-- Two degree-(4,4,3) linear-u polynomial-Pell master families (even-sum and odd-sum). -/
def H3 : Prop :=
  (∀ b e c d q a x y s p r j k T w m : ℤ,
    6*e=c*q^2*a^3 → 2*(3*b-1)=d*q^2 → q*w=c*T^4+k*T^3+j*T^2+r*T+p →
    2*a^3*k+3*a^2*s+d=0 → 2*a^3*c*j+a^3*k^2+3*a^2*c*y-3*a*s^2+2*d*k=0 →
    2*a^3*c^2*r+2*a^3*c*j*k+3*a^2*c^2*x-a^2*c^2-6*a*c*y*s+2*c*d*j+d*k^2+s^3=0 →
    2*a^3*c^2*p+2*a^3*c*r*k+a^3*c*j^2-6*a*c*x*s-3*a*c*y^2+2*a*c*s+2*c*d*r+2*d*j*k+3*y*s^2=0 →
    2*a^3*c*p*k+2*a^3*c*r*j-6*a*c*x*y+2*a*c*y+2*c*d*p+2*d*r*k+d*j^2+3*x*s^2+3*y^2*s-s^2=0 →
    2*m=2*g (b+e*T)+(2*a^3*c*p*j+a^3*c*r^2-3*a*c*x^2+2*a*c*x+2*d*p*k+2*d*r*j+6*x*y*s+y^3-2*y*s)*T^3+(2*a^3*c*p*r+2*d*p*j+d*r^2+3*x^2*s+3*x*y^2-2*x*s-y^2)*T^2+(a^3*c*p^2+2*d*p*r+3*x^2*y-2*x*y)*T+d*p^2+g x →
    ∃ z u v : ℤ, 2*m=g z+2*g u+2*(3*u-1)*v^2) ∧
  (∀ b e c d q a x y s p r j k T w m : ℤ,
    6*e=c*q^2*a^3 → 6*b+1=d*q^2 → q*(2*w+1)=2*c*T^4+k*T^3+j*T^2+r*T+p →
    a^3*k+3*a^2*s+d=0 → 4*a^3*c*j+a^3*k^2+12*a^2*c*y-12*a*s^2+4*d*k=0 →
    4*a^3*c^2*r+2*a^3*c*j*k+12*a^2*c^2*x-4*a^2*c^2-24*a*c*y*s+4*c*d*j+d*k^2+4*s^3=0 →
    4*a^3*c^2*p+2*a^3*c*r*k+a^3*c*j^2-24*a*c*x*s-12*a*c*y^2+8*a*c*s+4*c*d*r+2*d*j*k+12*y*s^2=0 →
    2*a^3*c*p*k+2*a^3*c*r*j-24*a*c*x*y+8*a*c*y+4*c*d*p+2*d*r*k+d*j^2+12*x*s^2+12*y^2*s-4*s^2=0 →
    8*m=4*g (b+e*T+1)+4*g (b+e*T)-(6*(b+e*T)+1)+(2*a^3*c*p*j+a^3*c*r^2-12*a*c*x^2+8*a*c*x+2*d*p*k+2*d*r*j+24*x*y*s+4*y^3-8*y*s)*T^3+(2*a^3*c*p*r+2*d*p*j+d*r^2+12*x^2*s+12*x*y^2-8*x*s-4*y^2)*T^2+(a^3*c*p^2+2*d*p*r+12*x^2*y-8*x*y)*T+d*p^2+4*g x →
    ∃ z u v : ℤ, 2*m=g z+2*g u+2*(3*u-1)*v^2)

/-- Remaining generic integers outside the extended base and all infinite families. -/
def H4 : Prop :=
  ∀ m : ℤ, (m=-1058 ∨ m=-5090 ∨ m=3565 ∨ m=5320 ∨ m=-7013 ∨ 10000 < |m|) →
  (∀ z x d : ℤ, |d|≤40 → 2*m≠g z+g x+g (x+d)) →
  (∀ z u v : ℤ, |z|≤50 → 2*m≠g z+2*g u+2*(3*u-1)*v^2 ∧ 2*m≠g z+g (u+1)+g u+(6*u+1)*v*(v+1)) →
  (∀ z u v : ℤ, |u|≤30 → 2*m≠g z+2*g u+2*(3*u-1)*v^2 ∧ 2*m≠g z+g (u+1)+g u+(6*u+1)*v*(v+1)) →
  (∀ c x y : ℤ, |c|≤30 → 2*m≠g x+g y+g (c-x-y) ∧ 2*m≠g x+g y+g (x+y-c)) →
  (∀ z x r : ℤ, |r|≤20 → 2*m≠g z+g x+g (2*x+r)) →
  (∀ z u k v : ℤ, (3*u-1=2*k^2 → 2*m≠g z+2*g u+4*k^2*v^2) ∧ (3*u-1=-k^2 → 2*m≠g z+2*g u-2*k^2*v^2) ∧ (6*u+1=k^2 → 2*m≠g z+g (u+1)+g u+k^2*v*(v+1))) →
  (∀ b e c d q a x y s p r j k T w : ℤ,
    6*e=c*q^2*a^3 → 2*(3*b-1)=d*q^2 → q*w=c*T^4+k*T^3+j*T^2+r*T+p →
    2*a^3*k+3*a^2*s+d=0 → 2*a^3*c*j+a^3*k^2+3*a^2*c*y-3*a*s^2+2*d*k=0 →
    2*a^3*c^2*r+2*a^3*c*j*k+3*a^2*c^2*x-a^2*c^2-6*a*c*y*s+2*c*d*j+d*k^2+s^3=0 →
    2*a^3*c^2*p+2*a^3*c*r*k+a^3*c*j^2-6*a*c*x*s-3*a*c*y^2+2*a*c*s+2*c*d*r+2*d*j*k+3*y*s^2=0 →
    2*a^3*c*p*k+2*a^3*c*r*j-6*a*c*x*y+2*a*c*y+2*c*d*p+2*d*r*k+d*j^2+3*x*s^2+3*y^2*s-s^2=0 →
    2*m≠2*g (b+e*T)+(2*a^3*c*p*j+a^3*c*r^2-3*a*c*x^2+2*a*c*x+2*d*p*k+2*d*r*j+6*x*y*s+y^3-2*y*s)*T^3+(2*a^3*c*p*r+2*d*p*j+d*r^2+3*x^2*s+3*x*y^2-2*x*s-y^2)*T^2+(a^3*c*p^2+2*d*p*r+3*x^2*y-2*x*y)*T+d*p^2+g x) →
  (∀ b e c d q a x y s p r j k T w : ℤ,
    6*e=c*q^2*a^3 → 6*b+1=d*q^2 → q*(2*w+1)=2*c*T^4+k*T^3+j*T^2+r*T+p →
    a^3*k+3*a^2*s+d=0 → 4*a^3*c*j+a^3*k^2+12*a^2*c*y-12*a*s^2+4*d*k=0 →
    4*a^3*c^2*r+2*a^3*c*j*k+12*a^2*c^2*x-4*a^2*c^2-24*a*c*y*s+4*c*d*j+d*k^2+4*s^3=0 →
    4*a^3*c^2*p+2*a^3*c*r*k+a^3*c*j^2-24*a*c*x*s-12*a*c*y^2+8*a*c*s+4*c*d*r+2*d*j*k+12*y*s^2=0 →
    2*a^3*c*p*k+2*a^3*c*r*j-24*a*c*x*y+8*a*c*y+4*c*d*p+2*d*r*k+d*j^2+12*x*s^2+12*y^2*s-4*s^2=0 →
    8*m≠4*g (b+e*T+1)+4*g (b+e*T)-(6*(b+e*T)+1)+(2*a^3*c*p*j+a^3*c*r^2-12*a*c*x^2+8*a*c*x+2*d*p*k+2*d*r*j+24*x*y*s+4*y^3-8*y*s)*T^3+(2*a^3*c*p*r+2*d*p*j+d*r^2+12*x^2*s+12*x*y^2-8*x*s-4*y^2)*T^2+(a^3*c*p^2+2*d*p*r+12*x^2*y-8*x*y)*T+d*p^2+4*g x) →
  ∃ z u v : ℤ, 2*m=g z+2*g u+2*(3*u-1)*v^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 m hdom _hfam3 _hdiff _hsz _hsu _hcs _hpe _hpo
  by_cases hbase : 6000 < |m| ∧ |m| ≤ 10000 ∧ m ≠ -7013
  · exact h1 m hbase.1 hbase.2.1 hbase.2.2
  · by_cases hdiff : ∃ z x d : ℤ, |d| ≤ 40 ∧ 2*m = g z+g x+g (x+d)
    · rcases hdiff with ⟨z, x, d, hd, h⟩
      exact h2.1 z x d m hd h
    · by_cases hsz : ∃ z u v : ℤ, |z| ≤ 50 ∧
          (2*m = g z+2*g u+2*(3*u-1)*v^2 ∨ 2*m = g z+g (u+1)+g u+(6*u+1)*v*(v+1))
      · rcases hsz with ⟨z, u, v, hz, h | h⟩
        · exact h2.2.1 z u v m hz h
        · exact h2.2.2.1 z u v m hz h
      · by_cases hsu : ∃ z u v : ℤ, |u| ≤ 30 ∧
            (2*m = g z+2*g u+2*(3*u-1)*v^2 ∨ 2*m = g z+g (u+1)+g u+(6*u+1)*v*(v+1))
        · rcases hsu with ⟨z, u, v, hu, h | h⟩
          · exact h2.2.2.2.1 z u v m hu h
          · exact h2.2.2.2.2.1 z u v m hu h
        · by_cases hcs : ∃ c x y : ℤ, |c| ≤ 30 ∧ (2*m = g x+g y+g (c-x-y) ∨ 2*m = g x+g y+g (x+y-c))
          · rcases hcs with ⟨c, x, y, hc, h | h⟩
            · exact h2.2.2.2.2.2.1 c x y m hc h
            · exact h2.2.2.2.2.2.2.1 c x y m hc h
          · by_cases hlin : ∃ z x r : ℤ, |r| ≤ 20 ∧ 2*m = g z+g x+g (2*x+r)
            · rcases hlin with ⟨z, x, r, hr, h⟩
              exact h2.2.2.2.2.2.2.2.1 z x r m hr h
            · by_cases hsq : ∃ z u k v : ℤ,
                  (3*u-1 = 2*k^2 ∧ 2*m = g z+2*g u+4*k^2*v^2) ∨
                  (3*u-1 = -k^2 ∧ 2*m = g z+2*g u-2*k^2*v^2) ∨
                  (6*u+1 = k^2 ∧ 2*m = g z+g (u+1)+g u+k^2*v*(v+1))
              · rcases hsq with ⟨z, u, k, v, ⟨hu, h⟩ | ⟨hu, h⟩ | ⟨hu, h⟩⟩
                · exact h2.2.2.2.2.2.2.2.2.1 z u k v m hu h
                · exact h2.2.2.2.2.2.2.2.2.2.1 z u k v m hu h
                · exact h2.2.2.2.2.2.2.2.2.2.2 z u k v m hu h
              · rcases Classical.em (∃ b e c d q a x y s p r j k T w : ℤ,
                    6*e=c*q^2*a^3 ∧ 2*(3*b-1)=d*q^2 ∧ q*w=c*T^4+k*T^3+j*T^2+r*T+p ∧
                    2*a^3*k+3*a^2*s+d=0 ∧ 2*a^3*c*j+a^3*k^2+3*a^2*c*y-3*a*s^2+2*d*k=0 ∧
                    2*a^3*c^2*r+2*a^3*c*j*k+3*a^2*c^2*x-a^2*c^2-6*a*c*y*s+2*c*d*j+d*k^2+s^3=0 ∧
                    2*a^3*c^2*p+2*a^3*c*r*k+a^3*c*j^2-6*a*c*x*s-3*a*c*y^2+2*a*c*s+2*c*d*r+2*d*j*k+3*y*s^2=0 ∧
                    2*a^3*c*p*k+2*a^3*c*r*j-6*a*c*x*y+2*a*c*y+2*c*d*p+2*d*r*k+d*j^2+3*x*s^2+3*y^2*s-s^2=0 ∧
                    2*m=2*g (b+e*T)+(2*a^3*c*p*j+a^3*c*r^2-3*a*c*x^2+2*a*c*x+2*d*p*k+2*d*r*j+6*x*y*s+y^3-2*y*s)*T^3+(2*a^3*c*p*r+2*d*p*j+d*r^2+3*x^2*s+3*x*y^2-2*x*s-y^2)*T^2+(a^3*c*p^2+2*d*p*r+3*x^2*y-2*x*y)*T+d*p^2+g x) with he4 | he4
                · rcases he4 with ⟨b, e, c, d, q, a, x, y, s, p, r, j, k, T, w,
                    ha, hb, hc, hd, he, hf, hg, hh, hm⟩
                  exact h3.1 b e c d q a x y s p r j k T w m ha hb hc hd he hf hg hh hm
                · rcases Classical.em (∃ b e c d q a x y s p r j k T w : ℤ,
                      6*e=c*q^2*a^3 ∧ 6*b+1=d*q^2 ∧ q*(2*w+1)=2*c*T^4+k*T^3+j*T^2+r*T+p ∧
                      a^3*k+3*a^2*s+d=0 ∧ 4*a^3*c*j+a^3*k^2+12*a^2*c*y-12*a*s^2+4*d*k=0 ∧
                      4*a^3*c^2*r+2*a^3*c*j*k+12*a^2*c^2*x-4*a^2*c^2-24*a*c*y*s+4*c*d*j+d*k^2+4*s^3=0 ∧
                      4*a^3*c^2*p+2*a^3*c*r*k+a^3*c*j^2-24*a*c*x*s-12*a*c*y^2+8*a*c*s+4*c*d*r+2*d*j*k+12*y*s^2=0 ∧
                      2*a^3*c*p*k+2*a^3*c*r*j-24*a*c*x*y+8*a*c*y+4*c*d*p+2*d*r*k+d*j^2+12*x*s^2+12*y^2*s-4*s^2=0 ∧
                      8*m=4*g (b+e*T+1)+4*g (b+e*T)-(6*(b+e*T)+1)+(2*a^3*c*p*j+a^3*c*r^2-12*a*c*x^2+8*a*c*x+2*d*p*k+2*d*r*j+24*x*y*s+4*y^3-8*y*s)*T^3+(2*a^3*c*p*r+2*d*p*j+d*r^2+12*x^2*s+12*x*y^2-8*x*s-4*y^2)*T^2+(a^3*c*p^2+2*d*p*r+12*x^2*y-8*x*y)*T+d*p^2+4*g x) with ho4 | ho4
                  · rcases ho4 with ⟨b, e, c, d, q, a, x, y, s, p, r, j, k, T, w,
                      ha, hb, hc, hd, he, hf, hg, hh, hm⟩
                    exact h3.2 b e c d q a x y s p r j k T w m ha hb hc hd he hf hg hh hm
                  · have hrem : m = -1058 ∨ m = -5090 ∨ m = 3565 ∨ m = 5320 ∨ m = -7013 ∨ 10000 < |m| := by
                      rcases hdom with hm1 | hm2 | hm3 | hm4 | hgt
                      · exact Or.inl hm1
                      · exact Or.inr (Or.inl hm2)
                      · exact Or.inr (Or.inr (Or.inl hm3))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl hm4)))
                      · by_cases hm5 : m = -7013
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm5))))
                        · right; right; right; right; right
                          by_contra hle
                          exact hbase ⟨hgt, not_lt.mp hle, hm5⟩
                    push_neg at hdiff hsz hsu hcs hlin
                    exact h4 m hrem hdiff hsz hsu hcs hlin
                      (fun z u k v => ⟨fun hu h => hsq ⟨z, u, k, v, Or.inl ⟨hu, h⟩⟩,
                                       fun hu h => hsq ⟨z, u, k, v, Or.inr (Or.inl ⟨hu, h⟩)⟩,
                                       fun hu h => hsq ⟨z, u, k, v, Or.inr (Or.inr ⟨hu, h⟩)⟩⟩)
                      (fun b e c d q a x y s p r j k T w ha hb hc hd he hf hg hh hm =>
                        he4 ⟨b, e, c, d, q, a, x, y, s, p, r, j, k, T, w, ha, hb, hc, hd, he, hf, hg, hh, hm⟩)
                      (fun b e c d q a x y s p r j k T w ha hb hc hd he hf hg hh hm =>
                        ho4 ⟨b, e, c, d, q, a, x, y, s, p, r, j, k, T, w, ha, hb, hc, hd, he, hf, hg, hh, hm⟩)

end OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1
