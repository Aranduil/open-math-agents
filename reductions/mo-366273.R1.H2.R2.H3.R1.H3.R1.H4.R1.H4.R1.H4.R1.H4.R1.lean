import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1

-- Credit: @bigdegenenergy

/-!
Further reduction of mo-366273.R1.H2.R2.H3.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.

We split the remaining generic integers into four parts:
- H1: the extended finite base 16000 < |m| <= 24000 excluding 17 holdouts
  plus 2 newly cracked prior holdouts (-12698 and -10235).
- H2: thirteen unified small-parameter, affine-slope, ternary linear-relation,
  binary quadratic-relation, and square/cube/fifth-power coefficient infinite families.
- H3: two degree-18 constant-u polynomial-Pell master families: degree-(0,9,6)
  even-sum and odd-sum.
- H4: the strictly smaller generic residual outside the extended base and all
  expanded and new infinite families.
-/

namespace OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

/-- Extended finite base covering 16000 < |m| <= 24000 plus cracked prior holdouts. -/
def H1 : Prop :=
  ∀ m : ℤ, (m=-12698 ∨ m=-10235 ∨ (16000 < |m| ∧ |m| ≤ 24000 ∧ m≠-23843 ∧ m≠-23795 ∧ m≠-22655 ∧ m≠-21091 ∧ m≠-19628 ∧ m≠-18803 ∧ m≠-18145 ∧ m≠-17969 ∧ m≠-17555 ∧ m≠16267 ∧ m≠16870 ∧ m≠18241 ∧ m≠18529 ∧ m≠19981 ∧ m≠20551 ∧ m≠21532 ∧ m≠23737)) →
    ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2

/-- Thirteen unified small-parameter, affine, quadratic, ternary, and power-scaled families. -/
def H2 : Prop :=
  (∀ z u v m : ℤ, |z|≤200 → 2*m=g z+2*g u+2*(3*u-1)*v^2 →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u w m : ℤ, |z|≤200 → 2*m=g z+g (u+1)+g u+(6*u+1)*w*(w+1) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u v m : ℤ, |u|≤120 → 2*m=g z+2*g u+2*(3*u-1)*v^2 →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u w m : ℤ, |u|≤120 → 2*m=g z+g (u+1)+g u+(6*u+1)*w*(w+1) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ p q c x y m : ℤ, |p|≤4 → |q|≤4 → |c|≤120 → 2*m=g x+g y+g (c-p*x-q*y) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ p r z x m : ℤ, |p|≤8 → |r|≤200 → 2*m=g z+g x+g (p*x+r) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ a b c z x m : ℤ, |a|≤3 → |b|≤10 → |c|≤100 → 2*m=g z+g x+g (a*x^2+b*x+c) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u d k v m : ℤ, |d|≤60 → 3*u-1=d*k^2 → 2*m=g z+2*g u+2*(3*u-1)*v^2 →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u d k w m : ℤ, |d|≤60 → 6*u+1=d*k^2 → 2*m=g z+g (u+1)+g u+(6*u+1)*w*(w+1) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u d k v m : ℤ, |d|≤60 → 3*u-1=d*k^3 → 2*m=g z+2*g u+2*(3*u-1)*v^2 →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u d k w m : ℤ, |d|≤60 → 6*u+1=d*k^3 → 2*m=g z+g (u+1)+g u+(6*u+1)*w*(w+1) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u d k v m : ℤ, |d|≤60 → 3*u-1=d*k^5 → 2*m=g z+2*g u+2*(3*u-1)*v^2 →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u d k w m : ℤ, |d|≤60 → 6*u+1=d*k^5 → 2*m=g z+g (u+1)+g u+(6*u+1)*w*(w+1) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2)

/-- Two degree-18 constant-u polynomial-Pell master families: degree-(0,9,6) even/odd-sum. -/
def H3 : Prop :=
  (∀ u c q a k j r p y s x T w m : ℤ, 2*(3*u-1)=c*q^2*a^3 → q*w=T*(c*T^8+k*T^6+j*T^4+r*T^2+p) → 2*a*k+3*y=0 → 2*a^2*c*j+a^2*k^2+3*a*c*s-3*y^2=0 → 2*a^3*c^2*r+2*a^3*c*j*k+3*a^2*c^2*x-a^2*c^2-6*a*c*s*y+y^3=0 → 2*a^3*c^2*p+a^3*c*j^2+2*a^3*c*k*r-3*a*c*s^2-6*a*c*x*y+2*a*c*y+3*s*y^2=0 → 2*a^3*c*j*r+2*a^3*c*k*p-6*a*c*s*x+2*a*c*s+3*s^2*y+3*x*y^2-y^2=0 → 2*m=2*g u+(2*a^3*c*j*p+a^3*c*r^2-3*a*c*x^2+2*a*c*x+s^3+6*s*x*y-2*s*y)*T^6+(2*a^3*c*p*r+3*s^2*x-s^2+3*x^2*y-2*x*y)*T^4+(a^3*c*p^2+3*s*x^2-2*s*x)*T^2+g x →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ u c q a k j r p y s x T w m : ℤ, 6*u+1=c*q^2*a^3 → q*(2*w+1)=T*(2*c*T^8+k*T^6+j*T^4+r*T^2+p) → a*k+3*y=0 → 4*a^2*c*j+a^2*k^2+12*a*c*s-12*y^2=0 → 2*a^3*c^2*r+a^3*c*j*k+6*a^2*c^2*x-2*a^2*c^2-12*a*c*s*y+2*y^3=0 → 4*a^3*c^2*p+a^3*c*j^2+2*a^3*c*k*r-12*a*c*s^2-24*a*c*x*y+8*a*c*y+12*s*y^2=0 → a^3*c*j*r+a^3*c*k*p-12*a*c*s*x+4*a*c*s+6*s^2*y+6*x*y^2-2*y^2=0 → 8*m=4*g (u+1)+4*g u-(6*u+1)+(2*a^3*c*j*p+a^3*c*r^2-12*a*c*x^2+8*a*c*x+4*s^3+24*s*x*y-8*s*y)*T^6+2*(a^3*c*p*r+6*s^2*x-2*s^2+6*x^2*y-4*x*y)*T^4+(a^3*c*p^2+12*s*x^2-8*s*x)*T^2+4*g x →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2)

/-- Remaining generic integers outside the extended base and all infinite families. -/
def H4 : Prop :=
  ∀ m : ℤ, (m=-1058 ∨ m=-5090 ∨ m=3565 ∨ m=5320 ∨ m=-7013 ∨ m=-13490 ∨ m=-11189 ∨ m=-10223 ∨ m=-10163 ∨ m=11251 ∨ m=15187 ∨ m=-23843 ∨ m=-23795 ∨ m=-22655 ∨ m=-21091 ∨ m=-19628 ∨ m=-18803 ∨ m=-18145 ∨ m=-17969 ∨ m=-17555 ∨ m=16267 ∨ m=16870 ∨ m=18241 ∨ m=18529 ∨ m=19981 ∨ m=20551 ∨ m=21532 ∨ m=23737 ∨ 24000 < |m|) →
  (∀ z u v : ℤ, (|z|≤200 ∨ |u|≤120) → 2*m≠g z+2*g u+2*(3*u-1)*v^2 ∧ 2*m≠g z+g (u+1)+g u+(6*u+1)*v*(v+1)) →
  (∀ p q c x y : ℤ, |p|≤4 → |q|≤4 → |c|≤120 → 2*m≠g x+g y+g (c-p*x-q*y)) →
  (∀ p r z x : ℤ, |p|≤8 → |r|≤200 → 2*m≠g z+g x+g (p*x+r)) →
  (∀ a b c z x : ℤ, |a|≤3 → |b|≤10 → |c|≤100 → 2*m≠g z+g x+g (a*x^2+b*x+c)) →
  (∀ z u d k v : ℤ, |d|≤60 → ((3*u-1=d*k^2 ∨ 3*u-1=d*k^3 ∨ 3*u-1=d*k^5) → 2*m≠g z+2*g u+2*(3*u-1)*v^2) ∧ ((6*u+1=d*k^2 ∨ 6*u+1=d*k^3 ∨ 6*u+1=d*k^5) → 2*m≠g z+g (u+1)+g u+(6*u+1)*v*(v+1))) →
  (∀ u c q a k j r p y s x T w : ℤ, 2*(3*u-1)=c*q^2*a^3 → q*w=T*(c*T^8+k*T^6+j*T^4+r*T^2+p) → 2*a*k+3*y=0 → 2*a^2*c*j+a^2*k^2+3*a*c*s-3*y^2=0 → 2*a^3*c^2*r+2*a^3*c*j*k+3*a^2*c^2*x-a^2*c^2-6*a*c*s*y+y^3=0 → 2*a^3*c^2*p+a^3*c*j^2+2*a^3*c*k*r-3*a*c*s^2-6*a*c*x*y+2*a*c*y+3*s*y^2=0 → 2*a^3*c*j*r+2*a^3*c*k*p-6*a*c*s*x+2*a*c*s+3*s^2*y+3*x*y^2-y^2=0 → 2*m≠2*g u+(2*a^3*c*j*p+a^3*c*r^2-3*a*c*x^2+2*a*c*x+s^3+6*s*x*y-2*s*y)*T^6+(2*a^3*c*p*r+3*s^2*x-s^2+3*x^2*y-2*x*y)*T^4+(a^3*c*p^2+3*s*x^2-2*s*x)*T^2+g x) →
  (∀ u c q a k j r p y s x T w : ℤ, 6*u+1=c*q^2*a^3 → q*(2*w+1)=T*(2*c*T^8+k*T^6+j*T^4+r*T^2+p) → a*k+3*y=0 → 4*a^2*c*j+a^2*k^2+12*a*c*s-12*y^2=0 → 2*a^3*c^2*r+a^3*c*j*k+6*a^2*c^2*x-2*a^2*c^2-12*a*c*s*y+2*y^3=0 → 4*a^3*c^2*p+a^3*c*j^2+2*a^3*c*k*r-12*a*c*s^2-24*a*c*x*y+8*a*c*y+12*s*y^2=0 → a^3*c*j*r+a^3*c*k*p-12*a*c*s*x+4*a*c*s+6*s^2*y+6*x*y^2-2*y^2=0 → 8*m≠4*g (u+1)+4*g u-(6*u+1)+(2*a^3*c*j*p+a^3*c*r^2-12*a*c*x^2+8*a*c*x+4*s^3+24*s*x*y-8*s*y)*T^6+2*(a^3*c*p*r+6*s^2*x-2*s^2+6*x^2*y-4*x*y)*T^4+(a^3*c*p^2+12*s*x^2-8*s*x)*T^2+4*g x) →
  ∃ z u v : ℤ, 2*m=g z+2*g u+2*(3*u-1)*v^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 m hdom _hszu _htern _haff _hpow _hp64e _hp64o _hp54e _hp54o
  by_cases hbase : m=-12698 ∨ m=-10235 ∨ (16000 < |m| ∧ |m| ≤ 24000 ∧ m≠-23843 ∧ m≠-23795 ∧ m≠-22655 ∧ m≠-21091 ∧ m≠-19628 ∧ m≠-18803 ∧ m≠-18145 ∧ m≠-17969 ∧ m≠-17555 ∧ m≠16267 ∧ m≠16870 ∧ m≠18241 ∧ m≠18529 ∧ m≠19981 ∧ m≠20551 ∧ m≠21532 ∧ m≠23737)
  · exact h1 m hbase
  · by_cases hszu : ∃ z u v : ℤ, (|z|≤200 ∨ |u|≤120) ∧
        (2*m=g z+2*g u+2*(3*u-1)*v^2 ∨ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1))
    · rcases hszu with ⟨z, u, v, hz | hu, h | h⟩
      · exact h2.1 z u v m hz h
      · exact h2.2.1 z u v m hz h
      · exact h2.2.2.1 z u v m hu h
      · exact h2.2.2.2.1 z u v m hu h
    · by_cases htern : ∃ p q c x y : ℤ, |p|≤4 ∧ |q|≤4 ∧ |c|≤120 ∧ 2*m=g x+g y+g (c-p*x-q*y)
      · rcases htern with ⟨p, q, c, x, y, hp, hq, hc, h⟩
        exact h2.2.2.2.2.1 p q c x y m hp hq hc h
      · by_cases haff : ∃ p r z x : ℤ, |p|≤8 ∧ |r|≤200 ∧ 2*m=g z+g x+g (p*x+r)
        · rcases haff with ⟨p, r, z, x, hp, hr, h⟩
          exact h2.2.2.2.2.2.1 p r z x m hp hr h
        · by_cases hquad : ∃ a b c z x : ℤ, |a|≤3 ∧ |b|≤10 ∧ |c|≤100 ∧ 2*m=g z+g x+g (a*x^2+b*x+c)
          · rcases hquad with ⟨a, b, c, z, x, ha, hb, hc, h⟩
            exact h2.2.2.2.2.2.2.1 a b c z x m ha hb hc h
          · by_cases hpow : ∃ z u d k v : ℤ, |d|≤60 ∧
                (((3*u-1=d*k^2 ∨ 3*u-1=d*k^3 ∨ 3*u-1=d*k^5) ∧ 2*m=g z+2*g u+2*(3*u-1)*v^2) ∨
                 ((6*u+1=d*k^2 ∨ 6*u+1=d*k^3 ∨ 6*u+1=d*k^5) ∧ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1)))
            · rcases hpow with ⟨z, u, d, k, v, hd, ⟨hu | hu | hu, h⟩ | ⟨hu | hu | hu, h⟩⟩
              · exact h2.2.2.2.2.2.2.2.1 z u d k v m hd hu h
              · exact h2.2.2.2.2.2.2.2.2.2.1 z u d k v m hd hu h
              · exact h2.2.2.2.2.2.2.2.2.2.2.2.1 z u d k v m hd hu h
              · exact h2.2.2.2.2.2.2.2.2.1 z u d k v m hd hu h
              · exact h2.2.2.2.2.2.2.2.2.2.2.1 z u d k v m hd hu h
              · exact h2.2.2.2.2.2.2.2.2.2.2.2.2 z u d k v m hd hu h
            · rcases Classical.em (∃ u c q a k j r p y s x T w : ℤ, 2*(3*u-1)=c*q^2*a^3 ∧ q*w=T*(c*T^8+k*T^6+j*T^4+r*T^2+p) ∧ 2*a*k+3*y=0 ∧ 2*a^2*c*j+a^2*k^2+3*a*c*s-3*y^2=0 ∧ 2*a^3*c^2*r+2*a^3*c*j*k+3*a^2*c^2*x-a^2*c^2-6*a*c*s*y+y^3=0 ∧ 2*a^3*c^2*p+a^3*c*j^2+2*a^3*c*k*r-3*a*c*s^2-6*a*c*x*y+2*a*c*y+3*s*y^2=0 ∧ 2*a^3*c*j*r+2*a^3*c*k*p-6*a*c*s*x+2*a*c*s+3*s^2*y+3*x*y^2-y^2=0 ∧ 2*m=2*g u+(2*a^3*c*j*p+a^3*c*r^2-3*a*c*x^2+2*a*c*x+s^3+6*s*x*y-2*s*y)*T^6+(2*a^3*c*p*r+3*s^2*x-s^2+3*x^2*y-2*x*y)*T^4+(a^3*c*p^2+3*s*x^2-2*s*x)*T^2+g x) with hp096e | hp096e
              · rcases hp096e with ⟨u, c, q, a, k, j, r, p, y, s, x, T, w, hu, hqw, e1, e2, e3, e4, e5, hm⟩
                exact h3.1 u c q a k j r p y s x T w m hu hqw e1 e2 e3 e4 e5 hm
              · rcases Classical.em (∃ u c q a k j r p y s x T w : ℤ, 6*u+1=c*q^2*a^3 ∧ q*(2*w+1)=T*(2*c*T^8+k*T^6+j*T^4+r*T^2+p) ∧ a*k+3*y=0 ∧ 4*a^2*c*j+a^2*k^2+12*a*c*s-12*y^2=0 ∧ 2*a^3*c^2*r+a^3*c*j*k+6*a^2*c^2*x-2*a^2*c^2-12*a*c*s*y+2*y^3=0 ∧ 4*a^3*c^2*p+a^3*c*j^2+2*a^3*c*k*r-12*a*c*s^2-24*a*c*x*y+8*a*c*y+12*s*y^2=0 ∧ a^3*c*j*r+a^3*c*k*p-12*a*c*s*x+4*a*c*s+6*s^2*y+6*x*y^2-2*y^2=0 ∧ 8*m=4*g (u+1)+4*g u-(6*u+1)+(2*a^3*c*j*p+a^3*c*r^2-12*a*c*x^2+8*a*c*x+4*s^3+24*s*x*y-8*s*y)*T^6+2*(a^3*c*p*r+6*s^2*x-2*s^2+6*x^2*y-4*x*y)*T^4+(a^3*c*p^2+12*s*x^2-8*s*x)*T^2+4*g x) with hp096o | hp096o
                · rcases hp096o with ⟨u, c, q, a, k, j, r, p, y, s, x, T, w, hu, hqw, e1, e2, e3, e4, e5, hm⟩
                  exact h3.2 u c q a k j r p y s x T w m hu hqw e1 e2 e3 e4 e5 hm
                · have hrem : m=-1058 ∨ m=-5090 ∨ m=3565 ∨ m=5320 ∨ m=-7013 ∨ m=-13490 ∨ m=-11189 ∨ m=-10223 ∨ m=-10163 ∨ m=11251 ∨ m=15187 ∨ m=-23843 ∨ m=-23795 ∨ m=-22655 ∨ m=-21091 ∨ m=-19628 ∨ m=-18803 ∨ m=-18145 ∨ m=-17969 ∨ m=-17555 ∨ m=16267 ∨ m=16870 ∨ m=18241 ∨ m=18529 ∨ m=19981 ∨ m=20551 ∨ m=21532 ∨ m=23737 ∨ 24000 < |m| := by
                    rcases hdom with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hgt
                    · exact Or.inl hm0
                    · exact Or.inr (Or.inl hm1)
                    · exact Or.inr (Or.inr (Or.inl hm2))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl hm3)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm4))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm5)))))
                    · exact False.elim (hbase (Or.inl hm6))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm7))))))
                    · exact False.elim (hbase (Or.inr (Or.inl hm8)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm9)))))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm10))))))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm11)))))))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm12))))))))))
                    · right; right; right; right; right; right; right; right; right; right; right
                      by_cases hn0 : m = -23843
                      · exact Or.inl hn0
                      · right
                        by_cases hn1 : m = -23795
                        · exact Or.inl hn1
                        · right
                          by_cases hn2 : m = -22655
                          · exact Or.inl hn2
                          · right
                            by_cases hn3 : m = -21091
                            · exact Or.inl hn3
                            · right
                              by_cases hn4 : m = -19628
                              · exact Or.inl hn4
                              · right
                                by_cases hn5 : m = -18803
                                · exact Or.inl hn5
                                · right
                                  by_cases hn6 : m = -18145
                                  · exact Or.inl hn6
                                  · right
                                    by_cases hn7 : m = -17969
                                    · exact Or.inl hn7
                                    · right
                                      by_cases hn8 : m = -17555
                                      · exact Or.inl hn8
                                      · right
                                        by_cases hn9 : m = 16267
                                        · exact Or.inl hn9
                                        · right
                                          by_cases hn10 : m = 16870
                                          · exact Or.inl hn10
                                          · right
                                            by_cases hn11 : m = 18241
                                            · exact Or.inl hn11
                                            · right
                                              by_cases hn12 : m = 18529
                                              · exact Or.inl hn12
                                              · right
                                                by_cases hn13 : m = 19981
                                                · exact Or.inl hn13
                                                · right
                                                  by_cases hn14 : m = 20551
                                                  · exact Or.inl hn14
                                                  · right
                                                    by_cases hn15 : m = 21532
                                                    · exact Or.inl hn15
                                                    · right
                                                      by_cases hn16 : m = 23737
                                                      · exact Or.inl hn16
                                                      · right
                                                        by_contra hle
                                                        exact hbase (Or.inr (Or.inr (⟨hgt, not_lt.mp hle, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12, hn13, hn14, hn15, hn16⟩)))
                  push_neg at hszu htern haff hquad
                  exact h4 m hrem hszu htern haff hquad
                    (fun z u d k v hd =>
                      ⟨fun hu h => hpow ⟨z, u, d, k, v, hd, Or.inl ⟨hu, h⟩⟩,
                       fun hu h => hpow ⟨z, u, d, k, v, hd, Or.inr ⟨hu, h⟩⟩⟩)
                    (fun u c q a k j r p y s x T w hu hqw e1 e2 e3 e4 e5 hm =>
                      hp096e ⟨u, c, q, a, k, j, r, p, y, s, x, T, w, hu, hqw, e1, e2, e3, e4, e5, hm⟩)
                    (fun u c q a k j r p y s x T w hu hqw e1 e2 e3 e4 e5 hm =>
                      hp096o ⟨u, c, q, a, k, j, r, p, y, s, x, T, w, hu, hqw, e1, e2, e3, e4, e5, hm⟩)

end OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
