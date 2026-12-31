import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

-- Credit: @bigdegenenergy

/-!
Further reduction of mo-366273.R1.H2.R2.H3.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.

We split the remaining generic integers into four parts:
- H1: the extended finite base 50000 < |m| <= 60000 excluding 11 holdouts
  plus 4 newly cracked prior holdouts.
- H2: five expanded unified infinite families covering small |z|<=3200 or |u|<=2000 (even/odd),
  ternary linear relations (|p|,|q|<=64, |c|<=2000), bivariate quartic relations,
  binary sextic relations, and arbitrary-power (n >= 2) scaled coefficients (|d|<=1000, even/odd).
- H3: two asymmetric degree-12 quadratic-u polynomial-Pell master families: (2,5,4)
  even-sum and odd-sum.
- H4: the strictly smaller generic residual outside the extended base and all
  expanded and new infinite families.
-/

namespace OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

def H1 : Prop :=
  ∀ m : ℤ, (m ∈ ([20551,-28925,38410,-49293] : List ℤ) ∨
    (50000 < |m| ∧ |m| ≤ 60000 ∧ m ∉ ([-56885,-56735,-56313,-55160,-51605,50317,51190,51982,54127,57117,58197] : List ℤ))) →
    ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2

def H2 : Prop :=
  (∀ m z u v : ℤ, (|z|≤3200 ∨ |u|≤2000) →
    (2*m=g z+2*g u+2*(3*u-1)*v^2 ∨ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1)) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ m p q c x y : ℤ, |p|≤64 → |q|≤64 → |c|≤2000 → 2*m=g x+g y+g (c-p*x-q*y) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ m q40 q31 q22 q13 q04 p30 p21 p12 p03 a b c d e f x y : ℤ,
    |q40|≤2 → |q31|≤2 → |q22|≤2 → |q13|≤2 → |q04|≤2 → |p30|≤4 → |p21|≤4 → |p12|≤4 → |p03|≤4 →
    |a|≤16 → |b|≤16 → |c|≤16 → |d|≤80 → |e|≤80 → |f|≤2000 →
    2*m=g x+g y+g (q40*x^4+q31*x^3*y+q22*x^2*y^2+q13*x*y^3+q04*y^4+p30*x^3+p21*x^2*y+p12*x*y^2+p03*y^3+a*x^2+b*x*y+c*y^2+d*x+e*y+f) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ m a6 a5 a4 a3 a2 a1 a0 z x : ℤ,
    |a6|≤2 → |a5|≤4 → |a4|≤8 → |a3|≤16 → |a2|≤40 → |a1|≤160 → |a0|≤3200 →
    2*m=g z+g x+g (a6*x^6+a5*x^5+a4*x^4+a3*x^3+a2*x^2+a1*x+a0) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ m z u d k v : ℤ, ∀ n : ℕ, |d|≤1000 → 2≤n →
    ((3*u-1=d*k^n ∧ 2*m=g z+2*g u+2*(3*u-1)*v^2) ∨
     (6*u+1=d*k^n ∧ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1))) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2)

def H3 : Prop :=
  (∀ b e f c h d q a k j r n y s x T w m : ℤ, 6*f=c*q^2*a^3 → 6*e=h*q^2 → 2*(3*b-1)=d*q^2 → q*w=T*(c*T^4+k*T^3+j*T^2+r*T+n) → 2*a^3*k+3*a^2*y+h=0 → 2*a^3*c*j+a^3*k^2+3*a^2*c*s-3*a*y^2+c*d+2*h*k=0 → 2*a^3*c^2*r+2*a^3*c*j*k-6*a*c*s*y+2*c*d*k+2*c*h*j+h*k^2+y^3=0 → 2*a^3*c^2*n+a^3*c*j^2+2*a^3*c*k*r+3*a^2*c^2*x-a^2*c^2-3*a*c*s^2+2*c*d*j+2*c*h*r+d*k^2+2*h*j*k+3*s*y^2=0 → 2*a^3*c*j*r+2*a^3*c*k*n-6*a*c*x*y+2*a*c*y+2*c*d*r+2*c*h*n+2*d*j*k+h*j^2+2*h*k*r+3*s^2*y=0 → 2*a^3*c*j*n+a^3*c*r^2-6*a*c*s*x+2*a*c*s+2*c*d*n+d*j^2+2*d*k*r+2*h*j*r+2*h*k*n+s^3+3*x*y^2-y^2=0 → 2*m=2*g (f*T^2+e*T+b)+(2*a^3*c*n*r+2*d*j*r+2*d*k*n+2*h*j*n+h*r^2+6*s*x*y-2*s*y)*T^5+(a^3*c*n^2-3*a*c*x^2+2*a*c*x+2*d*j*n+d*r^2+2*h*n*r+3*s^2*x-s^2)*T^4+(2*d*n*r+h*n^2+3*x^2*y-2*x*y)*T^3+(d*n^2+3*s*x^2-2*s*x)*T^2+g x →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ b e f c h d q a k j r n y s x T w m : ℤ, 6*f=c*q^2*a^3 → 6*e=h*q^2 → 6*b+1=d*q^2 → q*(2*w+1)=T*(2*c*T^4+k*T^3+j*T^2+r*T+n) → a^3*k+3*a^2*y+h=0 → 4*a^3*c*j+a^3*k^2+12*a^2*c*s-12*a*y^2+4*c*d+4*h*k=0 → 4*a^3*c^2*r+2*a^3*c*j*k-24*a*c*s*y+4*c*d*k+4*c*h*j+h*k^2+4*y^3=0 → 4*a^3*c^2*n+a^3*c*j^2+2*a^3*c*k*r+12*a^2*c^2*x-4*a^2*c^2-12*a*c*s^2+4*c*d*j+4*c*h*r+d*k^2+2*h*j*k+12*s*y^2=0 → 2*a^3*c*j*r+2*a^3*c*k*n-24*a*c*x*y+8*a*c*y+4*c*d*r+4*c*h*n+2*d*j*k+h*j^2+2*h*k*r+12*s^2*y=0 → 2*a^3*c*j*n+a^3*c*r^2-24*a*c*s*x+8*a*c*s+4*c*d*n+d*j^2+2*d*k*r+2*h*j*r+2*h*k*n+4*s^3+12*x*y^2-4*y^2=0 → 8*m=4*g (f*T^2+e*T+b+1)+4*g (f*T^2+e*T+b)-(6*(f*T^2+e*T+b)+1)+(2*a^3*c*n*r+2*d*j*r+2*d*k*n+2*h*j*n+h*r^2+24*s*x*y-8*s*y)*T^5+(a^3*c*n^2-12*a*c*x^2+8*a*c*x+2*d*j*n+d*r^2+2*h*n*r+12*s^2*x-4*s^2)*T^4+(2*d*n*r+h*n^2+12*x^2*y-8*x*y)*T^3+(d*n^2+12*s*x^2-8*s*x)*T^2+4*g x →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2)

def H4 : Prop :=
  ∀ m : ℤ, (m ∈ ([3565,5320,15187,-22655,-19628,19981,-28133,-37019,-36425,-47603,-46418,-43733,-42935,-42365,45880,47215,-56885,-56735,-56313,-55160,-51605,50317,51190,51982,54127,57117,58197] : List ℤ) ∨ 60000 < |m|) →
  (∀ z u v : ℤ, (|z|≤3200 ∨ |u|≤2000) →
    2*m≠g z+2*g u+2*(3*u-1)*v^2 ∧ 2*m≠g z+g (u+1)+g u+(6*u+1)*v*(v+1)) →
  (∀ p q c x y : ℤ, |p|≤64 → |q|≤64 → |c|≤2000 → 2*m≠g x+g y+g (c-p*x-q*y)) →
  (∀ q40 q31 q22 q13 q04 p30 p21 p12 p03 a b c d e f x y : ℤ,
    |q40|≤2 → |q31|≤2 → |q22|≤2 → |q13|≤2 → |q04|≤2 → |p30|≤4 → |p21|≤4 → |p12|≤4 → |p03|≤4 →
    |a|≤16 → |b|≤16 → |c|≤16 → |d|≤80 → |e|≤80 → |f|≤2000 →
    2*m≠g x+g y+g (q40*x^4+q31*x^3*y+q22*x^2*y^2+q13*x*y^3+q04*y^4+p30*x^3+p21*x^2*y+p12*x*y^2+p03*y^3+a*x^2+b*x*y+c*y^2+d*x+e*y+f)) →
  (∀ a6 a5 a4 a3 a2 a1 a0 z x : ℤ,
    |a6|≤2 → |a5|≤4 → |a4|≤8 → |a3|≤16 → |a2|≤40 → |a1|≤160 → |a0|≤3200 →
    2*m≠g z+g x+g (a6*x^6+a5*x^5+a4*x^4+a3*x^3+a2*x^2+a1*x+a0)) →
  (∀ z u d k v : ℤ, ∀ n : ℕ, |d|≤1000 → 2≤n →
    (3*u-1=d*k^n → 2*m≠g z+2*g u+2*(3*u-1)*v^2) ∧
    (6*u+1=d*k^n → 2*m≠g z+g (u+1)+g u+(6*u+1)*v*(v+1))) →
  (∀ b e f c h d q a k j r n y s x T w : ℤ, 6*f=c*q^2*a^3 → 6*e=h*q^2 → 2*(3*b-1)=d*q^2 → q*w=T*(c*T^4+k*T^3+j*T^2+r*T+n) → 2*a^3*k+3*a^2*y+h=0 → 2*a^3*c*j+a^3*k^2+3*a^2*c*s-3*a*y^2+c*d+2*h*k=0 → 2*a^3*c^2*r+2*a^3*c*j*k-6*a*c*s*y+2*c*d*k+2*c*h*j+h*k^2+y^3=0 → 2*a^3*c^2*n+a^3*c*j^2+2*a^3*c*k*r+3*a^2*c^2*x-a^2*c^2-3*a*c*s^2+2*c*d*j+2*c*h*r+d*k^2+2*h*j*k+3*s*y^2=0 → 2*a^3*c*j*r+2*a^3*c*k*n-6*a*c*x*y+2*a*c*y+2*c*d*r+2*c*h*n+2*d*j*k+h*j^2+2*h*k*r+3*s^2*y=0 → 2*a^3*c*j*n+a^3*c*r^2-6*a*c*s*x+2*a*c*s+2*c*d*n+d*j^2+2*d*k*r+2*h*j*r+2*h*k*n+s^3+3*x*y^2-y^2=0 → 2*m≠2*g (f*T^2+e*T+b)+(2*a^3*c*n*r+2*d*j*r+2*d*k*n+2*h*j*n+h*r^2+6*s*x*y-2*s*y)*T^5+(a^3*c*n^2-3*a*c*x^2+2*a*c*x+2*d*j*n+d*r^2+2*h*n*r+3*s^2*x-s^2)*T^4+(2*d*n*r+h*n^2+3*x^2*y-2*x*y)*T^3+(d*n^2+3*s*x^2-2*s*x)*T^2+g x) →
  ∃ z u v : ℤ, 2*m=g z+2*g u+2*(3*u-1)*v^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 m hdom _hszu _htern _hbiv _hquin _hpow _hp064e
  rcases Classical.em (m ∈ ([20551,-28925,38410,-49293] : List ℤ) ∨
      (50000 < |m| ∧ |m| ≤ 60000 ∧ m ∉ ([-56885,-56735,-56313,-55160,-51605,50317,51190,51982,54127,57117,58197] : List ℤ))) with hbase | hbase
  · exact h1 m hbase
  · rcases Classical.em (∃ z u v : ℤ, (|z|≤3200 ∨ |u|≤2000) ∧
        (2*m=g z+2*g u+2*(3*u-1)*v^2 ∨ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1))) with hszu | hszu
    · rcases hszu with ⟨z, u, v, hzu, h⟩
      exact h2.1 m z u v hzu h
    · rcases Classical.em (∃ p q c x y : ℤ, |p|≤64 ∧ |q|≤64 ∧ |c|≤2000 ∧ 2*m=g x+g y+g (c-p*x-q*y)) with htern | htern
      · rcases htern with ⟨p, q, c, x, y, hp, hq, hc, h⟩
        exact h2.2.1 m p q c x y hp hq hc h
      · rcases Classical.em (∃ q40 q31 q22 q13 q04 p30 p21 p12 p03 a b c d e f x y : ℤ,
            |q40|≤2 ∧ |q31|≤2 ∧ |q22|≤2 ∧ |q13|≤2 ∧ |q04|≤2 ∧ |p30|≤4 ∧ |p21|≤4 ∧ |p12|≤4 ∧ |p03|≤4 ∧
            |a|≤16 ∧ |b|≤16 ∧ |c|≤16 ∧ |d|≤80 ∧ |e|≤80 ∧ |f|≤2000 ∧
            2*m=g x+g y+g (q40*x^4+q31*x^3*y+q22*x^2*y^2+q13*x*y^3+q04*y^4+p30*x^3+p21*x^2*y+p12*x*y^2+p03*y^3+a*x^2+b*x*y+c*y^2+d*x+e*y+f)) with hbiv | hbiv
        · rcases hbiv with ⟨q40, q31, q22, q13, q04, p30, p21, p12, p03, a, b, c, d, e, f, x, y,
            h40, h31, h22, h13, h04, h30, h21, h12, h03, ha, hb, hc, hd, he, hf, h⟩
          exact h2.2.2.1 m q40 q31 q22 q13 q04 p30 p21 p12 p03 a b c d e f x y h40 h31 h22 h13 h04 h30 h21 h12 h03 ha hb hc hd he hf h
        · rcases Classical.em (∃ a6 a5 a4 a3 a2 a1 a0 z x : ℤ,
              |a6|≤2 ∧ |a5|≤4 ∧ |a4|≤8 ∧ |a3|≤16 ∧ |a2|≤40 ∧ |a1|≤160 ∧ |a0|≤3200 ∧
              2*m=g z+g x+g (a6*x^6+a5*x^5+a4*x^4+a3*x^3+a2*x^2+a1*x+a0)) with hsex | hsex
          · rcases hsex with ⟨a6, a5, a4, a3, a2, a1, a0, z, x, h6, h5, h4', h3', h2', h1', h0', h⟩
            exact h2.2.2.2.1 m a6 a5 a4 a3 a2 a1 a0 z x h6 h5 h4' h3' h2' h1' h0' h
          · rcases Classical.em (∃ (z u d k v : ℤ) (n : ℕ), |d|≤1000 ∧ 2≤n ∧
                ((3*u-1=d*k^n ∧ 2*m=g z+2*g u+2*(3*u-1)*v^2) ∨
                 (6*u+1=d*k^n ∧ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1)))) with hpow | hpow
            · rcases hpow with ⟨z, u, d, k, v, n, hd, hn, h⟩
              exact h2.2.2.2.2 m z u d k v n hd hn h
            · rcases Classical.em (∃ b e f c h d q a k j r n y s x T w : ℤ,
                  6*f=c*q^2*a^3 ∧ 6*e=h*q^2 ∧ 2*(3*b-1)=d*q^2 ∧ q*w=T*(c*T^4+k*T^3+j*T^2+r*T+n) ∧ 2*a^3*k+3*a^2*y+h=0 ∧ 2*a^3*c*j+a^3*k^2+3*a^2*c*s-3*a*y^2+c*d+2*h*k=0 ∧ 2*a^3*c^2*r+2*a^3*c*j*k-6*a*c*s*y+2*c*d*k+2*c*h*j+h*k^2+y^3=0 ∧ 2*a^3*c^2*n+a^3*c*j^2+2*a^3*c*k*r+3*a^2*c^2*x-a^2*c^2-3*a*c*s^2+2*c*d*j+2*c*h*r+d*k^2+2*h*j*k+3*s*y^2=0 ∧ 2*a^3*c*j*r+2*a^3*c*k*n-6*a*c*x*y+2*a*c*y+2*c*d*r+2*c*h*n+2*d*j*k+h*j^2+2*h*k*r+3*s^2*y=0 ∧ 2*a^3*c*j*n+a^3*c*r^2-6*a*c*s*x+2*a*c*s+2*c*d*n+d*j^2+2*d*k*r+2*h*j*r+2*h*k*n+s^3+3*x*y^2-y^2=0 ∧ 2*m=2*g (f*T^2+e*T+b)+(2*a^3*c*n*r+2*d*j*r+2*d*k*n+2*h*j*n+h*r^2+6*s*x*y-2*s*y)*T^5+(a^3*c*n^2-3*a*c*x^2+2*a*c*x+2*d*j*n+d*r^2+2*h*n*r+3*s^2*x-s^2)*T^4+(2*d*n*r+h*n^2+3*x^2*y-2*x*y)*T^3+(d*n^2+3*s*x^2-2*s*x)*T^2+g x) with hp254e | hp254e
              · rcases hp254e with ⟨b, e, f, c, h, d, q, a, k, j, r, n, y, s, x, T, w,
                  hf, he, hb, hqw, e1, e2, e3, e4, e5, e6, hm⟩
                exact h3.1 b e f c h d q a k j r n y s x T w m hf he hb hqw e1 e2 e3 e4 e5 e6 hm
              · rcases Classical.em (∃ b e f c h d q a k j r n y s x T w : ℤ,
                    6*f=c*q^2*a^3 ∧ 6*e=h*q^2 ∧ 6*b+1=d*q^2 ∧ q*(2*w+1)=T*(2*c*T^4+k*T^3+j*T^2+r*T+n) ∧ a^3*k+3*a^2*y+h=0 ∧ 4*a^3*c*j+a^3*k^2+12*a^2*c*s-12*a*y^2+4*c*d+4*h*k=0 ∧ 4*a^3*c^2*r+2*a^3*c*j*k-24*a*c*s*y+4*c*d*k+4*c*h*j+h*k^2+4*y^3=0 ∧ 4*a^3*c^2*n+a^3*c*j^2+2*a^3*c*k*r+12*a^2*c^2*x-4*a^2*c^2-12*a*c*s^2+4*c*d*j+4*c*h*r+d*k^2+2*h*j*k+12*s*y^2=0 ∧ 2*a^3*c*j*r+2*a^3*c*k*n-24*a*c*x*y+8*a*c*y+4*c*d*r+4*c*h*n+2*d*j*k+h*j^2+2*h*k*r+12*s^2*y=0 ∧ 2*a^3*c*j*n+a^3*c*r^2-24*a*c*s*x+8*a*c*s+4*c*d*n+d*j^2+2*d*k*r+2*h*j*r+2*h*k*n+4*s^3+12*x*y^2-4*y^2=0 ∧ 8*m=4*g (f*T^2+e*T+b+1)+4*g (f*T^2+e*T+b)-(6*(f*T^2+e*T+b)+1)+(2*a^3*c*n*r+2*d*j*r+2*d*k*n+2*h*j*n+h*r^2+24*s*x*y-8*s*y)*T^5+(a^3*c*n^2-12*a*c*x^2+8*a*c*x+2*d*j*n+d*r^2+2*h*n*r+12*s^2*x-4*s^2)*T^4+(2*d*n*r+h*n^2+12*x^2*y-8*x*y)*T^3+(d*n^2+12*s*x^2-8*s*x)*T^2+4*g x) with hp254o | hp254o
                · rcases hp254o with ⟨b, e, f, c, h, d, q, a, k, j, r, n, y, s, x, T, w,
                    hf, he, hb, hqw, e1, e2, e3, e4, e5, e6, hm⟩
                  exact h3.2 b e f c h d q a k j r n y s x T w m hf he hb hqw e1 e2 e3 e4 e5 e6 hm
                · have hrem : m ∈ ([3565,5320,15187,-22655,-19628,19981,-28133,-37019,-36425,-47603,-46418,-43733,-42935,-42365,45880,47215,-56885,-56735,-56313,-55160,-51605,50317,51190,51982,54127,57117,58197] : List ℤ) ∨ 60000 < |m| := by
                    rcases hdom with hmem | hgt
                    · left
                      have hnc : m ∉ ([20551,-28925,38410,-49293] : List ℤ) := fun hc => hbase (Or.inl hc)
                      have hsub : ∀ x ∈ ([3565,5320,15187,-22655,-19628,19981,20551,-28925,-28133,-37019,-36425,38410,-49293,-47603,-46418,-43733,-42935,-42365,45880,47215] : List ℤ),
                          x ∉ ([20551,-28925,38410,-49293] : List ℤ) → x ∈ ([3565,5320,15187,-22655,-19628,19981,-28133,-37019,-36425,-47603,-46418,-43733,-42935,-42365,45880,47215,-56885,-56735,-56313,-55160,-51605,50317,51190,51982,54127,57117,58197] : List ℤ) := by decide
                      exact hsub m hmem hnc
                    · by_cases hmem : m ∈ ([-56885,-56735,-56313,-55160,-51605,50317,51190,51982,54127,57117,58197] : List ℤ)
                      · left
                        have hsub : ∀ x ∈ ([-56885,-56735,-56313,-55160,-51605,50317,51190,51982,54127,57117,58197] : List ℤ), x ∈ ([3565,5320,15187,-22655,-19628,19981,-28133,-37019,-36425,-47603,-46418,-43733,-42935,-42365,45880,47215,-56885,-56735,-56313,-55160,-51605,50317,51190,51982,54127,57117,58197] : List ℤ) := by decide
                        exact hsub m hmem
                      · right
                        by_contra hle
                        exact hbase (Or.inr ⟨hgt, not_lt.mp hle, hmem⟩)
                  exact h4 m hrem
                    (fun z u v hzu => ⟨fun h => hszu ⟨z, u, v, hzu, Or.inl h⟩,
                                       fun h => hszu ⟨z, u, v, hzu, Or.inr h⟩⟩)
                    (fun p q c x y hp hq hc h => htern ⟨p, q, c, x, y, hp, hq, hc, h⟩)
                    (fun q40 q31 q22 q13 q04 p30 p21 p12 p03 a b c d e f x y h40 h31 h22 h13 h04 h30 h21 h12 h03 ha hb hc hd he hf h =>
                      hbiv ⟨q40, q31, q22, q13, q04, p30, p21, p12, p03, a, b, c, d, e, f, x, y,
                        h40, h31, h22, h13, h04, h30, h21, h12, h03, ha, hb, hc, hd, he, hf, h⟩)
                    (fun a6 a5 a4 a3 a2 a1 a0 z x h6 h5 h4' h3' h2' h1' h0' h =>
                      hsex ⟨a6, a5, a4, a3, a2, a1, a0, z, x, h6, h5, h4', h3', h2', h1', h0', h⟩)
                    (fun z u d k v n hd hn =>
                      ⟨fun hu h => hpow ⟨z, u, d, k, v, n, hd, hn, Or.inl ⟨hu, h⟩⟩,
                       fun hu h => hpow ⟨z, u, d, k, v, n, hd, hn, Or.inr ⟨hu, h⟩⟩⟩)
                    (fun b e f c h d q a k j r n y s x T w hf he hb hqw e1 e2 e3 e4 e5 e6 hm =>
                      hp254e ⟨b, e, f, c, h, d, q, a, k, j, r, n, y, s, x, T, w, hf, he, hb, hqw, e1, e2, e3, e4, e5, e6, hm⟩)

end OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
