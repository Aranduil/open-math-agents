import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1

-- Credit: @bigdegenenergy

/-!
Further reduction of mo-366273.R1.H2.R2.H3.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.

We split the remaining generic integers into four parts:
- H1: the extended finite base 24000 < |m| <= 32000 excluding 15 holdouts
  plus 2 newly cracked prior holdouts (-23843, -17969).
- H2: four unified infinite families covering small |z|<=400 or |u|<=250 (even/odd),
  ternary linear relations (|p|,|q|<=8, |c|<=250), binary cubic/quadratic/affine relations
  (|a|<=2, |b|<=6, |c|<=20, |d|<=400), and square/cube/fifth/seventh-power scaled
  coefficients (|d|<=120, even/odd).
- H3: two degree-18 quadratic-u polynomial-Pell master families: degree-(2,8,6)
  even-sum and odd-sum.
- H4: the strictly smaller generic residual outside the extended base and all
  expanded and new infinite families.
-/

namespace OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

/-- Extended finite base covering 24000 < |m| <= 32000 plus cracked prior holdouts. -/
def H1 : Prop :=
  ∀ m : ℤ, (m=-23843 ∨ m=-17969 ∨ (24000 < |m| ∧ |m| ≤ 32000 ∧ m≠-31145 ∧ m≠-30408 ∧ m≠-29693 ∧ m≠-28925 ∧ m≠-28133 ∧ m≠-27671 ∧ m≠-27323 ∧ m≠-26633 ∧ m≠-24320 ∧ m≠24157 ∧ m≠25003 ∧ m≠28462 ∧ m≠29315 ∧ m≠29995 ∧ m≠31192)) →
    ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2

/-- Unified small-parameter, ternary linear, binary cubic, and power-scaled infinite families. -/
def H2 : Prop :=
  (∀ m z u v : ℤ, (|z|≤400 ∨ |u|≤250) →
    (2*m=g z+2*g u+2*(3*u-1)*v^2 ∨ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1)) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ m p q c x y : ℤ, |p|≤8 → |q|≤8 → |c|≤250 → 2*m=g x+g y+g (c-p*x-q*y) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ m a b c d z x : ℤ, |a|≤2 → |b|≤6 → |c|≤20 → |d|≤400 → 2*m=g z+g x+g (a*x^3+b*x^2+c*x+d) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ m z u d k v : ℤ, |d|≤120 →
    (((3*u-1=d*k^2 ∨ 3*u-1=d*k^3 ∨ 3*u-1=d*k^5 ∨ 3*u-1=d*k^7) ∧ 2*m=g z+2*g u+2*(3*u-1)*v^2) ∨
     ((6*u+1=d*k^2 ∨ 6*u+1=d*k^3 ∨ 6*u+1=d*k^5 ∨ 6*u+1=d*k^7) ∧ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1))) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2)

/-- Two degree-18 quadratic-u polynomial-Pell master families: degree-(2,8,6) even/odd-sum. -/
def H3 : Prop :=
  (∀ b f c d q a k j r p y s x T w m : ℤ, 6*f=c*q^2*a^3 → 2*(3*b-1)=d*q^2 → q*w=c*T^8+k*T^6+j*T^4+r*T^2+p → 2*a^3*k+3*a^2*y+d=0 → 2*a^3*c*j+a^3*k^2+3*a^2*c*s-3*a*y^2+2*d*k=0 → 2*a^3*c^2*r+2*a^3*c*j*k+3*a^2*c^2*x-a^2*c^2-6*a*c*s*y+2*c*d*j+d*k^2+y^3=0 → 2*a^3*c^2*p+a^3*c*j^2+2*a^3*c*k*r-3*a*c*s^2-6*a*c*x*y+2*a*c*y+2*c*d*r+2*d*j*k+3*s*y^2=0 → 2*a^3*c*j*r+2*a^3*c*k*p-6*a*c*s*x+2*a*c*s+2*c*d*p+d*j^2+2*d*k*r+3*s^2*y+3*x*y^2-y^2=0 → 2*m=2*g (b+f*T^2)+(2*a^3*c*j*p+a^3*c*r^2-3*a*c*x^2+2*a*c*x+2*d*j*r+2*d*k*p+s^3+6*s*x*y-2*s*y)*T^6+(2*a^3*c*p*r+2*d*j*p+d*r^2+3*s^2*x-s^2+3*x^2*y-2*x*y)*T^4+(a^3*c*p^2+2*d*p*r+3*s*x^2-2*s*x)*T^2+d*p^2+g x →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ b f c d q a k j r p y s x T w m : ℤ, 6*f=c*q^2*a^3 → 6*b+1=d*q^2 → q*(2*w+1)=2*c*T^8+k*T^6+j*T^4+r*T^2+p → a^3*k+3*a^2*y+d=0 → 4*a^3*c*j+a^3*k^2+12*a^2*c*s-12*a*y^2+4*d*k=0 → 4*a^3*c^2*r+2*a^3*c*j*k+12*a^2*c^2*x-4*a^2*c^2-24*a*c*s*y+4*c*d*j+d*k^2+4*y^3=0 → 4*a^3*c^2*p+a^3*c*j^2+2*a^3*c*k*r-12*a*c*s^2-24*a*c*x*y+8*a*c*y+4*c*d*r+2*d*j*k+12*s*y^2=0 → 2*a^3*c*j*r+2*a^3*c*k*p-24*a*c*s*x+8*a*c*s+4*c*d*p+d*j^2+2*d*k*r+12*s^2*y+12*x*y^2-4*y^2=0 → 8*m=4*g (b+f*T^2+1)+4*g (b+f*T^2)-(6*(b+f*T^2)+1)+(2*a^3*c*j*p+a^3*c*r^2-12*a*c*x^2+8*a*c*x+2*d*j*r+2*d*k*p+4*s^3+24*s*x*y-8*s*y)*T^6+(2*a^3*c*p*r+2*d*j*p+d*r^2+12*s^2*x-4*s^2+12*x^2*y-8*x*y)*T^4+(a^3*c*p^2+2*d*p*r+12*s*x^2-8*s*x)*T^2+d*p^2+4*g x →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2)

/-- Remaining generic integers outside the extended base and all infinite families. -/
def H4 : Prop :=
  ∀ m : ℤ, (m ∈ ([-1058,-5090,3565,5320,-7013,-13490,-11189,-10223,-10163,11251,15187,-23795,-22655,-21091,-19628,-18803,-18145,-17555,16267,16870,18241,18529,19981,20551,21532,23737,-31145,-30408,-29693,-28925,-28133,-27671,-27323,-26633,-24320,24157,25003,28462,29315,29995,31192] : List ℤ) ∨ 32000 < |m|) →
  (∀ z u v : ℤ, (|z|≤400 ∨ |u|≤250) → 2*m≠g z+2*g u+2*(3*u-1)*v^2 ∧ 2*m≠g z+g (u+1)+g u+(6*u+1)*v*(v+1)) →
  (∀ p q c x y : ℤ, |p|≤8 → |q|≤8 → |c|≤250 → 2*m≠g x+g y+g (c-p*x-q*y)) →
  (∀ a b c d z x : ℤ, |a|≤2 → |b|≤6 → |c|≤20 → |d|≤400 → 2*m≠g z+g x+g (a*x^3+b*x^2+c*x+d)) →
  (∀ z u d k v : ℤ, |d|≤120 → ((3*u-1=d*k^2 ∨ 3*u-1=d*k^3 ∨ 3*u-1=d*k^5 ∨ 3*u-1=d*k^7) → 2*m≠g z+2*g u+2*(3*u-1)*v^2) ∧ ((6*u+1=d*k^2 ∨ 6*u+1=d*k^3 ∨ 6*u+1=d*k^5 ∨ 6*u+1=d*k^7) → 2*m≠g z+g (u+1)+g u+(6*u+1)*v*(v+1))) →
  (∀ b f c d q a k j r p y s x T w : ℤ, 6*f=c*q^2*a^3 → 2*(3*b-1)=d*q^2 → q*w=c*T^8+k*T^6+j*T^4+r*T^2+p → 2*a^3*k+3*a^2*y+d=0 → 2*a^3*c*j+a^3*k^2+3*a^2*c*s-3*a*y^2+2*d*k=0 → 2*a^3*c^2*r+2*a^3*c*j*k+3*a^2*c^2*x-a^2*c^2-6*a*c*s*y+2*c*d*j+d*k^2+y^3=0 → 2*a^3*c^2*p+a^3*c*j^2+2*a^3*c*k*r-3*a*c*s^2-6*a*c*x*y+2*a*c*y+2*c*d*r+2*d*j*k+3*s*y^2=0 → 2*a^3*c*j*r+2*a^3*c*k*p-6*a*c*s*x+2*a*c*s+2*c*d*p+d*j^2+2*d*k*r+3*s^2*y+3*x*y^2-y^2=0 → 2*m≠2*g (b+f*T^2)+(2*a^3*c*j*p+a^3*c*r^2-3*a*c*x^2+2*a*c*x+2*d*j*r+2*d*k*p+s^3+6*s*x*y-2*s*y)*T^6+(2*a^3*c*p*r+2*d*j*p+d*r^2+3*s^2*x-s^2+3*x^2*y-2*x*y)*T^4+(a^3*c*p^2+2*d*p*r+3*s*x^2-2*s*x)*T^2+d*p^2+g x) →
  ∃ z u v : ℤ, 2*m=g z+2*g u+2*(3*u-1)*v^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 m hdom _hszu _htern _haff _hquad _hpow _hp096e _hp096o
  by_cases hbase : m=-23843 ∨ m=-17969 ∨ (24000 < |m| ∧ |m| ≤ 32000 ∧ m≠-31145 ∧ m≠-30408 ∧ m≠-29693 ∧ m≠-28925 ∧ m≠-28133 ∧ m≠-27671 ∧ m≠-27323 ∧ m≠-26633 ∧ m≠-24320 ∧ m≠24157 ∧ m≠25003 ∧ m≠28462 ∧ m≠29315 ∧ m≠29995 ∧ m≠31192)
  · exact h1 m hbase
  · by_cases hszu : ∃ z u v : ℤ, (|z|≤400 ∨ |u|≤250) ∧
        (2*m=g z+2*g u+2*(3*u-1)*v^2 ∨ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1))
    · rcases hszu with ⟨z, u, v, hzu, h⟩
      exact h2.1 m z u v hzu h
    · by_cases htern : ∃ p q c x y : ℤ, |p|≤8 ∧ |q|≤8 ∧ |c|≤250 ∧ 2*m=g x+g y+g (c-p*x-q*y)
      · rcases htern with ⟨p, q, c, x, y, hp, hq, hc, h⟩
        exact h2.2.1 m p q c x y hp hq hc h
      · by_cases hcub : ∃ a b c d z x : ℤ, |a|≤2 ∧ |b|≤6 ∧ |c|≤20 ∧ |d|≤400 ∧ 2*m=g z+g x+g (a*x^3+b*x^2+c*x+d)
        · rcases hcub with ⟨a, b, c, d, z, x, ha, hb, hc, hd, h⟩
          exact h2.2.2.1 m a b c d z x ha hb hc hd h
        · by_cases hpow : ∃ z u d k v : ℤ, |d|≤120 ∧
              (((3*u-1=d*k^2 ∨ 3*u-1=d*k^3 ∨ 3*u-1=d*k^5 ∨ 3*u-1=d*k^7) ∧ 2*m=g z+2*g u+2*(3*u-1)*v^2) ∨
               ((6*u+1=d*k^2 ∨ 6*u+1=d*k^3 ∨ 6*u+1=d*k^5 ∨ 6*u+1=d*k^7) ∧ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1)))
          · rcases hpow with ⟨z, u, d, k, v, hd, h⟩
            exact h2.2.2.2 m z u d k v hd h
          · rcases Classical.em (∃ b f c d q a k j r p y s x T w : ℤ, 6*f=c*q^2*a^3 ∧ 2*(3*b-1)=d*q^2 ∧ q*w=c*T^8+k*T^6+j*T^4+r*T^2+p ∧ 2*a^3*k+3*a^2*y+d=0 ∧ 2*a^3*c*j+a^3*k^2+3*a^2*c*s-3*a*y^2+2*d*k=0 ∧ 2*a^3*c^2*r+2*a^3*c*j*k+3*a^2*c^2*x-a^2*c^2-6*a*c*s*y+2*c*d*j+d*k^2+y^3=0 ∧ 2*a^3*c^2*p+a^3*c*j^2+2*a^3*c*k*r-3*a*c*s^2-6*a*c*x*y+2*a*c*y+2*c*d*r+2*d*j*k+3*s*y^2=0 ∧ 2*a^3*c*j*r+2*a^3*c*k*p-6*a*c*s*x+2*a*c*s+2*c*d*p+d*j^2+2*d*k*r+3*s^2*y+3*x*y^2-y^2=0 ∧ 2*m=2*g (b+f*T^2)+(2*a^3*c*j*p+a^3*c*r^2-3*a*c*x^2+2*a*c*x+2*d*j*r+2*d*k*p+s^3+6*s*x*y-2*s*y)*T^6+(2*a^3*c*p*r+2*d*j*p+d*r^2+3*s^2*x-s^2+3*x^2*y-2*x*y)*T^4+(a^3*c*p^2+2*d*p*r+3*s*x^2-2*s*x)*T^2+d*p^2+g x) with hp286e | hp286e
            · rcases hp286e with ⟨b, f, c, d, q, a, k, j, r, p, y, s, x, T, w, hf, hb, hqw, e1, e2, e3, e4, e5, hm⟩
              exact h3.1 b f c d q a k j r p y s x T w m hf hb hqw e1 e2 e3 e4 e5 hm
            · rcases Classical.em (∃ b f c d q a k j r p y s x T w : ℤ, 6*f=c*q^2*a^3 ∧ 6*b+1=d*q^2 ∧ q*(2*w+1)=2*c*T^8+k*T^6+j*T^4+r*T^2+p ∧ a^3*k+3*a^2*y+d=0 ∧ 4*a^3*c*j+a^3*k^2+12*a^2*c*s-12*a*y^2+4*d*k=0 ∧ 4*a^3*c^2*r+2*a^3*c*j*k+12*a^2*c^2*x-4*a^2*c^2-24*a*c*s*y+4*c*d*j+d*k^2+4*y^3=0 ∧ 4*a^3*c^2*p+a^3*c*j^2+2*a^3*c*k*r-12*a*c*s^2-24*a*c*x*y+8*a*c*y+4*c*d*r+2*d*j*k+12*s*y^2=0 ∧ 2*a^3*c*j*r+2*a^3*c*k*p-24*a*c*s*x+8*a*c*s+4*c*d*p+d*j^2+2*d*k*r+12*s^2*y+12*x*y^2-4*y^2=0 ∧ 8*m=4*g (b+f*T^2+1)+4*g (b+f*T^2)-(6*(b+f*T^2)+1)+(2*a^3*c*j*p+a^3*c*r^2-12*a*c*x^2+8*a*c*x+2*d*j*r+2*d*k*p+4*s^3+24*s*x*y-8*s*y)*T^6+(2*a^3*c*p*r+2*d*j*p+d*r^2+12*s^2*x-4*s^2+12*x^2*y-8*x*y)*T^4+(a^3*c*p^2+2*d*p*r+12*s*x^2-8*s*x)*T^2+d*p^2+4*g x) with hp286o | hp286o
              · rcases hp286o with ⟨b, f, c, d, q, a, k, j, r, p, y, s, x, T, w, hf, hb, hqw, e1, e2, e3, e4, e5, hm⟩
                exact h3.2 b f c d q a k j r p y s x T w m hf hb hqw e1 e2 e3 e4 e5 hm
              · have hrem : m ∈ ([-1058,-5090,3565,5320,-7013,-13490,-11189,-10223,-10163,11251,15187,-23795,-22655,-21091,-19628,-18803,-18145,-17555,16267,16870,18241,18529,19981,20551,21532,23737,-31145,-30408,-29693,-28925,-28133,-27671,-27323,-26633,-24320,24157,25003,28462,29315,29995,31192] : List ℤ) ∨ 32000 < |m| := by
                    rcases hdom with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15 | hm16 | hm17 | hm18 | hm19 | hm20 | hm21 | hm22 | hm23 | hm24 | hm25 | hm26 | hm27 | hgt
                    · left; rw [hm0]; decide
                    · left; rw [hm1]; decide
                    · left; rw [hm2]; decide
                    · left; rw [hm3]; decide
                    · left; rw [hm4]; decide
                    · left; rw [hm5]; decide
                    · left; rw [hm6]; decide
                    · left; rw [hm7]; decide
                    · left; rw [hm8]; decide
                    · left; rw [hm9]; decide
                    · left; rw [hm10]; decide
                    · exact False.elim (hbase (Or.inl hm11))
                    · left; rw [hm12]; decide
                    · left; rw [hm13]; decide
                    · left; rw [hm14]; decide
                    · left; rw [hm15]; decide
                    · left; rw [hm16]; decide
                    · left; rw [hm17]; decide
                    · exact False.elim (hbase (Or.inr (Or.inl hm18)))
                    · left; rw [hm19]; decide
                    · left; rw [hm20]; decide
                    · left; rw [hm21]; decide
                    · left; rw [hm22]; decide
                    · left; rw [hm23]; decide
                    · left; rw [hm24]; decide
                    · left; rw [hm25]; decide
                    · left; rw [hm26]; decide
                    · left; rw [hm27]; decide
                    · by_cases hmem : m ∈ ([-1058,-5090,3565,5320,-7013,-13490,-11189,-10223,-10163,11251,15187,-23795,-22655,-21091,-19628,-18803,-18145,-17555,16267,16870,18241,18529,19981,20551,21532,23737,-31145,-30408,-29693,-28925,-28133,-27671,-27323,-26633,-24320,24157,25003,28462,29315,29995,31192] : List ℤ)
                      · exact Or.inl hmem
                      · right
                        by_contra hle
                        have hne : m ≠ -31145 ∧ m ≠ -30408 ∧ m ≠ -29693 ∧ m ≠ -28925 ∧ m ≠ -28133 ∧ m ≠ -27671 ∧ m ≠ -27323 ∧ m ≠ -26633 ∧ m ≠ -24320 ∧ m ≠ 24157 ∧ m ≠ 25003 ∧ m ≠ 28462 ∧ m ≠ 29315 ∧ m ≠ 29995 ∧ m ≠ 31192 := by
                          refine ⟨fun h => hmem (by rw [h]; decide), fun h => hmem (by rw [h]; decide), fun h => hmem (by rw [h]; decide), fun h => hmem (by rw [h]; decide), fun h => hmem (by rw [h]; decide), fun h => hmem (by rw [h]; decide), fun h => hmem (by rw [h]; decide), fun h => hmem (by rw [h]; decide), fun h => hmem (by rw [h]; decide), fun h => hmem (by rw [h]; decide), fun h => hmem (by rw [h]; decide), fun h => hmem (by rw [h]; decide), fun h => hmem (by rw [h]; decide), fun h => hmem (by rw [h]; decide), fun h => hmem (by rw [h]; decide)⟩
                        exact hbase (Or.inr (Or.inr ⟨hgt, not_lt.mp hle, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩))
                push_neg at hszu htern hcub
                exact h4 m hrem hszu htern hcub
                  (fun z u d k v hd =>
                    ⟨fun hu h => hpow ⟨z, u, d, k, v, hd, Or.inl ⟨hu, h⟩⟩,
                     fun hu h => hpow ⟨z, u, d, k, v, hd, Or.inr ⟨hu, h⟩⟩⟩)
                  (fun b f c d q a k j r p y s x T w hf hb hqw e1 e2 e3 e4 e5 hm =>
                    hp286e ⟨b, f, c, d, q, a, k, j, r, p, y, s, x, T, w, hf, hb, hqw, e1, e2, e3, e4, e5, hm⟩)

end OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
