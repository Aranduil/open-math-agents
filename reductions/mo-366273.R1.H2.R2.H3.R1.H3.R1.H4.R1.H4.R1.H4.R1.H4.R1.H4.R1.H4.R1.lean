import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

-- Credit: @bigdegenenergy

/-!
Further reduction of mo-366273.R1.H2.R2.H3.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.

We split the remaining generic integers into four parts:
- H1: the extended finite base 32000 < |m| <= 40000 excluding 6 holdouts
  plus 21 newly cracked prior holdouts (reducing total holdouts in |m| <= 40000 from 41 to 26).
- H2: five unified infinite families covering small |z|<=800 or |u|<=500 (even/odd),
  ternary linear relations (|p|,|q|<=16, |c|<=500), bivariate quadratic relations,
  binary quartic relations, and arbitrary-power (n >= 2) scaled coefficients (|d|<=250, even/odd).
- H3: two degree-18 quartic-u polynomial-Pell master families: degree-(4,7,6)
  even-sum and odd-sum.
- H4: the strictly smaller generic residual outside the extended base and all
  expanded and new infinite families.
-/

namespace OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

/-- Extended finite base covering 32000 < |m| <= 40000 plus 21 cracked prior holdouts. -/
def H1 : Prop :=
  ∀ m : ℤ, (m ∈ ([-11189,-10163,11251,-23795,-21091,-18803,-18145,-17555,16267,18241,18529,21532,23737,-31145,-30408,-29693,-26633,-24320,24157,29315,29995] : List ℤ) ∨
    (32000 < |m| ∧ |m| ≤ 40000 ∧ m ∉ ([-39705,-37019,-36425,-35759,35365,38410] : List ℤ))) →
    ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2

/-- Unified small-parameter, ternary linear, bivariate quadratic, binary quartic, and all-power-scaled families. -/
def H2 : Prop :=
  (∀ m z u v : ℤ, (|z|≤800 ∨ |u|≤500) →
    (2*m=g z+2*g u+2*(3*u-1)*v^2 ∨ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1)) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ m p q c x y : ℤ, |p|≤16 → |q|≤16 → |c|≤500 → 2*m=g x+g y+g (c-p*x-q*y) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ m a b c d e f x y : ℤ, |a|≤4 → |b|≤4 → |c|≤4 → |d|≤20 → |e|≤20 → |f|≤500 →
    2*m=g x+g y+g (a*x^2+b*x*y+c*y^2+d*x+e*y+f) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ m a b c d e z x : ℤ, |a|≤2 → |b|≤4 → |c|≤10 → |d|≤40 → |e|≤800 →
    2*m=g z+g x+g (a*x^4+b*x^3+c*x^2+d*x+e) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ m z u d k v : ℤ, ∀ n : ℕ, |d|≤250 → 2≤n →
    ((3*u-1=d*k^n ∧ 2*m=g z+2*g u+2*(3*u-1)*v^2) ∨
     (6*u+1=d*k^n ∧ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1))) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2)

/-- Two degree-18 quartic-u polynomial-Pell master families: degree-(4,7,6) even/odd-sum. -/
def H3 : Prop :=
  (∀ b e f c h d q a k j r y s x T w m : ℤ, 6*f=c*q^2*a^3 → 6*e=h*q^2 → 2*(3*b-1)=d*q^2 → q*w=T*(c*T^6+k*T^4+j*T^2+r) → 2*a^3*k+3*a^2*y+h=0 → 2*a^3*c*j+a^3*k^2+3*a^2*c*s-3*a*y^2+c*d+2*h*k=0 → 2*a^3*c^2*r+2*a^3*c*j*k+3*a^2*c^2*x-a^2*c^2-6*a*c*s*y+2*c*d*k+2*c*h*j+h*k^2+y^3=0 → a^3*c*j^2+2*a^3*c*k*r-3*a*c*s^2-6*a*c*x*y+2*a*c*y+2*c*d*j+2*c*h*r+d*k^2+2*h*j*k+3*s*y^2=0 → 2*a^3*c*j*r-6*a*c*s*x+2*a*c*s+2*c*d*r+2*d*j*k+h*j^2+2*h*k*r+3*s^2*y+3*x*y^2-y^2=0 → 2*m=2*g (b+e*T^2+f*T^4)+(a^3*c*r^2-3*a*c*x^2+2*a*c*x+d*j^2+2*d*k*r+2*h*j*r+s^3+6*s*x*y-2*s*y)*T^6+(2*d*j*r+h*r^2+3*s^2*x-s^2+3*x^2*y-2*x*y)*T^4+(d*r^2+3*s*x^2-2*s*x)*T^2+g x →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ b e f c h d q a k j r y s x T w m : ℤ, 6*f=c*q^2*a^3 → 6*e=h*q^2 → 6*b+1=d*q^2 → q*(2*w+1)=T*(2*c*T^6+k*T^4+j*T^2+r) → a^3*k+3*a^2*y+h=0 → 4*a^3*c*j+a^3*k^2+12*a^2*c*s-12*a*y^2+4*c*d+4*h*k=0 → 4*a^3*c^2*r+2*a^3*c*j*k+12*a^2*c^2*x-4*a^2*c^2-24*a*c*s*y+4*c*d*k+4*c*h*j+h*k^2+4*y^3=0 → a^3*c*j^2+2*a^3*c*k*r-12*a*c*s^2-24*a*c*x*y+8*a*c*y+4*c*d*j+4*c*h*r+d*k^2+2*h*j*k+12*s*y^2=0 → 2*a^3*c*j*r-24*a*c*s*x+8*a*c*s+4*c*d*r+2*d*j*k+h*j^2+2*h*k*r+12*s^2*y+12*x*y^2-4*y^2=0 → 8*m=4*g (b+e*T^2+f*T^4+1)+4*g (b+e*T^2+f*T^4)-(6*(b+e*T^2+f*T^4)+1)+(a^3*c*r^2-12*a*c*x^2+8*a*c*x+d*j^2+2*d*k*r+2*h*j*r+4*s^3+24*s*x*y-8*s*y)*T^6+(2*d*j*r+h*r^2+12*s^2*x-4*s^2+12*x^2*y-8*x*y)*T^4+(d*r^2+12*s*x^2-8*s*x)*T^2+4*g x →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2)

/-- Remaining generic integers outside the extended base and all infinite families. -/
def H4 : Prop :=
  ∀ m : ℤ, (m ∈ ([-1058,-5090,3565,5320,-7013,-13490,-10223,15187,-22655,-19628,16870,19981,20551,-28925,-28133,-27671,-27323,25003,28462,31192,-39705,-37019,-36425,-35759,35365,38410] : List ℤ) ∨ 40000 < |m|) →
  (∀ z u v : ℤ, (|z|≤800 ∨ |u|≤500) →
    2*m≠g z+2*g u+2*(3*u-1)*v^2 ∧ 2*m≠g z+g (u+1)+g u+(6*u+1)*v*(v+1)) →
  (∀ p q c x y : ℤ, |p|≤16 → |q|≤16 → |c|≤500 → 2*m≠g x+g y+g (c-p*x-q*y)) →
  (∀ a b c d e f x y : ℤ, |a|≤4 → |b|≤4 → |c|≤4 → |d|≤20 → |e|≤20 → |f|≤500 →
    2*m≠g x+g y+g (a*x^2+b*x*y+c*y^2+d*x+e*y+f)) →
  (∀ a b c d e z x : ℤ, |a|≤2 → |b|≤4 → |c|≤10 → |d|≤40 → |e|≤800 →
    2*m≠g z+g x+g (a*x^4+b*x^3+c*x^2+d*x+e)) →
  (∀ z u d k v : ℤ, ∀ n : ℕ, |d|≤250 → 2≤n →
    (3*u-1=d*k^n → 2*m≠g z+2*g u+2*(3*u-1)*v^2) ∧
    (6*u+1=d*k^n → 2*m≠g z+g (u+1)+g u+(6*u+1)*v*(v+1))) →
  (∀ b e f c h d q a k j r y s x T w : ℤ, 6*f=c*q^2*a^3 → 6*e=h*q^2 → 2*(3*b-1)=d*q^2 → q*w=T*(c*T^6+k*T^4+j*T^2+r) → 2*a^3*k+3*a^2*y+h=0 → 2*a^3*c*j+a^3*k^2+3*a^2*c*s-3*a*y^2+c*d+2*h*k=0 → 2*a^3*c^2*r+2*a^3*c*j*k+3*a^2*c^2*x-a^2*c^2-6*a*c*s*y+2*c*d*k+2*c*h*j+h*k^2+y^3=0 → a^3*c*j^2+2*a^3*c*k*r-3*a*c*s^2-6*a*c*x*y+2*a*c*y+2*c*d*j+2*c*h*r+d*k^2+2*h*j*k+3*s*y^2=0 → 2*a^3*c*j*r-6*a*c*s*x+2*a*c*s+2*c*d*r+2*d*j*k+h*j^2+2*h*k*r+3*s^2*y+3*x*y^2-y^2=0 → 2*m≠2*g (b+e*T^2+f*T^4)+(a^3*c*r^2-3*a*c*x^2+2*a*c*x+d*j^2+2*d*k*r+2*h*j*r+s^3+6*s*x*y-2*s*y)*T^6+(2*d*j*r+h*r^2+3*s^2*x-s^2+3*x^2*y-2*x*y)*T^4+(d*r^2+3*s*x^2-2*s*x)*T^2+g x) →
  ∃ z u v : ℤ, 2*m=g z+2*g u+2*(3*u-1)*v^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 m hdom _hszu _htern _hcub _hpow _hp286e
  by_cases hbase : m ∈ ([-11189,-10163,11251,-23795,-21091,-18803,-18145,-17555,16267,18241,18529,21532,23737,-31145,-30408,-29693,-26633,-24320,24157,29315,29995] : List ℤ) ∨
      (32000 < |m| ∧ |m| ≤ 40000 ∧ m ∉ ([-39705,-37019,-36425,-35759,35365,38410] : List ℤ))
  · exact h1 m hbase
  · by_cases hszu : ∃ z u v : ℤ, (|z|≤800 ∨ |u|≤500) ∧
        (2*m=g z+2*g u+2*(3*u-1)*v^2 ∨ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1))
    · rcases hszu with ⟨z, u, v, hzu, h⟩
      exact h2.1 m z u v hzu h
    · by_cases htern : ∃ p q c x y : ℤ, |p|≤16 ∧ |q|≤16 ∧ |c|≤500 ∧ 2*m=g x+g y+g (c-p*x-q*y)
      · rcases htern with ⟨p, q, c, x, y, hp, hq, hc, h⟩
        exact h2.2.1 m p q c x y hp hq hc h
      · by_cases hbiv : ∃ a b c d e f x y : ℤ, |a|≤4 ∧ |b|≤4 ∧ |c|≤4 ∧ |d|≤20 ∧ |e|≤20 ∧ |f|≤500 ∧
            2*m=g x+g y+g (a*x^2+b*x*y+c*y^2+d*x+e*y+f)
        · rcases hbiv with ⟨a, b, c, d, e, f, x, y, ha, hb, hc, hd, he, hf, h⟩
          exact h2.2.2.1 m a b c d e f x y ha hb hc hd he hf h
        · by_cases hquar : ∃ a b c d e z x : ℤ, |a|≤2 ∧ |b|≤4 ∧ |c|≤10 ∧ |d|≤40 ∧ |e|≤800 ∧
              2*m=g z+g x+g (a*x^4+b*x^3+c*x^2+d*x+e)
          · rcases hquar with ⟨a, b, c, d, e, z, x, ha, hb, hc, hd, he, h⟩
            exact h2.2.2.2.1 m a b c d e z x ha hb hc hd he h
          · by_cases hpow : ∃ (z u d k v : ℤ) (n : ℕ), |d|≤250 ∧ 2≤n ∧
                ((3*u-1=d*k^n ∧ 2*m=g z+2*g u+2*(3*u-1)*v^2) ∨
                 (6*u+1=d*k^n ∧ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1)))
            · rcases hpow with ⟨z, u, d, k, v, n, hd, hn, h⟩
              exact h2.2.2.2.2 m z u d k v n hd hn h
            · rcases Classical.em (∃ b e f c h d q a k j r y s x T w : ℤ, 6*f=c*q^2*a^3 ∧ 6*e=h*q^2 ∧ 2*(3*b-1)=d*q^2 ∧ q*w=T*(c*T^6+k*T^4+j*T^2+r) ∧ 2*a^3*k+3*a^2*y+h=0 ∧ 2*a^3*c*j+a^3*k^2+3*a^2*c*s-3*a*y^2+c*d+2*h*k=0 ∧ 2*a^3*c^2*r+2*a^3*c*j*k+3*a^2*c^2*x-a^2*c^2-6*a*c*s*y+2*c*d*k+2*c*h*j+h*k^2+y^3=0 ∧ a^3*c*j^2+2*a^3*c*k*r-3*a*c*s^2-6*a*c*x*y+2*a*c*y+2*c*d*j+2*c*h*r+d*k^2+2*h*j*k+3*s*y^2=0 ∧ 2*a^3*c*j*r-6*a*c*s*x+2*a*c*s+2*c*d*r+2*d*j*k+h*j^2+2*h*k*r+3*s^2*y+3*x*y^2-y^2=0 ∧ 2*m=2*g (b+e*T^2+f*T^4)+(a^3*c*r^2-3*a*c*x^2+2*a*c*x+d*j^2+2*d*k*r+2*h*j*r+s^3+6*s*x*y-2*s*y)*T^6+(2*d*j*r+h*r^2+3*s^2*x-s^2+3*x^2*y-2*x*y)*T^4+(d*r^2+3*s*x^2-2*s*x)*T^2+g x) with hp476e | hp476e
              · rcases hp476e with ⟨b, e, f, c, h, d, q, a, k, j, r, y, s, x, T, w, hf, he, hb, hqw, e1, e2, e3, e4, e5, hm⟩
                exact h3.1 b e f c h d q a k j r y s x T w m hf he hb hqw e1 e2 e3 e4 e5 hm
              · rcases Classical.em (∃ b e f c h d q a k j r y s x T w : ℤ, 6*f=c*q^2*a^3 ∧ 6*e=h*q^2 ∧ 6*b+1=d*q^2 ∧ q*(2*w+1)=T*(2*c*T^6+k*T^4+j*T^2+r) ∧ a^3*k+3*a^2*y+h=0 ∧ 4*a^3*c*j+a^3*k^2+12*a^2*c*s-12*a*y^2+4*c*d+4*h*k=0 ∧ 4*a^3*c^2*r+2*a^3*c*j*k+12*a^2*c^2*x-4*a^2*c^2-24*a*c*s*y+4*c*d*k+4*c*h*j+h*k^2+4*y^3=0 ∧ a^3*c*j^2+2*a^3*c*k*r-12*a*c*s^2-24*a*c*x*y+8*a*c*y+4*c*d*j+4*c*h*r+d*k^2+2*h*j*k+12*s*y^2=0 ∧ 2*a^3*c*j*r-24*a*c*s*x+8*a*c*s+4*c*d*r+2*d*j*k+h*j^2+2*h*k*r+12*s^2*y+12*x*y^2-4*y^2=0 ∧ 8*m=4*g (b+e*T^2+f*T^4+1)+4*g (b+e*T^2+f*T^4)-(6*(b+e*T^2+f*T^4)+1)+(a^3*c*r^2-12*a*c*x^2+8*a*c*x+d*j^2+2*d*k*r+2*h*j*r+4*s^3+24*s*x*y-8*s*y)*T^6+(2*d*j*r+h*r^2+12*s^2*x-4*s^2+12*x^2*y-8*x*y)*T^4+(d*r^2+12*s*x^2-8*s*x)*T^2+4*g x) with hp476o | hp476o
                · rcases hp476o with ⟨b, e, f, c, h, d, q, a, k, j, r, y, s, x, T, w, hf, he, hb, hqw, e1, e2, e3, e4, e5, hm⟩
                  exact h3.2 b e f c h d q a k j r y s x T w m hf he hb hqw e1 e2 e3 e4 e5 hm
                · have hrem : m ∈ ([-1058,-5090,3565,5320,-7013,-13490,-10223,15187,-22655,-19628,16870,19981,20551,-28925,-28133,-27671,-27323,25003,28462,31192,-39705,-37019,-36425,-35759,35365,38410] : List ℤ) ∨ 40000 < |m| := by
                    rcases hdom with hmem | hgt
                    · left
                      have hnc : m ∉ ([-11189,-10163,11251,-23795,-21091,-18803,-18145,-17555,16267,18241,18529,21532,23737,-31145,-30408,-29693,-26633,-24320,24157,29315,29995] : List ℤ) := fun hc => hbase (Or.inl hc)
                      have hsub : ∀ x ∈ ([-1058,-5090,3565,5320,-7013,-13490,-11189,-10223,-10163,11251,15187,-23795,-22655,-21091,-19628,-18803,-18145,-17555,16267,16870,18241,18529,19981,20551,21532,23737,-31145,-30408,-29693,-28925,-28133,-27671,-27323,-26633,-24320,24157,25003,28462,29315,29995,31192] : List ℤ),
                          x ∉ ([-11189,-10163,11251,-23795,-21091,-18803,-18145,-17555,16267,18241,18529,21532,23737,-31145,-30408,-29693,-26633,-24320,24157,29315,29995] : List ℤ) → x ∈ ([-1058,-5090,3565,5320,-7013,-13490,-10223,15187,-22655,-19628,16870,19981,20551,-28925,-28133,-27671,-27323,25003,28462,31192,-39705,-37019,-36425,-35759,35365,38410] : List ℤ) := by decide
                      exact hsub m hmem hnc
                    · by_cases hmem : m ∈ ([-39705,-37019,-36425,-35759,35365,38410] : List ℤ)
                      · left
                        have hsub : ∀ x ∈ ([-39705,-37019,-36425,-35759,35365,38410] : List ℤ), x ∈ ([-1058,-5090,3565,5320,-7013,-13490,-10223,15187,-22655,-19628,16870,19981,20551,-28925,-28133,-27671,-27323,25003,28462,31192,-39705,-37019,-36425,-35759,35365,38410] : List ℤ) := by decide
                        exact hsub m hmem
                      · right
                        by_contra hle
                        exact hbase (Or.inr ⟨hgt, not_lt.mp hle, hmem⟩)
                  push_neg at hszu htern hbiv hquar
                  exact h4 m hrem hszu htern hbiv hquar
                    (fun z u d k v n hd hn =>
                      ⟨fun hu h => hpow ⟨z, u, d, k, v, n, hd, hn, Or.inl ⟨hu, h⟩⟩,
                       fun hu h => hpow ⟨z, u, d, k, v, n, hd, hn, Or.inr ⟨hu, h⟩⟩⟩)
                    (fun b e f c h d q a k j r y s x T w hf he hb hqw e1 e2 e3 e4 e5 hm =>
                      hp476e ⟨b, e, f, c, h, d, q, a, k, j, r, y, s, x, T, w, hf, he, hb, hqw, e1, e2, e3, e4, e5, hm⟩)

end OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
