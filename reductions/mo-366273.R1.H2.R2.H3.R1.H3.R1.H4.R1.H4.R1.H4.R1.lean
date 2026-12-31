import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1

-- Credit: @bigdegenenergy

/-!
Further reduction of mo-366273.R1.H2.R2.H3.R1.H3.R1.H4.R1.H4.R1.H4.

We split the remaining generic integers into four parts:
- H1: the extended finite base 10000 < |m| <= 16000 excluding 8 holdouts.
- H2: eleven unified small-parameter, affine-slope, ternary linear-relation,
  and square/cube-scaled coefficient infinite families.
- H3: four degree-12 polynomial-Pell master families: symmetric constant-u
  degree-(6,6,4) even/odd-sum and symmetric quadratic-u degree-(5,5,4) even/odd-sum.
- H4: the strictly smaller generic residual outside the extended base and all
  expanded and new infinite families.
-/

namespace OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

/-- Extended finite base covering 10000 < |m| <= 16000. -/
def H1 : Prop :=
  ∀ m : ℤ, 10000 < |m| → |m| ≤ 16000 → m≠-13490 → m≠-12698 → m≠-11189 → m≠-10235 → m≠-10223 → m≠-10163 → m≠11251 → m≠15187 →
    ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2

/-- Ten unified small-parameter, affine-slope, ternary linear-relation, and square/cube-scaled families. -/
def H2 : Prop :=
  (∀ z u v m : ℤ, |z|≤100 → 2*m=g z+2*g u+2*(3*u-1)*v^2 →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u w m : ℤ, |z|≤100 → 2*m=g z+g (u+1)+g u+(6*u+1)*w*(w+1) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u v m : ℤ, |u|≤60 → 2*m=g z+2*g u+2*(3*u-1)*v^2 →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u w m : ℤ, |u|≤60 → 2*m=g z+g (u+1)+g u+(6*u+1)*w*(w+1) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ p q c x y m : ℤ, |p|≤2 → |q|≤2 → |c|≤60 → 2*m=g x+g y+g (c-p*x-q*y) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ p r z x m : ℤ, |p|≤4 → |r|≤100 → 2*m=g z+g x+g (p*x+r) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u d k v m : ℤ, |d|≤30 → 3*u-1=d*k^2 → 2*m=g z+2*g u+2*(3*u-1)*v^2 →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u d k w m : ℤ, |d|≤30 → 6*u+1=d*k^2 → 2*m=g z+g (u+1)+g u+(6*u+1)*w*(w+1) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u d k v m : ℤ, |d|≤30 → 3*u-1=d*k^3 → 2*m=g z+2*g u+2*(3*u-1)*v^2 →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ z u d k w m : ℤ, |d|≤30 → 6*u+1=d*k^3 → 2*m=g z+g (u+1)+g u+(6*u+1)*w*(w+1) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2)

/-- Four degree-12 polynomial-Pell master families: constant-u (6,6,4) and quadratic-u (5,5,4). -/
def H3 : Prop :=
  (∀ u c q a j r p y x T w m : ℤ, 2*(3*u-1)=c*q^2*a^3 → q*w=c*T^6+j*T^4+r*T^2+p → 2*a*j+3*y=0 → 2*a^2*c*r+a^2*j^2+3*a*c*x-a*c-3*y^2=0 → 2*a^3*c^2*p+2*a^3*c*j*r-6*a*c*x*y+2*a*c*y+y^3=0 → 2*m=2*g u+(2*a^3*c*j*p+a^3*c*r^2-3*a*c*x^2+2*a*c*x+3*x*y^2-y^2)*T^4+(2*a^3*c*p*r+3*x^2*y-2*x*y)*T^2+a^3*c*p^2+g x →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ u c q a j r p y x T w m : ℤ, 6*u+1=c*q^2*a^3 → q*(2*w+1)=2*c*T^6+j*T^4+r*T^2+p → a*j+3*y=0 → 4*a^2*c*r+a^2*j^2+12*a*c*x-4*a*c-12*y^2=0 → 4*a^3*c^2*p+2*a^3*c*j*r-24*a*c*x*y+8*a*c*y+4*y^3=0 → 8*m=4*g (u+1)+4*g u-(6*u+1)+(2*a^3*c*j*p+a^3*c*r^2-12*a*c*x^2+8*a*c*x+12*x*y^2-4*y^2)*T^4+(2*a^3*c*p*r+12*x^2*y-8*x*y)*T^2+a^3*c*p^2+4*g x →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ b f c d q a j r y x T w m : ℤ, 6*f=c*q^2*a^3 → 2*(3*b-1)=d*q^2 → q*w=c*T^5+j*T^3+r*T → 2*a^3*j+3*a^2*y+d=0 → 2*a^3*c*r+a^3*j^2+3*a^2*c*x-a^2*c-3*a*y^2+2*d*j=0 → 2*a^3*c*j*r-6*a*c*x*y+2*a*c*y+2*c*d*r+d*j^2+y^3=0 → 2*m=2*g (b+f*T^2)+(a^3*c*r^2-3*a*c*x^2+2*a*c*x+2*d*j*r+3*x*y^2-y^2)*T^4+(d*r^2+3*x^2*y-2*x*y)*T^2+g x →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ b f c d q a j r y x T w m : ℤ, 6*f=c*q^2*a^3 → 6*b+1=d*q^2 → q*(2*w+1)=2*c*T^5+j*T^3+r*T → a^3*j+3*a^2*y+d=0 → 4*a^3*c*r+a^3*j^2+12*a^2*c*x-4*a^2*c-12*a*y^2+4*d*j=0 → 2*a^3*c*j*r-24*a*c*x*y+8*a*c*y+4*c*d*r+d*j^2+4*y^3=0 → 8*m=4*g (b+f*T^2+1)+4*g (b+f*T^2)-(6*(b+f*T^2)+1)+(a^3*c*r^2-12*a*c*x^2+8*a*c*x+2*d*j*r+12*x*y^2-4*y^2)*T^4+(d*r^2+12*x^2*y-8*x*y)*T^2+4*g x →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2)

/-- Remaining generic integers outside the extended base and all infinite families. -/
def H4 : Prop :=
  ∀ m : ℤ, (m=-1058 ∨ m=-5090 ∨ m=3565 ∨ m=5320 ∨ m=-7013 ∨ m=-13490 ∨ m=-12698 ∨ m=-11189 ∨ m=-10235 ∨ m=-10223 ∨ m=-10163 ∨ m=11251 ∨ m=15187 ∨ 16000 < |m|) →
  (∀ z u v : ℤ, (|z|≤100 ∨ |u|≤60) → 2*m≠g z+2*g u+2*(3*u-1)*v^2 ∧ 2*m≠g z+g (u+1)+g u+(6*u+1)*v*(v+1)) →
  (∀ p q c x y : ℤ, |p|≤2 → |q|≤2 → |c|≤60 → 2*m≠g x+g y+g (c-p*x-q*y)) →
  (∀ p r z x : ℤ, |p|≤4 → |r|≤100 → 2*m≠g z+g x+g (p*x+r)) →
  (∀ z u d k v : ℤ, |d|≤30 → ((3*u-1=d*k^2 ∨ 3*u-1=d*k^3) → 2*m≠g z+2*g u+2*(3*u-1)*v^2) ∧ ((6*u+1=d*k^2 ∨ 6*u+1=d*k^3) → 2*m≠g z+g (u+1)+g u+(6*u+1)*v*(v+1))) →
  (∀ u c q a j r p y x T w : ℤ, 2*(3*u-1)=c*q^2*a^3 → q*w=c*T^6+j*T^4+r*T^2+p → 2*a*j+3*y=0 → 2*a^2*c*r+a^2*j^2+3*a*c*x-a*c-3*y^2=0 → 2*a^3*c^2*p+2*a^3*c*j*r-6*a*c*x*y+2*a*c*y+y^3=0 → 2*m≠2*g u+(2*a^3*c*j*p+a^3*c*r^2-3*a*c*x^2+2*a*c*x+3*x*y^2-y^2)*T^4+(2*a^3*c*p*r+3*x^2*y-2*x*y)*T^2+a^3*c*p^2+g x) →
  (∀ u c q a j r p y x T w : ℤ, 6*u+1=c*q^2*a^3 → q*(2*w+1)=2*c*T^6+j*T^4+r*T^2+p → a*j+3*y=0 → 4*a^2*c*r+a^2*j^2+12*a*c*x-4*a*c-12*y^2=0 → 4*a^3*c^2*p+2*a^3*c*j*r-24*a*c*x*y+8*a*c*y+4*y^3=0 → 8*m≠4*g (u+1)+4*g u-(6*u+1)+(2*a^3*c*j*p+a^3*c*r^2-12*a*c*x^2+8*a*c*x+12*x*y^2-4*y^2)*T^4+(2*a^3*c*p*r+12*x^2*y-8*x*y)*T^2+a^3*c*p^2+4*g x) →
  (∀ b f c d q a j r y x T w : ℤ, 6*f=c*q^2*a^3 → 2*(3*b-1)=d*q^2 → q*w=c*T^5+j*T^3+r*T → 2*a^3*j+3*a^2*y+d=0 → 2*a^3*c*r+a^3*j^2+3*a^2*c*x-a^2*c-3*a*y^2+2*d*j=0 → 2*a^3*c*j*r-6*a*c*x*y+2*a*c*y+2*c*d*r+d*j^2+y^3=0 → 2*m≠2*g (b+f*T^2)+(a^3*c*r^2-3*a*c*x^2+2*a*c*x+2*d*j*r+3*x*y^2-y^2)*T^4+(d*r^2+3*x^2*y-2*x*y)*T^2+g x) →
  (∀ b f c d q a j r y x T w : ℤ, 6*f=c*q^2*a^3 → 6*b+1=d*q^2 → q*(2*w+1)=2*c*T^5+j*T^3+r*T → a^3*j+3*a^2*y+d=0 → 4*a^3*c*r+a^3*j^2+12*a^2*c*x-4*a^2*c-12*a*y^2+4*d*j=0 → 2*a^3*c*j*r-24*a*c*x*y+8*a*c*y+4*c*d*r+d*j^2+4*y^3=0 → 8*m≠4*g (b+f*T^2+1)+4*g (b+f*T^2)-(6*(b+f*T^2)+1)+(a^3*c*r^2-12*a*c*x^2+8*a*c*x+2*d*j*r+12*x*y^2-4*y^2)*T^4+(d*r^2+12*x^2*y-8*x*y)*T^2+4*g x) →
  ∃ z u v : ℤ, 2*m=g z+2*g u+2*(3*u-1)*v^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 m hdom _hdiff _hsz _hsu _hcs _hlin _hsq _he4 _ho4
  by_cases hbase : 10000 < |m| ∧ |m| ≤ 16000 ∧ m≠-13490 ∧ m≠-12698 ∧ m≠-11189 ∧ m≠-10235 ∧ m≠-10223 ∧ m≠-10163 ∧ m≠11251 ∧ m≠15187
  · exact h1 m hbase.1 hbase.2.1 hbase.2.2.1 hbase.2.2.2.1 hbase.2.2.2.2.1 hbase.2.2.2.2.2.1 hbase.2.2.2.2.2.2.1 hbase.2.2.2.2.2.2.2.1 hbase.2.2.2.2.2.2.2.2.1 hbase.2.2.2.2.2.2.2.2.2
  · by_cases hszu : ∃ z u v : ℤ, (|z|≤100 ∨ |u|≤60) ∧
        (2*m=g z+2*g u+2*(3*u-1)*v^2 ∨ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1))
    · rcases hszu with ⟨z, u, v, hz | hu, h | h⟩
      · exact h2.1 z u v m hz h
      · exact h2.2.1 z u v m hz h
      · exact h2.2.2.1 z u v m hu h
      · exact h2.2.2.2.1 z u v m hu h
    · by_cases htern : ∃ p q c x y : ℤ, |p|≤2 ∧ |q|≤2 ∧ |c|≤60 ∧ 2*m=g x+g y+g (c-p*x-q*y)
      · rcases htern with ⟨p, q, c, x, y, hp, hq, hc, h⟩
        exact h2.2.2.2.2.1 p q c x y m hp hq hc h
      · by_cases haff : ∃ p r z x : ℤ, |p|≤4 ∧ |r|≤100 ∧ 2*m=g z+g x+g (p*x+r)
        · rcases haff with ⟨p, r, z, x, hp, hr, h⟩
          exact h2.2.2.2.2.2.1 p r z x m hp hr h
        · by_cases hpow : ∃ z u d k v : ℤ, |d|≤30 ∧
              (((3*u-1=d*k^2 ∨ 3*u-1=d*k^3) ∧ 2*m=g z+2*g u+2*(3*u-1)*v^2) ∨
               ((6*u+1=d*k^2 ∨ 6*u+1=d*k^3) ∧ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1)))
          · rcases hpow with ⟨z, u, d, k, v, hd, ⟨hu | hu, h⟩ | ⟨hu | hu, h⟩⟩
            · exact h2.2.2.2.2.2.2.1 z u d k v m hd hu h
            · exact h2.2.2.2.2.2.2.2.2.1 z u d k v m hd hu h
            · exact h2.2.2.2.2.2.2.2.1 z u d k v m hd hu h
            · exact h2.2.2.2.2.2.2.2.2.2 z u d k v m hd hu h
          · rcases Classical.em (∃ u c q a j r p y x T w : ℤ, 2*(3*u-1)=c*q^2*a^3 ∧ q*w=c*T^6+j*T^4+r*T^2+p ∧ 2*a*j+3*y=0 ∧ 2*a^2*c*r+a^2*j^2+3*a*c*x-a*c-3*y^2=0 ∧ 2*a^3*c^2*p+2*a^3*c*j*r-6*a*c*x*y+2*a*c*y+y^3=0 ∧ 2*m=2*g u+(2*a^3*c*j*p+a^3*c*r^2-3*a*c*x^2+2*a*c*x+3*x*y^2-y^2)*T^4+(2*a^3*c*p*r+3*x^2*y-2*x*y)*T^2+a^3*c*p^2+g x) with hp64e | hp64e
            · rcases hp64e with ⟨u, c, q, a, j, r, p, y, x, T, w, hu, hqw, e1, e2, e3, hm⟩
              exact h3.1 u c q a j r p y x T w m hu hqw e1 e2 e3 hm
            · rcases Classical.em (∃ u c q a j r p y x T w : ℤ, 6*u+1=c*q^2*a^3 ∧ q*(2*w+1)=2*c*T^6+j*T^4+r*T^2+p ∧ a*j+3*y=0 ∧ 4*a^2*c*r+a^2*j^2+12*a*c*x-4*a*c-12*y^2=0 ∧ 4*a^3*c^2*p+2*a^3*c*j*r-24*a*c*x*y+8*a*c*y+4*y^3=0 ∧ 8*m=4*g (u+1)+4*g u-(6*u+1)+(2*a^3*c*j*p+a^3*c*r^2-12*a*c*x^2+8*a*c*x+12*x*y^2-4*y^2)*T^4+(2*a^3*c*p*r+12*x^2*y-8*x*y)*T^2+a^3*c*p^2+4*g x) with hp64o | hp64o
              · rcases hp64o with ⟨u, c, q, a, j, r, p, y, x, T, w, hu, hqw, e1, e2, e3, hm⟩
                exact h3.2.1 u c q a j r p y x T w m hu hqw e1 e2 e3 hm
              · rcases Classical.em (∃ b f c d q a j r y x T w : ℤ, 6*f=c*q^2*a^3 ∧ 2*(3*b-1)=d*q^2 ∧ q*w=c*T^5+j*T^3+r*T ∧ 2*a^3*j+3*a^2*y+d=0 ∧ 2*a^3*c*r+a^3*j^2+3*a^2*c*x-a^2*c-3*a*y^2+2*d*j=0 ∧ 2*a^3*c*j*r-6*a*c*x*y+2*a*c*y+2*c*d*r+d*j^2+y^3=0 ∧ 2*m=2*g (b+f*T^2)+(a^3*c*r^2-3*a*c*x^2+2*a*c*x+2*d*j*r+3*x*y^2-y^2)*T^4+(d*r^2+3*x^2*y-2*x*y)*T^2+g x) with hp54e | hp54e
                · rcases hp54e with ⟨b, f, c, d, q, a, j, r, y, x, T, w, hf, hb, hqw, e1, e2, e3, hm⟩
                  exact h3.2.2.1 b f c d q a j r y x T w m hf hb hqw e1 e2 e3 hm
                · rcases Classical.em (∃ b f c d q a j r y x T w : ℤ, 6*f=c*q^2*a^3 ∧ 6*b+1=d*q^2 ∧ q*(2*w+1)=2*c*T^5+j*T^3+r*T ∧ a^3*j+3*a^2*y+d=0 ∧ 4*a^3*c*r+a^3*j^2+12*a^2*c*x-4*a^2*c-12*a*y^2+4*d*j=0 ∧ 2*a^3*c*j*r-24*a*c*x*y+8*a*c*y+4*c*d*r+d*j^2+4*y^3=0 ∧ 8*m=4*g (b+f*T^2+1)+4*g (b+f*T^2)-(6*(b+f*T^2)+1)+(a^3*c*r^2-12*a*c*x^2+8*a*c*x+2*d*j*r+12*x*y^2-4*y^2)*T^4+(d*r^2+12*x^2*y-8*x*y)*T^2+4*g x) with hp54o | hp54o
                  · rcases hp54o with ⟨b, f, c, d, q, a, j, r, y, x, T, w, hf, hb, hqw, e1, e2, e3, hm⟩
                    exact h3.2.2.2 b f c d q a j r y x T w m hf hb hqw e1 e2 e3 hm
                  · have hrem : m=-1058 ∨ m=-5090 ∨ m=3565 ∨ m=5320 ∨ m=-7013 ∨ m=-13490 ∨ m=-12698 ∨ m=-11189 ∨ m=-10235 ∨ m=-10223 ∨ m=-10163 ∨ m=11251 ∨ m=15187 ∨ 16000 < |m| := by
                      rcases hdom with hm1 | hm2 | hm3 | hm4 | hm5 | hgt
                      · exact Or.inl hm1
                      · exact Or.inr (Or.inl hm2)
                      · exact Or.inr (Or.inr (Or.inl hm3))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl hm4)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm5))))
                      · right; right; right; right; right
                        by_cases hn0 : m = -13490
                        · exact Or.inl hn0
                        · right
                          by_cases hn1 : m = -12698
                          · exact Or.inl hn1
                          · right
                            by_cases hn2 : m = -11189
                            · exact Or.inl hn2
                            · right
                              by_cases hn3 : m = -10235
                              · exact Or.inl hn3
                              · right
                                by_cases hn4 : m = -10223
                                · exact Or.inl hn4
                                · right
                                  by_cases hn5 : m = -10163
                                  · exact Or.inl hn5
                                  · right
                                    by_cases hn6 : m = 11251
                                    · exact Or.inl hn6
                                    · right
                                      by_cases hn7 : m = 15187
                                      · exact Or.inl hn7
                                      · right
                                        by_contra hle
                                        exact hbase ⟨hgt, not_lt.mp hle, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩
                    push_neg at hszu htern haff
                    exact h4 m hrem hszu htern haff
                      (fun z u d k v hd =>
                        ⟨fun hu h => hpow ⟨z, u, d, k, v, hd, Or.inl ⟨hu, h⟩⟩,
                         fun hu h => hpow ⟨z, u, d, k, v, hd, Or.inr ⟨hu, h⟩⟩⟩)
                      (fun u c q a j r p y x T w hu hqw e1 e2 e3 hm =>
                        hp64e ⟨u, c, q, a, j, r, p, y, x, T, w, hu, hqw, e1, e2, e3, hm⟩)
                      (fun u c q a j r p y x T w hu hqw e1 e2 e3 hm =>
                        hp64o ⟨u, c, q, a, j, r, p, y, x, T, w, hu, hqw, e1, e2, e3, hm⟩)
                      (fun b f c d q a j r y x T w hf hb hqw e1 e2 e3 hm =>
                        hp54e ⟨b, f, c, d, q, a, j, r, y, x, T, w, hf, hb, hqw, e1, e2, e3, hm⟩)
                      (fun b f c d q a j r y x T w hf hb hqw e1 e2 e3 hm =>
                        hp54o ⟨b, f, c, d, q, a, j, r, y, x, T, w, hf, hb, hqw, e1, e2, e3, hm⟩)

end OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1
