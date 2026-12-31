import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

-- Credit: @bigdegenenergy

/-!
Further reduction of mo-366273.R1.H2.R2.H3.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.

We split the remaining generic integers into four parts:
- H1: the extended finite base 40000 < |m| <= 50000 excluding 8 holdouts
  plus 14 newly cracked prior holdouts.
- H2: five expanded unified infinite families covering small |z|<=1600 or |u|<=1000 (even/odd),
  ternary linear relations (|p|,|q|<=32, |c|<=1000), bivariate cubic relations,
  binary quintic relations, and arbitrary-power (n >= 2) scaled coefficients (|d|<=500, even/odd).
- H3: two full asymmetric degree-12 polynomial-Pell master families: constant-u (0,6,4)
  even-sum and odd-sum (also covering degree-24 via T -> T^2).
- H4: the strictly smaller generic residual outside the extended base and all
  expanded and new infinite families.
-/

namespace OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

/-- Extended finite base covering 40000 < |m| <= 50000 plus newly cracked prior holdouts. -/
def H1 : Prop :=
  ∀ m : ℤ, (m ∈ ([-1058,-5090,-7013,-13490,-10223,16870,-27671,-27323,25003,28462,31192,-39705,-35759,35365] : List ℤ) ∨
    (40000 < |m| ∧ |m| ≤ 50000 ∧ m ∉ ([-49293,-47603,-46418,-43733,-42935,-42365,45880,47215] : List ℤ))) →
    ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2

/-- Unified small-parameter, ternary linear, bivariate cubic, binary quintic, and all-power-scaled families. -/
def H2 : Prop :=
  (∀ m z u v : ℤ, (|z|≤1600 ∨ |u|≤1000) →
    (2*m=g z+2*g u+2*(3*u-1)*v^2 ∨ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1)) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ m p q c x y : ℤ, |p|≤32 → |q|≤32 → |c|≤1000 → 2*m=g x+g y+g (c-p*x-q*y) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ m p30 p21 p12 p03 a b c d e f x y : ℤ,
    |p30|≤2 → |p21|≤2 → |p12|≤2 → |p03|≤2 → |a|≤8 → |b|≤8 → |c|≤8 → |d|≤40 → |e|≤40 → |f|≤1000 →
    2*m=g x+g y+g (p30*x^3+p21*x^2*y+p12*x*y^2+p03*y^3+a*x^2+b*x*y+c*y^2+d*x+e*y+f) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ m a5 a4 a3 a2 a1 a0 z x : ℤ,
    |a5|≤2 → |a4|≤4 → |a3|≤8 → |a2|≤20 → |a1|≤80 → |a0|≤1600 →
    2*m=g z+g x+g (a5*x^5+a4*x^4+a3*x^3+a2*x^2+a1*x+a0) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ m z u d k v : ℤ, ∀ n : ℕ, |d|≤500 → 2≤n →
    ((3*u-1=d*k^n ∧ 2*m=g z+2*g u+2*(3*u-1)*v^2) ∨
     (6*u+1=d*k^n ∧ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1))) →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2)

/-- Two full asymmetric degree-12 polynomial-Pell master families: constant-u (0,6,4) even/odd-sum. -/
def H3 : Prop :=
  (∀ u c q a j r l n p s t x T w m : ℤ, 2*(3*u-1)=c*q^2*a^3 → q*w=c*T^6+j*T^4+r*T^3+l*T^2+n*T+p → 2*a*j+3*s=0 → 2*a*r+3*t=0 → 2*a^2*c*l+a^2*j^2+3*a*c*x-a*c-3*s^2=0 → a^2*c*n+a^2*j*r-3*s*t=0 → 2*a^3*c^2*p+2*a^3*c*j*l+a^3*c*r^2-6*a*c*s*x+2*a*c*s-3*a*c*t^2+s^3=0 → 2*m=2*g u+(2*a^3*c*j*n+2*a^3*c*l*r-6*a*c*t*x+2*a*c*t+3*s^2*t)*T^5+(2*a^3*c*j*p+a^3*c*l^2+2*a^3*c*n*r-3*a*c*x^2+2*a*c*x+3*s^2*x-s^2+3*s*t^2)*T^4+(2*a^3*c*l*n+2*a^3*c*p*r+6*s*t*x-2*s*t+t^3)*T^3+(2*a^3*c*l*p+a^3*c*n^2+3*s*x^2-2*s*x+3*t^2*x-t^2)*T^2+(2*a^3*c*n*p+3*t*x^2-2*t*x)*T+a^3*c*p^2+g x →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ u c q a j r l n p s t x T w m : ℤ, 6*u+1=c*q^2*a^3 → q*(2*w+1)=2*c*T^6+j*T^4+r*T^3+l*T^2+n*T+p → a*j+3*s=0 → a*r+3*t=0 → 4*a^2*c*l+a^2*j^2+12*a*c*x-4*a*c-12*s^2=0 → 2*a^2*c*n+a^2*j*r-12*s*t=0 → 4*a^3*c^2*p+2*a^3*c*j*l+a^3*c*r^2-24*a*c*s*x+8*a*c*s-12*a*c*t^2+4*s^3=0 → 8*m=4*g (u+1)+4*g u-(6*u+1)+(2*a^3*c*j*n+2*a^3*c*l*r-24*a*c*t*x+8*a*c*t+12*s^2*t)*T^5+(2*a^3*c*j*p+a^3*c*l^2+2*a^3*c*n*r-12*a*c*x^2+8*a*c*x+12*s^2*x-4*s^2+12*s*t^2)*T^4+(2*a^3*c*l*n+2*a^3*c*p*r+24*s*t*x-8*s*t+4*t^3)*T^3+(2*a^3*c*l*p+a^3*c*n^2+12*s*x^2-8*s*x+12*t^2*x-4*t^2)*T^2+(2*a^3*c*n*p+12*t*x^2-8*t*x)*T+a^3*c*p^2+4*g x →
    ∃ z' u' v' : ℤ, 2*m=g z'+2*g u'+2*(3*u'-1)*v'^2)

/-- Remaining generic integers outside the extended base and all infinite families. -/
def H4 : Prop :=
  ∀ m : ℤ, (m ∈ ([3565,5320,15187,-22655,-19628,19981,20551,-28925,-28133,-37019,-36425,38410,-49293,-47603,-46418,-43733,-42935,-42365,45880,47215] : List ℤ) ∨ 50000 < |m|) →
  (∀ z u v : ℤ, (|z|≤1600 ∨ |u|≤1000) →
    2*m≠g z+2*g u+2*(3*u-1)*v^2 ∧ 2*m≠g z+g (u+1)+g u+(6*u+1)*v*(v+1)) →
  (∀ p q c x y : ℤ, |p|≤32 → |q|≤32 → |c|≤1000 → 2*m≠g x+g y+g (c-p*x-q*y)) →
  (∀ p30 p21 p12 p03 a b c d e f x y : ℤ,
    |p30|≤2 → |p21|≤2 → |p12|≤2 → |p03|≤2 → |a|≤8 → |b|≤8 → |c|≤8 → |d|≤40 → |e|≤40 → |f|≤1000 →
    2*m≠g x+g y+g (p30*x^3+p21*x^2*y+p12*x*y^2+p03*y^3+a*x^2+b*x*y+c*y^2+d*x+e*y+f)) →
  (∀ a5 a4 a3 a2 a1 a0 z x : ℤ,
    |a5|≤2 → |a4|≤4 → |a3|≤8 → |a2|≤20 → |a1|≤80 → |a0|≤1600 →
    2*m≠g z+g x+g (a5*x^5+a4*x^4+a3*x^3+a2*x^2+a1*x+a0)) →
  (∀ z u d k v : ℤ, ∀ n : ℕ, |d|≤500 → 2≤n →
    (3*u-1=d*k^n → 2*m≠g z+2*g u+2*(3*u-1)*v^2) ∧
    (6*u+1=d*k^n → 2*m≠g z+g (u+1)+g u+(6*u+1)*v*(v+1))) →
  (∀ u c q a j r l n p s t x T w : ℤ, 2*(3*u-1)=c*q^2*a^3 → q*w=c*T^6+j*T^4+r*T^3+l*T^2+n*T+p → 2*a*j+3*s=0 → 2*a*r+3*t=0 → 2*a^2*c*l+a^2*j^2+3*a*c*x-a*c-3*s^2=0 → a^2*c*n+a^2*j*r-3*s*t=0 → 2*a^3*c^2*p+2*a^3*c*j*l+a^3*c*r^2-6*a*c*s*x+2*a*c*s-3*a*c*t^2+s^3=0 → 2*m≠2*g u+(2*a^3*c*j*n+2*a^3*c*l*r-6*a*c*t*x+2*a*c*t+3*s^2*t)*T^5+(2*a^3*c*j*p+a^3*c*l^2+2*a^3*c*n*r-3*a*c*x^2+2*a*c*x+3*s^2*x-s^2+3*s*t^2)*T^4+(2*a^3*c*l*n+2*a^3*c*p*r+6*s*t*x-2*s*t+t^3)*T^3+(2*a^3*c*l*p+a^3*c*n^2+3*s*x^2-2*s*x+3*t^2*x-t^2)*T^2+(2*a^3*c*n*p+3*t*x^2-2*t*x)*T+a^3*c*p^2+g x) →
  ∃ z u v : ℤ, 2*m=g z+2*g u+2*(3*u-1)*v^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 m hdom _hszu _htern _hbiv _hquar _hpow _hp476e
  by_cases hbase : m ∈ ([-1058,-5090,-7013,-13490,-10223,16870,-27671,-27323,25003,28462,31192,-39705,-35759,35365] : List ℤ) ∨
      (40000 < |m| ∧ |m| ≤ 50000 ∧ m ∉ ([-49293,-47603,-46418,-43733,-42935,-42365,45880,47215] : List ℤ))
  · exact h1 m hbase
  · by_cases hszu : ∃ z u v : ℤ, (|z|≤1600 ∨ |u|≤1000) ∧
        (2*m=g z+2*g u+2*(3*u-1)*v^2 ∨ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1))
    · rcases hszu with ⟨z, u, v, hzu, h⟩
      exact h2.1 m z u v hzu h
    · by_cases htern : ∃ p q c x y : ℤ, |p|≤32 ∧ |q|≤32 ∧ |c|≤1000 ∧ 2*m=g x+g y+g (c-p*x-q*y)
      · rcases htern with ⟨p, q, c, x, y, hp, hq, hc, h⟩
        exact h2.2.1 m p q c x y hp hq hc h
      · by_cases hbiv : ∃ p30 p21 p12 p03 a b c d e f x y : ℤ,
            |p30|≤2 ∧ |p21|≤2 ∧ |p12|≤2 ∧ |p03|≤2 ∧ |a|≤8 ∧ |b|≤8 ∧ |c|≤8 ∧ |d|≤40 ∧ |e|≤40 ∧ |f|≤1000 ∧
            2*m=g x+g y+g (p30*x^3+p21*x^2*y+p12*x*y^2+p03*y^3+a*x^2+b*x*y+c*y^2+d*x+e*y+f)
        · rcases hbiv with ⟨p30, p21, p12, p03, a, b, c, d, e, f, x, y, h30, h21, h12, h03, ha, hb, hc, hd, he, hf, h⟩
          exact h2.2.2.1 m p30 p21 p12 p03 a b c d e f x y h30 h21 h12 h03 ha hb hc hd he hf h
        · by_cases hquin : ∃ a5 a4 a3 a2 a1 a0 z x : ℤ,
              |a5|≤2 ∧ |a4|≤4 ∧ |a3|≤8 ∧ |a2|≤20 ∧ |a1|≤80 ∧ |a0|≤1600 ∧
              2*m=g z+g x+g (a5*x^5+a4*x^4+a3*x^3+a2*x^2+a1*x+a0)
          · rcases hquin with ⟨a5, a4, a3, a2, a1, a0, z, x, h5, h4', h3', h2', h1', h0', h⟩
            exact h2.2.2.2.1 m a5 a4 a3 a2 a1 a0 z x h5 h4' h3' h2' h1' h0' h
          · by_cases hpow : ∃ (z u d k v : ℤ) (n : ℕ), |d|≤500 ∧ 2≤n ∧
                ((3*u-1=d*k^n ∧ 2*m=g z+2*g u+2*(3*u-1)*v^2) ∨
                 (6*u+1=d*k^n ∧ 2*m=g z+g (u+1)+g u+(6*u+1)*v*(v+1)))
            · rcases hpow with ⟨z, u, d, k, v, n, hd, hn, h⟩
              exact h2.2.2.2.2 m z u d k v n hd hn h
            · rcases Classical.em (∃ u c q a j r l n p s t x T w : ℤ, 2*(3*u-1)=c*q^2*a^3 ∧ q*w=c*T^6+j*T^4+r*T^3+l*T^2+n*T+p ∧ 2*a*j+3*s=0 ∧ 2*a*r+3*t=0 ∧ 2*a^2*c*l+a^2*j^2+3*a*c*x-a*c-3*s^2=0 ∧ a^2*c*n+a^2*j*r-3*s*t=0 ∧ 2*a^3*c^2*p+2*a^3*c*j*l+a^3*c*r^2-6*a*c*s*x+2*a*c*s-3*a*c*t^2+s^3=0 ∧ 2*m=2*g u+(2*a^3*c*j*n+2*a^3*c*l*r-6*a*c*t*x+2*a*c*t+3*s^2*t)*T^5+(2*a^3*c*j*p+a^3*c*l^2+2*a^3*c*n*r-3*a*c*x^2+2*a*c*x+3*s^2*x-s^2+3*s*t^2)*T^4+(2*a^3*c*l*n+2*a^3*c*p*r+6*s*t*x-2*s*t+t^3)*T^3+(2*a^3*c*l*p+a^3*c*n^2+3*s*x^2-2*s*x+3*t^2*x-t^2)*T^2+(2*a^3*c*n*p+3*t*x^2-2*t*x)*T+a^3*c*p^2+g x) with hp064e | hp064e
              · rcases hp064e with ⟨u, c, q, a, j, r, l, n, p, s, t, x, T, w, hu, hqw, e1, e2, e3, e4, e5, hm⟩
                exact h3.1 u c q a j r l n p s t x T w m hu hqw e1 e2 e3 e4 e5 hm
              · rcases Classical.em (∃ u c q a j r l n p s t x T w : ℤ, 6*u+1=c*q^2*a^3 ∧ q*(2*w+1)=2*c*T^6+j*T^4+r*T^3+l*T^2+n*T+p ∧ a*j+3*s=0 ∧ a*r+3*t=0 ∧ 4*a^2*c*l+a^2*j^2+12*a*c*x-4*a*c-12*s^2=0 ∧ 2*a^2*c*n+a^2*j*r-12*s*t=0 ∧ 4*a^3*c^2*p+2*a^3*c*j*l+a^3*c*r^2-24*a*c*s*x+8*a*c*s-12*a*c*t^2+4*s^3=0 ∧ 8*m=4*g (u+1)+4*g u-(6*u+1)+(2*a^3*c*j*n+2*a^3*c*l*r-24*a*c*t*x+8*a*c*t+12*s^2*t)*T^5+(2*a^3*c*j*p+a^3*c*l^2+2*a^3*c*n*r-12*a*c*x^2+8*a*c*x+12*s^2*x-4*s^2+12*s*t^2)*T^4+(2*a^3*c*l*n+2*a^3*c*p*r+24*s*t*x-8*s*t+4*t^3)*T^3+(2*a^3*c*l*p+a^3*c*n^2+12*s*x^2-8*s*x+12*t^2*x-4*t^2)*T^2+(2*a^3*c*n*p+12*t*x^2-8*t*x)*T+a^3*c*p^2+4*g x) with hp064o | hp064o
                · rcases hp064o with ⟨u, c, q, a, j, r, l, n, p, s, t, x, T, w, hu, hqw, e1, e2, e3, e4, e5, hm⟩
                  exact h3.2 u c q a j r l n p s t x T w m hu hqw e1 e2 e3 e4 e5 hm
                · have hrem : m ∈ ([3565,5320,15187,-22655,-19628,19981,20551,-28925,-28133,-37019,-36425,38410,-49293,-47603,-46418,-43733,-42935,-42365,45880,47215] : List ℤ) ∨ 50000 < |m| := by
                    rcases hdom with hmem | hgt
                    · left
                      have hnc : m ∉ ([-1058,-5090,-7013,-13490,-10223,16870,-27671,-27323,25003,28462,31192,-39705,-35759,35365] : List ℤ) := fun hc => hbase (Or.inl hc)
                      have hsub : ∀ x ∈ ([-1058,-5090,3565,5320,-7013,-13490,-10223,15187,-22655,-19628,16870,19981,20551,-28925,-28133,-27671,-27323,25003,28462,31192,-39705,-37019,-36425,-35759,35365,38410] : List ℤ),
                          x ∉ ([-1058,-5090,-7013,-13490,-10223,16870,-27671,-27323,25003,28462,31192,-39705,-35759,35365] : List ℤ) → x ∈ ([3565,5320,15187,-22655,-19628,19981,20551,-28925,-28133,-37019,-36425,38410,-49293,-47603,-46418,-43733,-42935,-42365,45880,47215] : List ℤ) := by decide
                      exact hsub m hmem hnc
                    · by_cases hmem : m ∈ ([-49293,-47603,-46418,-43733,-42935,-42365,45880,47215] : List ℤ)
                      · left
                        have hsub : ∀ x ∈ ([-49293,-47603,-46418,-43733,-42935,-42365,45880,47215] : List ℤ), x ∈ ([3565,5320,15187,-22655,-19628,19981,20551,-28925,-28133,-37019,-36425,38410,-49293,-47603,-46418,-43733,-42935,-42365,45880,47215] : List ℤ) := by decide
                        exact hsub m hmem
                      · right
                        by_contra hle
                        exact hbase (Or.inr ⟨hgt, not_lt.mp hle, hmem⟩)
                  push Not at hszu htern hbiv hquin
                  exact h4 m hrem hszu htern hbiv hquin
                    (fun z u d k v n hd hn =>
                      ⟨fun hu h => hpow ⟨z, u, d, k, v, n, hd, hn, Or.inl ⟨hu, h⟩⟩,
                       fun hu h => hpow ⟨z, u, d, k, v, n, hd, hn, Or.inr ⟨hu, h⟩⟩⟩)
                    (fun u c q a j r l n p s t x T w hu hqw e1 e2 e3 e4 e5 hm =>
                      hp064e ⟨u, c, q, a, j, r, l, n, p, s, t, x, T, w, hu, hqw, e1, e2, e3, e4, e5, hm⟩)

end OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
