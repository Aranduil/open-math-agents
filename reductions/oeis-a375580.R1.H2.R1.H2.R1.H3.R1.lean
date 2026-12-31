import OMAReductions.R_oeis_a375580_R1_H2_R1_H2_R1

-- Reduction oeis-a375580.R1.H2.R1.H2.R1.H3.R1 of step oeis-a375580.R1.H2.R1.H2.R1.H3
-- Credit: @Valdemar1703

/-!
# Further norm conditions for primes congruent to 11 modulo 24

Credit: @Valdemar1703 with OpenAI Codex (GPT-6.3 Astra).
The target is @dzako's discriminant 725 residual prime family. See
https://oeis.org/A375580 and Cai and Chen, Math. Comp. 82 (2013), 2333–2341.
We use @Mapika's binary form reduction and @follperson's Vieta argument and
discriminant -15 sectors. The imported parent supplies the actual partition count.

If p = A*u² + B*u*v + C*v² with u,v positive and A*B*C = d³,
the three summands have product (d*u*v)³. The ratio of the middle
summand to this cube root is B/d. We use 2/3 and 3/2 from previous
work, and test the ratios 8, 10, 1/2, 1/3, 1/5, and 2/5 here.
Definite forms lead to small positive norm equations. For indefinite
forms we group the unsuccessful reduced forms by explicit integral
changes of variables. H1 and H2 are the residual cases according to
the square class at 5. The general denominator parametrization was
given by @vavo in the A375580 root notes (2603510).
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc14c74b5222d23a6d004ed6adeed338d3219eb/reductions/oeis-a375580.R1.H1.R1.H2.R1.lean#L3-L443 (via LTS Wiki)
-- Reuse from @follperson, with the original credits. We generalize
-- the positive definite reduction and use the same result at several new parameters.

/-!
Felix Huber introduced OEIS A375580, and Charles R. Greathouse IV proposed
positivity above 176. @ceejcake formalized the sequence. @Mapika reduced the
problem to two prime classes using work of Zander, David E. Speyer and Will
Jagy. @goldjoshua81-dev split off the primes through 3000.

@follperson with OpenAI Codex formalized the discriminant -15 argument, the
sector certificates, and the general reflection argument. The descent extends
the symmetric case recorded by @xiaoyuzhao201-ops and uses the classical
Vieta method also present in Jagy's work. The positive definite form reduction
adapts the centering argument in @Mapika's CubeForms.reduced.

https://oeis.org/A375580
https://math.stackexchange.com/questions/158595
https://github.com/lefttosolve2/open-math-agents/pull/52557
https://github.com/lefttosolve2/open-math-agents/pull/136686
-/

namespace CubePartitionQR

/-- A prime in either remaining class splits in the discriminant -15 field
exactly when it is a nonsquare modulo 5. We use the forward construction here. -/
theorem minus_fifteen_root (p : ℕ) (hp : p.Prime) (hc : p%24=5 ∨ p%24=11)
    (h5 : ¬ IsSquare (p : ZMod 5)) : ∃ r : ℤ, (p:ℤ) ∣ r^2+15 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hn : p ≠ 2 := by omega
  have hp3 : (p : ZMod 3) = 2 :=
    (ZMod.natCast_eq_natCast_iff p 2 3).mpr (show p % 3 = 2 % 3 by omega)
  have h3 : legendreSym 3 p = -1 := by
    apply (legendreSym.eq_neg_one_iff' 3).mpr
    rw [hp3]
    decide
  have hneg : legendreSym p (-3) = -1 := by
    rw [legendreSym.at_neg hn]
    rcases hc with hc | hc
    · have hm : p%4=1 := by omega
      have hr := legendreSym.quadratic_reciprocity_one_mod_four (p:=p) (q:=3) hm (by decide)
      change legendreSym 3 p = legendreSym p 3 at hr
      rw [ZMod.χ₄_nat_one_mod_four hm, one_mul, ← hr, h3]
    · have hm : p%4=3 := by omega
      have hr := legendreSym.quadratic_reciprocity_three_mod_four (p:=3) (q:=p) (by decide) hm
      change legendreSym p 3 = -legendreSym 3 p at hr
      rw [ZMod.χ₄_nat_three_mod_four hm, hr, h3]
      decide
  have hf : legendreSym p 5 = -1 :=
    (legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (q:=p) (by decide) hn).trans
      ((legendreSym.eq_neg_one_iff' 5).mpr h5)
  have hh : legendreSym p (-15) = 1 := by
    rw [show (-15:ℤ)=(-3)*5 by decide, legendreSym.mul, hneg, hf]
    decide
  have sq : IsSquare (-15 : ZMod p) := by
    by_contra h
    have hbad : legendreSym p (-15) = -1 := (legendreSym.eq_neg_one_iff p).mpr (by simpa using h)
    omega
  obtain ⟨r,hr⟩ := sq
  refine ⟨r.val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  linear_combination -hr
end CubePartitionQR

/-! Elementary positive definite reduction. The shear/centering/minimal-leading-
coefficient method follows the credited CubeForms reduction in A375580.R1.
The positive definite argument here also gives the small-class bounds for -2,
-31, -107, -246 and -499. -/
namespace Minus15Clean

lemma shear {p a z c : ℤ} {D : ℤ} (h : (a*c=z^2+D ∧ ∃ x y : ℤ, p=a*x^2+2*z*x*y+c*y^2)) (t : ℤ) :
    (a*(c+2*z*t+a*t^2)=(z+a*t)^2+D ∧ ∃ x y : ℤ, p=a*x^2+2*(z+a*t)*x*y+(c+2*z*t+a*t^2)*y^2) := by
  obtain ⟨hd,x,y,hr⟩ := h
  constructor
  · linear_combination hd
  · refine ⟨x-t*y,y,?_⟩
    linear_combination hr

lemma center (a z : ℤ) (ha : 0<a) : ∃ t : ℤ, 2*|z+a*t|≤a := by
  have hz := Int.emod_add_mul_ediv z a
  have h₀ := Int.emod_nonneg z (ne_of_gt ha)
  have h₁ := Int.emod_lt_of_pos z ha
  by_cases he : 2*(z%a) ≤ a
  · refine ⟨-(z/a), ?_⟩
    rw [show z+a*-(z/a)=z%a by linarith, abs_of_nonneg h₀]
    exact he
  · refine ⟨-(z/a)-1, ?_⟩
    rw [show z+a*(-(z/a)-1)=z%a-a by linarith, abs_of_nonpos (by omega)]
    omega

lemma reducePositive (D : ℤ) (B : ℕ) (hD : 0 < D) (hB : 4*D < 3*((B:ℤ)+1)^2) (p : ℕ) (hp : 0<p) (hroot : ∃r:ℤ,(p:ℤ)∣r^2+D) :
    ∃ a : ℕ, ∃ z c : ℤ, 0<a ∧ a≤B ∧ 2*|z|≤a ∧ (a:ℤ)≤c ∧ ((a:ℤ)*c=z^2+D ∧ ∃ x y : ℤ, (p:ℤ)=(a:ℤ)*x^2+2*z*x*y+c*y^2) := by
  classical
  let Active (a : ℕ) : Prop := 0<a ∧ ∃ z c : ℤ, ((a:ℤ)*c=z^2+D ∧ ∃ x y : ℤ, (p:ℤ)=(a:ℤ)*x^2+2*z*x*y+c*y^2)
  have ex : ∃ a, Active a := by
    obtain ⟨r,c,hc⟩ := hroot
    exact ⟨p,hp,r,c,hc.symm,1,0,by ring⟩
  let a := Nat.find ex
  obtain ⟨ha,z,c,hr⟩ := (Nat.find_spec ex : Active a)
  have ha' : (0:ℤ)<a := by exact_mod_cast ha
  obtain ⟨t,ht⟩ := center a z ha'
  let b := z+(a:ℤ)*t
  let e := c+2*z*t+(a:ℤ)*t^2
  have hs : ((a:ℤ)*e=b^2+D ∧ ∃ x y : ℤ, (p:ℤ)=(a:ℤ)*x^2+2*b*x*y+e*y^2) := shear hr t
  have he : 0<e := by
    have hh : (0:ℤ)<a*e := by nlinarith [sq_nonneg b,hs.1]
    exact (mul_pos_iff_of_pos_left ha').mp hh
  have hmin : (a:ℤ)≤e := by
    have hh : Active e.toNat := by
      refine ⟨by omega,b,a,?_⟩
      rw [Int.toNat_of_nonneg he.le]
      obtain ⟨hd,x,y,hr⟩ := hs
      exact ⟨by nlinarith, y,x,by linear_combination hr⟩
    have hnat := Nat.find_min' ex hh
    omega
  have hab : a≤B := by
    have hb : 2*|b|≤(a:ℤ) := ht
    have hprod := mul_nonneg (show 0≤(a:ℤ)-2*|b| by omega)
      (show 0≤(a:ℤ)+2*|b| by positivity)
    have hmul := mul_nonneg ha'.le (sub_nonneg.mpr hmin)
    have hsquare : |b|^2=b^2 := sq_abs b
    have bound : (a:ℤ)≤B := by
      by_contra! h
      have hh := sub_nonneg.mpr (show (B:ℤ)+1 ≤ a by omega)
      nlinarith [hs.1,mul_nonneg hh (show 0 ≤ (a:ℤ)+B+1 by positivity)]
    exact_mod_cast bound
  exact ⟨a,b,e,ha,hab,ht,hmin,hs⟩

lemma reduced_cases (a : ℕ) (z c : ℤ) (ha : 0<a) (hb:a≤4)
    (hz:2*|z|≤a) (hd:(a:ℤ)*c=z^2+15) :
    (a=1 ∧ z=0 ∧ c=15) ∨ (a=2 ∧ z= -1 ∧ c=8) ∨
    (a=2 ∧ z=1 ∧ c=8) ∨ (a=3 ∧ z=0 ∧ c=5) ∨
    (a=4 ∧ z= -1 ∧ c=4) ∨ (a=4 ∧ z=1 ∧ c=4) := by
  obtain ⟨hzlo,hzhi⟩ := abs_le.mp (show |z|≤2 by omega)
  interval_cases a <;> interval_cases z <;> norm_num at * <;> omega

lemma normalize {p x y : ℤ} (hp:0<p) (he:p=2*x^2+x*y+2*y^2) :
    ∃ u v : ℤ, p=2*u^2+u*v+2*v^2 ∧ 0<u ∧ |v|≤u := by
  have step (a b : ℤ) (hr:p=2*a^2+a*b+2*b^2) (h:|b|≤|a|) :
      ∃ u v : ℤ, p=2*u^2+u*v+2*v^2 ∧ 0<u ∧ |v|≤u := by
    have ha:a≠0 := by
      intro ha
      have hb:b=0 := by simpa [ha] using h
      simp [ha,hb] at hr
      omega
    by_cases ha':0<a
    · exact ⟨a,b,hr,ha',by simpa [abs_of_pos ha'] using h⟩
    · have han:a<0 := by omega
      refine ⟨-a,-b,?_,by omega,?_⟩
      · linear_combination hr
      · simpa [abs_neg,abs_of_neg han] using h
  rcases le_total |y| |x| with h|h
  · exact step x y he h
  · exact step y x (by linear_combination he) h

theorem represent_of_root (p : ℕ) (hp:p.Prime) (hmod:p%3=2) (hne:p≠2)
    (hroot:∃r:ℤ,(p:ℤ)∣r^2+15) :
    ∃ x y : ℤ, (p:ℤ)=2*x^2+x*y+2*y^2 ∧ 0<x ∧ |y|≤x := by
  have hodd : p%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two hne)
  have even_bad (t : ℤ) (ht:(p:ℤ)=2*t) : False := by
    have hd : 2 ∣ p := Int.natCast_dvd_natCast.mp ⟨t,ht⟩
    have hm := Nat.mod_eq_zero_of_dvd hd
    omega
  obtain ⟨a,z,c,ha,hb,hz,hc,hd,x,y,hr⟩ := reducePositive 15 4 (by decide) (by decide) p hp.pos hroot
  have cases := reduced_cases a z c ha hb hz hd
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have hm:(p:ZMod 3)=2 := (ZMod.natCast_eq_natCast_iff p 2 3).mpr (show p%3=2%3 by omega)
    have hh:=congrArg (Int.castRingHom (ZMod 3)) hr
    norm_num at hh
    have h15 : (15:ZMod 3)=0 := by decide
    rw [hm,h15] at hh
    simp only [zero_mul,add_zero] at hh
    have impossible : ∀ t : ZMod 3, t^2≠2 := by decide
    exact (impossible _ hh.symm).elim
  · exfalso
    apply even_bad (x^2-x*y+4*y^2)
    norm_num at hr
    linear_combination hr
  · exfalso
    apply even_bad (x^2+x*y+4*y^2)
    norm_num at hr
    linear_combination hr
  · apply normalize (show (0:ℤ)<p by exact_mod_cast hp.pos)
      (x:=x+y) (y:=y-x)
    norm_num at hr
    linear_combination hr
  · exfalso
    apply even_bad (2*x^2-x*y+2*y^2)
    norm_num at hr
    linear_combination hr
  · exfalso
    apply even_bad (2*x^2+x*y+2*y^2)
    norm_num at hr
    linear_combination hr

end Minus15Clean

/-! Integral Vieta positivity with arbitrary positive coefficients.
@xiaoyuzhao201-ops recorded the special A=C=1 argument. Jagy's earlier
positive-parameter descents motivated the extension. This proof treats
arbitrary positive A,B,C with A|B and C|B by a minimum mixed-sign pair. -/
namespace VietaPositive

lemma mixed_positive (A B C p : ℤ) (hA : 0<A) (_hB : 0<B) (hC : 0<C)
    (hAB : A∣B) (hCB : C∣B) (hp : 0<p)
    (noA : ∀ t : ℤ, p≠A*t^2) (noC : ∀ t : ℤ, p≠C*t^2)
    (hrep : ∃ X Y : ℤ, 0<X ∧ 0<Y ∧ p=A*X^2-B*X*Y+C*Y^2) :
    ∃ u v : ℤ, 0<u ∧ 0<v ∧ p=A*u^2+B*u*v+C*v^2 := by
  classical
  have ex : ∃ N : ℕ, ∃ X Y : ℤ, 0<X ∧ 0<Y ∧
      p=A*X^2-B*X*Y+C*Y^2 ∧ X.toNat+Y.toNat=N := by
    obtain ⟨X,Y,hX,hY,he⟩ := hrep
    exact ⟨_,X,Y,hX,hY,he,rfl⟩
  obtain ⟨X,Y,hX,hY,he,hsize⟩ := Nat.find_spec ex
  have minimal (U V : ℤ) (hU : 0<U) (hV : 0<V)
      (huv : p=A*U^2-B*U*V+C*V^2) : Nat.find ex ≤ U.toNat+V.toNat :=
    Nat.find_min' ex ⟨U,V,hU,hV,huv,rfl⟩
  by_cases h1 : B*Y < 2*A*X
  · obtain ⟨k,hk⟩ := hAB
    let U := k*Y-X
    have hu : p=A*U^2-B*U*Y+C*Y^2 := by
      calc
        p=A*X^2-B*X*Y+C*Y^2 := he
        _=A*U^2-B*U*Y+C*Y^2 := by dsimp only [U]; rw [hk]; ring
    have hlt : U<X := by
      have hh : A*U<A*X := by dsimp only [U]; rw [hk] at h1; nlinarith
      exact (mul_lt_mul_iff_right₀ hA).mp (by simpa [mul_comm] using hh)
    have hn : U≠0 := by
      intro hz
      exact noC Y (by simpa [hz] using hu)
    by_cases hU : 0<U
    · have hm := minimal U Y hU hY hu
      exfalso
      omega
    · refine ⟨-U,Y,by omega,hY,?_⟩
      convert hu using 1
      ring
  · have h2 : B*X < 2*C*Y := by
      by_contra hh
      have ha : 2*A*X≤B*Y := by omega
      have hc : 2*C*Y≤B*X := by omega
      have hx := mul_le_mul_of_nonneg_right ha hX.le
      have hy := mul_le_mul_of_nonneg_right hc hY.le
      nlinarith
    obtain ⟨k,hk⟩ := hCB
    let V := k*X-Y
    have hv : p=A*X^2-B*X*V+C*V^2 := by
      calc
        p=A*X^2-B*X*Y+C*Y^2 := he
        _=A*X^2-B*X*V+C*V^2 := by dsimp only [V]; rw [hk]; ring
    have hlt : V<Y := by
      have hh : C*V<C*Y := by dsimp only [V]; rw [hk] at h2; nlinarith
      exact (mul_lt_mul_iff_right₀ hC).mp (by simpa [mul_comm] using hh)
    have hn : V≠0 := by
      intro hz
      exact noA X (by simpa [hz] using hv)
    by_cases hV : 0<V
    · have hm := minimal X V hX hV hv
      exfalso
      omega
    · refine ⟨X,-V,hX,by omega,?_⟩
      convert hv using 1
      ring

/-- Every signed representation away from the two axes has a positive one. -/
theorem positive_representation (A B C p : ℤ) (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hAB : A∣B) (hCB : C∣B) (hp : 0<p)
    (noA : ∀ t : ℤ, p≠A*t^2) (noC : ∀ t : ℤ, p≠C*t^2)
    (hrep : ∃ x y : ℤ, p=A*x^2+B*x*y+C*y^2) :
    ∃ u v : ℤ, 0<u ∧ 0<v ∧ p=A*u^2+B*u*v+C*v^2 := by
  obtain ⟨x,y,he⟩ := hrep
  have hx : x≠0 := by intro h; exact noC y (by simpa [h] using he)
  have hy : y≠0 := by intro h; exact noA x (by simpa [h] using he)
  by_cases hxp : 0<x
  · by_cases hyp : 0<y
    · exact ⟨x,y,hxp,hyp,he⟩
    · apply mixed_positive A B C p hA hB hC hAB hCB hp noA noC
      refine ⟨x,-y,hxp,by omega,?_⟩
      convert he using 1
      ring
  · by_cases hyp : 0<y
    · apply mixed_positive A B C p hA hB hC hAB hCB hp noA noC
      refine ⟨-x,y,by omega,hyp,?_⟩
      convert he using 1
      ring
    · refine ⟨-x,-y,by omega,by omega,?_⟩
      convert he using 1
      ring
end VietaPositive

namespace VietaPositive
open OMA.S_oeis_a375580

/-- Positive integer coefficients with cube product yield an actual cube partition. -/
theorem cube_partition (A B C p d : ℕ) (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hAB : A∣B) (hCB : C∣B) (hp : 0<p) (hprod : A*B*C=d^3)
    (noA : ∀ t : ℤ, (p:ℤ)≠(A:ℤ)*t^2)
    (noC : ∀ t : ℤ, (p:ℤ)≠(C:ℤ)*t^2)
    (hrep : ∃ x y : ℤ, (p:ℤ)=(A:ℤ)*x^2+(B:ℤ)*x*y+(C:ℤ)*y^2) :
    0<a p := by
  obtain ⟨u,v,hu,hv,he⟩ := positive_representation (A:ℤ) (B:ℤ) (C:ℤ) (p:ℤ)
    (by exact_mod_cast hA) (by exact_mod_cast hB) (by exact_mod_cast hC)
    (by exact_mod_cast hAB) (by exact_mod_cast hCB) (by exact_mod_cast hp) noA noC hrep
  have hu' : (u.toNat:ℤ)=u := Int.toNat_of_nonneg hu.le
  have hv' : (v.toNat:ℤ)=v := Int.toNat_of_nonneg hv.le
  have huN : 0<u.toNat := by omega
  have hvN : 0<v.toNat := by omega
  have heN : p=A*u.toNat^2+B*u.toNat*v.toNat+C*v.toNat^2 := by
    rw [←hu',←hv'] at he
    exact_mod_cast he
  apply CubeParts.of_parts (x:=A*u.toNat^2) (y:=B*u.toNat*v.toNat)
    (z:=C*v.toNat^2) (k:=d*u.toNat*v.toNat)
  · positivity
  · positivity
  · positivity
  · exact heN.symm
  · calc
      (A*u.toNat^2)*(B*u.toNat*v.toNat)*(C*v.toNat^2) =
          (A*B*C)*(u.toNat*v.toNat)^3 := by ring
      _ = (d*u.toNat*v.toNat)^3 := by rw [hprod]; ring
end VietaPositive

namespace CubeSectors
open OMA.S_oeis_a375580

/-- Positive parameters in any cube-product coefficient form give cube partitions. -/
lemma positive_form (A B C p d : ℕ) (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hprod : A*B*C=d^3) (u v : ℤ) (hu : 0<u) (hv : 0<v)
    (he : (p:ℤ)=(A:ℤ)*u^2+(B:ℤ)*u*v+(C:ℤ)*v^2) : 0<a p := by
  have hu' : (u.toNat:ℤ)=u := Int.toNat_of_nonneg hu.le
  have hv' : (v.toNat:ℤ)=v := Int.toNat_of_nonneg hv.le
  have huN : 0<u.toNat := by omega
  have hvN : 0<v.toNat := by omega
  have heN : p=A*u.toNat^2+B*u.toNat*v.toNat+C*v.toNat^2 := by
    rw [←hu',←hv'] at he
    exact_mod_cast he
  apply CubeParts.of_parts (x:=A*u.toNat^2) (y:=B*u.toNat*v.toNat)
    (z:=C*v.toNat^2) (k:=d*u.toNat*v.toNat)
  · positivity
  · positivity
  · positivity
  · exact heN.symm
  · calc
      (A*u.toNat^2)*(B*u.toNat*v.toNat)*(C*v.toNat^2) =
          (A*B*C)*(u.toNat*v.toNat)^3 := by ring
      _ = (d*u.toNat*v.toNat)^3 := by rw [hprod]; ring

/-- Q(u+2v,v)=2u²+9uv+12v². -/
theorem positive_sector (p : ℕ) (x y : ℤ) (hy : 0<y) (hx : 2*y<x)
    (he : (p:ℤ)=2*x^2+x*y+2*y^2) : 0<a p := by
  apply positive_form 2 9 12 p 6 (by decide) (by decide) (by decide) (by decide)
    (x-2*y) y (by omega) hy
  calc
    (p:ℤ)=2*x^2+x*y+2*y^2 := he
    _=2*(x-2*y)^2+9*(x-2*y)*y+12*y^2 := by ring

/-- Q(u+2v,−u−v)=3u²+9uv+8v². -/
theorem negative_sector (p : ℕ) (x y : ℤ) (hl : -y<x) (hr : x< -2*y)
    (he : (p:ℤ)=2*x^2+x*y+2*y^2) : 0<a p := by
  apply positive_form 3 9 8 p 6 (by decide) (by decide) (by decide) (by decide)
    (-x-2*y) (x+y) (by omega) (by omega)
  calc
    (p:ℤ)=2*x^2+x*y+2*y^2 := he
    _=3*(-x-2*y)^2+9*(-x-2*y)*(x+y)+8*(x+y)^2 := by ring

lemma prime_not_coefficient_square (p c : ℕ) (hp : p.Prime)
    (hc : 1<c) (hcp : c<p) (t : ℤ) : (p:ℤ)≠(c:ℤ)*t^2 := by
  intro he
  have hd : (c:ℤ)∣(p:ℤ) := ⟨t^2,he⟩
  have hdN : c∣p := by exact_mod_cast hd
  rcases (Nat.dvd_prime hp).mp hdN with h | h <;> omega

/-- The axes and all sector boundary rays force a small proper divisor of p. -/
theorem boundaries_excluded (p : ℕ) (hp : p.Prime) (hlarge : 3000<p) (x y : ℤ)
    (he : (p:ℤ)=2*x^2+x*y+2*y^2) :
    y≠0 ∧ x≠y ∧ x≠ -y ∧ x≠2*y ∧ x≠ -2*y := by
  have hn (c : ℕ) (hc : 1<c) (hb : c≤12) (t : ℤ) : (p:ℤ)≠(c:ℤ)*t^2 :=
    prime_not_coefficient_square p c hp hc (by omega) t
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h; apply hn 2 (by decide) (by decide) x; rw [h] at he; norm_num only [Nat.cast_ofNat]; nlinarith
  · intro h; apply hn 5 (by decide) (by decide) y; rw [h] at he; norm_num only [Nat.cast_ofNat]; nlinarith
  · intro h; apply hn 3 (by decide) (by decide) y; rw [h] at he; norm_num only [Nat.cast_ofNat]; nlinarith
  · intro h; apply hn 12 (by decide) (by decide) y; rw [h] at he; norm_num only [Nat.cast_ofNat]; nlinarith
  · intro h; apply hn 8 (by decide) (by decide) y; rw [h] at he; norm_num only [Nat.cast_ofNat]; nlinarith

/-- Outside the two stated surviving sectors, every reduced representation suffices. -/
theorem outside_sectors (p : ℕ) (hp : p.Prime) (hlarge : 3000<p) (x y : ℤ)
    (hx : 0<x) (hred : |y|≤x) (he : (p:ℤ)=2*x^2+x*y+2*y^2)
    (hout : ¬((0<y ∧ x<2*y) ∨ (y<0 ∧ x> -2*y))) : 0<a p := by
  obtain ⟨hy0,hxy,hxny,hx2y,hxn2y⟩ := boundaries_excluded p hp hlarge x y he
  have hr := abs_le.mp hred
  by_cases hy : 0<y
  · apply positive_sector p x y hy (by omega) he
  · apply negative_sector p x y (by omega) (by omega) he

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc14c74b5222d23a6d004ed6adeed338d3219eb/reductions/oeis-a375580.R1.H1.R1.H2.R1.lean#L404-L410 (via LTS Wiki)
/-- Equivalent disjunctive form convenient for a registered reduction. -/
theorem partition_or_sector (p : ℕ) (hp : p.Prime) (hlarge : 3000<p) (x y : ℤ)
    (hx : 0<x) (hred : |y|≤x) (he : (p:ℤ)=2*x^2+x*y+2*y^2) :
    0<a p ∨ (0<y ∧ x<2*y) ∨ (y<0 ∧ x> -2*y) := by
  by_cases h : (0<y ∧ x<2*y) ∨ (y<0 ∧ x> -2*y)
  · exact Or.inr h
  · exact Or.inl (outside_sectors p hp hlarge x y hx hred he h)
end CubeSectors

open OMA.S_oeis_a375580

namespace CubePrimeForms

lemma excludes_axis {p A : ℕ} (hp : p.Prime) (hA : A < p) (t : ℤ) :
    (p:ℤ) ≠ (A:ℤ)*t^2 := by
  intro e
  have hd : (A:ℤ) ∣ (p:ℤ) := ⟨t^2,e⟩
  have had : A ∣ p := by exact_mod_cast hd
  rcases (Nat.dvd_prime hp).mp had with ha | ha
  · subst A
    have pi : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    exact pi.not_isSquare ⟨t,by simpa [pow_two] using e⟩
  · omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc14c74b5222d23a6d004ed6adeed338d3219eb/reductions/oeis-a375580.R1.H1.R1.H2.R1.lean#L428-L433 (via LTS Wiki)
theorem signed_form_suffices (p A B C d : ℕ) (hp : p.Prime)
    (hA : 0<A) (hAp : A<p) (hB : 0<B) (hC : 0<C) (hCp : C<p)
    (hab : A ∣ B) (hcb : C ∣ B) (hprod : A*B*C = d^3)
    (x y : ℤ) (h : (p:ℤ) = (A:ℤ)*x^2+(B:ℤ)*x*y+(C:ℤ)*y^2) : 0 < a p :=
  VietaPositive.cube_partition A B C p d hA hB hC hab hcb hp.pos hprod
    (excludes_axis hp hAp) (excludes_axis hp hCp) ⟨x,y,h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc14c74b5222d23a6d004ed6adeed338d3219eb/reductions/oeis-a375580.R1.H1.R1.H2.R1.lean#L435-L441 (via LTS Wiki)
/-- Both unresolved prime classes admit the same normalized discriminant -15
representation whenever their residue modulo five is a nonsquare. -/
theorem normalized_fifteen (p : ℕ) (hp : p.Prime) (hc : p%24=5 ∨ p%24=11)
    (h5 : ¬ IsSquare (p:ZMod 5)) :
    ∃ x y : ℤ, (p:ℤ)=2*x^2+x*y+2*y^2 ∧ 0<x ∧ |y|≤x :=
  Minus15Clean.represent_of_root p hp (by omega) (by omega)
    (CubePartitionQR.minus_fifteen_root p hp hc h5)

end CubePrimeForms

-- End of the material adapted from @follperson.

namespace CubePrimeTail

open OMA.S_oeis_a375580

-- Character computations adapted from @Mapika's root318 and root605.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc14c74b5222d23a6d004ed6adeed338d3219eb/reductions/oeis-a375580.R1.lean#L680-L713 (via LTS Wiki)
lemma rootOfSymbol {p : ℕ} [Fact p.Prime] (D : ℤ)
    (hs : legendreSym p D = 1) : ∃ r : ℤ, (p:ℤ) ∣ r^2 - D := by
  have sq : IsSquare (D : ZMod p) := by
    by_contra hn
    have hm : legendreSym p D = -1 := (legendreSym.eq_neg_one_iff p).mpr hn
    omega
  obtain ⟨r, hr⟩ := sq
  refine ⟨r.val, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  linear_combination -hr

lemma symbolTwo {p : ℕ} [Fact p.Prime] (hc : p % 24 = 11) :
    legendreSym p 2 = -1 := by
  apply (legendreSym.eq_neg_one_iff' p).mpr
  change ¬ IsSquare (2 : ZMod p)
  rw [ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)]
  omega

lemma switchSign {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p.Prime)
    (hc : p % 24 = 11) (hq : q % 4 = 3) (hl : q < p)
    (hs : IsSquare (p : ZMod q)) : legendreSym p q = -1 := by
  have hn : (p : ZMod q) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff p q).mp hz
    rcases (Nat.dvd_prime hp).mp hd with hh|hh <;> omega
  have h := legendreSym.quadratic_reciprocity_three_mod_four (p:=q) (q:=p) hq (by omega)
  change legendreSym p q = -legendreSym q p at h
  rw [h, (legendreSym.eq_one_iff' q hn).mpr hs]

lemma root254 {p : ℕ} (hp : p.Prime) (hb : 3000 < p) (hc : p % 24 = 11)
    (hs : IsSquare (p : ZMod 127)) : ∃ r : ℤ, (p:ℤ) ∣ r^2 - 254 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 127) := ⟨by decide⟩
  have hq : legendreSym p 127 = -1 := by
    simpa using switchSign (q:=127) hp hc (by decide) (by omega) hs
  apply rootOfSymbol
  rw [show (254:ℤ)=2*127 by decide, legendreSym.mul, symbolTwo hc, hq]
  decide

lemma rootNeg31 {p : ℕ} (hp : p.Prime) (hb : 3000 < p) (hc : p % 24 = 11)
    (hs : IsSquare (p : ZMod 31)) : ∃ r : ℤ, (p:ℤ) ∣ r^2 + 31 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hq : legendreSym p 31 = -1 := by
    simpa using switchSign (q:=31) hp hc (by decide) (by omega) hs
  suffices hh : ∃ r : ℤ, (p:ℤ) ∣ r^2 - (-31) by simpa using hh
  apply rootOfSymbol
  rw [legendreSym.at_neg (by omega : p ≠ 2), ZMod.χ₄_nat_three_mod_four (by omega : p%4=3), hq]
  decide

lemma rootNeg2 {p : ℕ} (hp : p.Prime) (hc : p % 24 = 11)
    : ∃ r : ℤ, (p:ℤ) ∣ r^2 + 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  suffices hh : ∃ r : ℤ, (p:ℤ) ∣ r^2 - (-2) by simpa using hh
  apply rootOfSymbol
  rw [legendreSym.at_neg (by omega : p ≠ 2), ZMod.χ₄_nat_three_mod_four (by omega : p%4=3), symbolTwo hc]
  decide

lemma root2490 {p : ℕ} (hp : p.Prime) (hc : p % 24 = 11)
    (h5 : ¬ IsSquare (p : ZMod 5)) (h83 : ¬ IsSquare (p : ZMod 83)) :
    ∃ r : ℤ, (p:ℤ) ∣ r^2 - 2490 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 83) := ⟨by decide⟩
  have hp3 : (p : ZMod 3) = 2 := by
    exact (ZMod.natCast_eq_natCast_iff p 2 3).mpr (show p%3=2%3 by omega)
  have h3 : legendreSym 3 p = -1 := by
    apply (legendreSym.eq_neg_one_iff' 3).mpr
    rw [hp3]
    decide
  have ht : legendreSym p 3 = 1 := by
    have hr := legendreSym.quadratic_reciprocity_three_mod_four (p:=3) (q:=p) (by decide) (by omega)
    simpa [h3] using hr
  have hf : legendreSym p 5 = -1 :=
    (legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (q:=p) (by decide) (by omega)).trans
      ((legendreSym.eq_neg_one_iff' 5).mpr h5)
  have hg : legendreSym p 83 = 1 := by
    have hr := legendreSym.quadratic_reciprocity_three_mod_four (p:=83) (q:=p) (by decide) (by omega)
    have he := (legendreSym.eq_neg_one_iff' 83).mpr h83
    simpa [he] using hr
  apply rootOfSymbol
  rw [show (2490:ℤ) = 2*3*5*83 by decide, legendreSym.mul, legendreSym.mul, legendreSym.mul,
    symbolTwo hc, ht, hf, hg]
  decide

/-- Positive coordinates in the principal form for discriminant -8. -/
lemma rootPair {p : ℕ} (hp : p.Prime) (hb : 3000 < p) (hc : p % 24 = 11) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ (p:ℤ) = x^2 + 2*y^2 := by
  obtain ⟨a,z,c,ha,hb',hz,_,hd,x,y,hv⟩ :=
    Minus15Clean.reducePositive 2 1 (by decide) (by decide) p hp.pos (rootNeg2 hp hc)
  have he : a = 1 := by omega
  have hzz := abs_le.mp (show |z| ≤ 0 by omega)
  have he' : z = 0 := by omega
  subst a z
  norm_num at hd
  subst c
  have h : (p:ℤ) = x^2 + 2*y^2 := by simpa using hv
  have hx : x ≠ 0 := by
    intro e
    apply CubePrimeForms.excludes_axis hp (A:=2) (by omega) y
    simpa [e] using h
  have hy : y ≠ 0 := by
    intro e
    apply CubePrimeForms.excludes_axis hp (A:=1) (by omega) x
    simpa [e] using h
  exact ⟨|x|, |y|, abs_pos.mpr hx, abs_pos.mpr hy, by rw [sq_abs, sq_abs, h]⟩

-- The six regions use the forms of Cai and Chen, Lemma 4, and @vavo's
-- positive parameter tests in LTS note 2604078.
lemma sixRegions {p : ℕ} {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (h : (p:ℤ) = x^2 + 2*y^2) (hn : ¬ 0 < a p) :
    (5 ∣ y → 5*x ≤ 2*y) ∧ (5 ∣ x → 5*y ≤ x) ∧
    (5 ∣ x-y → x ≤ y) ∧ (5 ∣ x+y → x ≤ 4*y) ∧
    (5 ∣ 2*y-x → 2*y ≤ x) ∧ (5 ∣ 2*y+x → y ≤ 2*x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd
    by_contra! hle
    apply hn
    obtain ⟨u,hu⟩ : (5:ℤ) ∣ 5*x-2*y := by omega
    obtain ⟨v,hv⟩ : (5:ℤ) ∣ y := by omega
    apply CubeSectors.positive_form 1 4 54 p 6 (by decide) (by decide) (by decide)
      (by decide) u v (by omega) (by omega)
    norm_num
    have hu' := congrArg (fun t : ℤ => t^2) hu
    have hv' := congrArg (fun t : ℤ => t^2) hv
    have huv := congrArg₂ (fun s t : ℤ => s*t) hu hv
    nlinarith only [h, hu', hv', huv]
  · intro hd
    by_contra! hle
    apply hn
    obtain ⟨u,hu⟩ : (5:ℤ) ∣ 5*y-x := by omega
    obtain ⟨v,hv⟩ : (5:ℤ) ∣ x := by omega
    apply CubeSectors.positive_form 2 4 27 p 6 (by decide) (by decide) (by decide)
      (by decide) u v (by omega) (by omega)
    norm_num
    have hu' := congrArg (fun t : ℤ => t^2) hu
    have hv' := congrArg (fun t : ℤ => t^2) hv
    have huv := congrArg₂ (fun s t : ℤ => s*t) hu hv
    nlinarith only [h, hu', hv', huv]
  · intro hd
    by_contra! hle
    apply hn
    obtain ⟨u,hu⟩ : (5:ℤ) ∣ x+4*y := by omega
    obtain ⟨v,hv⟩ : (5:ℤ) ∣ x-y := by omega
    apply CubeSectors.positive_form 3 4 18 p 6 (by decide) (by decide) (by decide)
      (by decide) u v (by omega) (by omega)
    norm_num
    have hu' := congrArg (fun t : ℤ => t^2) hu
    have hv' := congrArg (fun t : ℤ => t^2) hv
    have huv := congrArg₂ (fun s t : ℤ => s*t) hu hv
    nlinarith only [h, hu', hv', huv]
  · intro hd
    by_contra! hle
    apply hn
    obtain ⟨u,hu⟩ : (5:ℤ) ∣ x-4*y := by omega
    obtain ⟨v,hv⟩ : (5:ℤ) ∣ x+y := by omega
    apply CubeSectors.positive_form 3 4 18 p 6 (by decide) (by decide) (by decide)
      (by decide) u v (by omega) (by omega)
    norm_num
    have hu' := congrArg (fun t : ℤ => t^2) hu
    have hv' := congrArg (fun t : ℤ => t^2) hv
    have huv := congrArg₂ (fun s t : ℤ => s*t) hu hv
    nlinarith only [h, hu', hv', huv]
  · intro hd
    by_contra! hle
    apply hn
    obtain ⟨u,hu⟩ : (5:ℤ) ∣ 2*x+y := by omega
    obtain ⟨v,hv⟩ : (5:ℤ) ∣ 2*y-x := by omega
    apply CubeSectors.positive_form 6 4 9 p 6 (by decide) (by decide) (by decide)
      (by decide) u v (by omega) (by omega)
    norm_num
    have hu' := congrArg (fun t : ℤ => t^2) hu
    have hv' := congrArg (fun t : ℤ => t^2) hv
    have huv := congrArg₂ (fun s t : ℤ => s*t) hu hv
    nlinarith only [h, hu', hv', huv]
  · intro hd
    by_contra! hle
    apply hn
    obtain ⟨u,hu⟩ : (5:ℤ) ∣ y-2*x := by omega
    obtain ⟨v,hv⟩ : (5:ℤ) ∣ 2*y+x := by omega
    apply CubeSectors.positive_form 6 4 9 p 6 (by decide) (by decide) (by decide)
      (by decide) u v (by omega) (by omega)
    norm_num
    have hu' := congrArg (fun t : ℤ => t^2) hu
    have hv' := congrArg (fun t : ℤ => t^2) hv
    have huv := congrArg₂ (fun s t : ℤ => s*t) hu hv
    nlinarith only [h, hu', hv', huv]

/-- A prime which splits at -31 has one of two short representations.
The two multipliers arise from reducing the full set of possible coefficients. -/
lemma norm31 {p : ℕ} (hp : p.Prime) (hb : 3000 < p) (hc : p % 24 = 11)
    (hs : IsSquare (p : ZMod 31)) :
    ∃ T Y : ℤ, (T^2+31*Y^2 = 4*p ∧ 2 ∣ T-Y) ∨ T^2+31*Y^2 = 8*p := by
  obtain ⟨a,z,c,ha,ha',hz,_,hd,x,y,hv⟩ :=
    Minus15Clean.reducePositive 31 6 (by decide) (by decide) p hp.pos (rootNeg31 hp hb hc hs)
  have cases : (a=1 ∧ z=0 ∧ c=31) ∨ (a=2 ∧ z= -1 ∧ c=16) ∨
      (a=2 ∧ z=1 ∧ c=16) ∨ (a=4 ∧ z= -1 ∧ c=8) ∨ (a=4 ∧ z=1 ∧ c=8) ∨
      (a=5 ∧ z= -2 ∧ c=7) ∨ (a=5 ∧ z=2 ∧ c=7) := by
    obtain ⟨hzl, hzu⟩ := abs_le.mp (show |z|≤3 by omega)
    interval_cases a <;> interval_cases z <;> norm_num at hd hz <;> omega
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num at hv
  · exact ⟨2*x,2*y,Or.inl ⟨by nlinarith only [hv], by omega⟩⟩
  · exact ⟨2*(2*x-y),2*y,Or.inr (by nlinarith only [hv])⟩
  · exact ⟨2*(2*x+y),2*y,Or.inr (by nlinarith only [hv])⟩
  · exact ⟨4*x-y,y,Or.inl ⟨by nlinarith only [hv], by omega⟩⟩
  · exact ⟨4*x+y,y,Or.inl ⟨by nlinarith only [hv], by omega⟩⟩
  · exact ⟨3*x+5*y,x-y,Or.inr (by nlinarith only [hv])⟩
  · exact ⟨3*x-5*y,x+y,Or.inr (by nlinarith only [hv])⟩

lemma noAxis {p : ℕ} (hp : p.Prime) {A C X : ℤ}
    (hA : 0 < A) (ha : A < p) (hC : 0 < C) (hc : C < p)
    (h : A*X^2 = C*p) : False := by
  have pi : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hn : ¬ (p:ℤ) ∣ A := fun he => (not_le.mpr ha) (Int.le_of_dvd hA he)
  have hd : (p:ℤ) ∣ A*X^2 := ⟨C, by rw [h, mul_comm]⟩
  obtain ⟨k,hk⟩ := pi.dvd_of_dvd_pow ((pi.dvd_mul.mp hd).resolve_left hn)
  have he : C = (p:ℤ) * (A*k^2) := by
    apply mul_right_cancel₀ pi.ne_zero
    rw [← h, hk]
    ring
  exact (not_le.mpr hc) (Int.le_of_dvd hC ⟨_,he⟩)

lemma obstruction31 {p : ℕ} (hp : p.Prime) (hb : 3000 < p) (hc : p % 24 = 11)
    (hn : ¬ 0 < a p) (hs : IsSquare (p : ZMod 31)) :
    ∃ T Y : ℤ, 0 < T ∧ 0 < Y ∧
      ((T^2+31*Y^2 = 4*p ∧ T ≤ Y) ∨ (T^2+31*Y^2 = 8*p ∧ (T ≤ Y ∨ ¬ 4 ∣ T-Y))) := by
  obtain ⟨t,y,h⟩ := norm31 hp hb hc hs
  have ht : t ≠ 0 := by
    intro e
    rcases h with ⟨h,_⟩|h <;> norm_num [e] at h <;> exact noAxis hp (by decide) (by omega) (by decide) (by omega) h
  have hy : y ≠ 0 := by
    intro e
    rcases h with ⟨h,_⟩|h <;> norm_num [e] at h <;> rw [← one_mul (t^2)] at h <;>
      exact noAxis hp (by decide) (by omega) (by decide) (by omega) h
  let T := |t|
  let Y := |y|
  have hY : 0 < Y := abs_pos.mpr hy
  refine ⟨T, Y, abs_pos.mpr ht, hY, ?_⟩
  rcases h with ⟨h,hpar⟩|h
  · have eq : T^2+31*Y^2 = 4*p := by unfold T Y; rw [sq_abs, sq_abs, h]
    refine Or.inl ⟨eq, ?_⟩
    by_contra! hgt
    have hd : 2 ∣ T-Y := by
      unfold T Y
      rw [abs_eq_max_neg, abs_eq_max_neg]
      omega
    obtain ⟨u,hu⟩ := hd
    apply hn
    apply CubeSectors.positive_form 1 1 8 p 2 (by decide) (by decide) (by decide)
      (by decide) u Y (by omega) hY
    have he : T=2*u+Y := by omega
    rw [he] at eq
    norm_num
    nlinarith only [eq]
  · have eq : T^2+31*Y^2 = 8*p := by unfold T Y; rw [sq_abs, sq_abs, h]
    refine Or.inr ⟨eq, or_iff_not_imp_left.mpr ?_⟩
    intro hgt hd
    obtain ⟨u,hu⟩ := hd
    apply hn
    apply CubeSectors.positive_form 2 1 4 p 2 (by decide) (by decide) (by decide)
      (by decide) u Y (by omega) hY
    have he : T=4*u+Y := by omega
    rw [he] at eq
    norm_num
    nlinarith only [eq]

lemma local254at8 {p : ℕ} (hc : p % 24 = 11) {A X Y : ℤ}
    (h : A*p = X^2 - 254*Y^2) :
    (A:ZMod 8) ≠ 5 ∧ (A:ZMod 8) ≠ 7 := by
  have he := congrArg (Int.castRingHom (ZMod 8)) h
  simp only [map_sub,map_mul,map_pow,Int.coe_castRingHom,Int.cast_natCast,Int.cast_ofNat] at he
  have hm : (p:ZMod 8) = 3 :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (show p % 8 = 3 % 8 by omega)
  rw [hm] at he
  have check : ∀ a x y : ZMod 8, a*3 = x^2 - 254*y^2 →
      a ≠ 5 ∧ a ≠ 7 := by decide
  exact check _ _ _ he

lemma local2490at8 {p : ℕ} (hc : p % 24 = 11) {A X Y : ℤ}
    (h : A*p = X^2 - 2490*Y^2) :
    (A:ZMod 8) ≠ 1 ∧ (A:ZMod 8) ≠ 7 := by
  have he := congrArg (Int.castRingHom (ZMod 8)) h
  simp only [map_sub,map_mul,map_pow,Int.coe_castRingHom,Int.cast_natCast,Int.cast_ofNat] at he
  have hm : (p:ZMod 8) = 3 :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (show p % 8 = 3 % 8 by omega)
  rw [hm] at he
  have check : ∀ a x y : ZMod 8, a*3 = x^2 - 2490*y^2 →
      a ≠ 1 ∧ a ≠ 7 := by decide
  exact check _ _ _ he

lemma local2490at3 {p : ℕ} (hc : p % 24 = 11) {A X Y : ℤ}
    (h : A*p = X^2 - 2490*Y^2) :
    (A:ZMod 3) ≠ 1 := by
  have he := congrArg (Int.castRingHom (ZMod 3)) h
  simp only [map_sub,map_mul,map_pow,Int.coe_castRingHom,Int.cast_natCast,Int.cast_ofNat] at he
  have hm : (p:ZMod 3) = 2 :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (show p % 3 = 2 % 3 by omega)
  rw [hm] at he
  have check : ∀ a x y : ZMod 3, a*2 = x^2 - 2490*y^2 →
      a ≠ 1 := by decide
  exact check _ _ _ he

lemma local2490at5 {p : ℕ} (hc : ¬ IsSquare (p : ZMod 5)) {A X Y : ℤ}
    (h : A*p = X^2 - 2490*Y^2) :
    (A:ZMod 5) ≠ 1 ∧ (A:ZMod 5) ≠ 4 := by
  have he := congrArg (Int.castRingHom (ZMod 5)) h
  simp only [map_sub,map_mul,map_pow,Int.coe_castRingHom,Int.cast_natCast,Int.cast_ofNat] at he
  have check : ∀ b a x y : ZMod 5, ¬ IsSquare b → a*b = x^2 - 2490*y^2 →
      a ≠ 1 ∧ a ≠ 4 := by decide
  exact check _ _ _ _ hc he

-- Each test below is an exhaustive check on a reduced leading and middle coefficient.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxSize 512 in
private theorem check254 (i : Fin 31) (j : Fin 8) :
    let a : ℤ := (i.val:ℤ)-15
    let z : ℤ := j.val
    let c : ℤ := (z^2-254)/a
    2*z ≤ |a| → a ≠ 0 → a ∣ z^2-254 → |a| ≤ |c| →
    ((a:ZMod 8) ≠ 5 ∧ (a:ZMod 8) ≠ 7) →
    ((c:ZMod 8) ≠ 5 ∧ (c:ZMod 8) ≠ 7) →
    (a = -14 ∧ z = 4 ∧ c = 17) ∨
    (a = -10 ∧ z = 2 ∧ c = 25) ∨
    (a = -7 ∧ z = 3 ∧ c = 35) ∨
    (a = -5 ∧ z = 2 ∧ c = 50) ∨
    (a = 11 ∧ z = 1 ∧ c = -23) ∨
    (a = 1 ∧ z = 0 ∧ c = -254) ∨
    (a = 2 ∧ z = 0 ∧ c = -127) := by
  revert i j
  decide

-- Each test below is an exhaustive check on a reduced leading and middle coefficient.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem check2490 (i : Fin 99) (j : Fin 25) :
    let a : ℤ := (i.val:ℤ)-49
    let z : ℤ := j.val
    let c : ℤ := (z^2-2490)/a
    2*z ≤ |a| → a ≠ 0 → a ∣ z^2-2490 → |a| ≤ |c| →
    ((a:ZMod 8) ≠ 1 ∧ (a:ZMod 8) ≠ 7) → ((a:ZMod 3) ≠ 1) → ((a:ZMod 5) ≠ 1 ∧ (a:ZMod 5) ≠ 4) →
    ((c:ZMod 8) ≠ 1 ∧ (c:ZMod 8) ≠ 7) → ((c:ZMod 3) ≠ 1) → ((c:ZMod 5) ≠ 1 ∧ (c:ZMod 5) ≠ 4) →
    (a = -37 ∧ z = 14 ∧ c = 62) ∨
    (a = -30 ∧ z = 0 ∧ c = 83) ∨
    (a = -3 ∧ z = 0 ∧ c = 830) ∨
    (a = 2 ∧ z = 0 ∧ c = -1245) ∨
    (a = 5 ∧ z = 0 ∧ c = -498) := by
  revert i j
  decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc14c74b5222d23a6d004ed6adeed338d3219eb/reductions/oeis-a375580.R1.lean#L556-L589 (via LTS Wiki)
-- Use the imported CubeForms.reduced of @Mapika and change the sign of
-- the second coordinate if needed to enumerate nonnegative middle coefficients.
lemma binary {D B P : ℤ} (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hlo : B^2 < D) (hhi : D < (B+1)^2) (hr : ∃ r : ℤ, P ∣ r^2 - D) :
    ∃ a z c x y : ℤ, 0 ≤ z ∧ 2*z ≤ |a| ∧ |a| ≤ B ∧ |a| ≤ |c| ∧ a ≠ 0 ∧
      a*c = z^2-D ∧ P = a*x^2+2*z*x*y+c*y^2 := by
  have hn (w : ℤ) : w^2 ≠ D := by
    intro he
    rcases le_or_gt |w| B with hw | hw
    · nlinarith [sq_abs w, mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ B+|w| by positivity)]
    · have h : B+1 ≤ |w| := by omega
      nlinarith [sq_abs w, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ |w|+(B+1) by positivity)]
  obtain ⟨r,c0,he⟩ := hr
  obtain ⟨a,z,c,⟨heq,x,y,hval⟩,hz,ha,hc⟩ :=
    CubeForms.reduced (p:=P) hb hd hhi hn ⟨P,r,c0,by linarith,1,0,by ring⟩
  have hne : a ≠ 0 := by
    intro h
    apply hn z
    simpa [h] using heq
  rcases le_or_gt 0 z with h|h
  · rw [abs_of_nonneg h] at hz
    exact ⟨a,z,c,x,y,h,hz,ha,hc,hne,by linarith,hval⟩
  · rw [abs_of_neg h] at hz
    exact ⟨a,-z,c,x,-y,by omega,hz,ha,hc,hne,by nlinarith,by linear_combination hval⟩

lemma identities {a z c D x y P : ℤ} (he : a*c=z^2-D)
    (hv : P = a*x^2+2*z*x*y+c*y^2) :
    a*P = (a*x+z*y)^2 - D*y^2 ∧ c*P = (c*y+z*x)^2 - D*x^2 := by
  constructor
  · linear_combination a*hv + y^2*he
  · linear_combination c*hv + x^2*he

/-- All the remaining reduced forms give the same obstruction after an integral change of variables. -/
lemma obstruction254 {p : ℕ} (hp : p.Prime) (hb : 3000 < p) (hc : p % 24 = 11)
    (hn : ¬ 0 < a p) (hs : IsSquare (p : ZMod 127)) :
    ∃ x y : ℤ, (p:ℤ) = 11*x^2 + 2*x*y - 23*y^2 := by
  obtain ⟨a,z,c,x,y,hz,hb',ha,hc',hne,he,hv⟩ :=
    binary (B:=15) (by decide) (by decide) (by decide) (by decide)
      (root254 hp hb hc hs)
  obtain ⟨hleft,hright⟩ := identities he hv
  obtain ⟨hlo,hhi⟩ := abs_le.mp ha
  let i : Fin 31 := ⟨(a+15).toNat, by omega⟩
  let j : Fin 8 := ⟨z.toNat, by omega⟩
  have hi : (i.val:ℤ)-15 = a := by dsimp [i]; omega
  have hj : (j.val:ℤ) = z := by dsimp [j]; omega
  have hdiv : (z^2-254)/a = c := by rw [← he, Int.mul_ediv_cancel_left _ hne]
  have htab := check254 i j
  dsimp only at htab
  rw [hi, hj, hdiv] at htab
  have hs' := htab hb' hne ⟨c,he.symm⟩ hc'
    (local254at8 hc hleft)
    (local254at8 hc hright)
  rcases hs' with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · refine ⟨-x+2*y,x-y, ?_⟩
    linear_combination hv
  · refine ⟨-x-2*y,-x-y, ?_⟩
    linear_combination hv
  · refine ⟨-4*x+11*y,-3*x+8*y, ?_⟩
    linear_combination hv
  · refine ⟨-3*x+11*y,2*x-7*y, ?_⟩
    linear_combination hv
  · refine ⟨x,y, ?_⟩
    linear_combination hv
  · exfalso
    apply hn
    apply CubePrimeForms.signed_form_suffices p 1 32 2 4 hp
      (by decide) (by omega) (by decide) (by decide) (by omega)
      (by decide) (by decide) (by decide) (x-16*y) y
    norm_num
    linear_combination hv
  · exfalso
    apply hn
    apply CubePrimeForms.signed_form_suffices p 1 32 2 4 hp
      (by decide) (by omega) (by decide) (by decide) (by omega)
      (by decide) (by decide) (by decide) y (x-8*y)
    norm_num
    linear_combination hv

/-- All the remaining reduced forms give the same obstruction after an integral change of variables. -/
lemma obstruction2490 {p : ℕ} (hp : p.Prime) (hb : 3000 < p) (hc : p % 24 = 11)
    (hn : ¬ 0 < a p) (h5 : ¬ IsSquare (p : ZMod 5)) (h83 : ¬ IsSquare (p : ZMod 83)) :
    ∃ x y : ℤ, (p:ℤ) = 83*x^2 - 30*y^2 := by
  obtain ⟨a,z,c,x,y,hz,hb',ha,hc',hne,he,hv⟩ :=
    binary (B:=49) (by decide) (by decide) (by decide) (by decide)
      (root2490 hp hc h5 h83)
  obtain ⟨hleft,hright⟩ := identities he hv
  obtain ⟨hlo,hhi⟩ := abs_le.mp ha
  let i : Fin 99 := ⟨(a+49).toNat, by omega⟩
  let j : Fin 25 := ⟨z.toNat, by omega⟩
  have hi : (i.val:ℤ)-49 = a := by dsimp [i]; omega
  have hj : (j.val:ℤ) = z := by dsimp [j]; omega
  have hdiv : (z^2-2490)/a = c := by rw [← he, Int.mul_ediv_cancel_left _ hne]
  have htab := check2490 i j
  dsimp only at htab
  rw [hi, hj, hdiv] at htab
  have hs' := htab hb' hne ⟨c,he.symm⟩ hc'
    (local2490at8 hc hleft) (local2490at3 hc hleft) (local2490at5 h5 hleft)
    (local2490at8 hc hright) (local2490at3 hc hright) (local2490at5 h5 hright)
  rcases hs' with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · refine ⟨-x+2*y,-2*x+3*y, ?_⟩
    linear_combination hv
  · refine ⟨y,-x, ?_⟩
    linear_combination hv
  · refine ⟨-3*x+50*y,-5*x+83*y, ?_⟩
    linear_combination hv
  · exfalso
    apply hn
    apply CubePrimeForms.signed_form_suffices p 2 100 5 10 hp
      (by decide) (by omega) (by decide) (by decide) (by omega)
      (by decide) (by decide) (by decide) (x-25*y) y
    norm_num
    linear_combination hv
  · exfalso
    apply hn
    apply CubePrimeForms.signed_form_suffices p 2 100 5 10 hp
      (by decide) (by omega) (by decide) (by decide) (by omega)
      (by decide) (by decide) (by decide) y (x-10*y)
    norm_num
    linear_combination hv

/-- For q = 107 or 499 the new character test produces a root of minus q. -/
lemma rootNegative {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hc : p % 24 = 11)
    (hq : q % 4 = 3) (hl : q < p) (hs : IsSquare (p : ZMod q)) :
    ∃ r : ℤ, (p:ℤ) ∣ r^2 + (q:ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hh := switchSign hp hc hq hl hs
  have hs' : legendreSym p (-(q:ℤ)) = 1 := by
    rw [legendreSym.at_neg (by omega : p ≠ 2),
      ZMod.χ₄_nat_three_mod_four (by omega : p%4=3), hh]
    decide
  simpa using rootOfSymbol _ hs'

lemma rootNeg246 {p : ℕ} (hp : p.Prime) (hb : 3000 < p) (hc : p % 24 = 11)
    (hs : IsSquare (p : ZMod 41)) : ∃ r : ℤ, (p:ℤ) ∣ r^2 + 246 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 41) := ⟨by decide⟩
  have hp3 : (p : ZMod 3) = 2 := by
    exact (ZMod.natCast_eq_natCast_iff p 2 3).mpr (show p%3=2%3 by omega)
  have h3 : legendreSym 3 p = -1 := by
    apply (legendreSym.eq_neg_one_iff' 3).mpr
    rw [hp3]
    decide
  have ht : legendreSym p 3 = 1 := by
    have hr := legendreSym.quadratic_reciprocity_three_mod_four (p:=3) (q:=p) (by decide) (by omega)
    simpa [h3] using hr
  have nz : (p : ZMod 41) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff p 41).mp hz
    rcases (Nat.dvd_prime hp).mp hd with hh|hh <;> omega
  have hs' : legendreSym p 41 = 1 := by
    have hr := legendreSym.quadratic_reciprocity_one_mod_four (p:=41) (q:=p) (by decide) (by omega)
    simpa using hr.trans ((legendreSym.eq_one_iff' 41 nz).mpr hs)
  have hq : legendreSym p (-246) = 1 := by
    rw [legendreSym.at_neg (by omega : p ≠ 2), ZMod.χ₄_nat_three_mod_four (by omega : p%4=3),
      show (246:ℤ) = 2*3*41 by decide, legendreSym.mul, legendreSym.mul, symbolTwo hc, ht, hs']
    decide
  simpa using rootOfSymbol _ hq

/-- Fold the sign of the middle coefficient. -/
lemma positiveReduced {p : ℕ} (hp : p.Prime) (D : ℤ) (B : ℕ) (hD : 0 < D)
    (hB : 4*D < 3*((B:ℤ)+1)^2) (hr : ∃ r : ℤ, (p:ℤ) ∣ r^2+D) :
    ∃ a z c x y : ℤ, 0 < a ∧ a ≤ B ∧ 0 ≤ z ∧ 2*z ≤ a ∧ a ≤ c ∧
      a*c=z^2+D ∧ (p:ℤ) = a*x^2+2*z*x*y+c*y^2 := by
  obtain ⟨a,z,c,ha,ha',hz,hc,he,x,y,hv⟩ :=
    Minus15Clean.reducePositive D B hD hB p hp.pos hr
  rcases le_or_gt 0 z with h|h
  · rw [abs_of_nonneg h] at hz
    exact ⟨a,z,c,x,y,by omega,by omega,h,hz,hc,he,hv⟩
  · rw [abs_of_neg h] at hz
    exact ⟨a,-z,c,x,-y,by omega,by omega,by omega,hz,hc,by nlinarith,by linear_combination hv⟩

lemma positiveMod2 {p : ℕ} (hc : p % 24 = 11) {a z c x y : ℤ}
    (hv : (p:ℤ) = a*x^2+2*z*x*y+c*y^2) :
    (∃ X Y : ZMod 2, 1 = (a:ZMod 2)*X^2 + 2*(z:ZMod 2)*X*Y + (c:ZMod 2)*Y^2) := by
  refine ⟨x, y, ?_⟩
  have he := congrArg (Int.castRingHom (ZMod 2)) hv
  simp only [map_add,map_mul,map_pow,Int.coe_castRingHom,Int.cast_natCast,Int.cast_ofNat] at he
  have hm : (p:ZMod 2) = 1 :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (show p % 2 = 1 % 2 by omega)
  exact hm.symm.trans he

lemma positiveMod3 {p : ℕ} (hc : p % 24 = 11) {a z c x y : ℤ}
    (hv : (p:ℤ) = a*x^2+2*z*x*y+c*y^2) :
    (∃ X Y : ZMod 3, 2 = (a:ZMod 3)*X^2 + 2*(z:ZMod 3)*X*Y + (c:ZMod 3)*Y^2) := by
  refine ⟨x, y, ?_⟩
  have he := congrArg (Int.castRingHom (ZMod 3)) hv
  simp only [map_add,map_mul,map_pow,Int.coe_castRingHom,Int.cast_natCast,Int.cast_ofNat] at he
  have hm : (p:ZMod 3) = 2 :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (show p % 3 = 2 % 3 by omega)
  exact hm.symm.trans he

lemma positiveMod8 {p : ℕ} (hc : p % 24 = 11) {a z c x y : ℤ}
    (hv : (p:ℤ) = a*x^2+2*z*x*y+c*y^2) :
    (∃ X Y : ZMod 8, 3 = (a:ZMod 8)*X^2 + 2*(z:ZMod 8)*X*Y + (c:ZMod 8)*Y^2) := by
  refine ⟨x, y, ?_⟩
  have he := congrArg (Int.castRingHom (ZMod 8)) hv
  simp only [map_add,map_mul,map_pow,Int.coe_castRingHom,Int.cast_natCast,Int.cast_ofNat] at he
  have hm : (p:ZMod 8) = 3 :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (show p % 8 = 3 % 8 by omega)
  exact hm.symm.trans he

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 2500000 in
private theorem table107 (i : Fin 12) (j : Fin 6) :
    let a : ℤ := i.val
    let z : ℤ := j.val
    let c : ℤ := (z^2+107)/a
    0 < a → 2*z ≤ a → a ∣ z^2+107 → a ≤ c →
    (∃ X Y : ZMod 2, 1 = (a:ZMod 2)*X^2 + 2*(z:ZMod 2)*X*Y + (c:ZMod 2)*Y^2) →
    (a = 1 ∧ z = 0 ∧ c = 107) ∨
    (a = 3 ∧ z = 1 ∧ c = 36) ∨
    (a = 4 ∧ z = 1 ∧ c = 27) ∨
    (a = 9 ∧ z = 1 ∧ c = 12) ∨
    (a = 11 ∧ z = 5 ∧ c = 12) := by
  revert i j
  decide

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 2500000 in
private theorem table499 (i : Fin 26) (j : Fin 13) :
    let a : ℤ := i.val
    let z : ℤ := j.val
    let c : ℤ := (z^2+499)/a
    0 < a → 2*z ≤ a → a ∣ z^2+499 → a ≤ c →
    (∃ X Y : ZMod 2, 1 = (a:ZMod 2)*X^2 + 2*(z:ZMod 2)*X*Y + (c:ZMod 2)*Y^2) →
    (a = 1 ∧ z = 0 ∧ c = 499) ∨
    (a = 4 ∧ z = 1 ∧ c = 125) ∨
    (a = 5 ∧ z = 1 ∧ c = 100) ∨
    (a = 20 ∧ z = 1 ∧ c = 25) ∨
    (a = 20 ∧ z = 9 ∧ c = 29) := by
  revert i j
  decide

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 2500000 in
private theorem table246 (i : Fin 19) (j : Fin 10) :
    let a : ℤ := i.val
    let z : ℤ := j.val
    let c : ℤ := (z^2+246)/a
    0 < a → 2*z ≤ a → a ∣ z^2+246 → a ≤ c →
    (∃ X Y : ZMod 3, 2 = (a:ZMod 3)*X^2 + 2*(z:ZMod 3)*X*Y + (c:ZMod 3)*Y^2) →
    (∃ X Y : ZMod 8, 3 = (a:ZMod 8)*X^2 + 2*(z:ZMod 8)*X*Y + (c:ZMod 8)*Y^2) →
    (a = 2 ∧ z = 0 ∧ c = 123) ∨
    (a = 5 ∧ z = 2 ∧ c = 50) := by
  revert i j
  decide

-- The tables restrict the reduced coefficients. The following three lemmas
-- exhibit both coordinates of the resulting norm in each surviving class.
lemma norm107 {p : ℕ} (hp : p.Prime) (hb : 3000 < p) (hc : p % 24 = 11)
    (hs : IsSquare (p : ZMod 107)) :
    ∃ T Y m : ℤ, (m=1 ∨ m=3) ∧ T^2+107*Y^2 = 4*m*p := by
  let _ : Fact (Nat.Prime 107) := ⟨by decide⟩
  have hr : ∃ r : ℤ, (p:ℤ) ∣ r^2 + 107 := by
    simpa using rootNegative (q:=107) hp hc (by decide) (by omega) hs
  obtain ⟨a,z,c,x,y,ha,hb',hz,hz',hc',he,hv⟩ :=
    positiveReduced hp 107 11 (by decide) (by decide) hr
  let i : Fin 12 := ⟨a.toNat,by omega⟩
  let j : Fin 6 := ⟨z.toNat,by omega⟩
  have hi : (i.val:ℤ)=a := by dsimp [i]; omega
  have hj : (j.val:ℤ)=z := by dsimp [j]; omega
  have hdiv : (z^2+107)/a = c := by rw [← he, Int.mul_ediv_cancel_left _ ha.ne']
  have ht := table107 i j
  dsimp only at ht
  rw [hi,hj,hdiv] at ht
  have choices := ht ha hz' ⟨c,he.symm⟩ hc' (positiveMod2 hc hv)
  rcases choices with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · refine ⟨2*x,2*y,1,by decide,?_⟩
    linear_combination -4*hv
  · refine ⟨6*x+2*y,2*y,3,by decide,?_⟩
    linear_combination -12*hv
  · refine ⟨4*x+y,y,1,by decide,?_⟩
    linear_combination -4*hv
  · refine ⟨x+12*y,x,3,by decide,?_⟩
    linear_combination -12*hv
  · refine ⟨5*x+12*y,x,3,by decide,?_⟩
    linear_combination -12*hv

set_option maxRecDepth 4096 in
lemma norm499 {p : ℕ} (hp : p.Prime) (hb : 3000 < p) (hc : p % 24 = 11)
    (hs : IsSquare (p : ZMod 499)) :
    ∃ T Y m : ℤ, (m=1 ∨ m=5) ∧ T^2+499*Y^2 = 4*m*p := by
  let _ : Fact (Nat.Prime 499) := ⟨by decide⟩
  have hr : ∃ r : ℤ, (p:ℤ) ∣ r^2 + 499 := by
    simpa using rootNegative (q:=499) hp hc (by decide) (by omega) hs
  obtain ⟨a,z,c,x,y,ha,hb',hz,hz',hc',he,hv⟩ :=
    positiveReduced hp 499 25 (by decide) (by decide) hr
  let i : Fin 26 := ⟨a.toNat,by omega⟩
  let j : Fin 13 := ⟨z.toNat,by omega⟩
  have hi : (i.val:ℤ)=a := by dsimp [i]; omega
  have hj : (j.val:ℤ)=z := by dsimp [j]; omega
  have hdiv : (z^2+499)/a = c := by rw [← he, Int.mul_ediv_cancel_left _ ha.ne']
  have ht := table499 i j
  dsimp only at ht
  rw [hi,hj,hdiv] at ht
  have choices := ht ha hz' ⟨c,he.symm⟩ hc' (positiveMod2 hc hv)
  rcases choices with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · refine ⟨2*x,2*y,1,by decide,?_⟩
    linear_combination -4*hv
  · refine ⟨4*x+y,y,1,by decide,?_⟩
    linear_combination -4*hv
  · refine ⟨10*x+2*y,2*y,5,by decide,?_⟩
    linear_combination -20*hv
  · refine ⟨20*x+y,y,5,by decide,?_⟩
    linear_combination -20*hv
  · refine ⟨20*x+9*y,y,5,by decide,?_⟩
    linear_combination -20*hv

lemma norm246 {p : ℕ} (hp : p.Prime) (hb : 3000 < p) (hc : p % 24 = 11)
    (hs : IsSquare (p : ZMod 41)) :
    ∃ T Y m : ℤ, (m=2 ∨ m=5) ∧ T^2+246*Y^2 = m*p := by
  have hr := rootNeg246 hp hb hc hs
  obtain ⟨a,z,c,x,y,ha,hb',hz,hz',hc',he,hv⟩ :=
    positiveReduced hp 246 18 (by decide) (by decide) hr
  let i : Fin 19 := ⟨a.toNat,by omega⟩
  let j : Fin 10 := ⟨z.toNat,by omega⟩
  have hi : (i.val:ℤ)=a := by dsimp [i]; omega
  have hj : (j.val:ℤ)=z := by dsimp [j]; omega
  have hdiv : (z^2+246)/a = c := by rw [← he, Int.mul_ediv_cancel_left _ ha.ne']
  have ht := table246 i j
  dsimp only at ht
  rw [hi,hj,hdiv] at ht
  have choices := ht ha hz' ⟨c,he.symm⟩ hc' (positiveMod3 hc hv) (positiveMod8 hc hv)
  rcases choices with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · refine ⟨2*x,y,2,by decide,?_⟩
    linear_combination -2*hv
  · refine ⟨5*x+2*y,y,5,by decide,?_⟩
    linear_combination -5*hv

/-- The excluded axes cannot give a prime larger than the fixed coefficients. -/
lemma positiveAxes {p : ℕ} (hp : p.Prime) {D f t y : ℤ}
    (hd : 0 < D) (hd' : D < p) (hf : 0 < f) (hf' : f < p)
    (he : t^2+D*y^2 = f*p) :
    0 < |t| ∧ 0 < |y| ∧ |t|^2+D*|y|^2 = f*p := by
  have ht : t ≠ 0 := by
    intro h
    apply noAxis (X:=y) hp hd hd' hf hf'
    simpa [h] using he
  have hy : y ≠ 0 := by
    intro h
    apply noAxis (X:=t) (A:=1) hp (by decide) (by omega) hf hf'
    simpa [h] using he
  exact ⟨abs_pos.mpr ht,abs_pos.mpr hy,by rw [sq_abs, sq_abs, he]⟩

/-- T above the cone boundary and in the required congruence class gives
a positive integral representation by completing a square backwards. -/
lemma normSector {p : ℕ} {T Y : ℤ} (A B C d : ℕ) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hprod : A*B*C = d^3) (hy : 0 < Y) (ht : B*Y < T)
    (hd : (2:ℤ)*A ∣ T-B*Y)
    (he : T^2+(4*(A:ℤ)*C-(B:ℤ)^2)*Y^2 = 4*(A:ℤ)*(p:ℤ)) : 0 < a p := by
  obtain ⟨u,hu⟩ := hd
  have hpos : (0:ℤ)<A := by exact_mod_cast ha
  have hul : 0 < u :=
    (mul_pos_iff_of_pos_left (show 0 < 2*(A:ℤ) by positivity)).mp
      (by rw [← hu]; exact sub_pos.mpr ht)
  apply CubeSectors.positive_form A B C p d ha hb hc hprod u Y hul hy
  have hT : T=2*(A:ℤ)*u+B*Y := by linarith
  rw [hT] at he
  apply mul_left_cancel₀ (show 4*(A:ℤ) ≠ 0 by positivity)
  linear_combination -he

lemma obstruction107 {p : ℕ} (hp : p.Prime) (hb : 3000 < p) (hc : p % 24 = 11)
    (hn : ¬ 0 < a p) (hs : IsSquare (p : ZMod 107)) :
    ∃ T Y m : ℤ, 0 < T ∧ 0 < Y ∧ (m=1 ∨ m=3) ∧
      T^2+107*Y^2 = 4*m*p ∧ (T ≤ Y ∨ ¬ 2*m ∣ T-Y) := by
  obtain ⟨t,y,m,hm,he⟩ := norm107 hp hb hc hs
  obtain ⟨ht,hy,h⟩ := positiveAxes hp (D:=107) (f:=4*m)
    (by decide) (by omega) (by omega) (by omega) he
  refine ⟨|t|, |y|, m, ht, hy, hm, h, or_iff_not_imp_left.mpr ?_⟩
  intro hgt hd
  apply hn
  rcases hm with rfl|rfl
  · apply normSector (T:=|t|) (Y:=|y|) 1 1 27 3
      (by decide) (by decide) (by decide) (by decide) hy
    · norm_num
      omega
    · norm_num
      omega
    · norm_num [mul_pow]
      linarith only [he]
  · apply normSector (T:=|t|) (Y:=|y|) 3 1 9 3
      (by decide) (by decide) (by decide) (by decide) hy
    · norm_num
      omega
    · norm_num
      omega
    · norm_num [mul_pow]
      linarith only [he]

lemma obstruction499 {p : ℕ} (hp : p.Prime) (hb : 3000 < p) (hc : p % 24 = 11)
    (hn : ¬ 0 < a p) (hs : IsSquare (p : ZMod 499)) :
    ∃ T Y m : ℤ, 0 < T ∧ 0 < Y ∧ (m=1 ∨ m=5) ∧
      T^2+499*Y^2 = 4*m*p ∧ (T ≤ Y ∨ ¬ 2*m ∣ T-Y) := by
  obtain ⟨t,y,m,hm,he⟩ := norm499 hp hb hc hs
  obtain ⟨ht,hy,h⟩ := positiveAxes hp (D:=499) (f:=4*m)
    (by decide) (by omega) (by omega) (by omega) he
  refine ⟨|t|, |y|, m, ht, hy, hm, h, or_iff_not_imp_left.mpr ?_⟩
  intro hgt hd
  apply hn
  rcases hm with rfl|rfl
  · apply normSector (T:=|t|) (Y:=|y|) 1 1 125 5
      (by decide) (by decide) (by decide) (by decide) hy
    · norm_num
      omega
    · norm_num
      omega
    · norm_num [mul_pow]
      linarith only [he]
  · apply normSector (T:=|t|) (Y:=|y|) 5 1 25 5
      (by decide) (by decide) (by decide) (by decide) hy
    · norm_num
      omega
    · norm_num
      omega
    · norm_num [mul_pow]
      linarith only [he]

lemma obstruction246 {p : ℕ} (hp : p.Prime) (hb : 3000 < p) (hc : p % 24 = 11)
    (hn : ¬ 0 < a p) (hs : IsSquare (p : ZMod 41)) :
    ∃ T Y m : ℤ, 0 < T ∧ 0 < Y ∧ (m=2 ∨ m=5) ∧
      T^2+246*Y^2 = m*p ∧ (T ≤ 2*Y ∨ ¬ m ∣ T-2*Y) := by
  obtain ⟨t,y,m,hm,he⟩ := norm246 hp hb hc hs
  obtain ⟨ht,hy,h⟩ := positiveAxes hp (D:=246) (f:=m)
    (by decide) (by omega) (by omega) (by omega) he
  refine ⟨|t|, |y|, m, ht, hy, hm, h, or_iff_not_imp_left.mpr ?_⟩
  intro hgt hd
  apply hn
  rcases hm with rfl|rfl
  · apply normSector (T:=2*|t|) (Y:=|y|) 2 4 125 10
      (by decide) (by decide) (by decide) (by decide) hy
    · norm_num
      omega
    · norm_num
      omega
    · norm_num [mul_pow]
      linarith only [he]
  · apply normSector (T:=2*|t|) (Y:=|y|) 5 4 50 10
      (by decide) (by decide) (by decide) (by decide) hy
    · norm_num
      omega
    · norm_num
      omega
    · norm_num [mul_pow]
      linarith only [he]

/-- A common restriction from the three reciprocal ratios 1/2, 1/3 and 1/5. -/
lemma reciprocal {p : ℕ} (hp : p.Prime) (hb : 3000 < p) (hc : p % 24 = 11)
    (hn : ¬ 0 < a p) :
    ∀ k q : ℕ, (k=2 ∧ q=31) ∨ (k=3 ∧ q=107) ∨ (k=5 ∧ q=499) →
      IsSquare (p : ZMod q) →
      ∃ T Y m : ℤ, 0 < T ∧ 0 < Y ∧ (m=1 ∨ m=k) ∧
        T^2+q*Y^2 = 4*m*p ∧ (T ≤ Y ∨ ¬ 2*m ∣ T-Y) := by
  intro k q h hs
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨t,y,ht,hy,h⟩ := obstruction31 hp hb hc hn hs
    rcases h with ⟨he,hb'⟩|⟨he,hb'⟩
    · exact ⟨t,y,1,ht,hy,Or.inl rfl,by simpa using he, Or.inl hb'⟩
    · refine ⟨t,y,2,ht,hy,Or.inr (by norm_num),?_,?_⟩
      · norm_num
        exact he
      · norm_num
        exact hb'
  · simpa only [Nat.cast_ofNat] using obstruction107 hp hb hc hn hs
  · simpa only [Nat.cast_ofNat] using obstruction499 hp hb hc hn hs

end CubePrimeTail

namespace OMA.R_oeis_a375580_R1_H2_R1_H2_R1_H3_R1

open OMA.S_oeis_a375580 CubePrimeTail

/-- Primes square modulo five, subject to all the surviving norm restrictions. -/
def H1 : Prop := ∀ p : ℕ, 3000 < p → p.Prime → p%24 = 11 →
    IsSquare (p : ZMod 5) → ¬ IsSquare (p : ZMod 11) → IsSquare (p : ZMod 53) →
    (IsSquare (p : ZMod 29) →
      ∃ u v : ℕ, 0 < v ∧ ¬ 5 ∣ v ∧ 25*u^2 < 29*p ∧ 25*u^2 = 4*p + 29*v^2) →
    (∃ x y : ℤ, 0 < x ∧ 0 < y ∧ (p:ℤ) = x^2 + 2*y^2 ∧
      (5 ∣ y → 5*x ≤ 2*y) ∧ (5 ∣ x → 5*y ≤ x) ∧
      (5 ∣ x-y → x ≤ y) ∧ (5 ∣ x+y → x ≤ 4*y) ∧
      (5 ∣ 2*y-x → 2*y ≤ x) ∧ (5 ∣ 2*y+x → y ≤ 2*x)) →
    (∀ k q : ℕ, (k=2 ∧ q=31) ∨ (k=3 ∧ q=107) ∨ (k=5 ∧ q=499) →
      IsSquare (p : ZMod q) →
      ∃ T Y m : ℤ, 0 < T ∧ 0 < Y ∧ (m=1 ∨ m=k) ∧
        T^2+q*Y^2 = 4*m*p ∧ (T ≤ Y ∨ ¬ 2*m ∣ T-Y)) →
    (IsSquare (p : ZMod 41) →
      ∃ T Y m : ℤ, 0 < T ∧ 0 < Y ∧ (m=2 ∨ m=5) ∧
        T^2+246*Y^2 = m*p ∧ (T ≤ 2*Y ∨ ¬ m ∣ T-2*Y)) →
    (IsSquare (p : ZMod 127) → ∃ x y : ℤ, (p:ℤ) = 11*x^2 + 2*x*y - 23*y^2) →
    0 < a p

/-- Primes nonsquare modulo five, with the extra conditions at -15 and 2490. -/
def H2 : Prop := ∀ p : ℕ, 3000 < p → p.Prime → p%24 = 11 →
    ¬ IsSquare (p : ZMod 5) → IsSquare (p : ZMod 53) →
    (∃ x y : ℤ, (p:ℤ) = 2*x^2+x*y+2*y^2 ∧ 0<x ∧ |y|≤x ∧
      ((0<y ∧ x<2*y) ∨ (y<0 ∧ x> -2*y))) →
    (¬ IsSquare (p : ZMod 83) → ∃ x y : ℤ, (p:ℤ) = 83*x^2-30*y^2) →
    (∃ x y : ℤ, 0 < x ∧ 0 < y ∧ (p:ℤ) = x^2 + 2*y^2 ∧
      (5 ∣ y → 5*x ≤ 2*y) ∧ (5 ∣ x → 5*y ≤ x) ∧
      (5 ∣ x-y → x ≤ y) ∧ (5 ∣ x+y → x ≤ 4*y) ∧
      (5 ∣ 2*y-x → 2*y ≤ x) ∧ (5 ∣ 2*y+x → y ≤ 2*x)) →
    (∀ k q : ℕ, (k=2 ∧ q=31) ∨ (k=3 ∧ q=107) ∨ (k=5 ∧ q=499) →
      IsSquare (p : ZMod q) →
      ∃ T Y m : ℤ, 0 < T ∧ 0 < Y ∧ (m=1 ∨ m=k) ∧
        T^2+q*Y^2 = 4*m*p ∧ (T ≤ Y ∨ ¬ 2*m ∣ T-Y)) →
    (IsSquare (p : ZMod 41) →
      ∃ T Y m : ℤ, 0 < T ∧ 0 < Y ∧ (m=2 ∨ m=5) ∧
        T^2+246*Y^2 = m*p ∧ (T ≤ 2*Y ∨ ¬ m ∣ T-2*Y)) →
    (IsSquare (p : ZMod 127) → ∃ x y : ℤ, (p:ℤ) = 11*x^2 + 2*x*y - 23*y^2) →
    0 < a p

theorem main : H1 → H2 → OMA.R_oeis_a375580_R1_H2_R1_H2_R1.H3 := by
  intro sq nsq p hb hp hc h5 h53 h29
  by_contra hn
  apply hn
  obtain ⟨x,y,hx,hy,he⟩ := rootPair hp hb hc
  have hh := sixRegions hx hy he hn
  have hu := reciprocal hp hb hc hn
  have hv := obstruction246 hp hb hc hn
  have hw := obstruction254 hp hb hc hn
  by_cases hs : IsSquare (p : ZMod 5)
  · exact sq p hb hp hc hs (h5.resolve_left (not_not.mpr hs)) h53 (h29 hs)
      ⟨x,y,hx,hy,he,hh⟩ hu hv hw
  · obtain ⟨s,t,hr,hpos,habs⟩ := CubePrimeForms.normalized_fifteen p hp (Or.inr hc) hs
    have hg := (CubeSectors.partition_or_sector p hp hb s t hpos habs hr).resolve_left hn
    exact nsq p hb hp hc hs h53 ⟨s,t,hr,hpos,habs,hg⟩ (obstruction2490 hp hb hc hn hs)
      ⟨x,y,hx,hy,he,hh⟩ hu hv hw

end OMA.R_oeis_a375580_R1_H2_R1_H2_R1_H3_R1
