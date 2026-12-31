import OMAReductions.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly

noncomputable section
open Classical Filter Polynomial WeierstrassCurve WeierstrassCurve.Affine
open OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1_H2_R1

namespace KummerDegree

variable {K : Type} [Field K]

open GCDMonoid in
lemma reducePair (a b : K[X]) (hb : b ≠ 0) :
    ∃ u v g : K[X], IsCoprime u v ∧ g ≠ 0 ∧ a = g*u ∧ b = g*v := by
  exact ⟨_, _, gcd a b, isCoprime_div_gcd_div_gcd hb, gcd_ne_zero_of_right hb,
      (EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_right hb) (gcd_dvd_left a b)).symm,
      (EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_right hb) (gcd_dvd_right a b)).symm⟩

variable {E : Affine K}
abbrev EndE (E : Affine K) := E.Point →+ E.Point
def xx (P : E.Point) := P.xRep 0
def yy : E.Point → K
  | .zero => 0
  | .some x y _ => y - E.negY x y

def D (E : Affine K) (x : K) := 4*x^3 + E.b₂*x^2 + 2*E.b₄*x + E.b₆

lemma square {x y : K} (h : E.Nonsingular x y) :
    (y - E.negY x y)^2 = D E x := by
  unfold D negY b₂ b₄ b₆
  linear_combination 4 * ((equation_iff ..).mp h.1)

variable [IsAlgClosed K] [E.IsElliptic] [NeZero (2 : K)]

lemma above (E : Affine K) [E.IsElliptic] (x : K) : ∃ y, E.Nonsingular x y := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (D E x) (show 0 < 2 by decide)
  refine ⟨(u-E.a₁*x-E.a₃)/2, ?_⟩
  rw [← equation_iff_nonsingular, equation_iff]
  unfold D b₂ b₄ b₆ at hu
  have ht : (2 : K) ≠ 0 := NeZero.ne _
  let y := (u-E.a₁*x-E.a₃)/2
  have e : 2*y = u-E.a₁*x-E.a₃ := mul_div_cancel₀ _ ht
  change y^2 + E.a₁*x*y + E.a₃*y = _
  apply mul_left_cancel₀ (mul_ne_zero ht ht)
  linear_combination hu + (2*y+E.a₁*x+E.a₃+u)*e

section Geometry
instance infiniteE : Infinite E.Point := by
  apply Infinite.of_surjective (xx (E := E))
  intro x
  obtain ⟨y,h⟩ := above E x
  exact ⟨.some x y h,rfl⟩

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma av {q : K[X]} (hq : q ≠ 0) :
    ∀ᶠ P : E.Point in cofinite, q.eval (xx P) ≠ 0 :=
  eventually_cofinite.mpr <| ((finite_setOfPred_isRoot hq).preimage'
    (f := xx) (fun x _ => xFiber E x)).subset fun _ h => not_not.mp h

lemma polyEq {q r : K[X]} (h : ∀ᶠ P : E.Point in cofinite, q.eval (xx P) = r.eval (xx P)) :
    q = r := by
  by_contra e
  obtain ⟨P,hp,hn⟩ := (h.and (av (sub_ne_zero.mpr e))).exists
  exact hn (by rw [eval_sub,hp,sub_self])

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma affineEv : ∀ᶠ P : E.Point in cofinite, P ≠ 0 := eventually_cofinite_ne _

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma yySq : ∀ᶠ P : E.Point in cofinite, yy P ^ 2 = D E (xx P) := by
  filter_upwards [affineEv] with P h
  cases P with
  | zero => exact (h rfl).elim
  | some x y k => exact square k

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] in
lemma yyNe : ∀ᶠ P : E.Point in cofinite, yy P ≠ 0 := by
  let q : K[X] := C 4*X^3 + C E.b₂*X^2 + C (2*E.b₄)*X + C E.b₆
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2*2 by ring]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  have hq : q ≠ 0 := by
    intro e
    apply h4
    simpa [q,coeff_X_pow] using congrArg (fun t : K[X] => t.coeff 3) e
  filter_upwards [av hq, yySq] with P hn he h
  apply hn
  simpa [q,D,h] using he.symm

-- Rational expressions on the x-line, with all identities taken off finite sets.
def XR (v : E.Point → K) : Prop :=
  ∃ a b : K[X], b ≠ 0 ∧ ∀ᶠ P in cofinite, v P = a.eval (xx P) / b.eval (xx P)

namespace XR
variable {u v : E.Point → K}

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma cong (h : XR u) (e : ∀ᶠ P in cofinite, u P = v P) : XR v := by
  obtain ⟨a,b,hb,h⟩ := h
  exact ⟨a,b,hb,by filter_upwards [h,e] with P h1 h2 using h2.symm.trans h1⟩

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma const (k : K) : XR (fun _ : E.Point => k) :=
  ⟨C k,1,one_ne_zero,by simp⟩

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma idX : XR (xx (E := E)) := ⟨X,1,one_ne_zero,by simp⟩

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma sub (hu : XR u) (hv : XR v) : XR (fun P => u P - v P) := by
  obtain ⟨a,b,hb,h⟩ := hu
  obtain ⟨c,d,hd,k⟩ := hv
  refine ⟨a*d-b*c,b*d,mul_ne_zero hb hd,?_⟩
  filter_upwards [h,k,av hb,av hd] with P i j s t
  rw [i,j,div_sub_div _ _ s t,eval_sub,eval_mul,eval_mul,eval_mul]

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma neg (hu : XR u) : XR (fun P => -u P) := by simpa using (const 0).sub hu
omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma add (hu : XR u) (hv : XR v) : XR (fun P => u P + v P) := by
  simpa using hu.sub hv.neg

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma mul (hu : XR u) (hv : XR v) : XR (fun P => u P * v P) := by
  obtain ⟨a,b,hb,h⟩ := hu
  obtain ⟨c,d,hd,k⟩ := hv
  refine ⟨a*c,b*d,mul_ne_zero hb hd,?_⟩
  filter_upwards [h,k] with P i j
  rw [i,j,div_mul_div_comm,eval_mul,eval_mul]

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma inv (hu : XR u) : XR (fun P => (u P)⁻¹) := by
  obtain ⟨a,b,hb,h⟩ := hu
  by_cases e : a = 0
  · apply (const 0).cong
    filter_upwards [h] with P i
    simp [i,e]
  refine ⟨b,a,e,?_⟩
  filter_upwards [h] with P i
  rw [i,inv_div]

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma div (hu : XR u) (hv : XR v) : XR (fun P => u P / v P) := by
  simpa only [div_eq_mul_inv] using hu.mul hv.inv

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma pow (hu : XR u) (n : ℕ) : XR (fun P => u P ^ n) := by
  induction n with
  | zero => simpa using (const (E := E) (1 : K))
  | succ n ih => simpa only [pow_succ] using ih.mul hu

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma dich (hu : XR u) (hv : XR v) :
    (∀ᶠ P in cofinite, u P = v P) ∨ (∀ᶠ P in cofinite, u P ≠ v P) := by
  obtain ⟨a,b,hb,h⟩ := hu.sub hv
  by_cases e : a = 0
  · left
    filter_upwards [h] with P i
    simpa [e, sub_eq_zero] using i
  right
  filter_upwards [h,av e,av hb] with P i j k
  apply sub_ne_zero.mp
  rw [i]
  exact div_ne_zero j k

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma disc (hu : XR u) : XR (fun P => D E (u P)) :=
  ((((const 4).mul (hu.pow 3)).add ((const E.b₂).mul (hu.pow 2))).add
    ((const (2*E.b₄)).mul hu)).add (const E.b₆)

end XR

def reg (f : EndE E) : Prop :=
  f = 0 ∨ (∀ᶠ P in cofinite, f P ≠ 0) ∧ XR (fun P => xx (f P)) ∧
    XR (fun P => yy (f P) / yy P)

lemma homEq {f g : EndE E} (h : ∀ᶠ P in cofinite, f P = g P) : f = g := by
  ext Q
  obtain ⟨P,hp,hq⟩ := (h.and ((Equiv.addRight Q).injective.tendsto_cofinite.eventually h)).exists
  change f (P+Q) = g (P+Q) at hq
  rw [map_add,map_add,hp] at hq
  exact add_left_cancel hq

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] in
lemma regId : reg (AddMonoidHom.id E.Point) := by
  refine .inr ⟨affineEv,XR.idX,(XR.const 1).cong ?_⟩
  filter_upwards [yyNe] with P h using (div_self h).symm

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma regNeg {f : EndE E} (h : reg f) : reg (-f) := by
  rcases h with rfl|⟨a,b,c⟩
  · exact .inl neg_zero
  refine .inr ⟨by simpa using a, b.cong ?_, c.neg.cong ?_⟩
  · exact Eventually.of_forall fun P => by simp [xx]
  · refine Eventually.of_forall fun P => ?_
    simp only [AddMonoidHom.neg_apply, ← neg_div]
    cases f P with
    | zero => simp [yy,Point.neg_def,Point.neg]
    | some x y h =>
      simp [yy,Point.neg_some,negY]
      ring

-- A common formula for secants and tangents using Y = 2y + a₁x + a₃.
def line (A B : E.Point) (l : K) : Prop :=
  A+B ≠ 0 ∧ 4 * xx (A+B) = l^2 - E.b₂ - 4*xx A - 4*xx B ∧
  yy (A+B) = -(l*(xx (A+B)-xx A)+yy A)

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma lineSlope {x y z w : K} {h : E.Nonsingular x y} {k : E.Nonsingular z w}
    (hn : ¬ (x = z ∧ y = E.negY z w)) :
    line (.some x y h) (.some z w k) (2*E.slope x z y w + E.a₁) := by
  unfold line
  rw [Point.add_some hn]
  refine ⟨Point.some_ne_zero _,?_,?_⟩ <;>
    simp [xx,yy,addY,negAddY,negY,addX,b₂] <;> ring

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma sec {A B : E.Point} (ha : A ≠ 0) (hb : B ≠ 0) (h : xx A ≠ xx B) :
    line A B ((yy A - yy B)/(xx A - xx B)) := by
  cases A with
  | zero => exact (ha rfl).elim
  | some x y i =>
    cases B with
    | zero => exact (hb rfl).elim
    | some z w j =>
      change x ≠ z at h
      convert lineSlope (h := i) (k := j) (fun a => h a.1) using 1
      change ((y-E.negY x y)-(w-E.negY z w))/(x-z) = _
      rw [slope_of_X_ne h]
      unfold negY
      field_simp; ring

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma tanLine {A : E.Point} (ha : A ≠ 0) (h : yy A ≠ 0) :
    line A A ((6*xx A^2 + E.b₂*xx A + E.b₄)/yy A) := by
  cases A with
  | zero => exact (ha rfl).elim
  | some x y i =>
    change y-E.negY x y ≠ 0 at h
    have hy := sub_ne_zero.mp h
    convert lineSlope (h := i) (k := i) (fun a => hy a.2) using 1
    change (6*x^2 + E.b₂*x + E.b₄)/(y-E.negY x y) = _
    rw [slope_of_Y_ne rfl hy]
    field_simp; simp only [b₂,b₄,negY]; ring

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] in
lemma regLine {f g : EndE E} (a : XR (fun P => xx (f P))) (b : XR (fun P => xx (g P)))
    (c : XR (fun P => yy (f P)/yy P)) {l : E.Point → K}
    (hl : XR l) (h : ∀ᶠ P in cofinite, line (f P) (g P) (l P * yy P)) : reg (f+g) := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2*2 by ring]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  have r : XR (fun P => xx ((f+g) P)) := by
    apply ((((((hl.pow 2).mul XR.idX.disc).sub (XR.const E.b₂)).sub
      ((XR.const 4).mul a)).sub ((XR.const 4).mul b)).div (XR.const 4)).cong
    filter_upwards [h,yySq] with P i j
    rw [AddMonoidHom.add_apply,div_eq_iff h4, mul_comm _ (4 : K),i.2.1,mul_pow,j]
  refine .inr ⟨h.mono fun P i => i.1,r,((hl.mul (r.sub a)).add c).neg.cong ?_⟩
  filter_upwards [h,yyNe] with P i j
  rw [AddMonoidHom.add_apply,i.2.2]
  field_simp


omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma xpm {A B : E.Point} (a : A ≠ 0) (b : B ≠ 0) (h : xx A = xx B) :
    A = B ∨ A = -B := by
  cases A with
  | zero => exact (a rfl).elim
  | some x y i =>
    cases B with
    | zero => exact (b rfl).elim
    | some z w j => exact Point.X_eq_iff.mp h

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma yn (A : E.Point) : yy (-A) = -yy A := by
  cases A with
  | zero => simp [yy,Point.neg_def,Point.neg]
  | some x y h =>
    simp [yy,Point.neg_some,negY]
    ring

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma doubleZero {A : E.Point} (h : yy A = 0) : A+A = 0 := by
  cases A with
  | zero => rfl
  | some x y i => exact Point.add_self_of_Y_eq (sub_eq_zero.mp h)

lemma regAdd {f g : EndE E} (hf : reg f) (hg : reg g) : reg (f+g) := by
  have ff := hf
  have gg := hg
  rcases hf with rfl|⟨af,bf,cf⟩
  · simpa using gg
  rcases hg with rfl|⟨ag,bg,cg⟩
  · simpa using ff
  rcases bf.dich bg with e|e
  · rcases cf.dich cg with u|u
    · have eq : f = g := by
        apply homEq
        filter_upwards [af,ag,e,u,yyNe] with P i j k l m
        have h := (div_left_inj' m).mp l
        rcases xpm i j k with t|t
        · exact t
        rw [t,yn] at h
        have he : yy (g P) = 0 := by
          apply (mul_eq_zero.mp (show 2 * yy (g P) = 0 by linear_combination -h)).resolve_left
          exact NeZero.ne _
        exact t.trans (eq_neg_of_add_eq_zero_left (doubleZero he)).symm
      subst g
      rcases cf.dich (XR.const 0) with v|v
      · left
        apply homEq
        filter_upwards [v,yyNe] with P a b
        exact doubleZero (A := f P) ((div_eq_zero_iff.mp a).resolve_right b)
      apply regLine bf bf cf
        (((((XR.const 6).mul (bf.pow 2)).add ((XR.const E.b₂).mul bf)).add
          (XR.const E.b₄)).div (cf.mul XR.idX.disc))
      filter_upwards [af,v,yyNe,yySq] with P a b c d
      have hn : yy (f P) ≠ 0 := fun h => b (by rw [h,zero_div])
      rw [← d,show yy (f P)/yy P * yy P^2 = yy (f P)*yy P by field_simp]
      rw [div_mul_eq_div_div,div_mul_cancel₀ _ c]
      exact tanLine a hn
    · left
      apply homEq
      filter_upwards [af,ag,e,u] with P a b c d
      rcases xpm a b c with h|h
      · exact (d (by rw [h])).elim
      simp [h]
  · apply regLine bf bg cf ((cf.sub cg).div (bf.sub bg))
    filter_upwards [af,ag,e,yyNe] with P a b c d
    rw [← sub_div, div_right_comm, div_mul_cancel₀ _ d]
    exact sec a b c

lemma regMul {f : EndE E} (h : reg f) (n : ℤ) : reg (n • f) := by
  have aux (m : ℕ) : reg (m • f) := by
    induction m with
    | zero => exact .inl (by simp)
    | succ m ih => rw [succ_nsmul]; exact regAdd ih h
  cases n with
  | ofNat m => simpa using aux m
  | negSucc m =>
    have e : ((m+1 : ℕ) : ℤ) = (m : ℤ) + 1 := by simp
    have h' : reg ((-((m : ℤ) + 1)) • f) := by
      rw [← e]
      simpa only [neg_smul,natCast_zsmul] using regNeg (aux (m+1))
    simpa only [Int.negSucc_eq] using h'

-- Symmetric square coordinates and the quadratic transformation.
def sy {R : Type} [CommRing R] (a b c d : R) : Fin 3 → R :=
  ![a*c,a*d+b*c,b*d]

def trp {R : Type} [CommRing R] (B C D J : R) (v : Fin 3 → R) : Fin 3 → R :=
  ![v 0*v 0-C*v 0*v 2-D*v 1*v 2-J*v 2*v 2,
    2*v 1*v 0+B*v 0*v 2+C*v 1*v 2+D*v 2*v 2,
    v 1*v 1-4*v 0*v 2]

def step (E : Affine K) := trp E.b₂ E.b₄ E.b₆ E.b₈
def sp (P Q : E.Point) := sy (P.xRep 0) (P.xRep 1) (Q.xRep 0) (Q.xRep 1)

omit [IsAlgClosed K] [NeZero (2 : K)] in
lemma syNe {a b c d : K} (h : a ≠ 0 ∨ b ≠ 0) (k : c ≠ 0 ∨ d ≠ 0) :
    sy a b c d ≠ 0 := by
  intro e
  have i := congrFun e 0
  have j := congrFun e 1
  have l := congrFun e 2
  simp [sy] at i j l
  rcases i with rfl|rfl <;> rcases l with rfl|rfl <;> simp_all

omit [IsAlgClosed K] [NeZero (2 : K)] in
lemma stepNe (V : Affine K) [V.IsElliptic] {v : Fin 3 → K} (h : v ≠ 0) :
    step V v ≠ 0 := by
  have e : step V v = fun i => MvPolynomial.eval v (V.addSubMap i) := by
    funext i
    fin_cases i <;> simp [step,trp,addSubMap,sq] <;> ring
  rw [e]
  exact V.addSubMap_ne_zero h

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma stepScale (v w : Fin 3 → K) (r : K) (h : ∀ i, v i = r*w i) (i : Fin 3) :
    step E v i = r^2 * step E w i := by
  fin_cases i <;> simp [step,trp,h] <;> ring

-- The two secant abscissas are the roots of the binary quadratic.
omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] in
lemma secAlg (x z u v r s : K) (hx : x ≠ z)
    (hu : u^2 = D E x) (hv : v^2 = D E z)
    (hr : 4*r = ((u-v)/(x-z))^2-E.b₂-4*x-4*z)
    (hs : 4*s = ((u+v)/(x-z))^2-E.b₂-4*x-4*z) :
    ∀ i, step E (sy x 1 z 1) i = (x-z)^2 * sy r 1 s 1 i := by
  let t := 2*(x+z)*(x*z)+E.b₂*(x*z)+E.b₄*(x+z)+E.b₆
  let w := (x*z)^2-E.b₄*(x*z)-E.b₆*(x+z)-E.b₈
  have h2 : (2 : K) ≠ 0 := NeZero.ne _
  have hn := sub_ne_zero.mpr hx
  rw [div_pow] at hr hs
  have a := (eq_div_iff (pow_ne_zero 2 hn)).mp
    (show 4*r+E.b₂+4*x+4*z = (u-v)^2/(x-z)^2 by linear_combination hr)
  have b := (eq_div_iff (pow_ne_zero 2 hn)).mp
    (show 4*s+E.b₂+4*x+4*z = (u+v)^2/(x-z)^2 by linear_combination hs)
  have e : 2*((x-z)^2*r) = t-u*v := by
    apply mul_left_cancel₀ h2
    unfold t
    unfold D at hu hv
    linear_combination a + hu + hv
  have f : 2*((x-z)^2*s) = t+u*v := by
    apply mul_left_cancel₀ h2
    unfold t
    unfold D at hu hv
    linear_combination b + hu + hv
  have eq : t^2-D E x*D E z = 4*(x-z)^2*w := by
    unfold t w D
    linear_combination (x-z)^2 * E.b_relation
  have pr : w = (x-z)^2*(r*s) := by
    rw [← hu,← hv] at eq
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 h2) (pow_ne_zero 2 hn))
    linear_combination -eq - (2*((x-z)^2*s))*e - (t-u*v)*f
  have su : t = (x-z)^2*(r+s) := by
    apply mul_left_cancel₀ h2
    linear_combination -e - f
  intro i
  fin_cases i <;> simp [step,trp,sy]
  · unfold w at pr
    linear_combination pr
  · unfold t at su
    linear_combination su
  · ring

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] in
lemma tanAlg (x u r : K) (hu : u ≠ 0) (hs : u^2 = D E x)
    (hr : 4*r = ((6*x^2+E.b₂*x+E.b₄)/u)^2-E.b₂-4*x-4*x) :
    ∀ i, step E (sy x 1 x 1) i = u^2 * sy r 1 1 0 i := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne _
  rw [div_pow] at hr
  have a := (eq_div_iff (pow_ne_zero 2 hu)).mp
    (show 4*r+E.b₂+4*x+4*x = (6*x^2+E.b₂*x+E.b₄)^2/u^2 by linear_combination hr)
  unfold D at hs
  intro i
  fin_cases i <;> simp [step,trp,sy]
  · apply mul_left_cancel₀ (mul_ne_zero h2 h2)
    linear_combination -a + (E.b₂+8*x)*hs - E.b_relation
  · linear_combination -hs
  · ring

omit [IsAlgClosed K] in
lemma symLaw (A B : E.Point) : ∃ r : K, r ≠ 0 ∧
    ∀ i, step E (sp A B) i = r * sp (A+B) (A-B) i := by
  by_cases a : A = 0
  · subst A
    refine ⟨1,one_ne_zero,fun i => ?_⟩
    fin_cases i <;> simp [sp,step,trp,sy]
    all_goals ring
  by_cases b : B = 0
  · subst B
    refine ⟨1,one_ne_zero,fun i => ?_⟩
    fin_cases i <;> simp [sp,step,trp,sy]
    all_goals ring
  cases A with
  | zero => exact (a rfl).elim
  | some x y h =>
    cases B with
    | zero => exact (b rfl).elim
    | some z w k =>
      let P := Point.some x y h
      let Q := Point.some z w k
      by_cases e : x = z
      · have dbl : ∃ r : K, r ≠ 0 ∧ ∀ i, step E (sp P P) i = r * sp (P+P) 0 i := by
          by_cases v : yy P = 0
          · rw [doubleZero v]
            have u : step E (sp P P) 1 = 0 := by
              have s : yy P^2 = D E x := square h
              rw [v] at s
              simp [P,sp,step,trp,sy]
              unfold D at s
              linear_combination -s
            have t : step E (sp P P) 2 = 0 := by simp [P,sp,step,trp,sy]; ring
            refine ⟨step E (sp P P) 0,?_,?_⟩
            · intro c
              apply stepNe E (v := sp P P) (syNe (.inr one_ne_zero) (.inr one_ne_zero))
              funext i
              fin_cases i <;> first | exact c | exact u | exact t
            · intro i
              fin_cases i <;> simp [sp,sy] at u t ⊢ <;> assumption
          obtain ⟨hn,hr,_⟩ := tanLine a v
          refine ⟨_,pow_ne_zero 2 v,?_⟩
          have l := tanAlg x (yy P) (xx (P+P)) v (square h) hr
          have one : (P+P).xRep 1 = 1 := by
            have h1 (T : E.Point) (ht : T ≠ 0) : T.xRep 1 = 1 := by
              cases T with
              | zero => exact (ht rfl).elim
              | some => rfl
            exact h1 _ hn
          unfold sp
          rw [one]
          exact l
        obtain ⟨r,n,l⟩ := dbl
        rcases (Point.X_eq_iff (h₁ := h) (h₂ := k)).mp e with eq|eq
        · rw [← eq,sub_self]
          exact ⟨r,n,l⟩
        · have eq' : Q = -P := by rw [show P = -Q from eq,neg_neg]
          change ∃ r : K, r ≠ 0 ∧ ∀ i, step E (sp P Q) i = r * sp (P+Q) (P-Q) i
          rw [eq',add_neg_cancel,sub_neg_eq_add]
          have c : sp 0 (P+P) = sp (P+P) 0 := by
            funext i
            fin_cases i <;> simp [sp,sy]
          rw [c,show sp P (-P) = sp P P by simp [sp]]
          exact ⟨r,n,l⟩
      have i := sec a b (show xx P ≠ xx Q from e)
      have j := sec a (neg_ne_zero.mpr b) (by simp only [xx,Point.xRep_neg]; exact e)
      have jx : xx (-Point.some z w k) = xx (Point.some z w k) := by simp [xx]
      rw [yn,sub_neg_eq_add,jx] at j
      have one (T : E.Point) (ht : T ≠ 0) : T.xRep 1 = 1 := by
        cases T with
        | zero => exact (ht rfl).elim
        | some => rfl
      refine ⟨_,pow_ne_zero 2 (sub_ne_zero.mpr e),?_⟩
      have hP0 : (Point.some x y h).xRep 0 = x := rfl
      have hP1 : (Point.some x y h).xRep 1 = 1 := rfl
      have hQ0 : (Point.some z w k).xRep 0 = z := rfl
      have hQ1 : (Point.some z w k).xRep 1 = 1 := rfl
      have hPQ1 : (Point.some x y h + Point.some z w k).xRep 1 = 1 := one _ i.1
      have hPQm1 : (Point.some x y h + -Point.some z w k).xRep 1 = 1 := one _ j.1
      have t := secAlg x z (yy P) (yy Q) (xx (P+Q)) (xx (P + -Q)) e
        (square h) (square k) i.2.1 j.2.1
      simpa only [sp, P, Q, xx, hP0, hP1, hQ0, hQ1, hPQ1, hPQm1, sub_eq_add_neg] using t

end Geometry

-- A polynomial vector without a base point is unique up to constant scale.
def clean (v : Fin 3 → K[X]) : Prop :=
  ∀ x : K, (fun i => (v i).eval x) ≠ 0

omit [NeZero (2 : K)] in
lemma proportional {v w : Fin 3 → K[X]} (hv : clean v) (hw : clean w)
    (e : ∀ i j, v i * w j = w i * v j) :
    ∃ c : K, c ≠ 0 ∧ ∀ i, v i = C c * w i := by
  have aux {z : Fin 3 → K[X]} (h : clean z) {d : K[X]} (hd : ∀ i, d ∣ z i) :
      d = C (d.coeff 0) := by
    apply eq_C_of_natDegree_eq_zero
    by_contra t
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root d (by
      intro e
      exact t (natDegree_eq_of_degree_eq_some (n := 0) (by simpa using e)))
    apply h x
    funext i
    obtain ⟨r,hr⟩ := hd i
    rw [hr,eval_mul,show d.eval x = 0 from hx,zero_mul]; rfl
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! t
    exact hw 0 (by funext i; simp [t])
  obtain ⟨a,b,g,h,ng,u,t⟩ := reducePair (v j) (w j) hj
  have eq (i) : v i * b = w i * a := by
    apply mul_left_cancel₀ ng
    rw [mul_left_comm,← t,e,mul_left_comm g,← u]
  have eb := aux hw (d := b) fun i => h.symm.dvd_of_dvd_mul_right
    (show b ∣ w i * a by rw [← eq]; exact dvd_mul_left ..)
  have ea := aux hv (d := a) fun i => h.dvd_of_dvd_mul_right
    (show a ∣ v i * b by rw [eq]; exact dvd_mul_left ..)
  have nb : b.coeff 0 ≠ 0 := fun k => hj (by rw [t,eb,k,map_zero,mul_zero])
  have na : a.coeff 0 ≠ 0 := by
    intro k
    apply hv 0
    funext i
    have l := eq i
    rw [ea,k,map_zero,mul_zero,eb] at l
    rw [(mul_eq_zero.mp l).resolve_right (C_ne_zero.mpr nb),eval_zero]; rfl
  refine ⟨_,div_ne_zero na nb,fun i => ?_⟩
  apply mul_right_cancel₀ (C_ne_zero.mpr nb)
  have l := eq i
  rw [ea,eb] at l
  rw [l,mul_right_comm,← map_mul,div_mul_cancel₀ _ nb,mul_comm]

def lead (f : K[X]) (d : ℕ) (x : K) := f.natDegree ≤ d ∧ f.coeff d = x
namespace lead
variable {f g : K[X]} {d e : ℕ} {x y : K}
omit [IsAlgClosed K] [NeZero (2 : K)] in
lemma mul (a : lead f d x) (b : lead g e y) : lead (f*g) (d+e) (x*y) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add a.1 b.1),
    by rw [coeff_mul_add_eq_of_natDegree_le a.1 b.1,a.2,b.2]⟩
omit [IsAlgClosed K] [NeZero (2 : K)] in
lemma add (a : lead f d x) (b : lead g d y) : lead (f+g) d (x+y) :=
  ⟨natDegree_add_le .. |>.trans (max_le a.1 b.1),by rw [coeff_add,a.2,b.2]⟩
omit [IsAlgClosed K] [NeZero (2 : K)] in
lemma sub (a : lead f d x) (b : lead g d y) : lead (f-g) d (x-y) :=
  ⟨(natDegree_sub_le ..).trans (max_le a.1 b.1),by rw [coeff_sub,a.2,b.2]⟩
omit [IsAlgClosed K] [NeZero (2 : K)] in
lemma scale (c : K) (a : lead f d x) : lead (C c*f) d (c*x) :=
  ⟨(natDegree_C_mul_le ..).trans a.1,by rw [coeff_C_mul,a.2]⟩
end lead

def topV (v : Fin 3 → K[X]) (d : ℕ) (t : Fin 3 → K) :=
  t ≠ 0 ∧ ∀ i, lead (v i) d (t i)

omit [IsAlgClosed K] [NeZero (2 : K)] in
lemma topV.compare {v w : Fin 3 → K[X]} {d e : ℕ} {s t : Fin 3 → K}
    (h : topV v d s) (k : topV w e t) {c : K} (hc : c ≠ 0)
    (eq : ∀ i, v i = C c * w i) :
    d = e ∧ ∀ i, s i = c*t i := by
  have le : d ≤ e := by
    by_contra! lt
    apply h.1
    funext i
    rw [← (h.2 i).2,eq,coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (lead.scale c (k.2 i)).1 lt)]; rfl
  have ge : e ≤ d := by
    by_contra! lt
    apply k.1
    funext i
    have a := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h.2 i).1 lt)
    rw [eq,coeff_C_mul,(k.2 i).2] at a
    exact (mul_eq_zero.mp a).resolve_left hc
  obtain rfl := le_antisymm le ge
  exact ⟨rfl,fun i => by rw [← (h.2 i).2,eq,coeff_C_mul,(k.2 i).2]⟩

def st (E : Affine K) := trp (C E.b₂) (C E.b₄) (C E.b₆) (C E.b₈)

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma evalSt (v : Fin 3 → K[X]) (x : K) (i : Fin 3) :
    (st E v i).eval x = step E (fun j => (v j).eval x) i := by
  fin_cases i <;> simp [st,step,trp]

omit [IsAlgClosed K] [NeZero (2 : K)] in
lemma topSt {v : Fin 3 → K[X]} {d : ℕ} {s : Fin 3 → K} (h : topV v d s) :
    topV (st E v) (d+d) (step E s) := by
  refine ⟨stepNe E h.1,?_⟩
  have a := h.2 0
  have b := h.2 1
  have c := h.2 2
  intro i
  fin_cases i
  · exact (((a.mul a).sub ((a.scale E.b₄).mul c)).sub
      ((b.scale E.b₆).mul c)).sub ((c.scale E.b₈).mul c)
  · simpa only [map_ofNat] using! ((((b.scale 2).mul a).add ((a.scale E.b₂).mul c)).add
      ((b.scale E.b₄).mul c)).add ((c.scale E.b₆).mul c)
  · simpa only [map_ofNat] using! (b.mul b).sub ((a.scale 4).mul c)

structure Rep (f : EndE E) where
  a : K[X]
  b : K[X]
  cop : IsCoprime a b
  val : ∀ᶠ P in cofinite, ∃ c : K, c ≠ 0 ∧
    a.eval (xx P) = c*(f P).xRep 0 ∧ b.eval (xx P) = c*(f P).xRep 1

namespace Rep
variable {f g : EndE E}

def ht (r : Rep f) := max r.a.natDegree r.b.natDegree
def l (r : Rep f) := r.a.coeff r.ht
def m (r : Rep f) := r.b.coeff r.ht

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma nz (r : Rep f) (x : K) : r.a.eval x ≠ 0 ∨ r.b.eval x ≠ 0 := by
  obtain ⟨u,v,h⟩ := r.cop
  by_contra! a
  have := congrArg (eval x) h
  simp [a.1,a.2] at this

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma tops (r : Rep f) : r.l ≠ 0 ∨ r.m ≠ 0 := by
  by_cases h : r.a = 0
  · have hb : r.b ≠ 0 := fun e => by simpa [h,e] using r.nz 0
    right
    simpa [m,ht,h] using leadingCoeff_ne_zero.mpr hb
  by_cases e : r.b.natDegree ≤ r.a.natDegree
  · left
    unfold l ht
    rw [max_eq_left e,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr h
  have hb : r.b ≠ 0 := fun k => e (by simp [k])
  right
  unfold m ht
  rw [max_eq_right (le_of_not_ge e),coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hb

def vec (r : Rep f) (s : Rep g) := sy r.a r.b s.a s.b
def vt (r : Rep f) (s : Rep g) := sy r.l r.m s.l s.m

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma good (r : Rep f) (s : Rep g) : clean (r.vec s) := by
  intro x
  convert syNe (r.nz x) (s.nz x) using 1
  funext i
  fin_cases i <;> simp [vec,sy]

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma height (r : Rep f) (s : Rep g) : topV (r.vec s) (r.ht+s.ht) (r.vt s) := by
  have a : lead r.a r.ht r.l := ⟨le_max_left ..,rfl⟩
  have b : lead r.b r.ht r.m := ⟨le_max_right ..,rfl⟩
  have c : lead s.a s.ht s.l := ⟨le_max_left ..,rfl⟩
  have d : lead s.b s.ht s.m := ⟨le_max_right ..,rfl⟩
  refine ⟨syNe r.tops s.tops,fun i => ?_⟩
  fin_cases i
  · exact a.mul c
  · exact (a.mul d).add (b.mul c)
  · exact b.mul d

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma atVec (r : Rep f) (s : Rep g) : ∀ᶠ P in cofinite,
    ∃ c : K, c ≠ 0 ∧ ∀ i, (r.vec s i).eval (xx P) = c * sp (f P) (g P) i := by
  filter_upwards [r.val,s.val] with P u v
  obtain ⟨a,ha,i,j⟩ := u
  obtain ⟨b,hb,k,l⟩ := v
  refine ⟨_,mul_ne_zero ha hb,fun n => ?_⟩
  fin_cases n <;> simp [vec,sy,sp,i,j,k,l] <;> ring

lemma transform (r : Rep f) (s : Rep g) (u : Rep (f+g)) (v : Rep (f-g)) :
    ∃ c : K, c ≠ 0 ∧ ∀ i, st E (r.vec s) i = C c * u.vec v i := by
  refine proportional ?_ (u.good v) ?_
  · intro x
    simp only [evalSt]
    exact stepNe E (r.good s x)
  · intro i j
    apply polyEq (E := E)
    filter_upwards [r.atVec s,u.atVec v] with P a b
    obtain ⟨x,_,h⟩ := a
    obtain ⟨y,_,k⟩ := b
    obtain ⟨z,_,w⟩ := symLaw (f P) (g P)
    rw [eval_mul,eval_mul,evalSt,evalSt,stepScale _ _ _ h,stepScale _ _ _ h,k,k,w,w,
      AddMonoidHom.add_apply,AddMonoidHom.sub_apply]
    ring

lemma para (r : Rep f) (s : Rep g) (u : Rep (f+g)) (v : Rep (f-g)) :
    u.ht+v.ht = (r.ht+s.ht)+(r.ht+s.ht) := by
  obtain ⟨_,h,e⟩ := r.transform s u v
  exact ((topSt (E := E) (r.height s)).compare (u.height v) h e).1.symm

def ident : Rep (AddMonoidHom.id E.Point) where
  a := X
  b := 1
  cop := isCoprime_one_right
  val := by
    filter_upwards [affineEv] with P h
    cases P with
    | zero => exact (h rfl).elim
    | some x y k => exact ⟨1,one_ne_zero,by simp [xx],by simp⟩

def nil : Rep (0 : EndE E) where
  a := 1
  b := 0
  cop := isCoprime_one_left
  val := Eventually.of_forall fun _ => ⟨1,one_ne_zero,by simp,by simp⟩

lemma unique (r s : Rep f) : r.ht = s.ht := by
  let z := nil (E := E)
  have e : ∀ i j, r.vec z i * s.vec z j = s.vec z i * r.vec z j := by
    intro i j
    apply polyEq (E := E)
    filter_upwards [r.atVec z,s.atVec z] with P a b
    obtain ⟨x,_,h⟩ := a
    obtain ⟨y,_,k⟩ := b
    rw [eval_mul,eval_mul,h,h,k,k]
    ring
  obtain ⟨_,h,k⟩ := proportional (r.good z) (s.good z) e
  exact Nat.add_right_cancel ((r.height z).compare (s.height z) h k).1

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma existsRep (hf : reg f) : Nonempty (Rep f) := by
  rcases hf with rfl|⟨h,⟨a,b,hb,e⟩,_⟩
  · exact ⟨nil⟩
  obtain ⟨u,v,g,c,n,rfl,rfl⟩ := reducePair a b hb
  have hv := (mul_ne_zero_iff.mp hb).2
  refine ⟨⟨u,v,c,?_⟩⟩
  filter_upwards [h,e,av n,av hv] with P i j k l
  rw [eval_mul,eval_mul,mul_div_mul_left _ _ k] at j
  refine ⟨_,l,?_,?_⟩
  · change _ = _ * xx (f P)
    rw [j,mul_div_cancel₀ _ l]
  · cases t : f P with
    | zero => exact (i t).elim
    | some => simp

end Rep

def deg (f : EndE E) : ℤ :=
  if h : Nonempty (Rep f) then (Classical.choice h).ht else 0

section Degree
variable {f g : EndE E}

lemma Rep.degree (r : Rep f) : deg f = r.ht := by
  rw [deg,dif_pos (show Nonempty (Rep f) from ⟨r⟩)]
  exact congrArg Nat.cast (Rep.unique _ r)

lemma deg0 : deg (0 : EndE E) = 0 := by rw [Rep.nil.degree]; simp [Rep.ht,Rep.nil]
lemma deg1 : deg (AddMonoidHom.id E.Point) = 1 := by
  rw [Rep.ident.degree]
  simp [Rep.ht,Rep.ident]

lemma quad (a : reg f) (b : reg g) :
    deg (f+g) + deg (f-g) = 2*deg f + 2*deg g := by
  obtain ⟨r⟩ := Rep.existsRep a
  obtain ⟨s⟩ := Rep.existsRep b
  obtain ⟨u⟩ := Rep.existsRep (regAdd a b)
  obtain ⟨v⟩ := Rep.existsRep (show reg (f-g) by rw [sub_eq_add_neg]; exact regAdd a (regNeg b))
  rw [u.degree,v.degree,r.degree,s.degree]
  have h := r.para s u v
  omega

lemma degZero (h : reg f) (e : deg f = 0) : f = 0 := by
  obtain ⟨r⟩ := Rep.existsRep h
  rw [r.degree,Nat.cast_eq_zero,Rep.ht] at e
  have a := eq_C_of_natDegree_eq_zero (show r.a.natDegree = 0 by omega)
  have b := eq_C_of_natDegree_eq_zero (show r.b.natDegree = 0 by omega)
  by_contra n
  have v : ∀ᶠ P in cofinite, xx (f P) = r.a.coeff 0 / r.b.coeff 0 := by
    filter_upwards [r.val,(h.resolve_left n).1] with P u t
    obtain ⟨c,hc,i,j⟩ := u
    rw [a,eval_C] at i
    rw [b,eval_C] at j
    rw [i,j]
    cases l : f P with
    | zero => exact (t l).elim
    | some => simp [xx,hc]
  -- A homomorphism with a finite image on a cofinite set must have a large kernel.
  let S := {T : E.Point | xx T = r.a.coeff 0 / r.b.coeff 0}
  have fs : S.Finite := xFiber E _
  have hn := (h.resolve_left n).1
  have ex : ∀ᶠ Q in cofinite, ∀ T : S, ∀ R : E.Point, f R = T → f Q ≠ T := by
    let : Finite S := fs.to_subtype
    apply eventually_all.mpr
    intro T
    by_cases u : ∃ R, f R = T
    · obtain ⟨R,k⟩ := u
      filter_upwards [(Equiv.addRight (-R)).injective.tendsto_cofinite.eventually hn] with Q m _ _
      change f (Q + -R) ≠ 0 at m
      rw [map_add,map_neg,k,← sub_eq_add_neg] at m
      exact sub_ne_zero.mp m
    exact Eventually.of_forall fun _ R hr => (u ⟨R,hr⟩).elim
  obtain ⟨Q,j,k⟩ := (v.and ex).exists
  exact k ⟨_,j⟩ Q rfl rfl

lemma regSub (a : reg f) (b : reg g) : reg (f-g) := by
  rw [sub_eq_add_neg]
  exact regAdd a (regNeg b)

-- Quadratic interpolation along an integral line of endomorphisms.
lemma along (a : reg f) (b : reg g) (n : ℤ) :
    deg (f - n • g) = deg f - n*(deg f + deg g - deg (f-g)) + n^2 * deg g := by
  let U (k : ℤ) := deg (f-k • g)
  let V (k : ℤ) := deg f - k*(deg f + deg g - deg (f-g)) + k^2 * deg g
  have recu (k : ℤ) : U (k+1) + U (k-1) = 2*U k + 2*deg g := by
    have q := quad (regSub a (regMul b k)) b
    unfold U
    rw [show f-(k+1) • g = f-k • g-g by module,
      show f-(k-1) • g = f-k • g+g by module,add_comm]
    exact q
  have recv (k : ℤ) : V (k+1) + V (k-1) = 2*V k + 2*deg g := by unfold V; ring
  have pair (k : ℤ) : U k = V k ∧ U (k+1) = V (k+1) := by
    induction k using Int.induction_on with
    | zero => simp [U,V]; ring
    | succ k ih =>
      have l := recu ((k : ℤ)+1)
      have r := recv ((k : ℤ)+1)
      rw [add_sub_cancel_right] at l r
      exact ⟨ih.2,by linarith only [ih.1,ih.2,l,r]⟩
    | pred k ih =>
      have l := recu (-(k : ℤ))
      have r := recv (-(k : ℤ))
      rw [sub_add_cancel]
      exact ⟨by linarith only [ih.1,ih.2,l,r],ih.1⟩
  exact (pair n).1

lemma multDeg (a : reg f) (n : ℤ) : deg (n • f) = n^2*deg f := by
  have h := along (f := 0) (.inl rfl) a (-n)
  have t := quad (f := 0) (.inl rfl) a
  simp only [deg0,zero_add,zero_sub,neg_smul,neg_neg] at t h
  rw [show deg (-f) = deg f by linarith] at h
  linear_combination h

end Degree

omit [IsAlgClosed K] [NeZero (2 : K)] in
lemma castDeg {a : K[X]} (h : derivative a = 0) : (a.natDegree : K) = 0 := by
  by_cases e : a.natDegree = 0
  · simp [e]
  have n : a ≠ 0 := by rintro rfl; simp at e
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero e
  have c := coeff_derivative a m
  have hm' : m + 1 = a.natDegree := by omega
  rw [h,coeff_zero,hm',coeff_natDegree] at c
  have hc : (m : K) + 1 = 0 :=
    (mul_eq_zero.mp c.symm).resolve_left (leadingCoeff_ne_zero.mpr n)
  have h2 : ((m+1 : ℕ) : K) = 0 := by push_cast; exact hc
  rwa [hm'] at h2

omit [IsAlgClosed K] [NeZero (2 : K)] in
lemma avoidLinear {a b : K} (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ w : K in cofinite, a-w*b ≠ 0 := by
  by_cases e : b = 0
  · simp [e,h.resolve_right (not_not.mpr e)]
  filter_upwards [eventually_cofinite_ne (a/b)] with w k j
  exact k ((eq_div_iff e).mpr (sub_eq_zero.mp j).symm)

section Counting
variable {f : EndE E}

omit [WeierstrassCurve.IsElliptic E] [NeZero (2 : K)] in
lemma Rep.fibres (r : Rep f) (pos : 0 < r.ht)
    (sep : (r.ht : K) ≠ 0 ∨ r.a.natDegree = r.b.natDegree + 1) :
    ∀ᶠ w : K in cofinite,
      let p := r.a - C w * r.b
      p ≠ 0 ∧ p.roots.toFinset.card = r.ht := by
  let q := derivative r.a * r.b - derivative r.b * r.a
  have nq : q ≠ 0 := by
    intro k
    have e := sub_eq_zero.mp k
    have a := castDeg (a := r.a) (dvd_derivative_iff.mp
      (r.cop.dvd_of_dvd_mul_right (by rw [e]; exact dvd_mul_left ..)))
    have b := castDeg (a := r.b) (dvd_derivative_iff.mp
      (r.cop.symm.dvd_of_dvd_mul_right (by rw [← e]; exact dvd_mul_left ..)))
    rcases sep with t|t
    · apply t
      unfold Rep.ht
      rcases le_total r.a.natDegree r.b.natDegree with l|l
      · rwa [max_eq_right l]
      · rwa [max_eq_left l]
    rw [t,Nat.cast_add,b,Nat.cast_one,zero_add] at a
    exact one_ne_zero a
  have fin := finite_setOfPred_isRoot nq
  let S := {x : K | q.IsRoot x}
  let : Finite S := fin.to_subtype
  have ev : ∀ᶠ w : K in cofinite, ∀ x : S,
      r.a.eval (x : K) - w*r.b.eval (x : K) ≠ 0 :=
    eventually_all.mpr fun x => avoidLinear (r.nz (x : K))
  filter_upwards [ev,avoidLinear r.tops] with w h t
  let p := r.a - C w * r.b
  have d : p.natDegree = r.ht := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact (natDegree_sub_le ..).trans (max_le (le_max_left ..)
        ((natDegree_C_mul_le ..).trans (le_max_right ..)))
    · rw [coeff_sub,coeff_C_mul]
      exact t
  have pn : p ≠ 0 := by intro l; rw [l,natDegree_zero] at d; omega
  have s : p.Separable := by
    have hc : IsCoprime p (derivative p) ↔
        ∀ a : K, aeval a p ≠ 0 ∨ aeval a (derivative p) ≠ 0 :=
      Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) (K := K) p (derivative p)
    rw [separable_def, hc]
    intro x
    simp only [coe_aeval_eq_eval]
    by_contra! z
    have qx : q.IsRoot x := by
      have g : q = derivative p*r.b - derivative r.b*p := by
        simp [q,p,derivative_sub,derivative_mul]; ring
      rw [IsRoot.def,g,eval_sub,eval_mul,eval_mul,z.1,z.2]
      ring
    exact h ⟨x,qx⟩ (by simpa [p] using z.1)
  refine ⟨pn,?_⟩
  change p.roots.toFinset.card = _
  rw [Multiset.toFinset_card_of_nodup (nodup_roots s),
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots,d]

lemma Rep.count (r : Rep f) (pos : 0 < r.ht)
    (sep : (r.ht : K) ≠ 0 ∨ r.a.natDegree = r.b.natDegree + 1) :
    Nat.card f.ker = r.ht ∧ Function.Surjective f := by
  have ev := r.val.and (affineEv (E := E))
  let bad := {P : E.Point | ¬ (∃ c : K, c ≠ 0 ∧ r.a.eval (xx P) = c*(f P).xRep 0 ∧
    r.b.eval (xx P) = c*(f P).xRep 1) ∨ P = 0}
  have fin : bad.Finite := by
    apply (eventually_cofinite.mp ev).subset
    exact fun P h k => h.elim (fun n => n k.1) k.2
  have avoid (u : E.Point → K) : ∀ᶠ Q : E.Point in cofinite, xx Q ∉ u '' bad :=
    eventually_cofinite.mpr <| ((fin.image u).preimage' (f := xx)
      (fun x _ => xFiber E x)).subset fun _ h => not_not.mp h
  have avoidRoots : ∀ᶠ Q : E.Point in cofinite,
      ∀ P ∈ bad, r.a.eval (xx P)-xx Q*r.b.eval (xx P) ≠ 0 := by
    have ht : Tendsto (xx (E := E)) cofinite cofinite := by
      intro s hs
      exact ((show (sᶜ : Set K).Finite from hs).preimage' (f := xx)
        (fun x _ => xFiber E x))
    let : Finite bad := fin.to_subtype
    have j : ∀ᶠ Q : E.Point in cofinite, ∀ P : bad,
        r.a.eval (xx P.val)-xx Q*r.b.eval (xx P.val) ≠ 0 :=
      eventually_all.mpr fun P => ht.eventually (avoidLinear (r.nz _))
    exact j.mono fun _ k P h => k ⟨P,h⟩
  have ht : Tendsto (xx (E := E)) cofinite cofinite := by
    intro s hs
    exact ((show (sᶜ : Set K).Finite from hs).preimage' (f := xx)
      (fun x _ => xFiber E x))
  have many : ∀ᶠ Q : E.Point in cofinite, Nat.card {P // f P = Q} = r.ht := by
    filter_upwards [ht.eventually (r.fibres pos sep),avoid (xx ∘ f),avoidRoots,yyNe,affineEv]
      with Q h u v t n
    let p := r.a - C (xx Q)*r.b
    have hn : p ≠ 0 := h.1
    have mem (x : K) : x ∈ p.roots.toFinset ↔ r.a.eval x-xx Q*r.b.eval x = 0 := by
      rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def]
      simp [p]
    have valid (P : E.Point) (hp : P ∉ bad) : f P ≠ 0 →
        (xx P ∈ p.roots.toFinset ↔ xx (f P) = xx Q) := by
      intro i
      obtain ⟨c,hc,a,b⟩ := not_not.mp (fun z => hp (Or.inl z))
      rw [mem,a,b]
      have l : (f P).xRep 1 = 1 := by
        cases k : f P with
        | zero => exact (i k).elim
        | some => rfl
      rw [l,mul_one,mul_comm (xx Q),← mul_sub,mul_eq_zero,or_iff_right hc,sub_eq_zero]; rfl
    have good (P : E.Point) (hp : f P = Q) : P ∉ bad :=
      fun z => u ⟨P,z,congrArg xx hp⟩
    let m : {P // f P = Q} → ↥(p.roots.toFinset) := fun P =>
      ⟨xx P.val,(valid P.val (good _ P.property) (by rw [P.property]; exact n)).mpr (congrArg xx P.property)⟩
    have inj : Function.Injective m := by
      intro A B e
      have i : A.val ≠ 0 := fun k => good _ A.property (Or.inr k)
      have j : B.val ≠ 0 := fun k => good _ B.property (Or.inr k)
      rcases xpm i j (congrArg Subtype.val e) with l|l
      · exact Subtype.ext l
      have z := A.property
      rw [l,map_neg,B.property] at z
      have y := congrArg yy z
      rw [yn] at y
      exact (t ((mul_eq_zero.mp (show 2*yy Q = 0 by linear_combination -y)).resolve_left
        (NeZero.ne _))).elim
    have sur : Function.Surjective m := by
      rintro ⟨x,hx⟩
      obtain ⟨y,k⟩ := above E x
      let P := Point.some x y k
      have j : P ∉ bad := fun z => v P z ((mem x).mp hx)
      have i : f P ≠ 0 := by
        intro e
        obtain ⟨c,hc,a,b⟩ := not_not.mp (fun z => j (Or.inl z))
        have l := (mem (xx P)).mp hx
        rw [a,b,e] at l
        simp [hc] at l
      rcases xpm i n ((valid P j i).mp hx) with l|l
      · exact ⟨⟨P,l⟩,Subtype.ext rfl⟩
      exact ⟨⟨-P,by rw [map_neg,l,neg_neg]⟩,Subtype.ext (by
        change xx (-P) = x
        rw [xx,Point.xRep_neg]
        rfl)⟩
    rw [Nat.card_congr (Equiv.ofBijective m ⟨inj,sur⟩),Nat.card_eq_fintype_card,Fintype.card_coe]
    exact h.2
  have hit : ∀ᶠ Q in cofinite, ∃ P, f P = Q := by
    filter_upwards [many] with Q e
    obtain ⟨⟨P,hp⟩⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card {P // f P = Q} by omega)).1
    exact ⟨P,hp⟩
  refine ⟨?_,?_⟩
  · obtain ⟨Q,h⟩ := many.exists
    obtain ⟨T,t⟩ := (show ∃ T, f T = Q from by
      obtain ⟨P,⟨X,hx⟩,Y,hy⟩ := (hit.and ((Equiv.addRight Q).injective.tendsto_cofinite.eventually hit)).exists
      exact ⟨Y-X,by rw [map_sub,hy,hx]; change (P+Q)-P = Q; abel⟩)
    let e : f.ker ≃ {P // f P = Q} :=
      { toFun := fun P => ⟨P.val+T,by rw [map_add,show f P.val = 0 from P.property,t,zero_add]⟩
        invFun := fun P => ⟨P.val-T,show f (P.val-T) = 0 by rw [map_sub,P.property,t,sub_self]⟩
        left_inv := fun _ => Subtype.ext (add_sub_cancel_right ..)
        right_inv := fun _ => Subtype.ext (sub_add_cancel ..) }
    exact (Nat.card_congr e).trans h
  · intro Q
    obtain ⟨P,⟨X,hx⟩,Y,hy⟩ := (hit.and ((Equiv.addRight Q).injective.tendsto_cofinite.eventually hit)).exists
    exact ⟨Y-X,by rw [map_sub,hy,hx]; change (P+Q)-P = Q; abel⟩

end Counting

-- Frobenius has abscissa X^q. The two adjacent maps each have
-- a numerator of degree exactly one more than the denominator.
section Power
variable {f : EndE E} {q : ℕ}

def Powers (f : EndE E) (q : ℕ) := (∀ P, f P ≠ 0 ↔ P ≠ 0) ∧ ∀ P, xx (f P) = xx P ^ q

def powRep (h : Powers f q) : Rep f where
  a := X^q
  b := 1
  cop := isCoprime_one_right
  val := by
    filter_upwards [affineEv] with P i
    have n := (h.1 P).mpr i
    refine ⟨1,one_ne_zero,?_,?_⟩
    · rw [eval_pow,eval_X,one_mul]
      exact (h.2 P).symm
    · cases e : f P with
      | zero => exact (n e).elim
      | some => simp

lemma powerDeg (h : Powers f q) : deg f = q := by
  rw [(powRep h).degree]
  simp [powRep,Rep.ht]

lemma adjacent (h : Powers f q) (hq : 1 < q) (hf : reg f) :
    let I := AddMonoidHom.id E.Point
    ((Nat.card (f+I).ker : ℤ) = deg (f+I) ∧ Function.Surjective (f+I)) ∧
    ((Nat.card (f-I).ker : ℤ) = deg (f-I) ∧ Function.Surjective (f-I)) := by
  intro I
  let r := powRep h
  let s := Rep.ident (E := E)
  obtain ⟨u⟩ := Rep.existsRep (regAdd hf regId)
  obtain ⟨v⟩ := Rep.existsRep (regSub hf regId)
  obtain ⟨c,nc,t⟩ := r.transform s u v
  have top := (topSt (E := E) (r.height s)).compare (u.height v) nc t
  have a : r.ht = q := by simp [r,powRep,Rep.ht]
  have b : s.ht = 1 := by simp [s,Rep.ident,Rep.ht]
  have ar : r.m = 0 := by rw [Rep.m,a]; simp [r,powRep,coeff_one,show q ≠ 0 by omega]
  have bs : s.m = 0 := by rw [Rep.m,b]; simp [s,Rep.ident,coeff_one]
  have e : u.m * v.m = 0 := by
    exact (mul_eq_zero.mp (show c * (u.m * v.m) = 0 from
      (top.2 2).symm.trans (by simp [step,trp,Rep.vt,sy,ar,bs]))).resolve_left nc
  have j : u.l*v.m + u.m*v.l = 0 := by
    exact (mul_eq_zero.mp (show c * (u.l*v.m + u.m*v.l) = 0 from
      (top.2 1).symm.trans (by simp [step,trp,Rep.vt,sy,ar,bs]))).resolve_left nc
  have z : u.m = 0 ∧ v.m = 0 := by
    have uu := u.tops
    have vv := v.tops
    rcases mul_eq_zero.mp e with e|e
    · rw [e,zero_mul,add_zero] at j
      exact ⟨e,(mul_eq_zero.mp j).resolve_left (uu.resolve_right (not_not.mpr e))⟩
    · rw [e,mul_zero,zero_add] at j
      exact ⟨(mul_eq_zero.mp j).resolve_right (vv.resolve_right (not_not.mpr e)),e⟩
  have bound {g : EndE E} (w : Rep g) (m : w.m = 0) (nb : w.b ≠ 0) :
      w.b.natDegree < w.ht ∧ w.a.natDegree = w.ht := by
    have lt : w.b.natDegree < w.ht := by
      by_contra! le
      have k := le_antisymm le (show w.b.natDegree ≤ w.ht from le_max_right ..)
      unfold Rep.m at m
      rw [k,coeff_natDegree] at m
      exact leadingCoeff_ne_zero.mpr nb m
    exact ⟨lt,by unfold Rep.ht at lt ⊢; omega⟩
  have d : (X^q-X : K[X])^2 = C c*(u.b*v.b) := by
    have l := t 2
    simp [st,trp,Rep.vec,sy,r,s,powRep,Rep.ident] at l
    linear_combination l
  have dx : (X^q-X : K[X]).natDegree = q := by
    have z : (X : K[X]).natDegree < (X^q : K[X]).natDegree := by simpa using hq
    rw [natDegree_sub_eq_left_of_natDegree_lt z,natDegree_X_pow]
  have nn : (X^q-X : K[X]) ≠ 0 := by intro l; rw [l,natDegree_zero] at dx; omega
  have nb : u.b*v.b ≠ 0 := fun l => pow_ne_zero 2 nn (by rw [d,l,mul_zero])
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp nb
  obtain ⟨t1,e1⟩ := bound u z.1 h1
  obtain ⟨t2,e2⟩ := bound v z.2 h2
  have k := congrArg natDegree d
  rw [natDegree_pow,dx,natDegree_C_mul nc,natDegree_mul h1 h2] at k
  have l := top.1
  rw [a,b] at l
  obtain ⟨c1,s1⟩ := u.count (by omega) (.inr (by omega))
  obtain ⟨c2,s2⟩ := v.count (by omega) (.inr (by omega))
  exact ⟨⟨by rw [u.degree,c1],s1⟩,⟨by rw [v.degree,c2],s2⟩⟩

lemma compCard {G : Type} [AddCommGroup G] (a b : G →+ G) (h : Function.Surjective b) :
    Nat.card (a.comp b).ker = Nat.card a.ker * Nat.card b.ker := by
  choose s hs using h
  let e : (a.comp b).ker ≃ a.ker × b.ker :=
    { toFun := fun P => (⟨b P.val,P.property⟩,
        ⟨P.val-s (b P.val),show b _ = 0 by rw [map_sub,hs,sub_self]⟩)
      invFun := fun z => ⟨z.2.val+s z.1.val,show a (b _) = 0 by
        rw [map_add,show b z.2.val = 0 from z.2.property,hs,zero_add]
        exact z.1.property⟩
      left_inv := fun _ => Subtype.ext (sub_add_cancel ..)
      right_inv := fun z => by
        apply Prod.ext <;> apply Subtype.ext <;>
          simp [map_add,show b z.2.val = 0 from z.2.property,hs] }
  rw [Nat.card_congr e,Nat.card_prod]

lemma frobPoly (h : Powers f q) (hq : 1 < q) (hf : reg f) (hf2 : reg (f.comp f))
    (t : ℤ) (ht : deg (f - AddMonoidHom.id E.Point) = q+1-t) :
    f.comp f - t • f + (q : ℤ) • AddMonoidHom.id E.Point = 0 := by
  let I := AddMonoidHom.id E.Point
  let g := f.comp f
  have i : reg I := regId
  have d : deg I = 1 := deg1
  have df := powerDeg h
  have hh : Powers g (q*q) := by
    refine ⟨fun P => (h.1 _).trans (h.1 _),fun P => ?_⟩
    change xx (f (f P)) = _
    rw [h.2,h.2,pow_mul]
  have dg : deg g = (q : ℤ)^2 := by rw [powerDeg hh,Nat.cast_mul,sq]
  have ef : deg (f-I) = q+1-t := ht
  have af := quad hf i
  have fp : deg (f+I) = q+1+t := by linarith
  obtain ⟨⟨p1,_⟩,⟨p2,sur⟩⟩ := adjacent h hq hf
  have d2 : deg (g-I) = ((q : ℤ)+1+t)*(q+1-t) := by
    have e : g-I = (f+I).comp (f-I) := by
      ext P
      simp [g,I]; abel
    have k := (adjacent hh (by nlinarith) hf2).2.1
    change (Nat.card (g-I).ker : ℤ) = deg (g-I) at k
    rw [← k,e,compCard _ _ sur,Nat.cast_mul,p1,p2,fp,ef]
  have gf : deg (g-f) = (q : ℤ)*(q+1-t) := by
    obtain ⟨r⟩ := Rep.existsRep (regSub hf i)
    have n : f-I ≠ 0 := by
      intro e
      have j := congrArg deg (sub_eq_zero.mp e)
      rw [df,d] at j
      omega
    have nn := ((regSub hf i).resolve_left n).1
    let u : Rep (g-f) :=
      { a := r.a^q
        b := r.b^q
        cop := r.cop.pow
        val := by
          filter_upwards [r.val,nn] with P a b
          obtain ⟨c,hc,l,m⟩ := a
          refine ⟨_,pow_ne_zero q hc,?_,?_⟩
          · rw [eval_pow,l,mul_pow]
            change _ = _ * xx (f (f P) - f P)
            rw [← map_sub,h.2]; rfl
          · rw [eval_pow,m,mul_pow]
            have one (T : E.Point) (k : T ≠ 0) : T.xRep 1 = 1 := by
              cases T with
              | zero => exact (k rfl).elim
              | some => rfl
            have j : (g-f) P = f ((f-I) P) := by simp [I,g]
            rw [one _ b,j,one _ ((h.1 _).mpr b),one_pow] }
    rw [u.degree,← ef,r.degree]
    unfold Rep.ht
    simp only [u,natDegree_pow,← mul_max_of_nonneg _ _ (Nat.zero_le q),Nat.cast_mul]
  have gm : deg ((g-f)-I) = deg (g-I)+deg (f+I)+deg (g-f)-deg g-deg f-deg I := by
    -- Polarization of the parallelogram law.
    have a := quad (regSub hf2 hf) i
    have b := quad (regSub hf2 i) hf
    have c := quad (regAdd hf i) hf2
    have x := quad (regAdd hf2 hf) i
    have y := quad (regAdd hf2 i) hf
    have z := quad hf2 hf
    have w := quad hf2 i
    have neg (u : EndE E) (h : reg u) : deg (-u) = deg u := by
      have l := quad (f := 0) (.inl rfl) h
      rw [deg0,zero_add,zero_sub] at l
      linarith
    change deg (g-f+I) + deg (g-f-I) = _ at a
    change deg (g-I+f) + deg (g-I-f) = _ at b
    change deg (f+I+g) + deg (f+I-g) = _ at c
    change deg (g+f+I) + deg (g+f-I) = _ at x
    rw [show g-I-f = g-f-I by abel,show g-I+f = g+f-I by abel] at b
    rw [show f+I+g = g+f+I by abel,show f+I-g = -(g-f-I) by abel,
      neg _ (regSub (regSub hf2 hf) i)] at c
    change deg (g+I+f) + deg (g+I-f) = _ at y
    rw [show g+I+f = g+f+I by abel,show g+I-f = g-f+I by abel] at y
    unfold g at *
    linarith only [a,b,c,x,y,z,w]
  have cross : deg (g+ (q : ℤ) • I - f) =
      deg (g-f) + q*(deg (g-f)+deg I-deg (g-f-I)) + (q : ℤ)^2*deg I := by
    rw [show g+(q : ℤ) • I-f = (g-f)- (-(q : ℤ)) • I by module,
      along (regSub hf2 hf) i]
    ring
  have l : deg (g + (q : ℤ) • I) =
      deg g + q*(deg g+deg I-deg (g-I)) + (q : ℤ)^2*deg I := by
    rw [show g+(q : ℤ) • I = g- (-(q : ℤ)) • I by module,along hf2 i]
    ring
  change g - t • f + (q : ℤ) • I = 0
  rw [show g - t • f + (q : ℤ) • I = g+(q : ℤ) • I-t • f by abel]
  apply degZero (regSub (regAdd hf2 (regMul i _)) (regMul hf _))
  rw [along (regAdd hf2 (regMul i _)) hf,cross,l,gm,gf,fp,d2,dg,df,d]
  ring

end Power

-- Passage between arithmetic Frobenius and power maps.
section Frobenius
variable (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
variable (L : Type) [Field L] [CharP L p]


lemma fixedCard :
    Nat.card ((Point.map (W' := W) (frobenius L p).toIntAlgHom) - AddMonoidHom.id (W.baseChange L).toAffine.Point).ker =
      Nat.card (W.baseChange (ZMod p)).toAffine.Point := by
  let j := (ZMod.castHom (m := p) dvd_rfl L).toIntAlgHom
  let u := Point.map (W' := W) j
  let H := ((Point.map (W' := W) (frobenius L p).toIntAlgHom) - AddMonoidHom.id (W.baseChange L).toAffine.Point).ker
  have fix (P : (W.baseChange L).toAffine.Point) : P ∈ H ↔ (Point.map (W' := W) (frobenius L p).toIntAlgHom) P = P := by
    change (Point.map (W' := W) (frobenius L p).toIntAlgHom) P - P = 0 ↔ _
    exact sub_eq_zero
  have lands (P : (W.baseChange (ZMod p)).toAffine.Point) : u P ∈ H := by
    apply (fix _).mpr
    cases P with
    | zero => simp [u,← Point.zero_def]
    | some x y h =>
      unfold u
      rw [Point.map_some,Point.map_some,Point.some.injEq]
      have eq (x : ZMod p) : j x ^ p = j x := by
        obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
        rw [map_intCast]
        exact map_intCast (frobenius L p) a
      exact ⟨eq _,eq _⟩
  have lift (x : L) (hx : x^p = x) : ∃ a, j a = x := by
    obtain ⟨a,rfl⟩ := (mem_bot_iff_intCast p L).mp
      ((Subfield.mem_bot_iff_pow_eq_self L p).mpr hx)
    exact ⟨a,map_intCast j a⟩
  symm
  apply Nat.card_eq_of_bijective (fun P => (⟨u P,lands P⟩ : H))
  constructor
  · exact fun _ _ h => Point.map_injective (W' := W) j (congrArg Subtype.val h)
  · rintro ⟨P,h⟩
    have e := (fix _).mp h
    cases P with
    | zero => exact ⟨0,Subtype.ext (map_zero u)⟩
    | some x y k =>
      rw [Point.map_some,Point.some.injEq] at e
      obtain ⟨a,rfl⟩ := lift x e.1
      obtain ⟨b,rfl⟩ := lift y e.2
      exact ⟨.some a b ((WeierstrassCurve.Affine.baseChange_nonsingular (W := W) (f := j) j.injective a b).mp k),Subtype.ext rfl⟩

lemma frobCoord : Powers (Point.map (W' := W) (frobenius L p).toIntAlgHom) p ∧ ∀ P, yy ((Point.map (W' := W) (frobenius L p).toIntAlgHom) P) = yy P ^ p := by
  refine ⟨⟨fun P => ?_,fun P => ?_⟩,fun P => ?_⟩
  · constructor
    · rintro h rfl
      exact h (map_zero _)
    · intro h e
      apply h
      apply Point.map_injective (W' := W) (frobenius L p).toIntAlgHom
      rw [e,map_zero]
  · cases P with
    | zero => simp [← Point.zero_def,xx]
    | some x y h => rfl
  · cases P with
    | zero => simp [← Point.zero_def,yy,(Fact.out : p.Prime).ne_zero]
    | some x y h =>
      change (frobenius L p) y - (-(frobenius L p) y -
          (W.a₁ : L)*(frobenius L p) x - (W.a₃ : L)) =
        (frobenius L p) (y - (-y - (W.a₁ : L)*x - (W.a₃ : L)))
      rw [map_sub,map_sub,map_sub,map_neg,map_mul,map_intCast,map_intCast]

end Frobenius

omit [IsAlgClosed K] [WeierstrassCurve.IsElliptic E] in
lemma powerReg {f : EndE E} {q : ℕ} (h : Powers f q)
    (k : ∀ P, yy (f P) = yy P ^ q) (o : Odd q) : reg f := by
  right
  obtain ⟨m,hm⟩ := o
  refine ⟨affineEv.mono (fun P i => (h.1 P).mpr i),(XR.idX.pow q).cong
    (Eventually.of_forall fun P => (h.2 P).symm),(XR.idX.disc.pow m).cong ?_⟩
  filter_upwards [yyNe,yySq] with P n s
  rw [k,hm,pow_succ,mul_div_cancel_right₀ _ n,pow_mul,s]

-- Linear algebra on a generating pair. Equality of cardinalities makes
-- the parametrization by two residues bijective.
section Linear
variable {G : Type} [AddCommGroup G] {n : ℕ} [Fact n.Prime]
variable {P Q : G}

lemma actEq (h : n • P = 0) {x y : ℤ} (e : (x : ZMod n) = y) : x • P = y • P := by
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (x-y) n).mp (by rw [Int.cast_sub,e,sub_self])
  obtain ⟨k,hk⟩ := d
  rw [← sub_eq_zero,← sub_smul,hk,mul_comm,mul_smul,natCast_zsmul,h,smul_zero]

lemma indep (h : n • P = 0) (k : n • Q = 0)
    (gen : ∀ R : G, n • R = 0 → ∃ a b : ℤ, R = a • P + b • Q)
    (size : Nat.card (n • AddMonoidHom.id G).ker = n^2) (x y : ℤ)
    (e : x • P + y • Q = 0) : (x : ZMod n) = 0 ∧ (y : ZMod n) = 0 := by
  let T := (n • AddMonoidHom.id G).ker
  let v : ZMod n × ZMod n → T := fun z =>
    ⟨z.1.val • P + z.2.val • Q,show n • (z.1.val • P + z.2.val • Q) = 0 by
      rw [smul_add,smul_comm n,smul_comm n z.2.val,h,k,smul_zero,smul_zero,zero_add]⟩
  have val (a b : ℤ) : (v (a,b)).val = a • P + b • Q := by
    have l (x : ℤ) : (((x : ZMod n).val : ℤ) : ZMod n) = x := by simp
    simpa only [natCast_zsmul] using congrArg₂ (· + ·) (actEq h (l a)) (actEq k (l b))
  have bij : Function.Bijective v := by
    apply (Nat.bijective_iff_surjective_and_card v).mpr
    refine ⟨?_,by rw [Nat.card_prod,Nat.card_zmod,size,sq]⟩
    intro R
    obtain ⟨a,b,t⟩ := gen R.val R.property
    exact ⟨(a,b),Subtype.ext ((val a b).trans t.symm)⟩
  have eq : ((x : ZMod n),(y : ZMod n)) = (0,0) := by
    apply bij.1
    apply Subtype.ext
    rw [val,e]
    simp [v]
  exact Prod.mk.inj eq

lemma matCalc {R : Type} [Field R] (a b c d p t : R)
    (u : a*a + b*c + p - t*a = 0) (v : a*b + b*d - t*b = 0)
    (w : c*a + d*c - t*c = 0) (z : c*b + d*d + p - t*d = 0)
    (sc : b = 0 → c = 0 → a = d → t = 2*a) :
    (1-a)*(1-d)-b*c = p+1-t := by
  have r : t = a+d := by
    by_contra ne
    have l := sub_ne_zero.mpr ne
    have B : b = 0 := (mul_eq_zero.mp (show (t-(a+d))*b = 0 by
      linear_combination -v)).resolve_left l
    have C : c = 0 := (mul_eq_zero.mp (show (t-(a+d))*c = 0 by
      linear_combination -w)).resolve_left l
    have D : a = d := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (t-(a+d))*(a-d) = 0 by linear_combination z-u)).resolve_left l)
    exact ne (by rw [sc B C D,D,two_mul])
  rw [r] at u ⊢
  linear_combination -u

lemma matrixStep (f : G →+ G) (h : n • P = 0) (k : n • Q = 0)
    (gen : ∀ R : G, n • R = 0 → ∃ a b : ℤ, R = a • P + b • Q)
    (size : Nat.card (n • AddMonoidHom.id G).ker = n^2)
    (a b c d p t : ℤ) (i : f P = a • P+b • Q) (j : f Q = c • P+d • Q)
    (pol : ∀ X, f (f X) - t • f X + p • X = 0)
    (scalar : (∀ X, n • X = 0 → f X = a • X) → (t : ZMod n) = 2*a) :
    (n : ℤ) ∣ (1-a)*(1-d)-b*c-(p+1-t) := by
  have m := pol P
  have l := pol Q
  rw [i,map_add,map_zsmul,map_zsmul,i,j] at m
  rw [j,map_add,map_zsmul,map_zsmul,i,j] at l
  obtain ⟨u,v⟩ := indep h k gen size (a*a+b*c+p-t*a) (a*b+b*d-t*b)
    (by rw [← m]; module)
  obtain ⟨w,z⟩ := indep h k gen size (c*a+d*c-t*c) (c*b+d*d+p-t*d)
    (by rw [← l]; module)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at u v w z ⊢
  apply sub_eq_zero.mpr
  apply matCalc _ _ _ _ _ _ u v w z
  intro B C D
  apply scalar
  intro X hx
  obtain ⟨r,s,rfl⟩ := gen X hx
  rw [map_add,map_zsmul,map_zsmul,i,j,actEq k (y := 0) (by simpa using B : (b : ZMod n) = (↑(0 : ℤ))),
    actEq h (y := 0) (by simpa using C : (c : ZMod n) = (↑(0 : ℤ))),← actEq k D]
  module

end Linear

-- If Frobenius acts by a scalar, its annihilating polynomial alone
-- does not distinguish the two possible eigenvalues. Use two lifts
-- at which the kernel contains the whole group of order n squared.
section Scalar
variable {p n : ℕ} [Fact p.Prime] [Fact n.Prime] [CharP K p]
variable {f : EndE E}

lemma scalarTrace (hp : 3 < p) (lt : n < p) (hf : reg f)
    (df : deg f = p) (size : Nat.card (n • AddMonoidHom.id E.Point).ker = n^2)
    (a t : ℤ) (ht : deg (f - AddMonoidHom.id E.Point) = p+1-t)
    (ha : ∀ X, n • X = 0 → f X = a • X) : (t : ZMod n) = 2*a := by
  let I := AddMonoidHom.id E.Point
  have i : reg I := regId
  have di : deg I = 1 := deg1
  have law (x : ℤ) : deg (f - x • I) = (p : ℤ) - x*t + x^2 := by
    change deg (f-I) = _ at ht
    rw [along hf i,df,di,ht]
    ring
  have div (x : ℤ) (e : (x : ZMod n) = a) (h : (x : K) ≠ 0) (k : (x : K) ≠ t) :
      (n : ℤ)^2 ∣ (p : ℤ)-x*t+x^2 := by
    obtain ⟨r⟩ := Rep.existsRep (regSub hf (regMul i x))
    have dr := law x
    rw [r.degree] at dr
    have nd : (r.ht : K) ≠ 0 := by
      have z := congrArg (Int.castRingHom K) dr
      simp only [map_pow,map_mul,map_add,map_sub,Int.coe_castRingHom,Int.cast_natCast,
        CharP.cast_eq_zero K p] at z
      rw [z,show (0 : K)-x*t+(x : K)^2 = (x : K)*(x-t) by ring]
      exact mul_ne_zero h (sub_ne_zero.mpr k)
    obtain ⟨c,_⟩ := r.count (Nat.pos_of_ne_zero (by intro e; simp [e] at nd)) (.inl nd)
    have le : (n • I).ker ≤ (f-x • I).ker := by
      intro X hx
      change n • X = 0 at hx
      change f X - x • X = 0
      exact sub_eq_zero.mpr ((ha X hx).trans (actEq hx e.symm))
    have d := AddSubgroup.card_dvd_of_le le
    change Nat.card (n • AddMonoidHom.id E.Point).ker ∣ _ at d
    rw [size,c] at d
    rw [← dr]
    exact_mod_cast d
  have pn : (p : ZMod n) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro d
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp d with h|h
    · exact (Fact.out : n.Prime).ne_one h
    · omega
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective ((a : ZMod n) / (p : ZMod n))
  let r : ℤ := b*p
  have rn : (r : ZMod n) = a := by
    simp only [r,Int.cast_mul,Int.cast_natCast,hb,div_mul_cancel₀ _ pn]
  have rp : (r : K) = 0 := by simp [r]
  have nz (m : ℕ) (l : 0 < m) (u : m < p) : (m : K) ≠ 0 :=
    fun e => Nat.not_dvd_of_pos_of_lt l u ((CharP.cast_eq_zero_iff K p m).mp e)
  have nn := nz n (Fact.out : n.Prime).pos lt
  have two : (2 : K) ≠ 0 := by simpa using nz 2 (by decide) (by omega)
  have three : (3 : K) ≠ 0 := by simpa using nz 3 (by decide) hp
  have dn := mul_ne_zero two nn
  have tn := mul_ne_zero three nn
  have pair (x : ℤ) (e : (x : ZMod n) = a)
      (h : (x : K) ≠ 0) (k : (x : K) ≠ t)
      (h' : (x : K) + n ≠ 0) (k' : (x : K) + n ≠ t) :
      (t : ZMod n) = 2*a := by
    have l := div x e h k
    have m := div (x+n) (by simp [e]) (by push_cast; exact h') (by push_cast; exact k')
    obtain ⟨y,hy⟩ := dvd_sub m l
    have eq : 2*x+n-t = (n : ℤ)*y := by
      apply mul_left_cancel₀ (show (n : ℤ) ≠ 0 by exact_mod_cast (Fact.out : n.Prime).ne_zero)
      linear_combination hy
    have z := congrArg (Int.castRingHom (ZMod n)) eq
    simp [e] at z
    exact (sub_eq_zero.mp z).symm
  by_cases h : (n : K) ≠ t ∧ (2 : K)*n ≠ t
  · apply pair (r+n) (by simp [rn]) <;> push_cast <;> rw [rp,zero_add]
    · exact nn
    · exact h.1
    · rw [← two_mul]; exact dn
    · rw [← two_mul]; exact h.2
  have m : -(2 : K)*n ≠ t ∧ -(n : K) ≠ t := by
    push Not at h
    by_cases e : (n : K) = t
    · constructor
      · intro j
        apply tn
        linear_combination e-j
      · intro j
        apply dn
        linear_combination e-j
    · have j := h e
      constructor
      · intro l
        apply dn
        apply mul_left_cancel₀ two
        linear_combination j-l
      · intro l
        apply tn
        linear_combination j-l
  apply pair (r-2*n) (by simp [rn]) <;> push_cast <;> rw [rp,zero_sub]
  · exact neg_ne_zero.mpr dn
  · rw [← neg_mul]; exact m.1
  · rw [show -(2*(n : K))+n = -n by ring]; exact neg_ne_zero.mpr nn
  · rw [show -(2*(n : K))+n = -n by ring]; exact m.2

omit [Fact (Nat.Prime p)] in
lemma torsionCount (lt : n < p) :
    Nat.card (n • AddMonoidHom.id E.Point).ker = n^2 := by
  have hn : (n : K) ≠ 0 := fun e => Nat.not_dvd_of_pos_of_lt (Fact.out : n.Prime).pos lt
    ((CharP.cast_eq_zero_iff K p n).mp e)
  have a := regMul (regId (E := E)) (n : ℤ)
  rw [natCast_zsmul] at a
  obtain ⟨r⟩ := Rep.existsRep a
  have d := multDeg (regId (E := E)) (n : ℤ)
  rw [natCast_zsmul,r.degree,deg1,mul_one] at d
  have e : r.ht = n^2 := by exact_mod_cast d
  rw [← e]
  exact (r.count (by rw [e]; exact pow_pos (Fact.out : n.Prime).pos _)
    (.inl (by rw [e,Nat.cast_pow]; exact pow_ne_zero _ hn))).1

end Scalar

lemma conclude (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (hd : ¬ (p : ℤ) ∣ W.Δ) (K : Type) [Field K] [CharP K p] [IsAlgClosed K]
    (n : ℕ) (pr : n.Prime) (lt : n < p)
    (P Q : (W.baseChange K).toAffine.Point) (hP : n • P = 0) (hQ : n • Q = 0)
    (gen : ∀ R : (W.baseChange K).toAffine.Point, n • R = 0 →
      ∃ a b : ℤ, R = a • P + b • Q) :
    let f := Point.map (W' := W) (frobenius K p).toIntAlgHom
    ∀ a b c d : ℤ, f P = a • P + b • Q → f Q = c • P + d • Q →
      (n : ℤ) ∣ (1-a)*(1-d) - b*c - (Nat.card (W.baseChange (ZMod p)).toAffine.Point : ℤ) := by
  intro f a b c d h k
  let : Fact n.Prime := ⟨pr⟩
  let : NeZero (2 : K) := ⟨by
    have : (↑(2 : ℕ) : K) ≠ 0 := fun e => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2)
      (by omega : 2 < p) ((CharP.cast_eq_zero_iff K p 2).mp e)
    simpa using this⟩
  let V := (W.baseChange K).toAffine
  let : V.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by
    unfold V
    rw [delta]
    exact mt (CharP.intCast_eq_zero_iff K p W.Δ).mp hd)⟩
  let I := AddMonoidHom.id V.Point
  let N : ℤ := Nat.card (W.baseChange (ZMod p)).toAffine.Point
  let t : ℤ := p+1-N
  obtain ⟨h1,h2⟩ := frobCoord W p K
  have o := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hf : reg f := powerReg h1 h2 o
  have hg : reg (f.comp f) := by
    refine powerReg (q := p*p) ?_ ?_ (o.mul o)
    · refine ⟨fun X => (h1.1 _).trans (h1.1 _),fun X => ?_⟩
      change xx (f (f X)) = _
      rw [h1.2,h1.2,pow_mul]
    · intro X
      change yy (f (f X)) = _
      rw [h2,h2,pow_mul]
  have ht : deg (f-I) = p+1-t := by
    have g := (adjacent h1 (by omega) hf).2.1
    change (Nat.card (f-I).ker : ℤ) = deg (f-I) at g
    have l : (Nat.card (f-I).ker : ℤ) = N := congrArg Nat.cast (fixedCard W p K)
    rw [← g,l]
    unfold t
    ring
  have pol := frobPoly h1 (by omega) hf hg t ht
  have card := torsionCount (E := V) lt
  have ans := matrixStep f hP hQ gen card a b c d p t h k
    (fun X => DFunLike.congr_fun pol X) (scalarTrace hp lt hf (powerDeg h1) card a t ht)
  rw [show (p : ℤ)+1-t = N by unfold t; ring] at ans
  exact ans

end KummerDegree
end

theorem OMA.solution : OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1_H2_R1.H3 := by
  exact KummerDegree.conclude
