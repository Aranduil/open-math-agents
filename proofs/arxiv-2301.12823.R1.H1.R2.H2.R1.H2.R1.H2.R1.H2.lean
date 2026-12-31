import OMAReductions.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly

noncomputable section
open Classical
open Filter Polynomial WeierstrassCurve WeierstrassCurve.Affine
open OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1_H2_R1
namespace ThetaDet

variable {K : Type} [Field K] {V : Affine K}

def xx (P : V.Point) := P.xRep 0
def yy : V.Point → K
  | .zero => 0
  | .some x y _ => y + (V.a₁*x + V.a₃)/2

def B (V : Affine K) := V.a₂ + V.a₁^2/4
def Cc (V : Affine K) := V.a₄ + V.a₁*V.a₃/2
def Dd (V : Affine K) := V.a₆ + V.a₃^2/4
def der (V : Affine K) (a : K) := 3*a^2+2*B V*a+Cc V
def u (P : V.Point) := (xx P)⁻¹
def t (P : V.Point) := yy P * u P ^ 2

lemma xneg (P : V.Point) : xx (-P) = xx P := by simp [xx]
lemma ux (a : K) : ∀ᶠ R : V.Point in cofinite, xx R ≠ a :=
  eventually_cofinite.mpr (by simpa [xx] using xFiber V a)


lemma uxpoly {q : K[X]} (h : q ≠ 0) : ∀ᶠ R : V.Point in cofinite, q.eval (u R) ≠ 0 := by
  apply eventually_cofinite.mpr
  have hf := (finite_setOfPred_isRoot h).preimage' (f := u (V := V)) (fun a _ => by
    apply (xFiber V a⁻¹).subset
    intro P hp
    change u P = a at hp
    change xx P = _
    simp [← hp,u])
  simpa [IsRoot.def] using hf

variable [NeZero (2 : K)]
lemma four : (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2*2 by norm_num]
  exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)

lemma yneg (P : V.Point) : yy (-P) = -yy P := by
  cases P with
  | zero => simp [← Point.zero_def, show yy (0 : V.Point) = 0 from rfl]
  | some x y h =>
    rw [Point.neg_some]
    simp only [yy,negY]
    field_simp; ring

lemma tneg (P : V.Point) : t (-P) = -t P := by simp [t,u,xneg,yneg]

lemma curve (P : V.Point) (hp : P ≠ 0) :
    yy P ^ 2 = xx P ^ 3 + B V * xx P ^ 2 + Cc V * xx P + Dd V := by
  cases P with
  | zero => exact (hp rfl).elim
  | some a b h =>
    have e := (equation_iff ..).mp h.1
    simp only [xx,Point.xRep_some,Matrix.cons_val_zero,yy,B,Cc,Dd]
    linear_combination (norm := (field_simp [four (K := K)]; ring)) e

lemma branch (P : V.Point) (hp : P ≠ 0) :
    (yy P = 0 ↔ P = -P) ∧ (yy P = 0 → der V (xx P) ≠ 0) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some a b h =>
    have e : yy (.some _ _ h) = 0 ↔ b = V.negY a b := by
      simp only [yy,negY]
      constructor
      · intro e
        linear_combination (norm := (field_simp; ring)) 2 * e
      · intro e
        linear_combination (norm := (field_simp; ring)) e / 2
    rw [e,Point.neg_some,Point.some.injEq]
    refine ⟨by simp,fun he hd => ?_⟩
    have hh := ((nonsingular_iff ..).mp h).2.resolve_right (not_not.mpr he)
    apply hh
    change der V a = 0 at hd
    unfold der B Cc at hd
    unfold negY at he
    linear_combination (norm := (field_simp [four (K := K)]; ring)) V.a₁ / 2 * he - hd

lemma hasX [IsAlgClosed K] [V.IsElliptic] (a : K) :
    ∃ P : V.Point, P ≠ 0 ∧ xx P = a := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq
    (a^3+B V*a^2+Cc V*a+Dd V) (show 0 < 2 by decide)
  refine ⟨.some a (b-(V.a₁*a+V.a₃)/2) ?_,Point.some_ne_zero _,rfl⟩
  rw [← equation_iff_nonsingular, equation_iff]
  unfold B Cc Dd at hb
  linear_combination (norm := (field_simp [four (K := K)]; ring)) hb

instance infPoints [IsAlgClosed K] [V.IsElliptic] : Infinite V.Point :=
  Infinite.of_surjective xx fun a => (hasX (V := V) a).imp fun _ h => h.2

def cub (V : Affine K) : K[X] := X+C (B V)*X^2+C (Cc V)*X^3+C (Dd V)*X^4
omit [NeZero (2 : K)] in
lemma cub0 (V : Affine K) : (cub V).eval 0 = 0 := by simp [cub]

lemma tsq : ∀ᶠ R : V.Point in cofinite, t R ^ 2 = (cub V).eval (u R) := by
  filter_upwards [ux 0,eventually_cofinite_ne (0 : V.Point)] with R hx hr
  simp only [t,mul_pow,curve R hr,cub,eval_add,eval_mul,eval_C,eval_pow,eval_X,u]
  field_simp

-- The local ring at infinity, in the chart u = 1/x and t = Y/x².
def lin (p q : K[X]) (R : V.Point) := p.eval (u R) + t R * q.eval (u R)
def A (f : V.Point → K) (a : K) : Prop :=
  ∃ p q : K[X], p.eval 0 = a ∧ ∀ᶠ R in cofinite, f R = lin p q R
def L (f : V.Point → K) (a : K) : Prop :=
  ∃ g h : V.Point → K, A g a ∧ A h 1 ∧ ∀ᶠ R in cofinite, f R * h R = g R

variable {f g : V.Point → K} {a b : K}

omit [NeZero (2 : K)] in
lemma ac (a : K) : A (fun _ : V.Point => a) a :=
  ⟨C a,0,by simp,by simp [lin]⟩
omit [NeZero (2 : K)] in
lemma A.add (h : A f a) (k : A g b) : A (fun R => f R+g R) (a+b) := by
  obtain ⟨p,q,rfl,h⟩ := h
  obtain ⟨r,s,rfl,k⟩ := k
  refine ⟨p+r,q+s,by simp,?_⟩
  filter_upwards [h,k] with R i j
  simp only [i,j,lin,eval_add]
  ring
lemma A.mul (h : A f a) (k : A g b) : A (fun R => f R*g R) (a*b) := by
  obtain ⟨p,q,rfl,h⟩ := h
  obtain ⟨r,s,rfl,k⟩ := k
  refine ⟨p*r+cub V*q*s,p*s+r*q,by simp [cub0],?_⟩
  filter_upwards [h,k,tsq] with R i j e
  simp only [i,j,lin,eval_add,eval_mul,← e]
  ring

lemma normlin (p q : K[X]) : ∀ᶠ R : V.Point in cofinite,
    lin p q R * lin p q (-R) = (p^2-cub V*q^2).eval (u R) := by
  filter_upwards [tsq (V := V)] with R e
  have hu : u (-R) = u R := by simp [u,xneg]
  simp only [lin,tneg,hu,eval_sub,eval_pow,eval_mul,← e]
  ring

lemma A.nz (h : A f a) (ha : a ≠ 0) : ∀ᶠ R in cofinite, f R ≠ 0 := by
  obtain ⟨p,q,rfl,h⟩ := h
  have hn : p^2-cub V*q^2 ≠ 0 := by
    intro e
    have := congrArg (eval 0) e
    simp [cub0,ha] at this
  filter_upwards [h,normlin p q,uxpoly hn] with R i j k
  exact fun e => k (by rw [← j,← i,e,zero_mul])

omit [NeZero (2 : K)] in
lemma A.localize (h : A f a) : L f a :=
  ⟨_,_,h,ac 1,by simp⟩
omit [NeZero (2 : K)] in
lemma lc (a : K) : L (fun _ : V.Point => a) a := (ac a).localize
omit [NeZero (2 : K)] in
lemma lu : L (u (V := V)) 0 :=
  A.localize ⟨X,0,by simp,by simp [lin]⟩
omit [NeZero (2 : K)] in
lemma lt0 : L (t (V := V)) 0 :=
  A.localize ⟨0,1,by simp,by simp [lin]⟩

omit [NeZero (2 : K)] in
lemma L.congr (h : L f a) (e : ∀ᶠ R in cofinite, f R = g R) : L g a := by
  obtain ⟨p,q,i,j,k⟩ := h
  refine ⟨p,q,i,j,?_⟩
  filter_upwards [e,k] with R r s
  rwa [← r]
omit [NeZero (2 : K)] in
lemma L.cast (h : L f a) (e : a = b) : L f b := e ▸ h
lemma L.nz (h : L f a) (ha : a ≠ 0) : ∀ᶠ R in cofinite, f R ≠ 0 := by
  obtain ⟨p,q,i,j,k⟩ := h
  filter_upwards [i.nz ha,k] with R r s
  exact fun e => r (by rw [← s,e,zero_mul])

lemma L.mul (h : L f a) (k : L g b) : L (fun R => f R*g R) (a*b) := by
  obtain ⟨p,q,i,j,e⟩ := h
  obtain ⟨r,s,m,n,d⟩ := k
  have z := j.mul n
  rw [mul_one] at z
  refine ⟨_,_,i.mul m,z,?_⟩
  filter_upwards [e,d] with R v w
  rw [← v,← w]
  ring
lemma L.add (h : L f a) (k : L g b) : L (fun R => f R+g R) (a+b) := by
  obtain ⟨p,q,i,j,e⟩ := h
  obtain ⟨r,s,m,n,d⟩ := k
  have z := (i.mul n).add (m.mul j)
  simp only [mul_one] at z
  have z' := j.mul n
  simp only [mul_one] at z'
  refine ⟨_,_,z,z',?_⟩
  filter_upwards [e,d] with R v w
  rw [← v,← w]
  ring
lemma L.sub (h : L f a) (k : L g b) : L (fun R => f R-g R) (a-b) := by
  simpa [sub_eq_add_neg] using h.add ((lc (-1)).mul k)
lemma L.div (h : L f a) (k : L g b) (hb : b ≠ 0) :
    L (fun R => f R/g R) (a/b) := by
  have gn := k.nz hb
  obtain ⟨p,q,i,j,e⟩ := h
  obtain ⟨r,s,m,n,d⟩ := k
  have z := (i.mul n).mul (ac b⁻¹)
  have z' := (m.mul j).mul (ac b⁻¹)
  rw [mul_one,mul_inv_cancel₀ hb] at z'
  rw [mul_one,← div_eq_mul_inv] at z
  refine ⟨_,_,z,z',?_⟩
  filter_upwards [e,d,gn] with R v w hn
  rw [← v,← w]
  field_simp
lemma L.pow (h : L f a) (n : ℕ) : L (fun R => f R ^ n) (a^n) := by
  induction n with
  | zero => simpa using (lc (V := V) (1 : K))
  | succ n ih => simpa [pow_succ] using ih.mul h
lemma L.unique [Infinite V.Point] (h : L f a) (k : L f b) : a = b := by
  by_contra e
  obtain ⟨R,r⟩ := ((h.sub k).nz (sub_ne_zero.mpr e)).exists
  exact r (sub_self _)

lemma baseX : L (fun R : V.Point => t R ^ 2 * xx R) 1 := by
  have h := (((lc (V := V) 1).add ((lc (B V)).mul lu)).add
    ((lc (Cc V)).mul (lu.pow 2))).add ((lc (Dd V)).mul (lu.pow 3))
  apply (h.cast (b := 1) (by ring)).congr
  filter_upwards [tsq,ux 0] with R e hx
  simp only [e,cub,eval_add,eval_mul,eval_pow,eval_X,eval_C,u]
  field_simp
lemma baseY : L (fun R : V.Point => t R ^ 3 * yy R) 1 := by
  apply (((baseX (V := V)).pow 2).cast (b := 1) (by ring)).congr
  filter_upwards [ux 0] with R hx
  simp only [t,u]
  field_simp
lemma tn : ∀ᶠ R : V.Point in cofinite, t R ≠ 0 := by
  filter_upwards [baseX.nz one_ne_zero] with R h
  exact fun e => h (by simp [e])

omit [NeZero (2 : K)] in
lemma lpoly (p : K[X]) : L (fun R : V.Point => p.eval (u R)) (p.eval 0) :=
  A.localize ⟨p,0,rfl,by simp [lin]⟩

lemma L.factor (h : L f 0) : ∃ a, L (fun R => f R / t R) a := by
  obtain ⟨g,d,⟨p,q,hp,e⟩,hd,k⟩ := h
  obtain ⟨r,rfl⟩ := (dvd_iff_isRoot (p := p) (a := 0)).mpr hp
  have m := ((lpoly (V := V) r).div baseX one_ne_zero).mul lt0
  refine ⟨_,((m.add (lpoly q)).div hd.localize one_ne_zero).congr ?_⟩
  filter_upwards [e,k,hd.nz one_ne_zero,tn,ux 0] with R i j hn ht hx
  simp only [lin,eval_mul,eval_sub,eval_X,eval_C,sub_zero,u] at i
  simp only [u]
  rw [show f R = g R / d R from (eq_div_iff hn).mpr j,i]
  field_simp

lemma L.reflect (h : L f a) : L (fun R => f (-R)) a := by
  have aux {g : V.Point → K} {b} (z : A g b) : A (fun R => g (-R)) b := by
    obtain ⟨p,q,rfl,k⟩ := z
    refine ⟨p,-q,rfl,?_⟩
    filter_upwards [(Equiv.neg V.Point).injective.tendsto_cofinite.eventually k] with R e
    change g (-R) = _ at e
    rw [e]
    simp [lin,tneg,u,xneg]
  obtain ⟨g,d,i,j,e⟩ := h
  exact ⟨_,_,aux i,aux j,(Equiv.neg V.Point).injective.tendsto_cofinite.eventually e⟩

-- Local orders. The last argument records the leading coefficient.
def Lead (f : V.Point → K) (i : ℤ) (a : K) := L (fun R => f R / t R ^ i) a
def Ord (f : V.Point → K) (i : ℤ) := ∃ a, a ≠ 0 ∧ Lead f i a
variable {i j : ℤ}

omit [NeZero (2 : K)] in
lemma lead0 : Lead f 0 a ↔ L f a := by simp [Lead]
omit [NeZero (2 : K)] in
lemma Lead.value (h : Lead f i a) (e : a = b) : Lead f i b := e ▸ h
lemma Lead.neg (h : Lead f i a) : Lead (fun R => -f R) i (-a) := by
  have h1 := (lc (-1)).mul (show L (fun R => f R / t R ^ i) a from h)
  have h2 : L (fun R => -f R / t R ^ i) ((-1) * a) := by
    apply h1.congr
    filter_upwards with R
    rw [neg_div]
    ring
  exact h2.cast (by ring)
omit [NeZero (2 : K)] in
lemma Lead.congr (h : Lead f i a) (e : ∀ᶠ R in cofinite, f R = g R) : Lead g i a := by
  apply L.congr h
  filter_upwards [e] with R r
  rw [r]
lemma Lead.mul (h : Lead f i a) (k : Lead g j b) :
    Lead (fun R => f R*g R) (i+j) (a*b) := by
  apply (L.mul h k).congr
  filter_upwards [tn] with R r
  rw [zpow_add₀ r,div_mul_div_comm]
lemma Lead.div (h : Lead f i a) (k : Lead g j b) (hb : b ≠ 0) :
    Lead (fun R => f R/g R) (i-j) (a/b) := by
  apply (L.div h k hb).congr
  filter_upwards [tn] with R r
  rw [zpow_sub₀ r,div_div_div_comm]
lemma Lead.sub (h : Lead f i a) (k : Lead g i b) :
    Lead (fun R => f R-g R) i (a-b) := by
  apply (L.sub h k).congr
  simp [sub_div]
lemma Lead.lower (h : Lead f i a) (e : j < i) : Lead f j 0 := by
  have hi : 0 < (i-j).toNat := by omega
  apply ((L.mul h (lt0.pow (i-j).toNat)).cast (b := 0) (by simp [zero_pow hi.ne'])).congr
  filter_upwards [tn] with R r
  rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_sub₀ r]
  field_simp
lemma Lead.reg (h : Lead f i a) (e : 0 < i) : L f 0 := lead0.mp (h.lower e)
lemma Lead.nz (h : Lead f i a) (e : a ≠ 0) : ∀ᶠ R in cofinite, f R ≠ 0 := by
  filter_upwards [L.nz h e] with R r
  exact fun k => r (by rw [k,zero_div])

omit [NeZero (2 : K)] in
lemma ord0 (h : L f a) (e : a ≠ 0) : Ord f 0 := ⟨a,e,lead0.mpr h⟩
omit [NeZero (2 : K)] in
lemma oc : Ord (fun _ : V.Point => (1 : K)) 0 := ord0 (lc _) one_ne_zero
omit [NeZero (2 : K)] in
lemma Ord.congr (h : Ord f i) (e : ∀ᶠ R in cofinite, f R = g R) : Ord g i := by
  obtain ⟨a,n,l⟩ := h
  exact ⟨a,n,l.congr e⟩
omit [NeZero (2 : K)] in
lemma Ord.cast (h : Ord f i) (e : i = j) : Ord f j := e ▸ h
lemma Ord.nz (h : Ord f i) : ∀ᶠ R in cofinite, f R ≠ 0 := by
  obtain ⟨a,n,l⟩ := h
  exact l.nz n
lemma Ord.mul (h : Ord f i) (k : Ord g j) : Ord (fun R => f R*g R) (i+j) := by
  obtain ⟨a,n,l⟩ := h
  obtain ⟨b,m,r⟩ := k
  exact ⟨_,mul_ne_zero n m,l.mul r⟩
lemma Ord.div (h : Ord f i) (k : Ord g j) : Ord (fun R => f R/g R) (i-j) := by
  obtain ⟨a,n,l⟩ := h
  obtain ⟨b,m,r⟩ := k
  exact ⟨_,div_ne_zero n m,l.div r m⟩
lemma Ord.pow (h : Ord f i) (n : ℕ) : Ord (fun R => f R^n) (n*i) := by
  induction n with
  | zero => simpa using (oc (V := V))
  | succ n ih => simpa [pow_succ,add_mul] using ih.mul h
lemma Ord.prod {ι : Type} (s : Finset ι) (f : ι → V.Point → K) (d : ι → ℤ)
    (h : ∀ x ∈ s, Ord (f x) (d x)) :
    Ord (fun R => ∏ x ∈ s, f x R) (∑ x ∈ s, d x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (oc (V := V))
  | @insert x s hx ih =>
    simpa [hx] using (h x (by simp)).mul (ih (fun y hy => h y (by simp [hy])))
lemma Ord.unique [Infinite V.Point] (h : Ord f i) (k : Ord f j) : i = j := by
  obtain ⟨a,n,l⟩ := h
  obtain ⟨b,m,r⟩ := k
  rcases lt_trichotomy i j with e|e|e
  · exact (n (L.unique l (r.lower e))).elim
  · exact e
  · exact (m (L.unique r (l.lower e))).elim

-- Completed-square coordinates and the chord and tangent formulas.
lemma chord (P Q : V.Point) (hP : P ≠ 0) (hQ : Q ≠ 0) (e : xx P ≠ xx Q) :
    let s := (yy P-yy Q)/(xx P-xx Q)
    xx (P+Q) = s^2-B V-xx P-xx Q ∧
    yy (P+Q) = s*(xx P-xx (P+Q))-yy P := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hQ rfl).elim
    | some z w k =>
      change x ≠ z at e
      have ne := sub_ne_zero.mpr e
      rw [Point.add_of_X_ne e]
      simp only [xx,Point.xRep_some,Matrix.cons_val_zero,yy,addY,negAddY,negY,addX,
        slope_of_X_ne e,B]
      constructor <;> field_simp [four (K := K)] <;> ring

lemma tangent (P : V.Point) (hP : P ≠ 0) (e : yy P ≠ 0) :
    let s := der V (xx P)/(2*yy P)
    xx (2 • P) = s^2-B V-xx P-xx P ∧
    yy (2 • P) = s*(xx P-xx (2 • P))-yy P := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    have n : y ≠ V.negY x y := by
      intro z
      exact e ((branch _ hP).1.mpr (by rw [Point.neg_some,Point.some.injEq]; exact ⟨rfl,z⟩))
    have dn := sub_ne_zero.mpr n
    have de : 2*yy (.some x y h) = y-V.negY x y := by
      simp only [yy,negY]
      field_simp; ring
    simp only [two_smul,Point.add_self_of_Y_ne n,de]
    have sl : der V x / (y-V.negY x y) = V.slope x x y y + V.a₁/2 := by
      rw [slope_of_Y_ne rfl n]
      unfold der B Cc
      field_simp [four (K := K)]; simp only [negY]; ring
    simp only [xx,Point.xRep_some,Matrix.cons_val_zero,sl]
    simp only [yy,addY,negAddY,negY,addX,B]
    constructor <;> field_simp [four (K := K)] <;> ring

lemma expandX (P Q : V.Point) (hp : P ≠ 0) (hq : Q ≠ 0) (e : xx P ≠ xx Q) :
    xx (P+Q)-xx P =
      der V (xx P)/(xx Q-xx P) + (2*yy P^2-2*yy P*yy Q)/(xx Q-xx P)^2 := by
  rw [(chord P Q hp hq e).1,← neg_sub (xx Q) (xx P),div_pow,neg_sq]
  have ne := sub_ne_zero.mpr e.symm
  unfold der
  field_simp; linear_combination curve Q hq - curve P hp

structure Near (w : V.Point → V.Point) (c : K) : Prop where
  nz : c ≠ 0
  away : ∀ᶠ R in cofinite, w R ≠ 0
  x : Lead (fun R => xx (w R)) (-2) (1/c^2)
  y : Lead (fun R => yy (w R)) (-3) (1/c^3)

lemma origin : Near (fun R : V.Point => R) 1 := by
  refine ⟨one_ne_zero,eventually_cofinite_ne _,?_,?_⟩
  · simpa [Lead,div_eq_mul_inv,mul_comm] using (baseX (V := V))
  · simpa [Lead,div_eq_mul_inv,mul_comm] using (baseY (V := V))

variable {w : V.Point → V.Point} {c : K}
lemma Near.diff (h : Near w c) (a : K) :
    Lead (fun R => xx (w R)-a) (-2) (1/c^2) := by
  simpa using h.x.sub ((lead0.mpr (lc a)).lower (show (-2 : ℤ) < 0 by decide))

lemma Near.shift (h : Near w c) (P : V.Point) (hp : P ≠ 0) :
    Lead (fun R => xx (P+w R)-xx P) 1 (-2*yy P*c) ∧
    (yy P = 0 → Lead (fun R => xx (P+w R)-xx P) 2 (der V (xx P)*c^2)) ∧
    L (fun R => yy (P+w R)) (yy P) := by
  have cn := h.nz
  have dn : 1 / c^2 ≠ 0 := div_ne_zero one_ne_zero (pow_ne_zero _ cn)
  have d := h.diff (xx P)
  have e : ∀ᶠ R in cofinite, xx P ≠ xx (w R) := by
    filter_upwards [d.nz dn] with R r
    exact (sub_ne_zero.mp r).symm
  have a := (lead0.mpr (lc (der V (xx P)))).div d dn
  have b := ((lead0.mpr (lc (2*yy P^2))).lower (show (-3 : ℤ) < 0 by decide)).sub
    ((lead0.mpr (lc (2*yy P))).mul h.y)
  have z := b.div (d.mul d) (mul_ne_zero dn dn)
  have l : Lead (fun R => xx (P+w R)-xx P) 1 (-2*yy P*c) := by
    have s := z.sub (((lead0.mpr (lc (-der V (xx P)))).div d dn).lower
      (show (1 : ℤ) < 0 - -2 by decide))
    apply (s.value (b := -2*yy P*c) (by field_simp; ring)).congr
    filter_upwards [e,h.away] with R r k
    rw [expandX _ _ hp k r]
    ring
  refine ⟨l,?_,?_⟩
  · intro hy
    apply (a.value (b := der V (xx P)*c^2) (by field_simp)).congr
    filter_upwards [e,h.away] with R r k
    rw [expandX _ _ hp k r,hy]
    ring
  · have m := (h.y.sub ((lead0.mpr (lc (yy P))).lower (show (-3 : ℤ) < 0 by decide))).div d dn
    have r := ((lead0.mpr (lc (-yy P))).sub (m.mul l))
    apply ((lead0.mp r).cast (b := yy P) (by field_simp; ring)).congr
    filter_upwards [e,h.away] with R r k
    rw [(chord P _ hp k r).2,← neg_sub (yy (w R)) (yy P),← neg_sub (xx (w R)) (xx P),neg_div_neg_eq]
    ring

lemma shiftX (P : V.Point) (hp : P ≠ 0) : L (fun R => xx (P+R)) (xx P) := by
  simpa using (((origin.shift P hp).1.reg (by decide)).add (lc (xx P)))

def atP (f : V.Point → K) (P : V.Point) := fun R => f (P+R)
def I (P : V.Point) : ℤ := if P = 0 then 1 else 0

lemma ordX (P Q : V.Point) (hq : Q ≠ 0) :
    Ord (atP (fun X => xx X-xx Q) P) (I (P-Q)+I (P+Q)-2*I P) := by
  by_cases hp : P = 0
  · subst P
    have hfun : atP (fun X : V.Point => xx X - xx Q) 0 = fun R => xx R - xx Q := by
      funext R
      simp [atP]
    have hidx : I ((0 : V.Point) - Q) + I ((0 : V.Point) + Q) - 2 * I (0 : V.Point) = -2 := by
      simp only [I, zero_sub, zero_add, hq, neg_eq_zero, if_false, if_true]
      norm_num
    rw [hfun, hidx]
    refine ⟨_, ?_, origin.diff (xx Q)⟩
    norm_num
  have e : xx P = xx Q ↔ P = Q ∨ P = -Q := by
    cases P <;> cases Q
    · exact (hp rfl).elim
    · exact (hp rfl).elim
    · exact (hq rfl).elim
    · exact Point.X_eq_iff
  have hfun : atP (fun X : V.Point => xx X - xx Q) P = fun R => xx (P + R) - xx Q := by
    funext R
    simp [atP]
  rw [hfun]
  by_cases z : xx P = xx Q
  · have l := e.mp z
    by_cases y : yy P = 0
    · have k := (branch P hp).1.mp y
      have pq : P = Q := l.elim id (fun r => k.trans (by rw [r,neg_neg]))
      subst Q
      have hidx : I (P - P) + I (P + P) - 2 * I P = 2 := by
        have hPP : P + P = 0 := add_eq_zero_iff_eq_neg.mpr k
        simp only [I, hp, hPP, if_true, if_false]
        norm_num
      rw [hidx]
      exact ⟨_, by simpa using (branch P hp).2 y, (origin.shift P hp).2.1 y⟩
    · have k := mt (branch P hp).1.mpr y
      have hidx : I (P - Q) + I (P + Q) - 2 * I P = 1 := by
        rcases l with h | h
        · have h1 : P - Q = 0 := sub_eq_zero.mpr h
          have h2 : P + Q ≠ 0 := by
            intro e2
            rw [← h] at e2
            exact k (add_eq_zero_iff_eq_neg.mp e2)
          simp only [I, hp, h1, h2, if_true, if_false]
          norm_num
        · have h2 : P + Q = 0 := by rw [h, neg_add_cancel]
          have h1 : P - Q ≠ 0 := by
            intro e1
            have e' : P = Q := sub_eq_zero.mp e1
            exact k (h.trans (by rw [e']))
          simp only [I, hp, h1, h2, if_true, if_false]
          norm_num
      rw [hidx]
      have hfq : (fun R : V.Point => xx (P + R) - xx Q) = fun R => xx (P + R) - xx P := by
        funext R
        rw [← z]
      rw [hfq]
      refine ⟨_, ?_, (origin.shift P hp).1⟩
      have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
      simp [y, h2]
  · have q := not_or.mp (mt e.mpr z)
    have hidx : I (P - Q) + I (P + Q) - 2 * I P = 0 := by
      have h1 : P - Q ≠ 0 := by
        intro e1
        exact q.1 (sub_eq_zero.mp e1)
      have h2 : P + Q ≠ 0 := by
        intro e2
        exact q.2 (add_eq_zero_iff_eq_neg.mp e2)
      simp only [I, hp, h1, h2, if_false]
      norm_num
    rw [hidx]
    exact ord0 ((shiftX P hp).sub (lc (xx Q))) (sub_ne_zero.mpr z)

lemma ordY (P : V.Point) : Ord (atP yy P) (I (2 • P)-4*I P) := by
  by_cases hp : P = 0
  · subst P
    have hfun : atP yy (0 : V.Point) = fun R => yy R := by
      funext R
      simp [atP]
    have hidx : I (2 • (0 : V.Point)) - 4 * I (0 : V.Point) = -3 := by
      simp only [I, smul_zero, if_true]
      norm_num
    rw [hfun, hidx]
    exact ⟨_, by norm_num, origin.y⟩
  by_cases h : yy P = 0
  · have h2 : P = -P := (branch P hp).1.mp h
    have hidx : I (2 • P) - 4 * I P = 1 := by
      have hzero : 2 • P = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr h2
      simp only [I, hp, hzero, if_true, if_false]
      norm_num
    rw [hidx]
    have hfun : atP yy P = fun R => yy (P + R) := by
      funext R
      simp [atP]
    rw [hfun]
    have l := (origin.shift P hp).2.1 h
    have d := (origin (V := V)).diff (xx P)
    have s := (origin.y.div d (by norm_num)).mul l
    refine ⟨_, ?_, Lead.congr (s.neg.value (b := -der V (xx P)) (by simp)) ?_⟩
    · exact neg_ne_zero.mpr ((branch P hp).2 h)
    filter_upwards [eventually_cofinite_ne (0 : V.Point), ux (xx P)] with R r hx
    rw [(chord P R hp r hx.symm).2, h, ← neg_sub (xx R) (xx P)]
    simp only [sub_zero, zero_sub, neg_div_neg_eq]
    ring
  · have hnp : P ≠ -P := fun e => h ((branch P hp).1.mpr e)
    have hzero : 2 • P ≠ 0 := by
      intro e
      rw [two_smul] at e
      exact hnp (add_eq_zero_iff_eq_neg.mp e)
    have hidx : I (2 • P) - 4 * I P = 0 := by
      simp only [I, hp, hzero, if_false]
      norm_num
    rw [hidx]
    have hfun : atP yy P = fun R => yy (P + R) := by
      funext R
      simp [atP]
    rw [hfun]
    exact ord0 (origin.shift P hp).2.2 h

-- A degree-zero divisor is encoded by its sum over all sufficiently large finite sets.
def Balanced (f : V.Point → K) : Prop :=
  ∃ d : V.Point → ℤ, (∀ P, Ord (atP f P) (d P)) ∧
    ∀ᶠ S : Finset V.Point in atTop, ∑ P ∈ S, d P = 0

lemma Balanced.mul (h : Balanced f) (k : Balanced g) : Balanced (fun P => f P*g P) := by
  obtain ⟨d,i,j⟩ := h
  obtain ⟨e,r,s⟩ := k
  refine ⟨fun P => d P+e P,fun P => (i P).mul (r P),?_⟩
  filter_upwards [j,s] with S v w
  rw [Finset.sum_add_distrib,v,w,add_zero]
lemma Balanced.div (h : Balanced f) (k : Balanced g) : Balanced (fun P => f P/g P) := by
  obtain ⟨d,i,j⟩ := h
  obtain ⟨e,r,s⟩ := k
  refine ⟨fun P => d P-e P,fun P => (i P).div (r P),?_⟩
  filter_upwards [j,s] with S v w
  rw [Finset.sum_sub_distrib,v,w,sub_self]
omit [NeZero (2 : K)] in
lemma Balanced.congr (h : Balanced f) (e : ∀ᶠ R in cofinite, f R = g R) : Balanced g := by
  obtain ⟨d,i,j⟩ := h
  refine ⟨d,fun P => (i P).congr ?_,j⟩
  exact (Equiv.addLeft P).injective.tendsto_cofinite.eventually e
omit [NeZero (2 : K)] in
lemma bc (h : a ≠ 0) : Balanced (fun _ : V.Point => a) :=
  ⟨fun _ => 0,fun _ => ord0 (lc a) h,by simp⟩
omit [NeZero (2 : K)] in
lemma emem (P : V.Point) : ∀ᶠ S : Finset V.Point in atTop, P ∈ S := by
  filter_upwards [eventually_ge_atTop ({P} : Finset V.Point)] with S h
  exact h (by simp)

variable [IsAlgClosed K] [V.IsElliptic]
lemma bx (a : K) : Balanced (fun R : V.Point => xx R-a) := by
  obtain ⟨Q,hq,rfl⟩ := hasX (V := V) a
  refine ⟨_,fun P => ordX P Q hq,?_⟩
  filter_upwards [emem Q,emem (-Q),emem (0 : V.Point)] with S h k l
  simp [I,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    sub_eq_zero,add_eq_zero_iff_eq_neg,h,k,l]
lemma bu (a : K) : Balanced (fun R : V.Point => u R-a) := by
  have h : Balanced (xx (V := V)) := by simpa using (bx (V := V) 0)
  by_cases e : a = 0
  · subst a
    simpa [u] using (bc one_ne_zero).div h
  apply (((bc (neg_ne_zero.mpr e)).mul (bx a⁻¹)).div h).congr
  filter_upwards [ux 0] with R r
  unfold u
  field_simp; ring
lemma bp (p : K[X]) (hp : p ≠ 0) : Balanced (fun R : V.Point => p.eval (u R)) := by
  simp_rw [(IsAlgClosed.splits p).eval_eq_prod_roots]
  apply (bc (leadingCoeff_ne_zero.mpr hp)).mul
  generalize p.roots = s
  induction s using Multiset.induction_on with
  | empty => simpa using (bc (V := V) (show (1 : K) ≠ 0 from one_ne_zero))
  | cons a s ih => simpa using (bu a).mul ih

lemma evenBalance (h : L f a) (he : ∀ R, f (-R) = f R)
    (hn : ¬ ∀ᶠ R in cofinite, f R = 0) : Balanced f := by
  obtain ⟨g,d,⟨p,q,_,i⟩,hd,j⟩ := h
  have dn := hd.nz one_ne_zero
  obtain ⟨r,s,_,k⟩ := hd
  let m := p*r-cub V*q*s
  let n := r^2-cub V*s^2
  have e : ∀ᶠ R in cofinite, f R * n.eval (u R) = m.eval (u R) := by
    have z := i.and (k.and j)
    filter_upwards [z,(Equiv.neg V.Point).injective.tendsto_cofinite.eventually z,tsq] with R v w e
    simp only [Equiv.neg_apply] at w
    change g (-R) = lin p q (-R) ∧ d (-R) = lin r s (-R) ∧ f (-R) * d (-R) = g (-R) at w
    have w' : f (-R)*d (-R) = g (-R) := w.2.2
    have v' := v.2.2
    rw [he,w.1,show d (-R) = _ from w.2.1] at w'
    rw [v.1,v.2.1] at v'
    have hu : u (-R) = u R := by simp [u,xneg]
    simp only [lin,tneg,hu] at v' w'
    simp only [m,n,eval_sub,eval_mul,eval_pow,← e]
    apply mul_left_cancel₀ (NeZero.ne (2 : K))
    linear_combination (r.eval (u R)-t R*s.eval (u R))*v' +
      (r.eval (u R)+t R*s.eval (u R))*w'
  have nn : n ≠ 0 := by
    intro z
    obtain ⟨R,h1,h2,h3,h4,h5⟩ := (dn.and
      (((Equiv.neg V.Point).injective.tendsto_cofinite.eventually dn).and
      (k.and (((Equiv.neg V.Point).injective.tendsto_cofinite.eventually k).and (normlin r s))))).exists
    simp only [Equiv.neg_apply] at h2 h4
    apply mul_ne_zero h1 h2
    change d R*d (-R) = 0
    rw [h3,show d (-R) = _ from h4,h5,show r^2-cub V*s^2 = 0 from z,eval_zero]
  have mm : m ≠ 0 := by
    intro z
    apply hn
    filter_upwards [e,uxpoly nn] with R i j
    rw [z,eval_zero] at i
    exact (mul_eq_zero.mp i).resolve_right j
  apply ((bp m mm).div (bp n nn)).congr
  filter_upwards [e,uxpoly nn] with R i j
  exact (div_eq_iff j).mpr i.symm

lemma evenZero (he : ∀ R, f (-R) = f R) (h : ∀ P, ∃ a, L (atP f P) a)
    (z : L f 0) : ∀ᶠ R in cofinite, f R = 0 := by
  by_contra hn
  obtain ⟨d,hd,s⟩ := evenBalance z he hn
  have aux (P : V.Point) (a : K) (l : L (atP f P) a) : 0 ≤ d P ∧ (a = 0 → 0 < d P) := by
    obtain ⟨b,n,k⟩ := hd P
    have g : 0 ≤ d P := le_of_not_gt fun e => n (L.unique k ((lead0.mpr l).lower e))
    refine ⟨g,fun e => lt_of_le_of_ne g ?_⟩
    intro r
    rw [← r] at k
    exact n ((L.unique (lead0.mp k) l).trans e)
  obtain ⟨S,i,j⟩ := (s.and (emem (0 : V.Point))).exists
  have l : L (atP f 0) 0 := by
    apply z.congr
    filter_upwards with R
    simp [atP]
  have lt := Finset.sum_pos' (s := S) (f := d)
    (fun P _ => (aux P _ (h P).choose_spec).1) ⟨0,j,(aux _ _ l).2 rfl⟩
  exact lt.ne' i

lemma rigid (h : ∀ P, ∃ a, L (atP f P) a) (z : L f a) :
    ∀ᶠ R in cofinite, f R = a := by
  let g := fun P => f P-a
  have l : L g 0 := by simpa [g] using z.sub (lc a)
  have k (P : V.Point) : ∃ b, L (atP g P) b := by
    obtain ⟨b,r⟩ := h P
    exact ⟨_,r.sub (lc _)⟩
  have m (P : V.Point) : ∃ b, L (fun R => g (-(P+R))) b := by
    obtain ⟨b,r⟩ := k (-P)
    exact ⟨b,by simpa [atP,neg_add,add_comm] using r.reflect⟩
  have s := evenZero (f := fun P => g P+g (-P)) (by simp [add_comm])
    (fun P => ⟨_,(k P).choose_spec.add (m P).choose_spec⟩) (by simpa using l.add l.reflect)
  have r := evenZero (f := fun P => g P*g (-P)) (by simp [mul_comm])
    (fun P => ⟨_,(k P).choose_spec.mul (m P).choose_spec⟩) (by simpa using l.mul l.reflect)
  filter_upwards [s,r] with R i j
  apply sub_eq_zero.mp
  change g R = 0
  rcases mul_eq_zero.mp j with e|e
  · exact e
  · simpa [e] using i

-- The local parameter of [m]R has linear coefficient m.

omit [IsAlgClosed K] [V.IsElliptic] in
lemma combine {v : V.Point → V.Point} {s : V.Point → K} {b c d m : K}
    (p : Near w b) (q : Near v c) (dn : d ≠ 0)
    (sl : Lead s (-1) m)
    (eq : ∀ᶠ R in cofinite, w R+v R ≠ 0 ∧
      xx (w R+v R) = s R^2-B V-xx (w R)-xx (v R) ∧
      yy (w R+v R) = s R*(xx (w R)-xx (w R+v R))-yy (w R))
    (ex : m*m-0-1/b^2-1/c^2 = 1/d^2)
    (ey : m*(1/b^2-1/d^2)-1/b^3 = 1/d^3) :
    Near (fun R => w R+v R) d := by
  have x : Lead (fun R => xx (w R+v R)) (-2) (1/d^2) := by
    apply (((((sl.mul sl).sub ((lead0.mpr (lc (B V))).lower (by decide))).sub p.x).sub q.x).value ex).congr
    filter_upwards [eq] with R e
    rw [e.2.1,sq]
  refine ⟨dn,eq.mono fun _ h => h.1,x,?_⟩
  apply (((sl.mul (p.x.sub x)).sub p.y).value ey).congr
  exact eq.mono fun _ h => h.2.2.symm

omit [IsAlgClosed K] [V.IsElliptic] in
lemma dbl : Near (fun R : V.Point => (2 : ℕ) • R) 2 := by
  have h := origin (V := V)
  have n := NeZero.ne (2 : K)
  have sl : Lead (fun R : V.Point => der V (xx R)/(2*yy R)) (-1) (3/2) := by
    have z := ((lead0.mpr (lc 3)).mul (h.x.mul h.x))
    have w := ((lead0.mpr (lc (-(2*B V)))).mul h.x).lower (show (-4 : ℤ) < 0 + -2 by decide)
    have v := (lead0.mpr (lc (V := V) (-Cc V))).lower (show (-4 : ℤ) < 0 by decide)
    have e := ((z.sub w).sub v).div ((lead0.mpr (lc 2)).mul h.y) (by simp [n])
    apply (e.value (b := (3 : K)/2) (by simp)).congr
    filter_upwards with R
    unfold der
    ring
  simp only [two_smul]
  refine combine h h n sl ?_ ?_ ?_
  · filter_upwards [h.away,h.y.nz (by simp)] with R r y
    have k := tangent R r y
    rw [two_smul] at k
    exact ⟨fun e => y ((branch R r).1.mpr (add_eq_zero_iff_eq_neg.mp e)),k⟩
  · field_simp; ring
  · field_simp; ring

omit [IsAlgClosed K] [V.IsElliptic] in
lemma nearSucc (k : ℕ) (h : Near (fun R : V.Point => k • R) (k : K))
    (kn : (k : K)^2 ≠ 1) (kp : (k : K)+1 ≠ 0) :
    Near (fun R : V.Point => (k+1) • R) ((k+1 : ℕ) : K) := by
  have n := h.nz
  have d : 1/(k : K)^2-1/1^2 ≠ 0 := by
    rw [one_pow, div_one, sub_ne_zero]
    intro e
    have e' : (1 : K) = 1 * (k : K)^2 := (div_eq_iff (pow_ne_zero 2 n)).mp e
    exact kn (by simpa using e'.symm)
  have v := origin (V := V)
  have s := (h.y.sub v.y).div (h.x.sub v.x) d
  simp only [succ_nsmul,Nat.cast_add,Nat.cast_one]
  refine combine h v kp s ?_ ?_ ?_
  · filter_upwards [h.away,v.away,(h.x.sub v.x).nz d] with R r t e
    have ne := sub_ne_zero.mp e
    refine ⟨fun w => ne ?_,chord _ _ r t ne⟩
    rw [add_eq_zero_iff_eq_neg.mp w,xneg]
  · have m : 1-(k : K)^2 ≠ 0 := sub_ne_zero.mpr kn.symm
    simp only [one_pow,div_one,div_sub_one (pow_ne_zero 2 n : (k : K)^2 ≠ 0),
      div_sub_one (pow_ne_zero 3 n : (k : K)^3 ≠ 0)]
    field_simp; ring
  · have m : 1-(k : K)^2 ≠ 0 := sub_ne_zero.mpr kn.symm
    simp only [one_pow,div_one,div_sub_one (pow_ne_zero 2 n : (k : K)^2 ≠ 0),
      div_sub_one (pow_ne_zero 3 n : (k : K)^3 ≠ 0)]
    field_simp; ring

omit [IsAlgClosed K] [V.IsElliptic] in
lemma nearN (k : ℕ) (hk : 0 < k) (h : ∀ i : ℕ, 0 < i → i ≤ k → (i : K) ≠ 0) :
    Near (fun R : V.Point => k • R) (k : K) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => omega
    | 1 => simpa using (origin (V := V))
    | 2 => simpa using (dbl (V := V))
    | k+3 =>
      have e : ((k+2 : ℕ) : K)+1 ≠ 0 := by
        have z := h (k+3) (by omega) le_rfl
        push_cast at z ⊢
        ring_nf at z ⊢
        exact z
      apply nearSucc _ (ih (k+2) (by omega) (by omega) (fun i a b => h i a (by omega))) _ e
      intro r
      have z := h (k+1) (by omega) (by omega)
      have w : ((k+2 : ℕ) : K)-1 ≠ 0 := by
        rw [show k+2 = (k+1)+1 from rfl,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
        exact z
      exact mul_ne_zero w e (by linear_combination r)

omit [IsAlgClosed K] [V.IsElliptic] in
lemma diffOrder (k : ℕ) (h : Near (fun R : V.Point => k • R) (k : K))
    (kn : (k : K)^2 ≠ 1) (P : V.Point) :
    Ord (atP (fun R => xx (k • R)-xx R) P)
      (I ((k : ℤ) • P-P)+I ((k : ℤ) • P+P)-2*I (k • P)-2*I P) := by
  have n := h.nz
  have nz : 1/(k : K)^2-1/1^2 ≠ 0 := by
    rw [one_pow, div_one, sub_ne_zero]
    intro e
    have e' : (1 : K) = 1 * (k : K)^2 := (div_eq_iff (pow_ne_zero 2 n)).mp e
    exact kn (by simpa using e'.symm)
  have o := origin (V := V)
  have hfun : atP (fun R : V.Point => xx (k • R) - xx R) P
      = fun R => xx (k • P + k • R) - xx (P + R) := by
    funext R
    simp only [atP, smul_add]
  rw [hfun]
  rw [show ((k : ℤ) • P) = k • P from natCast_zsmul P k]
  by_cases hp : P = 0
  · subst P
    have hf : (fun R : V.Point => xx (k • (0 : V.Point) + k • R) - xx ((0 : V.Point) + R))
        = fun R => xx (k • R) - xx R := by
      funext R
      simp
    have hidx : I (k • (0 : V.Point) - 0) + I (k • (0 : V.Point) + 0)
        - 2 * I (k • (0 : V.Point)) - 2 * I (0 : V.Point) = -2 := by
      simp only [smul_zero, sub_zero, add_zero, I, if_true]
      norm_num
    rw [hf, hidx]
    exact ⟨_, nz, h.x.sub o.x⟩
  have r := shiftX P hp
  by_cases z : k • P = 0
  · have hf : (fun R : V.Point => xx (k • P + k • R) - xx (P + R))
        = fun R => xx (k • R) - xx (P + R) := by
      funext R
      rw [z, zero_add]
    have hidx : I (k • P - P) + I (k • P + P) - 2 * I (k • P) - 2 * I P = -2 := by
      rw [z]
      simp only [zero_sub, zero_add, I, if_true, neg_eq_zero]
      split_ifs <;> norm_num
    rw [hf, hidx]
    have hsub := h.x.sub ((lead0.mpr r).lower (show (-2 : ℤ) < 0 by decide))
    refine ⟨_, ?_, hsub⟩
    have hc : (1/(k : K)^2 - 0) ≠ 0 := by
      rw [sub_zero]
      exact div_ne_zero one_ne_zero (pow_ne_zero 2 n)
    simpa using hc
  have l := h.shift _ z
  have eq : xx (k • P) = xx P ↔ k • P = P ∨ k • P = -P := by
    generalize he : k • P = Q at z ⊢
    cases P <;> cases Q
    · exact (hp rfl).elim
    · exact (hp rfl).elim
    · exact (z rfl).elim
    · exact Point.X_eq_iff
  by_cases a : xx (k • P) = xx P
  · have pp := o.shift P hp
    have casesEq := eq.mp a
    have d : der V (xx (k • P)) = der V (xx P) := by rw [a]
    by_cases b : yy P = 0
    · have u := (branch P hp).1.mp b
      have w : k • P = P := casesEq.elim id fun e => e.trans u.symm
      have hidx : I (k • P - P) + I (k • P + P) - 2 * I (k • P) - 2 * I P = 2 := by
        have h1 : k • P - P = 0 := by rw [w, sub_self]
        have h2 : k • P + P = 0 := by
          rw [w]
          exact add_eq_zero_iff_eq_neg.mpr u
        simp only [I, z, hp, h1, h2, if_true, if_false]
        norm_num
      rw [hidx]
      have s := (l.2.1 (by rw [w, b])).sub (pp.2.1 b)
      refine ⟨_, ?_, s.congr ?_⟩
      · rw [d, ← mul_sub, one_pow]
        exact mul_ne_zero ((branch _ hp).2 b) (sub_ne_zero.mpr kn)
      · filter_upwards with R
        rw [a]
        ring
    · have u := mt (branch P hp).1.mpr b
      have hidx : I (k • P - P) + I (k • P + P) - 2 * I (k • P) - 2 * I P = 1 := by
        rcases casesEq with hKP | hKP
        · have h1 : k • P - P = 0 := by rw [hKP, sub_self]
          have h2 : k • P + P ≠ 0 := by
            intro e
            rw [hKP] at e
            exact u (add_eq_zero_iff_eq_neg.mp e)
          simp only [I, z, hp, h1, h2, if_true, if_false]
          norm_num
        · have h2 : k • P + P = 0 := by
            rw [hKP, neg_add_cancel]
          have h1 : k • P - P ≠ 0 := by
            intro e
            have e' : k • P = P := sub_eq_zero.mp e
            rw [e'] at hKP
            exact u hKP
          simp only [I, z, hp, h1, h2, if_true, if_false]
          norm_num
      rw [hidx]
      refine ⟨_, ?_, (l.1.sub pp.1).congr ?_⟩
      · have m := NeZero.ne (2 : K)
        rcases casesEq with e | e
        · rw [e]
          have hfac : ((-2 : K) * yy P * (k : K)) - ((-2 : K) * yy P * 1)
              = (-2 : K) * yy P * ((k : K) - 1) := by ring
          rw [hfac]
          exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr m) b)
            (sub_ne_zero.mpr (fun r => kn (by rw [r, one_pow])))
        · rw [e, yneg]
          have hkp : (k : K) + 1 ≠ 0 := by
            intro h0
            apply kn
            linear_combination ((k : K) - 1) * h0
          have hfac : ((-2 : K) * (-yy P) * (k : K)) - ((-2 : K) * yy P * 1)
              = (2 : K) * yy P * ((k : K) + 1) := by ring
          rw [hfac]
          exact mul_ne_zero (mul_ne_zero two_ne_zero b) hkp
      · filter_upwards with R
        rw [a]
        ring
  · have q := not_or.mp (mt eq.mpr a)
    have h1 : k • P - P ≠ 0 := by
      intro e
      exact q.1 (sub_eq_zero.mp e)
    have h2 : k • P + P ≠ 0 := by
      intro e
      exact q.2 (add_eq_zero_iff_eq_neg.mp e)
    have hidx : I (k • P - P) + I (k • P + P) - 2 * I (k • P) - 2 * I P = 0 := by
      simp only [I, z, hp, h1, h2, if_false]
      norm_num
    rw [hidx]
    have j := (l.1.reg (by decide)).add (lc (V := V) (xx (k • P)))
    have j2 : L (fun R => xx (k • P + k • R)) (xx (k • P)) := by
      have j1 : L (fun R => (xx (k • P + k • R) - xx (k • P)) + xx (k • P))
          (0 + xx (k • P)) := j
      have j3 : L (fun R => xx (k • P + k • R)) (0 + xx (k • P)) := by
        apply j1.congr
        filter_upwards with R
        ring
      exact j3.cast (by ring)
    exact ord0 (j2.sub r) (sub_ne_zero.mpr a)

lemma evenSum (h : ∀ R, f (-R) = f R) (d : V.Point → ℤ)
    (l : ∀ P, Ord (atP f P) (d P)) (e : d 0 < 0) :
    ∀ᶠ S : Finset V.Point in atTop, ∑ P ∈ S, d P = 0 := by
  have g : Ord f (d 0) := by
    apply (l 0).congr
    filter_upwards with R
    simp [atP]
  obtain ⟨a,n,r⟩ := oc.div g
  have w : ¬ ∀ᶠ R in cofinite, 1 / f R = 0 := by
    intro z
    obtain ⟨R,i,j⟩ := (z.and (r.nz n)).exists
    exact j i
  obtain ⟨m,k,s⟩ := evenBalance (r.reg (by omega)) (by intro R; rw [h]) w
  have eq : ∀ P, m P = 0-d P := fun P => (k P).unique (oc.div (l P))
  simpa [eq,Finset.sum_neg_distrib] using s

lemma countK (k : ℕ) (hk : 0 < k)
    (h : ∀ i : ℕ, 0 < i → i ≤ k → (i : K) ≠ 0) :
    ∀ᶠ S : Finset V.Point in atTop, ∑ P ∈ S, I (k • P) = (k : ℤ)^2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have one : ∀ᶠ S : Finset V.Point in atTop, ∑ P ∈ S, I P = 1 := by
      filter_upwards [emem (0 : V.Point)] with S i
      simp [I,i]
    match k with
    | 0 => omega
    | 1 => simpa using one
    | 2 =>
      have s := evenSum (f := fun R : V.Point => yy R*yy R) (by simp [yneg])
        (fun P => (I (2 • P)-4*I P)+(I (2 • P)-4*I P))
        (fun P => (ordY P).mul (ordY P)) (by norm_num [I])
      filter_upwards [one,s] with S i j
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,i] at j
      norm_num at j ⊢; linarith
    | k+3 =>
      have z := nearN (V := V) (k+2) (by omega) (fun i a b => h i a (by omega))
      have kn : ((k+2 : ℕ) : K)^2 ≠ 1 := by
        have a := h (k+1) (by omega) (by omega)
        have b := h (k+3) (by omega) le_rfl
        intro r
        apply mul_ne_zero a b
        push_cast at r ⊢
        linear_combination r
      have s := evenSum (f := fun R : V.Point => xx ((k+2) • R)-xx R)
        (by simp [smul_neg,xneg]) _ (diffOrder _ z kn) (by norm_num [I])
      filter_upwards [one,s,ih (k+1) (by omega) (by omega) (fun i a b => h i a (by omega)),
        ih (k+2) (by omega) (by omega) (fun i a b => h i a (by omega))] with S i j r t
      have a (P : V.Point) : ((k+2 : ℕ) : ℤ) • P-P = (k+1) • P := by
        rw [natCast_zsmul,succ_nsmul,add_sub_cancel_right]
      have b (P : V.Point) : ((k+2 : ℕ) : ℤ) • P+P = (k+3) • P := by
        rw [natCast_zsmul,← succ_nsmul]
      simp only [a,b,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,i,r,t] at j
      push_cast at j ⊢
      linarith

-- Functions implementing translations of n times the origin.
def mill (P : V.Point) : ℕ → V.Point → K
  | 0 => fun _ => 1
  | 1 => fun _ => 1
  | k+2 => fun R => mill P (k+1) R ^ 2 /
      (mill P k R * (xx (R+(k+1) • P)-xx P))

def F (n : ℕ) (P : V.Point) := if P = 0 then fun _ : V.Point => (1 : K) else mill P n
def Lift (n : ℕ) (P : V.Point) (f : V.Point → K) :=
  ∀ X, Ord (atP f X) ((n : ℤ)*(I (X+P)-I X))

omit [IsAlgClosed K] [V.IsElliptic] in
lemma millOrd (P : V.Point) (hp : P ≠ 0) (k : ℕ) (X : V.Point) :
    Ord (atP (mill P k) X)
      ((k : ℤ)*(I (X+P)-I X)+I X-I (X+k • P)) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    have hfun : atP (mill P 0) X = fun _ : V.Point => (1 : K) := by
      funext R
      simp [atP, mill]
    have hidx : ((0 : ℕ) : ℤ) * (I (X + P) - I X) + I X - I (X + (0 : ℕ) • P) = 0 := by
      simp
    rw [hfun, hidx]
    exact oc (V := V)
  | one =>
    have hfun : atP (mill P 1) X = fun _ : V.Point => (1 : K) := by
      funext R
      simp [atP, mill]
    have hidx : ((1 : ℕ) : ℤ) * (I (X + P) - I X) + I X - I (X + (1 : ℕ) • P) = 0 := by
      simp only [Nat.cast_one, one_mul, one_smul]
      ring
    rw [hfun, hidx]
    exact oc (V := V)
  | more k a b =>
    have w := ordX (X+(k+1) • P) P hp
    have z := (b.pow 2).div (a.mul w)
    apply Ord.congr (z.cast ?_)
    · filter_upwards with R
      simp only [atP,mill]
      rw [add_right_comm X R]
    · rw [show X+(k+1) • P-P = X+k • P by rw [succ_nsmul,← add_assoc,add_sub_cancel_right],
        show X+(k+1) • P+P = X+(k+2) • P by rw [add_assoc,← succ_nsmul]]
      push_cast
      ring

variable {P Q U : V.Point} {n : ℕ}

omit [IsAlgClosed K] [V.IsElliptic] in
lemma canonical (hp : n • P = 0) : Lift n P (F n P) := by
  intro X
  by_cases e : P = 0
  · have hfun : atP (F n P) X = fun _ : V.Point => (1 : K) := by
      funext R
      simp [atP, F, e]
    have hidx : (n : ℤ) * (I (X + P) - I X) = 0 := by
      simp [e]
    rw [hfun, hidx]
    exact oc (V := V)
  · have hfun : atP (F n P) X = atP (mill P n) X := by
      simp [F, e]
    rw [hfun]
    exact (millOrd P e n X).cast (by rw [hp, add_zero]; ring)

omit [NeZero (2 : K)] [IsAlgClosed K] [V.IsElliptic] in
lemma shiftEv {p : V.Point → Prop} (h : ∀ᶠ R in cofinite, p R) (P : V.Point) :
    ∀ᶠ R in cofinite, p (R+P) := (Equiv.addRight P).injective.tendsto_cofinite.eventually h

lemma proportional (h : ∀ X, Ord (atP (fun R => f R / g R) X) 0)
    (k : ∀ᶠ R in cofinite, g R ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ ∀ᶠ R in cofinite, f R = a*g R := by
  have w : Ord (fun R => f R/g R) 0 := by
    apply (h 0).congr
    filter_upwards with R
    simp [atP]
  obtain ⟨a,ha,l⟩ := w
  have e := rigid (fun X => by
    obtain ⟨b,_,u⟩ := h X
    exact ⟨b,lead0.mp u⟩) (lead0.mp l)
  refine ⟨a,ha,?_⟩
  filter_upwards [e,k] with R r t
  exact (div_eq_iff t).mp r

omit [IsAlgClosed K] [V.IsElliptic] in
lemma Lift.nz (h : Lift n P f) : ∀ᶠ R in cofinite, f R ≠ 0 := by
  simpa [atP] using (h 0).nz
lemma Lift.prop (h : Lift n P f) (k : Lift n P g) :
    ∃ a : K, a ≠ 0 ∧ ∀ᶠ R in cofinite, f R = a*g R :=
  proportional (fun X => ((h X).div (k X)).cast (sub_self _)) k.nz

def comp (P : V.Point) (f g : V.Point → K) (R : V.Point) := f R*g (R+P)
omit [IsAlgClosed K] [V.IsElliptic] in
lemma Lift.compL (h : Lift n P f) (k : Lift n Q g) :
    Lift n (P+Q) (comp P f g) := by
  intro X
  apply Ord.congr (((h X).mul (k (X+P))).cast (j := (n : ℤ)*(I (X+(P+Q))-I X)) (by rw [← add_assoc]; ring))
  filter_upwards with R
  simp [atP,comp,add_right_comm X R P]

abbrev Comm (P Q : V.Point) (f g : V.Point → K) (a : K) :=
  ∀ᶠ R in cofinite, f R*g (R+P) = a*(g R*f (R+Q))

omit [NeZero (2 : K)] [IsAlgClosed K] [V.IsElliptic] in
lemma scaleComm {f' g' : V.Point → K} (h : Comm P Q f g a) {c d : K}
    (i : ∀ᶠ R in cofinite, f' R = c*f R) (j : ∀ᶠ R in cofinite, g' R = d*g R) :
    Comm P Q f' g' a := by
  filter_upwards [h,i,j,shiftEv i Q,shiftEv j P] with R r s t v w
  rw [s,t,v,w]
  linear_combination c*d*r

def pair (n : ℕ) (P Q : V.Point) : K :=
  if h : ∃ a : K, a ≠ 0 ∧ Comm P Q (F n P) (F n Q) a then h.choose else 1

lemma pairSpec (hp : n • P = 0) (hq : n • Q = 0) :
    pair n P Q ≠ 0 ∧ Comm P Q (F n P) (F n Q) (pair n P Q) := by
  have x := (canonical hp).compL (canonical hq)
  have y := (canonical hq).compL (canonical hp)
  rw [add_comm Q P] at y
  have he : ∃ a : K, a ≠ 0 ∧ Comm P Q (F n P) (F n Q) a := x.prop y
  unfold pair
  rw [dif_pos he]
  exact he.choose_spec

lemma pairEq (hp : n • P = 0) (hq : n • Q = 0)
    (l : Lift n P f) (m : Lift n Q g) (h : Comm P Q f g a) : pair n P Q = a := by
  obtain ⟨c,_,i⟩ := (canonical hp).prop l
  obtain ⟨d,_,j⟩ := (canonical hq).prop m
  obtain ⟨R,r,s,v,w⟩ := ((pairSpec hp hq).2.and ((scaleComm h i j).and
    ((canonical hq).nz.and (shiftEv (canonical hp).nz Q)))).exists
  exact mul_right_cancel₀ (mul_ne_zero v w) (r.symm.trans s)

lemma pairSelf (hp : n • P = 0) : pair n P P = 1 :=
  pairEq hp hp (canonical hp) (canonical hp) (by simp [Comm])
lemma pairSwap (hp : n • P = 0) (hq : n • Q = 0) :
    pair n Q P = (pair n P Q)⁻¹ := by
  apply pairEq hq hp (canonical hq) (canonical hp)
  obtain ⟨z,h⟩ := pairSpec hp hq
  filter_upwards [h] with R e
  rw [e,inv_mul_cancel_left₀ z]

lemma pairAdd (hp : n • P = 0) (hq : n • Q = 0) (hu : n • U = 0) :
    pair n (P+Q) U = pair n P U*pair n Q U := by
  have z : n • (P+Q) = 0 := by rw [smul_add,hp,hq,zero_add]
  apply pairEq z hu
    ((canonical hp).compL (canonical hq)) (canonical hu)
  filter_upwards [(pairSpec hp hu).2,shiftEv (pairSpec hq hu).2 P] with R e d
  unfold comp
  rw [← add_assoc,add_right_comm R U P]
  linear_combination F n P R*d + pair n Q U*F n Q (R+P+U)*e

omit [NeZero (2 : K)] [IsAlgClosed K] [V.IsElliptic] in
lemma dead (hp : n • P = 0) (a : ℤ) : n • (a • P) = 0 := by
  rw [smul_comm,hp,smul_zero]
lemma pairZ (hp : n • P = 0) (hq : n • Q = 0) (a : ℤ) :
    pair n (a • P) Q = pair n P Q ^ a := by
  have nz := (pairSpec hp hq).1
  induction a using Int.induction_on with
  | zero =>
    simp only [zero_smul,zpow_zero]
    exact pairEq (P := (0 : V.Point)) (smul_zero n) hq (canonical (smul_zero n)) (canonical hq)
      (by simp [Comm,F])
  | succ i ih =>
    rw [add_smul,one_smul,pairAdd (dead hp _) hp hq,ih,zpow_add₀ nz,zpow_one]
  | pred i ih =>
    rw [zpow_sub₀ nz,zpow_one,eq_div_iff nz,← pairAdd (dead hp _) hp hq,
      sub_smul,one_smul,sub_add_cancel,ih]

lemma pairRight (hp : n • P = 0) (hq : n • Q = 0) (hu : n • U = 0) (c d : ℤ) :
    pair n P (c • Q+d • U) = pair n P Q ^ c * pair n P U ^ d := by
  have z : n • (c • Q+d • U) = 0 := by rw [smul_add,dead hq,dead hu,zero_add]
  rw [pairSwap z hp,
    pairAdd (dead hq c) (dead hu d) hp,pairZ hq hp,pairZ hu hp,
    pairSwap hp hq,pairSwap hp hu,inv_zpow,inv_zpow,mul_inv,inv_inv,inv_inv]

lemma detPair (hp : n • P = 0) (hq : n • Q = 0) (a b c d : ℤ) :
    pair n (a • P+b • Q) (c • P+d • Q) = pair n P Q ^ (a*d-b*c) := by
  have z : n • (c • P+d • Q) = 0 := by rw [smul_add,dead hp,dead hq,zero_add]
  rw [pairAdd (dead hp a) (dead hq b) z,pairZ hp z,pairZ hq z,
    pairRight hp hp hq,pairRight hq hp hq,pairSelf hp,pairSelf hq,pairSwap hp hq,
    one_zpow,one_zpow,one_mul,mul_one,inv_zpow,inv_zpow,← zpow_mul,← zpow_mul,
    mul_comm d a,mul_comm c b,← div_eq_mul_inv,← zpow_sub₀ (pairSpec hp hq).1]

-- Equivariance uses the specific functions, so no choice of normalizing constants enters.
lemma equivariance (p : ℕ) (φ : V.Point →+ V.Point) (inj : Function.Injective φ)
    (x : ∀ R, xx (φ R) = xx R ^ p) (σ : K →+* K) (s : ∀ a, σ a = a^p)
    (hp : n • P = 0) (hq : n • Q = 0) :
    pair n (φ P) (φ Q) = pair n P Q ^ p := by
  have m (A R : V.Point) (i : ℕ) : mill (φ A) i (φ R) = σ (mill A i R) := by
    induction i using Nat.twoStepInduction with
    | zero => simp [mill]
    | one => simp [mill]
    | more k a b =>
      simp only [mill,map_div₀,map_mul,map_pow,map_sub,a,b,← map_nsmul,← map_add]
      rw [x,x,s (xx (R+(k+1) • A)),s (xx A)]
  have v (A R : V.Point) : F n (φ A) (φ R) = σ (F n A R) := by
    have t : φ A = 0 ↔ A = 0 := ⟨fun h => inj (h.trans (map_zero φ).symm),fun h => by rw [h,map_zero]⟩
    simp only [F,t]
    split
    · exact (map_one _).symm
    · exact m _ _ _
  have i : n • φ P = 0 := by rw [← map_nsmul,hp,map_zero]
  have j : n • φ Q = 0 := by rw [← map_nsmul,hq,map_zero]
  obtain ⟨R,e,k,r,t⟩ := ((inj.tendsto_cofinite.eventually (pairSpec i j).2).and
    ((pairSpec hp hq).2.and ((canonical hq).nz.and (shiftEv (canonical hp).nz Q)))).exists
  simp only [← map_add,v] at e
  have y := congrArg σ k
  simp only [map_mul] at y
  rw [← s]
  exact mul_right_cancel₀ (mul_ne_zero ((map_ne_zero_iff _ σ.injective).mpr r)
    ((map_ne_zero_iff _ σ.injective).mpr t)) (e.symm.trans y)

-- A cyclic subgroup of odd order. Replace n[O] by the sum of its points.
def J (H : AddSubgroup V.Point) (R : V.Point) : ℤ := if R ∈ H then 1 else 0

omit [NeZero (2 : K)] [IsAlgClosed K] [V.IsElliptic] in
lemma jadd (H : AddSubgroup V.Point) (R : V.Point) (h : P ∈ H) : J H (R+P) = J H R := by
  have e : R+P ∈ H ↔ R ∈ H :=
    ⟨fun k => by simpa using H.sub_mem k h,fun k => H.add_mem k h⟩
  simp [J,e]

omit [NeZero (2 : K)] [IsAlgClosed K] [V.IsElliptic] in
lemma jsum (H : AddSubgroup V.Point) [Fintype H] (R : V.Point) :
    ∑ T : H, I (R+T.val) = J H R := by
  by_cases k : R ∈ H
  · let A : H := ⟨-R,H.neg_mem k⟩
    rw [Finset.sum_eq_single A]
    · simp [A,J,I,k]
    · intro T _ e
      have ne : R+T.val ≠ 0 := fun w => e (Subtype.ext (show T.val = -R from
        add_eq_zero_iff_eq_neg.mp ((add_comm _ _).trans w)))
      simp [I,ne]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [J,k]
    intro T _
    have ne : R+T.val ≠ 0 := fun w => k ((add_eq_zero_iff_eq_neg.mp w).symm ▸ H.neg_mem T.property)
    simp [I,ne]

omit [IsAlgClosed K] [V.IsElliptic] in
lemma changeDiv (H : AddSubgroup V.Point) [Fintype H] (size : Fintype.card H = n)
    (odd : Odd n) (kill : ∀ T : H, n • T.val = 0) :
    ∃ h : V.Point → K, ∀ X, Ord (atP h X) (J H X-n*I X) := by
  obtain ⟨k,hk⟩ := odd
  let v (T : H) (R : V.Point) := if T.val = 0 then (1 : K) else xx R-xx T.val
  let b (T : H) (X : V.Point) := I (X-T.val)+I (X+T.val)-2*I X
  have hv (T : H) (X : V.Point) : Ord (atP (v T) X) (b T X) := by
    by_cases e : T.val = 0
    · have hfun : atP (v T) X = fun _ : V.Point => (1 : K) := by
        funext R
        simp only [atP, v]
        rw [if_pos e]
      have r : b T X = 0 := by
        simp [b, e]
        ring
      rw [hfun, r]
      exact oc (V := V)
    · have hfun : atP (v T) X = atP (fun R : V.Point => xx R - xx T.val) X := by
        funext R
        simp only [atP, v]
        rw [if_neg e]
      rw [hfun]
      exact ordX X T.val e
  refine ⟨fun R => ∏ T : H, v T R^(k+1)/F n T.val R,fun X => ?_⟩
  have q := Ord.prod (V := V) Finset.univ
    (fun T : H => fun R => v T (X+R)^(k+1)/F n T.val (X+R))
    (fun T => ((k+1 : ℕ) : ℤ)*b T X-(n : ℤ)*(I (X+T.val)-I X))
    (fun T _ => ((hv T X).pow _).div (canonical (kill T) X))
  apply q.cast
  have e : ∑ T : H, I (X-T.val) = J H X := by
    simpa [sub_eq_add_neg] using
      ((Equiv.sum_comp (Equiv.neg H) (fun T : H => I (X+T.val))).trans (jsum H X))
  simp only [b,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,e,jsum,
    Finset.sum_const,Finset.card_univ,size,nsmul_eq_mul]
  rw [hk]
  push_cast
  ring

omit [NeZero (2 : K)] [IsAlgClosed K] [V.IsElliptic] in
lemma translateOrd (h : Ord (atP f (P+Q)) i) :
    Ord (atP (fun R => f (R+Q)) P) i := by
  apply h.congr
  filter_upwards with R
  simp only [atP,add_right_comm P Q R]

lemma invariant (H : AddSubgroup V.Point) (hq : n • Q = 0)
    (kill : ∀ T : H, n • T.val = 0) (comm : ∀ T : H, pair n T.val Q = 1)
    (h : V.Point → K) (hh : ∀ X, Ord (atP h X) (J H X-n*I X)) :
    ∃ g : V.Point → K, (∀ X, Ord (atP g X) (J H (X+Q)-J H X)) ∧
      ∀ T : H, ∀ᶠ R in cofinite, g (R+T.val) = g R := by
  refine ⟨fun R => F n Q R * h (R+Q) / h R,fun X => ?_,fun T => ?_⟩
  · exact (((canonical hq X).mul (translateOrd (hh (X+Q)))).div (hh X)).cast (by ring)
  · have l : Lift n T.val (fun R => h R / h (R+T.val)) := by
      intro X
      exact ((hh X).div (translateOrd (hh (X+T.val)))).cast (by rw [jadd H X T.property]; ring)
    obtain ⟨c,hc,e⟩ := l.prop (canonical (kill T))
    have w := scaleComm (pairSpec (kill T) hq).2 e
      (show ∀ᶠ R in cofinite, F n Q R = 1*F n Q R by simp)
    rw [comm T] at w
    have hn : ∀ᶠ R in cofinite, h R ≠ 0 := by simpa [atP] using (hh 0).nz
    filter_upwards [w,hn,shiftEv hn T.val,shiftEv hn (Q+T.val)] with R a b d k
    rw [← add_assoc] at k
    rw [add_right_comm R T.val Q]
    rw [one_mul] at a
    field_simp at a ⊢; linear_combination a

-- The odd part of an invariant function cannot have simple poles exactly on H.
-- Divide by the product of translated Y coordinates. At every other zero of
-- this product, negation is translation by a member of H.
lemma oddObstruction (H : AddSubgroup V.Point) [Fintype H]
    (two : ∀ T ∈ H, (2 : ℕ) • T = 0 → T = 0) (out : Q ∉ H)
    (g : V.Point → K) (ord : ∀ X, Ord (atP g X) (J H (X+Q)-J H X))
    (inv : ∀ T : H, ∀ᶠ R in cofinite, g (R+T.val) = g R) : False := by
  let y (R : V.Point) := ∏ T : H, yy (R+T.val)
  let d (X : V.Point) := ∑ T : H, I (2 • (X+T.val))
  have dy (X : V.Point) : Ord (atP y X) (d X-4*J H X) := by
    have l := Ord.prod (V := V) Finset.univ (fun T : H => fun R => yy (X+R+T.val))
      (fun T => I (2 • (X+T.val))-4*I (X+T.val))
      (fun T _ => translateOrd (ordY (X+T.val)))
    exact l.cast (by
      simp only [d]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, jsum])
  have ds (X : V.Point) : d X = 0 ∨ (d X = 1 ∧ 2 • X ∈ H) := by
    by_cases e : ∃ T : H, 2 • (X+T.val) = 0
    · obtain ⟨T,t⟩ := e
      right
      constructor
      · unfold d
        rw [Finset.sum_eq_single T]
        · simp only [I, if_pos t]
        · intro U _ h
          have z : 2 • (X+U.val) ≠ 0 := by
            intro r
            apply h
            apply Subtype.ext
            apply sub_eq_zero.mp
            apply two _ (H.sub_mem U.property T.property)
            rw [show U.val-T.val = (X+U.val)-(X+T.val) by abel,smul_sub,r,t,sub_zero]
          simp only [I, if_neg z]
        · simp
      · rw [smul_add,add_eq_zero_iff_eq_neg] at t
        rw [t]
        exact H.neg_mem (H.nsmul_mem T.property _)
    · left
      apply Finset.sum_eq_zero
      intro T _
      have hz : 2 • (X+T.val) ≠ 0 := fun r => e ⟨T, r⟩
      simp only [I, if_neg hz]
  let z (R : V.Point) := (g R-g (-R))/y R
  have pole (X : V.Point) (hx : X ∈ H) : L (atP z X) 0 := by
    have m (U : V.Point) (hu : U ∈ H) : Ord (atP g U) (-1) := by
      have ne : U+Q ∉ H := fun k => out (by simpa using H.sub_mem k hu)
      simpa [J,hu,ne] using ord U
    obtain ⟨a,_,i⟩ := m X hx
    obtain ⟨b,_,j⟩ := m (-X) (H.neg_mem hx)
    obtain ⟨c,hc,k⟩ := dy X
    have v : Lead (fun R => g (-(X+R))) (-1) (-b) := by
      have lj : L (fun R => g (-X + R) / t R ^ (-1 : ℤ)) b := by
        simpa [Lead, atP] using j
      have r0 := (lc (-1)).mul (L.reflect lj)
      have r1 : L (fun R => -(g (-X + -R) / t (-R) ^ (-1 : ℤ))) ((-1) * b) := by
        apply r0.congr
        filter_upwards with R
        ring
      have r : L (fun R => -(g (-X + -R) / t (-R) ^ (-1 : ℤ))) (-b) :=
        r1.cast (by ring)
      apply r.congr
      filter_upwards with R
      rw [show -(X+R) = -X + -R by abel]
      simp only [tneg, zpow_neg_one, inv_neg, div_neg, neg_neg]
    apply ((i.sub v).div k hc).reg
    have e := ds X
    simp only [J,hx,if_true]
    omega
  have regular (X : V.Point) (hx : X ∉ H) : ∃ a, L (atP g X) a := by
    obtain ⟨a,_,l⟩ := ord X
    by_cases e : X+Q ∈ H
    · exact ⟨0,l.reg (by simp [J,hx,e])⟩
    · exact ⟨a,lead0.mp (by simpa [J,hx,e] using l)⟩
  have all (X : V.Point) : ∃ a, L (atP z X) a := by
    by_cases hx : X ∈ H
    · exact ⟨0,pole X hx⟩
    obtain ⟨a,i⟩ := regular X hx
    obtain ⟨b,j⟩ := regular (-X) (by simpa using hx)
    have r : L (fun R => g (-(X+R))) b := by
      have hr := j.reflect
      apply hr.congr
      filter_upwards with R
      simp only [atP]
      rw [show -X + -R = -(X+R) by abel]
    obtain ⟨c,hc,k⟩ := dy X
    simp only [J,hx,if_false,mul_zero,sub_zero] at k
    rcases ds X with e|⟨e,m⟩
    · rw [e] at k
      exact ⟨_,(i.sub r).div (lead0.mp k) hc⟩
    · rw [e] at k
      have ab : a = b := by
        apply i.unique
        apply j.congr
        filter_upwards [shiftEv (inv ⟨2 • X,m⟩) (-X)] with R w
        change g (R + -X+2 • X) = g (R + -X) at w
        rw [two_smul,show R + -X+(X+X) = X+R by abel,add_comm R (-X)] at w
        exact w.symm
      subst b
      have l := i.sub r
      rw [sub_self] at l
      obtain ⟨d,v⟩ := l.factor
      have u : L (fun R => atP y X R / t R) c := by simpa [Lead] using k
      refine ⟨_,(v.div u hc).congr ?_⟩
      filter_upwards [tn] with R ht
      rw [div_div_div_cancel_right₀ ht]; rfl
  have zz : L z 0 := by
    apply (pole 0 H.zero_mem).congr
    filter_upwards with R
    simp [atP]
  have eq := rigid all zz
  have yn : ∀ᶠ R in cofinite, y R ≠ 0 := by
    filter_upwards [(dy 0).nz] with R hR
    simpa [atP] using hR
  have o : Ord g (-1) := by
    have h0 := ord 0
    have h1 : J H (0 + Q) - J H 0 = -1 := by
      simp [J, out, (AddSubgroup.zero_mem H)]
    have h2 := h0.cast h1
    apply h2.congr
    filter_upwards with R
    simp [atP]
  obtain ⟨a,ha,l⟩ := o
  have m : Lead g (-1) (-a) := by
    have lL : L (fun R => g R / t R ^ (-1 : ℤ)) a := by
      simpa [Lead] using l
    have r0 := (lc (-1)).mul (L.reflect lL)
    have r1 : L (fun R => -(g (-R) / t (-R) ^ (-1 : ℤ))) ((-1) * a) := by
      apply r0.congr
      filter_upwards with R
      ring
    have r : L (fun R => -(g (-R) / t (-R) ^ (-1 : ℤ))) (-a) :=
      r1.cast (by ring)
    have v : Lead (fun R => g (-R)) (-1) (-a) := by
      apply r.congr
      filter_upwards with R
      simp only [tneg, zpow_neg_one, inv_neg, div_neg, neg_neg]
    apply v.congr
    filter_upwards [eq,yn] with R e n
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right n)).symm
  have w := L.unique l m
  apply mul_ne_zero (NeZero.ne (2 : K)) ha
  linear_combination w

lemma noncyclic [Fact n.Prime] (small : ∀ i : ℕ, 0 < i → i ≤ n → (i : K) ≠ 0)
    (hp : n • P = 0) (all : ∀ R : V.Point, n • R = 0 → R ∈ AddSubgroup.zmultiples P) :
    False := by
  have pr : n.Prime := Fact.out
  let H := AddSubgroup.zmultiples P
  have size : Nat.card H ≤ n := by
    unfold H
    rw [Nat.card_zmultiples]
    exact Nat.le_of_dvd pr.pos (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hp)
  have pos : 0 < Nat.card H := by
    unfold H
    rw [Nat.card_zmultiples]
    by_contra! e
    have u := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hp
    rw [Nat.eq_zero_of_le_zero e,zero_dvd_iff] at u
    exact pr.ne_zero u
  let finH : Finite H := (Nat.card_pos_iff.mp pos).2
  let fintypeH := Fintype.ofFinite H
  obtain ⟨S,s⟩ := (countK (V := V) n pr.pos small).exists
  unfold I at s
  rw [Finset.sum_boole] at s
  let T := S.filter fun R => n • R = 0
  let e : T → H := fun R => ⟨R.val,all R.val (Finset.mem_filter.mp R.property).2⟩
  have le := Fintype.card_le_of_injective e
    (fun x y h => Subtype.ext (congrArg (fun z : H => z.val) h))
  rw [Fintype.card_coe,← Nat.card_eq_fintype_card] at le
  have eq : T.card = n^2 := by exact_mod_cast s
  have l := pr.two_le
  nlinarith

lemma twoPair (hp : (2 : ℕ) • P = 0) (hq : (2 : ℕ) • Q = 0)
    (p : P ≠ 0) (out : Q ∉ AddSubgroup.zmultiples P) : pair 2 P Q ≠ 1 := by
  have q : Q ≠ 0 := fun e => out (e.symm ▸ (AddSubgroup.zmultiples P).zero_mem)
  have e : xx P ≠ xx Q := by
    intro h
    have k : P = Q ∨ P = -Q := by
      cases P <;> cases Q
      · exact (p rfl).elim
      · exact (p rfl).elim
      · exact (q rfl).elim
      · exact Point.X_eq_iff.mp h
    apply out
    rcases k with rfl|rfl
    · exact AddSubgroup.mem_zmultiples _
    · exact ⟨-1,by simp⟩
  have l (T : V.Point) (t : T ≠ 0) (r : (2 : ℕ) • T = 0) :
      Lift 2 T (fun X => xx X-xx T) := by
    intro X
    have j : T = -T := add_eq_zero_iff_eq_neg.mp (by rwa [two_smul] at r)
    have hTX : X - T = X + T := by
      rw [sub_eq_add_neg, ← j]
    have he : I (X - T) + I (X + T) - 2 * I X = (2 : ℤ) * (I (X + T) - I X) := by
      rw [hTX]
      ring
    exact (ordX X T t).cast he
  obtain ⟨a,ha,i⟩ := (l P p hp).prop (canonical hp)
  obtain ⟨b,hb,j⟩ := (l Q q hq).prop (canonical hq)
  have w := scaleComm (pairSpec hp hq).2 i j
  intro z
  rw [z] at w
  have v := (origin.diff (xx P)).mul (lead0.mpr ((shiftX P p).sub (lc (xx Q))))
  have r := (origin.diff (xx Q)).mul (lead0.mpr ((shiftX Q q).sub (lc (xx P))))
  have k := L.unique (Lead.congr v (g := fun R => (xx R-xx Q)*(xx (Q+R)-xx P)) (by
    filter_upwards [w] with R t
    simpa [add_comm] using t)) r
  simp only [one_pow,div_one,one_mul] at k
  apply mul_ne_zero (NeZero.ne (2 : K)) (sub_ne_zero.mpr e)
  linear_combination k

lemma nontrivialPair [Fact n.Prime] (small : ∀ i : ℕ, 0 < i → i ≤ n → (i : K) ≠ 0)
    (hp : n • P = 0) (hq : n • Q = 0)
    (gen : ∀ R : V.Point, n • R = 0 → ∃ a b : ℤ, R = a • P+b • Q) : pair n P Q ≠ 1 := by
  have pr : n.Prime := Fact.out
  have p : P ≠ 0 := by
    intro e
    apply noncyclic small hq
    intro R h
    obtain ⟨a,b,rfl⟩ := gen R h
    exact ⟨b,by simp [e]⟩
  let H := AddSubgroup.zmultiples P
  have out : Q ∉ H := by
    intro e
    apply noncyclic small hp
    intro R h
    obtain ⟨a,b,rfl⟩ := gen R h
    exact H.add_mem (H.zsmul_mem (AddSubgroup.mem_zmultiples P) a) (H.zsmul_mem e b)
  rcases pr.eq_two_or_odd' with rfl|odd
  · exact twoPair hp hq p out
  have card : Nat.card H = n := by
    unfold H
    rw [Nat.card_zmultiples]
    exact addOrderOf_eq_prime hp p
  let finH : Finite H := (Nat.card_pos_iff.mp (show 0 < Nat.card H by rw [card]; exact pr.pos)).2
  let fintypeH := Fintype.ofFinite H
  have size : Fintype.card H = n := (Nat.card_eq_fintype_card.symm).trans card
  have kill (T : H) : n • T.val = 0 := by
    obtain ⟨a,h⟩ := AddSubgroup.mem_zmultiples_iff.mp T.property
    rw [← h,dead hp]
  have two (T : V.Point) (e : T ∈ H) (k : (2 : ℕ) • T = 0) : T = 0 := by
    have z := kill ⟨T,e⟩
    change n • T = 0 at z
    obtain ⟨a,h⟩ := odd
    rwa [h,add_smul,one_smul,mul_comm 2,mul_smul,k,smul_zero,zero_add] at z
  intro e
  have cm (T : H) : pair n T.val Q = 1 := by
    obtain ⟨a,h⟩ := AddSubgroup.mem_zmultiples_iff.mp T.property
    rw [← h,pairZ hp hq,e,one_zpow]
  obtain ⟨h,hh⟩ := changeDiv H size odd kill
  obtain ⟨g,r,s⟩ := invariant H hq kill cm h hh
  exact oddObstruction H two out g r s

lemma determinant [Fact n.Prime] (small : ∀ i : ℕ, 0 < i → i ≤ n → (i : K) ≠ 0)
    (hp : n • P = 0) (hq : n • Q = 0)
    (gen : ∀ R : V.Point, n • R = 0 → ∃ a b : ℤ, R = a • P+b • Q)
    (p : ℕ) (φ : V.Point →+ V.Point) (inj : Function.Injective φ)
    (x : ∀ R, xx (φ R) = xx R ^ p) (σ : K →+* K) (s : ∀ a, σ a = a^p)
    (a b c d : ℤ) (i : φ P = a • P+b • Q) (j : φ Q = c • P+d • Q) :
    (n : ℤ) ∣ a*d-b*c-p := by
  have z := (pairSpec hp hq).1
  have ne := nontrivialPair small hp hq gen
  let w : Kˣ := Units.mk0 (pair n P Q) z
  have r : w^n = 1 := by
    have e := pairZ hp hq (n : ℤ)
    rw [natCast_zsmul,hp,zpow_natCast] at e
    have u : pair n (0 : V.Point) Q = 1 :=
      pairEq (P := (0 : V.Point)) (smul_zero n) hq (canonical (smul_zero n)) (canonical hq) (by simp [Comm,F])
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact e.symm.trans u
  have o : orderOf w = n := orderOf_eq_prime r (fun h => ne (congrArg Units.val h))
  have e := equivariance p φ inj x σ s hp hq
  rw [i,j,detPair hp hq] at e
  rw [← o]
  apply orderOf_dvd_sub_iff_zpow_eq_zpow.mpr
  apply Units.ext
  rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val]
  exact e

end ThetaDet
end

theorem OMA.solution : OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro W p _ hp hd K _ _ _ n pr lt P Q hP hQ gen f a b c d h k
  let factPrime : Fact n.Prime := ⟨pr⟩
  have small (i : ℕ) (hi : 0 < i) (le : i < p) : (i : K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt hi le
  let neZero2 : NeZero (2 : K) := ⟨by simpa using small 2 (by decide) (by omega)⟩
  let ell : (W.baseChange K).IsElliptic := ⟨by
    rw [WeierstrassCurve.baseChange,W.map_Δ,isUnit_iff_ne_zero]
    exact fun e => hd ((CharP.intCast_eq_zero_iff K p W.Δ).mp e)⟩
  refine ThetaDet.determinant (V := (W.baseChange K).toAffine) (n := n)
    (fun i hi le => small i hi (le.trans_lt lt)) hP hQ gen p f
    (WeierstrassCurve.Affine.Point.map_injective (W' := W) (frobenius K p).toIntAlgHom) ?_ (frobenius K p) (fun _ => rfl) a b c d h k
  intro R
  cases R with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def,map_zero]
    change (1 : K) = 1 ^ p
    rw [one_pow]
  | some x y r =>
    unfold f
    rw [WeierstrassCurve.Affine.Point.map_some]; rfl
