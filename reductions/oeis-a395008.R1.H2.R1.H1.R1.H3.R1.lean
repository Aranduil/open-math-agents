import OMAReductions.R_oeis_a395008_R1_H2_R1_H1_R1
import Mathlib

-- Reduction oeis-a395008.R1.H2.R1.H1.R1.H3.R1 of step oeis-a395008.R1.H2.R1.H1.R1.H3
-- Credit: @Daikine-yurp

namespace OMA.R_oeis_a395008_R1_H2_R1_H1_R1_H3_R1

/- Signed means, rational rotations, and a one-variable sieve for A395008.

Write n=3m. The first part gives an exact formula for the smallest possible
spread in terms of a nonnegative signed mean t and an Eisenstein norm.
The theorem through proves a stronger bound for 384 ≤ m < 24·2^26 by
enumerating an integral diagonal form with bit operations in the kernel.
There are 20 intervals in each of 10 residue classes, with 50 explicit
triples for the positions left over.

The next part works at every scale. When −n is a nonzero square modulo
5, 11 or 17, rational orthogonal transformations give a shorter spread.
For 17, a failure of the first moves forces a narrow cone. Two inverse
rotations preserving that cone yield divisibility by every power of 17,
and the only possible axis is incompatible with 9 ∤ n.

Consequently it suffices to consider m square modulo 935. In each of
the two classes modulo 3 we ask for just one mean in either of two bands.
Theorems bandOne and bandTwo identify the fixed-mean tests with binary
norm equations. Only inert primes at most the square root of the stripped
cofactor need to be tested. Existence of a suitable mean remains open.
-/

/-- At m=1 mod 3, the signed mean t is prime to 3.
The quotient D can contain more threes, which we remove. -/
def H1 : Prop :=
  ∀ m : ℕ, 1610612736 ≤ m → Squarefree m → m%8 ≠ 5 →
    (∃ u : ℕ, m%935=u^2%935) → m%3=1 →
    ∃ t : ℕ, t^2 < m ∧ t^2%6=m%6 ∧ (592*t^2 ≤ 243*m ∨ 215*m ≤ 296*t^2) ∧
      let D := (m-t^2)/6
      let d := D/3^(D.factorization 3)
      d%3=1 ∧ ∀ p : ℕ, p.Prime → p%3=2 → p*p ≤ d → Even (d.factorization p)

/-- At m=2 mod 3 the signed mean is forced to be 3j.
The cofactor tested here is automatically 1 modulo 3. -/
def H2 : Prop :=
  ∀ m : ℕ, 1610612736 ≤ m → Squarefree m → m%8 ≠ 5 →
    (∃ u : ℕ, m%935=u^2%935) → m%3=2 →
    ∃ j : ℕ, 9*j^2 < m ∧ j^2%2=m%2 ∧ (592*j^2 ≤ 27*m ∨ 215*m ≤ 2664*j^2) ∧
      let d := (m-9*j^2)/2
      ∀ p : ℕ, p.Prime → p%3=2 → p*p ≤ d → Even (d.factorization p)

/- The unsigned spread of (t−u,t+w,t+v) for u=v+w and 0≤w≤v.
   The positive and reflected orientations have the same norm. -/
theorem preferred (t v w : ℤ) (ht : 0 ≤ t) (hw : 0 ≤ w) (hv : w ≤ v) :
    max |t-(v+w)| (max |t+w| |t+v|) - min |t-(v+w)| (min |t+w| |t+v|) =
      max (v-2*t) (max (v-w) (min (2*t-w) (2*v+w))) := by
  rw [abs_of_nonneg (show 0 ≤ t+w by omega), abs_of_nonneg (show 0 ≤ t+v by omega),
    max_eq_right (show t+w ≤ t+v by omega), min_eq_left (show t+w ≤ t+v by omega)]
  by_cases h : t < v+w
  · rw [abs_of_neg (by omega : t-(v+w) < 0)]
    omega
  · rw [abs_of_nonneg (by omega : 0 ≤ t-(v+w))]
    omega

theorem comparison (t v w : ℤ) (ht : 0 ≤ t) (hw : 0 ≤ w) (hv : w ≤ v) :
    max (v-2*t) (max (v-w) (min (2*t-w) (2*v+w))) ≤
      max |t+(v+w)| (max |t-w| |t-v|) - min |t+(v+w)| (min |t-w| |t-v|) := by
  rw [abs_of_nonneg (show 0 ≤ t+(v+w) by omega)]
  have hl := le_max_left (t+(v+w)) (max |t-w| |t-v|)
  have hr : min (t+(v+w)) (min |t-w| |t-v|) ≤ |t-v| :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hs : min (t+(v+w)) (min |t-w| |t-v|) ≤ |t-w| :=
    (min_le_right _ _).trans (min_le_left _ _)
  by_cases ht' : t < w
  · have hu := abs_of_neg (by omega : t-w < 0)
    omega
  by_cases ht'' : t < v
  · have hu := abs_of_nonneg (by omega : 0 ≤ t-w)
    have hu' := abs_of_neg (by omega : t-v < 0)
    omega
  · have hu := abs_of_nonneg (by omega : 0 ≤ t-v)
    omega

theorem normIdentity (t a b : ℤ) :
    (t-(a+2*b+(a-b)))^2 + (t+(a-b))^2 + (t+(a+2*b))^2 =
      3*(t^2 + 2*(a^2+a*b+b^2)) := by ring

theorem orderAbs (p q r : ℤ) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧
      (x:ℤ)^2 + (y:ℤ)^2 + (z:ℤ)^2 = p^2 + q^2 + r^2 ∧
      (x:ℤ) - z = max |p| (max |q| |r|) - min |p| (min |q| |r|) := by
  have hp := Int.natCast_natAbs p
  have hq := Int.natCast_natAbs q
  have hr := Int.natCast_natAbs r
  rw [← sq_abs p, ← sq_abs q, ← sq_abs r]
  rcases le_total |p| |q| with pq | qp
  · rcases le_total |q| |r| with qr | rq
    · exact ⟨r.natAbs,q.natAbs,p.natAbs,by omega,by omega,by rw [hp,hq,hr]; ring,by omega⟩
    rcases le_total |p| |r| with pr | rp
    · exact ⟨q.natAbs,r.natAbs,p.natAbs,by omega,by omega,by rw [hp,hq,hr]; ring,by omega⟩
    · exact ⟨q.natAbs,p.natAbs,r.natAbs,by omega,by omega,by rw [hp,hq,hr]; ring,by omega⟩
  · rcases le_total |p| |r| with pr | rp
    · exact ⟨r.natAbs,p.natAbs,q.natAbs,by omega,by omega,by rw [hp,hq,hr]; ring,by omega⟩
    rcases le_total |q| |r| with qr | rq
    · exact ⟨p.natAbs,r.natAbs,q.natAbs,by omega,by omega,by rw [hp,hq,hr]; ring,by omega⟩
    · exact ⟨p.natAbs,q.natAbs,r.natAbs,by omega,by omega,by rw [hp,hq,hr],by omega⟩

theorem orient (t a b : ℤ) (ht : 0 ≤ t) (hb : 0 ≤ b) (ha : b ≤ a) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧
      (x:ℤ)^2 + (y:ℤ)^2 + (z:ℤ)^2 = 3*(t^2+2*(a^2+a*b+b^2)) ∧
      (x:ℤ) - z =
        max (a+2*b-2*t) (max (3*b) (min (2*t-(a-b)) (3*(a+b)))) := by
  obtain ⟨x,y,z,hz,hy,hs,hw⟩ := orderAbs (t-(a+2*b+(a-b))) (t+(a-b)) (t+(a+2*b))
  refine ⟨x,y,z,hz,hy,hs.trans (normIdentity t a b),?_⟩
  rw [hw, preferred t (a+2*b) (a-b) ht (by omega) (by omega)]
  congr 2
  all_goals omega

-- Adapted from the residue enumeration of @mariebks.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a395008.R1.H2.R1.H1.R1.lean#L157-L164 (via LTS Wiki)
theorem residues (x y z : ℤ) (h : (x^2+y^2+z^2)%3=0) :
    (x%3=y%3 ∨ x%3=(-y)%3) ∧ (x%3=z%3 ∨ x%3=(-z)%3) := by
  have he : ((x%3)^2+(y%3)^2+(z%3)^2)%3=(x^2+y^2+z^2)%3 :=
    (((Int.mod_modEq x 3).pow 2).add ((Int.mod_modEq y 3).pow 2)).add ((Int.mod_modEq z 3).pow 2)
  rw [← he] at h
  have three (t : ℤ) : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases three x with hx|hx|hx <;> rcases three y with hy|hy|hy <;>
    rcases three z with hz|hz|hz <;> norm_num [hx,hy,hz] at h <;> omega

/-- Normalize the signs modulo three, the order, and the sign of the sum.
The absolute spread is unchanged. The prime three may divide all three
coordinates, so no primitivity hypothesis is needed. -/
theorem normalize (x y z : ℤ) (hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x)
    (h : (x^2+y^2+z^2)%3=0) :
    ∃ p q r : ℤ, r ≤ q ∧ q ≤ p ∧ 0 ≤ p+q+r ∧ p%3=q%3 ∧ q%3=r%3 ∧
      p^2+q^2+r^2=x^2+y^2+z^2 ∧
      max |p| (max |q| |r|) - min |p| (min |q| |r|) = x-z := by
  have ex : |x| = x := abs_of_nonneg (by omega)
  have ey : |y| = y := abs_of_nonneg (by omega)
  have ez : |z| = z := abs_of_nonneg hz
  rcases residues x y z h with ⟨hxy|hxy,hxz|hxz⟩
  · refine ⟨x,y,z,hy,hx,by omega,hxy,by omega,rfl,?_⟩
    rw [ex,ey,ez]
    omega
  · refine ⟨x,y,-z,by omega,hx,by omega,hxy,by omega,by ring,?_⟩
    rw [abs_neg,ex,ey,ez]
    omega
  · refine ⟨x,z,-y,by omega,by omega,by omega,hxz,by omega,by ring,?_⟩
    rw [abs_neg,ex,ey,ez]
    omega
  · by_cases e : y+z ≤ x
    · refine ⟨x,-z,-y,by omega,by omega,by omega,hxz,by omega,by ring,?_⟩
      rw [abs_neg,abs_neg,ex,ey,ez]
      omega
    · refine ⟨y,z,-x,by omega,hy,by omega,by omega,by omega,by ring,?_⟩
      rw [abs_neg,ex,ey,ez]
      omega

theorem chamber (p q r : ℤ) (hr : r ≤ q) (hq : q ≤ p)
    (ht : 0 ≤ p+q+r) (hpq : p%3=q%3) (hqr : q%3=r%3) :
    ∃ t a b : ℤ, 0 ≤ t ∧ 0 ≤ b ∧ b ≤ a ∧
      p^2+q^2+r^2=3*(t^2+2*(a^2+a*b+b^2)) ∧
      max (a+2*b-2*t) (max (3*b) (min (2*t-(a-b)) (3*(a+b)))) ≤
        max |p| (max |q| |r|) - min |p| (min |q| |r|) := by
  let t := (p+q+r)/3
  let i := (p-q)/3
  let j := (q-r)/3
  have h : 0 ≤ t := by unfold t; omega
  have hi : 0 ≤ i := by unfold i; omega
  have hj : 0 ≤ j := by unfold j; omega
  have coords : p=t+(i+2*j+(i-j)) ∧ q=t-(i-j) ∧ r=t-(i+2*j) := by
    unfold t i j
    omega
  have hn : p^2+q^2+r^2=3*(t^2+2*(i^2+i*j+j^2)) := by
    rw [coords.1,coords.2.1,coords.2.2]
    ring
  rcases le_total j i with hij|hij
  · refine ⟨t,i,j,h,hj,hij,hn,?_⟩
    rw [coords.1,coords.2.1,coords.2.2]
    have hc := comparison t (i+2*j) (i-j) h (by omega) (by omega)
    rw [show i+2*j-(i-j)=3*j by ring, show 2*(i+2*j)+(i-j)=3*(i+j) by ring] at hc
    exact hc
  · refine ⟨t,j,i,h,hi,hij,by rw [hn]; ring,?_⟩
    have hc := preferred t (j+2*i) (j-i) h (by omega) (by omega)
    rw [show t-(j+2*i+(j-i))=r by omega,show t+(j-i)=q by omega,
        show t+(j+2*i)=p by omega,show j+2*i-(j-i)=3*i by ring,
        show 2*(j+2*i)+(j-i)=3*(j+i) by ring] at hc
    rw [← hc, max_comm |q| |p|, max_left_comm |r| |p|,max_comm |r| |q|,
      min_comm |q| |p|,min_left_comm |r| |p|,min_comm |r| |q|]

/-- This is an exact characterization for every multiple of three, with
no squarefreeness assumption. It is valid also for m=0. -/
theorem width_iff (m : ℕ) (s : ℤ) :
    (∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ 3*m=x^2+y^2+z^2 ∧ (x:ℤ)-z ≤ s) ↔
    ∃ t a b : ℤ, 0 ≤ t ∧ 0 ≤ b ∧ b ≤ a ∧ (m:ℤ)=t^2+2*(a^2+a*b+b^2) ∧
      max (a+2*b-2*t) (max (3*b) (min (2*t-(a-b)) (3*(a+b)))) ≤ s := by
  constructor
  · rintro ⟨x,y,z,hz,hy,hn,hs⟩
    zify at hn
    obtain ⟨p,q,r,hr,hq,ht,hpq,hqr,hv,hw⟩ :=
      normalize x y z (by omega) (by omega) (by omega) (by omega)
    obtain ⟨t,a,b,ht,hb,ha,he,hc⟩ := chamber p q r hr hq ht hpq hqr
    exact ⟨t,a,b,ht,hb,ha,by omega,hc.trans (hw.le.trans hs)⟩
  · rintro ⟨t,a,b,ht,hb,ha,he,hc⟩
    obtain ⟨x,y,z,hz,hy,hn,hw⟩ := orient t a b ht hb ha
    refine ⟨x,y,z,hz,hy,?_,hw.le.trans hc⟩
    zify
    rw [he,hn]

/-- The sharp width test simplifies to two linear tests in the gaps,
provided s already controls the elementary terms. -/
theorem narrow_iff (m : ℕ) (s : ℤ) (hs : 0 ≤ s) (hsq : 3*(m:ℤ) ≤ 2*s^2) :
    (∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ 3*m=x^2+y^2+z^2 ∧ (x:ℤ)-z ≤ s) ↔
    ∃ t a b : ℤ, 0 ≤ t ∧ 0 ≤ b ∧ b ≤ a ∧ (m:ℤ)=t^2+2*(a^2+a*b+b^2) ∧
      (2*t-(a-b) ≤ s ∨ 3*(a+b) ≤ s) := by
  rw [width_iff]
  constructor
  · rintro ⟨t,a,b,ht,hb,ha,he,hc⟩
    exact ⟨t,a,b,ht,hb,ha,he,by omega⟩
  · rintro ⟨t,a,b,ht,hb,ha,he,hc⟩
    have hu : (a+2*b)^2 ≤ s^2 := by
      nlinarith only [hsq, he, sq_nonneg t, mul_nonneg (show 0 ≤ a-b by omega)
        (show 0 ≤ 2*a+b by omega)]
    have hv : a+2*b ≤ s := by nlinarith
    exact ⟨t,a,b,ht,hb,ha,he,by omega⟩

/-- A very short t or a very long t suffices, in every angular sector
of a represented Eisenstein norm. -/
theorem half (m : ℕ) (t a b : ℤ) (ht : 0 ≤ t) (hb : 0 ≤ b) (ha : b ≤ a)
    (he : (m:ℤ)=t^2+2*(a^2+a*b+b^2)) (h : 8*t^2 ≤ 3*(m:ℤ) ∨ 3*(m:ℤ) ≤ 4*t^2) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ 3*m=x^2+y^2+z^2 ∧ 2*(x-z)^2 ≤ 3*m := by
  obtain ⟨x,y,z,hz,hy,hn,hw⟩ := orient t a b ht hb ha
  refine ⟨x,y,z,hz,hy,by zify;rw [he,hn],?_⟩
  have h0 : 0 ≤ (x:ℤ)-z := by omega
  have hv : 2*(a+2*b)^2 ≤ 3*(m:ℤ) := by
    nlinarith only [he,sq_nonneg t,mul_nonneg (show 0 ≤ a-b by omega)
      (show 0 ≤ 2*a+b by omega)]
  zify [show z ≤ x by omega]
  by_cases h1 : (x:ℤ)-z ≤ a+2*b
  · nlinarith only [hv,h1,h0]
  rcases h with hl|hu
  · have h2 : (x:ℤ)-z ≤ 2*t := by omega
    nlinarith only [h2,hl,h0]
  · have h3 : (x:ℤ)-z ≤ 3*(a+b) := by omega
    have hs : 2*(3*(a+b))^2 ≤ 3*(m:ℤ) := by nlinarith only [hu,he,sq_nonneg (a-b)]
    nlinarith only [hs,h3,h0]

/-- Fold an integral diagonal norm into the ordered sector of the
Eisenstein norm. This version also handles the boundary x=y. -/
theorem foldDiag (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ a b : ℤ, 0 ≤ b ∧ b ≤ a ∧ x^2+3*y^2=a^2+a*b+b^2 := by
  by_cases h : x ≤ y
  · exact ⟨x+y,y-x,by omega,by omega,by ring⟩
  by_cases g : 3*y ≤ x
  · exact ⟨x-y,2*y,by omega,by omega,by ring⟩
  · exact ⟨2*y,x-y,by omega,by omega,by ring⟩

theorem diagCover (m t x y : ℕ) (he : m=t^2+2*x^2+6*y^2) (hs : 8*t^2 ≤ 3*m) :
    ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ 3*m=X^2+Y^2+Z^2 ∧ 2*(X-Z)^2 ≤ 3*m := by
  obtain ⟨a,b,hb,ha,hd⟩ := foldDiag x y (by omega) (by omega)
  zify at he hs
  exact half m t a b (by omega) hb ha (by rw [← hd,he]; ring) (Or.inl hs)

/- Every set bit obtained by the block recursion has a witness. Each
block stores positions relative to its first offset so that the cost
depends on differences of offsets rather than their absolute size.
The proof generalizes the block recursion in my A338162.R1.H1 file. -/
private theorem markAt (f : ℕ → ℕ) (hf : Monotone f) (seed d i r : ℕ)
    (h : (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => seed)
      (fun k g u =>
        let j := u + ((1:ℕ) <<< k)
        g u ||| (g j <<< (f j - f u))) d i).testBit r = true) :
    ∃ j u : ℕ, j < i + ((1:ℕ) <<< d) ∧ seed.testBit u = true ∧ r + f i = u + f j := by
  induction d generalizing i r with
  | zero =>
    change seed.testBit r = true at h
    exact ⟨i,r,by simp,h,rfl⟩
  | succ d ih =>
    let g := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => seed)
      (fun k g u =>
        let j := u + ((1:ℕ) <<< k)
        g u ||| (g j <<< (f j - f u))) d
    let j := i + ((1:ℕ) <<< d)
    have hd : (1:ℕ) <<< (d+1) = ((1:ℕ) <<< d)+((1:ℕ) <<< d) := by
      rw [Nat.one_shiftLeft,Nat.one_shiftLeft,pow_succ,Nat.mul_two]
    change (g i ||| (g j <<< (f j - f i))).testBit r = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hl|hr
    · obtain ⟨a,u,ha,hu,he⟩ := ih _ _ hl
      exact ⟨a,u,by rw [hd, ← Nat.add_assoc]; exact lt_of_lt_of_le ha (Nat.le_add_right _ _),hu,he⟩
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hr
      obtain ⟨a,u,ha,hu,he⟩ := ih j _ hr.2
      have ht : i ≤ j := Nat.le_add_right _ _
      have := hf ht
      change r-(f j-f i) + f j = u + f a at he
      exact ⟨a,u,by unfold j at ha; omega,hu,by omega⟩

private theorem mark (a b s d r : ℕ) :
    let grow := fun (a b seed d : ℕ) =>
    let q := fun i => Nat.mul i (Nat.add (Nat.mul a i) b)
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => seed)
      (fun k f i =>
        let j := Nat.add i (Nat.shiftLeft 1 k)
        Nat.lor (f i) (Nat.shiftLeft (f j) (Nat.sub (q j) (q i)))) d 0
    (grow a b s d).testBit r = true →
      ∃ i u : ℕ, i < (1:ℕ) <<< d ∧ s.testBit u = true ∧ r=u+i*(a*i+b) := by
  intro grow h
  have hm : Monotone (fun i : ℕ => i*(a*i+b)) := by
    intro i j hij
    exact Nat.mul_le_mul hij (Nat.add_le_add_right (Nat.mul_le_mul_left a hij) b)
  obtain ⟨i,u,hi,hu,he⟩ := markAt _ hm s d 0 r h
  exact ⟨i,u,by simpa using hi,hu,by simpa using he⟩

private theorem pick (f : ℕ → ℕ) (d r : ℕ)
    (h : (Nat.rec (motive := fun _ => ℕ) 0
      (fun i c => c ||| f i) d).testBit r = true) :
    ∃ i : ℕ, i < d ∧ (f i).testBit r = true := by
  induction d with
  | zero => change (0:ℕ).testBit r = true at h; simp at h
  | succ d ih =>
    let s := Nat.rec (motive := fun _ => ℕ) 0 (fun i c => c ||| f i) d
    change (s ||| f d).testBit r = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hl|hr
    · obtain ⟨i,hi,hh⟩ := ih hl
      exact ⟨i,by omega,hh⟩
    · exact ⟨d,by omega,hr⟩

/- Split by m modulo 24. Write t=12k+j, x=6i+c and y=2(J+l)+v.
Then m=24q+r and the contributions to q are three integral quadratics
and one constant. Each parity of y has its own starting offset. -/
private theorem row_sound (r L d e g f J v s : ℕ) (hv : v=0 ∨ v=1)
    (hj : J*(J+1) ≤ L) :
    let grow := fun (a b seed d : ℕ) =>
    let q := fun i => Nat.mul i (Nat.add (Nat.mul a i) b)
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => seed)
      (fun k f i =>
        let j := Nat.add i (Nat.shiftLeft 1 k)
        Nat.lor (f i) (Nat.shiftLeft (f j) (Nat.sub (q j) (q i)))) d 0
    let phase := fun (v c j : ℕ) =>
      let k := Nat.add (Nat.add (Nat.mul j j) (Nat.mul 2 (Nat.mul c c))) (Nat.mul 6 v)
      if Nat.beq (Nat.mod k 24) r then Nat.shiftLeft (grow 6 j 1 d) (Nat.div k 24) else 0
    let seed := fun v c =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun j z => Nat.lor z (phase v c j)) 12
    let axis := fun v c =>
      let A := Nat.shiftLeft 1 e
      let B := Nat.add (Nat.mul 6 A) c
      let C := Nat.mul A (Nat.add (Nat.mul 3 A) c)
      if Nat.beq (seed v c) 0 then 0 else
        Nat.lor (grow 3 c (seed v c) e) (Nat.shiftLeft (grow 3 B (seed v c) g) C)
    let base := fun v =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun c z => Nat.lor z (axis v c)) 6
    let row := fun v =>
      let off := Nat.mul J (Nat.add J v)
      let h := Nat.add (Nat.mul 2 J) v
      if Nat.beq (base v) 0 then 0 else
        Nat.shiftRight (grow 1 h (base v) f) (Nat.sub L off)
    (row v).testBit s = true →
      ∃ t x y : ℕ, t < 12 * ((1:ℕ) <<< d) ∧ 24*(L+s)+r=t^2+2*x^2+6*y^2 := by
  intro grow phase seed axis base row hit
  change (if Nat.beq (base v) 0 then 0 else
    ((grow 1 (2*J+v) (base v) f) >>> (L-J*(J+v)))).testBit s = true at hit
  split at hit
  · simp at hit
  rw [Nat.testBit_shiftRight] at hit
  obtain ⟨l,u,_,hh,heu⟩ := mark 1 (2*J+v) (base v) f _ hit
  obtain ⟨c,_,hc⟩ := pick (axis v) 6 _ hh
  let A := (1:ℕ) <<< e
  change (if Nat.beq (seed v c) 0 then 0 else
    grow 3 c (seed v c) e ||| (grow 3 (6*A+c) (seed v c) g <<< (A*(3*A+c)))).testBit u = true at hc
  split at hc
  · simp at hc
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨i,b,hb,heb⟩ : ∃ i b : ℕ, (seed v c).testBit b = true ∧ u=b+i*(3*i+c) := by
    rcases hc with h|⟨h0,h1⟩
    · obtain ⟨i,b,_,hb,hi⟩ := mark 3 c (seed v c) e _ h
      exact ⟨i,b,hb,hi⟩
    · obtain ⟨i,b,_,hb,hi⟩ := mark 3 (6*A+c) (seed v c) g _ h1
      refine ⟨A+i,b,hb,?_⟩
      calc
        u = (u-A*(3*A+c)) + A*(3*A+c) := (Nat.sub_add_cancel h0).symm
        _ = b+(A+i)*(3*(A+i)+c) := by rw [hi];ring
  obtain ⟨j,hj',hp⟩ := pick (phase v c) 12 _ hb
  let k := j*j+2*(c*c)+6*v
  change (if Nat.beq (k%24) r then (grow 6 j 1 d) <<< (k/24) else 0).testBit b = true at hp
  by_cases he : k%24 = r
  · rw [if_pos (by rw [he]; exact Nat.beq_refl _), Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at hp
    obtain ⟨a,z,ha,hz,hez⟩ := mark 6 j 1 d _ hp.2
    have hz0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
    have hoff : J*(J+v) ≤ L := le_trans (Nat.mul_le_mul_left _ (by omega : J+v ≤ J+1)) hj
    have he1 : L+s = u+l*(l+(2*J+v))+J*(J+v) := by
      rw [one_mul] at heu
      omega
    have he2 : b = a*(6*a+j)+k/24 := by omega
    have he3 : 24*(k/24)+r=j*j+2*(c*c)+6*v := by change 24*(k/24)+r=k; omega
    refine ⟨12*a+j,6*i+c,2*(J+l)+v,by omega,?_⟩
    rw [he1,heb,he2]
    have hv2 : v*v=v := by rcases hv with rfl|rfl <;> decide
    zify at hv2 he3 ⊢
    linear_combination he3 - 6*hv2
  · have zero : Nat.beq (k%24) r ≠ true := fun h => he (Nat.eq_of_beq_eq_true h)
    rw [if_neg zero] at hp
    simp at hp

private theorem extra_sound (l : List ℕ) (q : ℕ)
    (h : (l.foldr (fun i z => Nat.lor z (Nat.shiftLeft 1 i)) 0).testBit q = true) :
    q ∈ l := by
  induction l with
  | nil => change (0:ℕ).testBit q = true at h; simp at h
  | cons x xs ih =>
    change (xs.foldr (fun i z => Nat.lor z (Nat.shiftLeft 1 i)) 0 ||| ((1:ℕ) <<< x)).testBit q = true at h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    rw [List.mem_cons]
    rcases h with hs|he
    · exact Or.inr (ih hs)
    · exact Or.inl (by omega)

/-- Each block checks two parities together. For indices not certified
by the diagonal form we supply separate small triples. -/
private theorem block (r L R d e g f J : ℕ) (extra : List ℕ)
    (hb : 16*((1:ℕ) <<< d)^2 ≤ L) (hj : J*(J+1) ≤ L)
    (hExtra : ∀ q ∈ extra, ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ 3*(24*q+r)=X^2+Y^2+Z^2 ∧ 2*(X-Z)^2 ≤ 3*(24*q+r)) :
    let grow := fun (a b seed d : ℕ) =>
    let q := fun i => Nat.mul i (Nat.add (Nat.mul a i) b)
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => seed)
      (fun k f i =>
        let j := Nat.add i (Nat.shiftLeft 1 k)
        Nat.lor (f i) (Nat.shiftLeft (f j) (Nat.sub (q j) (q i)))) d 0
    let phase := fun (v c j : ℕ) =>
      let k := Nat.add (Nat.add (Nat.mul j j) (Nat.mul 2 (Nat.mul c c))) (Nat.mul 6 v)
      if Nat.beq (Nat.mod k 24) r then Nat.shiftLeft (grow 6 j 1 d) (Nat.div k 24) else 0
    let seed := fun v c =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun j z => Nat.lor z (phase v c j)) 12
    let axis := fun v c =>
      let A := Nat.shiftLeft 1 e
      let B := Nat.add (Nat.mul 6 A) c
      let C := Nat.mul A (Nat.add (Nat.mul 3 A) c)
      if Nat.beq (seed v c) 0 then 0 else
        Nat.lor (grow 3 c (seed v c) e) (Nat.shiftLeft (grow 3 B (seed v c) g) C)
    let base := fun v =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun c z => Nat.lor z (axis v c)) 6
    let row := fun v =>
      let off := Nat.mul J (Nat.add J v)
      let h := Nat.add (Nat.mul 2 J) v
      if Nat.beq (base v) 0 then 0 else
        Nat.shiftRight (grow 1 h (base v) f) (Nat.sub L off)
    let holes := extra.foldr (fun q z => Nat.lor z (Nat.shiftLeft 1 q)) 0
    let lit := Nat.lor (Nat.lor (row 0) (row 1)) (Nat.shiftRight holes L)
    let mask := Nat.sub (Nat.shiftLeft 1 (Nat.sub R L)) 1
    Nat.land mask lit = mask →
    ∀ q, L ≤ q → q < R → ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ 3*(24*q+r)=X^2+Y^2+Z^2 ∧ 2*(X-Z)^2 ≤ 3*(24*q+r) := by
  intro grow phase seed axis base row holes lit mask hm q hl hr
  have h1 : mask.testBit (q-L) = true := by
    change (((1:ℕ) <<< (R-L))-1).testBit (q-L) = true
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega
  change mask &&& lit = mask at hm
  have h2 : (mask &&& lit).testBit (q-L) = true := by rw [hm]; exact h1
  rw [Nat.testBit_and,Bool.and_eq_true] at h2
  obtain ⟨_,hit⟩ := h2
  change (row 0 ||| row 1 ||| (holes >>> L)).testBit (q-L) = true at hit
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true,
    Nat.testBit_shiftRight] at hit
  rcases hit with hit | ex
  · obtain ⟨v,hv,hv'⟩ : ∃ v : ℕ, (v=0 ∨ v=1) ∧ (row v).testBit (q-L) = true := by
      rcases hit with h|h
      · exact ⟨0,Or.inl rfl,h⟩
      · exact ⟨1,Or.inr rfl,h⟩
    obtain ⟨t,x,y,ht,he⟩ := row_sound r L d e g f J v (q-L) hv hj hv'
    rw [Nat.add_sub_of_le hl] at he
    apply diagCover (24*q+r) t x y he
    have hsq := Nat.pow_le_pow_left ht.le 2
    rw [mul_pow] at hsq
    omega
  · have he := extra_sound extra _ ex
    apply hExtra q
    rwa [Nat.add_sub_of_le hl] at he

private theorem square8 (x : ℕ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  rw [Nat.pow_mod]
  have h : ∀ i : Fin 8, i.val^2%8=0 ∨ i.val^2%8=1 ∨ i.val^2%8=4 := by decide
  exact h ⟨x%8,Nat.mod_lt _ (by decide)⟩

private theorem admissible (m x y z : ℕ) (sf : Squarefree (3*m)) (h : 3*m=x^2+y^2+z^2) :
    m%3 ≠ 0 ∧ m%4 ≠ 0 ∧ m%8 ≠ 5 := by
  refine ⟨?_,?_,?_⟩
  · intro hm
    have hu := Nat.isUnit_iff.mp (sf 3 (by omega))
    omega
  · intro hm
    have hu := Nat.isUnit_iff.mp (sf 2 (by omega))
    omega
  · have hx := square8 x
    have hy := square8 y
    have hz := square8 z
    omega

private theorem improve (n w : ℕ) (hw : 81*n < 148*w^2)
    (h : ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ n=X^2+Y^2+Z^2 ∧ 2*(X-Z)^2 ≤ n) :
    ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ n=X^2+Y^2+Z^2 ∧ X-Z < w := by
  obtain ⟨X,Y,Z,hZ,hY,he,hw'⟩ := h
  refine ⟨X,Y,Z,hZ,hY,he,?_⟩
  by_contra! h'
  have := Nat.pow_le_pow_left h' 2
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
/-- No hypothesis of squarefreeness is needed for this range.
All multiples of three in the admissible residue classes are covered. -/
theorem through (m : ℕ) (hm : 384 ≤ m) (hu : m < 1610612736) (h3 : m%3 ≠ 0)
    (h4 : m%4 ≠ 0) (h8 : m%8 ≠ 5) :
    ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ 3*m=X^2+Y^2+Z^2 ∧ 2*(X-Z)^2 ≤ 3*m := by
  have full1 : ∀ q : ℕ, 16 ≤ q → q < 67108864 →
        ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ 3*(24*q+1)=X^2+Y^2+Z^2 ∧ 2*(X-Z)^2 ≤ 3*(24*q+1) := by
    intro q hl hu
    by_cases h0 : q < 64
    · exact block 1 16 64 0 3 3 3 0 [34, 35, 46, 47, 55, 56, 60] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨31,31,23,by decide,by decide,by decide,by decide⟩
          · exact ⟨29,29,29,by decide,by decide,by decide,by decide⟩
          · exact ⟨43,29,25,by decide,by decide,by decide,by decide⟩
          · exact ⟨41,41,5,by decide,by decide,by decide,by decide⟩
          · exact ⟨37,37,35,by decide,by decide,by decide,by decide⟩
          · exact ⟨43,35,31,by decide,by decide,by decide,by decide⟩
          · exact ⟨41,41,31,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q hl h0
    by_cases h1 : q < 256
    · exact block 1 64 256 1 4 4 4 0 [137, 167] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact ⟨73,67,7,by decide,by decide,by decide,by decide⟩
          · exact ⟨73,67,47,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q (Nat.le_of_not_gt h0) h1
    by_cases h2 : q < 1024
    · exact block 1 256 1024 2 5 5 5 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h1) h2
    by_cases h3 : q < 4096
    · exact block 1 1024 4096 3 6 6 6 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h2) h3
    by_cases h4 : q < 16384
    · exact block 1 4096 16384 4 7 7 7 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h3) h4
    by_cases h5 : q < 65536
    · exact block 1 16384 65536 5 5 5 8 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h4) h5
    by_cases h6 : q < 262144
    · exact block 1 65536 262144 6 6 6 9 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h5) h6
    by_cases h7 : q < 1048576
    · exact block 1 262144 1048576 7 7 7 10 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h6) h7
    by_cases h8 : q < 4194304
    · exact block 1 1048576 4194304 7 7 7 11 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h7) h8
    by_cases h9 : q < 7573504
    · exact block 1 4194304 7573504 7 8 8 10 1728 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h8) h9
    by_cases h10 : q < 12845056
    · exact block 1 7573504 12845056 7 8 8 10 2560 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h9) h10
    by_cases h11 : q < 19784704
    · exact block 1 12845056 19784704 7 8 8 10 3424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h10) h11
    by_cases h12 : q < 26873856
    · exact block 1 19784704 26873856 7 8 8 10 4160 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h11) h12
    by_cases h13 : q < 31505769
    · exact block 1 26873856 31505769 8 8 7 9 5101 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h12) h13
    by_cases h14 : q < 36590401
    · exact block 1 31505769 36590401 8 8 7 9 5537 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h13) h14
    by_cases h15 : q < 42120100
    · exact block 1 36590401 42120100 8 8 7 9 5978 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h14) h15
    by_cases h16 : q < 48108096
    · exact block 1 42120100 48108096 8 8 7 9 6424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h15) h16
    by_cases h17 : q < 54552996
    · exact block 1 48108096 54552996 8 8 7 9 6874 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h16) h17
    by_cases h18 : q < 61465600
    · exact block 1 54552996 61465600 8 8 7 9 7328 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h17) h18
    exact block 1 61465600 67108864 8 8 7 9 7680 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h18) hu
  have full2 : ∀ q : ℕ, 16 ≤ q → q < 67108864 →
        ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ 3*(24*q+2)=X^2+Y^2+Z^2 ∧ 2*(X-Z)^2 ≤ 3*(24*q+2) := by
    intro q hl hu
    by_cases h0 : q < 64
    · exact block 2 16 64 0 3 3 3 0 [17, 21, 57] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl
          · exact ⟨25,22,11,by decide,by decide,by decide,by decide⟩
          · exact ⟨31,19,14,by decide,by decide,by decide,by decide⟩
          · exact ⟨46,37,25,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q hl h0
    by_cases h1 : q < 256
    · exact block 2 64 256 1 4 4 4 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h0) h1
    by_cases h2 : q < 1024
    · exact block 2 256 1024 2 5 5 5 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h1) h2
    by_cases h3 : q < 4096
    · exact block 2 1024 4096 3 6 6 6 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h2) h3
    by_cases h4 : q < 16384
    · exact block 2 4096 16384 4 7 7 7 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h3) h4
    by_cases h5 : q < 65536
    · exact block 2 16384 65536 5 5 5 8 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h4) h5
    by_cases h6 : q < 262144
    · exact block 2 65536 262144 6 6 6 9 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h5) h6
    by_cases h7 : q < 1048576
    · exact block 2 262144 1048576 7 7 7 10 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h6) h7
    by_cases h8 : q < 4194304
    · exact block 2 1048576 4194304 7 7 7 11 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h7) h8
    by_cases h9 : q < 7573504
    · exact block 2 4194304 7573504 7 8 8 10 1728 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h8) h9
    by_cases h10 : q < 12845056
    · exact block 2 7573504 12845056 7 8 8 10 2560 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h9) h10
    by_cases h11 : q < 19784704
    · exact block 2 12845056 19784704 7 8 8 10 3424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h10) h11
    by_cases h12 : q < 26873856
    · exact block 2 19784704 26873856 7 8 8 10 4160 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h11) h12
    by_cases h13 : q < 31505769
    · exact block 2 26873856 31505769 8 8 7 9 5101 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h12) h13
    by_cases h14 : q < 36590401
    · exact block 2 31505769 36590401 8 8 7 9 5537 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h13) h14
    by_cases h15 : q < 42120100
    · exact block 2 36590401 42120100 8 8 7 9 5978 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h14) h15
    by_cases h16 : q < 48108096
    · exact block 2 42120100 48108096 8 8 7 9 6424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h15) h16
    by_cases h17 : q < 54552996
    · exact block 2 48108096 54552996 8 8 7 9 6874 [54246891] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl
          · exact ⟨36499,36494,35239,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q (Nat.le_of_not_gt h16) h17
    by_cases h18 : q < 61465600
    · exact block 2 54552996 61465600 8 8 7 9 7328 [58203293] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl
          · exact ⟨37763,37538,36817,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q (Nat.le_of_not_gt h17) h18
    exact block 2 61465600 67108864 8 8 7 9 7680 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h18) hu
  have full7 : ∀ q : ℕ, 16 ≤ q → q < 67108864 →
        ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ 3*(24*q+7)=X^2+Y^2+Z^2 ∧ 2*(X-Z)^2 ≤ 3*(24*q+7) := by
    intro q hl hu
    by_cases h0 : q < 64
    · exact block 7 16 64 0 3 3 3 0 [36, 63] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact ⟨40,23,22,by decide,by decide,by decide,by decide⟩
          · exact ⟨46,40,29,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q hl h0
    by_cases h1 : q < 256
    · exact block 7 64 256 1 4 4 4 0 [141] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl
          · exact ⟨70,67,28,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q (Nat.le_of_not_gt h0) h1
    by_cases h2 : q < 1024
    · exact block 7 256 1024 2 5 5 5 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h1) h2
    by_cases h3 : q < 4096
    · exact block 7 1024 4096 3 6 6 6 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h2) h3
    by_cases h4 : q < 16384
    · exact block 7 4096 16384 4 7 7 7 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h3) h4
    by_cases h5 : q < 65536
    · exact block 7 16384 65536 5 5 5 8 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h4) h5
    by_cases h6 : q < 262144
    · exact block 7 65536 262144 6 6 6 9 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h5) h6
    by_cases h7 : q < 1048576
    · exact block 7 262144 1048576 7 7 7 10 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h6) h7
    by_cases h8 : q < 4194304
    · exact block 7 1048576 4194304 7 7 7 11 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h7) h8
    by_cases h9 : q < 7573504
    · exact block 7 4194304 7573504 7 8 8 10 1728 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h8) h9
    by_cases h10 : q < 12845056
    · exact block 7 7573504 12845056 7 8 8 10 2560 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h9) h10
    by_cases h11 : q < 19784704
    · exact block 7 12845056 19784704 7 8 8 10 3424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h10) h11
    by_cases h12 : q < 26873856
    · exact block 7 19784704 26873856 7 8 8 10 4160 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h11) h12
    by_cases h13 : q < 31505769
    · exact block 7 26873856 31505769 8 8 7 9 5101 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h12) h13
    by_cases h14 : q < 36590401
    · exact block 7 31505769 36590401 8 8 7 9 5537 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h13) h14
    by_cases h15 : q < 42120100
    · exact block 7 36590401 42120100 8 8 7 9 5978 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h14) h15
    by_cases h16 : q < 48108096
    · exact block 7 42120100 48108096 8 8 7 9 6424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h15) h16
    by_cases h17 : q < 54552996
    · exact block 7 48108096 54552996 8 8 7 9 6874 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h16) h17
    by_cases h18 : q < 61465600
    · exact block 7 54552996 61465600 8 8 7 9 7328 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h17) h18
    exact block 7 61465600 67108864 8 8 7 9 7680 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h18) hu
  have full10 : ∀ q : ℕ, 16 ≤ q → q < 67108864 →
        ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ 3*(24*q+10)=X^2+Y^2+Z^2 ∧ 2*(X-Z)^2 ≤ 3*(24*q+10) := by
    intro q hl hu
    by_cases h0 : q < 64
    · exact block 10 16 64 0 3 3 3 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q hl h0
    by_cases h1 : q < 256
    · exact block 10 64 256 1 4 4 4 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h0) h1
    by_cases h2 : q < 1024
    · exact block 10 256 1024 2 5 5 5 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h1) h2
    by_cases h3 : q < 4096
    · exact block 10 1024 4096 3 6 6 6 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h2) h3
    by_cases h4 : q < 16384
    · exact block 10 4096 16384 4 7 7 7 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h3) h4
    by_cases h5 : q < 65536
    · exact block 10 16384 65536 5 5 5 8 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h4) h5
    by_cases h6 : q < 262144
    · exact block 10 65536 262144 6 6 6 9 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h5) h6
    by_cases h7 : q < 1048576
    · exact block 10 262144 1048576 7 7 7 10 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h6) h7
    by_cases h8 : q < 4194304
    · exact block 10 1048576 4194304 7 7 7 11 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h7) h8
    by_cases h9 : q < 7573504
    · exact block 10 4194304 7573504 7 8 8 10 1728 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h8) h9
    by_cases h10 : q < 12845056
    · exact block 10 7573504 12845056 7 8 8 10 2560 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h9) h10
    by_cases h11 : q < 19784704
    · exact block 10 12845056 19784704 7 8 8 10 3424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h10) h11
    by_cases h12 : q < 26873856
    · exact block 10 19784704 26873856 7 8 8 10 4160 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h11) h12
    by_cases h13 : q < 31505769
    · exact block 10 26873856 31505769 8 8 7 9 5101 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h12) h13
    by_cases h14 : q < 36590401
    · exact block 10 31505769 36590401 8 8 7 9 5537 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h13) h14
    by_cases h15 : q < 42120100
    · exact block 10 36590401 42120100 8 8 7 9 5978 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h14) h15
    by_cases h16 : q < 48108096
    · exact block 10 42120100 48108096 8 8 7 9 6424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h15) h16
    by_cases h17 : q < 54552996
    · exact block 10 48108096 54552996 8 8 7 9 6874 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h16) h17
    by_cases h18 : q < 61465600
    · exact block 10 54552996 61465600 8 8 7 9 7328 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h17) h18
    exact block 10 61465600 67108864 8 8 7 9 7680 [63142191, 63198591] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact ⟨39650,38989,38131,by decide,by decide,by decide,by decide⟩
          · exact ⟨39313,39257,38258,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q (Nat.le_of_not_gt h18) hu
  have full11 : ∀ q : ℕ, 16 ≤ q → q < 67108864 →
        ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ 3*(24*q+11)=X^2+Y^2+Z^2 ∧ 2*(X-Z)^2 ≤ 3*(24*q+11) := by
    intro q hl hu
    by_cases h0 : q < 64
    · exact block 11 16 64 0 3 3 3 0 [57] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl
          · exact ⟨47,38,22,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q hl h0
    by_cases h1 : q < 256
    · exact block 11 64 256 1 4 4 4 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h0) h1
    by_cases h2 : q < 1024
    · exact block 11 256 1024 2 5 5 5 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h1) h2
    by_cases h3 : q < 4096
    · exact block 11 1024 4096 3 6 6 6 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h2) h3
    by_cases h4 : q < 16384
    · exact block 11 4096 16384 4 7 7 7 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h3) h4
    by_cases h5 : q < 65536
    · exact block 11 16384 65536 5 5 5 8 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h4) h5
    by_cases h6 : q < 262144
    · exact block 11 65536 262144 6 6 6 9 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h5) h6
    by_cases h7 : q < 1048576
    · exact block 11 262144 1048576 7 7 7 10 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h6) h7
    by_cases h8 : q < 4194304
    · exact block 11 1048576 4194304 7 7 7 11 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h7) h8
    by_cases h9 : q < 7573504
    · exact block 11 4194304 7573504 7 8 8 10 1728 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h8) h9
    by_cases h10 : q < 12845056
    · exact block 11 7573504 12845056 7 8 8 10 2560 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h9) h10
    by_cases h11 : q < 19784704
    · exact block 11 12845056 19784704 7 8 8 10 3424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h10) h11
    by_cases h12 : q < 26873856
    · exact block 11 19784704 26873856 7 8 8 10 4160 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h11) h12
    by_cases h13 : q < 31505769
    · exact block 11 26873856 31505769 8 8 7 9 5101 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h12) h13
    by_cases h14 : q < 36590401
    · exact block 11 31505769 36590401 8 8 7 9 5537 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h13) h14
    by_cases h15 : q < 42120100
    · exact block 11 36590401 42120100 8 8 7 9 5978 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h14) h15
    by_cases h16 : q < 48108096
    · exact block 11 42120100 48108096 8 8 7 9 6424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h15) h16
    by_cases h17 : q < 54552996
    · exact block 11 48108096 54552996 8 8 7 9 6874 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h16) h17
    by_cases h18 : q < 61465600
    · exact block 11 54552996 61465600 8 8 7 9 7328 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h17) h18
    exact block 11 61465600 67108864 8 8 7 9 7680 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h18) hu
  have full14 : ∀ q : ℕ, 16 ≤ q → q < 67108864 →
        ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ 3*(24*q+14)=X^2+Y^2+Z^2 ∧ 2*(X-Z)^2 ≤ 3*(24*q+14) := by
    intro q hl hu
    by_cases h0 : q < 64
    · exact block 14 16 64 0 3 3 3 0 [44, 48, 55, 59] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl
          · exact ⟨35,32,31,by decide,by decide,by decide,by decide⟩
          · exact ⟨40,37,23,by decide,by decide,by decide,by decide⟩
          · exact ⟨43,37,28,by decide,by decide,by decide,by decide⟩
          · exact ⟨43,40,29,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q hl h0
    by_cases h1 : q < 256
    · exact block 14 64 256 1 4 4 4 0 [100, 160] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact ⟨59,56,25,by decide,by decide,by decide,by decide⟩
          · exact ⟨79,61,40,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q (Nat.le_of_not_gt h0) h1
    by_cases h2 : q < 1024
    · exact block 14 256 1024 2 5 5 5 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h1) h2
    by_cases h3 : q < 4096
    · exact block 14 1024 4096 3 6 6 6 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h2) h3
    by_cases h4 : q < 16384
    · exact block 14 4096 16384 4 7 7 7 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h3) h4
    by_cases h5 : q < 65536
    · exact block 14 16384 65536 5 5 5 8 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h4) h5
    by_cases h6 : q < 262144
    · exact block 14 65536 262144 6 6 6 9 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h5) h6
    by_cases h7 : q < 1048576
    · exact block 14 262144 1048576 7 7 7 10 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h6) h7
    by_cases h8 : q < 4194304
    · exact block 14 1048576 4194304 7 7 7 11 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h7) h8
    by_cases h9 : q < 7573504
    · exact block 14 4194304 7573504 7 8 8 10 1728 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h8) h9
    by_cases h10 : q < 12845056
    · exact block 14 7573504 12845056 7 8 8 10 2560 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h9) h10
    by_cases h11 : q < 19784704
    · exact block 14 12845056 19784704 7 8 8 10 3424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h10) h11
    by_cases h12 : q < 26873856
    · exact block 14 19784704 26873856 7 8 8 10 4160 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h11) h12
    by_cases h13 : q < 31505769
    · exact block 14 26873856 31505769 8 8 7 9 5101 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h12) h13
    by_cases h14 : q < 36590401
    · exact block 14 31505769 36590401 8 8 7 9 5537 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h13) h14
    by_cases h15 : q < 42120100
    · exact block 14 36590401 42120100 8 8 7 9 5978 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h14) h15
    by_cases h16 : q < 48108096
    · exact block 14 42120100 48108096 8 8 7 9 6424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h15) h16
    by_cases h17 : q < 54552996
    · exact block 14 48108096 54552996 8 8 7 9 6874 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h16) h17
    by_cases h18 : q < 61465600
    · exact block 14 54552996 61465600 8 8 7 9 7328 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h17) h18
    exact block 14 61465600 67108864 8 8 7 9 7680 [62773435] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl
          · exact ⟨38993,38897,38552,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q (Nat.le_of_not_gt h18) hu
  have full17 : ∀ q : ℕ, 16 ≤ q → q < 67108864 →
        ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ 3*(24*q+17)=X^2+Y^2+Z^2 ∧ 2*(X-Z)^2 ≤ 3*(24*q+17) := by
    intro q hl hu
    by_cases h0 : q < 64
    · exact block 17 16 64 0 3 3 3 0 [18, 31, 38, 48, 51, 62] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨23,23,17,by decide,by decide,by decide,by decide⟩
          · exact ⟨31,31,19,by decide,by decide,by decide,by decide⟩
          · exact ⟨37,37,7,by decide,by decide,by decide,by decide⟩
          · exact ⟨43,37,17,by decide,by decide,by decide,by decide⟩
          · exact ⟨41,41,19,by decide,by decide,by decide,by decide⟩
          · exact ⟨47,41,25,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q hl h0
    by_cases h1 : q < 256
    · exact block 17 64 256 1 4 4 4 0 [71, 181, 216, 231] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl
          · exact ⟨49,49,19,by decide,by decide,by decide,by decide⟩
          · exact ⟨77,77,35,by decide,by decide,by decide,by decide⟩
          · exact ⟨83,67,65,by decide,by decide,by decide,by decide⟩
          · exact ⟨89,71,61,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q (Nat.le_of_not_gt h0) h1
    by_cases h2 : q < 1024
    · exact block 17 256 1024 2 5 5 5 0 [731] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl
          · exact ⟨149,149,91,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q (Nat.le_of_not_gt h1) h2
    by_cases h3 : q < 4096
    · exact block 17 1024 4096 3 6 6 6 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h2) h3
    by_cases h4 : q < 16384
    · exact block 17 4096 16384 4 7 7 7 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h3) h4
    by_cases h5 : q < 65536
    · exact block 17 16384 65536 5 5 5 8 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h4) h5
    by_cases h6 : q < 262144
    · exact block 17 65536 262144 6 6 6 9 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h5) h6
    by_cases h7 : q < 1048576
    · exact block 17 262144 1048576 7 7 7 10 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h6) h7
    by_cases h8 : q < 4194304
    · exact block 17 1048576 4194304 7 7 7 11 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h7) h8
    by_cases h9 : q < 7573504
    · exact block 17 4194304 7573504 7 8 8 10 1728 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h8) h9
    by_cases h10 : q < 12845056
    · exact block 17 7573504 12845056 7 8 8 10 2560 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h9) h10
    by_cases h11 : q < 19784704
    · exact block 17 12845056 19784704 7 8 8 10 3424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h10) h11
    by_cases h12 : q < 26873856
    · exact block 17 19784704 26873856 7 8 8 10 4160 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h11) h12
    by_cases h13 : q < 31505769
    · exact block 17 26873856 31505769 8 8 7 9 5101 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h12) h13
    by_cases h14 : q < 36590401
    · exact block 17 31505769 36590401 8 8 7 9 5537 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h13) h14
    by_cases h15 : q < 42120100
    · exact block 17 36590401 42120100 8 8 7 9 5978 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h14) h15
    by_cases h16 : q < 48108096
    · exact block 17 42120100 48108096 8 8 7 9 6424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h15) h16
    by_cases h17 : q < 54552996
    · exact block 17 48108096 54552996 8 8 7 9 6874 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h16) h17
    by_cases h18 : q < 61465600
    · exact block 17 54552996 61465600 8 8 7 9 7328 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h17) h18
    exact block 17 61465600 67108864 8 8 7 9 7680 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h18) hu
  have full19 : ∀ q : ℕ, 16 ≤ q → q < 67108864 →
        ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ 3*(24*q+19)=X^2+Y^2+Z^2 ∧ 2*(X-Z)^2 ≤ 3*(24*q+19) := by
    intro q hl hu
    by_cases h0 : q < 64
    · exact block 19 16 64 0 3 3 3 0 [58] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl
          · exact ⟨43,40,28,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q hl h0
    by_cases h1 : q < 256
    · exact block 19 64 256 1 4 4 4 0 [80] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl
          · exact ⟨55,46,26,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q (Nat.le_of_not_gt h0) h1
    by_cases h2 : q < 1024
    · exact block 19 256 1024 2 5 5 5 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h1) h2
    by_cases h3 : q < 4096
    · exact block 19 1024 4096 3 6 6 6 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h2) h3
    by_cases h4 : q < 16384
    · exact block 19 4096 16384 4 7 7 7 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h3) h4
    by_cases h5 : q < 65536
    · exact block 19 16384 65536 5 5 5 8 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h4) h5
    by_cases h6 : q < 262144
    · exact block 19 65536 262144 6 6 6 9 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h5) h6
    by_cases h7 : q < 1048576
    · exact block 19 262144 1048576 7 7 7 10 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h6) h7
    by_cases h8 : q < 4194304
    · exact block 19 1048576 4194304 7 7 7 11 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h7) h8
    by_cases h9 : q < 7573504
    · exact block 19 4194304 7573504 7 8 8 10 1728 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h8) h9
    by_cases h10 : q < 12845056
    · exact block 19 7573504 12845056 7 8 8 10 2560 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h9) h10
    by_cases h11 : q < 19784704
    · exact block 19 12845056 19784704 7 8 8 10 3424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h10) h11
    by_cases h12 : q < 26873856
    · exact block 19 19784704 26873856 7 8 8 10 4160 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h11) h12
    by_cases h13 : q < 31505769
    · exact block 19 26873856 31505769 8 8 7 9 5101 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h12) h13
    by_cases h14 : q < 36590401
    · exact block 19 31505769 36590401 8 8 7 9 5537 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h13) h14
    by_cases h15 : q < 42120100
    · exact block 19 36590401 42120100 8 8 7 9 5978 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h14) h15
    by_cases h16 : q < 48108096
    · exact block 19 42120100 48108096 8 8 7 9 6424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h15) h16
    by_cases h17 : q < 54552996
    · exact block 19 48108096 54552996 8 8 7 9 6874 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h16) h17
    by_cases h18 : q < 61465600
    · exact block 19 54552996 61465600 8 8 7 9 7328 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h17) h18
    exact block 19 61465600 67108864 8 8 7 9 7680 [62802808] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl
          · exact ⟨39392,38987,38080,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q (Nat.le_of_not_gt h18) hu
  have full22 : ∀ q : ℕ, 16 ≤ q → q < 67108864 →
        ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ 3*(24*q+22)=X^2+Y^2+Z^2 ∧ 2*(X-Z)^2 ≤ 3*(24*q+22) := by
    intro q hl hu
    by_cases h0 : q < 64
    · exact block 22 16 64 0 3 3 3 0 [21, 28, 51, 63] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl
          · exact ⟨28,25,13,by decide,by decide,by decide,by decide⟩
          · exact ⟨29,29,20,by decide,by decide,by decide,by decide⟩
          · exact ⟨43,40,17,by decide,by decide,by decide,by decide⟩
          · exact ⟨47,37,32,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q hl h0
    by_cases h1 : q < 256
    · exact block 22 64 256 1 4 4 4 0 [186] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl
          · exact ⟨77,77,40,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q (Nat.le_of_not_gt h0) h1
    by_cases h2 : q < 1024
    · exact block 22 256 1024 2 5 5 5 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h1) h2
    by_cases h3 : q < 4096
    · exact block 22 1024 4096 3 6 6 6 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h2) h3
    by_cases h4 : q < 16384
    · exact block 22 4096 16384 4 7 7 7 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h3) h4
    by_cases h5 : q < 65536
    · exact block 22 16384 65536 5 5 5 8 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h4) h5
    by_cases h6 : q < 262144
    · exact block 22 65536 262144 6 6 6 9 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h5) h6
    by_cases h7 : q < 1048576
    · exact block 22 262144 1048576 7 7 7 10 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h6) h7
    by_cases h8 : q < 4194304
    · exact block 22 1048576 4194304 7 7 7 11 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h7) h8
    by_cases h9 : q < 7573504
    · exact block 22 4194304 7573504 7 8 8 10 1728 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h8) h9
    by_cases h10 : q < 12845056
    · exact block 22 7573504 12845056 7 8 8 10 2560 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h9) h10
    by_cases h11 : q < 19784704
    · exact block 22 12845056 19784704 7 8 8 10 3424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h10) h11
    by_cases h12 : q < 26873856
    · exact block 22 19784704 26873856 7 8 8 10 4160 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h11) h12
    by_cases h13 : q < 31505769
    · exact block 22 26873856 31505769 8 8 7 9 5101 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h12) h13
    by_cases h14 : q < 36590401
    · exact block 22 31505769 36590401 8 8 7 9 5537 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h13) h14
    by_cases h15 : q < 42120100
    · exact block 22 36590401 42120100 8 8 7 9 5978 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h14) h15
    by_cases h16 : q < 48108096
    · exact block 22 42120100 48108096 8 8 7 9 6424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h15) h16
    by_cases h17 : q < 54552996
    · exact block 22 48108096 54552996 8 8 7 9 6874 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h16) h17
    by_cases h18 : q < 61465600
    · exact block 22 54552996 61465600 8 8 7 9 7328 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h17) h18
    exact block 22 61465600 67108864 8 8 7 9 7680 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h18) hu
  have full23 : ∀ q : ℕ, 16 ≤ q → q < 67108864 →
        ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ 3*(24*q+23)=X^2+Y^2+Z^2 ∧ 2*(X-Z)^2 ≤ 3*(24*q+23) := by
    intro q hl hu
    by_cases h0 : q < 64
    · exact block 23 16 64 0 3 3 3 0 [29, 32, 37] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl
          · exact ⟨35,26,16,by decide,by decide,by decide,by decide⟩
          · exact ⟨34,31,16,by decide,by decide,by decide,by decide⟩
          · exact ⟨35,32,22,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q hl h0
    by_cases h1 : q < 256
    · exact block 23 64 256 1 4 4 4 0 [202] (by decide) (by decide) (by
          intro q h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl
          · exact ⟨74,71,64,by decide,by decide,by decide,by decide⟩) (by decide +kernel) q (Nat.le_of_not_gt h0) h1
    by_cases h2 : q < 1024
    · exact block 23 256 1024 2 5 5 5 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h1) h2
    by_cases h3 : q < 4096
    · exact block 23 1024 4096 3 6 6 6 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h2) h3
    by_cases h4 : q < 16384
    · exact block 23 4096 16384 4 7 7 7 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h3) h4
    by_cases h5 : q < 65536
    · exact block 23 16384 65536 5 5 5 8 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h4) h5
    by_cases h6 : q < 262144
    · exact block 23 65536 262144 6 6 6 9 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h5) h6
    by_cases h7 : q < 1048576
    · exact block 23 262144 1048576 7 7 7 10 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h6) h7
    by_cases h8 : q < 4194304
    · exact block 23 1048576 4194304 7 7 7 11 0 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h7) h8
    by_cases h9 : q < 7573504
    · exact block 23 4194304 7573504 7 8 8 10 1728 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h8) h9
    by_cases h10 : q < 12845056
    · exact block 23 7573504 12845056 7 8 8 10 2560 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h9) h10
    by_cases h11 : q < 19784704
    · exact block 23 12845056 19784704 7 8 8 10 3424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h10) h11
    by_cases h12 : q < 26873856
    · exact block 23 19784704 26873856 7 8 8 10 4160 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h11) h12
    by_cases h13 : q < 31505769
    · exact block 23 26873856 31505769 8 8 7 9 5101 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h12) h13
    by_cases h14 : q < 36590401
    · exact block 23 31505769 36590401 8 8 7 9 5537 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h13) h14
    by_cases h15 : q < 42120100
    · exact block 23 36590401 42120100 8 8 7 9 5978 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h14) h15
    by_cases h16 : q < 48108096
    · exact block 23 42120100 48108096 8 8 7 9 6424 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h15) h16
    by_cases h17 : q < 54552996
    · exact block 23 48108096 54552996 8 8 7 9 6874 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h16) h17
    by_cases h18 : q < 61465600
    · exact block 23 54552996 61465600 8 8 7 9 7328 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h17) h18
    exact block 23 61465600 67108864 8 8 7 9 7680 [] (by decide) (by decide) (by simp) (by decide +kernel) q (Nat.le_of_not_gt h18) hu
  have h : m%24=1 ∨ m%24=2 ∨ m%24=7 ∨ m%24=10 ∨ m%24=11 ∨ m%24=14 ∨ m%24=17 ∨ m%24=19 ∨ m%24=22 ∨ m%24=23 := by omega
  have hl : 16 ≤ m/24 := by omega
  have hu' : m/24 < 67108864 := by omega
  have eq := Nat.div_add_mod m 24
  rcases h with h | h | h | h | h | h | h | h | h | h
  · rw [h] at eq
    simpa only [eq] using full1 (m/24) hl hu'
  · rw [h] at eq
    simpa only [eq] using full2 (m/24) hl hu'
  · rw [h] at eq
    simpa only [eq] using full7 (m/24) hl hu'
  · rw [h] at eq
    simpa only [eq] using full10 (m/24) hl hu'
  · rw [h] at eq
    simpa only [eq] using full11 (m/24) hl hu'
  · rw [h] at eq
    simpa only [eq] using full14 (m/24) hl hu'
  · rw [h] at eq
    simpa only [eq] using full17 (m/24) hl hu'
  · rw [h] at eq
    simpa only [eq] using full19 (m/24) hl hu'
  · rw [h] at eq
    simpa only [eq] using full22 (m/24) hl hu'
  · rw [h] at eq
    simpa only [eq] using full23 (m/24) hl hu'


/-- Certify a whole linear row on the lattice x≡y≡v (mod 3),
A·x+B·y+C·v≡0 (mod p). Subtract k times the second relation
and use the basis (1,1,1), (0,3,0), (0,0,3) for the first. -/
private theorem divPlane (x y v A B C p d a b c k : ℤ)
    (hy : x%3=y%3) (hv : x%3=v%3) (h : p ∣ A*x+B*y+C*v)
    (cert : d ∣ k*p ∧ d ∣ a+b+c-k*(A+B+C) ∧ d ∣ 3*(b-k*B) ∧ d ∣ 3*(c-k*C)) :
    d ∣ a*x+b*y+c*v := by
  obtain ⟨u,hu⟩ : 3 ∣ y-x := by omega
  obtain ⟨t,ht⟩ : 3 ∣ v-x := by omega
  obtain ⟨r,hr⟩ := h
  obtain ⟨e,f,g,j⟩ := cert
  have he : a*x+b*y+c*v =
      k*p*r+(a+b+c-k*(A+B+C))*x+3*(b-k*B)*u+3*(c-k*C)*t := by
    linear_combination (b-k*B)*hu+(c-k*C)*ht+k*hr
  rw [he]
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left e r) (dvd_mul_of_dvd_left f x))
    (dvd_mul_of_dvd_left g u)) (dvd_mul_of_dvd_left j t)

/-- The last six checks state that the columns are orthogonal with
common squared length d². The preceding checks give integrality. -/
private theorem mapped (n x y v p A B C : ℤ) (hn : x^2+y^2+v^2=n)
    (hy : x%3=y%3) (hv : x%3=v%3) (h : p ∣ A*x+B*y+C*v)
    (d : ℤ) (a b c e f g r t u i j k : ℤ)
    (cert : 0 < d ∧
      (d ∣ i*p ∧ d ∣ a+b+c-i*(A+B+C) ∧ d ∣ 3*(b-i*B) ∧ d ∣ 3*(c-i*C)) ∧
      (d ∣ j*p ∧ d ∣ e+f+g-j*(A+B+C) ∧ d ∣ 3*(f-j*B) ∧ d ∣ 3*(g-j*C)) ∧
      (d ∣ k*p ∧ d ∣ r+t+u-k*(A+B+C) ∧ d ∣ 3*(t-k*B) ∧ d ∣ 3*(u-k*C)) ∧
      a^2+e^2+r^2=d^2 ∧ b^2+f^2+t^2=d^2 ∧ c^2+g^2+u^2=d^2 ∧
      a*b+e*f+r*t=0 ∧ a*c+e*g+r*u=0 ∧ b*c+f*g+t*u=0) :
    0 < d ∧ d ∣ a*x+b*y+c*v ∧ d ∣ e*x+f*y+g*v ∧ d ∣ r*x+t*y+u*v ∧
      (a*x+b*y+c*v)^2+(e*x+f*y+g*v)^2+(r*x+t*y+u*v)^2=d^2*n := by
  obtain ⟨hd,hi,hj,hk,h1,h2,h3,h4,h5,h6⟩ := cert
  refine ⟨hd,divPlane _ _ _ _ _ _ _ _ _ _ _ i hy hv h hi,
    divPlane _ _ _ _ _ _ _ _ _ _ _ j hy hv h hj,
    divPlane _ _ _ _ _ _ _ _ _ _ _ k hy hv h hk,?_⟩
  rw [← hn]
  linear_combination x^2*h1+y^2*h2+v^2*h3+2*x*y*h4+2*x*v*h5+2*y*v*h6

private theorem blocked (n x y v p A B C : ℤ) (hn : x^2+y^2+v^2=n)
    (hy : x%3=y%3) (hv : x%3=v%3) (h : p ∣ A*x+B*y+C*v)
    (w : ℤ) (bad : ∀ d p q r : ℤ, 0 < d → d ∣ p → d ∣ q → d ∣ r →
      p^2+q^2+r^2=d^2*n → ¬max |p| (max |q| |r|)-min |p| (min |q| |r|) < d*w)
    (d : ℤ) (a b c e f g r t u i j k : ℤ)
    (cert : 0 < d ∧
      (d ∣ i*p ∧ d ∣ a+b+c-i*(A+B+C) ∧ d ∣ 3*(b-i*B) ∧ d ∣ 3*(c-i*C)) ∧
      (d ∣ j*p ∧ d ∣ e+f+g-j*(A+B+C) ∧ d ∣ 3*(f-j*B) ∧ d ∣ 3*(g-j*C)) ∧
      (d ∣ k*p ∧ d ∣ r+t+u-k*(A+B+C) ∧ d ∣ 3*(t-k*B) ∧ d ∣ 3*(u-k*C)) ∧
      a^2+e^2+r^2=d^2 ∧ b^2+f^2+t^2=d^2 ∧ c^2+g^2+u^2=d^2 ∧
      a*b+e*f+r*t=0 ∧ a*c+e*g+r*u=0 ∧ b*c+f*g+t*u=0) :
    ¬max |a*x+b*y+c*v| (max |e*x+f*y+g*v| |r*x+t*y+u*v|)-
      min |a*x+b*y+c*v| (min |e*x+f*y+g*v| |r*x+t*y+u*v|) < d*w := by
  obtain ⟨hd,ha,hb,hc,he⟩ := mapped n x y v p A B C hn hy hv h d a b c e f g r t u i j k cert
  exact bad d _ _ _ hd ha hb hc he

/-- This rational supporting plane for the forbidden cap is sharp enough
for the denominator 15 moves. The coefficient vector (14,6,3) has
squared norm 241 and 148*241 < 81*21². -/
theorem support (x y z : ℤ) (hx : z ≤ x)
    (h : 81*(x^2+y^2+z^2) < 148*(x-z)^2) : 6*y+24*z < 7*x := by
  have hs : (14*x+6*y+3*z)^2 ≤ 241*(x^2+y^2+z^2) := by
    nlinarith only [sq_nonneg (14*y-6*x),sq_nonneg (14*z-3*x),sq_nonneg (6*z-3*y)]
  have hq : (14*x+6*y+3*z)^2 < (21*(x-z))^2 := by
    nlinarith only [h,hs,sq_nonneg x,sq_nonneg y,sq_nonneg z]
  by_contra! hn
  have h1 : 21*(x-z) ≤ 14*x+6*y+3*z := by omega
  nlinarith only [hq,h1,show 0 ≤ 21*(x-z) by omega]

private theorem ray (n w d p q r : ℤ) (hd : 0 < d) (hp : d ∣ p) (hq : d ∣ q) (hr : d ∣ r)
    (he : p^2+q^2+r^2=d^2*n)
    (hw : max |p| (max |q| |r|)-min |p| (min |q| |r|) < d*w) :
    ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ n=(X:ℤ)^2+Y^2+Z^2 ∧ (X:ℤ)-Z < w := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hq
  obtain ⟨c,rfl⟩ := hr
  obtain ⟨X,Y,Z,hZ,hY,he',hw'⟩ := orderAbs a b c
  refine ⟨X,Y,Z,hZ,hY,?_,?_⟩
  · rw [he']
    apply mul_left_cancel₀ (show d^2 ≠ 0 by positivity)
    rw [← he]
    ring
  · rw [hw']
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hd,← mul_max_of_nonneg _ _ hd.le,
      ← mul_max_of_nonneg _ _ hd.le,← mul_min_of_nonneg _ _ hd.le,
      ← mul_min_of_nonneg _ _ hd.le,← mul_sub] at hw
    exact lt_of_mul_lt_mul_left hw hd.le

/-- A second supporting plane. Here 148*35 < 81*8². -/
theorem support11 (x y z : ℤ) (hx : z ≤ x)
    (h : 81*(x^2+y^2+z^2) < 148*(x-z)^2) : y+3*z < x := by
  have hs : (5*x+3*y+z)^2 ≤ 35*(x^2+y^2+z^2) := by
    nlinarith only [sq_nonneg (5*y-3*x),sq_nonneg (5*z-x),sq_nonneg (3*z-y)]
  have hq : (5*x+3*y+z)^2 < (8*(x-z))^2 := by
    nlinarith only [h,hs,sq_nonneg x,sq_nonneg y,sq_nonneg z]
  by_contra! hn
  have h1 : 8*(x-z) ≤ 5*x+3*y+z := by omega
  nlinarith only [hq,h1,show 0 ≤ 8*(x-z) by omega]

theorem fiveMoves (x y v : ℤ) (hz : |v| ≤ y) (hx : y+2*|v| < x)
    (hc : 6*y+24*|v| < 7*x) (hy : x%3=y%3) (hv : x%3=v%3)
    (h : 5 ∣ x-2*v ∨ 5 ∣ x+2*v ∨ 5 ∣ x+2*y ∨ 5 ∣ y-2*v ∨ 5 ∣ y+2*v) :
    ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧
      x^2+y^2+v^2=(X:ℤ)^2+Y^2+Z^2 ∧ (X:ℤ)-Z < x-|v| := by
  have hz0 := abs_nonneg v
  have hz1 := le_abs_self v
  have hz2 := neg_le_abs v
  rcases h with h|h|h|h|h
  · refine ray _ _ 5 (3*x+4*v) (5*y) (-4*x+3*v)
      (by decide) (by omega) (by omega) (by omega) (by ring)
      (by clear h hv hy; simp only [abs_eq_max_neg] at *; omega)
  · refine ray _ _ 5 (3*x-4*v) (5*y) (4*x+3*v)
      (by decide) (by omega) (by omega) (by omega) (by ring)
      (by clear h hv hy; simp only [abs_eq_max_neg] at *; omega)
  · refine ray _ _ 15 (11*x+2*y-10*v) (10*x-5*y+10*v) (2*x+14*y+5*v)
      (by decide) (by omega) (by omega) (by omega) (by ring)
      (by clear h hv hy; simp only [abs_eq_max_neg] at *; omega)
  · refine ray _ _ 15 (5*x+14*y+2*v) (10*x-5*y+10*v) (-10*x+2*y+11*v)
      (by decide) (by omega) (by omega) (by omega) (by ring)
      (by clear h hv hy; simp only [abs_eq_max_neg] at *; omega)
  · by_cases hs : max |5*x| (max |3*y-4*v| |4*y+3*v|)-min |5*x| (min |3*y-4*v| |4*y+3*v|) < 5*(x-|v|)
    · refine ray _ _ 5 (5*x) (3*y-4*v) (4*y+3*v)
        (by decide) (by omega) (by omega) (by omega) (by ring) hs
    · refine ray _ _ 15 (5*x+2*y+14*v) (-10*x+11*y+2*v) (10*x+10*y-5*v)
        (by decide) (by omega) (by omega) (by omega) (by ring)
        (by clear h hv hy; simp only [abs_eq_max_neg] at *; omega)

/-- The two split classes of the squared radius modulo five always
give a usable plane. For the (x,y)-plane only one sign is used. -/
private theorem fiveClasses (x y v : ℤ)
    (h : (x^2+y^2+v^2)%5=1 ∨ (x^2+y^2+v^2)%5=4) :
    5 ∣ x-2*v ∨ 5 ∣ x+2*v ∨ 5 ∣ x+2*y ∨ 5 ∣ y-2*v ∨ 5 ∣ y+2*v := by
  have table : ∀ i j k : Fin 5,
      let a := (i.val:ℤ)
      let b := (j.val:ℤ)
      let c := (k.val:ℤ)
      (a^2+b^2+c^2)%5=1 ∨ (a^2+b^2+c^2)%5=4 →
      5 ∣ a-2*c ∨ 5 ∣ a+2*c ∨ 5 ∣ a+2*b ∨ 5 ∣ b-2*c ∨ 5 ∣ b+2*c := by
    intro i
    fin_cases i <;> decide +kernel
  have he : ((x%5)^2+(y%5)^2+(v%5)^2)%5=(x^2+y^2+v^2)%5 :=
    (((Int.mod_modEq x 5).pow 2).add ((Int.mod_modEq y 5).pow 2)).add ((Int.mod_modEq v 5).pow 2)
  have ht := table ⟨(x%5).toNat,by omega⟩ ⟨(y%5).toNat,by omega⟩ ⟨(v%5).toNat,by omega⟩
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (5:ℤ) ≠ 0)),he] at ht
  have h' := ht h
  clear ht h he table
  rcases h' with h | h | h | h | h
  · left
    omega
  · iterate 1 right
    left
    omega
  · iterate 2 right
    left
    omega
  · iterate 3 right
    left
    omega
  · iterate 4 right
    omega

private theorem pairWide (p q w : ℤ) (h : w+|q| ≤ |p|) :
    (w+q ≤ p ∧ w-q ≤ p) ∨ (w+q ≤ -p ∧ w-q ≤ -p) := by
  simp only [abs_eq_max_neg] at h
  omega

/-- Linearize the failure of a move before trying the alternative. -/
private theorem wideCases (p q r w : ℤ)
    (h : ¬max |p| (max |q| |r|)-min |p| (min |q| |r|) < w) :
    ((w+q ≤ p ∧ w-q ≤ p) ∨ (w+q ≤ -p ∧ w-q ≤ -p)) ∨
    ((w+r ≤ p ∧ w-r ≤ p) ∨ (w+r ≤ -p ∧ w-r ≤ -p)) ∨
    ((w+p ≤ q ∧ w-p ≤ q) ∨ (w+p ≤ -q ∧ w-p ≤ -q)) ∨
    ((w+r ≤ q ∧ w-r ≤ q) ∨ (w+r ≤ -q ∧ w-r ≤ -q)) ∨
    ((w+p ≤ r ∧ w-p ≤ r) ∨ (w+p ≤ -r ∧ w-p ≤ -r)) ∨
    ((w+q ≤ r ∧ w-q ≤ r) ∨ (w+q ≤ -r ∧ w-q ≤ -r)) := by
  have h' : w+|q| ≤ |p| ∨
      w+|r| ≤ |p| ∨
      w+|p| ≤ |q| ∨
      w+|r| ≤ |q| ∨
      w+|p| ≤ |r| ∨
      w+|q| ≤ |r| := by omega
  rcases h' with e | e | e | e | e | e
  · exact Or.inl (pairWide _ _ _ e)
  · exact Or.inr (Or.inl (pairWide _ _ _ e))
  · exact Or.inr (Or.inr (Or.inl (pairWide _ _ _ e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (pairWide _ _ _ e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (pairWide _ _ _ e)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (pairWide _ _ _ e)))))

/-- Every allowed direction is a nonnegative combination of the rays
(1,0,0), (1,1,0), (6,3,1), (30,7,7), with positive weight on the
first. This checks a strict linear comparison even at a boundary. -/
private theorem fourRays (x y z a b c : ℤ) (hz : 0 ≤ z) (hy : z ≤ y)
    (hx : y+3*z < x) (hc : 6*y+24*z < 7*x)
    (h1 : 0 < a) (h2 : 0 ≤ a+b) (h3 : 0 ≤ 6*a+3*b+c) (h4 : 0 ≤ 30*a+7*b+7*c) :
    0 < a*x+b*y+c*z := by
  by_cases hs : 3*z ≤ y
  · have h : 0 < a*(x-y-3*z)+(a+b)*(y-3*z)+(6*a+3*b+c)*z :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (mul_pos h1 (by omega)) (mul_nonneg h2 (by omega))) (mul_nonneg h3 hz)
    ring_nf at h ⊢
    exact h
  · have h : 0 < 2*a*(7*x-6*y-24*z)+7*(6*a+3*b+c)*(y-z)+
        (30*a+7*b+7*c)*(3*z-y) :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (mul_pos (by positivity) (by omega))
        (mul_nonneg (mul_nonneg (by decide) h3) (by omega)))
        (mul_nonneg h4 (by omega))
    ring_nf at h ⊢
    linarith only [h]

/-- For |i| ≤ j, combine the two inequalities d·w ± q ≤ p
with nonnegative weights j+i and j-i. -/
private theorem contrast (d w p q i j : ℤ) (hb : d*w+q ≤ p ∧ d*w-q ≤ p)
    (hl : -j ≤ i) (hr : i ≤ j) : j*(d*w-p)+i*q ≤ 0 := by
  have h := add_nonneg (mul_nonneg (show 0 ≤ j+i by omega)
      (show 0 ≤ p-(d*w+q) by omega))
    (mul_nonneg (show 0 ≤ j-i by omega) (show 0 ≤ p-(d*w-q) by omega))
  nlinarith only [h]

/-- To disprove one signed comparison try the endpoints ±1 and the
ratios at which the form vanishes on a boundary ray. Only soundness
is used, so it is harmless if there is no such certificate. -/
private theorem testSound (x y v z d t : ℤ) (p q : ℤ × ℤ × ℤ)
    (hz : 0 ≤ z) (hy : z ≤ y) (hx : y+3*z < x) (hc : 6*y+24*z < 7*x) (hv : v=t*z) :
    let val := fun p : ℤ × ℤ × ℤ => p.1*x+p.2.1*y+p.2.2*v
    let test := fun (p q : ℤ × ℤ × ℤ) (t : ℤ) =>
      let a := d-p.1
      let b := -p.2.1
      let c := -d-t*p.2.2
      let u := q.1
      let v := q.2.1
      let z := t*q.2.2
      let atZero := fun x y : ℤ => if y < 0 then (-y,x) else (y,-x)
      let tries := [(1,1),(1,-1),atZero (a+b) (u+v),
        atZero (6*a+3*b+c) (6*u+3*v+z),atZero (30*a+7*b+7*c) (30*u+7*v+7*z)]
      tries.any (fun ji =>
        let (j,i) := ji
        let A := j*a+i*u
        let B := j*b+i*v
        let C := j*c+i*z
        decide (-j ≤ i ∧ i ≤ j ∧ 0 < A ∧ 0 ≤ A+B ∧
          0 ≤ 6*A+3*B+C ∧ 0 ≤ 30*A+7*B+7*C))
    (d*(x-z)+val q ≤ val p ∧ d*(x-z)-val q ≤ val p) → test p q t ≠ true := by
  intro val test hb h
  unfold test at h
  obtain ⟨⟨j,i⟩,_,ht⟩ := List.any_eq_true.mp h
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := of_decide_eq_true ht
  have hlin := fourRays x y z (j*(d-p.1)+i*q.1) (j*(-p.2.1)+i*q.2.1)
    (j*(-d-t*p.2.2)+i*(t*q.2.2)) hz hy hx hc h3 h4 h5 h6
  have hneg := contrast d (x-z) (val p) (val q) i j hb h1 h2
  unfold val at hneg
  rw [hv] at hneg
  ring_nf at hlin hneg
  exact hlin.not_ge hneg

set_option maxHeartbeats 800000 in
private theorem filterWide (x y v d : ℤ) (p q r : ℤ × ℤ × ℤ)
    (rest : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)))
    (hy : |v| ≤ y) (hx : y+3*|v| < x) (hc : 6*y+24*|v| < 7*x) :
    let val := fun p : ℤ × ℤ × ℤ => p.1*x+p.2.1*y+p.2.2*v
    let test := fun (p q : ℤ × ℤ × ℤ) (t : ℤ) =>
      let a := d-p.1
      let b := -p.2.1
      let c := -d-t*p.2.2
      let u := q.1
      let v := q.2.1
      let z := t*q.2.2
      let atZero := fun x y : ℤ => if y < 0 then (-y,x) else (y,-x)
      let tries := [(1,1),(1,-1),atZero (a+b) (u+v),
        atZero (6*a+3*b+c) (6*u+3*v+z),atZero (30*a+7*b+7*c) (30*u+7*v+7*z)]
      tries.any (fun ji =>
        let (j,i) := ji
        let A := j*a+i*u
        let B := j*b+i*v
        let C := j*c+i*z
        decide (-j ≤ i ∧ i ≤ j ∧ 0 < A ∧ 0 ≤ A+B ∧
          0 ≤ 6*A+3*B+C ∧ 0 ≤ 30*A+7*B+7*C))
    let pairs := [(p,q),(-p,q),(p,r),(-p,r),(q,p),(-q,p),(q,r),(-q,r),(r,p),(-r,p),(r,q),(-r,q)]
    pairs.all (fun e => decide (e ∈ rest) || (test e.1 e.2 1 && test e.1 e.2 (-1))) = true →
    (¬max |val p| (max |val q| |val r|)-min |val p| (min |val q| |val r|) < d*(x-|v|)) →
    ∃ e ∈ rest, d*(x-|v|)+val e.2 ≤ val e.1 ∧ d*(x-|v|)-val e.2 ≤ val e.1 := by
  intro val test pairs h bad
  let W := d*(x-|v|)
  have neg (a : ℤ × ℤ × ℤ) : val (-a) = -val a := by
    change (-a.1)*x+(-a.2.1)*y+(-a.2.2)*v=-(a.1*x+a.2.1*y+a.2.2*v)
    ring
  obtain ⟨e,he,hw⟩ : ∃ e ∈ pairs, W+val e.2 ≤ val e.1 ∧ W-val e.2 ≤ val e.1 := by
    rcases wideCases (val p) (val q) (val r) W bad with
      (h|h) | (h|h) | (h|h) | (h|h) | (h|h) | (h|h)
    · exact ⟨(p,q),by simp [pairs],h⟩
    · exact ⟨(-p,q),by simp [pairs],by simpa only [neg] using h⟩
    · exact ⟨(p,r),by simp [pairs],h⟩
    · exact ⟨(-p,r),by simp [pairs],by simpa only [neg] using h⟩
    · exact ⟨(q,p),by simp [pairs],h⟩
    · exact ⟨(-q,p),by simp [pairs],by simpa only [neg] using h⟩
    · exact ⟨(q,r),by simp [pairs],h⟩
    · exact ⟨(-q,r),by simp [pairs],by simpa only [neg] using h⟩
    · exact ⟨(r,p),by simp [pairs],h⟩
    · exact ⟨(-r,p),by simp [pairs],by simpa only [neg] using h⟩
    · exact ⟨(r,q),by simp [pairs],h⟩
    · exact ⟨(-r,q),by simp [pairs],by simpa only [neg] using h⟩
  have t := List.all_eq_true.mp h e he
  rw [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at t
  rcases t with good|fail
  · exact ⟨e,good,hw⟩
  exfalso
  rcases le_total 0 v with h0|h0
  · exact testSound x y v |v| d 1 e.1 e.2 (abs_nonneg _) hy hx hc
      (by rw [abs_of_nonneg h0];ring) hw fail.1
  · exact testSound x y v |v| d (-1) e.1 e.2 (abs_nonneg _) hy hx hc
      (by rw [abs_of_nonpos h0];ring) hw fail.2

/- For a split class modulo 11 there are two incident planes.
Every plane except x+y+3v and x-4y-4v suffices by itself. When these
two occur together, we can use one move from each plane. -/
set_option maxHeartbeats 4000000 in
theorem elevenMoves (x y v : ℤ) (hz : |v| ≤ y) (hx : y+3*|v| < x)
    (hc : 6*y+24*|v| < 7*x) (hy : x%3=y%3) (hv : x%3=v%3)
    (h : 11 ∣ x+y-3*v ∨
      (11 ∣ x+y+3*v ∧ 11 ∣ x-4*y-4*v) ∨
      11 ∣ x-3*y+v ∨
      11 ∣ x-3*y-v ∨
      11 ∣ x+3*y+v ∨
      11 ∣ x+3*y-v ∨
      11 ∣ x-y-3*v ∨
      11 ∣ x-y+3*v ∨
      11 ∣ x+4*y-4*v ∨
      11 ∣ x+4*y+4*v ∨
      11 ∣ x-4*y+4*v) :
    ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧
      x^2+y^2+v^2=(X:ℤ)^2+Y^2+Z^2 ∧ (X:ℤ)-Z < x-|v| := by
  by_contra none
  let n := x^2+y^2+v^2
  have hn : x^2+y^2+v^2=n := rfl
  have bad : ∀ d p q r : ℤ, 0 < d → d ∣ p → d ∣ q → d ∣ r →
      p^2+q^2+r^2=d^2*n → ¬max |p| (max |q| |r|)-min |p| (min |q| |r|) < d*(x-|v|) :=
    fun d p q r hd h1 h2 h3 he hW =>
      none (ray n (x-|v|) d p q r hd h1 h2 h3 he hW)
  clear none
  rcases h with h|⟨h,h'⟩|h|h|h|h|h|h|h|h|h
  · have e1 := filterWide x y v 11 (2,-9,-6) (6,6,-7) (9,-2,6)
      [((6,6,-7),(2,-9,-6)),((9,-2,6),(2,-9,-6))] hz hx hc (by decide +kernel)
      (blocked n x y v 11 1 1 (-3) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 11 2 (-9) (-6) 6 6 (-7) 9 (-2) 6 2 (-5) (-2) (by decide))
    have e2 := filterWide x y v 33 (8,-25,20) (20,20,17) (25,-8,-20)
      [((20,20,17),(8,-25,20)),((25,-8,-20),(8,-25,20))] hz hx hc (by decide +kernel)
      (blocked n x y v 11 1 1 (-3) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 33 8 (-25) 20 20 20 17 25 (-8) (-20) (-3) 9 3 (by decide))
    clear hy hv hn h bad
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left] at e1 e2
    rw [abs_eq_max_neg] at hz hx hc e1 e2
    omega
  · have e3 := filterWide x y v 11 (2,-9,6) (6,6,7) (9,-2,-6)
      [((6,6,7),(2,-9,6)),((9,-2,-6),(2,-9,6))] hz hx hc (by decide +kernel)
      (blocked n x y v 11 1 1 3 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 11 2 (-9) 6 6 6 7 9 (-2) (-6) 2 (-5) (-2) (by decide))
    have e23 := filterWide x y v 11 (6,-2,9) (6,9,-2) (7,-6,-6)
      [((6,9,-2),(7,-6,-6))] hz hx hc (by decide +kernel)
      (blocked n x y v 11 1 (-4) (-4) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h')
        _ bad 11 6 (-2) 9 6 9 (-2) 7 (-6) (-6) (-5) (-5) (-4) (by decide))
    clear hy hv hn h h' bad
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left] at e3 e23
    rw [abs_eq_max_neg] at hz hx hc e3 e23
    omega
  · have e6 := filterWide x y v 33 (8,20,-25) (20,17,20) (25,-20,-8)
      [] hz hx hc (by decide +kernel)
      (blocked n x y v 11 1 (-3) 1 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 33 8 20 (-25) 20 17 20 25 (-20) (-8) (-3) 9 3 (by decide))
    clear hy hv hn h bad
    simp at e6
  · have e0 := filterWide x y v 3 (1,-2,-2) (-2,1,-2) (-2,-2,1)
      [((2,2,-1),(1,-2,-2))] hz hx hc (by decide +kernel)
      (blocked n x y v 11 1 (-3) (-1) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 3 1 (-2) (-2) (-2) 1 (-2) (-2) (-2) 1 0 0 0 (by decide))
    have e8 := filterWide x y v 33 (-28,-4,17) (-16,-7,-28) (-7,32,-4)
      [((28,4,-17),(-7,32,-4))] hz hx hc (by decide +kernel)
      (blocked n x y v 11 1 (-3) (-1) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 33 (-28) (-4) 17 (-16) (-7) (-28) (-7) 32 (-4) (-6) 6 15 (by decide))
    clear hy hv hn h bad
    simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_left] at e0 e8
    rw [abs_eq_max_neg] at hz hx hc e0 e8
    omega
  · have e9 := filterWide x y v 11 (2,6,-9) (6,7,6) (9,-6,-2)
      [] hz hx hc (by decide +kernel)
      (blocked n x y v 11 1 3 1 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 11 2 6 (-9) 6 7 6 9 (-6) (-2) 2 (-5) (-2) (by decide))
    clear hy hv hn h bad
    simp at e9
  · have e11 := filterWide x y v 11 (2,6,9) (6,7,-6) (9,-6,2)
      [] hz hx hc (by decide +kernel)
      (blocked n x y v 11 1 3 (-1) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 11 2 6 9 6 7 (-6) 9 (-6) 2 2 (-5) (-2) (by decide))
    clear hy hv hn h bad
    simp at e11
  · have e13 := filterWide x y v 11 (2,9,-6) (6,-6,-7) (9,2,6)
      [] hz hx hc (by decide +kernel)
      (blocked n x y v 11 1 (-1) (-3) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 11 2 9 (-6) 6 (-6) (-7) 9 2 6 2 (-5) (-2) (by decide))
    clear hy hv hn h bad
    simp at e13
  · have e15 := filterWide x y v 11 (2,9,6) (6,-6,7) (9,2,-6)
      [] hz hx hc (by decide +kernel)
      (blocked n x y v 11 1 (-1) 3 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 11 2 9 6 6 (-6) 7 9 2 (-6) 2 (-5) (-2) (by decide))
    clear hy hv hn h bad
    simp at e15
  · have e17 := filterWide x y v 11 (6,-9,-2) (6,2,9) (7,6,-6)
      [((7,6,-6),(6,-9,-2))] hz hx hc (by decide +kernel)
      (blocked n x y v 11 1 4 (-4) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 11 6 (-9) (-2) 6 2 9 7 6 (-6) (-5) (-5) (-4) (by decide))
    have e18 := filterWide x y v 33 (4,-17,28) (32,-4,-7) (7,28,16)
      [((32,-4,-7),(4,-17,28))] hz hx hc (by decide +kernel)
      (blocked n x y v 11 1 4 (-4) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 33 4 (-17) 28 32 (-4) (-7) 7 28 16 15 (-12) (-15) (by decide))
    clear hy hv hn h bad
    simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_left] at e17 e18
    rw [abs_eq_max_neg] at hz hx hc e17 e18
    omega
  · have e19 := filterWide x y v 11 (6,-9,2) (6,2,-9) (7,6,6)
      [((7,6,6),(6,-9,2))] hz hx hc (by decide +kernel)
      (blocked n x y v 11 1 4 4 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 11 6 (-9) 2 6 2 (-9) 7 6 6 (-5) (-5) (-4) (by decide))
    have e20 := filterWide x y v 33 (8,-1,32) (8,32,-1) (31,-8,-8)
      [((31,-8,-8),(8,-1,32))] hz hx hc (by decide +kernel)
      (blocked n x y v 11 1 4 4 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 33 8 (-1) 32 8 32 (-1) 31 (-8) (-8) (-3) (-3) 9 (by decide))
    clear hy hv hn h bad
    simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_left] at e19 e20
    rw [abs_eq_max_neg] at hz hx hc e19 e20
    omega
  · have e21 := filterWide x y v 11 (6,-2,-9) (6,9,2) (7,-6,6)
      [((6,9,2),(7,-6,6))] hz hx hc (by decide +kernel)
      (blocked n x y v 11 1 (-4) 4 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 11 6 (-2) (-9) 6 9 2 7 (-6) 6 (-5) (-5) (-4) (by decide))
    have e22 := filterWide x y v 33 (4,28,-17) (32,-7,-4) (7,16,28)
      [((32,-7,-4),(7,16,28))] hz hx hc (by decide +kernel)
      (blocked n x y v 11 1 (-4) 4 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 33 4 28 (-17) 32 (-7) (-4) 7 16 28 15 (-12) (-15) (by decide))
    clear hy hv hn h bad
    simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_left] at e21 e22
    rw [abs_eq_max_neg] at hz hx hc e21 e22
    omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem elevenClasses (x y v : ℤ)
    (h : (x^2+y^2+v^2)%11=2 ∨ (x^2+y^2+v^2)%11=6 ∨ (x^2+y^2+v^2)%11=7 ∨ (x^2+y^2+v^2)%11=8 ∨ (x^2+y^2+v^2)%11=10) :
    11 ∣ x+y-3*v ∨
    (11 ∣ x+y+3*v ∧ 11 ∣ x-4*y-4*v) ∨
    11 ∣ x-3*y+v ∨
    11 ∣ x-3*y-v ∨
    11 ∣ x+3*y+v ∨
    11 ∣ x+3*y-v ∨
    11 ∣ x-y-3*v ∨
    11 ∣ x-y+3*v ∨
    11 ∣ x+4*y-4*v ∨
    11 ∣ x+4*y+4*v ∨
    11 ∣ x-4*y+4*v := by
  have table : ∀ i j k : Fin 11,
      let a := (i.val:ℤ)
      let b := (j.val:ℤ)
      let c := (k.val:ℤ)
      let r := (a^2+b^2+c^2)%11
      r=2 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=10 →
      11 ∣ a+b-3*c ∨
      (11 ∣ a+b+3*c ∧ 11 ∣ a-4*b-4*c) ∨
      11 ∣ a-3*b+c ∨
      11 ∣ a-3*b-c ∨
      11 ∣ a+3*b+c ∨
      11 ∣ a+3*b-c ∨
      11 ∣ a-b-3*c ∨
      11 ∣ a-b+3*c ∨
      11 ∣ a+4*b-4*c ∨
      11 ∣ a+4*b+4*c ∨
      11 ∣ a-4*b+4*c := by
    intro i
    fin_cases i <;> decide +kernel
  have he : ((x%11)^2+(y%11)^2+(v%11)^2)%11=(x^2+y^2+v^2)%11 :=
    (((Int.mod_modEq x 11).pow 2).add ((Int.mod_modEq y 11).pow 2)).add ((Int.mod_modEq v 11).pow 2)
  have ht := table ⟨(x%11).toNat,by omega⟩ ⟨(y%11).toNat,by omega⟩ ⟨(v%11).toNat,by omega⟩
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (11:ℤ) ≠ 0)),he] at ht
  have h' := ht h
  clear ht h he table
  rcases h' with h | h | h | h | h | h | h | h | h | h | h
  · left
    omega
  · iterate 1 right
    left
    constructor <;> omega
  · iterate 2 right
    left
    omega
  · iterate 3 right
    left
    omega
  · iterate 4 right
    left
    omega
  · iterate 5 right
    left
    omega
  · iterate 6 right
    left
    omega
  · iterate 7 right
    left
    omega
  · iterate 8 right
    left
    omega
  · iterate 9 right
    left
    omega
  · iterate 10 right
    omega

/-- A uniform solution when −n is a nonzero square modulo five or eleven.
There is no lower bound or squarefreeness restriction in this result. -/
theorem splitMove (n x y z : ℕ) (hn : n%3=0) (hz : z ≤ y) (hy : y ≤ x)
    (he : n=x^2+y^2+z^2) (hxy : x%3=y%3)
    (hw : 81*n < 148*(x-z)^2)
    (hs : (n%5=1 ∨ n%5=4) ∨ (n%11=2 ∨ n%11=6 ∨ n%11=7 ∨ n%11=8 ∨ n%11=10)) :
    ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ n=X^2+Y^2+Z^2 ∧ X-Z < x-z := by
  zify [show z ≤ x by omega] at he hw
  have ht : ((x:ℤ)^2+y^2+z^2)%3=0 := by rw [← he]; omega
  have hv : ∃ v : ℤ, |v|=(z:ℤ) ∧ (x:ℤ)%3=v%3 := by
    rcases (residues x y z ht).2 with h|h
    · exact ⟨z,abs_of_nonneg (by omega),h⟩
    · exact ⟨-(z:ℤ),by rw [abs_neg,abs_of_nonneg (by omega : 0 ≤ (z:ℤ))],h⟩
  obtain ⟨v,hzv,hv⟩ := hv
  have he' : (x:ℤ)^2+y^2+v^2=(n:ℤ) := by rw [← sq_abs v,hzv,he]
  have hp := support11 x y z (by omega) (by rw [← he];exact hw)
  have hs' := support x y z (by omega) (by rw [← he];exact hw)
  have hrot : ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧
      (x:ℤ)^2+y^2+v^2=(X:ℤ)^2+Y^2+Z^2 ∧ (X:ℤ)-Z < (x:ℤ)-|v| := by
    rcases hs with h|h
    · have h5 := fiveClasses x y v (by rw [he'];omega)
      exact fiveMoves x y v (by omega) (by omega) (by omega) (by omega) hv h5
    · have h11 := elevenClasses x y v (by rw [he'];omega)
      exact elevenMoves x y v (by omega) (by omega) (by omega) (by omega) hv h11
  obtain ⟨X,Y,Z,hZ,hY,he1,hw1⟩ := hrot
  exact ⟨X,Y,Z,hZ,hY,by zify;rw [← he1,he'],by omega⟩

/-- On the cone generated by (7,3,-1), (42,17,-8) and (210,97,-37)
the two rotations preserve an angular neighborhood of the first ray. -/
private theorem region17 (x y v : ℤ)
    (h1 : 0 ≤ 7*x-6*y+24*v) (h2 : 0 ≤ 2*x-7*y-7*v) (h3 : 0 ≤ -x+2*y-v) :
    400*(59*(x^2+y^2+v^2)-(7*x+3*y-v)^2) ≤ (7*x+3*y-v)^2 := by
  have h : 0 ≤ 31329*(7*x-6*y+24*v)^2+7009*(2*x-7*y-7*v)^2+
      1233604*(-x+2*y-v)^2+124962*(7*x-6*y+24*v)*(2*x-7*y-7*v)+
      636492*(7*x-6*y+24*v)*(-x+2*y-v)+916588*(2*x-7*y-7*v)*(-x+2*y-v) := by
    positivity
  ring_nf at h ⊢
  linarith only [h]

set_option maxHeartbeats 2000000 in
private theorem enter17 (x y v n : ℤ) (hz : |v| ≤ y) (hx : y+3*|v| < x)
    (hc : 6*y+24*|v| < 7*x) (hy : x%3=y%3) (hv : x%3=v%3)
    (hn : x^2+y^2+v^2=n) (h : 17 ∣ x+5*y+5*v)
    (bad : ∀ d p q r : ℤ, 0 < d → d ∣ p → d ∣ q → d ∣ r →
      p^2+q^2+r^2=d^2*n → ¬max |p| (max |q| |r|)-min |p| (min |q| |r|) < d*(x-|v|)) :
    400*(59*n-(7*x+3*y-v)^2) ≤ (7*x+3*y-v)^2 := by
  rw [← hn]
  have h1 : 0 ≤ 7*x-6*y+24*v := by have := neg_le_abs v; omega
  have e0 := filterWide x y v 3 (1,-2,-2) (-2,1,-2) (-2,-2,1)
    [((2,2,-1),(1,-2,-2))] hz hx hc (by decide +kernel)
    (blocked n x y v 17 1 5 5 hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      _ bad 3 1 (-2) (-2) (-2) 1 (-2) (-2) (-2) 1 0 0 0 (by decide))
  have e13 := filterWide x y v 17 (1,-12,-12) (12,-8,9) (12,9,-8)
    [((12,9,-8),(1,-12,-12))] hz hx hc (by decide +kernel)
    (blocked n x y v 17 1 5 5 hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      _ bad 17 1 (-12) (-12) 12 (-8) 9 12 9 (-8) 1 (-5) (-5) (by decide))
  have e14 := filterWide x y v 51 (-47,-14,-14) (-14,-2,49) (-14,49,-2)
    [((47,14,14),(-14,-2,49)),((47,14,14),(-14,49,-2))] hz hx hc (by decide +kernel)
    (blocked n x y v 17 1 5 5 hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      _ bad 51 (-47) (-14) (-14) (-14) (-2) 49 (-14) 49 (-2) 21 3 3 (by decide))
  clear hy hv hn h bad
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left] at e0 e13 e14
  rw [abs_eq_max_neg] at hz hx hc e0 e13 e14
  have h23 : 0 ≤ 2*x-7*y-7*v ∧ 0 ≤ -x+2*y-v := by omega
  exact region17 x y v h1 h23.1 h23.2

/- Two planes meet at each split projective point. Only four
exceptional planes require keeping track of a second one. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem planes17 (x y v : ℤ)
    (h : let r := (x^2+y^2+v^2)%17
         r=1 ∨ r=2 ∨ r=4 ∨ r=8 ∨ r=9 ∨ r=13 ∨ r=15 ∨ r=16) :
    17 ∣ x-4*y ∨
    17 ∣ x+4*y ∨
    17 ∣ y+4*v ∨
    17 ∣ x-4*v ∨
    17 ∣ x+4*v ∨
    17 ∣ x+5*y-5*v ∨
    17 ∣ x-5*y+5*v ∨
    17 ∣ x-5*y-5*v ∨
    17 ∣ x+7*y+v ∨
    17 ∣ x+y+7*v ∨
    17 ∣ x-y+7*v ∨
    17 ∣ x-y-7*v ∨
    17 ∣ x-7*y+v ∨
    17 ∣ x-7*y-v ∨
    (17 ∣ y-4*v ∧ 17 ∣ x+7*y-v) ∨
    (17 ∣ y-4*v ∧ 17 ∣ x+y-7*v) ∨
    (17 ∣ x+7*y-v ∧ 17 ∣ x+y-7*v) ∨
    (17 ∣ x+5*y+5*v ∧ (17 ∣ x+y-7*v ∨ 17 ∣ y-4*v ∨ 17 ∣ x+7*y-v)) := by
  have table : ∀ i j k : Fin 17,
      let a := (i.val:ℤ)
      let b := (j.val:ℤ)
      let c := (k.val:ℤ)
      let r := (a^2+b^2+c^2)%17
      r=1 ∨ r=2 ∨ r=4 ∨ r=8 ∨ r=9 ∨ r=13 ∨ r=15 ∨ r=16 →
      17 ∣ a-4*b ∨
      17 ∣ a+4*b ∨
      17 ∣ b+4*c ∨
      17 ∣ a-4*c ∨
      17 ∣ a+4*c ∨
      17 ∣ a+5*b-5*c ∨
      17 ∣ a-5*b+5*c ∨
      17 ∣ a-5*b-5*c ∨
      17 ∣ a+7*b+c ∨
      17 ∣ a+b+7*c ∨
      17 ∣ a-b+7*c ∨
      17 ∣ a-b-7*c ∨
      17 ∣ a-7*b+c ∨
      17 ∣ a-7*b-c ∨
      (17 ∣ b-4*c ∧ 17 ∣ a+7*b-c) ∨
      (17 ∣ b-4*c ∧ 17 ∣ a+b-7*c) ∨
      (17 ∣ a+7*b-c ∧ 17 ∣ a+b-7*c) ∨
      (17 ∣ a+5*b+5*c ∧ (17 ∣ a+b-7*c ∨ 17 ∣ b-4*c ∨ 17 ∣ a+7*b-c)) := by
    intro i
    fin_cases i <;> decide +kernel
  have he : ((x%17)^2+(y%17)^2+(v%17)^2)%17=(x^2+y^2+v^2)%17 :=
    (((Int.mod_modEq x 17).pow 2).add ((Int.mod_modEq y 17).pow 2)).add ((Int.mod_modEq v 17).pow 2)
  have ht := table ⟨(x%17).toNat,by omega⟩ ⟨(y%17).toNat,by omega⟩ ⟨(v%17).toNat,by omega⟩
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (17:ℤ) ≠ 0)),he] at ht
  have h' := ht h
  clear ht h he table
  rcases h' with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · left
    omega
  · iterate 1 right
    left
    omega
  · iterate 2 right
    left
    omega
  · iterate 3 right
    left
    omega
  · iterate 4 right
    left
    omega
  · iterate 5 right
    left
    omega
  · iterate 6 right
    left
    omega
  · iterate 7 right
    left
    omega
  · iterate 8 right
    left
    omega
  · iterate 9 right
    left
    omega
  · iterate 10 right
    left
    omega
  · iterate 11 right
    left
    omega
  · iterate 12 right
    left
    omega
  · iterate 13 right
    left
    omega
  · iterate 14 right
    left
    constructor <;> omega
  · iterate 15 right
    left
    constructor <;> omega
  · iterate 16 right
    left
    constructor <;> omega
  · iterate 17 right
    omega

/- A first move suffices unless x+5y+5v vanishes modulo 17. The
remaining comparison uses the narrow cone around (7,3,-1). -/
set_option maxHeartbeats 7000000 in
private theorem initial17 (x y v n : ℤ) (hz : |v| ≤ y) (hx : y+3*|v| < x)
    (hc : 6*y+24*|v| < 7*x) (hy : x%3=y%3) (hv : x%3=v%3)
    (hn : x^2+y^2+v^2=n) (h17 : let r := n%17
           r=1 ∨ r=2 ∨ r=4 ∨ r=8 ∨ r=9 ∨ r=13 ∨ r=15 ∨ r=16)
    (bad : ∀ d p q r : ℤ, 0 < d → d ∣ p → d ∣ q → d ∣ r →
      p^2+q^2+r^2=d^2*n → ¬max |p| (max |q| |r|)-min |p| (min |q| |r|) < d*(x-|v|)) :
    400*(59*n-(7*x+3*y-v)^2) ≤ (7*x+3*y-v)^2 := by
  have planes := planes17 x y v (by rw [hn];exact h17)
  clear h17
  rcases planes with h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,_⟩
  · have e2 := filterWide x y v 51 (-46,14,17) (-22,-31,-34) (-1,38,-34)
      [] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 (-4) 0 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 51 (-46) 14 17 (-22) (-31) (-34) (-1) 38 (-34) (-12) 12 (-18) (by decide))
    clear hy hv hn h bad
    simp at e2
  · have e3 := filterWide x y v 17 (0,0,17) (8,15,0) (15,-8,0)
      [((8,15,0),(0,0,17))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 4 0 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 17 0 0 17 8 15 0 15 (-8) 0 0 8 (-2) (by decide))
    have e4 := filterWide x y v 51 (14,-46,17) (38,-1,-34) (31,22,34)
      [((38,-1,-34),(14,-46,17)),((31,22,34),(14,-46,17))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 4 0 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 51 14 (-46) 17 38 (-1) (-34) 31 22 34 (-3) 21 (-3) (by decide))
    clear hy hv hn h bad
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left] at e3 e4
    rw [abs_eq_max_neg] at hz hx hc e3 e4
    exfalso
    omega
  · have e7 := filterWide x y v 17 (0,8,15) (0,15,-8) (17,0,0)
      [((17,0,0),(0,8,15)),((17,0,0),(0,15,-8))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 0 1 4 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 17 0 8 15 0 15 (-8) 17 0 0 8 (-2) 0 (by decide))
    have e8 := filterWide x y v 51 (-34,38,-1) (34,31,22) (17,14,-46)
      [((34,31,22),(-34,38,-1))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 0 1 4 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 51 (-34) 38 (-1) 34 31 22 17 14 (-46) 21 (-3) (-3) (by decide))
    clear hy hv hn h bad
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left] at e7 e8
    rw [abs_eq_max_neg] at hz hx hc e7 e8
    exfalso
    omega
  · have e9 := filterWide x y v 17 (0,17,0) (8,0,-15) (15,0,8)
      [] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 0 (-4) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 17 0 17 0 8 0 (-15) 15 0 8 0 8 (-2) (by decide))
    clear hy hv hn h bad
    simp at e9
  · have e11 := filterWide x y v 17 (0,17,0) (8,0,15) (15,0,-8)
      [] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 0 4 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 17 0 17 0 8 0 15 15 0 (-8) 0 8 (-2) (by decide))
    clear hy hv hn h bad
    simp at e11
  · have e15 := filterWide x y v 17 (1,-12,12) (12,-8,-9) (12,9,8)
      [((12,9,8),(1,-12,12))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 5 (-5) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 17 1 (-12) 12 12 (-8) (-9) 12 9 8 1 (-5) (-5) (by decide))
    have e16 := filterWide x y v 51 (1,22,46) (34,34,-17) (38,-31,14)
      [((34,34,-17),(1,22,46)),((34,34,-17),(38,-31,14))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 5 (-5) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 51 1 22 46 34 34 (-17) 38 (-31) 14 18 0 21 (by decide))
    clear hy hv hn h bad
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left] at e15 e16
    rw [abs_eq_max_neg] at hz hx hc e15 e16
    exfalso
    omega
  · have e17 := filterWide x y v 17 (1,12,-12) (12,-9,-8) (12,8,9)
      [((12,8,9),(1,12,-12))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 (-5) 5 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 17 1 12 (-12) 12 (-9) (-8) 12 8 9 1 (-5) (-5) (by decide))
    have e18 := filterWide x y v 51 (1,46,22) (34,-17,34) (38,14,-31)
      [((38,14,-31),(1,46,22))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 (-5) 5 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 51 1 46 22 34 (-17) 34 38 14 (-31) 18 0 21 (by decide))
    clear hy hv hn h bad
    simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_left] at e17 e18
    rw [abs_eq_max_neg] at hz hx hc e17 e18
    exfalso
    omega
  · have e0 := filterWide x y v 3 (1,-2,-2) (-2,1,-2) (-2,-2,1)
      [((2,2,-1),(1,-2,-2))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 (-5) (-5) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 3 1 (-2) (-2) (-2) 1 (-2) (-2) (-2) 1 0 0 0 (by decide))
    have e19 := filterWide x y v 17 (1,12,12) (12,-9,8) (12,8,-9)
      [((12,8,-9),(1,12,12))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 (-5) (-5) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 17 1 12 12 12 (-9) 8 12 8 (-9) 1 (-5) (-5) (by decide))
    clear hy hv hn h bad
    simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_left] at e0 e19
    rw [abs_eq_max_neg] at hz hx hc e0 e19
    exfalso
    omega
  · have e21 := filterWide x y v 17 (8,-12,-9) (9,12,-8) (12,-1,12)
      [((9,12,-8),(8,-12,-9))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 7 1 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 17 8 (-12) (-9) 9 12 (-8) 12 (-1) 12 8 (-8) (-5) (by decide))
    have e22 := filterWide x y v 51 (2,14,-49) (49,-14,-2) (14,47,14)
      [((49,-14,-2),(2,14,-49))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 7 1 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 51 2 14 (-49) 49 (-14) (-2) 14 47 14 (-15) 15 (-3) (by decide))
    clear hy hv hn h bad
    simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_left] at e21 e22
    rw [abs_eq_max_neg] at hz hx hc e21 e22
    exfalso
    omega
  · have e25 := filterWide x y v 17 (8,-9,-12) (9,-8,12) (12,12,-1)
      [((12,12,-1),(8,-9,-12)),((12,12,-1),(9,-8,12))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 1 7 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 17 8 (-9) (-12) 9 (-8) 12 12 12 (-1) 8 (-8) (-5) (by decide))
    have e26 := filterWide x y v 51 (2,-49,14) (49,-2,-14) (14,14,47)
      [((49,-2,-14),(2,-49,14)),((49,-2,-14),(14,14,47))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 1 7 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 51 2 (-49) 14 49 (-2) (-14) 14 14 47 (-15) 15 (-3) (by decide))
    clear hy hv hn h bad
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left] at e25 e26
    rw [abs_eq_max_neg] at hz hx hc e25 e26
    exfalso
    omega
  · have e29 := filterWide x y v 17 (8,9,-12) (9,8,12) (12,-12,-1)
      [] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 (-1) 7 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 17 8 9 (-12) 9 8 12 12 (-12) (-1) 8 (-8) (-5) (by decide))
    clear hy hv hn h bad
    simp at e29
  · have e31 := filterWide x y v 17 (8,9,12) (9,8,-12) (12,-12,1)
      [] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 (-1) (-7) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 17 8 9 12 9 8 (-12) 12 (-12) 1 8 (-8) (-5) (by decide))
    clear hy hv hn h bad
    simp at e31
  · have e33 := filterWide x y v 17 (8,12,-9) (9,-12,-8) (12,1,12)
      [((8,12,-9),(9,-12,-8))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 (-7) 1 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 17 8 12 (-9) 9 (-12) (-8) 12 1 12 8 (-8) (-5) (by decide))
    have e34 := filterWide x y v 51 (50,-10,-1) (1,10,-50) (10,49,10)
      [((50,-10,-1),(1,10,-50))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 (-7) 1 hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 51 50 (-10) (-1) 1 10 (-50) 10 49 10 (-18) 18 (-24) (by decide))
    clear hy hv hn h bad
    simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_left] at e33 e34
    rw [abs_eq_max_neg] at hz hx hc e33 e34
    exfalso
    omega
  · have e35 := filterWide x y v 17 (8,12,9) (9,-12,8) (12,1,-12)
      [((8,12,9),(9,-12,8))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 (-7) (-1) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 17 8 12 9 9 (-12) 8 12 1 (-12) 8 (-8) (-5) (by decide))
    have e36 := filterWide x y v 51 (14,38,-31) (17,-34,-34) (46,1,22)
      [((46,1,22),(17,-34,-34))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 (-7) (-1) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 51 14 38 (-31) 17 (-34) (-34) 46 1 22 (-3) 0 12 (by decide))
    clear hy hv hn h bad
    simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_left] at e35 e36
    rw [abs_eq_max_neg] at hz hx hc e35 e36
    exfalso
    omega
  · have e5 := filterWide x y v 17 (0,8,-15) (0,15,8) (17,0,0)
      [((17,0,0),(0,8,-15)),((17,0,0),(0,15,8))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 0 1 (-4) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 17 0 8 (-15) 0 15 8 17 0 0 8 (-2) 0 (by decide))
    have e23 := filterWide x y v 17 (8,-12,9) (9,12,8) (12,-1,-12)
      [((9,12,8),(8,-12,9))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 7 (-1) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h')
        _ bad 17 8 (-12) 9 9 12 8 12 (-1) (-12) 8 (-8) (-5) (by decide))
    clear hy hv hn h h' bad
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left] at e5 e23
    rw [abs_eq_max_neg] at hz hx hc e5 e23
    exfalso
    omega
  · have e0 := filterWide x y v 3 (1,-2,-2) (-2,1,-2) (-2,-2,1)
      [((2,2,-1),(1,-2,-2))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 0 1 (-4) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 3 1 (-2) (-2) (-2) 1 (-2) (-2) (-2) 1 0 0 0 (by decide))
    have e5 := filterWide x y v 17 (0,8,-15) (0,15,8) (17,0,0)
      [((17,0,0),(0,8,-15)),((17,0,0),(0,15,8))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 0 1 (-4) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 17 0 8 (-15) 0 15 8 17 0 0 8 (-2) 0 (by decide))
    have e28 := filterWide x y v 51 (50,-1,-10) (1,-50,10) (10,10,49)
      [((50,-1,-10),(1,-50,10)),((50,-1,-10),(10,10,49))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 1 (-7) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h')
        _ bad 51 50 (-1) (-10) 1 (-50) 10 10 10 49 (-18) 18 (-24) (by decide))
    clear hy hv hn h h' bad
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left] at e0 e5 e28
    rw [abs_eq_max_neg] at hz hx hc e0 e5 e28
    exfalso
    omega
  · have e23 := filterWide x y v 17 (8,-12,9) (9,12,8) (12,-1,-12)
      [((9,12,8),(8,-12,9))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 7 (-1) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
        _ bad 17 8 (-12) 9 9 12 8 12 (-1) (-12) 8 (-8) (-5) (by decide))
    have e28 := filterWide x y v 51 (50,-1,-10) (1,-50,10) (10,10,49)
      [((50,-1,-10),(1,-50,10)),((50,-1,-10),(10,10,49))] hz hx hc (by decide +kernel)
      (blocked n x y v 17 1 1 (-7) hn hy hv
        (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h')
        _ bad 51 50 (-1) (-10) 1 (-50) 10 10 10 49 (-18) 18 (-24) (by decide))
    clear hy hv hn h h' bad
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left] at e23 e28
    rw [abs_eq_max_neg] at hz hx hc e23 e28
    exfalso
    omega
  · exact enter17 x y v n hz hx hc hy hv hn h bad

/-- Propagate an upper bound on a difference along a nearby ray. -/
private theorem nearPair (s p q A B : ℤ) (hs : 0 < s) (h : A-B ≤ 258)
    (hc : 2*((59*p-s*A)^2+(59*q-s*B)^2) ≤ (28*s)^2) :
    59*(p-q) ≤ 286*s := by
  have he : ((59*p-s*A)-(59*q-s*B))^2 ≤ (28*s)^2 := by
    nlinarith only [hc,sq_nonneg ((59*p-s*A)+(59*q-s*B))]
  have he' : (59*p-s*A)-(59*q-s*B) ≤ 28*s := by
    nlinarith only [he,hs]
  linarith only [he',mul_le_mul_of_nonneg_left h hs.le]

/-- The axis has squared length 59. Images of the axis under the
other sixteen moves, scaled by 51 and with suitable signs, have
coordinate differences at most 258. The deviation contributes at
most another 28 after multiplication by the axial component s. -/
private theorem nearCap (n w s p q r A B C : ℤ)
    (hw : 81*n < 148*w^2) (hw0 : 0 < w) (hs : 0 < s) (hc : 400*(59*n-s^2) ≤ s^2)
    (hn : p^2+q^2+r^2=2601*n) (ha : A^2+B^2+C^2=153459)
    (hu : A*p+B*q+C*r=2601*s)
    (hd : A-B ≤ 258 ∧ B-A ≤ 258 ∧ A-C ≤ 258 ∧ C-A ≤ 258 ∧ B-C ≤ 258 ∧ C-B ≤ 258) :
    max |p| (max |q| |r|)-min |p| (min |q| |r|) < 51*w := by
  have he : (59*p-s*A)^2+(59*q-s*B)^2+(59*r-s*C)^2=153459*(59*n-s^2) := by
    linear_combination 3481*hn + s^2*ha - 118*s*hu
  have hge : 0 ≤ 59*n-s^2 := by
    nlinarith only [he,sq_nonneg (59*p-s*A),sq_nonneg (59*q-s*B),sq_nonneg (59*r-s*C)]
  have hw' : 286*s < 3009*w := by
    have he' : (286*s)^2 < (3009*w)^2 := by
      nlinarith only [hw,hge,sq_nonneg s]
    nlinarith only [he',hw0]
  have he' : 2*((59*p-s*A)^2+(59*q-s*B)^2+(59*r-s*C)^2) ≤ (28*s)^2 := by
    rw [he]
    nlinarith only [hc,sq_nonneg s]
  obtain ⟨ab,ba,ac,ca,bc,cb⟩ := hd
  have pq := nearPair s p q A B hs ab (by nlinarith only [he',sq_nonneg (59*r-s*C)])
  have qp := nearPair s q p B A hs ba (by nlinarith only [he',sq_nonneg (59*r-s*C)])
  have pr := nearPair s p r A C hs ac (by nlinarith only [he',sq_nonneg (59*q-s*B)])
  have rp := nearPair s r p C A hs ca (by nlinarith only [he',sq_nonneg (59*q-s*B)])
  have qr := nearPair s q r B C hs bc (by nlinarith only [he',sq_nonneg (59*p-s*A)])
  have rq := nearPair s r q C B hs cb (by nlinarith only [he',sq_nonneg (59*p-s*A)])
  clear hw hc hn ha hu he hge he'
  simp only [abs_eq_max_neg]
  omega

private theorem clash (n x y v p A B C : ℤ) (hn : x^2+y^2+v^2=n)
    (hy : x%3=y%3) (hv : x%3=v%3) (h : p ∣ A*x+B*y+C*v)
    (w s : ℤ) (ha : 7*x+3*y-v=s) (hw : 81*n < 148*w^2)
    (hw0 : 0 < w) (hs : 0 < s) (hc : 400*(59*n-s^2) ≤ s^2)
    (bad : ∀ d p q r : ℤ, 0 < d → d ∣ p → d ∣ q → d ∣ r →
      p^2+q^2+r^2=d^2*n → ¬max |p| (max |q| |r|)-min |p| (min |q| |r|) < d*w)
    (a b c e f g r t u i j k : ℤ)
    (P Q R : ℤ)
    (cert : (0:ℤ) < 51 ∧
      (51 ∣ i*p ∧ 51 ∣ a+b+c-i*(A+B+C) ∧ 51 ∣ 3*(b-i*B) ∧ 51 ∣ 3*(c-i*C)) ∧
      (51 ∣ j*p ∧ 51 ∣ e+f+g-j*(A+B+C) ∧ 51 ∣ 3*(f-j*B) ∧ 51 ∣ 3*(g-j*C)) ∧
      (51 ∣ k*p ∧ 51 ∣ r+t+u-k*(A+B+C) ∧ 51 ∣ 3*(t-k*B) ∧ 51 ∣ 3*(u-k*C)) ∧
      a^2+e^2+r^2=51^2 ∧ b^2+f^2+t^2=51^2 ∧ c^2+g^2+u^2=51^2 ∧
      a*b+e*f+r*t=0 ∧ a*c+e*g+r*u=0 ∧ b*c+f*g+t*u=0)
    (base : P^2+Q^2+R^2=153459 ∧ P*a+Q*e+R*r=18207 ∧
      P*b+Q*f+R*t=7803 ∧ P*c+Q*g+R*u= -2601 ∧
      P-Q ≤ 258 ∧ Q-P ≤ 258 ∧ P-R ≤ 258 ∧ R-P ≤ 258 ∧ Q-R ≤ 258 ∧ R-Q ≤ 258) :
    False := by
  obtain ⟨hd,hp,hq,hr,he⟩ := mapped n x y v p A B C hn hy hv h 51 a b c e f g r t u i j k cert
  obtain ⟨h0,h1,h2,h3,h4⟩ := base
  apply bad 51 _ _ _ hd hp hq hr he
  refine nearCap n w s _ _ _ P Q R hw hw0 hs hc he h0 ?_ h4
  rw [← ha]
  linear_combination x*h1+y*h2+v*h3

set_option maxHeartbeats 4000000 in
private theorem forced17 (n w s : ℤ) (hw : 81*n < 148*w^2) (hw0 : 0 < w) (hs : 0 < s)
    (hc : 400*(59*n-s^2) ≤ s^2) (h17 : let r := n%17
           r=1 ∨ r=2 ∨ r=4 ∨ r=8 ∨ r=9 ∨ r=13 ∨ r=15 ∨ r=16)
    (bad : ∀ d p q r : ℤ, 0 < d → d ∣ p → d ∣ q → d ∣ r →
      p^2+q^2+r^2=d^2*n → ¬max |p| (max |q| |r|)-min |p| (min |q| |r|) < d*w)
    (x y v : ℤ) (hn : x^2+y^2+v^2=n) (ha : 7*x+3*y-v=s) (hy : x%3=y%3) (hv : x%3=v%3) :
    17 ∣ x+5*y+5*v ∧ 17 ∣ x+y-7*v := by
  have planes := planes17 x y v (by rw [hn];exact h17)
  have e0 : ¬17 ∣ x-4*y := by
    intro h
    exact clash n x y v 17 1 (-4) 0 hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      w s ha hw hw0 hs hc bad 46 (-14) (-17) 22 31 34 (-1) 38 (-34) 12 (-12) (-18)
      297 213 141 (by decide) (by decide)
  have e1 : ¬17 ∣ x+4*y := by
    intro h
    exact clash n x y v 17 1 4 0 hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      w s ha hw hw0 hs hc bad (-14) 46 (-17) 38 (-1) (-34) 31 22 34 3 21 (-3)
      57 297 249 (by decide) (by decide)
  have e2 : ¬17 ∣ y-4*v := by
    intro h
    exact clash n x y v 17 0 1 (-4) hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      w s ha hw hw0 hs hc bad 0 24 (-45) 0 45 24 51 0 0 24 (-6) 0
      117 111 357 (by decide) (by decide)
  have e3 : ¬17 ∣ y+4*v := by
    intro h
    exact clash n x y v 17 0 1 4 hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      w s ha hw hw0 hs hc bad 34 (-38) 1 34 31 22 17 14 (-46) (-21) (-3) (-3)
      123 309 207 (by decide) (by decide)
  have e4 : ¬17 ∣ x-4*v := by
    intro h
    exact clash n x y v 17 1 0 (-4) hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      w s ha hw hw0 hs hc bad 0 51 0 24 0 (-45) 45 0 24 0 24 (-6)
      153 213 291 (by decide) (by decide)
  have e5 : ¬17 ∣ x+4*v := by
    intro h
    exact clash n x y v 17 1 0 4 hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      w s ha hw hw0 hs hc bad 14 17 (-46) 38 (-34) (-1) 31 34 22 (-3) 21 (-3)
      195 165 297 (by decide) (by decide)
  have e7 : ¬17 ∣ x+5*y-5*v := by
    intro h
    exact clash n x y v 17 1 5 (-5) hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      w s ha hw hw0 hs hc bad (-3) 36 (-36) 36 (-24) (-27) 36 27 24 (-3) (-15) (-15)
      123 207 309 (by decide) (by decide)
  have e8 : ¬17 ∣ x-5*y+5*v := by
    intro h
    exact clash n x y v 17 1 (-5) 5 hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      w s ha hw hw0 hs hc bad 3 36 (-36) 36 (-27) (-24) 36 24 27 3 (-15) (-15)
      165 195 297 (by decide) (by decide)
  have e9 : ¬17 ∣ x-5*y-5*v := by
    intro h
    exact clash n x y v 17 1 (-5) (-5) hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      w s ha hw hw0 hs hc bad 3 36 36 36 (-27) 24 36 24 (-27) 3 (-15) (-15)
      93 147 351 (by decide) (by decide)
  have e10 : ¬17 ∣ x+7*y+v := by
    intro h
    exact clash n x y v 17 1 7 1 hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      w s ha hw hw0 hs hc bad 2 14 (-49) 49 (-14) (-2) 14 47 14 (-15) 15 (-3)
      105 303 225 (by decide) (by decide)
  have e11 : ¬17 ∣ x+7*y-v := by
    intro h
    exact clash n x y v 17 1 7 (-1) hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      w s ha hw hw0 hs hc bad 24 (-36) 27 27 36 24 36 (-3) (-36) 24 (-24) (-15)
      33 273 279 (by decide) (by decide)
  have e12 : ¬17 ∣ x+y+7*v := by
    intro h
    exact clash n x y v 17 1 1 7 hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      w s ha hw hw0 hs hc bad (-2) 49 (-14) 49 (-2) (-14) 14 14 47 15 15 (-3)
      147 351 93 (by decide) (by decide)
  have e14 : ¬17 ∣ x-y+7*v := by
    intro h
    exact clash n x y v 17 1 (-1) 7 hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      w s ha hw hw0 hs hc bad 24 27 (-36) 27 24 36 36 (-36) (-3) 24 (-24) (-15)
      285 225 147 (by decide) (by decide)
  have e15 : ¬17 ∣ x-y-7*v := by
    intro h
    exact clash n x y v 17 1 (-1) (-7) hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      w s ha hw hw0 hs hc bad 24 27 36 27 24 (-36) 36 (-36) 3 24 (-24) (-15)
      213 297 141 (by decide) (by decide)
  have e16 : ¬17 ∣ x-7*y+v := by
    intro h
    exact clash n x y v 17 1 (-7) 1 hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      w s ha hw hw0 hs hc bad 24 36 (-27) 27 (-36) (-24) 36 3 36 24 (-24) (-15)
      303 105 225 (by decide) (by decide)
  have e17 : ¬17 ∣ x-7*y-v := by
    intro h
    exact clash n x y v 17 1 (-7) (-1) hn hy hv
      (by simpa only [zero_mul,one_mul,neg_mul,zero_add,add_zero,sub_eq_add_neg] using h)
      w s ha hw hw0 hs hc bad 24 36 27 27 (-36) 24 36 3 (-36) 24 (-24) (-15)
      249 57 297 (by decide) (by decide)
  rcases planes with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨h,h'⟩
  · exact (e0 h).elim
  · exact (e1 h).elim
  · exact (e3 h).elim
  · exact (e4 h).elim
  · exact (e5 h).elim
  · exact (e7 h).elim
  · exact (e8 h).elim
  · exact (e9 h).elim
  · exact (e10 h).elim
  · exact (e12 h).elim
  · exact (e14 h).elim
  · exact (e15 h).elim
  · exact (e16 h).elim
  · exact (e17 h).elim
  · exact (e2 h.1).elim
  · exact (e2 h.1).elim
  · exact (e11 h.1).elim
  · exact ⟨h,h'.resolve_right (fun h => h.elim e2 e11)⟩

private theorem lift17 (u a b : ℤ) (k : ℕ)
    (h : (17:ℤ)^k ∣ u) (ha : (17:ℤ)^k ∣ a) (hb : (17:ℤ)^k ∣ b)
    (he : 17*(a+b) = -25*u) : (17:ℤ)^(k+1) ∣ u := by
  have hd : (17:ℤ)^k ∣ 3*u+2*(a+b) :=
    dvd_add (dvd_mul_of_dvd_right h 3) (dvd_mul_of_dvd_right (dvd_add ha hb) 2)
  obtain ⟨j,hj⟩ := hd
  refine ⟨j,?_⟩
  rw [pow_succ]
  linear_combination 17*hj - 2*he

private theorem zero17 (u : ℤ) (h : ∀ k : ℕ, (17:ℤ)^k ∣ u) : u = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h u.natAbs)
  rw [Int.natAbs_pow]
  exact u.natAbs.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)

/- Let a=(7,3,-1) and F have rows (12,9,-8), (12,-8,9), (1,-12,-12).
Both F/17 and its transpose preserve n and the scalar product with a.
Since F + Fᵀ = a aᵀ - 25 I, every integral linear form vanishing on
a acquires an additional factor of 17 at every iteration. -/
set_option maxHeartbeats 1500000 in
private theorem axis17 (n w s : ℤ) (hw : 81*n < 148*w^2) (hw0 : 0 < w) (hs : 0 < s)
    (hc : 400*(59*n-s^2) ≤ s^2) (h17 : let r := n%17
           r=1 ∨ r=2 ∨ r=4 ∨ r=8 ∨ r=9 ∨ r=13 ∨ r=15 ∨ r=16)
    (bad : ∀ d p q r : ℤ, 0 < d → d ∣ p → d ∣ q → d ∣ r →
      p^2+q^2+r^2=d^2*n → ¬max |p| (max |q| |r|)-min |p| (min |q| |r|) < d*w) :
    ∀ k : ℕ, ∀ x y v : ℤ, x^2+y^2+v^2=n → 7*x+3*y-v=s → x%3=y%3 → x%3=v%3 →
    (17:ℤ)^k ∣ x+7*v ∧ (17:ℤ)^k ∣ y+3*v := by
  intro k
  induction k with
  | zero => intros; simp
  | succ k ih =>
    intro x y v hn ha hy hv
    obtain ⟨h1,h2⟩ := forced17 n w s hw hw0 hs hc h17 bad x y v hn ha hy hv
    obtain ⟨c1,c2⟩ := ih x y v hn ha hy hv
    obtain ⟨X,hX⟩ : 17 ∣ 12*x+9*y-8*v := by omega
    obtain ⟨Y,hY⟩ : 17 ∣ 12*x-8*y+9*v := by omega
    obtain ⟨V,hV⟩ : 17 ∣ x-12*y-12*v := by omega
    have hf : X^2+Y^2+V^2=n := by
      apply mul_left_cancel₀ (show (289:ℤ) ≠ 0 by decide)
      calc
        289*(X^2+Y^2+V^2) = (17*X)^2+(17*Y)^2+(17*V)^2 := by ring
        _ = 289*n := by rw [← hX,← hY,← hV,← hn];ring
    obtain ⟨f1,f2⟩ := ih X Y V hf (by omega) (by omega) (by omega)
    obtain ⟨U,hU⟩ : 17 ∣ 12*x+12*y+v := by omega
    obtain ⟨T,hT⟩ : 17 ∣ 9*x-8*y-12*v := by omega
    obtain ⟨R,hR⟩ : 17 ∣ -8*x+9*y-12*v := by omega
    have hg : U^2+T^2+R^2=n := by
      apply mul_left_cancel₀ (show (289:ℤ) ≠ 0 by decide)
      calc
        289*(U^2+T^2+R^2) = (17*U)^2+(17*T)^2+(17*R)^2 := by ring
        _ = 289*n := by rw [← hU,← hT,← hR,← hn];ring
    obtain ⟨g1,g2⟩ := ih U T R hg (by omega) (by omega) (by omega)
    exact ⟨lift17 _ _ _ k c1 f1 g1 (by omega),lift17 _ _ _ k c2 f2 g2 (by omega)⟩

set_option maxHeartbeats 1500000 in
/-- If 3 divides n exactly once and −n is a nonzero square mod 17,
every triple under consideration admits a strict improvement. -/
theorem split17 (n x y z : ℕ) (hn : n%3=0) (h9 : n%9 ≠ 0) (hz : z ≤ y) (hy : y ≤ x)
    (he : n=x^2+y^2+z^2) (hxy : x%3=y%3)
    (hw : 81*n < 148*(x-z)^2)
    (hs : n%17=1 ∨ n%17=2 ∨ n%17=4 ∨ n%17=8 ∨ n%17=9 ∨ n%17=13 ∨ n%17=15 ∨ n%17=16) :
    ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ n=X^2+Y^2+Z^2 ∧ X-Z < x-z := by
  zify [show z ≤ x by omega] at he hw
  have ht : ((x:ℤ)^2+y^2+z^2)%3=0 := by rw [← he]; omega
  have hv : ∃ v : ℤ, |v|=(z:ℤ) ∧ (x:ℤ)%3=v%3 := by
    rcases (residues x y z ht).2 with h|h
    · exact ⟨z,abs_of_nonneg (by omega),h⟩
    · exact ⟨-(z:ℤ),by rw [abs_neg,abs_of_nonneg (by omega : 0 ≤ (z:ℤ))],h⟩
  obtain ⟨v,hzv,hv⟩ := hv
  have he' : (x:ℤ)^2+y^2+v^2=(n:ℤ) := by rw [← sq_abs v,hzv,he]
  have hp := support11 x y z (by omega) (by rw [← he];exact hw)
  have hp' := support x y z (by omega) (by rw [← he];exact hw)
  have h17 : let r := (n:ℤ)%17
             r=1 ∨ r=2 ∨ r=4 ∨ r=8 ∨ r=9 ∨ r=13 ∨ r=15 ∨ r=16 := by dsimp only;exact_mod_cast hs
  clear hs
  by_contra none
  have bad : ∀ d p q r : ℤ, 0 < d → d ∣ p → d ∣ q → d ∣ r →
      p^2+q^2+r^2=d^2*n → ¬max |p| (max |q| |r|)-min |p| (min |q| |r|) < d*((x:ℤ)-|v|) := by
    intro d p q r hd h1 h2 h3 e fail
    obtain ⟨X,Y,Z,hZ,hY,hN,hW⟩ := ray n ((x:ℤ)-|v|) d p q r hd h1 h2 h3 e fail
    exact none ⟨X,Y,Z,hZ,hY,by exact_mod_cast hN,by omega⟩
  have hc := initial17 x y v n (by omega) (by omega) (by omega) (by omega) hv he' h17 bad
  have allDvd (k : ℕ) := axis17 n ((x:ℤ)-|v|) (7*(x:ℤ)+3*y-v)
    (by rw [hzv];exact hw) (by omega) (by have := le_abs_self v;omega)
    hc h17 bad k x y v he' rfl (by omega) hv
  have e1 := zero17 _ (fun k => (allDvd k).1)
  have e2 := zero17 _ (fun k => (allDvd k).2)
  obtain ⟨t,ht⟩ : 3 ∣ v := by omega
  have hN : (n:ℤ)=9*(59*t^2) := by
    rw [← he',show (x:ℤ) = -7*v by omega,show (y:ℤ) = -3*v by omega,ht]
    ring
  omega

set_option maxHeartbeats 1000000 in
/-- The only untreated classes of m are squares modulo 5·11·17.
We allow the root to be zero at any of the three primes. -/
private theorem remaining (m : ℕ) (h : ¬(((3*m)%5=1 ∨ (3*m)%5=4) ∨ ((3*m)%11=2 ∨ (3*m)%11=6 ∨ (3*m)%11=7 ∨ (3*m)%11=8 ∨ (3*m)%11=10)))
    (h17 : ¬((3*m)%17=1 ∨ (3*m)%17=2 ∨ (3*m)%17=4 ∨ (3*m)%17=8 ∨ (3*m)%17=9 ∨ (3*m)%17=13 ∨ (3*m)%17=15 ∨ (3*m)%17=16)) :
    ∃ u : ℕ, m%935=u^2%935 := by
  have small : ∀ r : Fin 55, ¬(((3*r.val)%5=1 ∨ (3*r.val)%5=4) ∨ ((3*r.val)%11=2 ∨ (3*r.val)%11=6 ∨ (3*r.val)%11=7 ∨ (3*r.val)%11=8 ∨ (3*r.val)%11=10)) →
      ∃ a : Fin 55, r.val=a.val^2%55 := by decide +kernel
  have large : ∀ r : Fin 17, ¬((3*r.val)%17=1 ∨ (3*r.val)%17=2 ∨ (3*r.val)%17=4 ∨ (3*r.val)%17=8 ∨ (3*r.val)%17=9 ∨ (3*r.val)%17=13 ∨ (3*r.val)%17=15 ∨ (3*r.val)%17=16) →
      ∃ a : Fin 17, r.val=a.val^2%17 := by decide +kernel
  have e5 : (3*(m%55))%5=(3*m)%5 :=
    ((Nat.mod_modEq m 55).of_dvd (by decide : 5 ∣ 55)).mul_left 3
  have e11 : (3*(m%55))%11=(3*m)%11 :=
    ((Nat.mod_modEq m 55).of_dvd (by decide : 11 ∣ 55)).mul_left 3
  have e17 : (3*(m%17))%17=(3*m)%17 := (Nat.mod_modEq m 17).mul_left 3
  obtain ⟨a,ha⟩ := small ⟨m%55,Nat.mod_lt _ (by decide)⟩ (by dsimp only; rwa [e5,e11])
  obtain ⟨b,hb⟩ := large ⟨m%17,Nat.mod_lt _ (by decide)⟩ (by dsimp only; rwa [e17])
  clear h h17 small large e5 e11 e17
  let u := 221*a.val+715*b.val
  have h1 : u%55=a.val%55 := by unfold u;omega
  have h2 : u%17=b.val%17 := by unfold u;omega
  have he1 : u^2%55=a.val^2%55 := by rw [Nat.pow_mod,h1,← Nat.pow_mod]
  have he2 : u^2%17=b.val^2%17 := by rw [Nat.pow_mod,h2,← Nat.pow_mod]
  change m%55=a.val^2%55 at ha
  change m%17=b.val^2%17 at hb
  exact ⟨u,(Nat.modEq_and_modEq_iff_modEq_mul (a:=m) (b:=u^2)
    (by decide : Nat.Coprime 55 17)).mp ⟨ha.trans he1.symm,hb.trans he2.symm⟩⟩

/- The next eight lemmas are due to @kumagi, from PR 381781.
They characterize the integral Eisenstein norms by prime exponents. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a395008.R1.H2.R1.H1.R2.lean#L35-L48 (via LTS Wiki)
lemma four_of_even (a b : ℤ) (h : 2 ∣ a^2+a*b+b^2) : 4 ∣ a^2+a*b+b^2 := by
  have red : (a : ZMod 2)^2 + a*b + b^2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by simpa using h :
      ((2:ℕ) : ℤ) ∣ a^2+a*b+b^2)
    push_cast at this
    exact this
  have chk : ∀ x y : ZMod 2, x^2+x*y+y^2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha,hb⟩ := chk _ _ red
  obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha
  obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hb
  refine ⟨x^2+x*y+y^2, ?_⟩
  rw [hx,hy]
  norm_num
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a395008.R1.H2.R1.H1.R2.lean#L52-L100 (via LTS Wiki)
/-- A collision on a square grid produces a positive multiple of p
strictly below 3p. Parity rules out 2p. -/
lemma grid {p : ℕ} (odd : p%2 = 1) (r : ZMod p) (root : r^2+r+1 = 0) :
    ∃ a b : ℤ, a^2+a*b+b^2 = (p:ℤ) := by
  let k := p.sqrt
  by_cases hsq : k*k = p
  · refine ⟨k,0,?_⟩
    simp [sq,← Nat.cast_mul,hsq]
  have small : (k:ℤ)^2 < (p:ℤ) := by
    rw [sq,← Nat.cast_mul]
    exact Int.ofNat_lt.mpr (lt_of_le_of_ne (Nat.sqrt_le p) hsq)
  let : NeZero p := ⟨by omega⟩
  let f : Fin (k+1) × Fin (k+1) → ZMod p := fun v => v.1.val - r*v.2.val
  have gap : Fintype.card (ZMod p) < Fintype.card (Fin (k+1) × Fin (k+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨⟨i,j⟩,⟨u,v⟩,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f gap
  let a : ℤ := (i.val:ℤ) - u.val
  let b : ℤ := (j.val:ℤ) - v.val
  have rel : (a:ZMod p) = r*b := by
    unfold a b
    push_cast
    dsimp only [f] at h
    linear_combination h
  have dvd : (p:ℤ) ∣ a^2+a*b+b^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [rel]
    linear_combination (b:ZMod p)^2*root
  have ap : a^2 ≤ (k:ℤ)^2 := by
    have ar : -(k:ℤ) ≤ a ∧ a ≤ k := by unfold a; omega
    nlinarith [ar.1,ar.2]
  have bp : b^2 ≤ (k:ℤ)^2 := by
    have br : -(k:ℤ) ≤ b ∧ b ≤ k := by unfold b; omega
    nlinarith [br.1,br.2]
  have pos : 0 < a^2+a*b+b^2 := by
    by_contra! bad
    have az : a = 0 := by nlinarith [sq_nonneg (a+b),sq_nonneg b]
    have bz : b = 0 := by nlinarith
    exact ne (Prod.ext (Fin.ext (by change i.val = u.val; unfold a at az; omega)) (Fin.ext (by change j.val = v.val; unfold b at bz; omega)))
  have top : a^2+a*b+b^2 < 3*(p:ℤ) := by nlinarith [sq_nonneg (a-b)]
  obtain ⟨m,hm⟩ := dvd
  rw [hm] at pos top
  have mpos : 0 < m := by by_contra! hh; nlinarith
  have mlt : m < 3 := by by_contra! hh; nlinarith
  refine ⟨a,b,?_⟩
  rcases (by omega : m = 1 ∨ m = 2) with e|e
  · simpa [e] using hm
  · rw [e] at hm
    have := four_of_even a b (by omega)
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a395008.R1.H2.R1.H1.R2.lean#L102-L126 (via LTS Wiki)
lemma prime_norm {p : ℕ} (hp : p.Prime) (ok : p%3 ≠ 2) :
    ∃ a b : ℤ, a^2+a*b+b^2 = (p:ℤ) := by
  by_cases he : p = 3
  · subst p; exact ⟨1,1,by norm_num⟩
  have odd : p%2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have nd : ¬3 ∣ p := fun h =>
    (hp.eq_one_or_self_of_dvd 3 h).elim (by omega) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime hp]
    omega
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 hd
  have nu : (u : ZMod p) ≠ 1 := by
    intro h
    have : u = 1 := Units.ext h
    simp [this] at hu
  have cube : (u : ZMod p)^3 = 1 := by
    have := pow_orderOf_eq_one u
    rw [hu] at this
    simpa using congrArg (fun x : (ZMod p)ˣ => x.val) this
  apply grid odd (u:ZMod p)
  apply (mul_eq_zero.mp (show ((u:ZMod p)-1)*((u:ZMod p)^2+u+1) = 0 by
    linear_combination cube)).resolve_left
  exact sub_ne_zero.mpr nu

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a395008.R1.H2.R1.H1.R2.lean#L128-L135 (via LTS Wiki)
lemma norm_mul (m n : ℕ)
    (hm : ∃ a b : ℤ, a^2+a*b+b^2 = (m:ℤ)) (hn : ∃ a b : ℤ, a^2+a*b+b^2 = (n:ℤ)) :
    ∃ a b : ℤ, a^2+a*b+b^2 = ((m*n:ℕ):ℤ) := by
  obtain ⟨a,b,hab⟩ := hm
  obtain ⟨c,d,hcd⟩ := hn
  refine ⟨a*c-b*d,a*d+b*c+b*d,?_⟩
  rw [Nat.cast_mul,← hab,← hcd]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a395008.R1.H2.R1.H1.R2.lean#L137-L159 (via LTS Wiki)
theorem norm_of_parity (D : ℕ)
    (h : ∀ p : ℕ, p.Prime → p%3 = 2 → Even (D.factorization p)) :
    ∃ a b : ℤ, a^2+a*b+b^2 = (D:ℤ) := by
  by_cases hd : D = 0
  · exact ⟨0,0,by simp [hd]⟩
  let P (m : ℕ) := ∃ a b : ℤ, a^2+a*b+b^2 = (m:ℤ)
  have unit : P 1 := ⟨1,0,by norm_num⟩
  change P D
  conv => arg 1; rw [Nat.prod_primeFactors_pow_factorization hd]
  refine Finset.prod_induction _ P norm_mul unit ?_
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  by_cases e : p%3 = 2
  · obtain ⟨j,hj⟩ := h p pp e
    rw [hj,pow_add]
    exact ⟨(p^j:ℕ),0,by simp [sq]⟩
  · have aux (k : ℕ) : P (p^k) := by
      induction k with
      | zero => simpa using unit
      | succ k ih =>
        rw [pow_succ]
        exact norm_mul _ _ ih (prime_norm pp e)
    exact aux _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a395008.R1.H2.R1.H1.R2.lean#L161-L183 (via LTS Wiki)
lemma inert_zero {p : ℕ} [Fact p.Prime] (he : p%3 = 2)
    (a b : ZMod p) (h : a^2+a*b+b^2 = 0) : a = 0 ∧ b = 0 := by
  have hp : p.Prime := Fact.out
  by_cases hb : b = 0
  · simp [hb] at h
    exact ⟨h,hb⟩
  let r := a/b
  have root : r^2+r+1 = 0 := by
    unfold r
    field_simp
    linear_combination h
  have r3 : r^3 = 1 := by linear_combination (r-1)*root
  have rn : r ≠ 0 := fun hh => by simp [hh] at r3
  have e := ZMod.pow_card_sub_one_eq_one rn
  rw [show p-1 = 3*(p/3)+1 by omega, pow_succ,pow_mul,r3,one_pow,one_mul] at e
  rw [e] at root
  have d : p ∣ 3 := by
    apply (ZMod.natCast_eq_zero_iff 3 p).mp
    norm_num at root ⊢
    exact root
  have := (Nat.dvd_prime Nat.prime_three).mp d
  have := hp.two_le
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a395008.R1.H2.R1.H1.R2.lean#L185-L218 (via LTS Wiki)
lemma parity_of_norm (D : ℕ) (norm : ∃ a b : ℤ, a^2+a*b+b^2 = (D:ℤ)) :
    ∀ p : ℕ, p.Prime → p%3 = 2 → Even (D.factorization p) := by
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro p hp he
    by_cases hd : D = 0
    · simp [hd]
    by_cases dv : p ∣ D
    · let : Fact p.Prime := ⟨hp⟩
      obtain ⟨a,b,h⟩ := norm
      have red : (a:ZMod p)^2 + a*b + b^2 = 0 := by
        have co := congrArg (fun k : ℤ => (k:ZMod p)) h
        push_cast at co
        exact co.trans ((ZMod.natCast_eq_zero_iff _ _).mpr dv)
      obtain ⟨ha,hb⟩ := inert_zero he _ _ red
      obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
      obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
      let m := (u^2+u*v+v^2).toNat
      have nn : 0 ≤ u^2+u*v+v^2 := by nlinarith [sq_nonneg (u+v)]
      have mnorm : u^2+u*v+v^2 = (m:ℤ) := (Int.toNat_of_nonneg nn).symm
      have dm : D = p^2*m := by
        apply Int.ofNat_inj.mp
        push_cast
        rw [← h,hu,hv,← mnorm]
        ring
      have mn : m ≠ 0 := by intro e; simp [e] at dm; contradiction
      have smaller : m < D := by
        rw [dm]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero mn) (one_lt_pow₀ hp.one_lt (by decide))
      obtain ⟨t,ht⟩ := ih m smaller ⟨u,v,mnorm⟩ p hp he
      rw [dm,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) mn, Nat.factorization_pow,
        Finsupp.add_apply,Finsupp.smul_apply,hp.factorization_self,ht]
      exact ⟨1+t,by simp; omega⟩
    · simp [Nat.factorization_eq_zero_of_not_dvd dv]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a395008.R1.H2.R1.H1.R2.lean#L220-L232 (via LTS Wiki)
lemma gaps (a b : ℤ) :
    ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ u^2+u*v+v^2 = a^2+a*b+b^2 := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · exact ⟨a,b,ha,hb,rfl⟩
    · by_cases hc : 0 ≤ a+b
      · exact ⟨a+b,-b,hc,by omega,by ring⟩
      · exact ⟨-(a+b),a,by omega,ha,by ring⟩
  · by_cases hb : 0 ≤ b
    · by_cases hc : 0 ≤ a+b
      · exact ⟨a+b,-a,hc,by omega,by ring⟩
      · exact ⟨-(a+b),b,by omega,hb,by ring⟩
    · exact ⟨-a,-b,by omega,by omega,by ring⟩

/-- A represented norm cannot be 2 modulo three. -/
private theorem mod3_of_norm (d : ℕ)
    (h : ∃ a b : ℤ, a^2+a*b+b^2=(d:ℤ)) : d%3 ≠ 2 := by
  obtain ⟨a,b,he⟩ := h
  have he' : (d:ℤ)=(a-b)^2+3*(a*b) := by rw [← he];ring
  have hh : ((a-b)%3)^2%3=(a-b)^2%3 := (Int.mod_modEq (a-b) 3).pow 2
  have h3 : (a-b)%3=0 ∨ (a-b)%3=1 ∨ (a-b)%3=2 := by omega
  rcases h3 with h|h|h <;> norm_num [h] at hh <;> omega

/-- Once d is 1 mod 3 we only need primes up to the square root.
A larger inert divisor would leave a smaller cofactor 2 mod 3.
All inert exponents in that cofactor have already been checked. -/
theorem smallPrimes (d : ℕ) (h : d%3=1) :
    (∀ p : ℕ, p.Prime → p%3=2 → Even (d.factorization p)) ↔
    (∀ p : ℕ, p.Prime → p%3=2 → p*p ≤ d → Even (d.factorization p)) := by
  refine ⟨fun hd p hp h2 _ => hd p hp h2,?_⟩
  intro small p hp h2
  by_cases hs : p*p ≤ d
  · exact small p hp h2 hs
  by_cases hpd : p ∣ d
  · obtain ⟨k,hk⟩ := hpd
    have hk0 : k ≠ 0 := by intro e; simp [hk,e] at h
    have hkp : k < p := by
      by_contra! hle
      apply hs
      rw [hk]
      exact Nat.mul_le_mul_left p hle
    have hkr : k%3=2 := by
      rw [hk,Nat.mul_mod,h2] at h
      omega
    exfalso
    apply mod3_of_norm k _ hkr
    apply norm_of_parity
    intro q hq h3
    by_cases hqk : q ∣ k
    · have hqle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hqk
      have hq2 : q*q ≤ d := by rw [hk];exact Nat.mul_le_mul (by omega) hqle
      have he := small q hq h3 hq2
      have hn : ¬q ∣ p := by
        intro hqp
        have := (hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one
        omega
      rw [hk,Nat.factorization_mul hp.ne_zero hk0,Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hn,zero_add] at he
      exact he
    · simp [Nat.factorization_eq_zero_of_not_dvd hqk]
  · simp [Nat.factorization_eq_zero_of_not_dvd hpd]

/-- Strip the ramified prime before applying the small-divisor test.
This is an equivalence, including at primes larger than the cutoff. -/
theorem sieve_iff (D : ℕ) (hD : D ≠ 0) :
    (∃ a b : ℤ, a^2+a*b+b^2=(D:ℤ)) ↔
    let d := D / 3^(D.factorization 3)
    d%3=1 ∧ ∀ p : ℕ, p.Prime → p%3=2 → p*p ≤ d → Even (d.factorization p) := by
  let d := D / 3^(D.factorization 3)
  have h3 : ¬3 ∣ d := Nat.not_dvd_ordCompl Nat.prime_three hD
  have he (p : ℕ) (h : p%3=2) : d.factorization p = D.factorization p := by
    unfold d
    rw [Nat.factorization_ordCompl,Finsupp.erase_ne (show p ≠ 3 by omega)]
  constructor
  · intro norm
    have hd : ∀ p : ℕ, p.Prime → p%3=2 → Even (d.factorization p) :=
      fun p hp h => by rw [he p h];exact parity_of_norm D norm p hp h
    have := mod3_of_norm d (norm_of_parity d hd)
    exact ⟨show d%3=1 by omega,fun p hp h _ => hd p hp h⟩
  · intro test
    apply norm_of_parity
    intro p hp h
    rw [← he p h]
    exact (smallPrimes d test.1).mpr test.2 p hp h

/-- Either end of the allowed interval of signed diagonal sums works,
regardless of the argument of the Eisenstein integer. -/
theorem fromSlice (m t D w : ℕ) (he : m=t^2+2*D)
    (ht : 592*t^2 ≤ 243*m ∨ 215*m ≤ 296*t^2)
    (hd : ∃ a b : ℤ, a^2+a*b+b^2=(D:ℤ)) (hw : 243*m < 148*w^2) :
    ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ 3*m=X^2+Y^2+Z^2 ∧ X-Z < w := by
  obtain ⟨a,b,ha⟩ := hd
  obtain ⟨u,v,hu,hv,huv⟩ := gaps a b
  obtain ⟨i,j,hj,hi,hn⟩ : ∃ i j : ℤ, 0 ≤ j ∧ j ≤ i ∧ i^2+i*j+j^2=(D:ℤ) := by
    rcases le_total v u with h|h
    · exact ⟨u,v,hv,h,huv.trans ha⟩
    · exact ⟨v,u,hu,h,by rw [← ha,← huv];ring⟩
  obtain ⟨X,Y,Z,hZ,hY,hN,hW⟩ := orient t i j (by omega) hj hi
  zify at he hw
  refine ⟨X,Y,Z,hZ,hY,by zify;rw [hN,hn,he],?_⟩
  have h1 : i+2*j < (w:ℤ) := by
    have hl : 2*(i+2*j)^2 ≤ 3*(m:ℤ) := by
      nlinarith only [he,hn,sq_nonneg (t:ℤ),mul_nonneg
        (show 0 ≤ i-j by omega) (show 0 ≤ 2*i+j by omega)]
    nlinarith
  rcases ht with h|h
  · zify at h
    have h2 : 2*(t:ℤ) < (w:ℤ) := by nlinarith
    omega
  · zify at h
    have h2 : 3*(i+j) < (w:ℤ) := by
      have hh : 148*(3*(i+j))^2 ≤ 243*(m:ℤ) := by
        nlinarith only [he,hn,h,sq_nonneg (i-j)]
      nlinarith
    omega

/-- Exact local test for a fixed signed mean in the first class. -/
theorem bandOne (m t : ℕ) (ht : t^2 < m) :
    (∃ a b : ℤ, (m:ℤ)=t^2+6*(a^2+a*b+b^2)) ↔
      t^2%6=m%6 ∧
      let D := (m-t^2)/6
      let d := D/3^(D.factorization 3)
      d%3=1 ∧ ∀ p : ℕ, p.Prime → p%3=2 → p*p ≤ d → Even (d.factorization p) := by
  let D := (m-t^2)/6
  have aux (he : t^2%6=m%6) : D ≠ 0 ∧ m=t^2+6*D := by unfold D;omega
  constructor
  · rintro ⟨a,b,h⟩
    have h' : (m:ℤ)=((t^2:ℕ):ℤ)+6*(a^2+a*b+b^2) := by push_cast;exact h
    have he : t^2%6=m%6 := by omega
    obtain ⟨hd,hm⟩ := aux he
    refine ⟨he,(sieve_iff D hd).mp ⟨a,b,?_⟩⟩
    zify at hm
    omega
  · rintro ⟨he,h⟩
    obtain ⟨hd,hm⟩ := aux he
    obtain ⟨a,b,hn⟩ := (sieve_iff D hd).mpr h
    exact ⟨a,b,by rw [hn];exact_mod_cast hm⟩

/-- The same test needs no division by powers of 3 in the other class. -/
theorem bandTwo (m j : ℕ) (hm : m%3=2) (hj : 9*j^2 < m) :
    (∃ a b : ℤ, (m:ℤ)=9*j^2+2*(a^2+a*b+b^2)) ↔
      j^2%2=m%2 ∧
      let d := (m-9*j^2)/2
      ∀ p : ℕ, p.Prime → p%3=2 → p*p ≤ d → Even (d.factorization p) := by
  let d := (m-9*j^2)/2
  have aux (he : j^2%2=m%2) : d%3=1 ∧ m=9*j^2+2*d := by unfold d;omega
  constructor
  · rintro ⟨a,b,h⟩
    have h' : (m:ℤ)=9*((j^2:ℕ):ℤ)+2*(a^2+a*b+b^2) := by push_cast;exact h
    have he : j^2%2=m%2 := by omega
    obtain ⟨hd,hm'⟩ := aux he
    refine ⟨he,(smallPrimes d hd).mp (parity_of_norm d ⟨a,b,?_⟩)⟩
    zify at hm'
    omega
  · rintro ⟨he,h⟩
    obtain ⟨hd,hm'⟩ := aux he
    obtain ⟨a,b,hn⟩ := norm_of_parity d ((smallPrimes d hd).mpr h)
    exact ⟨a,b,by rw [hn];exact_mod_cast hm'⟩

/-- Either of the two scalar assertions gives a strict improvement
with the same quantitative constant as in the question. -/
private theorem tail (hh1 : H1) (hh2 : H2) (m w : ℕ) (hlarge : 1610612736 ≤ m)
    (sf : Squarefree m) (h8 : m%8 ≠ 5) (hs : ∃ u : ℕ, m%935=u^2%935)
    (h3 : m%3 ≠ 0) (hw : 243*m < 148*w^2) :
    ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ 3*m=X^2+Y^2+Z^2 ∧ X-Z < w := by
  rcases (by omega : m%3=1 ∨ m%3=2) with h|h
  · obtain ⟨t,ht,he,hq,hd⟩ := hh1 m hlarge sf h8 hs h
    let D := (m-t^2)/6
    have e : m=t^2+6*D := by unfold D;omega
    obtain ⟨a,b,hb⟩ := (bandOne m t ht).mpr ⟨he,hd⟩
    have hn : a^2+a*b+b^2=(D:ℤ) := by zify at e;omega
    apply fromSlice m t (3*D) w (by omega) hq _ hw
    exact norm_mul 3 D ⟨1,1,by norm_num⟩ ⟨a,b,hn⟩
  · obtain ⟨j,hj,he,hq,hd⟩ := hh2 m hlarge sf h8 hs h
    let d := (m-9*j^2)/2
    have e : m=9*j^2+2*d := by unfold d;omega
    obtain ⟨a,b,hb⟩ := (bandTwo m j h hj).mpr ⟨he,hd⟩
    apply fromSlice m (3*j) d w (by rw [mul_pow];omega) (by rw [mul_pow];omega) _ hw
    exact ⟨a,b,by zify at e;omega⟩

set_option maxHeartbeats 1000000 in
theorem descent (h₁ : H1) (h₂ : H2) (n x y z : ℕ) (hn : 1258 < n)
    (sf : Squarefree n) (h₃ : n%3=0) (hz : z ≤ y) (hy : y ≤ x)
    (he : n=x^2+y^2+z^2) (_hx : y+2*z < x) (hxy : x%3=y%3)
    (hw : 81*n < 148*(x-z)^2) :
    ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ n=X^2+Y^2+Z^2 ∧ X-Z < x-z := by
  obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero h₃
  obtain ⟨h3,h4,h8⟩ := admissible m x y z sf he
  by_cases small : m < 1610612736
  · exact improve _ _ hw (through m (by omega) small h3 h4 h8)
  have h9 : (3*m)%9 ≠ 0 := by omega
  by_cases h : ((3*m)%5=1 ∨ (3*m)%5=4) ∨ ((3*m)%11=2 ∨ (3*m)%11=6 ∨ (3*m)%11=7 ∨ (3*m)%11=8 ∨ (3*m)%11=10)
  · exact splitMove _ _ _ _ h₃ hz hy he hxy hw h
  by_cases h17 : (3*m)%17=1 ∨ (3*m)%17=2 ∨ (3*m)%17=4 ∨ (3*m)%17=8 ∨ (3*m)%17=9 ∨ (3*m)%17=13 ∨ (3*m)%17=15 ∨ (3*m)%17=16
  · exact split17 _ _ _ _ h₃ h9 hz hy he hxy hw h17
  have sm : Squarefree m := fun a ha => sf a (dvd_trans ha (dvd_mul_left m 3))
  exact tail h₁ h₂ m (x-z) (Nat.le_of_not_gt small) sm h8 (remaining m h h17) h3
    (by rw [← Nat.mul_assoc] at hw; exact hw)

theorem main : H1 → H2 → OMA.R_oeis_a395008_R1_H2_R1_H1_R1.H3 := descent

end OMA.R_oeis_a395008_R1_H2_R1_H1_R1_H3_R1
