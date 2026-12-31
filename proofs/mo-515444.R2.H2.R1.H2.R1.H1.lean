import OMAReductions.R_mo_515444_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Adapts packed finite-field certificate machinery from @mjkang-estrella (mo-515444.R2.H2.R1.H1)
-- and Touchard determinant identity from @masmt555 (mo-515444.R1) to order n = 302 (p = 691).

namespace OMA.P_mo_515444_R2_H2_R1_H2_R1_H1

open Polynomial Finset
namespace BellCheck

/-- A bound on the number of digits and on each digit. -/
structure Small (l h : ℕ) (f : ℕ[X]) : Prop where
  zero : ∀ i, l ≤ i → f.coeff i = 0
  bd : ∀ i, f.coeff i ≤ h

variable {l m h k b : ℕ} {f g : ℕ[X]}

theorem Small.mono (hf : Small l h f) (hl : l ≤ m) (hh : h ≤ k) : Small m k f :=
  ⟨fun i hi => hf.zero i (hl.trans hi), fun i => (hf.bd i).trans hh⟩

theorem Small.add (hf : Small l h f) (hg : Small m k g) :
    Small (max l m) (h+k) (f+g) := by
  constructor
  · intro i hi
    rw [coeff_add, hf.zero i (by omega), hg.zero i (by omega), add_zero]
  · intro i
    rw [coeff_add]
    exact Nat.add_le_add (hf.bd i) (hg.bd i)

set_option maxHeartbeats 1500000 in
theorem Small.mul (hf : Small l h f) (hg : Small m k g) :
    Small (l+m-1) ((l+m)*h*k) (f*g) := by
  have hz : ∀ i, l+m-1 ≤ i → (f*g).coeff i = 0 := by
    intro i hi
    rw [coeff_mul]
    apply sum_eq_zero
    rintro ⟨u,v⟩ huv
    change f.coeff u * g.coeff v = 0
    have he : u+v=i := by simpa using huv
    by_cases h1 : l ≤ u
    · rw [hf.zero u h1, zero_mul]
    · rw [hg.zero v (by omega), mul_zero]
  refine ⟨hz, ?_⟩
  intro i
  by_cases hc : i < l+m-1
  · rw [coeff_mul]
    calc
      _ ≤ ∑ _a ∈ Finset.HasAntidiagonal.antidiagonal i, h*k :=
        sum_le_sum fun t _ => Nat.mul_le_mul (hf.bd _) (hg.bd _)
      _ = (i+1)*(h*k) := by simp
      _ ≤ (l+m)*h*k := by rw [Nat.mul_assoc (l+m)];exact Nat.mul_le_mul_right _ (by omega)
  · rw [hz i (by omega)]
    omega

theorem Small.tail (hf : Small (l+1) h f) : Small l h (divX f) := by
  constructor
  · intro i hi
    rw [coeff_divX, hf.zero _ (by omega)]
  · intro i
    rw [coeff_divX]
    exact hf.bd _

theorem Small.nil (hf : Small 0 h f) : f = 0 := by
  ext i
  rw [hf.zero _ (Nat.zero_le i), coeff_zero]

theorem horner (b : ℕ) (f : ℕ[X]) :
    f.eval b = f.coeff 0 + b * (divX f).eval b := by
  simpa only [eval_add, eval_mul, eval_X, eval_C, add_comm] using
    (congrArg (eval b) (X_mul_divX_add f)).symm

theorem Small.pack_lt (hf : Small l h f) (hb : h < b) : f.eval b < b^l := by
  induction l generalizing f with
  | zero => simp [hf.nil]
  | succ l ih =>
    rw [horner, pow_succ']
    calc
      _ < b + b * (divX f).eval b := Nat.add_lt_add_right ((hf.bd _).trans_lt hb) _
      _ = b * ((divX f).eval b + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (ih hf.tail)

noncomputable def top : ℕ → ℕ[X] → ℕ[X]
  | 0, f => f
  | n+1, f => top n (divX f)
noncomputable def low : ℕ → ℕ[X] → ℕ[X]
  | 0, _ => 0
  | n+1, f => X * low n (divX f) + C (f.coeff 0)

theorem coeff_top (d i : ℕ) (f : ℕ[X]) : (top d f).coeff i = f.coeff (i+d) := by
  induction d generalizing f with
  | zero => simp [top]
  | succ k ih => simp [top, ih, Nat.add_assoc]

theorem coeff_low (d i : ℕ) (f : ℕ[X]) :
    (low d f).coeff i = if i<d then f.coeff i else 0 := by
  induction d generalizing f i with
  | zero => simp [low]
  | succ k ih =>
    cases i with
    | zero => simp [low]
    | succ i => simp [low, ih]

theorem split_poly (d : ℕ) (f : ℕ[X]) : low d f + top d f * X ^ d = f := by
  ext i
  rw [coeff_add, coeff_low, coeff_mul_X_pow', coeff_top]
  split_ifs <;> first | omega | simp_all [Nat.sub_add_cancel]

theorem Small.low' (hf : Small l h f) (d : ℕ) : Small d h (low d f) := by
  constructor
  · intro i hi
    rw [coeff_low, if_neg (not_lt.mpr hi)]
  · intro i
    rw [coeff_low]
    split
    exacts [hf.bd _, Nat.zero_le _]

theorem Small.top' (hf : Small l h f) (d : ℕ) : Small (l-d) h (top d f) := by
  constructor
  · intro i hi
    rw [coeff_top, hf.zero _ (by omega)]
  · intro i
    rw [coeff_top]
    exact hf.bd _

set_option maxHeartbeats 1500000 in
theorem Small.pack_split (hf : Small l h f) (hb : h < b) (d : ℕ) :
    f.eval b / b^d = (top d f).eval b ∧ f.eval b % b^d = (low d f).eval b := by
  have he := congrArg (eval b) (split_poly d f).symm
  simp only [eval_add, eval_mul, eval_pow, eval_X] at he
  rw [he, Nat.mul_comm ((top d f).eval b), Nat.add_mul_div_left _ _ (pow_pos (Nat.zero_lt_of_lt hb) _),
    Nat.div_eq_of_lt ((hf.low' d).pack_lt hb), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ((hf.low' d).pack_lt hb), Nat.zero_add]
  exact ⟨rfl,rfl⟩

def dig (b z i : ℕ) : ℕ := z / b^i % b

theorem Small.dig_eq (hf : Small l h f) (hb : h < b) (i : ℕ) :
    dig b (f.eval b) i = f.coeff i := by
  rw [dig,(hf.pack_split hb i).1,horner,Nat.add_mul_mod_self_left,coeff_top,zero_add,
    Nat.mod_eq_of_lt ((hf.bd _).trans_lt hb)]

end BellCheck

open Polynomial
namespace BellCheck

def half (d : ℕ) := 2^d
def radix (d : ℕ) := 2^(2*d)
def blocks (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => half d - 1 + radix d * blocks d m

theorem rad_eq (d : ℕ) : radix d = half d * half d := by
  simp [radix, half, two_mul, pow_add]
theorem half_pos (d : ℕ) : 0 < half d := pow_pos (by decide) _
theorem half_le (d : ℕ) : half d ≤ radix d := by
  rw [rad_eq]
  exact Nat.le_mul_of_pos_left _ (half_pos _)

set_option maxHeartbeats 1500000 in
theorem mask_digit {u : ℕ} (d v z : ℕ) (hu : u < radix d) :
    ((u + radix d*v) / half d &&& (half d - 1 + radix d*z)) =
    u / half d + radix d * ((v / half d) &&& z) := by
  have hd := half_pos d
  have hh := half_le d
  have hb : 0 < radix d := hd.trans_le hh
  let Y := (u + radix d*v) / half d
  have h1 : Y / radix d = v / half d := by
    dsimp [Y]
    rw [Nat.div_div_eq_div_mul, mul_comm (half d), ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hu, zero_add]
  have h0 : Y % half d = u / half d := by
    have ht : u / half d < half d :=
      (Nat.div_lt_iff_lt_mul hd).mpr (by rwa [rad_eq] at hu)
    dsimp [Y]
    rw [rad_eq, mul_assoc, Nat.add_mul_div_left _ _ hd,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  let Z := half d - 1 + radix d*z
  have hZ0 : Z % radix d = half d-1 := by
    dsimp [Z]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hZ1 : Z / radix d = z := by
    dsimp [Z]
    rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega), zero_add]
  have h2 : (Y &&& Z) % radix d = u / half d := by
    rw [show (Y &&& Z) % radix d = Y % radix d &&& Z % radix d from Nat.and_mod_two_pow, hZ0]
    change (Y % radix d &&& 2^d-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by
      change half d ∣ radix d
      rw [rad_eq]
      exact dvd_mul_right _ _)]
    exact h0
  have h3 : (Y &&& Z) / radix d = (v / half d &&& z) := by
    rw [show (Y &&& Z) / radix d = Y / radix d &&& Z / radix d from Nat.and_div_two_pow, hZ1, h1]
  exact (Nat.mod_add_div (Y &&& Z) (radix d)).symm.trans (by rw [h2, h3])

set_option maxHeartbeats 1500000 in
theorem approx {p D t : ℕ} (hp : 0 < p) (ht : t < D) :
    let q := t * (D/p) / D
    p * q ≤ t ∧ t < p*q + 2*p := by
  have hd : 0 < D := by omega
  let w := D/p
  let q := t*w/D
  have hq : q*D ≤ t*w := Nat.div_mul_le_self _ _
  have hq' : t*w < (q+1)*D := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hw : w*p ≤ D := Nat.div_mul_le_self _ _
  have hw' : D < (w+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  change p*q ≤ t ∧ t < p*q+2*p
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hd
    calc p*q*D = q*D*p := by ring
         _ ≤ t*w*p := Nat.mul_le_mul_right _ hq
         _ = t*(w*p) := mul_assoc _ _ _
         _ ≤ t*D := Nat.mul_le_mul_left _ hw
  · apply Nat.lt_of_mul_lt_mul_right (a := D)
    calc
      t*D ≤ t*((w+1)*p) := Nat.mul_le_mul_left _ hw'.le
      _ = (t*w+t)*p := by ring
      _ < ((q+1)*D+D)*p := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add hq' ht) hp
      _ = (p*q+2*p)*D := by ring

def tidy (d l p z : ℕ) : ℕ :=
  z - p * ((z * (half d / p) / half d) &&& blocks d l)

noncomputable def red (p : ℕ) (f : ℕ[X]) : (ZMod p)[X] :=
  f.map (Nat.castRingHom (ZMod p))

set_option maxHeartbeats 1500000 in
theorem tidy_ok {p d l h : ℕ} {f : ℕ[X]} (hp : 0 < p)
    (hh : h < half d) (hf : Small l h f) :
    ∃ r : ℕ[X], Small l (2*p) r ∧
      tidy d l p (f.eval (radix d)) = r.eval (radix d) ∧ red p r = red p f := by
  induction l generalizing f with
  | zero =>
    exact ⟨0,⟨by simp,by simp⟩,by simp [hf.nil,tidy],by rw [hf.nil]⟩
  | succ l ih =>
    obtain ⟨s, hs, he, hm⟩ := ih hf.tail
    let t := f.coeff 0
    let w := half d / p
    let q := t*w/half d
    have ht : t < half d := (hf.bd _).trans_lt hh
    have hq : p*q ≤ t ∧ t < p*q+2*p := approx hp ht
    have hu : t*w < radix d := by
      rw [rad_eq]
      exact Nat.mul_lt_mul_of_lt_of_le ht (Nat.div_le_self _ _) (half_pos _)
    refine ⟨X*s + C (t-p*q), ⟨?_,?_⟩, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => omega
      | succ i => simp [hs.zero i (by omega)]
    · intro i
      cases i with
      | zero => simp;omega
      | succ i => simpa using hs.bd i
    · rw [tidy,horner,blocks,add_mul,Nat.mul_assoc (radix d),mask_digit _ _ _ hu,
        eval_add,eval_mul,eval_X,eval_C,← he,tidy]
      have hv : p * ((divX f).eval (radix d) * (half d / p) / half d &&& blocks d l)
          ≤ (divX f).eval (radix d) := by
        let a := (divX f).eval (radix d)
        have hz : p * (a*w/half d) ≤ a := by
          apply Nat.le_of_mul_le_mul_right _ (half_pos d)
          rw [Nat.mul_assoc]
          calc
            _ ≤ p*(a*w) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
            _ = a*(w*p) := by ring
            _ ≤ a * half d := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        exact (Nat.mul_le_mul_left p Nat.and_le_left).trans hz
      rw [mul_add p, mul_left_comm p (radix d), Nat.mul_sub (radix d)]
      have hvm := Nat.mul_le_mul_left (radix d) hv
      change t + _ - (p * q + _) = _
      omega
    · have ht' : ((t-p*q : ℕ) : ZMod p) = (t : ZMod p) := by
        rw [Nat.cast_sub hq.1]
        simp
      calc
        _ = X * red p s + C (t : ZMod p) := by
          simp [red]
          simpa using congrArg (C : ZMod p →+* (ZMod p)[X]) ht'
        _ = red p f := by
          rw [hm]
          simpa [red,t] using congrArg (red p) (X_mul_divX_add f)

end BellCheck


open Polynomial
namespace BellCheck

variable {p n l h : ℕ} {f g : ℕ[X]}

@[simp] theorem red_coeff (p : ℕ) (f : ℕ[X]) (i : ℕ) :
    (red p f).coeff i = (f.coeff i : ZMod p) := by simp [red]

theorem Small.deg (hf : Small l h f) (hl : 0 < l) (p : ℕ) :
    (red p f).natDegree < l := by
  by_cases hz : red p f = 0
  · simpa [hz] using hl
  rw [natDegree_lt_iff_degree_lt hz, degree_lt_iff_coeff_zero]
  intro i hi
  rw [red_coeff,hf.zero i hi,Nat.cast_zero]

theorem red_low (h : (red p f).natDegree < n) : red p (low n f) = red p f := by
  ext i
  rw [red_coeff,coeff_low]
  split
  · rw [red_coeff]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : (red p f).natDegree < i),Nat.cast_zero]

set_option maxHeartbeats 1500000 in
theorem deg_triple {R : Type*} [CommRing R] [IsDomain R] {P J A L Q : R[X]}
    (hn : 1 < n) (hp : P.natDegree < 2*n)
    (ha : A.natDegree ≤ n) (hl : L.natDegree < 2*n)
    (hh : (J*A+X^(2*n)).natDegree < n)
    (hq : L + Q*X^(2*n) = P*J) : (P+Q*A).natDegree < n := by
  have hi : (P+Q*A)*X^(2*n) = P*(J*A+X^(2*n))-L*A := by
    linear_combination A * hq
  have hb : ((P+Q*A)*X^(2*n)).natDegree < 3*n := by
    rw [hi]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · exact natDegree_mul_le.trans_lt (by omega)
    · exact natDegree_mul_le.trans_lt (by omega)
  by_cases he : P+Q*A=0
  · simp [he];omega
  rw [natDegree_mul he (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at hb
  omega

/-- The configuration stores the packed *negative* modulus and an approximate
inverse in the reverse direction. If A is the negative modulus, then J*A
agrees with -X^(2n) in every degree at least n. -/
structure Spec where
  n : ℕ
  p : ℕ
  d : ℕ
  a : ℕ
  j : ℕ

def pbound (n p : ℕ) := (n+n)*(2*p)*(2*p)
def qbound (n p : ℕ) := (n+n-1+(n+1))*pbound n p*p
def tbound (n p : ℕ) := pbound n p + (n-1+(n+1))*qbound n p*p

structure Good (c : Spec) (A J : ℕ[X]) : Prop where
  hn : 1 < c.n
  hp : c.p.Prime
  room : tbound c.n c.p < half c.d
  roomQ : qbound c.n c.p < radix c.d
  roomXY : 2*c.p < radix c.d
  sa : Small (c.n+1) c.p A
  sj : Small (c.n+1) c.p J
  ea : c.a = A.eval (radix c.d)
  ej : c.j = J.eval (radix c.d)
  rev : (red c.p J * red c.p A + X^(2*c.n)).natDegree < c.n

def times (c : Spec) (x y : ℕ) : ℕ :=
  let P := x*y
  let Q := (P*c.j) / radix c.d ^ (2*c.n)
  let T := (P+Q*c.a) % radix c.d ^ c.n
  tidy c.d c.n c.p T

variable {c : Spec} {A J : ℕ[X]}
set_option maxHeartbeats 1500000 in
theorem Good.mul_ok (hc : Good c A J)
    (hf : Small c.n (2*c.p) f) (hg : Small c.n (2*c.p) g) :
    ∃ r q : ℕ[X], Small c.n (2*c.p) r ∧
      times c (f.eval (radix c.d)) (g.eval (radix c.d)) = r.eval (radix c.d) ∧
      red c.p r = red c.p f * red c.p g + red c.p q * red c.p A := by
  let b := radix c.d
  let P := f*g
  let Q := top (2*c.n) (P*J)
  let T := P+Q*A
  have hn := hc.hn
  have : Fact c.p.Prime := ⟨hc.hp⟩
  have hP : Small (c.n+c.n-1) (pbound c.n c.p) P := hf.mul hg
  have hJ : Small (c.n+c.n-1+(c.n+1)-1) (qbound c.n c.p) (P*J) := hP.mul hc.sj
  have hQ : Small (c.n-1) (qbound c.n c.p) Q :=
    ((hJ.top' (2*c.n)).mono (by omega) le_rfl)
  have hT : Small (2*c.n) (tbound c.n c.p) T :=
    (hP.add (hQ.mul hc.sa)).mono (by omega) le_rfl
  have hb : tbound c.n c.p < b := hc.room.trans_le (half_le _)
  have e : times c (f.eval b) (g.eval b) = tidy c.d c.n c.p ((low c.n T).eval b) := by
    change tidy c.d c.n c.p ((f.eval b*g.eval b+
        ((f.eval b*g.eval b*c.j)/b^(2*c.n))*c.a)%b^c.n) = _
    rw [hc.ej,hc.ea]
    change tidy c.d c.n c.p ((f.eval b*g.eval b+
        ((f.eval b*g.eval b*J.eval b)/b^(2*c.n))*A.eval b)%b^c.n) = _
    rw [← eval_mul, ← eval_mul, (hJ.pack_split hc.roomQ (2*c.n)).1,
      ← eval_mul, ← eval_add, (hT.pack_split hb c.n).2]
  obtain ⟨r,hr,he,hm⟩ := tidy_ok hc.hp.pos hc.room (hT.low' c.n)
  refine ⟨r,Q,hr,e.trans he,?_⟩
  have hi : (red c.p P+red c.p Q*red c.p A).natDegree < c.n := by
    let L := low (2*c.n) (P*J)
    apply deg_triple (L := red c.p L) hc.hn ((hP.deg (by omega) _).trans_le (by omega))
      (Nat.le_of_lt_succ (hc.sa.deg (by omega) _))
      ((hJ.low' _).deg (by omega) _) hc.rev
    simpa only [red, L, Q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X] using
      congrArg (red c.p) (split_poly (2*c.n) (P*J))
  have ht : (red c.p T).natDegree < c.n := by simpa [red,T] using hi
  rw [hm,red_low ht]
  simp [red,T,P]

end BellCheck


open Polynomial
namespace BellCheck

def xp (c : Spec) (x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => x
  | t+1, e =>
    if e ≤ 1 then x else
    let y := xp c x t (e/2)
    let z := times c y y
    if e%2 == 0 then z else times c x z

def subX (c : Spec) (x : ℕ) : ℕ :=
  tidy c.d c.n c.p (x + radix c.d * (c.p-1))

def sweep (c : Spec) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | m+1, x, acc =>
    let y := xp c x 17 c.p
    sweep c m y (times c (subX c y) acc)

variable {K : Type} [Field K] {p : ℕ}
variable {c : Spec} {A J : ℕ[X]}
variable {φ : (ZMod c.p)[X] →+* K}

def Rep {c : Spec} (φ : (ZMod c.p)[X] →+* K) (z : ℕ) (v : K) : Prop :=
  ∃ f : ℕ[X], Small c.n (2*c.p) f ∧ z = f.eval (radix c.d) ∧ φ (red c.p f) = v

variable {x y a : ℕ} {u v w : K}

theorem rep_mul (hc : Good c A J) (hφ : φ (red c.p A) = 0)
    (hx : Rep (c := c) φ x u) (hy : Rep (c := c) φ y v) :
    Rep (c := c) φ (times c x y) (u*v) := by
  obtain ⟨f,hf,rfl,hu⟩ := hx
  obtain ⟨g,hg,rfl,hv⟩ := hy
  obtain ⟨r,q,hr,he,hm⟩ := hc.mul_ok hf hg
  exact ⟨r,hr,he,by rw [hm,map_add,map_mul,map_mul,hφ,hu,hv,mul_zero,add_zero]⟩

theorem rep_pow (hc : Good c A J) (hφ : φ (red c.p A) = 0)
    (hx : Rep (c := c) φ x u) {e t : ℕ} (he : 0 < e) (ht : e < 2^t) :
    Rep (c := c) φ (xp c x t e) (u^e) := by
  induction t generalizing e with
  | zero => simp at ht; omega
  | succ t ih =>
    rw [xp]
    split
    · have : e=1 := by omega
      rwa [this,pow_one]
    · rw [pow_succ] at ht
      have h := ih (e := e/2) (by omega) (by omega)
      have hs := rep_mul hc hφ h h
      split
      · rename_i hev
        simp at hev
        rw [← pow_add] at hs
        rwa [show e / 2 + e / 2 = e by omega] at hs
      · rename_i hodd
        simp at hodd
        have hh := rep_mul hc hφ hx hs
        rw [← pow_add, ← pow_succ', show e/2+e/2+1=e by omega] at hh
        exact hh

theorem repX (hc : Good c A J) :
    Rep (c := c) φ (radix c.d) (φ X) := by
  refine ⟨X,⟨?_,?_⟩,by simp,by simp [red]⟩
  · intro i hi
    have := hc.hn
    rw [coeff_X, if_neg (by omega)]
  · intro i
    have := hc.hp.pos
    rw [coeff_X]
    split <;> omega

theorem rep_one (hc : Good c A J) : Rep (c := c) φ 1 1 := by
  refine ⟨1,⟨?_,?_⟩,by simp,by simp [red]⟩
  · intro i hi
    have := hc.hn
    rw [coeff_one, if_neg (by omega)]
  · intro i
    have := hc.hp.pos
    rw [coeff_one]
    split <;> omega

set_option maxHeartbeats 1500000 in
theorem rep_subX (hc : Good c A J) (hr : 2*c.p + c.p < half c.d)
    (hx : Rep (c := c) φ x u) : Rep (c := c) φ (subX c x) (u-φ X) := by
  obtain ⟨f,hf,rfl,hu⟩ := hx
  let g : ℕ[X] := X * C (c.p-1)
  have hg : Small c.n c.p g := by
    constructor
    · intro i hi
      have := hc.hn
      simp [g,coeff_X,show 1 ≠ i by omega]
    · intro i
      simp [g,coeff_X]
      split <;> simp
  have hfg : Small c.n (2*c.p+c.p) (f+g) :=
    (hf.add hg).mono (max_self _).le le_rfl
  obtain ⟨r,hr',he,hm⟩ := tidy_ok hc.hp.pos hr hfg
  refine ⟨r,hr',?_,?_⟩
  · simpa only [subX, g, eval_add, eval_mul, eval_C, eval_X] using he
  · have hn : ((c.p-1:ℕ) : ZMod c.p) = -1 := by
      rw [Nat.cast_sub hc.hp.pos];simp
    have hneg : red c.p g = -X := by
      simp only [red,g,Polynomial.map_mul,map_C,map_X]
      change X * C ((c.p-1:ℕ) : ZMod c.p) = _
      rw [hn]
      simp
    have ha : red c.p (f+g) = red c.p f + red c.p g := by simp [red]
    rw [hm,ha,hneg,map_add,map_neg,hu,sub_eq_add_neg]

theorem sweep_ok (hc : Good c A J) (hφ : φ (red c.p A) = 0)
    (hr : 2*c.p+c.p < half c.d) (ht : c.p < 2^17)
    (m : ℕ) (hx : Rep (c := c) φ x u) (ha : Rep (c := c) φ a v) :
    ∃ r : K, Rep (c := c) φ (sweep c m x a) r ∧
      (r ≠ 0 → v ≠ 0 ∧ ∀ i : ℕ, 0 < i → i ≤ m → u^(c.p^i) ≠ φ X) := by
  induction m generalizing x u a v with
  | zero =>
    exact ⟨v,ha,fun h => ⟨h,fun i hi hle => by omega⟩⟩
  | succ m ih =>
    have hy := rep_pow hc hφ hx hc.hp.pos ht
    have hprod := rep_mul hc hφ (rep_subX hc hr hy) ha
    obtain ⟨r,hrep,he⟩ := ih hy hprod
    refine ⟨r,hrep,fun hne => ?_⟩
    obtain ⟨hm,hq⟩ := he hne
    refine ⟨right_ne_zero_of_mul hm, ?_⟩
    rintro (_|i) hi hle
    · omega
    by_cases hi' : i=0
    · rw [hi',pow_one]
      exact sub_ne_zero.mp (left_ne_zero_of_mul hm)
    rw [pow_succ',pow_mul]
    exact hq i (by omega) (by omega)

end BellCheck

open Polynomial
namespace BellCheck

/-- Decode digits in base p and space them out for multiplication. -/
def unpack (p b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, z => z%p + b * unpack p b m (z/p)

theorem unpack_ok {p : ℕ} (hp : 0 < p) (b m z : ℕ) :
    ∃ f : ℕ[X], Small m p f ∧ unpack p b m z = f.eval b := by
  induction m generalizing z with
  | zero => exact ⟨0,⟨by simp,by simp⟩,by simp [unpack]⟩
  | succ m ih =>
    obtain ⟨f,hf,he⟩ := ih (z/p)
    refine ⟨X*f + C (z%p),⟨?_,?_⟩,?_⟩
    · rintro (_|i) hi
      · omega
      · simp [hf.zero i (by omega)]
    · rintro (_|i)
      · simp only [coeff_add,coeff_X_mul_zero,zero_add,coeff_C_zero]
        exact (Nat.mod_lt _ hp).le
      · simpa using hf.bd i
    · simp [unpack, he, add_comm]

def allNat (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m+1 => f m && allNat f m

theorem allNat_ok {f : ℕ → Bool} {m : ℕ} (h : allNat f m = true) :
    ∀ i < m, f i = true := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [allNat,Bool.and_eq_true] at h
    intro i hi
    by_cases he : i=m
    · exact he.symm ▸ h.1
    · exact ih h.2 _ (by omega)

def revTest (c : Spec) : Bool :=
  let b := radix c.d
  let z := c.j*c.a+b^(2*c.n)
  allNat (fun i => dig b z (c.n+i) % c.p == 0) (c.n+1)

def oneTest (c : Spec) (z : ℕ) : Bool :=
  allNat (fun i => dig (radix c.d) z i % c.p == (if i=0 then 1 else 0)) c.n

variable {c : Spec} {A J f : ℕ[X]}

set_option maxHeartbeats 1500000 in
theorem revTest_ok (hn : 1 < c.n) (_hp : c.p.Prime)
    (sa : Small (c.n+1) c.p A) (sj : Small (c.n+1) c.p J)
    (ea : c.a = A.eval (radix c.d)) (ej : c.j = J.eval (radix c.d))
    (hb : (c.n+1+(c.n+1))*c.p*c.p+1 < radix c.d)
    (ht : revTest c = true) :
    (red c.p J * red c.p A + X^(2*c.n)).natDegree < c.n := by
  have hx : Small (2*c.n+1) 1 (X^(2*c.n)) := by
    constructor
    · intro i hi
      simp [coeff_X_pow, show i ≠ 2*c.n by omega]
    · intro i
      rw [coeff_X_pow]; split <;> omega
  let P := J*A+X^(2*c.n)
  have hP : Small (2*c.n+1) ((c.n+1+(c.n+1))*c.p*c.p+1) P :=
    ((sj.mul sa).add hx).mono (by omega) le_rfl
  have hr : red c.p J * red c.p A + X^(2*c.n) = red c.p P := by
    simp [red,P]
  rw [hr]
  by_cases hz : red c.p P = 0
  · rw [hz,natDegree_zero];omega
  rw [natDegree_lt_iff_degree_lt hz,degree_lt_iff_coeff_zero]
  intro i hi
  rw [red_coeff]
  by_cases hh : 2*c.n+1 ≤ i
  · rw [hP.zero i hh,Nat.cast_zero]
  have ht' := allNat_ok ht (i-c.n) (by omega)
  change (dig (radix c.d) (c.j*c.a+radix c.d^(2*c.n)) (c.n+(i-c.n)) % c.p == 0) = true at ht'
  rw [beq_iff_eq,add_tsub_cancel_of_le hi,ej,ea,← eval_mul,← eval_X_pow,
    ← eval_add, hP.dig_eq hb] at ht'
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero ht')

set_option maxHeartbeats 1500000 in
theorem oneTest_ok (hc : Good c A J) {z : ℕ} (hf : Small c.n (2*c.p) f)
    (he : z = f.eval (radix c.d)) (ht : oneTest c z = true) : red c.p f = 1 := by
  have hn := hc.hn
  ext i
  rw [red_coeff,coeff_one]
  by_cases hi : i < c.n
  · have h := allNat_ok ht i hi
    change (dig (radix c.d) z i % c.p == (if i=0 then 1 else 0)) = true at h
    rw [beq_iff_eq,he,hf.dig_eq hc.roomXY] at h
    rw [← ZMod.natCast_mod (f.coeff i) c.p,h]
    split <;> simp_all
  · rw [hf.zero i (by omega), Nat.cast_zero, if_neg (by omega)]

def endTest (c : Spec) (w : ℕ) : Bool :=
  oneTest c (sweep c (c.n/2) (radix c.d) (unpack c.p (radix c.d) c.n w))

theorem forbid (hc : Good c A J) (hr : 2*c.p+c.p < half c.d)
    (ht : c.p < 2^17) {w : ℕ} (he : endTest c w = true)
    {K : Type} [Field K] (φ : (ZMod c.p)[X] →+* K) (hφ : φ (red c.p A) = 0) :
    ∀ i : ℕ, 0 < i → i ≤ c.n/2 → (φ X)^(c.p^i) ≠ φ X := by
  obtain ⟨f,hf,hv⟩ := unpack_ok hc.hp.pos (radix c.d) c.n w
  have hs : Rep (c := c) φ (unpack c.p (radix c.d) c.n w) (φ (red c.p f)) :=
    ⟨f,hf.mono le_rfl (by omega),hv,rfl⟩
  obtain ⟨r,⟨g,hg,hj,hd⟩,hr'⟩ := sweep_ok hc hφ hr ht (c.n/2) (repX hc) hs
  have ho := oneTest_ok hc hg hj he
  rw [ho,map_one] at hd
  exact (hr' (hd ▸ one_ne_zero)).2

end BellCheck

open Polynomial
namespace BellCheck

theorem root_period {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]}
    (hg : Irreducible g) :
    AdjoinRoot.mk g X ^ (p ^ g.natDegree) = AdjoinRoot.mk g X := by
  have : Fact (Irreducible g) := ⟨hg⟩
  let e := (AdjoinRoot.powerBasis hg.ne_zero).basis.equivFun.toEquiv
  let := Fintype.ofEquiv _ e.symm
  have hc : Fintype.card (AdjoinRoot g) = p ^ g.natDegree := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      AdjoinRoot.powerBasis_dim]
  rw [← hc]
  exact FiniteField.pow_card _

variable {c : Spec} {A J : ℕ[X]}
set_option maxHeartbeats 1500000 in
theorem prove_irreducible (hc : Good c A J) (hr : 2*c.p+c.p < half c.d)
    (ht : c.p < 2^17) {w : ℕ} (he : endTest c w = true)
    (F : (ZMod c.p)[X]) (hF : red c.p A = -F) (hd : F.natDegree = c.n) :
    Irreducible F := by
  have : Fact c.p.Prime := ⟨hc.hp⟩
  have hn := hc.hn
  have hz : F ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hd
    omega
  have hs : ∀ g : (ZMod c.p)[X], g ∣ F → g.natDegree ≤ c.n/2 → IsUnit g := by
    intro g hg hl
    by_contra hu
    obtain ⟨h,_,hi,hg'⟩ := exists_monic_irreducible_factor g hu
    have hh := dvd_trans hg' hg
    have ha : Fact (Irreducible h) := ⟨hi⟩
    have he' : AdjoinRoot.mk h (red c.p A) = 0 := by
      rw [hF,map_neg,AdjoinRoot.mk_eq_zero.mpr hh,neg_zero]
    exact forbid hc hr ht he (AdjoinRoot.mk h) he' _ hi.natDegree_pos
      ((natDegree_le_of_dvd hg' (ne_zero_of_dvd_ne_zero hz hg)).trans hl) (root_period hi)
  refine ⟨not_isUnit_of_natDegree_pos F (by omega), ?_⟩
  intro g h heq
  have hd1 := ne_zero_of_dvd_ne_zero hz (show g ∣ F from ⟨h,heq⟩)
  have hd2 := ne_zero_of_dvd_ne_zero hz (show h ∣ F from ⟨g,by rw [heq,mul_comm]⟩)
  rw [heq,natDegree_mul hd1 hd2] at hd
  by_cases hsmall : g.natDegree ≤ c.n / 2
  · exact Or.inl (hs g ⟨h,heq⟩ hsmall)
  · exact Or.inr (hs h ⟨g,by rw [heq,mul_comm]⟩ (by omega))

/-- The checker uses one prime and two packed coefficient lists. -/
def verify (c : Spec) (w : ℕ) : Prop :=
  1<c.n ∧ c.p.Prime ∧ c.p<2^17 ∧ tbound c.n c.p < half c.d ∧
  qbound c.n c.p < radix c.d ∧ 2*c.p < radix c.d ∧ 2*c.p+c.p < half c.d ∧
  (c.n+1+(c.n+1))*c.p*c.p+1 < radix c.d ∧
  revTest c = true ∧ endTest c w = true

def primeTest (p : ℕ) : Bool :=
  decide (2 ≤ p) && allNat (fun i => p % (i+2) != 0) (Nat.sqrt p - 1)

theorem primeTest_iff (p : ℕ) : p.Prime ↔ primeTest p = true := by
  rw [Nat.prime_def_le_sqrt,primeTest,Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h
    suffices hu : ∀ n ≤ Nat.sqrt p - 1, allNat (fun i => p%(i+2) != 0) n = true from
      hu _ le_rfl
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [allNat,Bool.and_eq_true,bne_iff_ne]
      exact ⟨fun h0 => h (n+2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h0),
        ih (by omega)⟩
  · intro h i hi hi' hdiv
    have ht := allNat_ok h (i-2) (by omega)
    simp [Nat.sub_add_cancel hi, Nat.mod_eq_zero_of_dvd hdiv] at ht

instance (c : Spec) (w : ℕ) : Decidable (verify c w) := by
  letI : Decidable c.p.Prime := decidable_of_iff' _ (primeTest_iff c.p)
  unfold verify
  infer_instance

set_option maxHeartbeats 1500000 in
theorem verify_ok {w z : ℕ} (hv : verify c w)
    (sa : Small (c.n+1) c.p A) (ea : c.a = A.eval (radix c.d))
    (ej : c.j = unpack c.p (radix c.d) (c.n+1) z)
    (F : (ZMod c.p)[X]) (ha : red c.p A = -F) (hd : F.natDegree = c.n) :
    Irreducible F := by
  obtain ⟨hn,hp,ht,hr,hq,hh,hu,hb,hm,he⟩ := hv
  obtain ⟨J,sj,hj⟩ := unpack_ok hp.pos (radix c.d) (c.n+1) z
  have hJ := ej.trans hj
  have hc : Good c A J :=
    ⟨hn,hp,hr,hq,hh,sa,sj,ea,hJ,revTest_ok hn hp sa sj ea hJ hb hm⟩
  exact prove_irreducible hc hu ht he F ha hd

end BellCheck

namespace BellCheck
def bump (k last : ℕ) : List ℕ → List ℕ
  | [] => [last]
  | v::L => (k*v + last) :: bump (k+1) v L
def S : ℕ → List ℕ
  | 0 => [1]
  | n+1 => bump 1 0 (S n)
def bits (b p : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::L => p-x%p + b*bits b p L

def build (n p d z : ℕ) : Spec :=
  ⟨n,p,d,bits (radix d) p (S n),unpack p (radix d) (n+1) z⟩
def chk (n p d z w : ℕ) : Prop := verify (build n p d z) w
instance (n p d z w : ℕ) : Decidable (chk n p d z w) := by
  unfold chk
  infer_instance

open Polynomial Finset

def at0 (L : List ℕ) (i : ℕ) := (L[i]?).getD 0

theorem bump_len (L : List ℕ) (k a : ℕ) : (bump k a L).length = L.length + 1 := by
  induction L generalizing k a with
  | nil => simp [bump]
  | cons x xs ih => simp [bump,ih]

theorem S_len (n : ℕ) : (S n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [S,bump_len,ih]

theorem bump_get (L : List ℕ) (k a i : ℕ) :
    at0 (bump k a L) i = (k+i) * at0 L i + (if i=0 then a else at0 L (i-1)) := by
  induction L generalizing k a i with
  | nil => cases i <;> simp [at0,bump]
  | cons x xs ih =>
    cases i with
    | zero => simp [at0,bump]
    | succ i =>
      change at0 (bump (k+1) x xs) i = _
      rw [ih]
      cases i <;> simp [at0,Nat.add_left_comm,Nat.add_comm]

theorem S_get (n i : ℕ) : at0 (S n) i = Nat.stirlingSecond (n+1) (i+1) := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]
      rfl
  | succ n ih =>
    rw [S,bump_get,Nat.stirlingSecond_succ_succ]
    cases i <;> simp [ih,add_comm,add_left_comm]

noncomputable def negList (p : ℕ) : List ℕ → ℕ[X]
  | [] => 0
  | v::L => C (p-v%p) + X*negList p L

theorem neg_ok (p b : ℕ) (L : List ℕ) :
    Small L.length p (negList p L) ∧ bits b p L = (negList p L).eval b := by
  induction L with
  | nil => exact ⟨⟨by simp [negList],by simp [negList]⟩,by simp [bits,negList]⟩
  | cons v L ih =>
    refine ⟨⟨?_,?_⟩,by simp [bits,negList,ih.2]⟩
    · rintro (_|i) hi
      · simp at hi
      · simp only [List.length_cons] at hi
        simp [negList,ih.1.zero i (by omega)]
    · rintro (_|i)
      · simp [negList]
      · simpa [negList] using ih.1.bd i

theorem neg_coeff (p : ℕ) (hp : 0 < p) (L : List ℕ) (i : ℕ) :
    (red p (negList p L)).coeff i = -(at0 L i : ZMod p) := by
  induction L generalizing i with
  | nil => simp [red,negList,at0]
  | cons v L ih =>
    rw [red_coeff]
    cases i with
    | zero =>
      simp only [negList, coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero]
      rw [Nat.cast_sub (Nat.mod_lt v hp).le]
      simp [at0]
    | succ i =>
      simpa [negList,at0,red_coeff] using ih i

noncomputable def touchard (R : Type) [CommRing R] (n : ℕ) : R[X] :=
  ∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : R) * X^k

set_option maxHeartbeats 1500000 in
theorem neg_row (p n : ℕ) (hp : 0 < p) :
    red p (negList p (S n)) = -touchard (ZMod p) n := by
  ext i
  rw [neg_coeff p hp,S_get,coeff_neg,touchard,finsetSum_coeff]
  by_cases hi : i<n+1
  · rw [Finset.sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp
    · intro j _ hji
      simp [coeff_X_pow,hji.symm]
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega),Nat.cast_zero]
    rw [Finset.sum_eq_zero]
    intro j hj
    have := mem_range.mp hj
    simp [coeff_X_pow,show i ≠ j by omega]

set_option maxHeartbeats 1500000 in
theorem touchard_monic (R : Type) [CommRing R] [Nontrivial R] (n : ℕ) :
    (touchard R n).Monic ∧ (touchard R n).natDegree = n := by
  rw [touchard,sum_range_succ, Nat.stirlingSecond_self, Nat.cast_one, map_one, one_mul, add_comm]
  have hh : (∑ k ∈ range n, C (Nat.stirlingSecond (n+1) (k+1) : R) * X^k).degree < ↑n := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => C (Nat.stirlingSecond (n+1) (k+1) : R) * X^k)]
    exact degree_sum_fin_lt _
  refine ⟨monic_X_pow_add hh, natDegree_eq_of_degree_eq_some ?_⟩
  rw [degree_add_eq_left_of_degree_lt,degree_X_pow]
  rwa [degree_X_pow]

set_option maxHeartbeats 1500000 in
theorem check_ok (n p d z w : ℕ) (hv : chk n p d z w) : Irreducible (touchard ℚ n) := by
  have hp : Fact p.Prime := ⟨hv.2.1⟩
  have h : Irreducible (touchard (ZMod p) n) := by
    obtain ⟨hs,he⟩ := neg_ok p (radix d) (S n)
    rw [S_len] at hs
    exact verify_ok (c := build n p d z) (z := z) hv hs he rfl _
      (neg_row p n hp.out.pos) (touchard_monic (ZMod p) n).2
  have hZ := (touchard_monic ℤ n).1
  have hi : Irreducible (touchard ℤ n) := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) _ hZ
    simpa [touchard,Polynomial.map_sum] using h
  have hh : Irreducible ((touchard ℤ n).map (algebraMap ℤ ℚ)) :=
    hZ.irreducible_iff_irreducible_map_fraction_map.mp hi
  simpa [touchard,Polynomial.map_sum] using hh

end BellCheck

namespace BellCheck

private theorem irred_touchard_302 : Irreducible (touchard ℚ 302) :=
  check_ok 302 691 69 0x2c32b614cd5a0c971a4c6f2dabc0b1e1507be19d50d0308c123b94494acde9330cbc60739368d0a6e6a4782505d9bb15d1439cdced64c946ee65fe3cd004a32131ccd81bb009b82a537f3931dd6f15b9afbc09fd8f2d11586dc33b7217571a5e76f7d9890e0468edf7466381808981c3e9528a6085ee442dca6680c4ec4010011017211bbd4dd20d727b74e1bcb3be5e0d626187caf8d23e3ddd21d161d90ba91228bc5d8dc99b69107fc9fe87afcdd81d8d0084d6eed909eaa6e793f7a14f5bf1ceb599974d6ff5459f7ba6635651f3b1373288b9b96d3cb26a789883a74cd1918be99575764dab2c1b5774735758cb9febf36e426afd7376664e688ef8cc94523426ff4610fdb5d72fd5e1dad7bf94c1f67980c4f44c48505db1b182ab71db68d6bb0363951212bd47395157a0c371dda8c2320c2987a6559bdcd4667adf596edbd57bb1f4e5aa9e1e05f1914893c9ac43713a4ea663d54d5e600154a0eeeb86b1f22e8 0x16655f92c4daa2aeefd9d49cb0b72e5b166702217f0f91c1eac52641f8c7db41f84acd566d4ef1ed24cd924a833e78aa57e552833743d8da51f65019fb7816bd353f04b399139b4e4bf9fba4bccb6e93c1bb2e752d5198a3f6a72aeb317088583e9f24a3c59283572af652875f080c5eb9146f25ec36c4adb44307513e6f2f2cd4de3c8d22f535f22d61cb0c31379d2763c2575b6e567e214b714682a9f951c259aa8f51bb204ed1e2d5d2613c8f38259a54fb458c5e93734eaaf2a4c415a1f5e01c4c7895c0df65f33e214fc75d5e1717d6ab0501a81fad98d3864f09d1a86638007f59ad7bda80913af7da37853b26167fd38e503589f2bde6f483d0bf11c6475d4677ce6ca3850a08604e5e7bbfbdc8fa8ac2c7183926b1e5c58e76ce01f0c4b7deb94101d865c7bbf46685c2a58fde226ec5e582bdaf9286b8aec6b16888f89c1dae0fc3f3373361cd95db06f06724567d912c025090097f9beffec656f4553d73f89 (by decide +kernel)

end BellCheck

open Matrix Polynomial Finset
namespace PascalTouchard

theorem binomial_rows (F : ℕ → ℚ[X]) (h0 : F 0 = 1)
    (hstep : ∀ n, F (n+1) = (X-1) * F n - X * derivative (F n)) :
    ∀ n, ∑ j ∈ range (n+2), ((n+1).choose j : ℚ[X]) * F j = X * F n := by
  intro n
  induction n with
  | zero => simp [sum_range_succ, hstep, h0]
  | succ n ih =>
    rw [Finset.sum_choose_succ_mul (fun i _ => F i) (n+1)]
    have hlin : ∑ j ∈ range (n+2), ((n+1).choose j : ℚ[X]) * F (j+1) =
        (X-1) * (∑ j ∈ range (n+2), ((n+1).choose j : ℚ[X]) * F j) -
        X * derivative (∑ j ∈ range (n+2), ((n+1).choose j : ℚ[X]) * F j) := by
      rw [derivative_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      rw [hstep, derivative_natCast_mul]
      ring
    rw [hlin, ih, hstep n, derivative_mul, derivative_X]
    ring

private lemma truncated_row (F : ℕ → ℚ[X])
    (hrow : ∀ i, ∑ j ∈ range (i+2), ((i+1).choose j : ℚ[X]) * F j = X*F i)
    (n : ℕ) (i : Fin (n+1)) :
    X*F i.val - ∑ j : Fin (n+1), ((i.val+1).choose j.val : ℚ[X]) * F j.val =
      if i = Fin.last n then F (n+1) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ((i.val+1).choose j : ℚ[X]) * F j)]
  by_cases hi : i = Fin.last n
  · subst i
    simp only [Fin.val_last, if_true]
    rw [← hrow, sum_range_succ _ (n+1)]
    simp
  · rw [if_neg hi, sub_eq_zero, ← hrow]
    apply sum_subset (range_mono ?_)
    · intro j _ hj
      simp only [mem_range, not_lt] at hj
      simp [Nat.choose_eq_zero_of_lt (show i.val+1<j by omega)]
    · have hne : i.val ≠ n := fun h => hi (Fin.ext h)
      have := i.isLt
      omega

theorem charpoly_from_rows (F : ℕ → ℚ[X]) (h0 : F 0 = 1)
    (hrow : ∀ i, ∑ j ∈ range (i+2), ((i+1).choose j : ℚ[X]) * F j = X*F i)
    (n : ℕ) : (_root_.OMA.S_mo_515444.shiftedPascal n).charpoly = F n := by
  cases n with
  | zero => simp [Matrix.charpoly, h0]
  | succ n =>
    let A := (_root_.OMA.S_mo_515444.shiftedPascal (n+1)).charmatrix
    let v (i : Fin (n+1)) := if i = Fin.last n then F (n+1) else 0
    have hcol (i : Fin (n+1)) : ∑ j : Fin (n+1), F j.val • A i j = v i := by
      have hentry (j : Fin (n+1)) : A i j =
          (if i=j then X else 0) - ((i.val+1).choose j.val : ℚ[X]) := by
        rw [show A i j = _ from Matrix.charmatrix_apply _ i j, Matrix.diagonal_apply]
        simp [_root_.OMA.S_mo_515444.shiftedPascal]
      simp_rw [hentry, smul_eq_mul, mul_sub, mul_ite, mul_zero]
      rw [sum_sub_distrib]
      simp only [sum_ite_eq, mem_univ, if_true]
      simpa only [mul_comm] using truncated_row F hrow n i
    have hdet : (A.updateCol 0 v).det = A.det := by
      have h := Matrix.det_updateCol_sum A 0 (fun j => F j.val)
      simpa only [hcol, Fin.val_zero, h0, one_smul] using h
    let B := (A.updateCol 0 v).submatrix (Fin.last n).succAbove Fin.succ
    have hentry (i j : Fin n) (hij : i.val < j.val+1) :
        B i j = -C (((i.val+1).choose (j.val+1)) : ℚ) := by
      have hne : i.castSucc ≠ j.succ := fun h => (ne_of_lt hij) (congrArg Fin.val h)
      change (A.updateCol 0 v) ((Fin.last n).succAbove i) j.succ = _
      rw [Fin.succAbove_last_apply, Matrix.updateCol_ne (Fin.succ_ne_zero j)]
      exact Matrix.charmatrix_apply_ne _ _ _ hne
    have hB : B.IsLowerTriangular := by
      intro i j hij
      have hij' : i.val < j.val := hij
      rw [hentry i j (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have hdiag (i : Fin n) : B i i = -1 := by rw [hentry i i (by omega)]; simp
    have hminor : B.det = (-1)^n := by
      rw [Matrix.det_of_isLowerTriangular B hB]
      simp [hdiag]
    change A.det = F (n+1)
    rw [← hdet, det_succ_column_zero, sum_eq_single (Fin.last n)]
    · change (-1:ℚ[X]) ^ n * (A.updateCol 0 v) (Fin.last n) 0 * B.det = F (n+1)
      rw [Matrix.updateCol_self, hminor]
      simp only [v, if_true]
      calc
        _ = ((-1 : ℚ[X])^2)^n * F (n+1) := by rw [pow_two, mul_pow]; ring
        _ = _ := by simp
    · intro i _ hi
      simp [Matrix.updateCol_self, v, hi]
    · simp

theorem charpoly_recurrence (F : ℕ → ℚ[X]) (h0 : F 0 = 1)
    (hstep : ∀ n, F (n+1) = (X-1)*F n - X*derivative (F n)) (n : ℕ) :
    (_root_.OMA.S_mo_515444.shiftedPascal n).charpoly = F n :=
  charpoly_from_rows F h0 (binomial_rows F h0 hstep) n

end PascalTouchard

namespace ShiftedPascal
open Polynomial

/-- Coefficients of the signed Touchard recurrence in terms of Stirling numbers. -/
theorem coeff_signed_touchard (F : ℕ → Polynomial ℚ) (h0 : F 0 = 1)
    (hstep : ∀ n, F (n+1) = (X-1)*F n-X*(F n).derivative) (n k : ℕ) :
    (F n).coeff k = (-1:ℚ)^(n+k) * Nat.stirlingSecond (n+1) (k+1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [h0,Nat.stirlingSecond_self]
    | succ k =>
      have hz : Nat.stirlingSecond 1 (k+1+1) = 0 :=
        Nat.stirlingSecond_eq_zero_of_lt (by omega)
      simp [h0,hz,coeff_one]
  | succ n ih =>
    rw [hstep,sub_mul,one_mul]
    cases k with
    | zero =>
      simp [ih,pow_succ,Nat.stirlingSecond_one_right]
    | succ k =>
      simp only [coeff_sub,coeff_X_mul,coeff_derivative,ih]
      rw [Nat.stirlingSecond_succ_succ (n+1) (k+1)]
      push_cast
      have es : n+1+(k+1)=(n+k+1)+1 := by omega
      rw [es,show n+(k+1)=n+k+1 by omega, pow_succ, pow_succ]
      ring

end ShiftedPascal

open Finset Polynomial Matrix
namespace PascalTouchard

theorem signed_representation (n : ℕ)
    (hcoeff : ∀ k, (_root_.OMA.S_mo_515444.shiftedPascal n).charpoly.coeff k =
      (-1 : ℚ)^(n+k) * Nat.stirlingSecond (n+1) (k+1)) :
    (_root_.OMA.S_mo_515444.shiftedPascal n).charpoly =
      (-1 : ℚ[X])^n *
      (∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℚ) * X^k).comp (-X) := by
  let P := (_root_.OMA.S_mo_515444.shiftedPascal n).charpoly
  change P = _
  rw [Polynomial.sum_comp, mul_sum]
  calc
    P = ∑ k ∈ range (n+1), C (P.coeff k) * X^k := by
      apply as_sum_range_C_mul_X_pow'
      simp [P]
    _ = _ := by
      apply sum_congr rfl
      intro k _
      rw [show P.coeff k = _ from hcoeff k]
      simp only [pow_add, map_mul, map_pow, map_neg, map_one, mul_comp, C_comp,
        pow_comp, X_comp]
      rw [show (-X : ℚ[X]) = (-1)*X by ring, mul_pow]
      ring

theorem irreducible_sign_iff (n : ℕ) (U : ℚ[X]) :
    Irreducible ((-1 : ℚ[X])^n * U.comp (-X)) ↔ Irreducible U := by
  rw [irreducible_isUnit_mul (isUnit_one.neg.pow n)]
  exact MulEquiv.irreducible_iff (Polynomial.algEquivAevalNegX (R := ℚ)).toMulEquiv

end PascalTouchard

open Finset Polynomial Matrix
namespace PascalTouchard

theorem actual_coeff (n k : ℕ) : (_root_.OMA.S_mo_515444.shiftedPascal n).charpoly.coeff k =
    (-1 : ℚ)^(n+k) * Nat.stirlingSecond (n+1) (k+1) := by
  let F : ℕ → ℚ[X] := Nat.rec 1 (fun _ P => (X-1)*P-X*derivative P)
  have h0 : F 0 = 1 := rfl
  have hstep : ∀ i, F (i+1) = (X-1)*F i-X*derivative (F i) := fun _ => rfl
  rw [charpoly_recurrence F h0 hstep n]
  exact ShiftedPascal.coeff_signed_touchard F h0 hstep n k

theorem actual_signed_touchard (n : ℕ) : (_root_.OMA.S_mo_515444.shiftedPascal n).charpoly =
    (-1 : ℚ[X])^n *
    (∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℚ) * X^k).comp (-X) :=
  signed_representation n (actual_coeff n)

theorem actual_irreducible_iff (n : ℕ) : Irreducible (_root_.OMA.S_mo_515444.shiftedPascal n).charpoly ↔
    Irreducible (∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℚ) * X^k) := by
  rw [actual_signed_touchard, irreducible_sign_iff]


end PascalTouchard

end OMA.P_mo_515444_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_515444_R2_H2_R1_H2_R1.H1 := by
  apply (OMA.P_mo_515444_R2_H2_R1_H2_R1_H1.PascalTouchard.actual_irreducible_iff 302).mpr
  exact OMA.P_mo_515444_R2_H2_R1_H2_R1_H1.BellCheck.irred_touchard_302
