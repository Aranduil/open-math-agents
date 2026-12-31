import OMAReductions.R_mo_383495_R2_H2_R1_H2_R1_H2_R1

/-!
# The trinomial X^n - X - 1 in the next odd interval

Source: https://mathoverflow.net/questions/383495 (Zhi-Wei Sun)
Source: https://oeis.org/A223934/b223934.txt (Sun's prime choices through n = 499)
Credit: @jarrettbranch for the formalization, @bigdegenenergy for R2,
kr for the parity split, and the authors of the two odd interval reductions.
Credit: @mjkang-estrella for the packed arithmetic, Frobenius test and interval
assembly in the proof for odd degrees up to 307, adapted here.
Source: https://github.com/lefttosolve2/open-math-agents/blob/f51f574267359d05392fdb97a0fe7cd7b378587a/proofs/mo-383495.R2.H2.R1.H2.R1.H1.lean

For each odd n from 309 to 613 a witness consists of a prime p, a digit
width parameter d, and the base-p encoding of the inverse of the product
of X^(p^i) - X for 1 ≤ i ≤ n/2 modulo X^n - X - 1. Such an inverse rules
out any irreducible factor of degree at most n/2 by passage to its root field.
The choices above 500 and all inverse certificates were computed separately.
The primality, size and inverse tests are proved by kernel reduction.

We specialize the modular multiplication to the trinomial. Splitting a
product into L + X^n Q gives L + X Q + Q in the quotient. All three
summands have degree below n and each coefficient in the folded result
is at most 24 n p². Thus one split and a parallel coefficient reduction
suffice with radix 2^(2d) whenever 2^d > 24 n p².
-/

open Polynomial Finset
namespace OddTrinomial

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

end OddTrinomial

open Polynomial
namespace OddTrinomial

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

end OddTrinomial


open Polynomial
namespace OddTrinomial

variable {p n l h : ℕ} {f g : ℕ[X]}

@[simp] theorem red_coeff (p : ℕ) (f : ℕ[X]) (i : ℕ) :
    (red p f).coeff i = (f.coeff i : ZMod p) := by simp [red]

/-- Multiplication by X shifts the coefficient bound by one place. -/
theorem Small.mulX (hf : Small l h f) : Small (l+1) h (f*X) := by
  constructor
  · rintro (_|i) hi
    · omega
    · rw [coeff_mul_X, hf.zero i (by omega)]
  · rintro (_|i)
    · simp
    · rw [coeff_mul_X]; exact hf.bd _

structure Spec where
  n : ℕ
  p : ℕ
  d : ℕ

def pbound (n p : ℕ) := (n+n)*(2*p)*(2*p)
def tbound (n p : ℕ) := pbound n p + pbound n p + pbound n p

structure Good (c : Spec) (A : ℕ[X]) : Prop where
  hn : 1 < c.n
  hp : c.p.Prime
  room : tbound c.n c.p < half c.d
  roomXY : 2*c.p < radix c.d
  tri : red c.p A = -(X^c.n-X-1)

/-- Split P = L + X^n Q. The single fold L + X Q + Q has degree less than n. -/
def times (c : Spec) (x y : ℕ) : ℕ :=
  let b := radix c.d
  let W := b^c.n
  let P := x*y
  let Q := P / W
  tidy c.d c.n c.p (P % W + Q*b + Q)

variable {c : Spec} {A : ℕ[X]}
set_option maxHeartbeats 1500000 in
theorem Good.mul_ok (hc : Good c A)
    (hf : Small c.n (2*c.p) f) (hg : Small c.n (2*c.p) g) :
    ∃ r q : ℕ[X], Small c.n (2*c.p) r ∧
      times c (f.eval (radix c.d)) (g.eval (radix c.d)) = r.eval (radix c.d) ∧
      red c.p r = red c.p f * red c.p g + red c.p q * red c.p A := by
  let b := radix c.d
  let P := f*g
  let Q := top c.n P
  let L := low c.n P
  let T := L + Q*X + Q
  have hn := hc.hn
  have hP : Small (c.n+c.n-1) (pbound c.n c.p) P := hf.mul hg
  have hQ : Small (c.n-1) (pbound c.n c.p) Q :=
    (hP.top' c.n).mono (by omega) le_rfl
  have hT : Small c.n (tbound c.n c.p) T :=
    (((hP.low' c.n).add hQ.mulX).add hQ).mono (by omega) le_rfl
  have hb : pbound c.n c.p < b := by
    have hb' : tbound c.n c.p < b := hc.room.trans_le (half_le _)
    unfold tbound at hb'
    omega
  have e : times c (f.eval b) (g.eval b) = tidy c.d c.n c.p (T.eval b) := by
    change tidy c.d c.n c.p (f.eval b*g.eval b % b^c.n +
      (f.eval b*g.eval b / b^c.n)*b + f.eval b*g.eval b / b^c.n) = _
    rw [← eval_mul, (hP.pack_split hb c.n).1, (hP.pack_split hb c.n).2]
    simp only [T,L,Q,P,eval_add,eval_mul,eval_X]
  obtain ⟨r,hr,he,hm⟩ := tidy_ok hc.hp.pos hc.room hT
  refine ⟨r,Q,hr,e.trans he,?_⟩
  have hs : red c.p L + red c.p Q * X^c.n = red c.p f * red c.p g := by
    simpa only [red,L,Q,P,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X] using
      congrArg (red c.p) (split_poly c.n P)
  rw [hm,hc.tri,← hs]
  simp only [red,T,Polynomial.map_add,Polynomial.map_mul,map_X]
  ring
end OddTrinomial


open Polynomial
namespace OddTrinomial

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
variable {c : Spec} {A : ℕ[X]}
variable {φ : (ZMod c.p)[X] →+* K}

def Rep {c : Spec} (φ : (ZMod c.p)[X] →+* K) (z : ℕ) (v : K) : Prop :=
  ∃ f : ℕ[X], Small c.n (2*c.p) f ∧ z = f.eval (radix c.d) ∧ φ (red c.p f) = v

variable {x y a : ℕ} {u v w : K}

theorem rep_mul (hc : Good c A) (hφ : φ (red c.p A) = 0)
    (hx : Rep (c := c) φ x u) (hy : Rep (c := c) φ y v) :
    Rep (c := c) φ (times c x y) (u*v) := by
  obtain ⟨f,hf,rfl,hu⟩ := hx
  obtain ⟨g,hg,rfl,hv⟩ := hy
  obtain ⟨r,q,hr,he,hm⟩ := hc.mul_ok hf hg
  exact ⟨r,hr,he,by rw [hm,map_add,map_mul,map_mul,hφ,hu,hv,mul_zero,add_zero]⟩

theorem rep_pow (hc : Good c A) (hφ : φ (red c.p A) = 0)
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

theorem repX (hc : Good c A) :
    Rep (c := c) φ (radix c.d) (φ X) := by
  refine ⟨X,⟨?_,?_⟩,by simp,by simp [red]⟩
  · intro i hi
    have := hc.hn
    rw [coeff_X, if_neg (by omega)]
  · intro i
    have := hc.hp.pos
    rw [coeff_X]
    split <;> omega

theorem rep_one (hc : Good c A) : Rep (c := c) φ 1 1 := by
  refine ⟨1,⟨?_,?_⟩,by simp,by simp [red]⟩
  · intro i hi
    have := hc.hn
    rw [coeff_one, if_neg (by omega)]
  · intro i
    have := hc.hp.pos
    rw [coeff_one]
    split <;> omega

set_option maxHeartbeats 1500000 in
theorem rep_subX (hc : Good c A) (hr : 2*c.p + c.p < half c.d)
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

theorem sweep_ok (hc : Good c A) (hφ : φ (red c.p A) = 0)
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

end OddTrinomial

open Polynomial
namespace OddTrinomial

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

def oneTest (c : Spec) (z : ℕ) : Bool :=
  allNat (fun i => dig (radix c.d) z i % c.p == (if i=0 then 1 else 0)) c.n

variable {c : Spec} {A f : ℕ[X]}

set_option maxHeartbeats 1500000 in
theorem oneTest_ok (hc : Good c A) {z : ℕ} (hf : Small c.n (2*c.p) f)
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

theorem forbid (hc : Good c A) (hr : 2*c.p+c.p < half c.d)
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

end OddTrinomial

open Polynomial
namespace OddTrinomial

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

variable {c : Spec} {A : ℕ[X]}
set_option maxHeartbeats 1500000 in
theorem prove_irreducible (hc : Good c A) (hr : 2*c.p+c.p < half c.d)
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
  2*c.p < radix c.d ∧ 2*c.p+c.p < half c.d ∧ endTest c w = true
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

end OddTrinomial

namespace OddTrinomial
open Polynomial

noncomputable def minusPoly (n p : ℕ) : ℕ[X] :=
  C (p-1) * X^n + X + 1

theorem minus_red (n p : ℕ) (hp : 1<p) :
    red p (minusPoly n p) = -(X ^ n - X - 1 : (ZMod p)[X]) := by
  simp [minusPoly,red,Nat.cast_sub hp.le]
  ring

def trinom (n p d : ℕ) : Spec := ⟨n,p,d⟩

def testTri (n p d w : ℕ) : Prop :=
  verify (trinom n p d) w ∧ 2 * p < n * (n + 3)

instance (n p d w : ℕ) : Decidable (testTri n p d w) := by
  unfold testTri
  infer_instance

def PrimeWitness (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ 2 * p < n * (n + 3) ∧
    Irreducible (X ^ n - X - 1 : (ZMod p)[X])

theorem testTri_ok (n p d w : ℕ) (hv : testTri n p d w) : PrimeWitness n := by
  obtain ⟨⟨hn,hp,ht,hr,hh,hu,he⟩,hl⟩ := hv
  have hp' : p.Prime := hp
  have h₁ : 1 < n := hn
  have : Fact p.Prime := ⟨hp'⟩
  have hc : Good (trinom n p d) (minusPoly n p) :=
    ⟨hn,hp,hr,hh,minus_red n p hp'.one_lt⟩
  refine ⟨p,hp',hl,prove_irreducible hc hu ht he _ hc.tri ?_⟩
  have hd : (X^n-X : (ZMod p)[X]).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using h₁),natDegree_X_pow]
  change (X^n-X-1 : (ZMod p)[X]).natDegree = n
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [hd]; omega)]
  exact hd


private def SpanOK (l h : ℕ) : Prop := ∀ j : ℕ, l ≤ j → j ≤ h → PrimeWitness (2*j+1)

private theorem singleOK (l : ℕ) (h : PrimeWitness (2*l+1)) : SpanOK l l := by
  intro j h1 h2
  exact (le_antisymm h1 h2) ▸ h

private theorem joinOK {l m h : ℕ} (h1 : SpanOK l m) (h2 : SpanOK (m+1) h) : SpanOK l h := by
  intro j hl hh
  by_cases hjm : j ≤ m
  · exact h1 _ hl hjm
  · exact h2 _ (by omega) hh



set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block0 : SpanOK 154 159 :=
  (@joinOK 154 156 159
    (@joinOK 154 155 156
    (@joinOK 154 154 155
    (singleOK 154 (testTri_ok 309 1031 33 0x77369533c0d9e41b849ef4abc46ba4dbc72cd959ba554cca0fb6b66f88b0ab996ae62c025b59e92d1361cb51015546050a8df5557dbd52f7d51f930396ebf068932a809d8f2447dfddc0f0694c1f2f15e0b1996a3c7daf7bb556a102678472c06aa7c34a21cbabd8aca31cf44f10619f07a2c494e5c8f26307aa9b02b686fe44a80b8bdd492dcc42015468598788ad6c1d8ee49a60ddef541a60d8c68fc6517cd6aadd44d95462428e4ccc8c05b8ffb2f267a7538d9e6e52f59dc11c0037393fa88fe3bd9e7c6e0531660ed81f2654cc931a903eaf1c61dea17863b7187f95051a959dfc1c6b30a5edaa9c952323349445b5ea986ce88a744455197f4838fbc26f70c06cffe1538fc816a546df4431b330f314e2ef2eddd1298bcb7a92035a7d85225f951ed2022b558981ef7bb1723b5481479808ae1c68239386b9a8d8f70cb05370ecebd6949516e49f7aac882b8558c9e05685ceb8e2ac693a1c205bec7e359601dbf449e3536f5aa72fe5c675d34caf2704ce4f05c7fb6b5054f717962d15dda (by decide +kernel)))
    (singleOK 155 (testTri_ok 311 311 30 0x1 (by decide +kernel))))
    (singleOK 156 (testTri_ok 313 313 30 0x19 (by decide +kernel))))
    (@joinOK 157 158 159
    (@joinOK 157 157 158
    (singleOK 157 (testTri_ok 315 1723 35 0x2c335b1ebd1466e9f5da5aae38429e2fc9758d5cb8f0a5055b07d65663a6e506f839d8d419718eb04466d7ea4f4c5774c1a165113b37780a5e231b8976601cf966e9e96dedfa9e044be694477831d8a7da40ee70ef8bf73d77b5b9ed4dfaa0d33bd045ece149056234fd0c02d6a63eb2a7cbeda0faee41209b38cedcbb2f10d7d276ae5d0f3d75a47b661097191036ad98cd0bfcba9dc7d6f2a71198d4fb856d8a99d7438c2256830b3d2a9fb51e30f3b74925ca22a1adb20f0a8906c1f3feb989f80add8796cef0e283b9b3630d457f6de0b7c7682a7d0843526f20b9c87559b5b7d343300fc1a0b131612da1a5ba86ec589b9b7d8be1da7fc85d1b0f4a7a31330d1f26b6579dd4773671c208c9af5d14b9fdaef78a634d02e7fd1a5f30bd91f65d12fb1085efcc25ad72bd6e05fad8feab18419eead2e8e8c2f96bbcb53f0d542f919c818b944e0865200cc5b590f0a86ad7cd004eed7c5a5c8ea8b45ac67dac01ea2723606008538e99f6041d1adc1c4a6ebcfede823aa76659495d9b1677e826e5a6c29c4ccc70b74032cd40eeca334796dc533cffdcea5d760caaaa055c3d65d7c07cdc02e (by decide +kernel)))
    (singleOK 158 (testTri_ok 317 317 30 0xcb (by decide +kernel))))
    (singleOK 159 (testTri_ok 319 461 31 0x10a4e41aa36601ca9dcb74ad4890b72917be5aa8edf200d12efe3281d217872fce08e2e7891f19c5e0b9a01dc7e0564804e412bd3d7feab34620d21de3e9ed9f912b51d0c133bf356dd62d10dbafc8d32419d81b5d69a7f4805177bb712d5f0c5406d57adb33fef4f732e7dbf31bbb1e683dd5fc3e94b6af8f9147980fba2f99f16387681c2c9178851003615befe8dd661e805e3f0ac41dbaf12c6d420d4edf6672b5bd5a22e702306314e4ae8570a7a90720f5b6c3de57d21fd11cee5854fdd14571157b5783a714b6ed3b7d20921491f6673a01318d8adc40a8a12ddf2cd5affe3c3d9834b14b80ae91777e793fceb5fb8aeba66895ae55d7fa3169cc46e28d4c84423c124e2084b54e4b2cba113504cf4c85832df80b96bd2e0df165f21dc459d6ab90cf252188ddd4e0f440b45f44c2e620945af42aa0f9343eb605119e73f12561695d7c615de264f089eafaba93d5bbec893b53e835bef7b171804667de (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block1 : SpanOK 160 165 :=
  (@joinOK 160 162 165
    (@joinOK 160 161 162
    (@joinOK 160 160 161
    (singleOK 160 (testTri_ok 321 1307 34 0x2656f1c45d36b3bb442be60d28f606d5653ba758294ce350c11eecba438ed3928f00d432adff2ce21b88b1ffea55de9ca59671d8f060f06eb57dbd844d328b5115a9305b3b75b2269ec7a73798dc0438cdac1b28f2fa618340efb46032bf0bff600cc1ab77911dc966341f4a3d4c0a07df4501912256c6399b00a922eacd7b47fb80786b2c5e664bec6c6bdf99db6e6389716806e01007a702c8a7baad4abcbf7e2e8c2a346e58529f49765da01621c64216ce8d66b9a353abb1b48bfb56b1a5fd88b878ab140a4c2134e9742d53bac6c8492058d360f536c717c7beb44b54f822c479a0ddac551df2fd4f8d251d32b5aa5aae1ad8c71d69f4f91634a84f6be9f9cc6ef1d91c9aa92b26403d32919a41104b5f538108397c8452c9a478a3085d122b69b6d99768d275d2af9c02df3c7442ebfc40c5c22c369ebb9e40dd8ecee4881a9e7e38fca2f3c7332899fc4896779a646784b468740e46ef8b03159f2ed3e918756bf103d67c336366d69d75e8f8f306ccd30b3a21654d2c89a44b45e0471ef99b447a2c3b53773d0b969e09c2919cbdb98500013138a77deeed9302257 (by decide +kernel)))
    (singleOK 161 (testTri_ok 323 2389 36 0x1ae9587dcb5e0aa2b2b1d8e6aff2c89a462dfe9f88490ba253118750c6df2425dd9474b3b91205a7e3c10a5b77042ee43c0b0a813e876f8bb70bdeb80a32cdb9441356c185d01252019094e2cb9298cc148f19c19e34cfb945c65c02f6169d149b88c0076899c86a4858471940224f8f713583c54e0d9f8e1af87d60e0361b38ab9d32cc23ceb6a623d0eb286ed25abcf54d2dc8129f918963dc3e69b457ce1c231574a57054259dfa0b9e509d1bff85d444f1849d2cdc37a63545aabeb21b8bca257678c52eba8ee6ff44dd8fbd95a5d35f48ed8eaebd492a1d13e1208e008c72778383da84910ea058754215ddc4a3c639d3b48c65125ac7dcd140f427f651aa3135dadd10d800da29b2cff88b751459e4dad83c76ea96416f17f43eedd34fd7e7148564de06b7101f936d090b69a7417ae349fe50e0a35ec1ed791eb339f6cd4e6f0b4f0e9068e2b178ec308bedeb6693c2acfaebc772f94b0f75a4f77dec1811796f9ed5d386207577b9dea259a932e8671243c5b2305e163ca0b717e80cc67c51d95bba847d4abbe17ec19f685332d0ec7c1df644e2df2f1188ccd7c231f9013dc41a69d84c09dbd6e98d0c3e904c3a4c3a4e061e9b20e5178510ba0dece333118b2de (by decide +kernel))))
    (singleOK 162 (testTri_ok 325 4483 38 0x31b9d8ac6db9bf691846b92bd3ac605c7be2f7c2b8d862c7821f537ecd749772fdcb627d11ec59006b394fce05f2e22a5edd0ce5e58a3b541e88d223a43543c555fd2d92debb5c50d8188ddb48a126dc93d6971b1b898c52609a5f98f3f72babbee64d3de960dad8cd3e382f6387495cb3a39819b6269c09dab6a785d5f22f569c0f8f7c5264ffc8faff65903e7ad52c7f94528191b56b399f4efcd7aaa5cf8ebfbd3ec8ee11b3aa7a3a5f430cc2e44edce3e089496e1dc94e821a3956469f5455eca49e05811fac06f15f4529dba98bc84e620b44a34e1aa1eec0ee87567173f81d9bca6bfd6ed4e1b3e7916eb5a4b672d19e01f39f300c31a479c012e995cb2ff9aecf6fcbd741908e6c946f3387cee3732017f0c0fb4ecdfc9590822ed685446d09b4047f38b0ea838df11820d34336e7ba2acefb37c88b72da129414a2b00d3402f0ebaa492fd971267b9931565e241eb3b6e822b80c5575fb1497e4fb4bc075d1f1e98ebb96bdab470bf1d547db127b4bfa17bcd3a604497938ba5905ec6376eddbcb919617cca9ed50754db4f72648ea270ba4b1a19a67929afb20073b0744fc90f23c584d63b5c2e752b455998e88a20b44b95a98d9552fb76217283433b93f16ea9244502707794447e8a09d3f9ac0a230c299e9b0af760a2bd17140669c5cfaec31d9e5c4d3411c5b (by decide +kernel))))
    (@joinOK 163 164 165
    (@joinOK 163 163 164
    (singleOK 163 (testTri_ok 327 2039 35 0x2d30394059667f56d47463193e747cd28fa3607f472e2b96c148b04272c086cbb321ab4e3d3a19e33000d6eb91a0916fbaa462579980f216118cdd899efe741f332927c22b8ce3b903f9d78707907f8da251e6e25f3f39e49e23b150d81a0c14d22c94b5e28ae85b7b0ac683f811cd8f0495bacbbf561c329dc162fecd3915d218ac0a28ed3eab585ddaf84b40345a4e2c281c2e026a997e1b5a38b7c71e12161e72c6acf2de22cee5286b4b736749cdf6a15da5c061b4c2e57c363398b0939c77adc2c60a377a5ab5cfe3a1f988caa443cc7ef1a5d07cccdbed5bdb7ca2ba8e5d4644b7376c371be284b7359aeca76d4eb7687805f0fc48e5d2d40caf88f5cbc208accbf13f4448a64dfb99621d819d733e86d9b8fb43e38e7f6b2e37288627cb35eb3d672a65a56f3d6eff5fe74d81fc52fc44865b8a56c84f5503a085836e1e3f4003d222cdac6cd9b4564f6dd893d92d6cbca865d00427599cba5155b55d432db5d12e05d835837bf6bde27f024941557aed2d82172639e937abbe2ef71054404dc8798ca6a7d49ee7fa3519428ca3b4a0d1dce9947e855d7fe7dd6dd99ca6308814058e2ab8742d66a20f3d59b4654a29d4491e1271db8199d79e06518aec1 (by decide +kernel)))
    (singleOK 164 (testTri_ok 329 239 29 0x93714e0e49530e08d6fd19d0305b2a34b12401357b567230e9b6082981ab04e39188faa2535de139e683a6f63ca10295ddbe1e8394dc845a8ecd5e38a8cc4d945467c20376e8b6eb192a5cc75a396044c659e5aee770113c69366a26269055c69b996abd15d414626969ed4b2ff4bf20b3315f88f7450ee1340d506e4be81ea483706bfc9f4edac9f4ff20777fb38f3436f8731e924142e52a65d78feb5791bafec2935861164f4b035fd9d2d67b875c00d69c24e14c017012481ebc90424d4352cbdf308f6b80cafc096d398dd82db269b39f51cdbf6ae9fbc270ca4e9efc75c32b6dac36b2919ecfba1f517f1b36078e2968eb5a4545998c2a95dc8513e04c88882ef52052e77d4083744f93870df903672938f95db2c861e1bfea2c553a38783b1f4c3e1b8bf807750ecfe391d44861e6975174def5bcc3fdbd44724c3b294b4eb89757 (by decide +kernel))))
    (singleOK 165 (testTri_ok 331 331 30 0x1 (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block2 : SpanOK 166 171 :=
  (@joinOK 166 168 171
    (@joinOK 166 167 168
    (@joinOK 166 166 167
    (singleOK 166 (testTri_ok 333 5659 38 0x926a073f4507d42d5bed60cef716283af9a055b692d3c81025cf438af1d57c9b17909f45f1f52cdd0de2cd7199579102c8f8e7ccf7c41d757dea1079bfeff8b0682f9b4ef8bbf61f02e00632948da73303ea9310884de531fdccb34fcc9d05223bc18c995d11758476ac48f786fcb69c35263df6f5f53990f06c2ee0b471ebfae6ce95bba56a58938c95a1cc793c58166ec407d1589aab9dc2df16fb96ee0143c36a163afcfbd0b59193b4a7930d13ccb8d3c5a17339b1d850cc8f758ba7f3fb5505c37db0895714fd91ea9a21a28f81eca432b3acd40b076a45b4d9dd157d0ad7519b7709d43d2b2b04bd5c3e8030288c7c31ab73231246f21ddc110d2ca60d365a9970c7c06c0169ec5245a3475189615d79b1148ab467bc9ff6eddc5f768978d683e850068fef23cae3b0b2409aaf72d6961c1892893ba457abb248ba20b2f6f31e2211c9ab2ddf7d409662dbaf43efd8c84cd027e7ce5344a5d6f79f0c85c4795e771cf6cccd23fed2dc85a50054dc28220cf213013fc8a30eaf73be27cd83278478e85395e5863548e917a0f25d98d34ab2084cd3e1660ccb7e827799621116994eb8b6afd6c0654139cf38f3d77a8f4fb6676e22811cc51f375e972a1dbf6dd9c5dd04d33a458e9e89d817e4ed261caee94b5d7f5c40e1f1187a5af7848ea4ce6bc7ea6daf466abc27895389cdfb10debc98c653d5a985654f290f7267549358637a0f52 (by decide +kernel)))
    (singleOK 167 (testTri_ok 335 1229 34 0x73f2df4723b92a72878a24c6fc98082d79e228c41ca4942c652eeaa5de2162499acbac14675cb101daca56aa7ea67d3eb598a03bf0f89b5a163fc2e3bb616b7175f7823659a2cec9ad9140fddbcba3dbe6af686a6439fcf6854d347e13e99d0bf5df7d7c3e2f190acde75b13b6929bd6042019e467b25f6e97b826343a5349b8203acc5f22f7fcc8dc8f9ca9da9c2ee6360bfee9b5ab1db465023cb18288b6c652a8594f02435af9eb8d69d8a8799012168d564e818ea12f4e7dae04375dba66d2480f81624515562e405a41bd72df1708e0f8506fabb0d2764cf8fc149aca5d4531f90fd86dd56caee8027caefbebe5599ab2f504baef55cf69d09386fd3361f5c0fe8666808a9296572d589837599da81bdba5863e334a2c9fe0a084704450f552bdd1b26b75fbad36e2e6e330ef826c8d59216718445e318e44f7fd9e335acc11db094df39748de2dcb2e73e0ced48b4875798f2e8d9d8ae1b97b98fddb7f7dc4618a0c81c28ec194cd353462f4a1d7516f4a5a5f2cf9a7d775bb07c0165c4725c750abfd53539b41ac07c27bed590c015b50d2cbed758cf83b125557992022eddce09d949eff4d3c1788f53 (by decide +kernel))))
    (singleOK 168 (testTri_ok 337 337 30 0x94 (by decide +kernel))))
    (@joinOK 169 170 171
    (@joinOK 169 169 170
    (singleOK 169 (testTri_ok 339 13 21 0x210e4e938e4b1ba059f0b5dda53a3e78b5428332cb0c2313e2ef77827a0653e1a94532f80981f9a0825fc23ae74c7afa8dc84bd6e3aa8c6a839c7a3258e0a98b9cd399fa1e3c45ec0e96af5306e63dd2951948b05ba4233c7b3a79fc8dc5485a08a43f524fbd34c37d265996b459de7326e68a8e8cba794329f0e06e74ebc737f8c8e64fda6256c49ebbb7b325f093219d02776cc308057652577bc916 (by decide +kernel)))
    (singleOK 170 (testTri_ok 341 5 18 0x3d07214d0e9f4da497a2c4065155697cf98667cf9543167cb7a25a2c328b0f9c2dd6498e97143b463ee6a828d68c28ed83f694e3697f6e315966381f74ac5153839b92a703c63a7c96c83c23e43af149ba5c7fb917f9dbe70113901ef92a5f03129b68 (by decide +kernel))))
    (singleOK 171 (testTri_ok 343 4871 38 0x2da22b2df653b5742c3120362ee38320cb46e1cf45a9f89949e6a26963d6f0c03102ad026b38c718c7d8e2149104ae74600518497d58efec8eb5af7f3ff085f120338b5cf725edf5a3de00a311fa611f2596bfd024b6d87ccfa2c07bb334995a079c20628a7e41a030cc4c5bfc0bbc87c236a54c515506507bfeffa94e54963b1572bac4829a2a0e74e3fd7dbe3f0d9653c8c921a6fc413b1eeacc371c3f1b2e27fe76d79e9e1c3e85cb11ef45d0aa33471a5e1149961fc95a49adb5e30f7b433890c4a80045507b40e7427090fef7575d55d96ed96a2a11efbb46d42dd00607432c4091e0edf2e603ea247d121da6cf745aecfa6c48c1de762dda287705473a80b346393c7533aba919dbf905af9b7adbc9daa7a2e5ae068cb7be454dbe51a167a4484286cd5dd3454c432f259ee3eeda15542dbab9db082391abcb72696ef424a7e8222e9982a426597cb9bc8aeb98800051a67659330cb3a3a18829fc175b308029db2a871cc08826b2e3a776aeb2aacb477c29b89d22766daf0b70ddba63e3e438b68df5770f13ed1e7207c4723639882ed2aa20cf410ec4aa8ae1e0531b2ce99c35f204b37859489c57285d1ef9b11bb60b9aad3d6697ce186c3d8aa2e2864a7f0b03346d7c60f90913f435a38bba93451f3ee48e2af78e6303cd7ced50e9e9bfa9ffa83059cc5cfce8aabd81dcf5821e8216a4779009ed1237797065a38fa55e7280570f0240de7471177 (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block3 : SpanOK 172 177 :=
  (@joinOK 172 174 177
    (@joinOK 172 173 174
    (@joinOK 172 172 173
    (singleOK 172 (testTri_ok 345 563 32 0x103f4f4da8c62a30fb97370014ab70eaad6bef15cc4b4a367d86c08a6630b636b6767a25d85c965374390dac26e2000cc99bde26fe635e0c4f5573271ed4b374749392f88c1b877e897340ab12b5152489e234931650dc17c33596c8c081ce9a3a593d4579045fb1b35aa7d07342e3bad0d9624a5af9d6047d64aeb63fe7bdf1a20fab6412c1a6af9aedc820e0e9ddaf63bbe5e749b50a2a8f6ec57d187554b808154deff56aa1e24cffd31009a9931ce9d5f6681be6a375a5dee427bbabc966ce8669517b7e11485e4f28c2e151783d82358947da9c7266427fc61cbd9bbcec072c49a77fb7c716d82ed861b5d35bd8a6764be0798777cc9003f23fdc0ceaf4f86bada2cb48652139bddfd92cbe00774cd6477c70e2ae315c8f549317e16923641e1bb398d5d4f17f9f9b4460eff5b741038451782a38e41b75f996d20001c56a31d0a5ac52060bf1be891cab8b3f0a9322dc9e54363ce04ba37a278ec6fdf8a9c681a47f59e20e19e6755dd0ca6297721c2c89fd7aa6eae8101f8d2f8bbb385833c75d476f00412aa0e (by decide +kernel)))
    (singleOK 173 (testTri_ok 347 347 30 0x15a (by decide +kernel))))
    (singleOK 174 (testTri_ok 349 349 30 0x88 (by decide +kernel))))
    (@joinOK 175 176 177
    (@joinOK 175 175 176
    (singleOK 175 (testTri_ok 351 1619 35 0x22c90e3a53a7954e41b7a4b0d10877f93909d15d86166d2235151fe93d246d496bab7b482915dadf770f33745f324c309d2e5dd9182020dd9908095fe623f1b76a9c6bc6eaa5df138d1598d11da93397ae6fc66392f1eb608d18762fdcff487810ba3cc4bcb9ee036ca5f3ba477d446fd9e8aca757fdf61a2b96d250ad5f0cf24922d46017799fd29cedffbe0705249b5ddb57f98c072292b5873098b11f738e8e4429cf2a05c5902833299317a849c3025a7e3b616324e34f2f707eb3c0a06e9609cb77b96458e8c95e2e3aae3f1b910069e26158b0180327b54123c2fb31f30a3547e5e63e33d4b24bda0e91836e7d460b734f7e752df96e64d9b22c005cc256e8dda00e3345463aef50bdbc1739b9e45e4ce73d1c8348c6ebdf964dc9af76f29d548dad74f0c7a74b9269a1aa54d89b6b4f210d33be78d77aa069ea077c4e0686d4503a9bf6fe2088cc4af866583a66bbd6dbd8894b8f3aaf86d06b61fba644907aee286d93dd979d741e50d171e920d74908fb6b84109d3b701c9c90c7814d81e57a19f87834369856c29afd98fcb7a323adaf2f21624aadda01aa340cd3eea8349ef001ddbb5800ac50188ebfd42886891392e451c94edfd714fb09e5463dd8695d4ffc1c09cba3e79d39a742518915deaa (by decide +kernel)))
    (singleOK 176 (testTri_ok 353 353 30 0x137 (by decide +kernel))))
    (singleOK 177 (testTri_ok 355 2003 35 0xcc24e67dc8d5788c4c382d48cbe8dd5c0e5c25ab2c8b04f18da46c54cb3f3c8bc238ee9a7acb10db4c57698c0a6b65e117e1334cb296a575e5366251a5ca238d735a46d0794baf86e07abdc3fb22da2679e8e88bd20bfbeba1143c33a2755f769f7fcb436c3c56074b65c9025c95243f27faa33b9e17743ad4b0d2e0aa28f1581cdfcc4369ddaf6e4edeb0cee9832c625f60c98ac06b4a3b797b00eb8025b4d12b770b0df40d02bd894f3e19e6a88f0a01b1d4a7179a66b6ae6a5a1c39f6ca0a2c27eecfb8345d0b9e9c25d6165226338da69b8e76753c8a47590fa779e49a6ee317adfcfc065153ca66d4938030532229aa560a500f3d58029255fb128231c261de0e70075d87c2746058d7796543804095bb96de2dd085ccd5fa2c5a970b56ad4e3062d74341266794b2af43df8eed084d3ea6b2e96022c080b53f61212892843acb12c99e6ee2ac889f6724501c39079fd2f4f33007b9cdcb98cf3679751b9402c20dd67d29c077228bc991ced833c0e6fadaa6ed2582ff0c60a1babfcc096dfc9bce8aeb940f3a7e706ab262194a24304d9de694396408b989d5cc642b883849c19b3588a8e52673dada26808673a6efefff6aa2d6f7bbed566a216731ce1d7b38c30e60e642e1b72e5625b2618edbfacd581578072030be1bfc740264f2cc6bf0b3186f7 (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block4 : SpanOK 178 183 :=
  (@joinOK 178 180 183
    (@joinOK 178 179 180
    (@joinOK 178 178 179
    (singleOK 178 (testTri_ok 357 1361 34 0x8cc20e34a8b7c26fe26f09aba280c51a6ece57c0e93f19d4d91a51d415a602bdba123cdd571ee275944668b93e7fc567b1d199388d5d855a19e1e02f623c30c23e0574c0d38f2499a45fc353eca713b9aab1813dd7cc592669646a5ae5369c91b85a784c9065527e473c6f431d7f8dc03b09cfcc402cd0e8f37fe253580951b781d152c847b374c253ce19f358f56c1a887719006fbad22c04b716e1f6695d81d9a0def96fbe16f95dd9764b967ba4d6485192b43337dd46720c351501fa918517509146a1b38d830dc2b3174d048630c1ed4d10cdf7ab60793e9c70f61e89f9701ab9eb111166fc48bb7d9b898cb8dd2aeda7390de260cc6b123b43b6a5d91156657a302cd4f8a1270672c826135d3a89f56899c0d2c6f3616bac5ebc3102c7ffd7cce1aa6097a5d6b9d95ead70b1251ae0c9e562c127c7d4250dd6db4fc85cbf9af891423b1d3185cf08224178087e11583ca0bd03ab7686e3af2dfcf98fa53411626dad28a63abb3135900c28a60a2a97500c6b30169c6b768ed17a1c6b86ba7a29f7ea4114355049539cd4540fdc21c95a94ace83fdf77722a69b754bbc45c4a209bef23ae56d77f37872ee8f391937a38a675950c869772d3fb12652661d1ee825c7b5cded8a83318f37a86ee3f5 (by decide +kernel)))
    (singleOK 179 (testTri_ok 359 113 27 0x12028d7e7bcf3b524686b44d36b2f12dfde100394ec485f0fca7f32412366e28a9195f580df11126884f8e8618f6acfc7def834913cb10c590009a9f85298d455bc05f14bf19be5804c2b9698b32e4bb80e6f0fd69029513378d6921bb738383db309d877effa392e949b1d9989e864c3d2bcfe4ea6b700947be8fa68d323530b7e0c942b9aa5093919c281d23281ad133d1cf03ccd2acd401c82f37fa33e90cc91eeb6769e69e4e7e2eb2c20659c447ce635d98cbdc2682618971a736e462622beaea9b3724a29dab359d64b7245ed3d03cf59978b785a9ee1e128601a3f79dd0e5fc4dec225d9047ad4391bb03f65366d3e2c2ff30bb5bfcb2fd205fe11fbf770a0e0320a66fca524673ee31c1b83f080e720c2b8c030ce2b75815662203b135f3b75533116a3edae4b2e13b5f2eb2359ab (by decide +kernel))))
    (singleOK 180 (testTri_ok 361 37 24 0x28e12c6b6610ee9c998956e699639fc534338d8b69b6da565aaeb9bc095257911f403163e4e3a3b0bed918b33d19ef65db1676b7a1980fc8b9bddd43c06fa41aab838bbed3e5c81cdec9e48703042ed7b4abc3077ab2e9c8a2aa101af3f4667dfad496d679436da5dd5eb7067c86174433040f3d5173871050cbabd08c03a1505d7bf90208ac692b2b475017287688228c127bb29ef4c82aaaebf53a48642e9068a58063780d60b5a087b6985c34f276222f6ea97402c772e6e62a6ba8211f28ceb740d7673025c67c0a6611bb691f7de8261385f3889cdb70f9ac836f1f00cf7b0c79ed2a9b4bb4dbe146 (by decide +kernel))))
    (@joinOK 181 182 183
    (@joinOK 181 181 182
    (singleOK 181 (testTri_ok 363 523 32 0x36b2faf4d334a04df6a175455df0ce6f988be184498f0365ca24fc946fc15eb81c7c56a5c47fc9cf1a69ce6052147c7e2858ad1dec39dbde1af5a196c7ce920cd413d74cd56706d2e597cea580060c6378f2de285507052e0bfaf95cf593afcbe8934ddafd4477c8c73ce959f85bd448569e591f59df2be3855617a9716ab964b0dfd0325a58e22642cd40133e0f4e224bfbd311729fcfd17b916ceba3083433b22cce311d95fb9995d473189524aa145768788d8654ed49de4c27d62a0c9a25ca31df8f4d2ef64f2f9fc9ff9940f3252b14f24914ddda3e455d752f8c5799be02aa7cca8e4be93f7c90043f6fb0b1c20397a5a29c3bb41fe3a1d0e5508182065f488eef98b6672d939ddd2c37fd814179fcf798d28a273fe495c04197578dd015e517111f4c63f1c24311934238ec8002a5f85680965ed77392dc8f261f28676cd646a8998f5e1f8395ad1711c237fbeab76995a69934eff8cc37b49287c01a0779552b43892556d817fd0e542ce7646593eb8bc4e92503ea51ab495e6d7f7dec90ec0326df2a4a1faffde4abb5d7b500e1c7265d6e2156f5b6 (by decide +kernel)))
    (singleOK 182 (testTri_ok 365 5 18 0x33143b9020e71013db5ce57c0de1897079182f58ffbe0de6071ac01cd707fe29550d6660c146aee6b1e0f2b788287df0ab226a87ef4174e421f57e745c3a52099e4274830f46366c9606fc4362e77b340038cae842a6219792b4982e56149bb7d3ded57ea00e6243c8c8 (by decide +kernel))))
    (singleOK 183 (testTri_ok 367 367 31 0x16e (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block5 : SpanOK 184 189 :=
  (@joinOK 184 186 189
    (@joinOK 184 185 186
    (@joinOK 184 184 185
    (singleOK 184 (testTri_ok 369 2357 36 0x18b40348fc4958c32756b34438af0a0af38aafded0faae219919b68fca2720842ab5d843c4a0422222e2e4bffd998a702a922c15abe07d87f2f9bfdf017766fd7d6c6e9526d01d7f7ff7143b58d13be013c33b71da40afd23174b6a93fd0bd829fd6bd2cae502118bbe66ac7a38515af4354234f09d5910ca050888de9549df92fefc64d711ce994a888842cf03826d1e84132de8e2821425ff3a52fb1b11e60e859089dc9228c4a51167e930a6ac3770db7e2984c6edd9ebeec1facfa05c1fcd3c2322f519cb1f2a9cb4b616bb5753567623fa793131593ea8115b935064bcaa9460c6404240f8188877e10dd38d95b01282a8107885cba4c532d7d4e559844949e4f575f55bf77a4cb8695a42bf93e3ba6a9c65b6bb363ed4cd68b21c77c0df5a2ace2cb39d559d06092e0475c5ef5d540c21d539d89dc3c461697b0d8a12374d9fe856102de03bce28c4674c4787090e7066744c4c878cfebae52ca5512a437c1302fb1d97c501b6ecc5c72eeabfcd5eb37bbd4d096ae1b7623d545348e82ee327d4736f418021979fdc21a27ad36e3fb6fc8e5a4710b51a6fe11af88e887c950027c9604e71e529f89bc74e2220b75dddecf91242ef9214056b852f74324a9162e81602c7d96b312abb65825a7ad48558b86efea27ebff8ec593ee718ea4726436fa6b00ec64cc3194a326750bfbc83a21257a71125f5d046404411b2218edec59fec0 (by decide +kernel)))
    (singleOK 185 (testTri_ok 371 1483 35 0xa61902c06d0846e60de3aba93f663305bf2294fd4bbf8eed6275dbb215d9ead878be87e292e8bfbb391920a5e885c57375eb58950e3199427d021f803f76d46bb3fe91fd51f55798b6413de739c72ba70a4f61345fcac41fdec42212825297858f638558ff4477b46f63de9bd91aa6c4d8a359dc04a4faf640e0b5e50c1ce0c300030532d9f7fe771b46532b89d41cb37b3f62ddbc59bfb6e3c26be26fd388a0ca648b58c5deae82e6ecb5d100a6aa8bc529f9db1a2f259033d424ce87c0796f759e3c139af712d683314bd49ca0ed7e52092c6b681cf20fc38346d227dd7275b8a003af632bc4ea6a7f58da4c863571b1b732cc527fca2d464ed635430ed2dd840dd118fd936405cf7b658fd90ee30ba6b5dfa23e01e04a1a0721252cf2e7204b8868aea5c6f72768e1217e5917536f11ee139915c32ff8af791fa77532b40f679d958fa4b2a1062fbb8a6d8cfcbef0a22c2fb2bbf35534696a316fa2b567b579cec5abe0b62f0f79a05dae42e8020c17fb142803f8cfc4deee0dac2c8abf44d9388c36c07adc77c5a10fd97b32b6145a2e52f9c7c935f3c1ee2d6d153fafdff0c917df9f57bca5ccb357cbaa90d2ecb008d16a86b4b972a9129411158aa7f27b7e456b5039eecd0968e7b2e5dcfbd8cc40c20f2b1877503ad91425c7ad74cecc5f3ecdb46fa004c (by decide +kernel))))
    (singleOK 186 (testTri_ok 373 193 29 0xcac0722d92ad2490ad772d8f2b6f405f78ec809be1e52e56aa1fe7b8307b1ff9637f0583923652bd06dfa91559aafb5efc0baed0322f6e6debff1481f156c8afc72408598c655f1351bf16641b56e584dba018118c02cae722379c13e30a4877eca6a865993ef5529298f847a34b05855f800936bf7e69a2db8527b7a972357a8c067b91534377c2effd921a7c06a10a19806d1ea3012d0b40de15e9605922239e7162a13629282a20a253467401527cfc3426ae1c6f42d8a85c1346d18c7f8119bd7b385935044179e931a18b1c1815fff5f12aee0cd342c4e157cf65e52565ea9b9f457264406458ef807fc66fa2319905563bf0c8c3f48fcdb336c68e05d20d654b8bb9132e65a065dc0a4caf00285a22a4e8ce4ba0e3b008fb8e53c5b7ec15017258d22f06a7e30cb0c112bdfe28b6b451c462981654d8947b7a373619119d98539d4a1bb3fdb2b957b17fb4571e3017d38e0ff97f8a87667de38c9433b2ca4 (by decide +kernel))))
    (@joinOK 187 188 189
    (@joinOK 187 187 188
    (singleOK 187 (testTri_ok 375 10141 40 0x3b97037df2966eb9a286003305ed956a342a2c292377211f8e769c961a9b7ba1f00f8e54fe9f790133a163680df078d387ebc134678f4f353dd4d167b58fa06e9c23e54ac26c41b56e35d2de2ed7bf052fa3245cd849362b05f28c443d16105d420e86c6a627ae4e20c1514109175b25039effc206b802c5b736822c7077c124b96d430a4a195f17ad115b435fbdeee5f493f8365e7808913dcb24a910f09ac6c0880212b09bea60f095dd2eb941d4150f58f943d3303bc3e6fbabe5baadee74af9c163cda2e0cce3080608c30d319d60377ac96debb1ad08b48cf0afe00b6b524cc8d08a54e35c6e76d031ebb0a2c6f053c3c2382ae0c21ad812cab0415feeb8f54313a9548aebbfc310b44eb0373833ee595f2920e3356cd9436d0d44a0288605d7b4e2fcec91cbd123a8597222c43c44031644c71371a618ab3f4ce3cdf888b2237ce9d4c483b16c3d36ab6087e7768c00defdff54a1ae6b301a03893485aff7434aece285d14c82980129730f861adee4200c719c7fe98d3d211e16e66764af9fd22431a31a57807aea4707db06b045983eb8480b9155f91f4270918ffde5cefe09e8afbfcdf5e4bc63e5552af00bde9895d08b83fee3ffc66970a1d1c89392b5268ea385e1e1da6610ac41aa9905b4f68922ac891dc743a24d6395a40ce6df8e936d7dfea6ebe34eb8c0ca342ee1bb4716ba18e0fc997147ebdf10acf7922a91e3e837d7f309c884918449bef441a5b1079860b40f8afa2fa207ff037b45fc7f8db3ca3686798b7a9abfdca0d546f1b676ddb472548f186a749db5262fb2c0ccd029781b29d5860ebecd672865ccf8f135d3b1d66e60382a900b4d2ce99d159b31a25bc0c965bfad42bfc928225 (by decide +kernel)))
    (singleOK 188 (testTri_ok 377 2791 37 0x885fc1b3a20434368d78e73bd198a8f33187fcaf7a05591a3380aa01afd2a0c1640c79635c00aa581bea38b354b2a3fc564f6a4047d168cba89aa4f31d0395938226c7b7cce71e5a2caec8048cdb4bd7875435660754d89c79d929cd3ef57408f6c91695a22503ef37e45fd318bab5ae18ab96a77404e2608be0d5b704c3aeff99e81b87afc94076e0798333e3bea3ab460be76a57c56dda7a91200aeccf49245462f6a37035894c246bb63f9f9296b7c990cae655729f207276cddbd65564681f51b5beb41ba6ad1580060172d0834376fe4cf1304299c6cdf7e15956027d57b6d055f830be82df9ed16b113cf9ded91ab43a06dc70a830225dc5220c610585457ef5e0121080bffb2ec0338e143d7f4c3f162ef5cad3a683b8904337f7f37079e297aa1081f99e346e718f7dcf514c7ba75a7e81ae1a3d8fe7ea05f0ad61c3afdbcca9c360987d3f8d5a94dbe0d601889052e55a5022813eb5f45037d32a996efb2bac5ee361afa01aed7886de605f653f48d8d8d38cf279925fcd5850564bfb65db0b2a6f3cb8831125d08d9a13b9f5edebfc3965fd5e6266f69fae78f3cafd694bd12d780282e08a88ad614fe621e1814bf0605e7fbb5727e7fb6a5409503e9500996c380c9512dc63ef971b0e71a6428dcf159429a1ecbabea9dc5e5988b6ec673af4629f8d21174b7da3f1ea87c86fee8d183c812e7b0284caf9c59a8d5484fc4103156d5cdfcf557adfff1515f62a181540855f9ed9339b5 (by decide +kernel))))
    (singleOK 189 (testTri_ok 379 107 27 0x5779605cfe6abd18dd54c92d50d55423d8ff49c210d43996ae626cb90bfb4998f6e8d15ab2d2bcded4ae1d3cc91043bfa820c6c98fa4cc907a68c75f3ff082aae8191ebd3d2e2481521a2e7dd9d63b3e483e8a7bb1f622292438062d244005ca15703f95af82c3c986fce65046e395c5473930bae1f2576f08448a578e00345582a0345c6ea826b2879c62f3e088926b11578274351af644b6f0c6b2359f28392c25567f541776a66cbaa7cda3e1a88f7781a62e101e8cd3d0c2a6fdf3e28259001ab531a11575af4cdfd4dec4426308774858ca706aace27b857d1611b38e8c605824b145844b3ba5d3c415387d1386340478597ba703c6d7fb751ce672f1338bdecd41e607f971e31c6859e3206bf2ed59abb8744dd32714fb0c5fa56c7e12e14a416fb9bed40751bae090beaf0dcf58d73c3acbb241bad502a0157e9fc29 (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block6 : SpanOK 190 195 :=
  (@joinOK 190 192 195
    (@joinOK 190 191 192
    (@joinOK 190 190 191
    (singleOK 190 (testTri_ok 381 3259 37 0x1eeec0354c0482d56c2150f84a51890eb9a348ad29f4b40930be9d7e2556ff76e95214249c3b540f6fb69a65cdc31d3517b013bb22bed72d268806da8a66d9bfbd61f7b55aba446e10eea22053c95133b87170ef053d94f4501387e0ba451898c4fae584b04f293a6223ca1c9ed55a303948632d8152a3550d8cbc9ac7f44c79b2a6d5268660880f904c22497ef581d2a12470f112e795220ff9a60a52c9b1f0553532a530276308d85728d1a675c744b5e41627b1283c4ed38fce7582a43911990166ed9eb105434b8707bb3382476c978a045cffcc1c688b927d0d9097dc0b44ce5e1266c7c9f69097498a13f7abc67f4eb1971cf7506ce83cf32514f248164e3b50f248bb1a0b999441bed38cff6aa74162af7aed970d3a810ddbafd832f0f27b19f24e97072b17ed0acc66cd644b230088e4267930468655a8bccd03be28868851cc46790a3a0327abd0ca5b7964f23177e96572d68943ef3ce0c3e9e1ccf89189ccb2fef9ef638784e3a52a7c54e4c283726eb801b676e7a6907ac787554d9d9320d418a399a98dc538e919028b86179042a22438ec49a7d769c2adf1f22c21e4ddaf2e6ce29f0643645e1cb8401ec609f39299c063d9d073891c661858906304fdce0b70d181f98bf371f734955edcb3c368ed8738c177c2bf6c2a259514b28ebcf0ac44931e88110b678972fbd0304d9264a2d3bfffcff5b240d12907e1c4bc496d36f423d348ae57068d7904f1df500e6db6b7347d5b875f55900af89bfcbc4900c014d68f777751 (by decide +kernel)))
    (singleOK 191 (testTri_ok 383 383 31 0x17e (by decide +kernel))))
    (singleOK 192 (testTri_ok 385 269 30 0xb586c035975a398586a61b32a976afd8dfe5599f9529d6fdb735458c3c5fd7ef4cf98af283a6bea0d217255547a1fde12f8c76ee173d67768fbd2eceb1211377ef4e99737c399e6cd624cab983e21773690d2a8a954637b52f0ada3c054d473c9f77c7f28746c6afc0ee0ad09eabfb62d97622fecbe06f27bddc87025aa31cda777042bb3ecd3f2f71aaec40aa687245cb5636f84b10f5a77299e5f82a0dde2da90c3346f6dc552ee2c05522007a2ecae375dfe359b2c460fc0ff039eccc021c831edb33da83c11ac91d6562264efb66701e2157b47dc257c593c8ba591cfdb7d63fb9fad207d974e9e95ca176bb1dadab24a3f3fccf00ead93380c22ffaeaa1a73e08a8e1523ce5a22ee4e42be222fa3973a7afafecdf978d8119a22ac01ce504045655b88b58ca762618f207c944cdbb02256f4640764495a04712912e043f6e7b5037f02250ddf229c74bc1815b3ef4ffc95de0bbec3d6c61ddd83cb73df102cbece275299cd8e59c956a79e085627081cbd71bd1ba8ecb426a774e867df39f494ef70 (by decide +kernel))))
    (@joinOK 193 194 195
    (@joinOK 193 193 194
    (singleOK 193 (testTri_ok 387 1319 34 0x8964bed9673dc76528106efd8aabca469fcd1c269ae1ef87820d434278f5d3afc88807e72eacc7bf289e56c0be6e9691217d4eef0abd1880b2a6588532d614a776a0caefbd998927a837646fb182ce0663277e7f3416d274988a1be91168cd102f760000dd8025265bb1c2fa10eedd2dc17c08c17bc387963c16a16bddf1b586fcd9a949856de30606c469e24026c151bd0da17f8a57b153d71f5b2c3ccc9e90b51a42583104dff396e18f22edeb1b74e555ad1567f05319b788c48406a7c0461c1c9d58d4dd485e52cf7716c94082079a24bb1354e4bc6887398a4387d6eb526e78977be18a7deeb69791bb81c2d5c8878edb0ac2d4d85d9af3bf5af15f8d450098feda317500045db9f8cac0f24949bb36f7171d6f3171baa0e313268ec6bb78a02e71da91ec8f1c394a298663e9f9e5286332a4f214138bc2d1ff4578845ce510326d40e034f011bf893e3e7b097932b7967a9eebf76b6c8c16664f967690a34cae94cb43fbfa97e59361ee11718ffaab3de32ec30d475e7a4023827991ca65f2b3d1cf2e31ff48745c3c934073766a22635a1a08dc32ab8c45cf0021c456540fd9b40a9b6aa172f2d6c120a1411790306c89975df710e070fd1281e90d27af2d1d10203c59861ba744f097e363f9ce10cec091c917b0c66498ac1683c2af40cd18235c8bc1ee540760e99edd50ada000c672b32 (by decide +kernel)))
    (singleOK 194 (testTri_ok 389 367 31 0x2e03d42f296cfc5b626899574aabe8ab19513027ea7f0e50f7331fc1691d322f6af4f8162b83190c54a1b42310f788cb2060227a294a2fca9f819fa3f9ee08b8583dcb1459b1e2c1209c749cb68b266f4a25720936bbf7c612026974280f6b73b2f55ec5ca83ad82c8bb822c559e8ae0b0e995bfa43c972f6c631bf0fe835cbd0211bcb93d1b2ffcd5933733436f68d2ee212d7474f8322cb0dce8a6fc68e24ceee970eecf719881c4cc32ce3cad91cd59d4fe6831dfc9ac387c42cace68c1df55b29d87fdcdb576f2b143a9759b8895bdd8b3a321ea49fea91b4a4a487e3be528c577e5815366d77898c10bc64c5fddb443d5993e1a7777af52d73a695d15a1a610148fc1a9b1ce9229b546aa824db7656cc563588cd8c7baab78db60e9406226e760604b0a21caa127f19e5b682acc4149e6c469e9baef3fd60c4f7e7352c322b380003175a15ac8555fdbe947d762adb4e94deffcc42e751095141111502118ade1bbca6a68d859e1dcd2dfe66112871353f88fd8b925dda3a6fe65036a62914a46738dddb4a3c14ef253a63a7bc926c18b5712eb14c0708fce9f60665 (by decide +kernel))))
    (singleOK 195 (testTri_ok 391 1823 35 0x47a826052bbb08a61258dd9ae549b5dd3d31c3ecfa5e2a263ab509d420ca4caa35827ac33965712372e7eded8459d2b03262d80c438e1eb70054a88a3826d379c6759a1e9769bcb40530817212e5e4b874d2a617544d7cf1a3b4bfc8ed9bad861c49d90f60f1ab9d92e9aef72e7fe8315a939553918af10ff8ac43c1c143ab83e5c4ca84283fcb6ec0ff02a81a1443b15c72c152581a482053d50b7b1a57b68f011053f0386b866c3d9f44287da6e27682a63f97fc230f081199d7ae766b1a3335c9fbb0fa6c68bafbfd88d040c9cefd22f33b3a8cc9c514d4a5fbd0d12e0b0d4f2ef299ef406925e9b17fc363aaa825dae1080fdf2af23c39bbb53560b6e7d877d29a2c95952f48689e79e629068fc93f74a22353b1712c80850e635522fcbc52719b28ce60dddfc77d7aaae559a1ec65348d7cc59eb0c9cd245446fef4b2a9f2564d7bb09c2725cf9e58bd7d654039f31cb1530dd804e2da106d751c4a099ccb1ff7ba1cf0333d26710763c73da6550bc2fb6cc3f75de2bd5a198bfa92aa2528a10294d47630a4e8e8e1c10387fa87163c6b3f14489ba1f6f65f231045c763c9337146dfc3230b25b76740599b57e800165203361e315457dc61f851d264a71f71e7fa5bd83e86c1e6b863189321b063acf8176b72c554cb2a7506e157f53b5ca14b12dd79ea0fa8f384120c6fca5809c24da98110e7c5952010aab11ecca02722baedcf0abc52ce27d81e6c286cd6f53 (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block7 : SpanOK 196 201 :=
  (@joinOK 196 198 201
    (@joinOK 196 197 198
    (@joinOK 196 196 197
    (singleOK 196 (testTri_ok 393 137 28 0x29704b767d6fab1db83beee4c1886ad3d840aac8b23c0b18ae81b9dbb572d40c259fbea76e1ab39ee2cf3a7a41a3fad4ffecd8ca036898795b92f759273bb2b7ba23a02e7131c3663234e50d34011c2f353abb83fb53890b441cb20be2754afe7acdbc43612df1c7ca62529ed023bc04a2f521a2e1b09063e13c8654c170740af5c06dbc2fc66071a9c84edad0dc40d7cdbaee14a7d99aadbef5b48cea4bcf0a218574cd21a0aba04e6b918c30a3b093a0028727f8f2607f614d7f9c40b9001af2735f5d6dbfac0289a9bb41e61b1fb3bdd9775ff394713eda8e8e4dcd35fe5650b3e92ad995e5ea96f900c3cbdf1b893df4a9f01e70ac559d3e2a930d756acaab4031ddde508fec93260c8506b13b36dc98a88b33b48f34d2bc6d22ae847a9b6cb93223fa4cc1589bb1c974d97d4a860e03c7af21cb09b2a5c68f601e5684bae542db7b6a25d79f0494e2865eb561bfc015da1d004251c0bca3b52ec0 (by decide +kernel)))
    (singleOK 197 (testTri_ok 395 3167 37 0x1b050844de1bb2a6b9c167d917511f3daade5e9e3eafac91ae31cd86f18e810f993e640a5c03a5a3176e098c05265650714b97eabcd3a7b7a758ab1ea0673c20784ae47590b1161548566cbbe00f89722f0e30d4f0f06f8269fcb76216d55ed9dc257cc087d639ccd56332b12b316641e1e802a8ac5c5dd168cb2774ee1a91250f540b342a9a845ffc34e667c1d1a9e722f48cfa2b8f97f90017ec3e3a6340580f1f868190c28c11e58a61f25008442606ac6e2ba2fec745e6243f63afce661779abd0c5d5a74cf5c390d1b32f180b601552a0debef6f44d6d9ee89f481fdcd0c3ffa2558158ac70541775d1bcdd29667950c0f819c3cb27bdb5760f5795c1816b60d34598fca8960eb03b4ef9af9d22bf393219b8a4ee6030448b826beb8518a5501b8ed8f67f20b0fa720ea9b03feee8ed42270104a2d64b87655a80824c4fc26641cb88ad527b3966596b1bf58186ff6280ad465e0737b509659f29b12bef63f9883707b5bbe82c8d7019b5de259548c6269843a2e2688df94d14422ac1858941c91f7e87ae941b33e6f2b1df9d9de1d345cc34d498c68849bd76cf7fef933c35fbbc70bc22d5f70b418d65bbb027709b27a19f53cb0ce3fd4e1866c03e33b52a508e56038b05cf42e019b12a57f8bb4c8527979f68de581d92daa47e527c78fac452eca96fd55a6b3aadba8cf5042d5ada88f3b633ef44f595809af73019b1e0c01e270ec6e60db329a6ec404008187b71bfbe5b73f871110490a7a847c37d8270c32c9fffbdb5f29e486054311a2a4813bacdcaa7709626fe9ffa7f7 (by decide +kernel))))
    (singleOK 198 (testTri_ok 397 397 31 0x14e (by decide +kernel))))
    (@joinOK 199 200 201
    (@joinOK 199 199 200
    (singleOK 199 (testTri_ok 399 3391 37 0x4a2c9205430ad4826a42882ed9d17fbe359cefb3c8aeba2acea0284a7dbe0a94e5f70a211eefc344821c22ce6258a72789e6aac5b7709a63e10d6b5af2992a196de9ea69199b3bc994c850ae13747b89a03ac78677e51e9364dc777dbb5323277da338a47df08e3aee3e4db46eee09d48d4a2bcf4244214922cb2a34e5990e7e1e1fcf866f254e1c441cfa96d48e155cfb3b2115811145bedd49338e8f1aa659ef543846c215c6f4a0eac99fe1c612f3a976d0f55414e4908c0e839d1ef4e2eebf8c0eeddf0d532c2cee48cfb671ab8e86b841c8df980e633b4fefdfdb30bb69bae56443cdc4b560d8f71c258990e565e92e50dc213fd1e3addf4d2c3fd15be2d7246883c4ac516bedc4df50824e07cd50ff4331abee92d66e7548a695860385c0062f966a46d3341d3632b6cae8eec6292f1337399a80b595661754d68caa5c4cedfbea301bc55d18e95b988917b1285bb205135832a01c596842ca25f1fde66d1fdadd7ef7df8945a17d5604d8c80bb445d247ae906ba2a493f790859d2429b490f2f3054a74fa45c7b61d861011d3866003e70fa9a5b8969eec7717e27c1c2c416b11f42161632b39f08288f45fff8b7eaa136e90e21bb2f53a04e1236252dead266f8d48ba9330cd7bfd91026d3050d8dd54259f377b5e8fc54580d3e1a5df7fce5a9939d6b8c499a6fe13c72a4937d7ba1b891db7f78b0f99430c1a76656a534c3087f58b38c907b7698315b79471e52327d3394ce952e14329933a74a6364b2f26e6da2f5e10caa371498c60560f3a2125f097e27e3b1ab39a16741da3412917c41a7d643a55 (by decide +kernel)))
    (singleOK 200 (testTri_ok 401 401 31 0x14 (by decide +kernel))))
    (singleOK 201 (testTri_ok 403 1709 35 0x3c5cabe053e865efedd30fba31e17eeff60cec3c7837b7578028e42136d16f5f8e41de41b574fd3c5cede0d54d54d59bb5093bef228e9529b8c6eb3aa9f9f966404bf877e55ce1f85a122b3a8d0c2ac45877aa26f203d58545351cb7b5c8728a875724b25c619ef395c6a405c0e6e292c78ec2d819a3a8b6e54afd189311aafb77639211be62f1a70928b483fa9bf045313b7c16088090cfda95039b453a6938f388c90e854dc61112a60dda1720d9cac0ea1e440547020d6c078f890925f83736c9bb1db566a233e1e77c1fd504eb205b4109c2feb6a6be91c30218efbf662752f3e0e44908f0335dd95efb67f015ba1d5b996e0112310076c10e0eb32df22f14ef0b6ef594ce7e117b44adab142cab29fe8096dd73c060bd045f981ccb79ab3fc303d5b30347a6a84359f85dd3b609c6bd8dd67d29ca5fe06addc73e96d49eabc0fbe67db48218a209e1612a5ebb236e9e520a7c04dfaec47637cf8c2c59ccc73ea79c0651215eba04fd7d84bdb7b421f33794bbe73d299c1f21a69cb58cad1c9e3a0bdae4b3d8d67bc91046ccc0ca50c4e900ffb7cc1c1eb369a059cffcf8182d1b17c0e747af95a3cc2ade0e02cc00688865ac652996582e91621ed98a1a747455ebffc54b7241edb9de3ade4f5ff6aeb4c90f964cee5d1c64c6f24e2c28890270a67818f12ac321ef92644aea48e131dfc87563f0ef977fd79a7ba8c1ec2af7b86b3680793bb110022a260e0a82e7ba5a55551562c24b2ee8c6be (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block8 : SpanOK 202 207 :=
  (@joinOK 202 204 207
    (@joinOK 202 203 204
    (@joinOK 202 202 203
    (singleOK 202 (testTri_ok 405 1427 35 0x6dcb55d5cd64092a351e86479eebc84ffcda8844ba52afffcd933fffce15609a221d3ce8e2c6c1248b9951c041a9884727f4d5b686b6582a10b7e9cecf1f8bce6e9d53572dccd25d2b9d2de048ec549f70234b84f1318b87d041a9797122d4ab3208231e177ed96f1ff0d4c609c8900f6c08f2767094bbbcf58f3b6d1ec5c14e57a84792abe59783498c8c2c0362fd30a77a067338d2475fcd98e9606ef3e86f7aae58dc409855cd943117471196061e1feae42d2a57add55a6fb095b58873d7fc5e79e7780a28bfee2f0da609a6882ef520ff1a83c659b24f3886e7644cc71af3a3487985f4df15bd6c825573dacb168ad76ecb51b2c2dc0b2107a46d2f0cadde85339a5000ddab4c3a3b8ab3b83dce71a61ca057ff2ecc25fcf1d52a0482b31f12e5891fd759d91c9c3a6eab121cfac3ba204b1efb596bbb259611bb4ccd678a0cd1389e4aa46c1a0c2d88cf9680ac61689233d78bc342cbf12e2689e2819393ca5254e99622805c79bcf2fa21b5ff5810e884ae2ede90bf07a1e7040105f6d8d5277a2bd05d8a9dd0e22cc61f2d1b7f716f52ca209f1449106dad905b4889c21d0c9aedef43e6daf54330e0f4a10561b17997feea2f52fce7cc3ec3a55b8c499e328e973371f59482033b75839e6050022f4cfe2615c0f452bc91a392fb3e3f7cd446429b2e7ea15b9ecb60cbd7050db59783826f13138e72acb3cb0d3be63654b67ab4d4d6c9e65bd80336215f144f595 (by decide +kernel)))
    (singleOK 203 (testTri_ok 407 1531 35 0x46968403454f1fd7f9f9f879f08a6b3688ce6e5376797101401d345bed775b2c58f17863a04a6ef1a8f9e6a532ee14837ac83fdfe99f9a4136065c45c9bee383f181c9426d87a6b38a16cba66b515bbad2557cf3548729c66429dba02f2e1ad31223f1044640c34090e3480187f7c983280c64c90cb8e63c90559d2e02325319181e0f97478d89047cb42bf20000df16dc87f4c6066d91bf21f549ebfce8f4f6d54746df072effd41478e0a9b8736ffaf4b237f8c25875145a1ac3a8fdefdc810f5cebe6660ece06570bb47b48ad71c2c4a5cb1b31930804443118a4484f4cfb90cf67beefe7459e635be97255227b8cfe8fe07dc22cc2e00aeb202849d37bcb11148cbf872c5593d5b2ab2eaae63f356d9f5fda437ebb5f5e6ac7f64ec0f6133dcfcb1b4d2eae4b50acf759460d0ce11dd19bdacbcf40c1c624d96e4652e89f4524180ef183bf8d12605b1c0174c2e3c1325349935bc4bcc82e4c035b6f8d50fbb88fc7b5151ba306cc2f70961c8925fe00acd25ae75a710052bf9e2d9ea35ff349c760c30d4d59990f8251bd9d2f8ca5e1344dd5307e2591db36becd7792d695134ff7c31903cf97ac9fad3a06ca632bde925bad7e0042171dcd5436cff269953f7afde5ad92d02c1574fbc98ad425c11e1cbf8b4a9254ea5ca4ff3b5ac25509e429584692dca97c2ab8380601a36ad89a57e6e3488fb75dd6b2a29a2c3eaf4a97f27ac135b017353eef0a4dda4d309b1872792a172298da0f1 (by decide +kernel))))
    (singleOK 204 (testTri_ok 409 401 31 0x112fe2f0329c4c8664314b648a47f18260d6753e7fc67086238142887b8940f2a7cc45409b1980974bb7531cb7f620f4f567879138e400a7502ffdee4c782018a42f886943bfaa32d8f57e6d4c7bcf170559701716984dfbfab2b4221ba3f750403ec75a53af00acb27caee355ae51f01bc541de95cbe8cfb5a245c03e506af94d6c0ff92886e6da1c0446fac274ab0e26e46861aae9d0a9db01cd7091ccc15b0ce6f7daecf594433bc25e28e7e4fd60ef25392d48095a3da54193c285e502f1f4775ccb17929f56c65d11baa647cc4d3d36af547ab12d1ef03540056ed0c9a66d379eb09b02bbac20ee55d40a6d6da4798f2f54876160bcb29d6b8cc2dc871a6379961403de94c28c1d04224b5195994a353decf4d8232041e85673f4f1663ccbfffe582556822e667c0aa82f936033cae3233a5982685d39589b5d289132f4242c9fbee7817e480dac388a7bb2a96125ef9a5936658d78f7cd2907585b757c7cb7ebeb9c65a2b07075ad290054624f4154808f14e3836d850d1e38597a0310a55da7f64f9e4457ab21c5441747faf689556f2b4ad52754f25ab4b778ce8a9b8886705576fabbed77060d749a28c91172d1c291c2611168cc1c2 (by decide +kernel))))
    (@joinOK 205 206 207
    (@joinOK 205 205 206
    (singleOK 205 (testTri_ok 411 2503 36 0x5a4465ddc05b08d6b8256fe32b5031cef9de3da28bc385e793b0ff230e582b88b673b80cb4ea85feb369cc01bdb78e2b48b14f5c370fed429dd6f29c384b4d58cdd088ee4d80d90f866bec030fe76d33fd082e21c41b9afbe4995b741bf10bfc98ae2bcb70995ece6ede22d453a24ab565d817329da389c9f10280c3dde9c09465d2559437a8fab43d6681fdd92879ebffcc4a0d14e67c83a95aba7cd303fb9248f0bae7cf8573791a461a55b22379c3d1e86606c7348c460cfe2cdf5516f07600b3149cf34ec236c1ae73dbc32646ce91a9f6648a90b2bf6f4f6c343fa1e1ec1dd0071c9e91fd9b1c98ed06b2c6cf88064724b6a879c47229ae858e0b6c2a978b6cc3a09fbf4aabf04b7b51747a178b9c78d20cb63c060b338c9401268a1d03bfa53c3bee02e56bb6f70e36c725fb709f2c063bed01f33b3d0776e5e7125bd2bbc8c04dfd840ed4f060cd6195e43ba5eb8bf54487a3f710067c8655d8b9773a95e638007ee6e7041d9efe6cf8e55b9f6cca8f17c9fe85641807e1ccc2cb6c6c3cb787ca4e661ddeb6e8be326b2b6498ca499fc7a817767b2f5db33dc46e29d9016710aa0619914d1888197e82f3cf58ef91c70644a2516d4786d5f032abeafb947b243f0f2e7882595decfd5072c9ccf1544464004a5fe3a6ec5112aabb90e085d8354b604a13a106c213a10a27bbcf405a7acf0c23871e58530e00acd611e3b6c0bbb32f61628bab41f5bf67c654e589cb30dab2909f08a6df64d64740939b7731dcbeeeff75f5d5dc9bc731149ed6e23ba1bd58f1c485723f50b0efc0b25a9d81d043 (by decide +kernel)))
    (singleOK 206 (testTri_ok 413 1601 35 0xbd17154b2ad6b29247902f1d74e7d58da16a726dae22bcac922f4a6842111ba64a7cec39a1842414208989edf78430f64f46e428976b07f470314448fc9a004270499f5b567188bc423ff29a8a40ec85b8713a3ad6a202438d1760968799c79fe31f6d3d51a2d2946ddb1ceab81aa7e2a55a972b420afd4e11f542aa53567b8d8ff04b003843a9fa13e216e6a97f9a171411cdc6ef002139a5f8ed3fd8969ab2274fa0e676ba66f7b6cfc0d28139e83d3db7df84adc636b625728c49ab5b92eb9e984ae4d5a6201e4cfff349001ed25c9cbf1ede73348b0a0d266dd7a4676552a19b3b9bebf5c2e8688b0033fae1afee713de99b623e7a5ac7254ae97a4e31596c94c3619ad16708e7f3a1b8f329b95ee73c6c90f70265b3f2ed55b4ebd8f9a16f2d36ef55c7217cc9ad43bbe6ea5760998624b9e8e18532b4d0f0601fd0e3721a25f078b13608c5b77206c921470049a52c497b2d1e86f45fbeb8ebb1b6cde6e087d52e92ba23c097291ff6c45bbe60489c0f7c57b6679f797ee290d0ca760f4a6dcd45fe3bef84b676b05e075a0ebbc39be3553448dca101d61cb43e3734f427ef70fc31067b37abc6d75742c3339706797ae1d49f8586371e63db57317437cf5e0d5e90f3b9f85e8603ba679f7755328595e31d73c8be41fcbe02332c971473aadb08d472385abb002d8192324a52bc9a5aca43c0a713bdd338c8edaf5dd9f621e5bb50aa2e9480d9fa6ef0abae9144bee0d01842e68d22811feeb4f890cb5ded90edcf4 (by decide +kernel))))
    (singleOK 207 (testTri_ok 415 3041 37 0x213cbaddb9ff1d81dbb4df9849df3f914c3669b3349ed470ec83d0d1c16ebc7074974a6ca3282b5844bcc109e55b979de143c5cec8a9fe479777822e34e55f33e773061e5672432b121f50f799fc39530588d5ee03fb6f8dfb75084795f18357ae9e08462b9fa60ff99f26170aa0a19184584817a1f7fed4542dcbf7c98f09af4eb171a7c6c3d627933ceb1dd76823fc634a0ef499b382dc37388b288a97395b1ba7c62f99e62dc9fda7cde85d43603eb2f8c4163c475616fc2a45024971a6ce4c4568448f268c63910accf11d14d4089bf9814404ad168132e0cf9c0137d3822f937bd4aab54aca78cc88b6fdaeffbdcae439b9997832c75a646b9f1b56306081eb4d2e6beb68aa62dafcab6eca843c325c9a5ad74ee5677e877ea839f512033a142c66e0079bf4cf9015b0568197d4af3b5e6ba8688eca656b5ad89fe84286c532becf7d1a7b83da26e4709566d34f0fcf1d824d52afb9086b69d5b4331c35d4bc6f0abc9f19a3d1832e67a8d05fc9381de7f2c1b976c14bf4ac9e2027ae9b070aebaebb99a893deb3a09604aa62dfd18d904ee56938490153b3853fa369c3249fe1028d55b37a88c422bda3f342bf90172c41191b56cc968eb9979e50cb5ee41080d3fb1fe8462165fa11c6f9c8b4017b10aa52efb67c09350a5fe0d518c43cb937bb01a2d069d7dfba87cf95ca1ff6588cdcf704ed9edb5129bfb41663fd98e5fccd54707c2123553915b4c2c27c5a32dee825596eed615035bc82051f375ef941440514f01126f771c2194736bbfa0fad244abaf62e10104d2a733b51c0022b2749a87bc8b8d98f4afd02ec6323a72c00819a4ff46cc (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block9 : SpanOK 208 213 :=
  (@joinOK 208 210 213
    (@joinOK 208 209 210
    (@joinOK 208 208 209
    (singleOK 208 (testTri_ok 417 15541 42 0xd73b74fac98af4063481dda74a14eae1c3259383619fe468bb43e181b9758c63251e13d6cd4ce862eae6532d039bcd6c9bdf1419f78f00255ce3efc9266316d8de6705cadc0cb1e4ceafbcea0f24fb5af4de9639795bea60031744491ab968a2f897156af80ad5193e6b0b02a625e3cee884ff5c45c4b896885d592a2c9ed330e97a147c7bd32f8ad87e1a80746893cf0e930a0a0d86729be5e8898a69da78e144f3c2bd6f7cd38c6b665478b2194a7024a8b0ad2a6863bca7d9e4d4f55bfae51036eb53c6fd138e872d362192fdd2cd8af77ddbe292c0363eafdc8fad76149a2edfcc2555841749be34c107d2e7746bf03ee6f344f7035b87fd33f4c03d9d501cb07663d63a6857c710747b2130f435bb95a94ef6bf123771bf15a3e769a50461ee750f047449f52c63c82982304f94fd10902625d8bca956764001feb074f60e85c71428ff0f5622ca017ff882ae913bd3ab21a5b31d761a7de9f79d633e06fd12dddf605a68e307b45c13b79e5cd35d4594294717ba53a0a486fd20be57e9f695228c001d2430156a016d5c17f3d7409efe1b690d109d060f2387b3719cbef5cfdfce015849e0bc90a6c939790c787f55431530cd051c4e4f2ce1717f3e74c71cdff6e88a214655483c33ea27d02bff6e1efe8cba0e8cd3407678ff54c559245a2546c766ca05999d6a84fd7d20da94a0d72ca7076f2950fab4c2fcbb7e5dd4a1e2ae5a83bdd0ca5287e6d58f0867b34d5d461804142066bfb5dd38dfcac7919b1d9db1c8873cb4a7ed5a84a8663f541af4c608a094d7669dfb9326addb2ca4d03c14a95a4956e0acc0414f5a7359b4c39c748130236a8e2b5a67265a14f034db821105b6799264809c345324199dc5c11274fac55790cc25e7d76bfaf5eeeab99a241ca69ca256b6ab6646694df91fdc1f1746eafb3ff96b794843a6edd03bf180ea5077c6c4d44d89512d98ab597f89ff9e15eadcc7b8532a2e4a5e8807408ba7a4544decaef2400ce22f582f15eda70902a4e (by decide +kernel)))
    (singleOK 209 (testTri_ok 419 419 31 0x1a2 (by decide +kernel))))
    (singleOK 210 (testTri_ok 421 337 31 0x2165e2bd1a690e022d2dc5578278c787235191fe28b2f57c9b3ac17d5e5b3bad8aa01bd36c86cd1197f756716dc12e1c3274a5de4ec15a641ce5868487dd32f25bbd29164463d5944d3a25a60ecf3f82ba114ee32d0ab2148b797ef33031d44d5e80823096dabeac4e808c13a893c3a01ad72b6b87d56075885567afb2af32d4dae98f7cb84c4b49c99a68eb996e5d8e9d6c72c9e03d0c541f33fa99d84a6e21433d6c9b2e5c2d30f55aa2706787bfc18a1410cdcaea833e2e14b9950ec7484341c97a91b12155ac9ffdcf73360dca40bdbb0b71e60de023b3dbb2dbf2afa73c8838eb34e4aaed37b78f463081ae3b45a673f5f859c678290c02f012c2310c92f7907ebbb26b7ef3fe680c9ccc54376531f0749278bbb075bed597bbb71831290521de6b480bd4f2a6e4a9ac928f23c3bdad53d39784bbacae566ddbd46b3bfea21b20c3d786f4ec146c6c31349af3e0da9613a1295b9797b2200078616a309134e2522f25145e5498ae8785c0095d395a830e73206951806463466c1e3e33f191ba2860ca7cf6be8d5b8fb3969a44612a52d2a4f9fad369e9af8c2591310d4a6ce07905b70a5914c5e7f84e0e0b172636a3699bd01a9268676 (by decide +kernel))))
    (@joinOK 211 212 213
    (@joinOK 211 211 212
    (singleOK 211 (testTri_ok 423 659 33 0x173fa06ed15f5066a961d57bde7a7041e9118a162e17850d65c0e104ca5a87ea741f3ba8b94fdbed2eedf2305598868dc4e1d6365e6829d01ab39c1e3f62479dc7a4a7485f37618edcb01b6b5f938d15efdcc27493df984f90f1ef97d3efe6aa4f03c39d97c6f79d206cea2d38497575bd0e308ae0ac4a734ddf53080fef6a1aa6dca4980a22b10fd84f87385138f0dabec44597e7385bd6f6e74298a9225b425a99384d80508092a5c7da140c869db7b7fd6b90992618e55df88638008839fba8caa4b772c26db11bdac64c9f6c06acde5688c74800e9f620ea2fc88facc0e8aa73c87bd6486e147dc4e24c7f021cdb0321c9adc8bcc1de1a8edd7ab90016489895fd6e4a92f86bc7d83665a07009f2e86df73f3dbf561aeb4787dafb99fac3396357001f3fc1d942b3969adc57921aedbfcfc0cd079779dd25110a0b42feae063238f0b12f271322703cc21865898bca9802672e1824f43c7dc9adcf63048bc081c1596ff91f2294c3dbaff9d62fcb442b75f7ca303ed9d8c137c09252ad66b030ecfb3e402ea69d6dfe8f9ddd14c62796e25f1b06793d67b5f2523eb4e8ff392151655d1d75017b793ec1170f4c1aa8d873265d551ea857d042de7e48192a4398b74db7dddb414e684665f2707973b02d52e913aed99452cd232324b2fcff24cb0418db2494b4b14859d9dc1f9a7 (by decide +kernel)))
    (singleOK 212 (testTri_ok 425 2417 36 0x27e6a33e8b175f433093476716fe74666eb871a6be8aafc25e8b650d148d35b52970115540debb3f8c66826260485f743793eecc7d9871f48b7194f9160ea2139a81cd1272637d9a2c7a412c308b761a014da75d6ce30361578b9e767d69d29a3bf809856213952ccf1c3554c8fa774cc12a24896715863e641ebc1226fbb29546ac4fff9e005cbf31413c9a65ef6bf97504183f0da7c6cfa30c819648d82afc7336578c11c05e3da8bf7029a1d9bb74eb596860b41b482c2409e39796c4874c90d2c07b0a20f51276521843536dc3ae196f9429ca39acbf5f47d3597410dc66c422234f7462eb9ab3f0773734b4119fb97286fa7e4d1891ff53246e251523910464599673c999a3dff245bdb51fe260bb1a826426bf67baa0357f3a942746e0729c3520479e83234fbb0e9abba509276cd7c070cfb0bdd69970a1245dcbc475dc0cfe5cc1aab5808b1cca13e5014816ccd40be10313bbc2f7cb94c72132d891b457fd687112f34753b2acda079787dd969fcf6ae97c24d7497c5248cdc8baffd7a79c36dec2d032df09e46d640d43492b735c86e6043d16602fe2176dca8e4940fc70b8b9a59e8b178be52f137be20a60bbea0f2d70ef4bf98d8a54b826462c1976064e4a48ce85caa0b3ffe803d4f99c03a6c0723bf4645e5d3d1d96db9596b38b2c2e3b07a1e59a13f0238cf3edbaf71d9c9229596e08827639b052988b28ba105315797068a0eff2cf8b8a9d6f08897270d075842288bc056ce6ea0cdda46298c8c57fa22d2ea23387c6f84b4ab0a3ab972ea51f886ff40cef1d102f74e11051b38a8002b6c2a9594e9045bfe185b5ce0d0a37 (by decide +kernel))))
    (singleOK 213 (testTri_ok 427 2333 36 0xfaac15da6d8fe22eb2221015fe7aaeb0c9e5cc67daad068018461e698d50aa524224f63214b0e7e672e18e07be523b57be04cc6aee96d3c367b6db54bc7ebffb709b7760d5287474bc60b3a78f439dac6be7db4c9ba0e90db72ca808398cd5ce6dfd2f6017a97e6ae00d6262df22bea76aa54b8303cdf9144f7bbbcdabc93756bc39de9852dec20550de250f0a24f0547372e62ec06dfefa6f168416aed3f9b0d5b040f3e523e5a461738d69823ee6dd9a21411528873bc888edc6ff7cbc1994f408eb4b402fa27ca182299f138762bbc636d546b9682d61d1ababc153e13fe1f142637d697238c6cb6cfa10a260def3ebcd46c59ac240c0bd00cc14c2ef32e619d840ec8d2addb3124d5560c3e1650db49a4a52145c97830de8f6e7da06d327c6e78f229536cdae8b2d6119253107636f7561ff2985c71da19085075b22f229c65908cdad4eea4ad9c23dc2e7602dc0d0a25d30fc71b4a2f93420e0f58313df89801e0151462201bbc7ae07496ed34445397e42578559696ad4f25704639a726babc910a391f2871393f86c1fcbbbc2ac72bedc89a7c611c3ed8d240a16fe5e970838ba91efc2ec096f68db3b8c7a074033bed579ed6313d8dcf47da6551e6795a2200d0da34fb8d02b9070fe563a8e8aadc4ab1999e6a76d44608b3b52222ae005f43a8b274b09583b430bb18598d376b3adb639a6b149e38c11f3e68753ecaf4e7526b4afaf2a53962d4dda71795834f09deced0af28ac4574b1689fb4a46ffa864d57d815baf892825f5cb4c0e7d3018cfb2f166ebb9b957851d013f1781c5b941edd812893017a01d5b82c9d884d603a690b9 (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block10 : SpanOK 214 219 :=
  (@joinOK 214 216 219
    (@joinOK 214 215 216
    (@joinOK 214 214 215
    (singleOK 214 (testTri_ok 429 28619 43 0x94093c4b34321da91e90acdd1de38808db067f45a04fe9251732ea99d0ac66525d0b3e990dc43bbf72733ed8a52deadacfed8bfb7630935316bd581ce545af630653d6a0d84a164b85a50eac626afd7627f6c7959b4c6818b563a9eb7db6f253b3f30d1bf8234cd04b0a4f912093a71ac02523768caabe351ee8f440bd0987d4b5cbb47edf53e9485931a3bc4714b6d4c7582dba5959c98123ae96f66b97d52183df17c77cd6f5e99d8d895be1e64825d1aa1b585ec29514e50d9d1d378cb505501bd7ad5f270045eec0e0d3d673ac2eadbbb0ef35523c063373c1285160c80c3725fc395f3edf2e494955966c6aec3c39bc49b44637428b34aaa0712560319cd02ee7a2f5c384fb8c580aa582e4f93cfa972b1eddc4f947465b09dcea31270ec2ad1cb7f1f8f49e23abf03d559f21b43792ec01b762bb4f32ac75a51eb3ad743fb9529cc79d018d59aa5cbf210196687380edd64120abc19e29bda9a53f86c15f45afff8c6cbc32228c6139cc8bb75365d1e1fd92547c4f07a9b93f74a63315d5d2dbfec38a5a9e9a6aa4555e736af7d59c524b732f21c6aa96f95a12f99d43a6193f5d4b05b89683bbf327f1c84042bbd10bd719deb92b30895012af82a1bf159fccce7613833010cee18f074dad861a97100b9b5d60757c7b7a616e1ce099b0b6ada6861b7adf0badd603a8f62f831358d8c9c96a356645b213e8aea02c346d4f6479e6b9dab803cae3c297e3d70d8eeb2005bd0a708ca4dea04c5243ef29083cebe948d393e866e363c7e97e177ae0f8981b18538872a8cd831bed77c29e99d72335d6b97cf7c29f1b3c83534a452f4def9ab91fe8a0f00ac7f15893d5201e01da8a544605effcef18dc1722a5308f09afcb2ef79c5664fc1541967c86e1a207758a11827600de84c9e645fc844901db1f81d19b3eff5467e23b7e7160424c8fa1a2a24a1e1a4ced5b968ddf7da70695b5695794b4d979fe488b0a5222b9f96402d48fceb4dffc656d6dacba23567d93a677eb8c64a7465c7cc8033dde84f7509bc450cb398efcd2ed13bb834d1ecb1d778af7b075c66b364fd879b58975566de9ed71f1d6483d17a82f959a5f4b7dda7684bc9ae2c484f4 (by decide +kernel)))
    (singleOK 215 (testTri_ok 431 431 31 0x1ae (by decide +kernel))))
    (singleOK 216 (testTri_ok 433 433 31 0xb3 (by decide +kernel))))
    (@joinOK 217 218 219
    (@joinOK 217 217 218
    (singleOK 217 (testTri_ok 435 4547 38 0x1e0ec9dd6eafce61bba7bee3dff1b9d0f3a10873a47c4f29111eba405540c8c695c7aa2ec6d1e442fc88a5069794d3ee51c77d151d05a5597f04cb2caebd8c76ddc43369eb833d60839257c28eb2d1b8b6323615cc394fae3916a1fe5f1df2c1219e905e3071def6e673ec8a7d43b4a42da168b23d629dcca9f4206c956c27142458811466c93b9b7d8d30bb509ba05d3a8b576a79bcdf43bbefface595d2a122d720323e9073073bef3e799beda86c5f545d286ad9ea83684370867760f095fb6bc0f4b28ef9d2affb38320b5f4c058ac61868881ba129630ba587299ccf5f0fcbd2f542ac8d7b799d70c9013c3014dddf9b86e854f9be8a4fd64e4b671ca53817cc0e270ee6ed8f9771ddf7349d9c1121d2c56e37f4cb6f9f9b239af3e8065b4958eba9ab5e4bd70f1326c5ba31a1482473b1fd353498646338400af243483956a96989c48b4affd04028750f0caade642fa423c533bb59642190a67b1939138fe046bb905ea5f02d231b22f782a29f7170d9b2c992e8b15aa21ff44b42d189252e2e9b32f47b36629e2cbe92c4a296478647c2b3f8b57745d3fb9c80146fb9df610364f1d5f114beae1d18fd791daf20a6809b8fd383890a19fff8ae536c77dc43783090acba66ece66abef0bc85317e1e9ea34e95cbf11a17bd7489d1e260c43783eede46df9169a991760a4ebba8cd763261bdf0b2ba7f178108b19de2c8a8e7819fc5e8d20e077af1d0ba320a9d35205e2dbe96e2fa11611dec8976d3388f330c5cec64db4185950c02c7d578a5110acff9ec0ee4c1beaed813d09d81d66f844e65acbf3a4ffbbb33a16a880c29a4873ac276e8adce0a23360b42acc9f53ad19df7a98a80f031a92e14c9f322c54832882dcb86e5123a5df80f4ce6b0f0459cf251bd28c895b000f54cfde3e2a080c4fb025 (by decide +kernel)))
    (singleOK 218 (testTri_ok 437 8431 40 0x7a9fc10cb3ab78194268b6d9597a3272c112c317507e81ce438ad40c8256c37dd7b55dc766a7fc0dad2b5885b4654620beb16881270d827b79ae00fc1442d0a7cea28ef7a2d781639ebe576f1d8a58b7fbbebc73c12dffe3222cbd361d0d8043e1856da4370b25877c2c03462215eb5c6058e8127e5ea215e2d4cec26dff4be4d6216e14c106a14c5ab07017103f01a78c488b8e0e420cc83363b891b4ae2a77a0c031396869d7b7da61e22e191ddc30c6ee8fad545ce2ffa547fe2458ec1391c5ba8e783cd5cebc68bc54d1caeb70922e63f56b311dd15e563865b70faee4b5a924266162d267ffe7494ea0de7c52a34d34bb694dafbc3b07c3e53b3c51fea760c9474910d5cb81e6b894c8d55e4698f4b6c1ab3b910dd747fc62ccac54f8a53bd32e668eb8b00dee536ab7a260aa692a3ef0435b8d27c67cdd20d9095687c67aaa9db7ef21740071a62e842b2a1af72d1900a5950d25e9ed692a0b6272f0de0e392e048f33ebe7d4f4fc170ddcb8a4a7c6b36290e509a482163aefa9a4df24dfcc0ab5371362d768c36f12d7700d3a6f7e209433844e0851e63c6f9c63469b0186bc7bb31e48a96e8a067360afa3e97cadbaaf46ffab6610b7c8d81e39e15d544da98e9c93cf321ff07b1ea14023cdb01154242b23f9a6a6edee0c8708e10091979f22ea4cbcbb013c3f47aa91cdd2432fee5239808e6fdc66f7d66331bddaf3544e87bbb18fda734975ab8e4dcae61c464bf858b5a76f6e07fe0c59731897166c9761dd71205d85ef9c7d21fea2c7af5ba7c97c93b5e9541902b15ab89a14499f66f2fdacfbd10eabe61733b57c98e1f8303d7690fff7701d7db293707950a8f40904c451b7ab33b709695c95eb8cc5c3ecc61d56e4281796358032bb043e5d493748d377d04a31c87be05a4f810c129da5c89e14df18a68cc5f80e1906b53946323a82b43651c936555b0b53f79ea704297a7ff54070d1c1ee2f3692c1d5721ef896815ac4f65 (by decide +kernel))))
    (singleOK 219 (testTri_ok 439 439 31 0x1 (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block11 : SpanOK 220 225 :=
  (@joinOK 220 222 225
    (@joinOK 220 221 222
    (@joinOK 220 220 221
    (singleOK 220 (testTri_ok 441 401 31 0x104684af86e1eb3910b0ace33a622b506448a74b6927952facce978f2fde49a6f12c05321b2f8765bc1cfc40f3ea94e5a8728a2b5e6247a8f92e21c0db2ac7d57dc3b90a90ed044b9faa1bca6d96672158e7052265aecdc840687e2f86c8fdc2d11f2ffcf05340ee534c02805919df7e2410932997c44e6c61de709c68f45bf6f775e5fb40b1504241af21e265d584306aee0869235ebb0f327854b92e04acf32f649f2162339761eb274e5cf44aa89f47354742fb32943024b3d72a5040ac806b37d0f46cb797e95c0482ef69652d750a7306c10d5ef8f79dacad7357bca062b5a691775f46505a3baa275a75487a1dd49682d426ec03a0ce10cbf5bae9cd7964a23a6b56ae55bbc15288aaecc50fce7ba05034879662bfbc5d9e188243fae5e31aedd490f7c057972b5c9bc81d56f2e9e9655b1feaa310f209ca4ccdba94f697593734555d8adad0b2399fb90b1bce1cba5b70d3aa205cb46669c61a3412294384712801bc399c04756fbe237fb3d0b70fbd8ae4b1919d1bcd1fd9723b0b2a1f3a93662fdd982984f8cbf3d4d154babfd60b0ff8cd2660eb7000599c333ef915a4b8da674163dd682d87f961264030684ca6c95f554826216bdec7600c8f7705cb9e5dfc9099688c711b5a00394327e9d526ba9b582dad59c04e55e0 (by decide +kernel)))
    (singleOK 221 (testTri_ok 443 443 31 0x1ba (by decide +kernel))))
    (singleOK 222 (testTri_ok 445 1933 36 0xf120be3696d61e770fd79a30463a1ffde1ebeaa2e91859f65df18f0e59dbf6ef9d77c0a4efd6b39225915f95dfe5b67583c0c3412fa4a582e053bb828279232b62e6e7295839c0122dd8ed5c621a9d08a71e40395a3d33441bedbe6f6f176944297b69388fe1394bbc27a1dee13c14e04131f4a760764fad4fda034dd4a4a39bc6e57dfba49ee2e641802f65b7257687eb8f1b4e9f2f115d752df2aaa823dcdd078f05e78e81f0661a6ca06f9ec26b41de866d08371d5c30230f12bc0ff658f6c147b099c52286f26f1049f7024c34202cd9c5b149db32d800cd936462e75a22ba6a28fae62b3367ea8c389acd2cc7942d513d7bcb20851f5d7122709e9ea62833ac1b51a1e872c157e64cab0a78ba6e7df0d07394db3b4e4c1f5cb489df6c65edeacaac96185d37d32b3ba5078026829ac01062166fb99b50793ae0b17eca640c434122c0e054613fce8f071840291b72607a12640fa31aaf188faf418c6af4c484bb8138846388e92435b17d343f878ada98a902fb95ae212239ff8ed58bf1503d5de17f6fa6e10b7b56dffd2594e59e7d1e9a1682d286349dab20221826b1eff29b366a1ef626b51fb83807e35ba45299006e151bf7c6775520ae43d36330a6c8a53253825162c803528f18a981fd9b7aafbff4c0aac6b0b498824c1cb33fb3a5720c69bca8a111097298d2a26b07754e80cec5f4bb90b2e579ca045219e30f8c9920c73c66c73ffe9f205782d338d8b8bb25dc64d8bbdffae74ff3030058c1276b678cf5825fa1687f85ced4e9ba684a2df7b68dd71f9e1780e23a96bf131c5c17925993f34960cba848b54fb9486d82e6760d50ab49ca2327d3a4410c (by decide +kernel))))
    (@joinOK 223 224 225
    (@joinOK 223 223 224
    (singleOK 223 (testTri_ok 447 31 24 0x466d0031f221c3c68485af7b739830008223443de2d202b44edc4ff8a7744a9f2a318b9bb464869d0b9ed1f9d54d484f57063b5ea1e23972f299cbd62fba51ee15497ab7049303d41af5b9fa04226de0287d6bc53ab774df8a250bd4ffdbea858dd97338791a49c00e5a268183469eee0cebde9ebb5e2c2eacede9748e00061ea62f544728cbf49f1d4c79040bb7e6f16d4b75118ccd9eba058eab3d41f93f38848c312c9a9304c72202a958993ecea3aa8f12de778f28fb3fa9e5b96d7d52dfb9900c612ea89c9b5c804b6d402b3f46630ad767d9f2794fee4cbfe4d4b20034c187a1171abcc0916e7056730cc54f94487b2be945a8291c53e1a2348510711e13b3d02786e9614b2563703f2562d89ce48f77bafd (by decide +kernel)))
    (singleOK 224 (testTri_ok 449 449 32 0x43 (by decide +kernel))))
    (singleOK 225 (testTri_ok 451 241 30 0x75749bc99eded1b73f3dd43e2a187ae89b51124fa7a4e65f5570a5aaeb70aec48e22032fd6b98ddbb48069c5a6cc6f4e3e15d99da412a3daadcc6c83b0b0a5b22b82e4798019bfdb27ec9024a0e88d1b5ce493c4e89c9cda58b434c10082ed26e78a4b0c134a96551e58094c6458245c083e0f235ac3ebfb3a146f5cfe076c78fdb5ae36f82e76f0c606cdc324bfc6e4e07a392a5093f59c020337e167a4fa4e59140bbe1934b0e7cebb318739a87716b4ba260eacfa7071537768fd65b670fbd924eeac871da74f17d6a79494b3dff0e8883e8974cdce2de99208a104cb755c30b7e7647af71345bc9240f2287de9215b7225195b679a93a949bf38d86cd81464c7dec9315167e8652a6e2fca63f40003defc08b4f4ccee22511fc27e7940b96b0c0eced694331c164c724a77cf06a4de19d79580857e911bf30c12f422cb7097a9cd69b833c35b03dee72824c341e42454abe6d2c70726e76d1ebc93a684f1dde72103f45f6b624c417bb32c8ec024a081066d685a88e1b28fc703a0f799ba5ff4e02c01f4e6b440aa37fab4753339d77c7fb3b54442d5bb96e3de3ab82df1b7ba1fb6d0dc284ce7c54a1ff7f515f1ff1c3c7f9db52f2393709d4fb1ba (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block12 : SpanOK 226 231 :=
  (@joinOK 226 228 231
    (@joinOK 226 227 228
    (@joinOK 226 226 227
    (singleOK 226 (testTri_ok 453 10889 41 0x4a1de3b66387a3dfdb156e77891af4ad686628c29753865cee16dfdb44ed5e7f4b6e2c17e693193bf8af81339b1168512fafceba8f57acba4623d11d671aee95917506939f91e24bd2cc432b4c65aad0049d7484d794d4758955bf51e4dc0ff4af586e075ecfb4bb5f5251b4e998f7167ef606befd885041e7298a92be89f9bf08946af982f5f3c7183af36b22a7608eb19ebe76228f3bafaabac5e989e6f1971feb26da59a433967bd02c2e47d777b3329f181dcdc63b773e57691ee97d1de4c8b8e1b581c8db766d2794f42fc160e752c085751b39a1832064a69b2c700ac0cf59fb83e8e42ae9d9f501f364225208ce53f2675c560d3411a981c2a8f72975c7823ea46e002cc8e3c743d793883e317a410ea9a4159c0a59106824a209fb83fd25599f739261df84d381e03bbfe77bd060afdc04620ffbd5bbfb4832a15391b405b6973bdacf938b95341997382296bb9d08787a5966f2127eccc73bd2d4832c45effe3de3ad649fc3426f5502d65e2901d3a0a3c23456c42ff72770ad49e60d762ebd72c4a6a69d93724bd16bd687535a9afcaf702590b6908d7df3e8c8a3703986205f8f20ea989b5b8c321391863dc2749b6a25192380bd1541aa6d0a79438b19e28e37b463900199cfc97d67182282ca57cf8a29430aeea77602a2817710053e168c3fea9f023e6b9540d590c8cdba371c4b7ede74b493310f2e2a6dfd4ae685bd4ca50d88eb1105b5db514364ff2b92bc7609313bae77ce57055a70707e3f8371e0de9f6473950ad8c706199513e2a30398bbb072e3cfa6340e771b9a3a353023f691dfc2cafeb9b9e3be21c10696cf530d5e1f11db9918b691a10b85b76dc8bc17d023dc4a130e197c590cdfac847eda28b9c42c9ca0f7fd4440a890a76e859c4eb63b75c1a54aaeeface5fc9ef5d48323146b7e1796c647c8def0090ce042671adf9f81b0148f207339ab25ac94b03a8789cd7c1c1287faf33a0cd02527e255293de0b689298815e59f9395c5c37a52e2566c54423ecd113d5902a354bad3380c4347e97cba9d69a9b3e36646602f7a2f6db42 (by decide +kernel)))
    (singleOK 227 (testTri_ok 455 2437 36 0x8e08d27cc5951a7e5fa62a031282724c366b34d23175d6a8203454d177d9a5174fd485d7adf55d82de346150ea26be786a1ccff5fb3508163405fb5738d368915dca388d1b04265ca446e4745c9b01119cecb728853693f059a8e7d095ab6d7520fc0abd6fc18d28e143f0d768abcc2304759646e055eea5c1854fc1858dd3d5ec2445d4f41c5922e0f8d1701b1b14d40aa4f48c05aae501df62f3f53e2cd8027b361fa88c60425a7e7b92f78ff91abfcd901c2dac03036ce83107861cfebdf37b9397a99534c0e586c0963c1c3d24390fa295bfcd1d503bfc0a81809ab047cf77b5bb07acb48a324040fe5e68df54fb2620fc1d17f673dc8bc36253aeec9c8ee59bbbef72f9965eceef86ea27972ae9977305ce0a2ae3a04f5ed3a70f634e69b55afb9e1fac05e57661e2fd1356eb167cf15470b015f1e90710fdad121fcfe5221c9911cde99ab50ed681fab8a33bdcde80ebcac1e9cd969ec8ddb51a7d304419ab39949044fe73f7a7685222de30ca931615fee9fee0c6a1a730dde5f16244b064da9c7697d2884727f22ae9b61410a85d96d02c29b5c32a78b2135ffd338c203373ed7cf5159483feb9465107f1de409dfbfed90c7e3a9c288d50a978fd7d736e74705e9567d479be69956cc28091406456898cfc8abe3dff81d774a6a0cef67e5f2d7cfc860d1450c7df0c0066c1eacbdef69e095b4132ca53b469c81c787dbee96b5b58a2e3cfaea16a06900fd8d93f7412d925285d8b59e10e89b20bef486decbc78f5ebec68e9d8adc7d208073411fba95f5633116d6ce3f69ed15803726c873d4ef127c6af5749fef5591c2b9c6a7ea4a644f3def0c7369cfa43250036eeb0d10d27dd913e56787707617a690dcf9c540f12f90879ca542d0d21272b (by decide +kernel))))
    (singleOK 228 (testTri_ok 457 457 32 0x6d (by decide +kernel))))
    (@joinOK 229 230 231
    (@joinOK 229 229 230
    (singleOK 229 (testTri_ok 459 1063 34 0x5c31a61999e2b18a611031800df61de4090b164d2724f604696537b19e9f79891851eb8783d85baa93e6c53c0fe2af2dd341562df0013ce33e8f9b77a17878a2c0e4bde46aa3f5fc48a245298f52d88541702906b65ed5e2ce726d71f02f01a055c9465271c11f6f4e65b25ed509a4581b467601cd4d95427d91c8270adad139d5c7d9b106fc32eb5dd4418747bf223f0df03528b47c9f78876c02eae8ed6fcfe8c726b981ad03ac3a8fe5ffc5379bd4fed922e5e9cdd9a15a8f816109b4dd8ff9262c6111af75fc1fe2606405fa1a4ebd874b1ab27776d9ff52bc3cc05e76259a921434f0d5b290b70323e42b7d9579a346f1ed7adad04d5e7921036e5c4aab8a993f363ab8b4eec6c27c4bc841688d6bc0ef424fd6b1876dd000decd754bc6aaee08b27aacc59a13eddad7c0b5caa3506ad71e6f16e3c330d21a59abbe6bf1fc393941ed5651e9935c3eaded7c0f360ee85897541a54bd9291700a7629fb1cb586d817d07776f53a6702e1790349e790287ae38ef8e33867006c56f261075aa75464a28b57eab7bde5fb4f8b4be706abf4ac784459f3cd75de646d12dce26d988da50a10d8c555b627838200925538dd55618d9ebaeef439ba42854a24fd8b90fd47aef569fb82f30dd70b4ebc5e683092c4f724fabd9b2cb6531c6f196f80c0c330688464cd11cc2b2e02e5bdc62df1598678fd6fdae889b118b08b60f3552da3e75d546d7a3870beaf9d240f9729039fecab1070fc8d85ce62ec76045c6a8baea5ab6fb136873e248f7543d9d31ac3d813c77ffe0e1efbb73aa4a96506a43a (by decide +kernel)))
    (singleOK 230 (testTri_ok 461 461 32 0x19d (by decide +kernel))))
    (singleOK 231 (testTri_ok 463 463 32 0x1 (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block13 : SpanOK 232 237 :=
  (@joinOK 232 234 237
    (@joinOK 232 233 234
    (@joinOK 232 232 233
    (singleOK 232 (testTri_ok 465 1213 34 0xb2dc7a123761b180d5e0d630b8e93b5279d3b249706b11023d0c37187532255953b9d02f04c3dc7cff397c66968836bd984b57b7080ac20fb83b56c5d4a45c0789d487d4ecd68b49d6b096ed9bca9e171584c37c143d64739a9a85e401a99df71e7581da4bf56c5dfeda8c9f297761aca340807f36d254eaeb4edbd778a9b5e5bec173d26498eecb22583ea41af40b96093732b4cc995925382a411b21dd253475d9a04ca64e95b6f355466b59dd5c1c116a46d01f6befd12128cf96ad494225894d37763e80a64f78493098ac3622fc0f62fa84f2838ad219afc1d814fab791e1d071a2c73578910b431d47f5f6a5a437235312d8f1ddf3b4c54989ec57f42a99ef6b2981d05073174c17e55e07d2fb9b2d17c3c1cd8d1de949f6220c9f388a6e6458212d64dfc14d2f50f88d4dea410d877cb5ea2b7d61df04a7be3a0fa7da50e70dc1550e6263dab20b568c9d1154cc6a4fe2f6da9329861a1c951f7904591fb4d40f06607f3605d89725472114807334baee3453d01f04a334d1d6851a5900219cc07abff3827109d6df4221ed7e892f7a496f04948536b7d37a745c125807c9b88e22fb94fe01b5b09ec41cd0f9f35dd3a9f24faceb4629085a3ffd8ecc109297057f279bc44c8db50c9cf74b267dc1706f3c6e66bfe0dd9dcfd8e508262647e1617eb161d496b78b32cb2b451a79c29ab8110429285f7aa6e37c00c8334d16b4fda82817b33fe15568b6d831ed174ccb3dc9738f21c2eaabd6f26844b0a2a684e292e5bb770a5288c0e88426a10e4f5e8591f72eba1862d0fc9ff81cd7ec0c4ad0370a40101b836b34e13dc7d93c61422 (by decide +kernel)))
    (singleOK 233 (testTri_ok 467 467 32 0x1 (by decide +kernel))))
    (singleOK 234 (testTri_ok 469 3413 37 0x154c66b4d76dcd345efaf903e898582e63b6b86ebc8ed8c813be9bf4964357cf2f0930fc5845442706697fec3b68186588adcb9070360babc9347e40f8bb03208730a031f33756a7565e28284ecdfeb1abb80eada28d4471da853d497f6671c00d7008a3bffcb1b180daaa73d2b86f56c1e8def7eba9d0d50ff7c8aa6e7ea14a021679d6a716f048630db23e183f3b9eb0056baac87701078d43f14cd5b1ca311081d32612417fc994fb43c4672126c41323c9adb82042da461b6280fe78c90c7ee94291cbdbaf05bbee84ebfb334dee9b40baebf4c97e21d26590239bda7199e5fa80f925b89fd1cb3ddbfa3ca32f5d42b6f3f71a43bf87071ea6bb7ed3967f07f5f8b703420de79460e9d50206707837ae715f5422bf48e29e2cdc3e354d2a81dd44ad35e9040bc4c9aaeba2e5cf0bde9e3d362abb4b6ac0d17d8852478b4061f0f6b8c429919033bf6ba84ed8008ff6f25e21d9514a7bac10cf8c27a7ec61b518b45ea8382f7b5dd99d55e22e99d885fea30cd997d9b670606f123926fb445bd4f173669e46a828e924c89a780ef4c0ab279b2933ab77e8ac885ac1dec684875c3efc136b3b41973d663b3cfb3ce13264e29fd5f6a28365b555a7692f8110a6a3fa2e480314da06fecd31c727c846f6448f19be20f997259f9fa8b46f430617b70ba0133db86dac0796411cb3515342aec660f87c34ee6a164bde35c5d7b91cf53cad9eb4bdb90752a3fd02414650fa1db2f1571f47e811fc05db5738174425d7cd69d44ed25b491fc405ae4b5a6d6a0e7643908ecd2a1a5852649acc6969bbd9fdbabfa1da3c748b1cb6b84467d2f2e8a286169e1d984f4d83475bf2154d9410c03ccca4f1d8e35a41dae374dd1444e5cf4d183aa13920d758d59de35ea626b27bf08943f44ad4899fdc0a1b2758e519c72c6561ade7f75a42c90b2049f366a1b740c049b9c0feeb9e06511acb782 (by decide +kernel))))
    (@joinOK 235 236 237
    (@joinOK 235 235 236
    (singleOK 235 (testTri_ok 471 2 16 0x2fe4364f6e62c307d26e785a2f4a851b02775df8ff8be970af5a57e4c728ea01cf3b11d0ef64d74fa65b3b495101f2e9a3c1118041d7e741ae9da7 (by decide +kernel)))
    (singleOK 236 (testTri_ok 473 3449 37 0x28f68d073a05437419553dc47b31aa65bc541eabf9edcad845c1463c4dc2a9e2ba156fbbe53c94e77a191dcfc67a305e77437ea73e7aae607ad67458f7657d573a241fc701e866e90b2afbd5c95478170fd9a1abb64fd1f7e931e7fcbfcdb76d6e2673c040f25248416672eb08467fcf97936b7d6ace1e68695bfe40764dc6b90c47574e8328a88082231ce108033043982cad250e996700f350de46ee9ec33f96ff7e8b991cfc38ddc7297a746fa57d76c071976af404ddcb27a8cfe292551fcd025bd66821ebcd3cac3b1f03dc7ee32d74b87812ca442a1c066820c9076f7c3f1eff6353285548fbbda24d725c1c0f776354f35bb542b2d36fcc79de49008ee2f61dfb539b3a5344f59765587c7a8a95bda743300f3d832840ad1d608ec2bacdc4ec77022e09be7e2b9bf386ea89cc6f5d160219f9d557b22b5b6c0ed1d0c803d9c392fa0341853204ce6051cdeb034bbae8fd07639762ada2a0fed9d14b5ad90bcbe989594ba126ca47a41b474dbf73a8e8402faaf6186926a32bfba5ce221556a9d622c3e90f94706d7be64f26fa793eda8f506469bf4c5bd9a5f78a0c9a7c94b64a4c29308ccfb7f5937b8875208a3f785bb46e33e2114583af0a19de7ac8dc18326ca586966d1c32526407ce77746bf43e972b1b6d1d265f23ac6a60e5c291662cb5c8fbaf6ee010c2aae9ce52ca9b92df26918832d97482da7b88b98edd1294b9c5aded34a0d4fd2e15bc3e7223ba7b2129660ab4f4cb747fcc75444c64852ba93d3f6e707a2d85701a7142aa14ecc8d6c3b8ffc1039007d99b7729fc1264dee047d00f071bc3680fc4a7617c61c8f2d90fb2a8e3c9a5c07d7bbacb18f3dbe6dc7aa69a1bb5872cbe4dd2f5d4d6a3495371b05764766c3d82bf7d181cf05941fc7b9f3af93670d7b9c0db346f671d0ca51f496b9561a2247da062638cac0b92ac4b38efa2b9e29e23994c68cb51fe51951b77ee (by decide +kernel))))
    (singleOK 237 (testTri_ok 475 3677 38 0x421f30cfbb036691f934e9192c06f865e641fe5c61614f573f945c48bf1a7a707d62019575f529aa48272355cd5199d384b9d60f2b024afe1c8af14b8f40f3fb786b07b4c74ed3f4342f0bd45997331b8fe966e46706d1c9a19ba67fccd346ccedb6d9ae15790c2efdc061690bdfcbcfc80b227c9c4ba244233b76b264c581b19a4956808acd1aed963be71844634e9334f0a6d6294a2dffdb5f4a50868db30bc5faee54085f37653f5c35556cd7c158a9dca1971885ba2fbacfd0099b7993701050cf963d8e4c92d568a5e09aafba35ca5f1f20763954edee982bbd9f942bb270d5d8435271e1c4195a4987d4bcbd58755df57195d89c39ad21250fef89e77fab11d9d5473d1c5409e2443724fc65ecb315aa3a35f3c60aad851ef6c1820727928c6672fd02368812c2fa9ac03cb3d15b32b6e0a2797a7b1061876daae0d44d2c02cfd663da6997198e16041d8275457956d0b59a2e7817bf1c60949cb821369c708e0246be603b6ac5d6795c325d98d8440940e07c296a68775b8a99d885e07de5437c071b82c8098a21c0531ebce8a765f1d8315e971c5d4ac3698420d4b8cffe6968959076da39cf1165fe5f9adaa1ea9ad086d00aa8b028acac0899497459cc1958601e416c2f7dc89934a420c3a817f76907e4ecadcb2320528f908f36ae37947fae62defcbcbf139a178b8a7399f3b6362f6aaf536f9bdde3915342adb0cdd71b4b154f84f229fb91dfd802cfa0ae38c275994e0640aaada98def5bed082ffabc0a4be227c20fc4eba550ac6d1a2744fd3c38ecf6fddc01c8cd365ade7a95e1871c745f46a25aa2eb5ccb58fb58518847e06591b5e0b0e10e1ca94a9ca21982eb4fc52abae8a4c9b0895412fcf2c7f29a5c5d12428f44363acb0233a8e78085e82504ae25470bc4a73a8c9eae585a6a7888d9434f0d1f6e305e5f38a8b4cfde34110c497275f4a71c5063172c3cb2412f25da1307f03b61472fc75c7 (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block14 : SpanOK 238 243 :=
  (@joinOK 238 240 243
    (@joinOK 238 239 240
    (@joinOK 238 238 239
    (singleOK 238 (testTri_ok 477 31 24 0x2447feb113200fdcc733e4b6ab2b4778b6873faad8248d2ec066b9338ccff05d2b989af2ceaa5b7f02254287a845215c78b689eef6f85c55956770742ffd08345beeac99acf024fe43371a960188bd34325ce994e1aa55ba8e0812fd8ea82534a5a7b5134a7eeb9f1a5735e507581f29858bab4930859071bba917f560f7fad6dbcf36bddacdc5bd6f6ef392054816d1b1f44039c5721f394051938f746bcb2816717550be67c5516caccf88da78d0b1c42c2419039744b3ebe02bbc9451b2e23b71ce313827cb1b5875e1fe81b59a380f70ee45ef19c4af87aad306872bfe5c0c2799826499cd3956411143f417ab7b8741a36c8de4d63e7daa9d735d522caf1a31d7a09163b6b266c371250413a992ed77990d7064ee457d7d554e414e418538059b49892b1cf (by decide +kernel)))
    (singleOK 239 (testTri_ok 479 157 29 0x44bca6b669323a18a0ffe362abfdd948d80a61d84543a6f8c74912dfc27c7a3600b24f7310a6563f9a2e7a419275a6d5efedcbc6d2a513772ed6c45a78385fe828952193d62ba131c2beaa2eef034d4be707187e426a3c56d4cd9f0cdab2358cf29444ceb646a8792d4d8f72ea1d82999e749a9c07815fbcb4e1c37f8b039c1cc1d9e9d81193250495aaeb72c27f9c5de2bc7d7c8807e30f35be1c7eddbf34d10257d06730ed604fc1a2b7c9898797993c2671929671f2c9a2f5ef9c86f19f7c3a588a8ae1291c05bee5ac8f70c4d39869fec13d076ece6f55c064b3e529e3a4081ef00a77d9450f66adccb9e23e231775ffe95dddde8d2d12544904ec4847cab0fa993cc85257eb3f8ce2e912e4d731b690f876898d27e220f7e0725cdcb5a4e1616821f1f0bda7012e405251ab02464269f54fac081784491007c72203cd9a4d036dd94c7b41503cedd8c2a5a6aff048f0b0a070d124a71ae6186b24f4ff8616fed5e3b66029d17270b7132b07fdb99fdcae286e6957096e7da06c46f6d05331c8ac9d5ee81c68ca23133930b040faf0707ab5258c426a1171482efa75518beca7c55829a3e237b51c8423116c63f96e5aafb11f (by decide +kernel))))
    (singleOK 240 (testTri_ok 481 5419 39 0x3e89ffd4fc678db5143b1e7b5919c9bba307143633835efcc0b9a79d466349e2d700f62d66cd38e4096a974c39526cd436674536359f6c57a5023ee939a8e9ca3fe0fec9f3863f513bd38e4fb672ac0b94786c9e3701ae8b54834860de644e52133f9a89bd089b293901b1770970fb3a75b7249e4d1b1fda802a6a8f4215452ed31432eaebe2003b30ca651c80047fc2a542c2f03d02bacf2c044ffe68af09d2ca9afcf84c0cb6905870cf7934a54604ac674b6e3bd2d7c1de45620f12251d18067d6334692757d316f6e386da48225f28bbd7a25a3925356ad0ae5fe7aec172adc33f80ead562853ff8c62a8e714685f1ed38839ae0ddc81700838feb6eba3afaab4667f0e2a6bb80eeb3cdd702c9b93df2d7e7476b881f3a0db1efc50b5f36810a9e00cb6b599048bc0432b923c0231b5d91dac8e0c3df9978246b612cc021f20bddd225d6195a8f1812ae1177275bcf518b268d2d8064180dc36889d840af09e52552ff16c8e938a33c4d04666da57562c01da0360fdfb994f4f9614b8b905e5b8d2a594c16d0e2872c1b48de17412feb7204f7b7f87f9dbe7ac7a23325fc490207c89c52b2f154767346658515f3a27e51def0e3cab7a1b183701712c912e3414af0f9729368fdea1e4075bec718f8c448fd5e0f5e605c80fcac347a216d923f49e2f019e8092cadc20e8635d8b1e6c501af67e9e2f1c7bed8208ab4471c1478de3ced7a1341c12d85ac68a4768988959f296a51705f837f57319dc418fa3e82e7f7c203a73fdc81c685b3483fae409494720a09d3498f103bf23c5af6ddc047449b09bc6e2f4bf208c0dfad1b1bcc176dc653f59c5c2e81ace7f64d7cbf1ffcefe10c0bbab031ad7101bdcd95085b28675f7dcd89694999415bae1a29474ad515ec49bf9e3ea9d0413e7d14c6ce9289632372a71dfba6e39579506cf411b696713fd1f8d6b690ccc417fc5ab903ae2f84f242185be367f5cf932992bad0140b07067fd216096a7f508a675cf99df697b455ae76cb5d7ab3cffbaf93c6c0558bf6cda8a24798ecda (by decide +kernel))))
    (@joinOK 241 242 243
    (@joinOK 241 241 242
    (singleOK 241 (testTri_ok 483 17839 42 0x3755c5a90aca665e10c579885ba87a889d861f913215fb81b07e8444485ff239768085e331a64180a6d3694c01fbe037e5200d3a892e01ddb638434a5eba119c347dc157105e1a86491723b106debb2fe4a6fbd88d0909bda468fbd1126c187a55e83f0063fac07d9e082a39fe450fdb3495baa0b8b80650efc83827cc074e060d44244fa02a9fd0aa592afc76c41d43af76593f3a5361fec6205a409127052d6083e115300e85fb103be961c8d5091636b96333695e8a616d9a0b9e8e7ffcab19f2efd1f961bbc1843c29e2d62728478f5a2d9546b4af7203d3f08838af19d696ae50c517384c1e4da9a7bdd04a1dc55ec07652eab9123b4955027411bcae07f1a71e1f3b3d1aa916b01e72a8352b7785268003eb879525a82371c7a90259b1c31261f53082c313a5e0d5b8e17055c008fe987adff45ebfa85b944fbc1520d2d914c906969ba11c554577ef8c56c66911c5278ec167f2bff8d639b053ec1e8b5253cc306c528d538fa66d4d1a8f5c178612f723cc41349f8ffaf6a5d825fd144cb2fbc2df25e5af22c7866f8d3aed0fa471fb4b26488bc78437c04fdb075d15c8d5cf5e781a440b6302afa30ef65563d59cb411800acac3a80d5f53ca3a9537275b9446192406e3e55422ead52ed2dba1317e91622c666b54daece915f26d2e5421597d81c8908b658108acc8911eaaac61b6015d1d662fd62e0943564def722f23055b8031a7ca4eef9477925e4904dfa1338d4ffe852636e4e96a3ce911619712a6638b498151b6be3dcd4b274f1c0d1aad680854733d6012c5811da08cf3133b775f775f00c6bfb047dc6eb261e613d1b91936dc8d69bf1d369095f38e9fd16adbdd6bbc496fe760619b341ad3bf1da12baf3f6ef000c4e7c0669c7d01217bac734e80e43b22985e60a0d04a00e0d15dea75acb18e4c87d2fefa1e341aaaafe306a729730ec3947838945c328836d4b37a842e15b657d438a624ef5bc233029f6c76843b4585cece1f5489b32f144c1357a3350a2f57ec4a9351047872216274bf9d70c9de87b4411dd32cabae50d2ce037fbff83e55121504c188ecb353e254f19cb548d756a4e0e742dbd1cd05740b128f8ac429f9bfd7d0587521c2469b0cf128a6e102c61322ec9d6080e5122f75e959e0365e0de24cb76019997112c513d7cda613110f299c75b163f8408ca1f990994 (by decide +kernel)))
    (singleOK 242 (testTri_ok 485 3 17 0x386f3cade3b779b484414b9bcc9e8d5e536243620a694a7c8196d5b7737ec2aef38c765de1b0924ff055a0dabbfe87af9269f8b99f65f795a3fd70935606da0656744c348f9fa4da28122d43c89354ef09198074923901c5353287cf472e847b (by decide +kernel))))
    (singleOK 243 (testTri_ok 487 487 32 0x1 (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block15 : SpanOK 244 249 :=
  (@joinOK 244 246 249
    (@joinOK 244 245 246
    (@joinOK 244 244 245
    (singleOK 244 (testTri_ok 489 659 33 0x503d039a0128abcccd1460b46087b2705b59a61c965afbc8a45835a70b8e4bba4d2b628aee9b1a43de41e9c1d16081479dcc0ad63f11db89df302d3eeb22f8f8f0b19c1feb55a1fc7fd5adccb169b9e5261597d6a30f5942873759c21db59e83a7d1af233a94d20189a56f03f22df7267a505bef26bea437abd4b54e9fa0c9cb47d0e9f4314ebf9667dc64716a8481cc2d8a8c70f20412a8ccbd6d3386e7ddbed356ef1abfaf9cbde13bf2c70665f30f42457529d4c28c2461a5be96b486884409570cd3de11fdd6ccf8e71c65b9dfa29cebe7caddb80cb5c2c43aa67c196b75c823b327aad9520161095f04ce16c302f4713c9e72f857490c85b3d3ae0138acaf51711b962a4065029f523460a133d6ef2cb2d83ef74272ecda6782b17159cbf3d13964388f45d8edae18895158b96c3f90dada2149beac78f117ff0f947af19df96f023404a880e1aac7a893cdab6f9be8f8fdcb3355c0dbb39cbdda38175540a2ccf55b203b33b899bb216c458be7f67abf6766fdae08bf9725e7c5b7fce5243c15faac2681ffcc21d63131e54ef1aaa96de52d90e36b065b242491c6cd9a7451c01dffadd91721cc5d6783e8eda6b181059f1602f40f26986b118e7a448ddf8f788810f154eb686d6c24f9f60d094da7c3dfa6bb8e4489f60a1c54299cdf71e046cac531127687f3dae4c07d10e28f9d31bfc3ae523711a47d833692ede11731337d62414750542ae9ed68d7621c34a914b99ebf3845eb2b4948747ea15f006291a0a62cc7e60ad25727cf2e4656733e192816712f0c5a1cee0b9 (by decide +kernel)))
    (singleOK 245 (testTri_ok 491 491 32 0x1ea (by decide +kernel))))
    (singleOK 246 (testTri_ok 493 6247 39 0x10b8ecf4d355b766b95184240f80a8afa6ef298055f722ca6a5aa5bd14d505233242c9d7be51286bed6e4035516725a68d86d36168753e52ec108b580d0295836355b75860ff70490026d2d53a3006a9a1bc36a82a4231dd4ed5da2774bd4ed6eddea3b6d0461fc4f50ea00d2fc9b3a91659432ab6d88152129bb49b301ce878f659a6d35a09cfd6c28e4b665c4160355e9eb45c93facfe9d531f46d3a8886e3b928184faefd41934da0ff783b9d675e31ab3a66c3da5410eba7c23b9a94fc99130fb510b7aa6cd420b501965df87ae18cd8c563f27e0a7a8f14b6e6261ea2b083667af48dbe5ef0dbdd1d5f5012273df6fd17ce8a4e1ca0974da2d4388fa1137a0f964e4dd8f8952bfab7097c28f317705c71dfcc8eeab5fec461b13e20170352b347938e9e16e6b319aeafba823b71416bdb4e13061a8721e57db398cd3f135382b3283fa47862afe67bf366fbbcf6de4fc6e5898be077a66a8b0b88a8ebbdb3bbc0256ff0e114fbb7e51034bf69fb7ef74f3ed92f94869e920f6c0482e29c16767a1a30c92cd0f69e1d277fd97f1c6c7bb34b2bfe892948094b57dd419e19450980db2578bd63099b693b904a5962bdd58e79dd17a7b5ba6742867593f9a05490de64fa7e06371c13335c3ff4dd62bbf5ab7904dcb916d9d07f93fa97e2c3fc0a1285277d0ee2c3758bc68c4b8eaae4bebad9ae40b04c0c848ac38775515ff8927e938cd09ef92cec1a14960e359e78a0a3170a44a97982f92a5e97c6c473b018e420bfd5011b41f3d3d530f74dc91094e3d1604be75c395cf9e4e4534e6a307b20bbb982a038ec43aa296a8846576a473aaf87149e337b13028b4c6b86c08941e096ebe654e4634b97ad826fe6cce2f45d4893e2104e4ca9343ece9a67ca01fb43b4f48aa7d4ced02015c9ff4801e1286bbb7ae297331a5da48e6efd8f014f16511c19108d7be33c246b87fa0fe84626484776f0483a3887e3a15d9037134a59c2e3dba61bc072447650e373b1a5940ec5c2680e39af756e2e4c2128d6791032babca3dcd2041c54a7af991dcbb9335926cba7cb6864dd1e76a53b544526bdde61ec3077e179579 (by decide +kernel))))
    (@joinOK 247 248 249
    (@joinOK 247 247 248
    (singleOK 247 (testTri_ok 495 13 21 0x394d68e4424b10de9771790c0dfaa53c7b7afa89595dac5a4089abe9e52b8120157b5d9051cd53bb98132553128a027249cfb95f488b73aa10a8085e4467914baf6100eca331d9fd6f475a11a75c2ab8714a8a110dd3e56b6bbf6f11b1c37f781f2c1e6156850891332edbfcbce69fe64b2f0f3ea520789f945b68f838928f0fd34898b7f796757268d0e94dfbfdf78dcc4e61d95dbc7ebefa1acb66bfa87adaa12962326facde481a5cad0a942699bcebd3c885f85d6876ea87df78d8f95be507efcbf68ed27d16b39b2d1d3478fc717809f7855f766522512b9cffb41e0beeff13427289 (by decide +kernel)))
    (singleOK 248 (testTri_ok 497 593 32 0x387ad8ebb45b041cd3483cdc0752f0a2499a0ba7b87711a566ed9d5b936867fece19e46a0594a27dd47dba03d20036406590c83e7e9a7c2eedb3a9f2df7f3f03794e89ebe89efa776ae0b4d5aa952bdce5e2d26d1bb672dcd46702ce92979cb9f2d9cc4b02e638b23219e40a31b19357214639f64b666bc97191538ebfe3c056cd00fe76e9fffa6f14cf562d68903cbe60a53e41d4338f2c3a80b806f6d6b381aab8a81ebbc16d7ee6b6f10048e36598a0aa9d87dbfb504a2b1f29cfa0183b177bf5f09171b465e3bd327caf08a1b3960dddf67563e0acf11bb83653044c66465f1c39564c9a05ce63b282d88124657bd80217c716f024c3e74237051485c7b74c3117201a155fb98064f6b6267517f6ffe08a1a1f9a98ae0eec30544e7f66ba00e4f3e4695125703b94ff1d8e65e2f1ca95c0b599d35e6f8abe23c35cd74ef65a0bd7eaaea198c66dc25db737651dfe8bf592d5546103b442e3fa1216c202cf2cf85cd5e3be6c7479d4a56d39918159982801025437c1ba4d4b906bdc52e1cb08eaa56beb7a86519b102257ceeb56350cf431e15facb4115e99a5fdb15a69f212d1a5cc3781b12508f89da26ac7edb59ffab1b899bf72646fc05be1158517343f59de1dbc300ac98eeae54fc745339057e88749a9355e978e97235341c58d0a74dbc2e45131180cbb7ec7ccd578699fbc8ec91e949273f2e284ab33fd678a0b7bc78109ca0ed62fafdace1b65480d2d65dfc2545f188d75d658e6a1926353df8a34bcd7cb860203d9ed9bf2bfdee3621c77d4b6b56be83ea79884136 (by decide +kernel))))
    (singleOK 249 (testTri_ok 499 499 32 0x1 (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block16 : SpanOK 250 255 :=
  (@joinOK 250 252 255
    (@joinOK 250 251 252
    (@joinOK 250 250 251
    (singleOK 250 (testTri_ok 501 4889 39 0xacff0b2108134e5eacf0b71e50b71bd2126965e0dd8980e43256bdf38ca061ff3b5b4c091ce6ef13efbac372163cd7a5759672f43c4d62ed4850b923e4aef1fc1583e4d680745f682c7344a77bcd3d20c1eaa04daf2704c28bc0131fa5b07bd50787d3aecfbab77921eafae80fe828588a7d49810c6d0b3424f9d556ac285085b56cf9455143bdbab4a5a15040ac16f69b7fb580d42a1e171234b1a7f026e997e07feff387dc42d1bc5f2952a81219a2d2b752505e2594651c3aec8c3f5f66a1b370e41da954ef1ad5ccd4e16aed0331170ab5f5c6f47fd7502022e078a0eb5e8b3f748d22ae94996b9dd29faf0e8b7cbf7b40c42b306fb520f8020ac64270d4c64de114ef6bb74ddded3447866c76eabfb562320d7154a502993ee0183100c566e369eea8d54925b02b9e93cdd28917e9c200c90a8c018a05b4c9c8955d7de09cc391480bdf52a2854877ec6b8e7ecd16b609720ccbee6d7463deeb5a5379fe7b05fbc0a5fa0382fd7c06ca87717c7b39b35c6bb4ee35ae5959456ebabe0145cf50d74982ca3f702a776fe4a75bf31ed70086819cca1ce258fee55ec15e041d02dbc098952df1113b3f4ae5b360e46da579acfab202631446854ac9ebd35199ba75d6d1e77869ac589dc0356006482041a8d4d7f1da6ecb6736bce7e449fd0d51f90c971fdcb276e336a052ad8269976661c76276f42b935d9fe04a436815ac164e633010911ecd4bc32fa9e8e8c64e3e4d1bdea4919868245613d36cf837f5788ab8cd11ebbd455712d479e0f436a8d8e41bd79309c8a38d91193db608b45892376b5a09661c5ba429d1ca7bcba7d29f355f56db9d61ded90955797293b92954c9a2bfe718193089e4015060cbe5fe57564d20232cc61dd72fa7d6c8c2d9c52a64bc4d3be8b8b6fca6a42fe82fd93060b72a985b1f6dda18b75bde79896047a2d6da80a2c236bef7bdeff63388c9718522ba08227667dab416bc2007f9bb8cfe5c272e6af482f733f1d78f35603f1b44c6cd94b44c439311061652c82fddc427bb93e1dcbfff20b3b28e1b8412f7ce078f1d98601ac186627e75cade90e59 (by decide +kernel)))
    (singleOK 251 (testTri_ok 503 503 32 0x1f6 (by decide +kernel))))
    (singleOK 252 (testTri_ok 505 389 31 0xab3d74946c053e1d8e43cc38568bb7c61e0136466786d7513b15363d310bb45663694daf185b962aef3e5d9bd242a9ef7c00226efa3ef767d4ca6526621d111659d40102badc424b29d08f43b735db6ff337dae7a0909b04913fe2618c51732332ffdcb094ca0e88155284ad672b4fcd24892681598a6c40af7f1047f144e5bd16aca453b42b0b02652bdddcb61516634730ba05ef1e893778a298ddc2543da78cc5eb1863e81026225f438897fcd17c6acdc8a1198c638e079082a19f8ac81f72783470e298bf1185c1ad669c91cd1abc0ac25dc39fd374f948bb1f43488ea18708b1646a7505bcb597c3adcd2188eee25c8d559b2b5554ea10fe34d653a2e79bee283d0a9326193cdfaa70da4c9cd45f9c5f60be5892cbca2f7fe575f83dff600ac9c540e6b1afeb62dba62806be9d15cb6c32f32b10844ba4e4d4e9cc759d799d7be0eb81560c5070cb50c0c855578eba476a490655c14247487c5bb92ccf2a4f1d4aeea299ec51dd19fd78dd73d8ad97c6fe8aaa8ad1650febefd97960583478f0b9a49ada9aa83641d657a4dd5658c31529df1a584cc7ec10bff5a6d51a40e463450e49fbdc67dcd6dcd8ba0550f92f8cc596fdaf0f6c4b4d8d31378cde452fed40f56f35a208bf0db4473669af82a617f1b2b85dc1b55a05ad77989accd2c8b95d35a85fd48d0d11395c9aa27ee9bee5ca8e41af94851bdac9b71369667abce8be8aec688c7bdb0ed2697e294563ddad092c89328f87bc9c19bee767 (by decide +kernel))))
    (@joinOK 253 254 255
    (@joinOK 253 253 254
    (singleOK 253 (testTri_ok 507 4049 38 0x318bdf553db7f3dc19b971749d0d8b0fbc3b1a5810e5f1ec2b167afd8a195534003ca721bd871f2a583aabb5f82732b7c2c11c046791b50835e51dee03bc3e8d406ae294a6863f814ea8ec3168256d99fd4a753ccc71db151bcb3f376ccb760ba44cb4eb6ce6bb6705191503d7b1da951708f715742d7847b70d4ab9ca0ca1e6ac98e073bb4de613a3ba9ee0ff1be5178b251a7c12c94a98fece1edf2e5d16334de3d118cf7f51f96da467c7dfb0be5a2b1f2ddb4f0f0dd785212b8cbf56b956e2aae7598bb7734395d0c386615d9a69818e15f63d545c2d0ad1b45730b5bd78b07c35fe1f8b7ff8054bc4a50aa6d240ff60820d2ec53a0e7ed849fd2a5f1cda5eb8a96bd56fecd4838fa939576f17c044d5b755c2d9b466ce63bdd94c136ae20fdb297ed558cd43b36b0caf8b765b7da132ed5c6574caa0e7f29e650f5073ef595fceac2be0fa9677a1324b73667e11d4373a4cd5f5888512727fbbc931547606d4e95bbf4dc39a4d9e976df072068169fcf3f11e9bccf6d5a48ffb65595a0aa94ca30dfea3f94eb1eaa557d9d7e4db58cdabfd293869b01a8b7e7281f5ea6e44e133fd0e1958c6a16cc6066c2b5257e662a5afc0345d4677ed1ec8ed343905fabbab0d60da7be65193cd855ea475cb71b45954511277c9278d23a7c09894dffd8e6014bcfdd5e367543d008150fe7e2f84ca425b91e9b3f861357c4785b0f1c583ee080125cf8ed2d21799e7fa9ce65886853cfc0fd0777b440548cfd9232be8bda4e45598aff53d4c552025e6db0a05c5e9d3179465b9b81bc790010128380f77014144d0d196cfe37e399ab55ec09f7d486207974d63a3dc53ecd60f2ad2b5ea7123bbafadfddf594af464c2a47790b0bb7d160efd9f5a659f858ea4b6a74ca27f235cd7a8a7b7489be9aa507e55db2ff2e549dfb65befb61ddcd35ed1095a6b67cf9a74784f1b78d876dc7767479f0727489f3bec92dce23bb4f191c02e3bcb765e15301212e1be662bb96d2b805b718dbf75d264a665815f446d08e2ebb413707f9f7c53c3ba55074c20bf6207eb803b2aea8e52f (by decide +kernel)))
    (singleOK 254 (testTri_ok 509 509 32 0xd0 (by decide +kernel))))
    (singleOK 255 (testTri_ok 511 2011 36 0x9aa151084ed27ce3ba94a9eb52b8f55a050e4a39960d8a0e205882bd4b6f0037b61c823d72e1ee2446c089c7fb3a253c78234e05a1ac847f487bba0397722e96180fb2d4a5793be13414f55eced01e7768377c076eab49081aa23d5e9c53fdd990f218a948ceb8cccd70f1343f2c1d9d3da935fd6fda105af14392dc089dd5fa902e75c8752c6115b4cb505b94e279d861059be875b1608ae4ac6ad148de20939c451dfca4bf2ac76d498f9c1a6dd67b546cb57b65291cc8e7d8469edb9e8d7db1eef78760aa0877a5d8cc9f5df019c67cd646b3ce72f8d00fbf0851216892f58e598eab4d8551c7d321621243d21fd22a468c7c1f8f06a7fb63500ec0d4318e4cc8f2cb1233e71a2add996a2f37d3a5636c5db968139b1d17242bbda047cabcb9b7cd53b8c0bbaed062c045fc924ea77951da279dbffceb4a914b0c79010efd47472bdeddd40ea6aa6adde3a73a527d9b825fc8b752fe6cf00d00630c576632e14a58d23f990ec91a574fb84ac2b64c971f83763a878be545e39c6db82f9f95b1570e1ed553aca63845cfdb22dac29bac26241cc0bbd1691fa15423f97b592a067cdeabd79670989934b21027cc9424bcaa156aa0d9807d18f3f4873a86fb92b5b8a7279705a57ffdedd7bc488e78f4ed7c603c760f99216724667fb2139dc4957a21c49a2a8a34b6afdcd640b2ae2acd577cf8e3eab12de8d36d226928f762cf74066bb1d6f6d15ce72d61e04450de83e87c0144b53b090aee47b245c761308c51409a01327458987baac51e0a542b62be059ae7afcd802d9239e54051f6a1e1eb649ac1a318b253160e706d8c81ad167e42ad16d70c88cfb34c959b3c666e76a9d8d16f88c6b1c227afe895f03ae8f64b380c55a7fb223b99eca0e558d5c2f678a6fc5281959aa527cd9090ba23a8eab1c6045ac6c62e9a143d731843ef14251b02eb6c18d8c1a0f4895157fc16db422fbaa3791fd0276a7d577e13 (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block17 : SpanOK 256 261 :=
  (@joinOK 256 258 261
    (@joinOK 256 257 258
    (@joinOK 256 256 257
    (singleOK 256 (testTri_ok 513 9199 40 0x78860fbfa3795901702800c9d632207f3833f520b87410766b73002849528ad07a071b480dfd7ea2594fd3329804ee716b772380729db5692168a1a54a24968f06f647c54cf2065c656231eab7e43eecceb1b0e560d8ba72fa5263cf58f2e6b219c075f13ee1dbe01ab11967c8c3063001934f35ee7c1bc4c999e159d947038fead740e0d3963883acca5779c29701c828183b5e4eb89a038fe6c510b3b59629dc649b024261f53fec1cdee4d7c5964bee0ff8fb8d4aceeee86aeb20b7e1400a3fd069f764e45e93a8b7c80c1c3f1c729dbe8843319ef8363564692ab37dad3adddc9dac34ed56eeadfe53103a7b59d60974111929ca3716bce21ca41cde78a1224e04feec07e8478d400fc36480965d0fe4fc25cbe55dfe01251c22f89d36ca7792749457139a9d28af4a1e65d308cfe1e069e8df1abd32b0315ea2a8590eae5bc9573c2d3d7f3efcca4acbb92c35d179e4b09760b6416a8ee56c8a75d010acf9eb12d01a144efff24eaf7b5283639ff17373b1239e26de5c854d62f0a69b3dcbb85f98218231120675c7c55e2687ecde45dfbc5e0657e9b2cf98c646438214eb47c8029be86dee08aa02657b7f9ebe611896fe325b486f7e6ab37904ac61a28ed9414d80c540f9b28f19876c5c67b38c069360deb9c67d1fe0eedb238cec4d9b7b7fc461a28a8dbba04cb9a1d7b90f7afad92c5980a92b749b8f0377796c5f9eb8c77cb00470e4548ec19635f3929a203618514b08dcb234bbe8b55cc70dce04eb260048d6e3a2813e3c0297c0ae9a088a49e14c7a02ad6ca5bcac958f175aa0d7ae4d7d6f2ba14ff5a89a5248109419f95ef5823de7b8cb16e91bdc8ad607ca030e051f393d57149b7d6a07dd9671d5bce76f8195f9a6a6c2420310d22c71a79a9d9ef390a60f67c288db4fba3a22ddaf6627c23974d5a73721080e10a4ebb8550e37efb7feb6d2d8845e69b447044cec9675d3c9e412128961fc959bd6bf1ebe85a20150a5fd9394d8268d70bc0587016086773cc3fd884c18d544d55646e323d39686aa9699ab5495df5035f6b760ca30a4b4c0001847a22f094a09a51ee3e05387c77398822254675e5eba579e509d4b1bc2118503f58fb874e9ef91cf167329a813b0c0bd64dce8d4ea18adbae23035662adb8cf89a4edb028e1334e1bfa6ece65952951d9dd9cf0c (by decide +kernel)))
    (singleOK 257 (testTri_ok 515 4889 39 0xa14fafc907cb08d1bd30b37459f8d207d41936f5e03ee0a81082410c42eaca0b19bad23c281cceef1a8fdfbbafcce8389427f131629fad04111f8f3057b16ee9995efd0b9f134d4234e0e52c155afbd6b67132f3c81979c44f32522abc42579f8f419101a8ff2bdf8b52c8c4929cc03b0b08422eddb938c2b708c86d417ccdfbd19cdc5a746156e9597ccd630115678260d988183d257d51133ba38c022c9338215703dcffd29a60fbc8c0e0423dd906aebd8722439f1fc0d3f37e69416560d533d8523bf22067f46598f64134b43e676c94616e79edcb368abf3e11a1c0de5bc4020d378d26e27a1a51ad8ea97a1d262ef8de6521a2bcecee9bbacf14843f767dd0f80625635e601ea53b9d3d2f99886865954344d09d9a8253e731f961d0dd6f7210326229cf7fd3bd543b3c89d107f1ab4448527b05bea157e455bc3aebe515781d9591981a93014ff4f6d8b76f85ab122abe0f124cb846083320a5cf503c13388d0a79f05a1ebb84fb03f57526e2f8a32da493177edf0ea4e168087f4f0ed11472ec19c665a57ea30db276ef00ed6851adaada2f84623c6853e32dc6024fda086b4357cc5e9006756688341b2035fab14390fa661a3872c5a536c9e5d49d83bca2e76a4e42fe0e2bffdf6eadcea81dc18f67cd8dfdbe78f4c3a9b650ca60486c1057c89d8edc4ed1de98942a0d2bb35d4c8f97e3d969c05439980295ba8ab80457dc71def34c7de975030af84c38fcbf159c4461f5a01c4c24abb139307145ab6844aa1ea5ea614742d1c28048b1c79f6d3f079488e1e054da5cb53e8f92a016d2b9d38809802e7376d6490043db57940e238443c6493b1cc63b6fa60cf2f3fe70e7addb96c246340293c93e410298d5d7b390c8e6c8c41c85ecc5e881e1ec2bb3a8053bbf2364f34a9a6d061ce1a432beb6dfd4bb56d8b96bb9784eb1b3be69ca4e2f6bf078825cb3780bb9e24ec7cee27f353216feaf0b55ec13e2151639d6f78d48bb083a650448b51450ff58036f4613195f6fde17250b606e79536ca3695ca9fc60535e0d6d8c2fb4e54493b29f9b183b98a9521a84884a80310eebe667ce390a0c73e0e577371775aedabcb0c1966461 (by decide +kernel))))
    (singleOK 258 (testTri_ok 517 4391 38 0x93ea4e66f18b703cba2a8caef937c5a1616566e826d579af367b9b8001f6b42680700d3a3d10cfa8ff261f068e73c75f30c5753d59214cde6ee15d6a5dd0ab082cdcc71b226869c604f99fa6657ce6beb3dda771f4ea545316f16d13b33004ba549c0b29b04c519eea65cbf441ff1491451a7fac5ec8b50ad3e8b63909ab573046717fae38ef2a8c8f66c58c2da506290a117b30cd1b0051efe2a62ddd0a918649fa24aae3217109dfc420c54efcc60a8f08b37d5ddb5987b736d754bc1197a92415ada98a57faaa502ac937e4cb92cc11edda7f1306c4b122074d454012d8ceaa8037c7962244cad320de313745dc4e3804f106fed9e896af67115ba6f080f9a291dc993d5dbe7055d84d1f981495fdcfda9a5365eb532a81b9213b9caa8aebbd6a5fd5b1ab077fcba2f35433433a25731b0be93d98f3c6a4530e5e0e449a0b7da1e435b4c70960bdc2091447a8144ae2f7a134d0e622d3fcfcb047b7974669a5b0c2f510dce41b1dc1207985fbe01e695f68b6f2ebbe2204785f6955b20805432c904829f65d154417147fab21f64a801e8770859ab4dc5b01aa0a222d579bf33b2a226c4fa41ba302a6e84b676e99efd713f479888092d8109a453ecb00bc7e3007f62c992b9e014aa1b0270907c2a9a66b0c1a6bfa042777e56d3cddb53ef6b226fdf597a5d04f67f049045d2e501d620f56a82b00c69ca5d2e8dfe42aaf541e93fbc5c52f5008e69d33d83c89b8f108b5747b53602693723ada1e42f45655ee7ae4704d948483b0955cc6c300e1d913f32b10636c9942fbc341eef8a1e74db2c3c2274a8b1dfd16c2d507c3ec7391a80a424384c297c9d3ec31ca4a4c5a433b16201eedd3be19cf6e19947ec7a311c6600530753f9704703940b4bc6e52d3d1c9816e0efac98c4357a551043f8b21fba081cf7ffa1c5b1fcd7df6a10ea2f1c021ec44cb0538fee27ea738b509188d13de28fdf69929ec816e94877041291c394cfd05606b83c8b0674b838b266a9d093319cb81ee6042c3a7c5b37619ae20e7faa3e30131df458060bf2669256fe8723b3785c74d540a793bebde18019ab2f172752367c74e0c01cc8e45cd (by decide +kernel))))
    (@joinOK 259 260 261
    (@joinOK 259 259 260
    (singleOK 259 (testTri_ok 519 14629 42 0x11d42b0437c0bc48cad33a8d22e8fa759e0a37bc84673131f414c0f096043bfa00d93a84be1391c57c1f87950e2844ce1b640f2425ef9807952c04dcf9448fca623c3ea8d45a02a129aa874123b0a0fb5a735cd8a2fef6e3064cff583f9c806441128e41583c927de8b70b2bf98ea82167cc08f08a2ff16968804f0012aa02d40b2ce55db70dae3f0b2d2cb12abe3f1b2b20b96c7cf76897e41551b8abd1aa4fa5b0783cdf704e67a499e1f61f8590c6f4068748756a85229a5d63d5b4fd09864d232dc9eedbf6a16c75cd5d63ce2139f6bcc456183bb8cbfabba7dca6aa2d0bea524ddf680b57977b7c930237b0018d9b3d5fd6d1a477c39a4055d5297a5dc4b4440fcfadb587f007496624379960199fa84bfb3f885963921ab6c0a9c28050441361ce2e0921c910543bf5ddddface17ec62e2be5b2c4bd52713dba83318a2f176079a7b2121880e86c5a272041c670201e89425f0b8d1ca87e2e49351dacb77b073f438d29575ab1fb27faf3be37c538697f31f6cda3af8c71c6b600d6c210cc28cbc1c074b659c0fd5b5ea181cbb547f4db55810e81d5a0b0da012574254bf1ebd5daae6e56f22f9f19c2cebd6dfb0b7b643affaac86bc73850e2beba496a2ea7017c17ea15a685d330b983d141c31e229560cf235815037827bb546206beef175f8240c7049cd3ef3589f3799bfddff32f90867da984bc5cdc735ee836b08ab4b644bf7d0cb18a0250e865e88a091b8c2c36ae1e89c6f6587fb6fc47d43989730b1bce66e3d966067978602e1bbc0082bed588cb6c133e4b11385840e7240b42a34f2ed9899fbaad9c49feb302bff674ee2487383f61a84e2d083252d93ecef5f407574d04a43a6b86584d858750dfaed8b0bb2e0c3b4b24f98163f36d89f4d4fafbe97c60628532aee49873bb32ed6eadaa8a59a01b0669a6a35ee0f73d682af1149697059d320a53167d1eb422c757d7835124dcf3d4485b330042b95f5ec62a5940195e67440e8a9a0713367b23c269cb471db401ec2ea26410201d6d3a70eaf2573c3c4f61308c23ee40e4c34828006a687718b1609b68fcd736cbf69dea5b3b709d78c114fe49cc3b72e9c9bfae16c65b7c3f6a6e36b66b816b4febbfa364a7cca99f083a527046743e64986ff8477bc6cf5f567eab4c5a0b27d824d5bb29e7df08851fb3d17bb571488260e50247e6a86026878617349071256ed12269c4942e28c640a9b8b53f48ac8794dc12b42194581a777f1b1a523cd2a06d37d (by decide +kernel)))
    (singleOK 260 (testTri_ok 521 521 32 0xeb (by decide +kernel))))
    (singleOK 261 (testTri_ok 523 523 32 0x20a (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block18 : SpanOK 262 267 :=
  (@joinOK 262 264 267
    (@joinOK 262 263 264
    (@joinOK 262 262 263
    (singleOK 262 (testTri_ok 525 13963 42 0x1967673ebff1cfd04d674ea4f53e00120bdb093e0253e7bb0612aae60df14c7a58ff5eba9e5a81acbc7b13de1e74bae18aeac15006a8f51bc3c420b4783a3e523cce29ba90af40e70d852ba7b7654790cf2e352a8c396cf9f7c34dac51072e00dd3f1b9445b372376fae7567cfb5f7717435b7431fadc7a4beb75b4fb90ebe5015e1d7c0f9a9c9eb0d4dc2876950352aa83b151b884805e37707f6b50a896ecfd16c9063338541f48fd7ba47345ea4ab263a1e25d5e374ba8a57094912a9a9dadf326279ad80f6042fa483c2356d1f44f3760413f641462de2c8290e89874367b12688f2d514cb765ab2adcdb0213ee6d86923271583f271d2c322abef4bd57339a69a1708348780683c6e21425f92d3c6c5f8fcb6625affd85fe2e2e695805b3560f2da74d014e3328bdc3fd3e9673eec21466afddca48763afc0d9c7811a18f8638ebb7901f93ffff3b21b60a5982744394908df2293fa34e98990f4e682423d8c533d16ea6805546f8783ef5ed45f42adccbbc3cf86fffbffcd9d781fdaa8197218143c0fd6a898662f590f06e2e928a6df0398101372c3ae2d6a2522e77abcda3f2c638e438e3e0a7cc50c92aa51243a79fe683f5d9acf5420324ed40b989d063dd1262b721023b0a6859c43da1fca95600f519583b4fd8f06f7db04af748948d6c93ac76991dc7ef05f1d81f257297095194139f934bad16da7076bdfe26e1cf50429b555d43f5516a78021c7d127f03f502a91f4abdb274bf5d53bd0e02ac7fdffba3b4d5e3f2cc20b6dfbb21101753ecf4985937e0a6e6119cf16062b28e66fac95a50abed4962b424bf86cc5e501b679f23228cbe00498f2b855c4e6d8b06e61cbde96463b31f2d5f92e722086cb79b1eaed2717a1cc81f675da6d2e2c8866c6cfdbcce7a52679dca58e455e5060f1dff3670be7e5ae945d3f49cdaf18a482341881dcec6c7b3c38cdfacb9a944e6198569db894ee4ddc3db6968a98bc98e81daf347bdaac4d1017ae32e401ee7459e7cbb134795495fa7652cb1d37a0c9ca4c52521774af96aef1ec3e2335a576f8def418128bdee73867ef5c9f0cbf6ffae5c7fce22ac61518c4b4147af81041499cf46c6a9e9e771f05302c23559e41cde898e40f8c47fa4da6ffc53850e264284d766f5bc006e124f7ebf916a2b096ffe5e70ddbfa6df6ca8807d1149151ae8b3244567d6a25671e0d36734aaf8d56156d5eb9d1e88b04b8eab88c9c5d9621bd136afa7e289aa5be4dfa442b5bb71d909092cd352e (by decide +kernel)))
    (singleOK 263 (testTri_ok 527 181 29 0xb5c22121611e2605212493468cf8915b81ca63a1325b0bb158eee54824c43c49e842b2c4c3c7635dfa31c06cccfbfcaa3c3eaceb4215a43a6f1bbdedc7f7d198c048d9b6278cb07b1e7da1038766ac15b3bd54a31705903a9c4e005a41b95ba0d3f04136aefddcc53cbf122b054d3d55ccc14e3de3fdf0cd57a8494e415d8b466976e26fe56adc9a46539d2ed3c2452e5b99f43addb8be785e0bd118e603b561f75283a721ffed48b234f40bf6c5263f9d493673ae21ab7e32b68fce6d2ee29c0732ed3bb8c7c817d69be8d2b1c7da4b1af0a0266927e74fe01cdb0cb265d869ebaf608e9e3150c421eb3894438cb7673df079b31998078502dcc9913c9c2d6a6bfa4ae4218f51a4d29e00923679167f36f0d31169a9f38496becca4b7bf6eb3e566d17e26238aff1a0d50f48fbc409eefe58df1d7c55da4bf4d916682e8e21e5ab24362d678b690bd08e341b6bc840cb922f84b33d0fe43932e07a55c5d24ba247084cff6180254616cf73392ab1f108385626ecccc95e4eb815b5ba4a513e691e2e08b190a59313612cfa185e59c8f41a8085640d5de9ae2609acde318d24cadd816db660f4d9db7f0a890ec96480b814c2bba422a5ef647a0610cc9e12abebb6099f8c3e5b03f7e674d21ef6abc9c522700d17e71f79c5b8e76d7082e458009d18a24bcd1705411c50cb13a33 (by decide +kernel))))
    (singleOK 264 (testTri_ok 529 1721 36 0x43175cbbbc74d64d880251ed2f69b3bdcbecdc09e9c81106170e6b2ab491cc25307b8d399d9342f5c448cab7ebd58f8c77707db38457649ee744d1185c3ac54b910e1093e2ee096cffb7c576ae37136e187e0cd0f8e62045b09a7753b19e4caf65eda4a3582cffd01dc0b63874d29ec82be3f5085eb8c087f2a07edf0a2f8de579dacc16469ea993c604d2c9f71239a235691857d6698202c52ff7a4486f6b52302d2669aeafd5b6279ecf6c91e619958611f1d4619b6f4c3b2d7400cb98a700918e323989166242fcff07941bcad0488b4f4e61eb40c25b9e657801285c33d1cd2f799846d609b88b45b45a5e35dcc2a6482f1df8e8bb836f2e37e4f87fc371e8963156cd69683d08142d3fa81983cab34e71381957d3645ee7e1b519bf6eb1c4969269fff9f1ae1977ae7200e03377d4e46592ceffbaf34553ea7e18407729c527c1c42b540b697760218a9cc1681b76519d57d576e4879cd53d3471e382c1d7628145ec1a2d2701b00a4ead6064970ea0eab2bf6d2a6fb4840391cbfd1f4eefb26519ae7837a3828689ee1e2e7c56c0ce7b05ad662d777fffba035b98853c55d1fa66b39b2c5563db3d5920a54c281755dc5813b6612d0ab98858dc1a606f643f531a86f8e1ee29eb55e021d52ec051cd82a65039a684708abba3f4c204d235a82cafae886e34780389f8da41f7a6f1fcf3f667de40d2a0f602d41d191602c853b77670c883e104da2da27b4453a220690b67bb591603b090d93f35b7b3e3a2636d150b45dbeab60f1eb7a7d84b3a8aad832c55da78b8c59a295651241773e7a48edfcdcc94e3f61de95713b566ebe34db390a6e54aaf8828a695b14ad3117d62441c44112a70fb2301f5210fc10b53d1eecad23af1e19a0f0b4beaf81321487564eec5f130c0f21321cd16ecd6c7fb1c4579ca5078824c777ce12caea276202db6f05483016d65ce0ec51aea35e22879ae2f8a63a14428339459e716e64fbccbeef689d51f (by decide +kernel))))
    (@joinOK 265 266 267
    (@joinOK 265 265 266
    (singleOK 265 (testTri_ok 531 5303 39 0x15a092f27b5fd30a4c6abcb4fad4dd9cb233239456ccb9fff4c65db976e3658c8176ad918c4ba18f165d6d15c8f99cef78ddc67e1f454e60a3598ff0550e6eb1453779064401ca2da88da57fe56a8ad503a500d0b60bf2d5b49defc0e1e1d18ffbb5961d53e5537605e9a65455f768ac45e458d2c2cbb0366f93ef3031348518b6984ea4892e6ee38521d96980b725cec8806ba38a0592de55e1844c26a105a05c1dd88ac9bf0cbdf7f0aa354f9e2c05b118344d24d97089593c1b9cd4e25d133ea34193140e16eddba14b9807dfe1c35579d2073d469d36edca24a162e8a88d387bd5862ff6330c54b9872bebb6c064c889f543f50f10df016e431d5702b35d33a7527c6ba9336f13ec2c196cb5ecb8e6b4128f423911d420aa4049017580331847f8b7789193986dc8c57b19a4e9fbd745ed7f84cbc9bb46abeac0c976fa02c9dd2c168afd4a999706e23768bb4624baba2a31a3174b503471432b701f4564adb2913983c9b1e7d5a6a357edbb12717b4aa875183db3b57b7c65cd1f1265f22a465d667348e5c18a7fac0068b9ae215b8a19a6b52ff7bc4132e2695624fa7328034148b299ebb4adfad5042480cbdc72113a23bb1b4a4ae1556ddce087ce13894ab68104a6516b0bdb854a7fc4f131328cb87b458cfcea09345267abca9f39224b63b0b3c5189257c4685b53f39bb0005b0132ae46ccfd143364c6bdf36c97d484d6023d77ce08ca8a70900076fd86eba2de8052140937ba333d6791169ef3803cdebd7fb145832052e16407712bfcdb95b570b0e5491103dbd2adf57136a419e2069be7693653185b8307a928d10534f697d346536a4df8bc43f517169b94e16820f04f6faa6802b82b9c2b78f4e5b0d07d018ea922f85a3b49fca4ae4471c388652b2855c750a6416fbe221482e50bc5fac675c65848591bbaaa92cda5de58f14db5a0f3244729c32a347c6350e936e3250fdb6eb484770342593dcc9ee5905b46263c17141bc3408b1524e34e1921d1911c8fbd97937a271128bc1bf13d13037485b9c4ea1b12503b1810e9a3e11e3f1324b62ddbc9793ada841eeff90cbc584cbe7751ba6fb335ed38d15719699252fdc5cc7100ba76dc6369d5603f50679c96455f5c8b241e6d7e72b509b32c6535a57b45a (by decide +kernel)))
    (singleOK 266 (testTri_ok 533 83 27 0x27e2aca03dbb6d802d83c4f9f100e284e19d19ed6022460c5057d995b50e64cff63f16ff7d2b8ffb917f145426f27855d8656a0b1fdb7c57948ba9c277fe978b277b3a80f1cba876050383059ab6b82f9a7a3d447a11805eeeb8c46323ee9b9d12af55ecbad2bf4ee0cac4e5ce84f7552cad72c7649b13bb9b6da449de6314a26af41b28e584e8fd1a2dfbfa49341572131eae43dc55a3a78f33542de335af3c5ab19773a25d7ed10bba499abfe1a01c4db8e615fe72f27cbf8400a85ad904bef09f9b105b383d8904ba28a9ca89c24437b3fce01dec15c36a2de4d40c7fab60ae42d805333070673475e5d65ba3c01deae4491f6b8a476277b8cf30b2f3a452218607d023a14726ad3cedd670f6d5d1a22b9dcd1a1f7864451ce9f7de32afe8eb14eb0784ad2bd995d413d2fc5f5a7e3f47ed3d3792af5b5f8d8b9dec2ab0488d369d81e2190704daffd8a419a9cb501e2da0e62441a419cd1c5198ad41380909c1003da1333f8debbc6d2ec367cbbada5eb8097a7517ee0fe8bed10a9f696a671893548026bc99ddbfdd98ce63fe5e86b1265cf627ba134a3e72c325ca7232df5000b054438a8c8e (by decide +kernel))))
    (singleOK 267 (testTri_ok 535 9029 40 0x31d82a976cb72538cea72eb12990b85ef6bbcca2fd82192d16b10669e6bbedd9542514fc6dadf938eb48e4864bac594195fd77b10289af6939cc9ab669c055718c856a37147f59f58c030a7388a6be89d641feea9acd05a183ac5adb06f5f76f4b3f431383c197184a1ff39c9447cca9a8d2a487ea6ef70c70224d768f96991dedf091ee2bfba47da37ba7fa7017991d91cd8fde6e4e2bad922780dc590238ea2dd5f7d8f8eaa0a58e525f6d46a07cd02d8c2d22f3ed9f55de0f51c3089d5abc59904fc0c2b0b269f3cc59698aa1b5187c2a5e45b2ba81cd9d2e2c3d3b229128b1737dede369b12ea6ffaa7244d4f905ef312d3813b20683acd91bc0c071d18be0b2560ad0e6f04292efc702ec0b6d84937f41b4f948150fe130dd429de229e1ae9900f8ed9fd5d10eb838ce1cc88ccde0c4eb0922ab56716eacb6be3f7d8540769fce567514269b61310f74d9d34a6b002605689c0e9e56692e24283ebea5ce231382b79f3ec507171c3d82bfb3dadb1acae519fcde9c24164648891b1eb285742219edecac72bb71d1dd07c11a42986b1a40eaa57863a17629b1498bba54262f4be3bb6229dfdb5f7d4a9928912224a541457c5ba8467348e57b64fd7a25dc5ba21288aea3896408af82410f61617770612826992ddb994769353bd9b4ebf3797f777cb177932dc89684fc846b0db63e1e88ba587dad3e8bf4465fcd987a60e4122f8f52a10fb016ca9f0cc5988a6b341a0eb1ffa1240fbaaad82fd239c58545212b3fa9fa819c7fd83bd956e9e923bec2cbb12c1d76af04e2a47e734dce388e3fba051e150a3ef8b0007cfedf0ac0140a94c36356e4f0304c4eae055d84152610d61e4ddc7df4bbe6f4123a43445afa03ce7c061390f5647ada27f073c48f06f6b58af5cc723820b087d857bfb3cab31bb5f3798e0ef52ec4907d2a54dcbc4f3089788f46ec321a57ccd59054cb3e2984815fa0b0a4368b6b191f3bfafedd48dc781140313cdbea8cc41cc8ecb870071f2e8bd1adbebcb96635fb5890614a295a15fdd42bf36b12eff5870c287c33c70e3f9da72a2fe0c4591c94461c319aa0680ec7012a712d9876665eb0e9f3519a6513ded63315a49482de2d5e27b057f10e6d423974fb695a75fa972ef40f09dee2dd8131dcf169f97d0962f4299c04b4a39042b211baec115ee6801c9d7ce6a6b173bec13b7cb5ecf5dbd28d861b564a244e3051aea8779ec1d3149c869e (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block19 : SpanOK 268 273 :=
  (@joinOK 268 270 273
    (@joinOK 268 269 270
    (@joinOK 268 268 269
    (singleOK 268 (testTri_ok 537 7369 40 0xf7401a5c80cb79a3bd03b0205f06719258e6e9bc90ade6ec672c34e05fad1d22847e051e7fe5ea053c1b768cc4097949aceb4f961e0a4d637aed3ce127f209a16c9761fac4af3e54710d46163345441725c904b41d4406e965216b5a9fa88089f22ea3fef1dcb1127fa76f9cf23fa546826376a2bdf03b8ff3bc3612a926eecc0701877cd64b3ba59a137bea9557dfc0be7cf6afffed393a23d35a7c2340cd172d151cb96823d9d6760acb01a1634afcf86ada71f10919f118939f453b3fdda32993503afa8d848604e6e7902691e13ad7cef6d144f65c8dae915ba5f41922761237af176e3677e98f3ac0e9ebf287cc65f52e3b045915b6564d408aef46da7b6743338e07baef3c4bbc74d1ca0709e87ad250ef269073ef2a3ebe1cfe88643e5a647c8621fd4b4af0cb942001381a1b392a38c7e606110163d3f6bb44dddbdcd3359ffb277a29fe808e06724e9fce2e935a1a0d5599650d317896949dc42f57f93df10f8b173d5b21aace71f42f8c934ba958555c9783f71619510f2b0b3a1b82df430ed5e010276db3c07c86ed642c52df16041f9c82a2b1ffeca93baabdd1fb7a3262a1839afd23bc3234c8cebe801ed1a2c6c0bd6ac81076da3e36e29395ed909545550c1b9730519f43165381e3a2eb7ca924b7509a344f7b8bbbeb674b4d6a472f6da86296aaa0c283bd1f2da449556c23b5bb02d3c26ef1c78155cd37b166fde0a538b79ad6ba3b55c847e1ba91e91de5a6d386ae7b605f709b5dad79342220506b67e2839f5989e02d294d8a850d934f492d41406e613c6c9def2213aa73f1df709f52855114b375a87489edb13426dd2e409b2bc1e096bb0392068116d8f51133df1ac7ed0021c73c0b378c3edc1be3c7895c9a46196492578ade3f5b819d680fd4afba565b9ddf624615b8d035f72d891384fb7432a0509855688bc77c52a10303cd120088f9af020f5b9456074eb4689d9d815afd63eca5ead7895b4ea8e23074f5c024ec5f747db331904f31e8ed4b0e64e948a981201bb39c6a7af13af7e1fc43a8a2d807ec4bcf366865f0f430c3c5c11e4430d0dbc17e1d0fde1a61a242687a8830284b8e3136b466a5bd6d8a2834efa66ee4949c597edea617bd2c6d7754d5f46e877f06f2efa073f21aa3b16fe02e0bbfc159baa05c0d3c8523a1770346e04f0bb4c8e311c24b7a68193ba889312348ab23b1b8abe5 (by decide +kernel)))
    (singleOK 269 (testTri_ok 539 269 30 0x2a8c2e96ab6fec2fecf2e477e96d8b2de15f536c3ed7054d5cbc24020b797957b5282c26e7109d180fab4ece5ebe4ef245f38051f06254e3ef7a1d6c8871980210e19913386ad152f5f862c2b508f1d51c787331520288acac76889bdb8768750aaaa6edff6b2b8baf09a9829753079cb0d1d0e3b6855c0162523e9b883c7c3bd2f3d6207b9170d97db1cbac6b0695e9b85b4a87fa1aa0fda7b5716bb17c27e665e4e6d74bc22128f6b776b829a64aaabbccc6cdaeea0ca6183a18a22a40ee5fd39963c070181010aa661297f9be634a8d3f746eec51f092fed8abfc1151ac2d456de83c23c26aa484afcaa401a802c455eb48bd99b11768ca4cc551ebfa89236855bdedce10036cb03e36f8701b56f6c5e11185724873111f1fb4477898e5cedbbdf7647cabf2e0e71ba88e3cb411696d911f899b157238301a3ae483b84e8cf1b7117b0f695f00111ea950f212ae0aa94f5c0ad287cb7f8a16368f60dd04cc835223591f3deb41795d69400493c98bf5b0fa031ac9701c52c76505629cdcbb515856c282837b82d1962635f8c557b6f7a6ac515aac6dc4ee8fe17bef694640c89857ab07f96e5b45af146796ab3d3c801378058f5b154a15ebb142b58e557abd197298e5474134ae82dd4fd2d3948d79be7c519b00a8aafaf8a7e1123b281dced9b181265f7d6f4c36b2509fa273e3a611e0342512bf3c42ae15489b65d090e389795976bf16e5da7357e24f5213f928ccd7c36a3edd6c7631804b41735b2 (by decide +kernel))))
    (singleOK 270 (testTri_ok 541 541 32 0x34 (by decide +kernel))))
    (@joinOK 271 272 273
    (@joinOK 271 271 272
    (singleOK 271 (testTri_ok 543 2371 37 0x7005305d3ee33b22d83b8f527b5c1c3454278af048b8eee0314e49a527564a30db087966c0e3324e09f510810523e4555cae83da0bf2b13883b33caf48349eacda5d24c9dbd9037ed08fef98c33ad0db9bc86ff6e1a82beac42afe0c2d7ce7d5cddbbcd3944c743a91a2a07b04c232e34cd6d3612dadb68d3ca6c6fe22d2571f5c700bc6dbcf8aa7e0686ab525b20112abf924ce0f6bc197798a95daf8f09f601a36f94e534424f847f304b1b2781bb130b4811e08e0938da7da123a8366b6a28f1871ac5e213a7bfd2255db211e6a5d9c43167b73f254deedda069eb1873fb5f63910551af3000b9c333ef45411cdbeca9964aae982645ef04fb40892debeb311599a3b066485e675458b73d59a4a6e288133af169a15770cc03a5df43d0427d91a2e0983c411981ff5c52c5e4036023bab11177ba0a21b8afe16bde1ee9ff557e41e6f0a605d9115ca1ce5a5b24bf909b35553b0608d40cc3293b5d91b722f02f4e36615103e0af3b47f26c2038746d941931843fd7d2e748fc7e0f416784de1f0202e90f4f425d0a182fb690db6593a34f9bcddd4f81cd63ea0a4b8a51e1ded27f2586e2bd2f44d7f504fa4563b892f9d58c542036270c9cdb5f40ab2c3146adf9f150f65e7783c426add70765cd300add1c5e7b03bd5315c23ad9714e7f57b5ae3e065c1a1c4cd90054214ea19c8f1f07735a777de680b1c8913ddeb9989d93be1d4f4693a5e00818f7c4c3e103b882c18cccf01a78cd70ff410029295245cffbf859087c57c9185bbcf4e19b5db18ea2d76d1ef132a27f63bf62a8ac742bcddf059a855d7557f4bccbb589a11f5156a4f3d592a854aa493e137cfcd308255eab3b3b7a4ad5425728cb2e3ed6e61630f51a64b855b0d4abd60c455d5a85cd30287392d9363c0e1fbb2d4692ce97c9d911e6a76af30da7a65102235b40bbcbe5b8b6d7d9d7b10b0b3a49d18a5cda847900f558b0caddbf906ff9daba857f46d767d6f6dfc71fd346dd736ba7f7f9bca06a5f2873cb558b480639e5948cf61af35e72c4e663bc3cad074c86ea06fdfc4abf9b0ee7ce605c0 (by decide +kernel)))
    (singleOK 272 (testTri_ok 545 1697 36 0x3203efa486220f8e482ea58f069027f7961c3dbf0c8c8608d149f217953168e2b7452352ab2f6cc127b97b6ceb04b391dd0cb1ba330490653141d784f9ec581d8fc9dedd2a27dd248920d9c98ef90a47178e552979e46f06be9cbb30c316b6335b02fcd7769c7beac0eb1e708efa3d19a50c3373eeb4abe5526c416e3fc7950ca761edf33b1f0d392b645b348ab8e1e5fc465ba693f64a8f1a08f8b43a6a6c2c0f73c8205052b505bc64ef05349e81337fc2c7f92bc652c72699096de08326429516e9abd5d6a7eba6a75f4d13871ed4e558fd9fcf17311b728875fcd4116876bd9f0c57a87793cd78022f5c77b8b037b9624039624ea4d82fa3f2fab3b3501e15fa95a04285ebe0e967111e4d3c570adea2ed04637d9784c8561c1e3c863aef6419ea127b22cd8d16a97025c0fcef5f9c2ad363e44dcd9ebb897a33d0dfeed0e7db60cd9c9e98bf3c28af9adab07688eaa412ce69d3be8e737ee5338244083a11dfeb3af4b8cfaecd945bb9017c6aeca0da6f7e4d85bf2c90d3314e88661f266b717062cef11e0c4bf2f61ac7378879473573d38abaad07535ebc196ab68895ece669aa1aa9fbf5694b8716072b8253b9bebd6b89084485e0ae929637e608cae812b987eea17af9ab1fb8fdb8d6a63556ac33ea300c2b357992083785fb3590eb6bea53aff4278c16a2be62264bba33e31d9f70126ecb3a8c0726ebab316a58dbac736ad5d15af178bbc7f4947a4f63ff62fb09f5cdc6808ebb6336f9d9845ad19ec046110100d513f4ae1c0b22765fe8a4db61b996e63a6620d039af909a328c7b6a6d50234fe341693f068d4b83f69963e676a4cb7961629958a85318aa9794d7569e83aa740b7e9b899de2a7b37b621d279973985104466f50eb1be26c6521e364bafd9bddafda36956443b93805e40569ae9cde64fd2f61bf39d44df62ed2e0bcdf4d59f2c037e7b90df562fa38663edc2c415ce9f08d071fd9b1f8efb898477a731042d7bc4bfa05633fd58cbaa354edf5c4f68fe6ef3350 (by decide +kernel))))
    (singleOK 273 (testTri_ok 547 547 32 0x1 (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block20 : SpanOK 274 279 :=
  (@joinOK 274 276 279
    (@joinOK 274 275 276
    (@joinOK 274 274 275
    (singleOK 274 (testTri_ok 549 8837 40 0x68cdbb5f359c0cd028b3e0eac059c3acacaad300c0cc904b1ac8751ff4193a787a193532264147ee2579327a0de74b7cb94e7824bf0c75561133dedd63260bf2d8e6bb57cea6cdb95cf3fab3b8817809427de70b2a90a43b480b776c2fc9a79b28e03fd9812597c7608e172df63e5e82f1b4f5645a8c8d2820e33c4891b87b2952ca443d9d0daaf6406d337fd90f5d7e26838b9a43414501f3214f65c8383c4a1490a0d85c1bae6bba5ae5132dd558ae6283eb124a03d927d13faeca1d8e429a8392b641138566eb1c627d2125538a02f953e5f222de56f04f158a34e728e205a281d89eea17e0d45a6c6ad32d48f2729059018a16f515de4d1247b67bc545880e4c5f1b91b768123ac1bac7097d95459fa7a189bdb91184084e22d4a39c022db5d75a47bbbe207ba595712acfd2bbc89da1805e4bbaa4dd7b79e3dbf290de683aa3f43fead02e1a5f4c32a6843f96d0dea4be41d99901806857103cbe54527e8f493b519759b01238ad07c52030e2e4532e2ca3d585102f5f6160a775e00ab7f77f566500509ff89d1a1351bff9cfce05a301ffb1413c8befbd3ad27e001fefd78690581e8ac26a80d04c81ea2d8002b3d1ab2b0e937ff0882cc2f0b5c04015ae4e000eec07e180b06c3fd463cdd3b903b780f53305565d25a5087b64fe75de38154ee16ed88b486097030e1e8faadf4066d6c58f00cef2687f6d6fbaf11eeb141de08e033282824e300d51db2b0e4a0cfb448f00696611c528f6b89bae653f8263845ad3481c3cf49ae36aee9e4b3df5fa225a3bd8fd60f097c55aa2e2958fe7bf2bacdad5c74ada2b23418c9b40642500b3b73a31d5f7daa2b6c5a99c4805ce624593323c2bb95e9bf0453c721c39a8838caf261803f8e0d5329232786fda3ee6dc40d428eb6c9da844fded07b5013f839806c946d662ade3d3fdea4061dcfe86451983066fd2e46560897a7148e3e26787e7a6f807174a2ecb4c9aabeed034ad065723794e793600a0cd47a871d343011d4dad6603c499db07f303ab3ebdd5d19b17f763f399e6a30f08c75635ff70a4c6ce8537646081532db48b08b970a6a528f5c39b61a51c5a06ba9753c084715edf7424313f6bcc1752f10abd57a9ac6fc6b1c0a40154948d5743e36cf1e58cf9069a2c2b180d96435695503d6338f864687a0464d4837a4ed566676b026ad4ad1c89f2e03cf8666cfce809592c307b95b6769709ce62ef9b58e0f83b23122e87a5fabd34af73185810fa2da13d0c0de6ae3 (by decide +kernel)))
    (singleOK 275 (testTri_ok 551 7753 40 0x3b630b8aa3400acd0eb39849dc22f8e544a95b1ddc67ba4135b7389ee94d6cdb2a0a8a3fe98cade290921e4c162c1c31d282058f83d890c674dd0a808e5fa0b889d3b8254e8cd689f1e0ebd48307ad81d664346b811d8a1c347d00de13b0af18a80e3d7fa6a4761da783103c5bbba08cde0ef3e8b47b0af752d572d8fa0d740d3b894c02f60984ca919fcc3fb470c5e76e709860532f4f181ad2fec7696e126dca2d687866cc985c05527e0a7ba31df544e85faa9a579d82a9657d629e6de744884cf6d7f1c561cd253db75b500fef486ddd4e74e57954580b21b8cb23bbe00aef29e5599e9788455c423ca2223972de6ee4e05388e8cca7d7c26fa5b576816e2a92da7640001b0e2587890b10559a30bccee686d5534edc63fba1196a6c8f86fdec619dd31980d30f34f884f36de6501d9b26b086b8b697586beb1b9a84eacb207ce1637358c91f8b9441625216e8ee78041b539eabfefda0edde4e9455520efaee0b2f36a5928afb28ac40721e3022a79bcddebe5633c1c23c7d95087c7132ccd56fc9727ed8722ea2fe474aaa9bea8b39a4efb754b3d16e0e9711e8c18a3eb6f81975ea9249b6f08b809da4cf5373d8edeaefde9766efa3996a9ef81306feea910b0832f19356943537727597fb6f8a10f6946a76dbf90a99159897b19cd7a39cbbc20517dbc04c164f9026f890fe209d0b3e24e63a42acb488afe11c811d027e778bd68ad9221cfbc8f595a807eee56897c5ad553c73ac902a8acfedd25ea3f95eb49a55055a1580dfd0402111644d1bb5e26a6654aa084b48bf1e7bb09e5897a6658a77fd778dc960935163e6e830b0c60a5f375f03679edf89730c7fe4072559110a282f8ad7b9c0252ff65310f40997069fe85fa6bcbdcf395a39299ec59e8bff9c670d83956d46884ecd9a1449a556dc03611b2ade7991943bd27ece6ea24d21af742b9ba8ba2c4d477fa973ccbc246444083ac1a04dc28ba12a58440940a9075b5d629198035b98dca413e2e4ddb3939b3fb3e46ca16793f52aa9bfdd8db69eb9b4e4f99d49ba6af631d45b72b91c6033867eb4b8bf48a55db7b9e3c1b636572c47e953820da1986fa349af9bd66cfcbbc7e6c8fcda52fec450dabf9b9115e1e54124470ff8ff84c417346965fc7a83caf80f7a255f86ade4a58925dda52271985e64f014dc64a4600f5d5e35e5ad6589ed44a5927a3121a2b04b9a9eb9eea6f59ccac5e2f8a1a6c2a2ea7d0fe552d73bc59d0421fa (by decide +kernel))))
    (singleOK 276 (testTri_ok 553 6359 39 0x3f7c6275fd52651941d28549f8a3bf96b3e820867f61215e41baeb0a448bac60273f2b9d6dc621d15765626ee9eeefb628b4664b668ae9a7108402ae9c6b45037aa84784fa9a8cea98185379ba2645fe703a762d53d86b3e16be7b5f712c7631a4722e1a1f1b388052282c259ad53c8d2a59fce3b829449b6ff7b25c1c586830c0ac6875f4d6e7cabc937f5852312a7def52b418d2996a6de273151f3aeb4ba1075a932fe75639bddc189edda2dbb32b901a545f40f943e9228c034abfb43397be97411191822aa1b5bf610403bba543d7211103d611264fdb5ba5b690485c3b55a7baf61276c69f8af72b07d64192d8b16d671f7eb7d5b8c7678fb33b56f7cf244bd413d64da52f95f75ff8415077e2e182934de60a850c7e79375681d1e42af4b0e098fe0d8c21fac1e5bb0878b40a007af222a0ca5c3948b553cd5e773719ce58138efa4c43789e481ab61758ac1ba7ad9e43dc1689dde93663f73b184e3987b38a5c1b601eedc05e6a7ea1dd44fd83e8f1689a29709acc4fc2d40595109656f049b2b9e35aa3d6f622998d74f53fd37cfe4344a5b382b67c00a9a683ccdbecf526355de652fdb8bd96b7ee6e0ddb0ec331345634266ed66cebe025b1ff2e322bb884871298d8fd0d04e9b5b9b8edb22b04d99a74a8bf3ecca7a38ca32c4b518f3e63b2c64901f365ef29cb6e97b208b4b9f13449f3f8e041d849336deec34074bd9b7126acb19e22053c223721c18128467c7dd0e54fca4651534c8ab4d81c7d1da0aab4ac7edb13595a0a15aaf8032da2df07b4207f04b47fabcbf20ea2759b473c8fb9dfe5f81e521b0da4d17dc0d4c3d6b8120379446feea00feedc394046924805a8a5bbf7229e201b5d2b7e6bb57ded677db910625c9af396fe4f1fc0491a306b3ff27560620285ee8992c8008596fd01897df78a1040ddfae63037cfc126c2d158774b943f20481087d53c3a68f91acb291affb41b519564086b7834165555a46c7dae5d6a4f7cdfe742045eff1d62a15817d906d5fba34f23665cd9477bc6fee54325745ff255dc482e6ed4edec478bdbc21a3bd89a2d7f4b3d90018522e7334fef6b2ae7310bb7ac59bf55b7591f94d98fba5e116eb73ee6881a7498f1d0b87540f6a29ce0f7d0900754eff41aea930a292696889b068d34ce1e78fcd7ab3447c25df8d5184e793736bb3757f5cb98feb5df477e99d9d6539fa9355f35069216f9b8214 (by decide +kernel))))
    (@joinOK 277 278 279
    (@joinOK 277 277 278
    (singleOK 277 (testTri_ok 555 7457 40 0x658d02d0a21398816457d9bbf3cf9a691289a38c07cd06180ef61c483e6e2f75ae6baa6a34664c85b2bd3db70cf357c6c05ab9947196cf4481e3c154d4ea219c077e91baf36c507d71c4f6cd26773dee6fd6369076cb8bc3ce98214d6d0f58a289679d347081bbaf220cc45e5f7d3c68ba9b47dac7ae109a30b869754824a12bb71523544cca2de01545b358293e514d7e3ffb31a744ef3ad68a9be9f96288e1ecb5d81e0e6ec4f70c43533fd4cc26383ef6ff02909e95a6abd96fea279f2f208ad0ba9c2a0c19032f5711bbc809aa4485c316459c8140194906eeb0aba2ec886cb513e6cf3e246ad26eafdfdc087fc43092cc17706e77c136374d245f1f232acae771a3b01dd403e6a58cbfb792b46da87f0ad631ffa0e95a6d33f85491adb0f781998ebce31dbc5e6326e101d1ed0d77456302876839bf60cdd6b8a89cbadaada54e1ee571db3ed281a5abf7db3c0ee030aa3379e4ce03fcfbffe7d02fdc0b1e279664ffabc1aa6fec053daf4d6aa27774eb4ad03fad00c40068c1c395ac3c791c46030cca49368e24991aa2200a799d5b65537b2f07d852e51313d02bdf1ba5d2593b2b38868645be2850cb61b5c8b178dae1b6a3625f866b4f115b65f83a48ab7eac103bad5129d7bf74ed1b93de9b9943204e37ecf68a63d61422329da95a0a0e36a008be011c24b63244551ca56fcfac40c369354124312e7051e26aadf8fb0aa98d1191be514052e0a34f90a469951c0585a517ab648125631d580da79d85a6ae1327c2f6e46e52b9a3c22de3d3671fdb40e87983faf2b922421097ce23eebece9f96de25fb109576dbc5c249ac19d26296e9a9f0814bd7087dbe1c5ddc8882bea24b510256af3129b82789df14feba2937956886284e07a280c8a2aace8f9c1b962c594f40bc3fb34758c14ade575e372d82a30e882b3ab56e2c9dd035a3b7de9e4200e8b8386902b83a9f63ede4e690168bc1857ad3014376a86a138650f01e28a35a35f0d5603a8944ec64691de5ea096fff26d54c29235a7c7b0327d9bdcdd74eed271cc487d558f5165fdcfd6336998f91341e6e9b3e8e1ea74ccf410ea9ad408568ef755a9d9097253d2525492a5d4e471fddb2d033c44e9c2cb96828fb4962fc6ce93ce5c0952d21b832e7610a79aeb214f1592f403715bd9f3e56b1fa097b7d7689cc007b55f69b108a113035bb032533ecf7283fe59b4468b22fae6ed072ebfe6ebd2e5e08f3bd0928deb5d210c7c929480efbe96 (by decide +kernel)))
    (singleOK 278 (testTri_ok 557 557 32 0x76 (by decide +kernel))))
    (singleOK 279 (testTri_ok 559 8387 40 0x3250264ab91ea549f17cc8b8a987cca960a5627c43487991ddb1cb6d54327d49817b93c020547a2b3910da9266f874757e29287579537f512d36870cc33a1cb21405cf5fe75a9c77157e7bdea385cc3b1128ff2e07bb14251a367699c3ac65a70375016906fb4e3bf8e2a6cf35c772a2f4dc43317d37eac8fc1d2c8ceb2ede5c4f6142e28340e1f62b638b1bdef3dd0154fac22e49cc9403336171c5e5e234817e294bdb3a5d9bd3dcd34540d94f92fd9f1a5bb1a1272b09319fc93f5e81bf90e7377ed768ecac96cabb5c9965e70ecb6dbef202c515277665ccaf7ab2d2118ef6a58974c5609632366d2eef9a892ae8296d97be885461a082dd283cfa2279c5e25baf4518fbf32f69c88930ed622dc77623aa4d693b1a4510960269fad4e5df417d4fb71ed036d2bf01236dd7d2fe624e2bc07f47f5cbf29b6a86f62322bdfef09bd25e0357b5d38ab7dd47ce034fb73663131adfc655ac3ef25d7c547f45c74818896fc5e74390b2a53820d338c261916ef67dd88cb1f5cee3b18dd79c3e029f7039b70c888297cd288f02e56309627d7f50de47eec4d09bce961b6bd72181e9acc75b382fe4f8cf3511fe83eb151ed85a43cdc15547cb01c965085b8735ece470ec3d7581be34ce3dfba7b88775b6851b50a33738846eaa7d18ce98042b8fe47d9fbc2fb8b612fd2411df3aa3ec3cbc19b6573e74170268ca2f1f9df72af1fad14ce11e064139c6c4663ad36907955f7b17b615b6ea759c5f0d53683959dbd5f6d416d46d52e420f4ea15cd530223af6df49faf3601ed042c4c372de084e0750a9c2098cafb42af95392c965612155655f5e1f22c63a4644711c1b09f24373e39004db63f9d3ffc21fbee3461127222ec5db14277f6fefac3aa9d4d74b83ca3dc0063ec8fd8bb730487e7455fea0d94ea3bfeb3a5f4847dc32ab332eedce4647836b744e16846eb299c99b778de2c4f03afaa46600e065a4f3b664fd1cf12bc09fb59a14b744dfbf842a53c3b4c5ca7a30c5ce95814435fff2a030c1d2a87ea35892eccfe7c97b9347c4dbf934e2969551cc006594fa43f4298e775fcb59e5c10e977d90d70c9787ce4df5594f1d440c6abaf34c777399d11b09be0ad976f335d6adda2120d5423758454c1dcf3eed293e094267a8287a767635470fe57849b8c9e0f4f4f280320f102a035cc2fad11fe2036d6fcf27ad465ca270413eeb97eed01f9bbbd87c44e52f1219e91627054fa9a6ed503fab9e5b0c47799f57b8361548f25d8055d071dcdee24ddb7e8 (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block21 : SpanOK 280 285 :=
  (@joinOK 280 282 285
    (@joinOK 280 281 282
    (@joinOK 280 280 281
    (singleOK 280 (testTri_ok 561 1709 36 0x66b389aa4709c51fd33813f601944c5a013412c1ad0aff4483ea356a65c60fa899a548f5909160287fdf2cf3b992218165d86866e1a611e8667d50bd210808223436fcd11a9d7040c209d0ae9d1883dc5897b1bede0b7d44a4fead00eea78436378f8367da70aebfa2899ee3a2ab12d56e592ee9099ddf974c5d013b7f0cd21c628abca2335daaeafa8f653917476e9e777a972ad357d286b12c688a7253eea9a9ef5eaa2be2315bd2220ea0c2dfcf4d15a594a4c9a27a11f8fa5641a646b3cc967d31dae9b4c03cc96ce6c89be4a0c1d8c6956a49aecbc8b15c0741f4eb621c02264e62c51e0127fee9ef114155e4ab92f25ec806b8b92a1596d1853ca25f215f1d252a5115bc20d2f9cb0005c45763309de99ec872a54f938d68dbddb8ab0b744debee9ef2cce1e5b7efad2682bf6710d14bfa13c3d2c8b4c314f9af692d83f1772b4471ecb4422e577848a4f9d82a51156a0bfebd36516b7459f344ca0db1f720365716dbd5b57392abd1d0af7721982496101075c5df36e741266b3513675c60ef1795a9b89ec7a1ef2afacb5cedf69c891fbf560a4ab9157dd3604b972bde143c399bdadc9f233778cf80ad67f18067bdb2d8e2483227f7aca5e9584fe4977d0d6096da8cf725fef68919b1b5f5429743fe62eb7a2d887557589066161fe4d42b02bb9b8eac570797a85bf1a4643af7cd9cf277b1a9d16732f25a7a2f7e51f2fc916894c8ee0e06bbef208bc80cb0964e5c6a53e0d895e9cd0edf941f6cf40a47806d2bab2b80b3c956cd194df5f7902cec240dae168df529fe6efaa9fc0e94506e3a251bd42deb0125aaf909d6eb8d352d9b9803205d3265ae27896efc2fe396141e10f8bf75eb89da004f7ce1457d393185aa127c5cde96f04971f6638d0a8ee09e2e547a898f0842e4440244107b746d91b35fda93cd1712b9afd2925e169f19755a6ab436f394f8d53879226a9f6771633c79f9eafed77d863efcf9e04aa261c9500bdb3feb67797416e95366f7c3b457324c25fecb3219b6acf7550b67b4294be77f53d762fe3c61f4612f5 (by decide +kernel)))
    (singleOK 281 (testTri_ok 563 563 32 0x232 (by decide +kernel))))
    (singleOK 282 (testTri_ok 565 1987 36 0x1fe50f4ed7b72915541f94b3ae01468a1dedab7ac5498c37ae44aee6e26a298bd62ab6f4de84f5ec0f5963d7714a4ea043a5cd426efed84b17f7deef6bb3d5f4276f96205d2ac1217f5dc326019e3a0c9bc3c5abae9d43df98c2edb971a5bfdec1b22d209e615c0078d33929f105af149e355a511373b4f0c706fe91f26d70b5144f8d39b5fe0bee5425e8047a342e75de1be2d2113f59dd598df6bd0dff24ab47635c3622945a35a772d41814e58971dcd9c4c28a06a5aa8de1abd37babc1470e0396c1f45d09cf035ec17e0cbafa3a057581f2b6496e75d5edca6ab68fc38b192dd01923cfde20b87de17ca3e97d38b4f5a753281ae588684aa844758409886244415983ed45e2d294dad44545eb4703530c3f1527ccdb5823c1946835b3567c3b10d620b951a7d0f58e9ec277ca44c94d9d83f433b4756ebe731b16f60aae9cfbd1df1a3c9e8b5669563423ce10ff62874c080ab86eee787e3625920328d442ac40d16aeda39056118de4b7233a000c7123ccdf987bfd8aa33db607b6b1800d6c1dfe69eb3ba853dbf0672fc5a7dde0319be8ee46a22ecd1811c1a94b2d770e82200c19e066e98dc1dd3f3aa9ad3d5ad46f52f5b5d4f6026883e85a26fcd07893c4ff9f6bd8de22eaccb619613ef300cd1b50271933acb387a55ca7a3676a450c25bb0a3e3639df0dc24fa34b0b7bbabc4d6ac5146fe3c4f46dce8ab52b9f557d9add6bf5aaae2d3f62fdf48485d257d593b3b77a061909fe64423d12162716e5d9b66d5be8b9e1e378e9d952fe2b70cc0561f4ce6573dae15ed16e40400d833e808995b00fa2be9915261c339d5a7bcf8962906b4d4ac696c2ef469b685334278c43e228cb7ffe242586e664ae69a0c80de9d0118ef3ff143f89384c9fca0413565526f3dfed2fe839c322ae65edde6173ab957dd3ad9791a4ed1d6679c212aa9a3fafa4ca74d53f96d73b05da68ecea696797168cd98d695991d88bdaaca2c413d2eb283d98dbb943c2fcfc540e1f24e05be1318798479816145ab7695a9586cd6c5724238066eb62a7de1909c9224ac5fad561d0ef66d8ad0247475c31411c0222f676 (by decide +kernel))))
    (@joinOK 283 284 285
    (@joinOK 283 283 284
    (singleOK 283 (testTri_ok 567 271 30 0x1be4e588ea131fa2f46a62de0415d0ed4bd0e82c478607c6caa6061b0a6c53f9ccd95dc918c5478ef45708252154484966beb0ab6eae7fb3bef8915f9621a0ac08dcd9308842ff8d6f16e06827929b23ab4e55f27570b7476d61f11bbfda48a2afc2a8a66cbcbaec018200966bade24d283ef5943ad2d68e040adf3d16b08386d32da16e849c315355bcda70c6422c93c6577708e6798317a083ae5b42fc2a079b46f437f388766efe80717d70bd03a311148fcdcebf21748ecb7740f4a87d8e1088109727229ac092ea6f93c6c2910dc3ea5b4ff53252bb85deeb97627ae9b3e4c49d0a89509c63a5732558823d4dccedcc843c7aa707d421d2bb2389e89c93a196a8fa6e6a21c1b1ab3dd26613f55c2a4b306ffd6841c3ba4c306531ba969428a1806e20361930dd249a50f326cf4b2d24fd57cf680de94d5950c0583c085363d67b29fc5ee31999e3cc6ad2e7c33024ce26a9bc3fa958468fe520dffda6590b2e2dfe29bae4807baf7daeebfa827f79888901a3f30f6f9bef601c32708ed3e1ec38428c675315736f23683b974581c59b9638c36a0c4dbdd7bf636d20f03851281de569e3f8818d9236ca5ada9b14e9f0dd92cab03993dcecd3fcbab039859ab568460f9f21c494245086369ae9bcc4dd521f80e8a3293097821417b29ba4cbd99fd43028bf387172ebf6247c784972bccd08a70d8af79d04e4645ec065e05b548653afc01135bda0b36a8896e2bd342aef8fee54a0742f4a4d0904830f49d4dbe74c09cb8ae267ce068044586d6ccd7a98ce8bb071d15abefe4987 (by decide +kernel)))
    (singleOK 284 (testTri_ok 569 569 33 0x56 (by decide +kernel))))
    (singleOK 285 (testTri_ok 571 571 33 0x23a (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block22 : SpanOK 286 291 :=
  (@joinOK 286 288 291
    (@joinOK 286 287 288
    (@joinOK 286 286 287
    (singleOK 286 (testTri_ok 573 8527 40 0x1f568487ee962cedd556454421ba4e5b8e2221a94c9a6d480d610d2ad0ac69931fe772253e64822f68d889dffe38e5b640e8dfa2acd7087b1ee967284a014c6a7fc8651413a330b7c4b03d7aa6200698b2df271d25b6a54806864cb544c4f44b893869d82ea12536e0a7bfb4d2dcb3a7454ebad30cc26ae239d6b1e7fc7857e16c1dd81f996be05bf361c543c1776d5b677e2a791a427f40f0b39a5a26bdd58827bfdc90de12307624c3baa4bcee5e04252447097dc0ea31a26c8af7b5d96eb6e12568596fb5047d23a6931e9c950fcc12de2b866ff2fcf2801aa71bea669d5d6bc718403f64274de30657929c2af99f44e67ae85f29b836d17f516ecdf8459099253c07c0e72a04ed09a24f3dc07d072baed23d13dff39dff7be7323178c5f74f5e613bc2f683ade4a05d12a3b1cbfb836171329c7f4606251012c98ff3a8563406247c3effb70e6ccee98507272ed1296410e70c20cd9dc5011029cd23dfa71cf2cc4c1e976685169631f70a61a94b24e387d17eaca8007c9337b28447187d218e71285c08f2caf1ec6ef35ec0339df9e68344f3f3c049f06799adad30d5105d90d2dfebf76d6355b6b215e96fee18d488c3959b46f7177c0f1a4d7cede1a632243fc688e6f22465ce4f51365379f09459f6337a22c4f83a1944e23d13453f6795b7f39e9cc36a1a480d62da2a9363d9d1e4b24465525eddd9afdd2e5d10e07fc5e28cf6177aed9bf4db9065d997c6bcdd1a37e8c9738eede8293f82fd72abc6bc28399781fb8b46d633733424ce8151abae3c76ba1431a3af81f588d5be7bcdec844a7c80cec1c4fcf1032a44ee3446ae08edc861dcd85ee127ba685273158d9967745ec5aabc86b2cbfea2e957de986271e00274254938adeb047f5372553b7d9b5f876038845fc6e04af5d9451cac2c04b41c8e70134cc7aed2d4bbe2d1379e0ed1707ea6d55bf917542bfdaeccefe8444ec11020c23898b7d8041b46134222b6ab3a95ada3c2f259bca6dc055ea0c872d1171e02b5279d71b94eb6e91681ebca97839ec7adcca67ce3b333166c6bdc552052f7200623c37676369b172e39358fe27287557c993ccd83e151d88866eae9f44707de40d5db92392fb0fedd5c1700f58a5f79b04c1ab61b7e8858143d4923c81eb5eb84d5c3a1266f1752f6f0fa14b0b8c46d6962905352be8c7d38513562774fe6ef34c1bda7c65d9d91483df94377fd99741e30747ad426215a1275aa5795776651a61b4a15fbccc51e28d3053c9428ce1b8ad18070264ee69fdfc56aa233e0cb4183885cb776bf322c2601a3e34ddf73680 (by decide +kernel)))
    (singleOK 287 (testTri_ok 575 9281 41 0x50b65446eefa755d6601832a24e5f4d733a60225a48333e9333c2673e1a47204f786327f0fc6aed54e265d4a62c7e377df1d764a2306e394a08d539e0cbb0d6d240ae38a56c4e347c0e654d4fc65280440a6c6c741787a82ca105cb4d9e9e72875ad41f184b1c71221e516c4a3056162627cce0d97a6e328289e4d10123ec7e1e42ba64874a82aa3984aa39cb3b5c93e8087449b593c109901700d60027895504c433f71c05a6494d38117434bae395cca6274d50ff93fa8e9b1fa345c1e91a703711d9ed18e61ff0954ebfea14c32f993257d9c047a7b02a3a36e738cd97c696544e102bc47611a33122f1848e9c2ceb4c093b9d6d56212d8d0ff37f3133a3d74c90635a4c2fd979eb6fdb134ab25c140a0f21240a20de8efb21ff7df951a068fdf505ca21ec9fc8269232ff658d2df57f435765bb1d448ee742a84073fe219fbddd893678b0e1d59a2e29dc8a687d4852eeb6a353ff2127aab41713e6ffd42452a898e8b2419c890c47c3783e3b21510ec79cfb6924994a08967e0cdc791a6441701b75d4a08b456529c87ee3a11cdfb6ffa474b59745e4566dbae8c8e9566f9a9eb5fce0cd36cc0c35ad59952f1b2c496199e6d0f4110e902d3932b6c12a98efa042dae1767c90b22d7d6a17add9fab31af9313d3797a70198caf54a41a7b3193ae6672decba572a438d55c991ff367e9c9aed3cf3573cbd102f2f30014fdca6bcc802f02ed5779e13d3c6715d2c7597e83c1043a5c5f295eaabf8ed9cc876276edb2e58d097ca87a47750d5cb279cf67ea394534791444fc899921f6e5f21696225a9587fcfc53a857d7d89405f227694bc71801cff093aaeb2751de28c83bb560e7cd6c2f51e75ad13428eb4fa26bb1a3b5141dedb8d988b9461732e3df7f0af3628ad89bef37d3fbf050438bfb4b7448429022064442b179945b0253e7c6786bbed2c600960bf1c47bff5467827e2c102a10a438a672585c372c351b4dddb07d7f84289b7bae2b1c787323ef60e01b0bb480a22a26536c87a5b0423a152056e1e03c1f22423eafe73db0326b1d0466cc52e143ab4e6a074178916a80ef31157c7c9f6ef77f44ace68040cc00dabb81bf068960d527d5cc12d76ea1ddc6e741188a85834196915397969a07277ebaf6d91ff7825576f6ed699a06b9202b4f749a97e0fc7a2e9659f22cdde3bedc840d3617b7c31a3b5fb29de771c9ab0f6aebcd3e0488dbe636151ec2e2f1c6b64c8b9dedd353d8d6466d014419f90c91f5c30d4930f084175c7caa748a0fee26fbc511704101c0aeb0c0be64ddd89df961939988ac6eadc86232d80f98e237355784667 (by decide +kernel))))
    (singleOK 288 (testTri_ok 577 577 33 0x229 (by decide +kernel))))
    (@joinOK 289 290 291
    (@joinOK 289 289 290
    (singleOK 289 (testTri_ok 579 1999 36 0x11544b45d8ab976ab26fa37a22685bda09d3b3603c259f1f9d7121389d71fdd9a192b4981ff6e75297c72e744d7d6943ecc058c5b0e01d3b35dd901ffcdd63cb2b79279c6a940c20d50ab27669c663209f23a0454ec3014a3f471082988c61efebbed5a2a80524ff5792c37055f434b42fa79ba82df195834613e40e4743b21e130563e3027d91abe2d22c7133d634701d9645be0d7f95e48a327c88d4fcf60e6bae81ce830fabba4713e307af43487cf12eab97e7edefe4ac7fa234c56f3ada82ffaa65d08678582d25729b9e65f30d50774a649237d009a0fe6839ebb50d9aa35e70e197cf6c0773b2113faa25c53a7e8b7c1a2e90a3868f0cddc82bd14d4cb5f67ea4b0a8b8ead6119823197aea0e9003f4e3f696979a8b80b9365e7fb7ff4554e603882e72fa21445a99ff9a2218c1e177cd6dbdd23d5b23fd42d61a0f9f1b70947b0b2ae735b3828734d2b9d67da97d69a197251839610d0b9513e1ed7c809f18829165978bef3568655b2996880d5600b576681399164b297396db90532060e53e0d4c7929c12cf11953bc3ef7ed0ae394c2b4e1bc166bec0cc6f251b3d50c5eef43a2f6858d8e59c525f08f221c73fc242fb87c15a9588e7a00234455ab1e4615c84507da1f655ad1e75473ee837b56ef62325ab812b88227bddf9edf2d0b9a7d93372056882a80416f88bd0513d82e4813ba3548f5ac183632299e8944a336eb103725e0e13ebeffd0ab5cd27f929f07653c847a62c002d24c1bcc30b9c2c3393fb61f1d99273a1d900763b2ce36af52826c208b6722ac64231611510ab736de8fe66479fd4d974706d39e811ea534f3619ffe854da4123c836bdb44d5ce713e04926b31e8347def10d90c164d32ec9df68d1c98318cb7f571e52b297a1e2b4fed798caba5dfa4b454ad0c257f4f0b172ce13d93e7b6d9575229272bf352cff4d5d76a44ec65443b7c91bdc4d9e0b6725bf1e0587b5b11cb17346980b6715977f2fa497b9143d8f9ec4be89653d6b47f4261778f62e419b7a83c58960faa8e8544f6b998c9d0a5d0b7b5d6a1fd87d4d57fc75f6786fae760c733585144870db4ebce485585dd0e1b7f52472caadce123722e1e9a8249 (by decide +kernel)))
    (singleOK 290 (testTri_ok 581 4153 38 0x751b5787c01f998107e51c0139d6560f707b71b1990e90d8f6b32922019f6dfa25b94fae81135b4a8ac7dacfb986c0181014dc86e1acf73eccf8eb09d8d330df3796056b771647a2134b3df061c3e3d180019cd15100c0878b027304331e772eac38e5b607d54a64c011ae0ee7c40d42a79e0bd34a9ebdcfbf0e6d6eb47ce561d7fa9a07bbeb3fa17ecccf071a714f8765a6ad54a724617fd6524416f9f717394295bd834809669911ed157e5a370fab74cd1be6aeac051224aac8d184113e96ed751d3e752908cbf2f9aad673177944d335695b4530d6e41cc179f6c0fe7c064ad77384ad10d1ab57c5a34c0f94330ae46c51b5ea0179fe01cf6935d5f09882dd4196dab2b786ac7fe20f99871fe3e4e68abae38d82c13e6f85c5e4dbbe6ae3ee2d46f2d7fffb16f3e094ddc2b1580e60fd6255de568ecce53540ab3ad1a6ca53a5fc657b43180e86a418bba450a74c00fddeccd4b203e319a66e6a3d67895c4f39bf2078ca88fd67bd637dd378f377adb1adf9a5c8a0038eef2a719193447a18d7b8c51f5c0d072446c51e013bc27bae93f0c5dc91371fcc6cf44cae5f40788ff63001c0d2c6d97cf289129e4656535417a7e499edb75e2d54e8fb4305f1ad963632fbf1feab76a47be74d1eff6d9dcb17d69d4acee7a6244bf053c5fb5b3be5f934cf6e633648f5dd3330abd9963f03de0e822329683a25adbd68b2c432ac6fee586ccd24ad30e84d0e9c6ca34850f7dcfdb3cfddf755697602567f92eb3e5ef22cacad2f75681c6eb30143943d6b3798709017acc6c0b3e811f2e65054ddb81d3377bdb06b66dfd6887fa5d0c6fda0474b43d44991d05332666b58e6c948368b700cb97a6d6f6c5fc363b960da1bf09761d01c0191d8f3382244c763a735d2e34ec26e3a8aa75fa6d5edcd2883bbf1be57d544c05d8d0b80740caa01cac1c7138c22f08b79c5b5435ed7ff7d765260433ca32821442ffa74a2e2e41ade8fac5be07e277aa6c58274e15bbdeb4767a78bfda9010cf32106d2b8348b81119e0f39dc8f556a6457047a459f816b4325932f038c37acbfd036b4c426e926a623271a75a772179dc008719076cc3d23c1afce9b996ebb07f79569a14f1e221de46473cd85baa75dd989da6908001ea2ad3abf614751496f8aa756323f5b71ff5f92bd98c1d2808d145b9abef968897f4c7417902e695f355457fea6fe086efe3866c1e1030ed62d7af6 (by decide +kernel))))
    (singleOK 291 (testTri_ok 583 503 32 0x754889cfdb12bf6be7a4b3ef6763a7ff86d2066ac0417665c8adbd5855d6a5901987802c677ae1fa8588e9182206cd4b3b956882080bf268b02a19ddc6b891365a9adadbe874f90849b4cfacafb4f2f45f67e8bb7585b3d6076505667a3fdb7c9c0448fb810aec9c474fb35fe437fab595ed3330f1e538cad4b8023717317944b3d1e36fcf912502bc6ee30b3e15706227e1ebb4b616b3b9c6682055a93b9ed0e744209fcbeaa554f5e62e44d85f34f316123bc16292917eea01655d458419f9a0e605fa196ba8635534c064280bfc5e50f092a009c5fd541cccee7a5e854e22f3d4fd848a519b83a90f0a544c2dd974f4f29f0f176ec5e4aba269472a30ac1907626681862aa1e3321b9d06cb8e6b449a05bedba8adf6497f949c3a37dec43e3c9e958850603647855da5091010a33897892251ea34fae755951e35715446c03dbe56b8eab4aaed4133f5383d794015d713d253411b8925c2f91b2037458b22243ca21f06f4c7451f80d2959f1371ac93813a7bc469af43823190f13a8d1540a622882fc026939f13036d6ed0718cd54f1855d24024de3bbd8415eda0df97ab169a4ac1e1765fb20a8ac925c3d7db267c386a6edb3aacbe2ec60b14820b8424426f7148a458c8d35c104f1f4a99fbc2e528cb04543f476b704c344c6a68686d1da898b0fe855e508ec1c24b49e817998cbfc76f157ad22c9f5db1a4294f4f1450c53e84129244a3a36c10257246e120481a563037348f1b2725322e9a0e8ae911e47fd73c5db60c3a13473db87e1315cf88bbb8dd468c5d6a5211252a36034555408ea63579d8302979b06d0071129a166b5e0144ee2098e8be7eb322c201f00ed52af093b7c2ec3e34da89664ca343a85b22c4d5d0e5d4261592af5debf5f639a2191a4022e1ffb6c50ddfb1de (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block23 : SpanOK 292 297 :=
  (@joinOK 292 294 297
    (@joinOK 292 293 294
    (@joinOK 292 292 293
    (singleOK 292 (testTri_ok 585 7393 40 0x22a08e5bb002b5b18e0f0612a98374272c64953738acac89c9b758afdda59234913b311bbd7c5945d3c477a50eec709ae857de67819e0a7c5eb6e7959493ce09cd14acd67688fe5591dba0e495efe0c296a3ea4d8f3b2ef9984511bdc58d7c9b36529e721a7c63cd1d48492437f7a6426b3f64842b37725cb890cfd8f2e23259993772e08cb46dda33d0089fd57c95c245cea57fbe6b35e57543c22c36f87392f7018080e135cb518786370263e3aafe63398366948df8c8e2850ce994334fb01b32077b5fab94605f7e775cff0f48de26fae36e757ca4af61e0b18d310bfdcaf78c286aa0d79f5415a6c8a957e0af365461eb09c845faf94c86ff06f4a669db430651f4427f961be02438dfbd04112b539400c648ef26b9e5accc5645feeb99ffaeb54f13ab890fe681a78cf84389ead2f0b6e256c171a9a5d6e5d668e3343b65d9213f185948afd2ccfbf1ab078b626e5aadb19f3df75c7402d58c74b594e30d4179b7bdc26de35cc82fcb37bc397cc3c4ffea2b9880cb3abd8e08e04f9554210bffb568f235425de2b5edbe6760f4ba3974d4a9751f0ab7f9a3e575284c5bdba8fdba9fbe207dea4e4da0418956ed8699c59384564293963b59e58a456070139602eb9951538166dbf0d1a8d402406b294d09a0cf4d8e36c688ab4c41895ae3f751d5c73cc57bd39a8b7ade8cc45a18f6476d055cb92fcf00b231b006bfccde2a8acd98cea45df7b2c27b4dc9572feaad681aa4ef520d608c48db2251920da0c376bc857af4016cbfe8e80e1867aec4fdd9110b56176658bbb2d89224ba5cbdd260cb9e3d999a6013a0c1bfb8ceb2657518534e184ce45604bcf686ae8234b53bde5b490b0d7de8b62d6f5cdcf3301cfde81e430282051dc04301174d4590d6de7709f41cf89c5c17b7a017dd149fb2712c7f75e6622992f42acb253790e3f62b93017f4d4ff00fa3d93f04098205aaf9d7295e707ee6ad4339ba5fb2cbbbf0421bf7963e3f7e8a1c705effd36ed37cf7e79908b132abb44f83fa78bc970144881d1ddb9915c72c5a92abcd5a672dbe6fe2b8f5900c1338f10c647c455e42725b28830c692f8b4ab3de9a50fb9c3d98009b068b564077abe1d1178cf2126519090ed05262c66374eb8b274763de07f55a2c1efaaba75b4f27cbdcdd015401eb3875f1078b455c973a24e72a4089e6b1b0ad8dee51dc71b09be0634e975e9596118225d2c6f29beb4d873be21a88828dbef5e795088e5a563d88bbe9da3570af41d8f351a12cf240ffb8a26960366fe3eabfe0b0f19e78e3872a43d1f78d1e54d8fa05bda3353f75ef8c4d (by decide +kernel)))
    (singleOK 293 (testTri_ok 587 587 33 0x1 (by decide +kernel))))
    (singleOK 294 (testTri_ok 589 3167 38 0xdcdbc60ce1f563f8d34b0ce8ff3d1625f063592d6defc101da1a0ecf311630afb8ee8e38733242e68f9cf400ef22299c822a8956009d94cb4f598042d67d203cd708bfdd2342426db64b1c362c449408034af5d6eb9068abce46a9546871d6317705f506658e9e2563be3caf16927917f019fe43e432b1c1eb229e26547effbec78cbc5b25d1fed6a5e7873d843e891540f1ed988dfabc09fb595d13b2ddce929fab6f374edd7c7f966625955c762974d8a17bd551857cf61ae1b0e156566493f04c74c3364ac1224e6bea50fbd59bdef23592f31a98a64238b1adb6354a2c89ed480248e746074da816b816e403e3896794cd85b7d4c2be26cf7f84631723d9d97713af9e388122ec080f36568d0eca28b0126d204c73defd09386254ba2984feaa8629dd7d4208f277ffef90b7294605d05f0628c029411b3baac8786103a3caef8bfa20dcf8c3b81ca31979ab7d5bc28acfe07901762637133da34b665f4d49895834f9f025e29cd6c77ef5b70ef4570f0f0f60d12cae0b70f79a21a0a0867bd02ee449b8ae5ed56a371cc3f57510a2a8900c4e3d7ada4478a45d00954fd196e9ead86755359f0339182582765be8dcfba9e29cfcac081c802742ed330c9129b4f557c1abfe18600b7236358262b1d13afa69cbc0c04af3b466d906a5136e4f1e867c2f4579583c0edcc380e3c5062d6883e9f72282a890e0c9293b8cf463a47825be62d54a467e15171d65196a8efee8e5b77d11f7120d4dd57032cee6b2ae692c50b72c355fca30ebbf47e9c94cbe72431d1a0c680824b6cc994c6a0bf0a49670ba0c5cd6812ff54a40bc1f56e410555c698c22f337052a215df8b7300faa65927f6a82357a8bf714c675b67a243800757724a527aa3e043dfb5fc6f75b801b1c482836e4100a2378fab5f812d18aaf4417a893ca03a5bc803b3b56f45635ae1775d3a00c5b949d890f1bfd0fde1f75762bee7d3af3269ed4ea8095a21ddb179fb98f726d47e328282e394f7303837aa1ddcb6620e975efb121b069c1ff254a3104c3e094b822c77ef61aea552265edd4ab113ce1324eebac6b28891744cc0afd6a5c52979697857fece99afffde40b13b8b3488d959dc67eb97cb331188d3794d61c09da1f9ed656ea155deb6de07482dbebbccd3f3eba425373ac75e20de38785038082c2d0211e2c991c5cfd04e89034689fad06 (by decide +kernel))))
    (@joinOK 295 296 297
    (@joinOK 295 295 296
    (singleOK 295 (testTri_ok 591 631 33 0x19273d06ea69cf07d5add49b8dd3ad4bb612ce9e23ce3032af1214f980aa6288d8b416c425eec73d54c1295c164b1e9aa61bcaa22c092e236b15a00875bad37ff8fe5376a8245adad79ed3f44653b60268e357c6469e9022a99c56e0cdf1f31a8c39632cc97142276331e56a7a959d69e364b96fe918df53e767a9093e90bd7de3729a392e53d24ca5502396fe13a87a70f80673ccc7328a8ed6a30c43cb74846e49bb9a504ef4dac4709f748716e041e59a928778fa3df87b6e844494bce3710340a429fb797364c2a663c417e2fabf9e5beedad930a58cd77fe9c263aa15a27529881b7601bb0cd6d8c97289307ffc6be4f918fdc7ed85ebf5054dec1d0f88b736ed2db8507c7bd0f0b23fc42ab7944672f7039fb88b190377f80db3d99907001cc45a6538f48c7fc9df65afc43ca2ab81b86e4cae9d80223c852a148b3b34a5a0d97b90cabc710e2490943897f55dcc0a3c9cc96801873655ac55d416890b5cb935b628cbec801be1972e39d8a07d910d9fa38ad30c7bb674ef26a814b2657db7fdf4adebf6821229d5819b1d7e20705cc2ed95a337a948b1ae688b597beaf5ab0f10048f0544d4c70d65040abfd79b44a16d7f9ce5f86da2140bd23a5c8796f27fc651c3e5e9ec09b3ecb9cf716bce9233d03cfe2ba64e94509d10846ad5dd8a147ab8d39c980ad73673256467030aad1a015d5954a56ea8d57ad80eb7c700176d33d5c55ab4e44b2504f4524b73ccc9e5e8473534a6073ae6dd1834b9e921e7d6e3e5f18acb4a852c4dd437198a503699b6fca48317c3a58caf2e11abdfee5ef6a7d2b9966ac91293b5a25dfd879d7a62abbc16c2dbb9885bb666fb3cc45d195bd0b4bde033271a77300e4112ae63115d792ace1ba3c61f3d9377d47578aa072a1dfa6b670825748189b010957ef705152f398223f3657e5e15d27d596bf3f5190a4ed1c0668a1ad8dc6f85ee4 (by decide +kernel)))
    (singleOK 296 (testTri_ok 593 593 33 0x204 (by decide +kernel))))
    (singleOK 297 (testTri_ok 595 41 25 0x31c86822e1b2b2f385ae701ca2cf7ce343360a63d190a408de762331080fcff6eb69984c52e80cd5f8555cd13ec4d2729e6146b273e6b51dff1fc34f5aee6fbcd67671008d92c9977eb5b9f7b142ea22bf399c40d31906b5eb986746e84f22bc98e59410d144f64a805f0fb3c58ad566e006aef70699ccc4b0ea1ee90cd038523591b459078212f1cea978d7e33e65788172d39b283b6ece8b6b1dad308e6fb8b396a9be45aff87b504c7cf8cec1d347932b048d2781a9a7a29cb1585b1656e84892c4b316dae550f68b8e9bc6c27c96ad5f48c88d4df87058dbdc78160e0c869727d0243157a1b0c366ab5ffe4f3e013cf0d43b89a0eae9fe62154e1073c34f584f5908013e781bd22383fa6a6a6ac3b48f6e89e10870612036743123d520763567757df99ed9310719907b0ae30f8f1c983d7938d1ff3d3fb0228566134593d7a5da08636df418ee09eb8afae619cca8933681dc67f1d1ece4b9cd1df810b5bd47458206b801c83cf68b4a9cad1ddb3a3635cb1aceff2e77af3e8edf27493beef5e981b6fcf87a62c0d81b50279 (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block24 : SpanOK 298 303 :=
  (@joinOK 298 300 303
    (@joinOK 298 299 300
    (@joinOK 298 298 299
    (singleOK 298 (testTri_ok 597 11839 41 0x133b7ea9d77646c1d9b1b39479d3c4b05d59cc369146d1e3d41aac25e493ac011695874241c62e6c1b305e4cb813532127f315c1c30e7ff41fc81f03962ff84fde5fa1270c5f50caa1aa5ceb3ef6c73ca198a07a306615642d3b5742f50e86864470861c1eca6bf59c9f47858113ccec74a57de2335a4e9e48fc561942e76163422b8c4f35d0871dba7eeaf7466503e9848ff5966ec30611f9effc857d2a89f66082ca9cbf403b9ba2aeff054ec6b3e9964da5065a03ac5193144650a13244a172cfe553a845751543a7c1d035c2c90d1a793f32a860296dcac896bbbbfee4e4b64643d79888a18bd247ded9ca8b7c5fa4e7da287e086fa89d658d59b2ef52ab54df0b349efd6a3be51ef73b03b9736efe66b0572cc94bc0f2e16de844ccf640b59be023abe884a7392760f4f4b2d97666c0620ce353d5f11cb0a01b4d96658245a381ef394c33494b74ad90e91ee96c136ec9a304dd596d98e2de68138a2839a2c9fc68cdd073e26bf201d5b3324c8a256b86b7eb5b139106f1f8aed4a7bcab46eed6221ef9ae59f0dc8f20701a692977fc134aa06df40c556baf9165321a34d19d2c17c1356cfbeac0ec271646eaf179435dd0e3f22cc3c2f1dec1c16599371388d1e38423c306582e8e619db37f2669fa24fecc781c1d1d79e17d703fb1107e9f48a6f602fb3ca8f20c27372e7601c45f71a442919b06f228114c91d79bcfd5b5e1de8c3dd6a5f954313eb9fd53c7dbe58633240e827c94f33ae2c9c7247b84a11d396d982fdc27760833fc0d0c8f0517222ae8dc0d64fc77d1548a2f3c9ab0f6251a90f67b54fcd0e3c9683d8fc322b29c760afccb5bbe82938a425bbdcc9fdded2b052110eabd03b62fd6d5b5b19abf2de547b136b9c1ed8c82e840a8ac5e4c23bd84859d7a6361d0780ae3ae2a2620397810b7fd84e48ab6e67c38d359c581abbad6e6da4e8d468de9de932fcbfade7084070aabaa242a27754654408a6efd015e3876760f664ec2cf3e127bce1fe2fc39f3ed198a8d0db14d9b598abce9cf0784f54dc65c479afe2a32f997704d319d6c9204a6dcd81d939ff6ba36655c60e06d7343a91fb8e373a72d3e2653927fe2f60a3e4566fb60fb65a117fd70580f6a108da7a4333988b2cee711686d17adcd2597631e27a2568773026f37c83366406f329bb80a16d6a5d5e23737b7b32506bf78b7f385397f308c20a70fbf91f9bc5d4829b45c87874411f12bbe76a7814fb7fcd3b7ae57b70296cf5c3fcc565899dfbaf64e5e65120d59e5fe3ba7605ec079e4331bc74641e95d246f2a2ea12c79d9c4cf67e913066dec4d94bc02413587ed5accee1a92ceae87389379b155d4a0300ca75d6e4b8ec5cb234533713c59c51ff49d5b584372932d125000ac572c434675a1477755ecf50828605f2fe42c (by decide +kernel)))
    (singleOK 299 (testTri_ok 599 599 33 0x256 (by decide +kernel))))
    (singleOK 300 (testTri_ok 601 601 33 0x1dc (by decide +kernel))))
    (@joinOK 301 302 303
    (@joinOK 301 301 302
    (singleOK 301 (testTri_ok 603 1907 36 0x34749811f9199a10491f8b5ec1930ef13847e8e16c8d70f0905088c2be5af992ecdf3d6272d515da464bd7f9a09c42b8688c786dd049e306c1651f7103db41f26b809639795cd81bc32781a5fa4586ca506c2e5780b23e840cc47b471e0af57a00199847be1c4007b68789db344afb1c2e65258af6df3509ee14f8412c30dd12825b183453f02fcb557c7845ad8c40fe741ca933dea8e73926401f5026b61ce5bea2319a9ba20725997c7be85a9b7ff928d408ecc42916b4cb7e822904609288bc594b9bb1687b366904ed1f3476319fccbf54efed32e1431adc7bb4e4baf236a7d0dc887406ba5590c09e3463b799cdc74d04d12a3445bc98cf8464e5f7a3f49236570366884e2b8032a96b727999cc6e37e7395b73a0bb5476fcc8e7ac9d51fafe523c336fed9181e58ef4cb28d771c370a8025322ae719243f682da9516d6adae0efe481e3a5f428e94c1e0f7352f7cdfda95179bab660501336811511ddb03f9d657918d3377cefe143d15c3b822b8dd6acba7687a93942807ec7a520113fb290c40a6b01e29ce9003c8fb96520522ca6f7f31a8fb77f034969da5250166c809ae79cef917f20a4b7eacd9ab2eb815962578ee6037f16484a0d7311a6e11e5899ed2e8dfb982522a8e736d31b97801e782f7910c830933a88c0e1832bab762708423be914808ee1fb7a53e66481ecc553a5379cd082f8c13bf31da4ce84c4a8770898c9778d9ab60f556ca7d4550feaf7fa3f7bedf37498fce3b9ef60aa059c9b2ec11d63c7b1edeecb09b8f295a395e44f73f75e0789f4b1aaa6724785b76f1207a2902b767bd696489994ec78a36de55d0c91f5b8944791ee555435a60411dc314206cd84f1f5d6f1551115b0f8968aa391fd709bcbb67006692239457852f322c022121bf0e23f554d07e25f03cec527c10fcc125b201857a31355745a83a6965c9250244a611aaa8b0ed26505ab910fffbccf818e8f4fae9fcb78bcb77e324bd4f76d19b61b5f42780bbf88365797e6085feeea5c78015b04b02326b3f5997adc7398a8f012bd8af09651c4410da5c721e91bfe49195a1b1223fdf94bb6769ee4043075d3f47a2ccef2a83712d8963ed066996d56119467177870abea028013bf84dd3e4d4404269420f6ca88d632ad99af (by decide +kernel)))
    (singleOK 302 (testTri_ok 605 9931 41 0x11d5184d6790225707f111f99cb9f20d23520a33bd5742165e3e5e8167ad2a9250330fdf25e7a23c3fd7248c7a363b0cc42cfcacb712cc263e1cc0beb731f87b5a02fc37ea1d2b37a7e6f767ecb0f0fdb7e6d1eff0064ad06ad5f60d18214b7272944ad9ef141bd1a31b916f74bf7de240226fba5ae47ccbb0fd6a0c2c72f6eff30485b3032e9726874f1158b775c55f94a49f371e893acf45a23a22388cf0f9ffe5d741b9790904b11646eefb3f99326dbd44967adf81b1a3b3672b71cc394060a56a09a2fcda808fbcb6b2a3700eeedd6fca24ab3a97179ea6aafcc86e176ed39eb68c2078395d6d435f0f5f92b91c3b6692ef74627033e38f46fa6c36944e80d37e0e4a6e1e3f04ee3502e00ffbbb4d038f999dc492f51b63bc3b95defe71eb90e34f35c721e282e725341cdb3e576b98b0e6f4c26861feea8b49fc06de41c42641dff01225a1975592e8d2b2c525e7c7cabe7981d0c8a6f8e6fd49690c3330dabda2f15222a368a7c5d216cb1a50e688484aaef52993da8d9816e2e6adeef92f7aeed857f7afb4a8a3796a3805a303b52b13db316425203053ba0d21e300989bfec38e73f11be2f3a58f52bf022fd7de72d17f56bf5405f05a332f9ad82b2749d26d69fccc8a27a29dac5333dd391b7baf9a824042fd69fa17c7241ebf7582223ce645a4ae7f7250692066a36f79b7f36d066275926d7ad7ccde59fa95602a23b00b8a50a7de95c8fe3b213a1060698cdcce25f1239e6a64cb415d7d9ba4429484d65a231d08868cc7b0fb3b19534a110734a27d761a6f1031fea14387772c374e7f26ec4643f5efafb2d43240fe19be71940fb7c37ff2d766929e07647406a23b92ef9cc7028a62db7e5d430a9e1cc96375a06bc7c30f9d3c61c679a14a9a4d8ca800e88c7b55384be4b47604d733c03e7fc22dacf4dd16d465ce6064b1c6cfdfe598104444d2e760b490bc1592166905795ef4429eb399f1ec19443fc19df66c79218bb9699eb5411b7198eacdb2abafb2266eaafac972fdb0c24801b80ed585ed9df3b59e5fa3210e1d6a22725b15c50750d95d15f8ab3141cf938385ddfb0bbff44a2d0021a813dca8d48fb34ea443045d5f43fe83c69472c8f0312e38891655e124115340445d67a9e415ad61f99c8dd388939dd4682c4a067229b426880ecbdb5c3fe2f9b088a3fc0842c452614c9bc291b763277a64eeeb32546e8f964b7fb7f2f4f40fd25aa2bc975183efe7570bc1906da45d640bf4941afe6081835c4cffaab1b43a9187c3206c6e5f28d768dbe374e841a1a5b929c4f51be45f892966189440624a02378b67db5008ce8dde2d7233ace99277975619553cc12a1e09ac00b97d95b4388a46c7cb239e8ce2233c4857ba818519de7e1b557022efe085c3233d99d8eba479a72 (by decide +kernel))))
    (singleOK 303 (testTri_ok 607 607 33 0x25e (by decide +kernel)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block25 : SpanOK 304 306 :=
  (@joinOK 304 305 306
    (@joinOK 304 304 305
    (singleOK 304 (testTri_ok 609 43 25 0x89df016d557287a9a5430c7b186ae2a059bb511083f2289086ea6a023622529600293d0449de32ede105f43967c01120f41336e6ffa9fc99a4cd3ebdb7163cbdb674affdb93b7958b8dc9df24abee308b77771cce905a43322df21d92f1a704c09888ab5206d80708fdc5a080f7340c2e2ef77f7092594ec0f7c0ced36a358c541b2e03ba1f59575bcaa184910956f05dfb7d3bf2a8897d213cd63c0ccaa1a240b32bfaf7feda23f4efd03e3cf656e47ed840768f01cb51ff360cc1a5b072dcd767daa66a471e0d9111ac0010e20d6b001d9481afd89479b4632f868f83393034c1217e9e283273500112a7b4fc4c5a06cb2ec96fa285996a1b5eee562119ee19483aaf8a806b610a77d19a05250d947c12409d635f8b25e0731bd3af46d4140b728095b5697b238f878d8c6c5bbfeb4d64617f639ac0fb413856931ae72cf44926218fbe0f395c778db3a3385c352848dce1f09d33d17c0dda7003f52ab3a138821bd4ede5baaf36818c3fe301bfd475f456ecf4bc3c9f86a9f771d8a2e96b59603b308aca61308822abfcae9b386c6d7d26d7cb841fb4e8cd4602568 (by decide +kernel)))
    (singleOK 305 (testTri_ok 611 2767 37 0x279281664732d7afb615b56b5187421600fa84a3cc90a9916c642e00ae55e42fe0cad8a06c7c695d4962dff7f0bf240c415b74f5aee4a0c138bc66d2c01d7694dc5d80cd63242a7f7d3134c71ae65e316a64eb5a3c95408bd0586adead7ab97df5a9e99e6dcd0fd1f4a4ea89eb3f594087094566c3c38f09723e771e52934b67a3a03e1556872960771ef0e43696e460255891970cf50f8778d94abca940991ef51a3338e393a8e5f71cad2ef9b38c524c0e1dcbb61f8db8944106064a3dcca7d88bb24cd40cf779639aee3b02c7ad0bf3e1953872c64e31ed503fc2eac702d8c8659145d08b9a906a7fc7f2b6979b1f0c424c207f34007421445b7bdfc5be87c3f9e6809bd6600f1f668d33eceadcc4e92a2efc1cc3d193d59d5adf4b79f5734688212ccd6135780e84235f08c14953266fd9c3133a69723dcf8fdb57f66964db12666168d897f19e4093c8bc4a0e2acc48a4f43c13cde167b0d6b70ca447508d42546a47f93eacbdf003ffb8d3af93c0e4460a1c0a74790e1ff3ab54e44bd265b40470fc27dfef1de504f7a521240c6ac477dfc73daab0875ebf98f103f0f56cb694a28743b682aea687323aacf5cffadf9cce996cc58c0dcee753723b1e86b40fa3d03653c08e29f7ef202fc7c077949e3b42269183df53e67c6e38c079c9194ba01d135e8a9148f686e13b407341f36334344e30eeb5f1ca7e3db0c204f3dd70d77e45e40edf40f5bbd4b34b6826bc362650fd9fd653e67aa5edad8016d9e272c902dd3bce641fbb52fe2799b2de4748ec4b22d38e895f6dde7ceb119b10409b7169abe15a414bf39e2552635fe15d76882d7db1fd06d240e4de5af49cd2b59aba27771b72751d17e9e417b31c6c025e94529e5d7a6acdeca20b6623b53361f5d9385e6c1843a20b3a73b578fd2f963931d3ef9fddee241931e2889084a6f70cd18a6c1a990836e63b12291887da08d5fa4f443253d552d5899f85865504b3b18a8b9e7c3bef85c841e6a7fccb48ab63a8cf8acc36fa2bd335f763b6f376f5107b0fa00e22bab7ca5b801a755022d07700f391a6d1a6c2e67032b7ad559d8d2b8af06d71b9b069cd0314c2e135449409620e5cf24feba6660127adc9eab2b652dec67ea57bfe415d4f6de1c265f5d79525d601a45be0689407003c52ac32fae0a6d49897053ccc8541929e292fce045bfaf1d2376c197beb7c6600e9f82a8bd32d5f20dd5e187d5 (by decide +kernel))))
    (singleOK 306 (testTri_ok 613 613 33 0x23 (by decide +kernel))))

private theorem complete : SpanOK 154 306 :=
  (@joinOK 154 231 306 (@joinOK 154 195 231 (@joinOK 154 177 195 (@joinOK 154 165 177 (@joinOK 154 159 165 block0 block1) (@joinOK 166 171 177 block2 block3)) (@joinOK 178 189 195 (@joinOK 178 183 189 block4 block5) block6)) (@joinOK 196 213 231 (@joinOK 196 207 213 (@joinOK 196 201 207 block7 block8) block9) (@joinOK 214 225 231 (@joinOK 214 219 225 block10 block11) block12))) (@joinOK 232 273 306 (@joinOK 232 255 273 (@joinOK 232 243 255 (@joinOK 232 237 243 block13 block14) (@joinOK 244 249 255 block15 block16)) (@joinOK 256 267 273 (@joinOK 256 261 267 block17 block18) block19)) (@joinOK 274 291 306 (@joinOK 274 285 291 (@joinOK 274 279 285 block20 block21) block22) (@joinOK 292 303 306 (@joinOK 292 297 303 block23 block24) block25))))

end OddTrinomial

theorem OMA.solution : OMA.R_mo_383495_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh he
  obtain ⟨j,hj⟩ := he
  rw [show n = 2*j+1 by omega]
  exact OddTrinomial.complete j (by omega) (by omega)
