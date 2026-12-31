import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2_H3_R1_H4_R1

/-!
# Finite differences of normalized integer carries

Divide the xth prefix by B^(x+1) and then by choose(r+t,x)^l.
Each of the first t terms of the reversed sum is a polynomial of
degree at most lt. The rth forward difference kills these terms.
For all later terms the binomial expansion and Pascal identity give
products whose forward differences are nonnegative. The term at
index t gives strict positivity. Kummer bounds the denominator of the
difference. A geometric majorant then gives the claimed inequality.

The arithmetic test builds on the row comparison of o4, xg7 and
xg15, with the window and covered ranges separated by gp3.
-/

namespace Carry
open Finset
noncomputable section
abbrev Seq := ℕ → ℚ
def d : ℕ → Seq → ℕ → ℚ
  | 0, f, x => f x
  | k+1, f, x => d k f (x+1) - d k f x
def Good (m : ℕ) (f : Seq) := ∀ k x, x + k ≤ m → 0 ≤ d k f x
def Low (m t : ℕ) (f : Seq) := ∀ k x, x+k ≤ m → t < k → d k f x = 0

variable {m t u : ℕ} {f g : Seq}

lemma dcongr (e : ∀ x, x ≤ m → f x = g x) {k x : ℕ} (h : x+k ≤ m) :
    d k f x = d k g x := by
  induction k generalizing x with
  | zero => exact e x (by omega)
  | succ k ih => rw [d,d,ih (x:=x+1) (by omega), ih (x:=x) (by omega)]

lemma dadd (k : ℕ) (f g : Seq) (x : ℕ) : d k (f+g) x = d k f x + d k g x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [d,ih]; ring

lemma dsub (k : ℕ) (f g : Seq) (x : ℕ) : d k (f-g) x = d k f x - d k g x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [d,ih]; ring

lemma dscale (k : ℕ) (c : ℚ) (f : Seq) (x : ℕ) :
    d k (fun y => c * f y) x = c * d k f x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [d,ih]; ring

lemma dn (k : ℕ) (f : Seq) (x : ℕ) :
    d k (d 1 f) x = d (k+1) f x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [d,ih,ih]; rfl

lemma dshift (k : ℕ) (f : Seq) (x : ℕ) :
    d k (fun y => f (y+1)) x = d k f (x+1) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [d,ih,ih,d]

lemma dprod (k : ℕ) (f g : Seq) (x : ℕ) :
    d (k+1) (f*g) x =
      d k (d 1 f * (fun y => g (y+1))) x + d k (f * d 1 g) x := by
  rw [←dn,←dadd]
  congr 2
  funext y
  simp only [d,Pi.add_apply,Pi.mul_apply]
  ring

lemma Good.next (h : Good (m+1) f) : Good m (d 1 f) := by
  intro k x hx; rw [dn]; exact h _ _ (by omega)
lemma Good.shift (h : Good (m+1) f) : Good m (fun x => f (x+1)) := by
  intro k x hx; rw [dshift]; exact h _ _ (by omega)
lemma Good.mono (h : Good (m+1) f) : Good m f := fun _ _ hx => h _ _ (by omega)
lemma Good.mul (h : Good m f) (q : Good m g) : Good m (f*g) := by
  intro k x hx
  induction k generalizing m f g with
  | zero => exact mul_nonneg (h 0 x hx) (q 0 x hx)
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [dprod]
      exact add_nonneg (ih h.next q.shift (by omega)) (ih h.mono q.next (by omega))

lemma Good.strict (h : Good m f) (q : Good m g) {k x i : ℕ} (hx : x+k ≤ m)
    (hi : i ≤ k) (e : 0 < d i f x) (v : 0 < d (k-i) g (x+i)) :
    0 < d k (f*g) x := by
  induction k generalizing m f g i with
  | zero =>
    have := Nat.eq_zero_of_le_zero hi
    subst i
    exact mul_pos e v
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [dprod]
      cases i with
      | zero =>
        apply add_pos_of_nonneg_of_pos ((h.next.mul q.shift) k x (by omega))
        apply ih h.mono q.next (by omega) (i:=0) (by omega) e
        rw [dn]; exact v
      | succ i =>
        apply add_pos_of_pos_of_nonneg _ ((h.mono.mul q.next) k x (by omega))
        apply ih h.next q.shift (by omega) (i:=i) (by omega)
        · rwa [dn]
        · rw [dshift]; simpa only [Nat.succ_sub_succ_eq_sub, Nat.add_succ] using v

lemma Good.add (h : Good m f) (q : Good m g) : Good m (f+g) := by
  intro k x hx; rw [dadd]; exact add_nonneg (h _ _ hx) (q _ _ hx)
lemma Good.congr (h : Good m f) (e : ∀ x, x ≤ m → f x = g x) : Good m g := by
  intro k x hx; rw [←dcongr e hx]; exact h _ _ hx
lemma Good.bound (h : Good m f) {k x : ℕ} (hx : x+k ≤ m) : d k f x ≤ f (x+k) := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    rw [d,show x+(k+1)=x+1+k by omega]
    exact (sub_le_self _ (h k x (by omega))).trans (ih (by omega))

lemma dconst (k : ℕ) (c : ℚ) (x : ℕ) : d (k+1) (fun _ => c) x = 0 := by
  induction k generalizing x with
  | zero => simp [d]
  | succ k ih => rw [d,ih,ih,sub_self]

lemma good_const {c : ℚ} (hc : 0 ≤ c) : Good m (fun _ => c) := by
  intro k x _
  cases k with
  | zero => exact hc
  | succ k => rw [dconst]

lemma low_const (c : ℚ) : Low m 0 (fun _ => c) := by
  intro k x _ hk
  cases k with
  | zero => omega
  | succ k => rw [dconst]

lemma Low.congr (h : Low m t f) (e : ∀ x, x ≤ m → f x = g x) : Low m t g := by
  intro k x hx hk; rw [←dcongr e hx]; exact h _ _ hx hk

lemma Low.add (h : Low m t f) (q : Low m t g) : Low m t (f+g) := by
  intro k x hx hk; rw [dadd,h k x hx hk,q k x hx hk,add_zero]
lemma Low.sub (h : Low m t f) (q : Low m t g) : Low m t (f-g) := by
  intro k x hx hk; rw [dsub,h k x hx hk,q k x hx hk,sub_zero]

lemma Low.mul (h : Low m t f) (q : Low m u g) : Low m (t+u) (f*g) := by
  intro k x hx hk
  induction k generalizing f g t u m with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [dprod]
      have a : d k (d 1 f * (fun y => g (y+1))) x = 0 := by
        by_cases ht : t=0
        · rw [dcongr (m:=m) (g:=fun _ => 0) (fun y hy => by
            simp only [Pi.mul_apply,h 1 y (by omega) (by omega),zero_mul]) (by omega)]
          cases k with
          | zero => rfl
          | succ k => rw [dconst]
        apply ih (t:=t-1) (u:=u) (m:=m) _ _ (by omega) (by omega)
        · intro j y hy hj; rw [dn]; exact h _ _ (by omega) (by omega)
        · intro j y hy hj; rw [dshift]; exact q _ _ (by omega) hj
      rw [a, zero_add]
      by_cases hu : u=0
      · rw [dcongr (m:=m) (g:=fun _ => 0) (fun y hy => by
          simp only [Pi.mul_apply,q 1 y (by omega) (by omega),mul_zero]) (by omega)]
        cases k with
        | zero => rfl
        | succ k => rw [dconst]
      apply ih (t:=t) (u:=u-1) (m:=m) _ _ (by omega) (by omega)
      · intro j y hy hj; exact h _ _ (by omega) hj
      · intro j y hy hj; rw [dn]; exact q _ _ (by omega) (by omega)

lemma Low.pow (h : Low m t f) (l : ℕ) : Low m (l*t) (f^l) := by
  induction l with
  | zero => rw [pow_zero,zero_mul]; exact low_const 1
  | succ l ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

lemma Good.pow (h : Good m f) (l : ℕ) : Good m (f^l) := by
  induction l with
  | zero => rw [pow_zero]; exact good_const (by norm_num : (0:ℚ) ≤ 1)
  | succ l ih => rw [pow_succ]; exact ih.mul h

lemma Good.decay (h : Good m f) (q : Good m g) (l : ℕ) :
    Good m ((f+g)^l - f^l) := by
  induction l with
  | zero => rw [pow_zero,pow_zero,sub_self]; exact good_const le_rfl
  | succ l ih =>
    rw [show (f+g)^(l+1)-f^(l+1)=((f+g)^l-f^l)*f + g*(f+g)^l by ring]
    exact (ih.mul h).add (q.mul ((h.add q).pow l))

lemma Good.pos (h : Good m f) (q : Good m g) {l : ℕ} (hl : 0 < l)
    (e : 0 < d m g 0) (v : 0 < g m) :
    0 < d m ((f+g)^l - f^l) 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [show (f+g)^(i+1)-f^(i+1)=((f+g)^i-f^i)*f + g*(f+g)^i by ring, dadd]
  have hprev := (h.add q).pow i
  apply add_pos_of_nonneg_of_pos (((h.decay q i).mul h) _ _ (by omega))
  apply q.strict hprev (by omega) le_rfl e
  rw [Nat.sub_self,zero_add,d,Pi.pow_apply,Pi.add_apply]
  exact pow_pos (add_pos_of_nonneg_of_pos (h 0 m (by omega)) v) i

def fall (u : ℕ) (x : ℕ) : ℚ := x.descFactorial u
def inv (c x : ℕ) : ℚ := 1 / ((c:ℚ) - x)

lemma inv_formula {c x k : ℕ} (h : x+k < c) :
    d k (inv c) x = (k.factorial:ℚ) / (c-x).descFactorial (k+1) := by
  induction k generalizing x with
  | zero => simp [d, inv, Nat.cast_sub (show x ≤ c by omega)]
  | succ k ih =>
    rw [d,ih (by omega),ih (by omega), Nat.factorial_succ]
    let z := c-(x+1)
    rw [show c-x=z+1 by dsimp [z]; omega]
    change (k.factorial:ℚ) / z.descFactorial (k+1) - _ = _
    have hk : k+1 ≤ z := by dsimp [z]; omega
    have hp : 0 < z.descFactorial k := Nat.descFactorial_pos.mpr (by omega)
    have he : (z:ℚ) > k := by exact_mod_cast (show k < z by omega)
    rw [Nat.succ_descFactorial_succ z (k+1),Nat.succ_descFactorial_succ z k,
      Nat.descFactorial_succ z k]
    push_cast [Nat.cast_sub (show k ≤ z by omega)]
    have hne : (z:ℚ)-k ≠ 0 := by linarith
    field_simp
    ring

lemma inv_diff {c : ℕ} (hc : m < c) : ∀ k x, x+k ≤ m → 0 < d k (inv c) x := by
  intro k x hx
  rw [inv_formula (by omega)]
  have : 0 < (c-x).descFactorial (k+1) := Nat.descFactorial_pos.mpr (by omega)
  positivity

lemma fall_diff (u : ℕ) : d 1 (fall (u+1)) = fun x => (u+1:ℚ) * fall u x := by
  funext x
  simp only [d,fall,Nat.succ_descFactorial_succ,Nat.descFactorial_succ]
  by_cases e : u ≤ x
  · push_cast [Nat.cast_sub e]; ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show x < u by omega)]
    simp

lemma fall_good (u : ℕ) : Good m (fall u) := by
  induction u with
  | zero => rw [show fall 0 = fun _ => 1 by ext; simp [fall]]; exact good_const (by norm_num)
  | succ u ih =>
    intro k x hx
    cases k with
    | zero => simp only [d,fall]; positivity
    | succ k =>
      rw [←dn, fall_diff, dscale]
      exact mul_nonneg (by positivity) (ih k x (by omega))

lemma fall_strict (u : ℕ) : 0 < d u (fall u) 0 := by
  induction u with
  | zero => simp [d,fall]
  | succ u ih => rw [←dn, fall_diff,dscale]; positivity

lemma low_lin (a b : ℚ) : Low m 1 (fun x => a*x+b) := by
  intro k x hx hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have e : d 1 (fun x => a*x+b) = fun _ => a := by
    funext x; simp only [d]; push_cast; ring
  rw [←dn,e,dconst]

lemma low_fall (u : ℕ) (a b : ℚ) (z : ℕ → ℕ)
    (e : ∀ x, x ≤ m → (z x:ℚ)=a*x+b) :
    Low m u (fun x => ((z x).descFactorial u : ℚ)) := by
  induction u with
  | zero => simpa using (low_const (m:=m) 1)
  | succ u ih =>
    apply (ih.mul (low_lin a (b-u))).congr
    intro x hx
    rw [Pi.mul_apply,Nat.descFactorial_succ]
    by_cases h : u ≤ z x
    · rw [Nat.cast_mul,Nat.cast_sub h,e x hx]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show z x < u by omega)]
      simp

def R (r t u x : ℕ) : ℚ := (r.choose (r-x+u) : ℚ) / (r+t).choose x
def extra (N v x : ℕ) : ℚ := 1 / ((N+v-x).descFactorial v : ℚ)

lemma e_succ {N : ℕ} (hm : m ≤ N) (v : ℕ) (x : ℕ) (hx : x ≤ m) :
    (extra N v * inv (N+v+1)) x = extra N (v+1) x := by
  simp only [Pi.mul_apply, extra,inv]
  rw [show N+(v+1)-x=(N+v-x)+1 by omega, Nat.succ_descFactorial_succ,
    Nat.cast_mul, show N+v-x+1=N+v+1-x by omega, Nat.cast_sub (show x ≤ N+v+1 by omega)]
  rw [one_div, one_div, one_div, mul_inv_rev]

lemma extra_good {N : ℕ} (hm : m ≤ N) (v : ℕ) : Good m (extra N v) := by
  induction v with
  | zero => rw [show extra N 0 = fun _ => 1 by ext; simp [extra]]; exact good_const (by norm_num)
  | succ v ih =>
    have h : Good m (inv (N+v+1)) := fun k x hx => (inv_diff (by omega : m < N+v+1) k x hx).le
    exact (ih.mul h).congr (e_succ hm v)

lemma ratio_lo {r x : ℕ} (hx : x ≤ r) (hu : u ≤ t) :
    R r t u x = fall u x * ((r+t-x).descFactorial (t-u) : ℚ) / (r+t).descFactorial t := by
  unfold R fall
  by_cases h : u ≤ x
  · rw [Nat.cast_choose ℚ (by omega : r-x+u ≤ r), Nat.cast_choose ℚ (by omega : x ≤ r+t)]
    have h₁ := Nat.factorial_mul_descFactorial h
    have h₂ := Nat.factorial_mul_descFactorial (by omega : t-u ≤ r+t-x)
    have h₃ := Nat.factorial_mul_descFactorial (by omega : t ≤ r+t)
    rw [show r+t-x-(t-u)=r-x+u by omega] at h₂
    rw [show r+t-t=r by omega] at h₃
    rw [show r-(r-x+u)=x-u by omega,←h₃,←h₂,←h₁]
    have : 0 < x.descFactorial u := Nat.descFactorial_pos.mpr h
    have : 0 < (r+t-x).descFactorial (t-u) := Nat.descFactorial_pos.mpr (by omega)
    have : 0 < (r+t).descFactorial t := Nat.descFactorial_pos.mpr (by omega)
    push_cast
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : r < r-x+u),Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : x < u)]
    simp

lemma ratio_hi {r x v : ℕ} (hx : x ≤ r) :
    R r t (t+v) x = (fall (t+v) x * extra (r+t) v x) * (1 / ((r+t).descFactorial t : ℚ)) := by
  unfold R fall extra
  by_cases h : t+v ≤ x
  · rw [Nat.cast_choose ℚ (by omega : r-x+(t+v) ≤ r), Nat.cast_choose ℚ (by omega : x ≤ r+t)]
    have h₁ := Nat.factorial_mul_descFactorial h
    have h₂ := Nat.factorial_mul_descFactorial (by omega : v ≤ r+t+v-x)
    have h₃ := Nat.factorial_mul_descFactorial (by omega : t ≤ r+t)
    rw [show r+t+v-x-v=r+t-x by omega] at h₂
    rw [show r+t-t=r by omega] at h₃
    rw [show r-(r-x+(t+v))=x-(t+v) by omega,show r-x+(t+v)=r+t+v-x by omega,←h₃,←h₂,←h₁]
    have : 0 < x.descFactorial (t+v) := Nat.descFactorial_pos.mpr h
    have : 0 < (r+t+v-x).descFactorial v := Nat.descFactorial_pos.mpr (by omega)
    have : 0 < (r+t).descFactorial t := Nat.descFactorial_pos.mpr (by omega)
    push_cast
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : r < r-x+(t+v)),Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : x < t+v)]
    simp

lemma r_low {r : ℕ} (hm : m ≤ r) (hu : u ≤ t) : Low m t (R r t u) := by
  have h₁ := low_fall (m:=m) u 1 0 id (by intros; simp)
  have h₂ := low_fall (m:=m) (t-u) (-1) (r+t) (fun x => r+t-x) (by
    intro x hx; rw [Nat.cast_sub (show x ≤ r+t by omega)]; push_cast; ring)
  have h := (h₁.mul h₂).mul (low_const (1/((r+t).descFactorial t:ℚ)))
  rw [show u+(t-u)+0=t by omega] at h
  apply h.congr
  intro x hx
  rw [ratio_lo (by omega : x ≤ r) hu]; simp only [Pi.mul_apply,fall,id]; ring

lemma r_good {r : ℕ} (hm : m ≤ r) (hu : t ≤ u) : Good m (R r t u) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hu
  have hc := good_const (m:=m) (show 0 ≤ 1/((r+t).descFactorial t:ℚ) by positivity)
  apply (((fall_good _).mul (extra_good (by omega : m ≤ r+t) v)).mul hc).congr
  intro x hx
  exact (ratio_hi (by omega : x ≤ r)).symm

lemma r_strict {r : ℕ} (hm : m ≤ r) (ht : t < m) : 0 < d m (R r t (t+1)) 0 := by
  have he : ∀ x, x ≤ m → R r t (t+1) x =
      (1/((r+t).descFactorial t:ℚ)) * (fall (t+1) * inv (r+t+1)) x := by
    intro x hx
    rw [ratio_hi (by omega : x ≤ r), ← e_succ (by omega : m ≤ r+t) 0 x hx]
    simp [Pi.mul_apply,extra,mul_comm]
  rw [dcongr he (show 0+m ≤ m by omega), dscale]
  have hd : 0 < (r+t).descFactorial t := Nat.descFactorial_pos.mpr (by omega)
  apply mul_pos (by positivity)
  have hv := inv_diff (by omega : m < r+t+1)
  exact (fall_good (m:=m) (t+1)).strict (fun k x hx => (hv k x hx).le)
    (by omega) ht (fall_strict _) (hv _ _ (by omega))

def G (r t l s : ℕ) : Seq := (R r t s + R r t (s+1))^l - R r t s ^l
variable {r l s : ℕ}

lemma g_low (hm : m ≤ r) (hs : s < t) (ht : l*t < m) : d m (G r t l s) 0 = 0 := by
  have lo := r_low hm hs.le
  exact (((lo.add (r_low hm hs)).pow l).sub (lo.pow l)) m 0 (by omega) ht

lemma g_good (hm : m ≤ r) (hs : t ≤ s) : Good m (G r t l s) :=
  (r_good hm hs).decay (r_good hm (by omega : t ≤ s+1)) l

lemma g_strict (hm : m ≤ r) (ht : t < m) (hl : 0 < l) : 0 < d m (G r t l t) 0 := by
  apply (r_good hm (le_refl t)).pos (r_good hm (by omega : t ≤ t+1)) hl (r_strict hm ht)
  have h : 0 < r.choose (r-m+(t+1)) := Nat.choose_pos (by omega)
  have q : 0 < (r+t).choose m := Nat.choose_pos (by omega)
  unfold R; positivity

def F (r l : ℕ) (i : ℕ) : ℤ := ((r+1).choose i:ℤ)^l - (r.choose i:ℤ)^l

lemma g_eval {x : ℕ} (hx : x ≤ r) (s : ℕ) :
    G r t l s x = (F r l (x-s) : ℚ) / ((r+t).choose x:ℚ)^l := by
  simp only [G,Pi.sub_apply,Pi.pow_apply,Pi.add_apply,R,F,Int.cast_sub,Int.cast_pow,Int.cast_natCast,
    ←add_div,div_pow,←sub_div]
  by_cases h : s ≤ x
  · have e := Nat.choose_succ_succ r (r-x+s)
    rw [show r-x+(s+1)=(r-x+s).succ by omega, ← Nat.cast_add,←e,
      show (r-x+s).succ=r+1-(x-s) by omega,Nat.choose_symm (show x-s ≤ r+1 by omega),
      show r-x+s=r-(x-s) by omega, Nat.choose_symm (show x-s ≤ r by omega)]
  · rw [Nat.choose_eq_zero_of_lt (by omega : r < r-x+s), Nat.choose_eq_zero_of_lt (by omega : r < r-x+(s+1)),
      Nat.sub_eq_zero_of_le (by omega : x ≤ s)]
    simp

lemma ratio_choose (ht : 0 < t) (hr : r ≤ l*(t+1)) (hs : t ≤ s) :
    (r+1).choose s ≤ (r+t).choose r * (l+1)^(s-t) := by
  induction s,hs using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,pow_zero,mul_one,←Nat.choose_symm (show r ≤ r+t by omega),
      Nat.add_sub_cancel_left]
    exact Nat.choose_le_choose _ (by omega)
  | succ i hi ih =>
    have h : r+1-i ≤ (l+1)*(i+1) := by nlinarith [Nat.sub_le (r+1) i, Nat.mul_le_mul_left l hi]
    rw [show i+1-t=i-t+1 by omega,pow_succ,←mul_assoc]
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
    rw [Nat.choose_succ_right_eq,mul_assoc _ (l+1)]
    exact Nat.mul_le_mul ih h

lemma g_bound (ht : 0 < t) (hr : r ≤ l*(t+1)) (hs : t ≤ s) (hu : s ≤ r) :
    G r t l s r ≤ ((↑l+1:ℚ)^l)^(s-t+1) := by
  rw [g_eval le_rfl,F]
  push_cast
  have he : 0 < ((r+t).choose r:ℚ) := by exact_mod_cast Nat.choose_pos (by omega : r ≤ r+t)
  have hh : ((r+1).choose (r-s):ℚ) ≤ ((r+t).choose r:ℚ) * (l+1:ℚ)^(s-t+1) := by
    rw [show r-s=r+1-(s+1) by omega,Nat.choose_symm (by omega : s+1 ≤ r+1)]
    have bd := ratio_choose ht hr (show t ≤ s+1 by omega)
    rw [show s+1-t=s-t+1 by omega] at bd
    exact_mod_cast bd
  apply (div_le_iff₀ (by positivity : (0:ℚ) < ((r+t).choose r:ℚ)^l)).mpr
  apply le_trans (sub_le_self _ (by positivity))
  rw [mul_comm, ←pow_mul,Nat.mul_comm l, pow_mul, ←mul_pow]
  exact pow_le_pow_left₀ (by positivity) hh _

lemma dsum (k x : ℕ) (S : Finset ℕ) (f : ℕ → Seq) :
    d k (fun y => ∑ i ∈ S, f i y) x = ∑ i ∈ S, d k (f i) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [d,ih,Finset.sum_sub_distrib]

def S (r t l : ℕ) (B : ℚ) (x : ℕ) :=
  ∑ i ∈ range (r+1), (1/B^(i+1)) * G r t l i x

lemma estimate (hr : r ≤ l*(t+1)) (ht : l*t < r) (htp : 0 < t) (hl : 0 < l)
    {B : ℚ} (hb : (l+1:ℚ)^l < B) :
    0 < d r (S r t l B) 0 ∧
    d r (S r t l B) 0 * (B-(l+1:ℚ)^l) * B^t ≤ (l+1:ℚ)^l := by
  have hp : 0 < B := lt_trans (by positivity) hb
  have ht' : t < r := lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right t hl) ht
  unfold S
  rw [dsum r 0 _ (fun i x => (1/B^(i+1))*G r t l i x)]
  simp only [dscale]
  constructor
  · apply sum_pos' (fun i _ => ?_)
    · exact ⟨t,mem_range.mpr (by omega), mul_pos (by positivity) (g_strict (le_refl r) ht' hl)⟩
    rcases lt_or_ge i t with hi|hi
    · rw [g_low (le_refl r) hi ht,mul_zero]
    · exact mul_nonneg (by positivity) (g_good (le_refl r) hi r 0 (by omega))
  · let H := (l+1:ℚ)^l
    have he : H < B := hb
    let A := fun j : ℕ => H^(j-t+1) * B^t / B^(max t j)
    have tel : (∑ i ∈ range (r+1), (A i - A (i+1))) = A 0 - A (r+1) :=
      Finset.sum_range_sub' A (r+1)
    rw [sum_mul,sum_mul]
    apply le_trans (b:=∑ i ∈ range (r+1), (A i - A (i+1)))
    · apply sum_le_sum
      intro i hi0
      rcases lt_or_ge i t with hi|hi
      · rw [g_low (le_refl r) hi ht]
        simp [A,Nat.sub_eq_zero_of_le hi.le,Nat.sub_eq_zero_of_le (show i+1 ≤ t by omega),max_eq_left hi.le,max_eq_left (show i+1 ≤ t by omega)]
      · have v : d r (G r t l i) 0 ≤ H^(i-t+1) := by
          have := (g_good (l:=l) (le_refl r) hi).bound (by omega : 0+r ≤ r)
          rw [zero_add] at this
          exact this.trans (g_bound htp hr hi (Nat.le_of_lt_succ (mem_range.mp hi0)))
        simp only [A,max_eq_right hi,max_eq_right (show t ≤ i+1 by omega)]
        calc
          _ ≤ 1/B^(i+1)*H^(i-t+1)*(B-H)*B^t := by gcongr
          _ = _ := by
            rw [show i+1-t=i-t+1 by omega, pow_succ H (i-t+1),pow_succ B i]
            field_simp
    · rw [tel]
      apply le_trans (sub_le_self _ (by unfold A H; positivity))
      simp [A,H,hp.ne']

lemma S_int {B x : ℕ} (hx : x ≤ r) (ha : 0 < B)
    (e : (B:ℤ)^(x+1) ∣ ∑ i ∈ range (x+1), (B:ℤ)^i * F r l i) :
    ∃ z : ℤ, ((r+t).lcmUpto:ℚ)^l * S r t l (B:ℚ) x = z := by
  let b := (B:ℚ)
  have bp : 0 < b := by unfold b; positivity
  let C : ℚ := (r+t).choose x
  have cp : 0 < C := by unfold C; exact_mod_cast Nat.choose_pos (by omega : x ≤ r+t)
  obtain ⟨z,hz⟩ := e
  have hq : (∑ i ∈ range (x+1), b^i * (F r l i:ℚ)) = b^(x+1)*(z:ℚ) := by
    dsimp [b]; exact_mod_cast hz
  have eq : C^l * S r t l b x = (z:ℚ) := by
    apply (mul_left_cancel₀ (pow_ne_zero (x+1) bp.ne'))
    rw [← hq]
    unfold S
    rw [mul_sum,mul_sum,show r+1=x+1+(r-x) by omega,sum_range_add]
    have tail : (∑ i ∈ range (r-x), b^(x+1) * (C^l *
        (1/b^(x+1+i+1)*G r t l (x+1+i) x))) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [g_eval hx, Nat.sub_eq_zero_of_le (by omega : x ≤ x+1+i)]
      simp [F]
    rw [tail,add_zero,←sum_range_reflect (fun i => b^i * (F r l i:ℚ)) (x+1)]
    apply sum_congr rfl
    intro i hi
    have hu : i ≤ x := by simpa using mem_range.mp hi
    rw [g_eval hx,show x+1-1-i=x-i by omega,show b^(x+1)=b^(x-i)*b^(i+1) by
      rw [←pow_add,show x-i+(i+1)=x+1 by omega]]
    change _ * (C^l * (_ * (_ / C^l))) = _
    field_simp
  obtain ⟨w,hw⟩ := Chebyshev.choose_dvd_lcmUpto (by omega : x ≤ r+t)
  refine ⟨(w:ℤ)^l * z, ?_⟩
  rw [hw]; push_cast
  change (C * (w:ℚ))^l * S r t l b x = _
  rw [mul_pow,mul_comm (C^l),mul_assoc,eq]

lemma d_int {H : ℚ} (e : ∀ x, x ≤ m → ∃ z : ℤ, H*f x = z)
    {k x : ℕ} (h : x+k ≤ m) : ∃ z : ℤ, H*d k f x = z := by
  induction k generalizing x with
  | zero => exact e x h
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih (x:=x+1) (by omega)
    obtain ⟨b,hb⟩ := ih (x:=x) (by omega)
    exact ⟨a-b,by rw [d,mul_sub,ha,hb,Int.cast_sub]⟩

end
end Carry

open Carry Finset

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2_H3_R1_H4_R1.H1 := by
  intro B r l t hl htp ht hr hb e
  have hq : (l+1:ℚ)^l < (B:ℚ) := by exact_mod_cast hb
  have hpB : 0 < B := lt_of_le_of_lt (by omega : 0 ≤ (l+1)^l) hb
  obtain ⟨hp,hbnd⟩ := estimate hr ht htp hl hq
  have h := d_int (m:=r) (fun x hx => S_int (t:=t) (l:=l) hx hpB (e x hx)) (show 0+r ≤ r by omega)
  obtain ⟨z,hz⟩ := h
  have H : 0 < (r+t).lcmUpto := Nat.lcmUpto_pos _
  have hz' : (0:ℚ) < z := hz ▸ (by positivity : (0:ℚ) < ((r+t).lcmUpto:ℚ)^l * d r (S r t l (B:ℚ)) 0)
  have hzi : 0 < z := by exact_mod_cast hz'
  have hu : (1:ℚ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have bound := mul_le_mul_of_nonneg_left hbnd (by positivity : 0 ≤ ((r+t).lcmUpto:ℚ)^l)
  rw [←mul_assoc,←mul_assoc,hz] at bound
  have eb := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hq.le))
    (by positivity : 0 ≤ (B:ℚ)^t)).trans bound
  rw [one_mul] at eb
  apply (Nat.cast_le (α:=ℚ)).mp
  push_cast [Nat.cast_sub hb.le]
  exact eb
