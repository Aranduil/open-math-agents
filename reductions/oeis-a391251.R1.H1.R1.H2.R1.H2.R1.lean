import OMAReductions.R_oeis_a391251_R1_H1_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A391251
-- Uses @planet-poler-egion's bConcat and the parent derivative lemmas.
-- Block identity from Dilcher and Tomkins, Integers 18 (2018), Lemma 2.1.

/-!
# A signed remainder obstruction for separated Stern squares

Write A,L,C for the three integer coefficients in the parent. For every
allowed pair I show C > 0 and K q (L-2 C) > 2 r A, where K is the first
power of two strictly larger than both r² and 2qr. This strengthens my
linear case estimate from #421098. It gives a unique possible signed
residue v = A t + L for an integral root t. We need only check a positive
divisor of C obtained by one remainder operation, with opposite conventions
for the two signs of A. Neither test involves a discriminant or a search
over square roots. The finite calculation is separate from this reduction.
-/
namespace OMA.R_oeis_a391251_R1_H1_R1_H2_R1_H2_R1

open Polynomial OMA.S_oeis_a391251 OMA.R_oeis_a391251_R1_H1_R1
  OMA.R_oeis_a391251_R1_H1_R1_H2_R1

set_option maxHeartbeats 6000000 in
theorem skew :
  ∀ f : ℕ → ℤ, f 0 = 0 → f 1 = 0 →
    (∀ n : ℕ, f (2*n) = 2*f n + (n:ℤ)) →
    (∀ n : ℕ, f (2*n+1) = f n + f (n+1)) →
    ∀ q r : ℕ, Odd q → Odd r → ¬ (q=1 ∧ r=1) →
      let d := Nat.log 2 (max (r^2) (2*(q*r))) + 1
      let E := fun u : ℕ => let n := 2^(d+u)*q+r; f (n^2) - 2*(n:ℤ)*f n
      let A := E 2 - 3*E 1 + 2*E 0
      let L := 15*E 1 - 12*E 0 - 3*E 2
      let C := 16*E 0 - 12*E 1 + 2*E 2
      let K : ℕ := 2^d
      0 < C ∧ (K:ℤ)*q*(L-2*C) > 2*(r:ℤ)*A := by
  intro f f_z f_o f_even f_odd
  let u (f : ℕ → ℤ) (a : ℕ) := (a:ℤ) + f (a+1) - f a
  let h (f : ℕ → ℤ) (K b : ℕ) := f (K-b) + f b - (b:ℤ)
  let D (f : ℕ → ℤ) (K b : ℕ) := (K:ℤ) + h f K (b+1) - h f K b

  have ident (n : ℕ) : f n = (derivative (B n)).eval 2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ 1
      · interval_cases n <;> simp [f_z,f_o,B]
      let j := n/2
      have hj : n = 2*j ∨ n = 2*j+1 := by dsimp [j]; omega
      have h1 := ih j (by omega)
      rcases hj with he|he
      · rw [he,f_even,evenD,h1]
      · have h2 := ih (j+1) (by omega)
        rw [he,f_odd,oddD,h1,h2]

  have block {K : ℕ} (hk : ∃ d : ℕ, K = 2^d) (a b : ℕ) (hb : b ≤ K) :
      f (K*a+b) = (K:ℤ)*f a + (a:ℤ)*h f K b + f b + (b:ℤ)*u f a := by
    obtain ⟨d,rfl⟩ := hk
    unfold h u
    simp only [ident]
    rw [bConcat a d b hb,map_add,derivative_mul,derivative_mul]
    simp only [eval_add,eval_mul,value,Nat.cast_sub hb,Nat.cast_add,Nat.cast_one]
    ring

  have bounds (n : ℕ) : 0 ≤ f n ∧ 4*f n ≤ (n:ℤ)^2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ 1
      · interval_cases n <;> simp [f_z,f_o]
      let j := n/2
      have hj : n = 2*j ∨ n = 2*j+1 := by dsimp [j]; omega
      have h1 := ih j (by omega)
      have hp : 1 ≤ (j:ℤ) := by omega
      rcases hj with he|he
      · rw [he,f_even]
        push_cast
        by_cases hx : j = 1
        · simp [hx,f_o]
        have : 2 ≤ (j:ℤ) := by omega
        constructor <;> nlinarith [h1.1,h1.2]
      · have h2 := ih (j+1) (by omega)
        rw [he,f_odd]
        push_cast at *
        constructor <;> nlinarith [h1.1,h1.2,h2.1,h2.2]

  have ueven (n : ℕ) : u f (2*n) = u f n := by
    unfold u
    rw [f_even,f_odd]
    push_cast
    ring

  have uodd (n : ℕ) : u f (2*n+1) = 2*(n:ℤ)+2+u f n := by
    unfold u
    rw [show 2*n+1+1=2*(n+1) by omega,f_even,f_odd]
    push_cast
    ring

  have ubounds (n : ℕ) : 0 ≤ u f n ∧ u f n ≤ 2*(n:ℤ) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · simp [hn,u,f_o,f_z]
      let j := n/2
      have hj : n = 2*j ∨ n = 2*j+1 := by dsimp [j]; omega
      have h1 := ih j (by omega)
      rcases hj with he|he
      · rw [he,ueven]; omega
      · rw [he,uodd]; omega

  have ulow {n : ℕ} (hn : Odd n) : (n:ℤ)+1 ≤ u f n := by
    obtain ⟨j,rfl⟩ := hn
    rw [uodd]
    have := ubounds j
    omega

  have uone : u f 1 = 2 := by
    have := ulow (n:=1) (by decide)
    have := (ubounds 1).2
    omega

  have hdouble {K b : ℕ} (hk : ∃ d : ℕ, K = 2^d) (hb : b ≤ K) :
      h f (2*K) b = 2*h f K b + (K:ℤ) := by
    have t := block hk 1 (K-b) (by omega)
    unfold h at *
    rw [f_o,uone,show K-(K-b)=b by omega,show K*1+(K-b)=2*K-b by omega] at t
    omega

  have heven (K b : ℕ) (hb : b ≤ K) : h f (2*K) (2*b) = 2*h f K b + (K:ℤ) := by
    unfold h
    rw [← Nat.mul_sub_left_distrib,f_even,f_even]
    omega

  have hodd (K b : ℕ) (hb : b < K) :
      h f (2*K) (2*b+1) = h f K b + h f K (b+1) := by
    unfold h
    rw [show 2*K-(2*b+1)=2*(K-(b+1))+1 by omega,f_odd,f_odd,
      show K-(b+1)+1=K-b by omega]
    omega

  have hdblarg {d b : ℕ} (hb : 0 < b) (ht : 2*b ≤ 2^d) :
      h f (2^d) (2*b) = h f (2^d) b := by
    cases d with
    | zero => simp only [pow_zero] at ht; omega
    | succ d =>
      rw [pow_succ'] at ht ⊢
      rw [heven _ _ (by omega),hdouble ⟨d,rfl⟩ (by omega)]

  have hbounds (d b : ℕ) (hb : 1 ≤ b) (ht : b ≤ 2^d) :
      4*f (2^d)-(2:ℤ)^d*((b:ℤ)+3) ≤ 4*h f (2^d) b ∧
      h f (2^d) b ≤ f (2^d)-(2:ℤ)^d := by
    induction d generalizing b with
    | zero =>
      simp only [pow_zero] at ht
      have : b = 1 := by omega
      norm_num [this,h,f_o,f_z]
    | succ d ih =>
      rw [pow_succ'] at ht
      rw [pow_succ',pow_succ' (2:ℤ),f_even]
      push_cast
      have hp : 0 < (2:ℤ)^d := by positivity
      let j := b/2
      have hj : b=2*j ∨ b=2*j+1 := by dsimp [j]; omega
      rcases hj with he|he
      · rw [he,heven _ _ (by omega)]
        have hh := ih j (by omega) (by omega)
        push_cast
        constructor <;> nlinarith [hh.1,hh.2,mul_nonneg hp.le (Int.natCast_nonneg j)]
      · rw [he,hodd _ _ (by omega)]
        have hh := ih (j+1) (by omega) (by omega)
        by_cases hz : j=0
        · rw [hz] at hh ⊢
          rw [show h f (2^d) 0=f (2^d) by simp [h,f_z]]
          push_cast at *
          constructor <;> linarith [hh.1,hh.2]
        have gg := ih j (by omega) (by omega)
        by_cases ho : j=1
        · rw [ho] at gg ⊢
          rw [show (1:ℕ)+1=2*1 by rfl,hdblarg (by omega) (by omega)]
          push_cast at *
          constructor <;> linarith [gg.1,gg.2]
        have hj' : 2 ≤ (j:ℤ) := by omega
        push_cast at *
        constructor <;> nlinarith [hh.1,hh.2,gg.1,gg.2,
          mul_le_mul_of_nonneg_left hj' hp.le]

  have Dlow {K x : ℕ} (hx : Odd x) (hk : K%2=0) (ht : 2*x < 2*K) :
      ((2*K:ℕ):ℤ) ≤ 2*D f (2*K) (2*x) := by
    have h1 := ulow hx
    have h2 := ubounds ((K-1-x)/2)
    unfold D h
    rw [show 2*K-(2*x+1)=2*(K-1-x)+1 by omega,show 2*K-2*x=2*(K-x) by omega,
        f_odd,f_odd,f_even,f_even,show K-1-x+1=K-x by omega]
    have h3 : u f (K-1-x) ≤ (K-1-x:ℕ) := by
      obtain ⟨j,hj⟩ := hx
      have he : K-1-x=2*((K-1-x)/2) := by omega
      rw [he,ueven]
      omega
    unfold u at h1 h3
    rw [show K-1-x+1=K-x by omega] at h3
    omega

  have ublock {K : ℕ} (hk : ∃ d : ℕ, K = 2^d) (a b : ℕ) (hb : b < K) :
      u f (K*a+b) = (a:ℤ)*D f K b + u f b + u f a := by
    unfold u D
    rw [show K*a+b+1=K*a+(b+1) by omega,
        block hk a b hb.le,block hk a (b+1) (by omega)]
    unfold u
    push_cast
    ring

  let E (f : ℕ → ℤ) (n : ℕ) := f (n^2)-2*(n:ℤ)*f n

  let a (f : ℕ → ℤ) (K q r : ℕ) :=
    (K:ℤ)*E f q + (q:ℤ)^2*(h f K (2*(q*r))+h f K (r^2)-2*h f K r)

  let b (f : ℕ → ℤ) (K q r : ℕ) :=
    (K:ℤ)*(f (2*(q*r))-2*(r:ℤ)*f q-2*(q:ℤ)*f r+
      2*(q:ℤ)*r*(u f (q^2)-u f q)) +
    2*(q:ℤ)*r*(h f K (r^2)-h f K r) + ((q:ℤ)*r)^2*D f K (2*(q*r))

  let c (f : ℕ → ℤ) (q r : ℕ) :=
    E f r + (r:ℤ)^2*(u f (q^2)+u f (q*r)-2*u f q)

  have expand {K q r : ℕ} (hk : ∃ d : ℕ, K = 2^d) (hr : r ≤ K)
      (hs : r^2 ≤ K) (hw : 2*(q*r) < K) :
      E f (K*q+r) = (K:ℤ)*a f K q r + b f K q r + c f q r := by
    unfold a b c E
    rw [show (K*q+r)^2 = K*(K*q^2+2*(q*r))+r^2 by ring,
      block hk _ _ hs,block hk _ _ hw.le,
      ublock hk _ _ hw,ueven,block hk q r hr]
    push_cast
    ring

  have rescale {K q r : ℕ} (hk : ∃ d : ℕ, K = 2^d) (hr : r ≤ K)
      (hs : r^2 ≤ K) (hw : 2*(q*r) < K) :
      a f (2*K) q r = 2*a f K q r ∧ b f (2*K) q r = 2*b f K q r := by
    unfold a b D
    rw [hdouble hk hr,hdouble hk hs,hdouble hk hw.le,
        hdouble hk (show 2*(q*r)+1 ≤ K by omega)]
    push_cast
    constructor <;> ring

  have samples {K q r : ℕ} (hk : ∃ d : ℕ, K = 2^d) (hr : r ≤ K)
      (hs : r^2 ≤ K) (hw : 2*(q*r) < K) :
      let e0 := E f (K*q+r)
      let e1 := E f (2*K*q+r)
      let e2 := E f (2*(2*K)*q+r)
      e2-3*e1+2*e0 = 6*(K:ℤ)*a f K q r ∧
      15*e1-12*e0-3*e2 = 6*b f K q r ∧
      16*e0-12*e1+2*e2 = 6*c f q r := by
    have dbl {t : ℕ} (h : ∃ d : ℕ, t=2^d) : ∃ d : ℕ, 2*t=2^d := by
      obtain ⟨d,rfl⟩ := h
      exact ⟨d+1,(pow_succ' _ _).symm⟩
    have hk1 := dbl hk
    have hk2 := dbl hk1
    have j := rescale hk hr hs hw
    have l := rescale hk1 (show r ≤ 2*K by omega) (show r^2 ≤ 2*K by omega)
      (show 2*(q*r)<2*K by omega)
    dsimp only
    rw [expand hk hr hs hw, expand hk1 (by omega) (by omega) (by omega),
        expand hk2 (by omega) (by omega) (by omega),l.1,l.2,j.1,j.2]
    push_cast
    refine ⟨?_,?_,?_⟩ <;> ring

  have cpos {q r : ℕ} (hq : Odd q) (hr : Odd r) (hne : ¬(q=1 ∧ r=1)) :
      0 < c f q r := by
    have q1 := ulow (hq.mul hq)
    rw [← sq] at q1
    have q2 := ulow (hq.mul hr)
    have q3 := (ubounds q).2
    have r1 : 1 ≤ (r:ℤ) := by obtain ⟨j,rfl⟩ := hr; omega
    have pos : 0 < 2*((q:ℤ)^2+(q:ℤ)*r+2-4*(q:ℤ))-(r:ℤ) := by
      by_cases eq : q=1
      · have : 3 ≤ (r:ℤ) := by obtain ⟨j,rfl⟩ := hr; omega
        rw [eq]
        push_cast
        linarith
      have qp : 3 ≤ (q:ℤ) := by obtain ⟨j,rfl⟩ := hq; omega
      nlinarith [mul_nonneg (sub_nonneg.mpr qp) (sub_nonneg.mpr r1)]
    push_cast at q1 q2
    have hpos := mul_pos (show 0 < (r:ℤ)^2 by positivity) pos
    unfold c E
    linarith only [hpos,(bounds (r^2)).1,
      mul_le_mul_of_nonneg_left (bounds r).2 (Int.natCast_nonneg r),
      mul_le_mul_of_nonneg_left q1 (sq_nonneg (r:ℤ)),
      mul_le_mul_of_nonneg_left q2 (sq_nonneg (r:ℤ)),
      mul_le_mul_of_nonneg_left q3 (sq_nonneg (r:ℤ))]

  have cupper (q r : ℕ) :
      4*c f q r ≤ (r:ℤ)^2*((r:ℤ)^2+8*(q:ℤ)^2+8*(q:ℤ)*r) := by
    have u1 := (ubounds (q^2)).2
    have u2 := (ubounds (q*r)).2
    have h1 := (bounds (r^2)).2
    push_cast at u1 u2 h1
    unfold c E
    linarith only [h1,mul_nonneg (Int.natCast_nonneg r) (bounds r).1,
      mul_le_mul_of_nonneg_left u1 (sq_nonneg (r:ℤ)),
      mul_le_mul_of_nonneg_left u2 (sq_nonneg (r:ℤ)),
      mul_nonneg (sq_nonneg (r:ℤ)) (ubounds q).1]

  /- Eliminating the potentially large reflected block of r squared
  by subtracting a multiple of the leading coefficient. -/
  have eliminate {K q r : ℕ} :
      (q:ℤ)*b f K q r - 2*(r:ℤ)*a f K q r =
      (K:ℤ)*((q:ℤ)*f (2*(q*r))+2*(q:ℤ)*r*f q-2*(q:ℤ)^2*f r+
        2*(q:ℤ)^2*r*(u f (q^2)-u f q)-2*(r:ℤ)*f (q^2)) +
      2*(q:ℤ)^2*r*(h f K r-h f K (2*(q*r))) + (q:ℤ)*((q:ℤ)*r)^2*D f K (2*(q*r)) := by
    unfold a b E
    ring

  have bbound {K q r : ℕ} (hk : ∃ d : ℕ, K=2^d) (hq : Odd q) (hr : Odd r)
      (hw : 2*(q*r)<K) (hd : (K:ℤ) ≤ 2*D f K (2*(q*r))) :
      (q:ℤ)*(K:ℤ)*q*r*(((q:ℤ)-2)*r+3*(q:ℤ)^2-8*(q:ℤ)+7) ≤ 2*((q:ℤ)*b f K q r-2*(r:ℤ)*a f K q r) := by
    have qp : 0 < q := by obtain ⟨j,rfl⟩ := hq; omega
    have rp : 0 < r := by obtain ⟨j,rfl⟩ := hr; omega
    have qr : r ≤ q*r := Nat.le_mul_of_pos_left _ qp
    have hh : (K:ℤ)*(1-(r:ℤ)) ≤ 4*(h f K r-h f K (2*(q*r))) := by
      obtain ⟨d,rfl⟩ := hk
      have h1 := (hbounds d r rp (by omega)).1
      have h2 := (hbounds d (2*(q*r)) (by omega) hw.le).2
      push_cast
      linarith only [h1,h2]
    have hu : (q:ℤ)^2+1-2*(q:ℤ) ≤ u f (q^2)-u f q := by
      have hv := ulow (hq.mul hq)
      rw [← sq] at hv
      push_cast at hv
      linarith only [hv,(ubounds q).2]
    have fw : (q:ℤ)*r ≤ f (2*(q*r)) := by
      rw [f_even]
      push_cast
      linarith only [(bounds (q*r)).1]
    have ff := (bounds (q^2)).2
    push_cast at ff
    linarith only [eliminate (K:=K) (q:=q) (r:=r),
      mul_le_mul_of_nonneg_left hh (show 0 ≤ (q:ℤ)^2*r by positivity),
      mul_le_mul_of_nonneg_left hd (show 0 ≤ (q:ℤ)^3*(r:ℤ)^2 by positivity),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ (K:ℤ)*q^2*r by positivity),
      mul_le_mul_of_nonneg_left fw (show 0 ≤ (K:ℤ)*q by positivity),
      mul_le_mul_of_nonneg_left ff (show 0 ≤ (K:ℤ)*r by positivity),
      mul_nonneg (show 0 ≤ (K:ℤ)*q*r by positivity) (bounds q).1,
      mul_le_mul_of_nonneg_left (bounds r).2 (show 0 ≤ (K:ℤ)*q^2 by positivity)]

  have finer (n : ℕ) : 8*f n ≤ (n:ℤ)^2+8*(n:ℤ) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ 8
      · have h : (n:ℤ) ≤ 8 := by omega
        nlinarith [(bounds n).2]
      let j := n/2
      have hj : n = 2*j ∨ n = 2*j+1 := by dsimp [j]; omega
      have hp : 4 ≤ (j:ℤ) := by omega
      rcases hj with he|he
      · rw [he,f_even]
        push_cast
        nlinarith [ih j (by omega)]
      · rw [he,f_odd]
        have c1 := (bounds j).2
        have c2 := (bounds (j+1)).2
        push_cast at *
        nlinarith

  have unitbound {r : ℕ} (hr : Odd r) :
      4*c f 1 r < ((r:ℤ)^2+1)*(2*(r:ℤ)+(r:ℤ)^2) := by
    by_cases sm : r ≤ 11
    · obtain ⟨j,rfl⟩ := hr
      have hj : j ≤ 5 := by omega
      unfold c E
      rw [one_pow,one_mul,uone]
      unfold u
      have v2 : f 2=1 := by
        have e := f_even 1
        norm_num at e
        rw [e,f_o]; norm_num
      have v3 : f 3=1 := by
        have e := f_odd 1
        norm_num at e
        rw [e,f_o,v2]; norm_num
      have v4 : f 4=4 := by
        have e := f_even 2
        norm_num at e
        rw [e,v2]; norm_num
      have v5 : f 5=2 := by
        have e := f_odd 2
        norm_num at e
        rw [e,v2,v3]; norm_num
      have v6 : f 6=5 := by
        have e := f_even 3
        norm_num at e
        rw [e,v3]; norm_num
      have v7 : f 7=5 := by
        have e := f_odd 3
        norm_num at e
        rw [e,v3,v4]; norm_num
      have v8 : f 8=12 := by
        have e := f_even 4
        norm_num at e
        rw [e,v4]; norm_num
      have v9 : f 9=6 := by
        have e := f_odd 4
        norm_num at e
        rw [e,v4,v5]; norm_num
      have v10 : f 10=9 := by
        have e := f_even 5
        norm_num at e
        rw [e,v5]; norm_num
      have v11 : f 11=7 := by
        have e := f_odd 5
        norm_num at e
        rw [e,v5,v6]; norm_num
      have v12 : f 12=16 := by
        have e := f_even 6
        norm_num at e
        rw [e,v6]; norm_num
      have v13 : f 13=10 := by
        have e := f_odd 6
        norm_num at e
        rw [e,v6,v7]; norm_num
      have v15 : f 15=17 := by
        have e := f_odd 7
        norm_num at e
        rw [e,v7,v8]; norm_num
      have v16 : f 16=32 := by
        have e := f_even 8
        norm_num at e
        rw [e,v8]; norm_num
      have v20 : f 20=28 := by
        have e := f_even 10
        norm_num at e
        rw [e,v10]; norm_num
      have v21 : f 21=16 := by
        have e := f_odd 10
        norm_num at e
        rw [e,v10,v11]; norm_num
      have v24 : f 24=44 := by
        have e := f_even 12
        norm_num at e
        rw [e,v12]; norm_num
      have v25 : f 25=26 := by
        have e := f_odd 12
        norm_num at e
        rw [e,v12,v13]; norm_num
      have v30 : f 30=49 := by
        have e := f_even 15
        norm_num at e
        rw [e,v15]; norm_num
      have v31 : f 31=49 := by
        have e := f_odd 15
        norm_num at e
        rw [e,v15,v16]; norm_num
      have v40 : f 40=76 := by
        have e := f_even 20
        norm_num at e
        rw [e,v20]; norm_num
      have v41 : f 41=44 := by
        have e := f_odd 20
        norm_num at e
        rw [e,v20,v21]; norm_num
      have v49 : f 49=70 := by
        have e := f_odd 24
        norm_num at e
        rw [e,v24,v25]; norm_num
      have v60 : f 60=128 := by
        have e := f_even 30
        norm_num at e
        rw [e,v30]; norm_num
      have v61 : f 61=98 := by
        have e := f_odd 30
        norm_num at e
        rw [e,v30,v31]; norm_num
      have v81 : f 81=120 := by
        have e := f_odd 40
        norm_num at e
        rw [e,v40,v41]; norm_num
      have v121 : f 121=226 := by
        have e := f_odd 60
        norm_num at e
        rw [e,v60,v61]; norm_num
      interval_cases j <;> norm_num [f_o,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v25,v49,v81,v121]
    have rp : 12 ≤ (r:ℤ) := by omega
    have fc := finer (r^2)
    push_cast at fc
    unfold c E
    rw [one_pow,one_mul,uone]
    have m := mul_le_mul_of_nonneg_right rp (show 0 ≤ (r:ℤ)^3 by positivity)
    linarith only [m,fc,mul_nonneg (Int.natCast_nonneg r) (bounds r).1,
      mul_le_mul_of_nonneg_left (ubounds r).2 (sq_nonneg (r:ℤ)),
      sq_nonneg (r:ℤ),rp]

  have compare {K q r : ℤ} (hq : 3 ≤ q) (hr : 1 ≤ r)
      (hs : r^2 ≤ K) (hw : 2*(q*r) < K) :
      r^2*(r^2+8*q^2+8*q*r) < (K*q*r*((q-2)*r+3*q^2-8*q+7)) := by
    have h : r+2*q+4 ≤ (q-2)*r+3*q^2-8*q+7 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hr)]
    have k : 0 < K := by nlinarith
    have qr : 0 < q*r := by positivity
    linarith only [
      mul_le_mul_of_nonneg_left h (show 0 ≤ 2*K*q*r by positivity),
      mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*q*r^2 by positivity),
      mul_le_mul_of_nonneg_right hs (show 0 ≤ 8*q*r by positivity),
      mul_lt_mul_of_pos_right hw (show 0 < 4*q^2*r by positivity),
      mul_le_mul_of_nonneg_right hq (show 0 ≤ r^4 by positivity),
      mul_le_mul_of_nonneg_right hq (show 0 ≤ q^2*r^2 by positivity),
      sq_nonneg (r^2-2*q*r),sq_nonneg (r^2),sq_nonneg (q*r)]

  have one {K r : ℕ} (hk : ∃ d : ℕ, K=2^d) (hr : Odd r)
      (hs : r^2 < K) (hw : 2*(1*r)<K)
      (hd : (K:ℤ) ≤ 2*D f K (2*(1*r))) :
      2*c f 1 r < b f K 1 r - 2*(r:ℤ)*a f K 1 r := by
    have rp : 0 < (r:ℤ) := by obtain ⟨j,rfl⟩ := hr; omega
    have hh : h f K (2*(1*r))=h f K r := by
      obtain ⟨d,rfl⟩ := hk
      rw [one_mul] at hw ⊢
      exact hdblarg (by omega) hw.le
    have eq := eliminate (K:=K) (q:=1) (r:=r)
    rw [hh,f_even,one_mul] at eq
    simp only [one_pow,f_o,Int.natCast_one] at eq
    rw [one_mul] at hd
    have hb : (K:ℤ)*(2*(r:ℤ)+(r:ℤ)^2) ≤ 2*(b f K 1 r-2*(r:ℤ)*a f K 1 r) := by
      linarith only [eq,mul_le_mul_of_nonneg_left hd (sq_nonneg (r:ℤ))]
    have hsr : (r:ℤ)^2+1 ≤ (K:ℤ) := by exact_mod_cast hs
    have hc := unitbound hr
    linarith only [hc,hb,
      mul_le_mul_of_nonneg_right hsr (show 0 ≤ 2*(r:ℤ)+(r:ℤ)^2 by positivity)]

  have strict {K q r : ℕ} (hk : ∃ d : ℕ, K=2^d) (hq : Odd q) (hr : Odd r)
      (hs : r^2 < K) (hw : 2*(q*r)<K) :
      2*(q:ℤ)*c f q r < (q:ℤ)*b f K q r-2*(r:ℤ)*a f K q r := by
    have qr : 1 ≤ q*r := by obtain ⟨j,hj⟩ := hq.mul hr; omega
    have hd : (K:ℤ) ≤ 2*D f K (2*(q*r)) := by
      obtain ⟨d,rfl⟩ := hk
      match d with
      | 0 => simp only [pow_zero] at hw; omega
      | 1 => simp only [pow_one] at hw; omega
      | d+2 =>
        rw [pow_succ',pow_succ' (2:ℕ) d] at hw ⊢
        exact Dlow (hq.mul hr) (by omega) hw
    by_cases e : q=1
    · subst q
      simpa using one hk hr hs hw hd
    have qp : 3 ≤ (q:ℤ) := by obtain ⟨j,rfl⟩ := hq; omega
    have rp : 1 ≤ (r:ℤ) := by obtain ⟨j,rfl⟩ := hr; omega
    have he := compare (K:=(K:ℤ)) qp rp (by exact_mod_cast hs.le) (by exact_mod_cast hw)
    have hx := mul_lt_mul_of_pos_left (lt_of_le_of_lt (cupper q r) he) (show 0 < (q:ℤ) by omega)
    linarith only [hx,bbound hk hq hr hw hd]


  intro q r hq hr hne
  let d := Nat.log 2 (max (r^2) (2*(q*r))) + 1
  let K : ℕ := 2^d
  have hk : ∃ j : ℕ, K=2^j := ⟨d,rfl⟩
  have hd : max (r^2) (2*(q*r)) < K := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨hs,hw⟩ := max_lt_iff.mp hd
  obtain ⟨s0,s1,s2⟩ := samples hk (by nlinarith) hs.le hw
  let y := fun i : ℕ => E f (2^(d+i)*q+r)
  change 0 < 16*y 0-12*y 1+2*y 2 ∧
    (K:ℤ)*q*(15*y 1-12*y 0-3*y 2-2*(16*y 0-12*y 1+2*y 2)) >
      2*(r:ℤ)*(y 2-3*y 1+2*y 0)
  have e1 : 2^(d+1)=2*K := pow_succ' _ _
  have e2 : 2^(d+2)=2*(2*K) := by rw [pow_succ' _ (d+1),e1]
  simp only [y,Nat.add_zero,e1,e2]
  rw [s0,s1,s2]
  have kp : 0 < (K:ℤ) := by omega
  constructor
  · linarith only [cpos hq hr hne]
  · linarith only [mul_lt_mul_of_pos_left (strict hk hq hr hs hw) kp]

/-- The adjusted slope forces the signed remainder to lie strictly
between zero and the quadratic coefficient, in either order. -/
lemma residue {A L C m n t : ℤ}
    (pc : 0 < C) (pn : 0 < n) (sm : n < m)
    (slope : m*(L-2*C) > n*A) (root : A*t^2+L*t+C=0) :
    (A < 0 ∧ let z := (-L)%(-A); 0 < z ∧ z ∣ C ∧ z*(L+z)=(-A)*C) ∨
    (0 < A ∧ let z := L%A; 0 < z ∧ z ∣ C ∧ z*(L-z)=A*C) := by
  let v := L+A*t
  have ev : -t*v = C := by dsimp only [v]; linarith
  have em : 2*m*C < m*v-(m*t+n)*A := by
    dsimp only [v]
    linarith
  have pm : 0 < m := by omega
  have pt : 0 < -t*v := ev.symm ▸ pc
  rcases mul_pos_iff.mp pt with ⟨ht,hv⟩|⟨ht,hv⟩
  · have vt : v ≤ C := by nlinarith
    have neg : m*t+n < 0 := by nlinarith
    have va : v < A := by
      by_contra! e
      linarith only [em,mul_le_mul_of_nonpos_left e neg.le,congrArg (m*·) ev,
        mul_le_mul_of_nonneg_left vt pm.le,mul_pos pn hv]
    have eq : L%A=v := by
      rw [← Int.add_mul_emod_self_left L A t]
      exact Int.emod_eq_of_lt hv.le va
    right
    refine ⟨by omega,?_⟩
    dsimp only
    rw [eq]
    refine ⟨hv,⟨-t,by linarith only [ev]⟩,?_⟩
    rw [← ev]
    dsimp only [v]
    ring
  · have pos : 0 < m*t+n := by nlinarith
    have va : A < v := by
      by_contra! e
      linarith only [em,mul_le_mul_of_nonneg_left e pos.le,congrArg (m*·) ev,
        mul_neg_of_pos_of_neg (sub_pos.mpr sm) hv,mul_pos pm pc]
    have eq : (-L)%(-A) = -v := by
      rw [← Int.add_mul_emod_self_left (-L) (-A) t]
      rw [show -L + -A*t = -v by dsimp [v]; ring]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    left
    refine ⟨by omega,?_⟩
    dsimp only
    rw [eq]
    refine ⟨by omega,⟨t,by linarith only [ev]⟩,?_⟩
    rw [← ev]
    dsimp only [v]
    ring

/-- Negative leading term. Test the remainder of -L on division by -A. -/
def H1 : Prop :=
  ∀ f : ℕ → ℤ, f 0 = 0 → f 1 = 0 →
    (∀ n : ℕ, f (2*n) = 2*f n + (n:ℤ)) →
    (∀ n : ℕ, f (2*n+1) = f n + f (n+1)) →
    ∀ q r : ℕ, Odd q → Odd r → ¬ (q=1 ∧ r=1) →
      let d := Nat.log 2 (max (r^2) (2*(q*r))) + 1
      let E := fun u : ℕ => let n := 2^(d+u)*q+r; f (n^2) - 2*(n:ℤ)*f n
      let A := E 2 - 3*E 1 + 2*E 0
      let L := 15*E 1 - 12*E 0 - 3*E 2
      let C := 16*E 0 - 12*E 1 + 2*E 2
      A < 0 → let z := (-L)%(-A);
              0 < z → z ∣ C → z*(L+z) ≠ (-A)*C

/-- Positive leading term. Test the ordinary remainder of L modulo A. -/
def H2 : Prop :=
  ∀ f : ℕ → ℤ, f 0 = 0 → f 1 = 0 →
    (∀ n : ℕ, f (2*n) = 2*f n + (n:ℤ)) →
    (∀ n : ℕ, f (2*n+1) = f n + f (n+1)) →
    ∀ q r : ℕ, Odd q → Odd r → ¬ (q=1 ∧ r=1) →
      let d := Nat.log 2 (max (r^2) (2*(q*r))) + 1
      let E := fun u : ℕ => let n := 2^(d+u)*q+r; f (n^2) - 2*(n:ℤ)*f n
      let A := E 2 - 3*E 1 + 2*E 0
      let L := 15*E 1 - 12*E 0 - 3*E 2
      let C := 16*E 0 - 12*E 1 + 2*E 2
      0 < A → let z := L%A;
              0 < z → z ∣ C → z*(L-z) ≠ A*C

theorem main : H1 → H2 → OMA.R_oeis_a391251_R1_H1_R1_H2_R1.H2 := by
  intro neg pos f f0 f1 fe fo q r hq hr hne
  have est := skew f f0 f1 fe fo q r hq hr hne
  have no1 := neg f f0 f1 fe fo q r hq hr hne
  have no2 := pos f f0 f1 fe fo q r hq hr hne
  let d := Nat.log 2 (max (r^2) (2*(q*r))) + 1
  let K : ℕ := 2^d
  let E := fun i : ℕ => let n := 2^(d+i)*q+r; f (n^2) - 2*(n:ℤ)*f n
  let A := E 2 - 3*E 1 + 2*E 0
  let L := 15*E 1 - 12*E 0 - 3*E 2
  let C := 16*E 0 - 12*E 1 + 2*E 2
  change 0 < C ∧ (K:ℤ)*q*(L-2*C) > 2*(r:ℤ)*A at est
  have hd : max (r^2) (2*(q*r)) < K := Nat.lt_pow_succ_log_self (by decide) _
  have qp : 0 < q := by obtain ⟨j,rfl⟩ := hq; omega
  have rp : 0 < r := by obtain ⟨j,rfl⟩ := hr; omega
  have sm : 2*r < K*q := by
    have := Nat.le_mul_of_pos_left r qp
    have := Nat.le_mul_of_pos_right K qp
    omega
  change A ≠ 0 → ∀ s : ℤ, s^2=L^2-4*A*C → ¬ (2*A) ∣ s-L
  intro ha s he hdiv
  obtain ⟨t,ht⟩ := hdiv
  have root : A*t^2+L*t+C=0 := by
    apply (mul_eq_zero.mp (show 4*A*(A*t^2+L*t+C)=0 from ?_)).resolve_left (by simp [ha])
    rw [show s=L+2*A*t by linarith only [ht]] at he
    linarith only [he]
  rcases residue est.1 (by positivity) (by exact_mod_cast sm) est.2 root with
    ⟨h,z,dv,e⟩|⟨h,z,dv,e⟩
  · exact no1 h z dv e
  · exact no2 h z dv e

end OMA.R_oeis_a391251_R1_H1_R1_H2_R1_H2_R1
