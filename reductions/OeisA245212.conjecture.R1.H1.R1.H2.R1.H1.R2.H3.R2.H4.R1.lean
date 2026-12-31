import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

-- Reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H4.R1 of step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H4
-- Credit: @a458312

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402298
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405142
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/407751

/-!
Exceptional intervals of the odd branch of A245212 without a factor of three.

Write m for the k prime powers completed before the interval, p for
the unique middle prime, h=e(p)+1=p*v, and H for the product of the
remaining heights after p. On m use A=2*prod Z, B=prod M and C=prod G.
The equality during the interval forces two positive integers U,V with

  (p-1)*U = H*B,   p*U+V = H*A,   C = U+v*(p-1)*V.

Consequently U divides H*B, V=H*(A-B)-U divides C-H*(A-B), and
p and v are recovered by division. The two extra entries in the
ordered bound are p and the combined height h*H. Truncating the
products at these two scales removes the dependence of the initial
bounds on the number of primes in the tail. For fixed k they bound
the prefix, p, all heights and the total number of primes. An
additional bound covers the product of the tail itself.

For 7 ≤ k ≤ 11 the first k possible primes give lower bounds on the
divisor count and on p. Together with the new upper bounds these
give C^2 < p^p. A single prime beyond the interval must therefore
have exponent one. H1 (k=7) takes only six exponents and a divisor.
H2 (8 ≤ k ≤ 11) uses the prefix and a divisor. Both reduce to one
integer power, exact division and primality after the divisor tests.

H3 has 7 ≤ k ≤ 11 and at least two primes after p. H4 has k ≥ 12.
In both the largest prime and its exponent are also recovered.
Only the other tail factors need to be specified.

The weight and carry arguments adapt those of PR 402298. The
quotient formulas and comparisons use work in PRs 405142 and 407751.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H4_R1
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

/- The saturated equality divided by p.  The second scale is the
   entire height of the omitted part, including the exceptional prime. -/
lemma balance_split {p d h v H X Y Z : ℕ}
    (hp : 3 ≤ p) (hd : d+1=p) (hh : h=p*v) (hm : p ≤ h)
    (ht : 0 < H) (hi : p*X < 2*d*Z)
    (eq : p*(h*d-1)*(X*H) + p*d*Y = 2*(h*d^2)*(Z*H)) :
    (h*d-1)*H*X + d*Y = 2*(v*d^2*H)*Z ∧
    h*H*(2*d*Z) ≤ h*H*(p*X)+p*Y ∧
    ∃ U V : ℕ, 0 < V ∧ d*U=H*X ∧ p*U+V=2*H*Z ∧ Y=U+v*d*V ∧
      H*(2*Z-X)=U+V ∧ Y-H*(2*Z-X)=(v*d-1)*V ∧
      v=(Y-U)/(d*V) := by
  have pp : 0 < p := by omega
  have dp : 0 < d := by omega
  have vp : 0 < v := Nat.pos_of_ne_zero (by intro w;rw [w,mul_zero] at hh;omega)
  have f : (h*d-1)*H*X+d*Y=2*(v*d^2*H)*Z := by
    apply Nat.eq_of_mul_eq_mul_left pp
    calc
      _ = p*(h*d-1)*(X*H) + p*d*Y := by ring
      _ = _ := eq.trans (by rw [hh];ring)
  have plus := Nat.sub_add_cancel (show 1 ≤ h*d from Nat.mul_pos (by omega) dp)
  have aux : H*X+v*d*H*(2*d*Z)=d*Y+v*d*H*(p*X) := by
    have l := congrArg (fun z : ℕ => z*H*X) plus
    rw [hh] at l
    have f' := f
    rw [hh] at f'
    linarith only [f',l]
  have z : h*H*(2*d*Z) ≤ h*H*(p*X)+p*Y := by
    apply Nat.le_of_mul_le_mul_left _ dp
    rw [hh]
    linarith only [congrArg (fun z : ℕ => p*z) aux,Nat.zero_le (p*(H*X))]
  have dvd : d ∣ H*X := by
    have factor : d ∣ v*d*H*(2*d*Z) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left d v) _) _
    apply (Nat.dvd_add_iff_left factor).mpr
    rw [aux]
    exact dvd_add (dvd_mul_right _ _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left d v) _) _)
  obtain ⟨U,hu⟩ := dvd
  have pos : p*U < 2*H*Z := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    linarith only [congrArg (fun z : ℕ => p*z) hu,Nat.mul_lt_mul_of_pos_left hi ht]
  obtain ⟨V,hV⟩ := Nat.exists_eq_add_of_le pos.le
  have y : Y=U+v*d*V := by
    apply Nat.eq_of_mul_eq_mul_left dp
    linarith only [aux,hu,congrArg (fun z : ℕ => v*d*p*z) hu,
      congrArg (fun z : ℕ => v*d*d*z) hV]
  have sy : H*(2*Z-X)=U+V := by
    rw [Nat.mul_sub]
    have w := congrArg (fun z : ℕ => z*U) hd
    linarith only [show H*(2*Z)=H*X+(U+V) by linarith only [w,hu,hV],
      Nat.sub_add_cancel (show H*X ≤ H*(2*Z) by linarith only [w,hu,hV,Nat.zero_le V,Nat.zero_le U])]
  refine ⟨f,z,U,V,by omega,hu.symm,hV.symm,y,sy,?_,?_⟩
  · rw [y,sy,Nat.add_sub_add_left,Nat.sub_mul,one_mul]
  · rw [y,Nat.add_sub_cancel_left,mul_assoc]
    have : 0 < V := by omega
    exact (Nat.mul_div_cancel _ (Nat.mul_pos dp this)).symm

lemma weighted_gap {t D s X Y Z x y C d W L : ℕ}
    (hz : 0 < Z) (hx : X ≤ 2*Z) (hc : C ≤ L) (hd : d ≤ L)
    (eq : C*X+d*Y=2*W*Z) (hne : C*x+d*y≠2*W*D)
    (a : t*(X*D) ≤ t*(x*Z)+s*(X*D))
    (b : t*(x*Z) ≤ t*(X*D)+s*(X*D))
    (f : t*(Y*D) ≤ t*(y*Z)+s*(Z*D))
    (g : t*(y*Z) ≤ t*(Y*D)+s*(Z*D)) :
    t ≤ 3*s*L*D := by
  apply Nat.le_of_mul_le_mul_right _ hz
  have xfee := Nat.mul_le_mul_right (s*D) (Nat.mul_le_mul hc hx)
  have yfee := Nat.mul_le_mul_right (s*D*Z) hd
  have e := congrArg (fun z : ℕ => t*D*z) eq
  rcases Nat.lt_or_gt_of_ne hne with h|h
  · have u := Nat.mul_le_mul_left (t*Z) (show C*x+d*y+1 ≤ 2*W*D from h)
    linarith only [e,u,xfee,yfee,Nat.mul_le_mul_left C a,Nat.mul_le_mul_left d f]
  · have u := Nat.mul_le_mul_left (t*Z) (show 2*W*D+1 ≤ C*x+d*y from h)
    linarith only [e,u,xfee,yfee,Nat.mul_le_mul_left C b,Nat.mul_le_mul_left d g]

/- The missing primes cost just two extra entries in a sorted
   product, p and g. Here g is h(p) times the product of the
   heights of ALL larger primes in the omitted part. -/
set_option maxHeartbeats 1400000 in
lemma three_scales {m : Finset ℕ} {e : ℕ → ℕ} {p g C W : ℕ}
    (hp : 3 ≤ p) (pg : p ≤ g) (hc : C ≤ p*g)
    (pr : ∀ i ∈ m, 2 ≤ i) (pe : ∀ i ∈ m, 0 < e i) (s : 7 ≤ m.card) :
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  let X := ∏ i ∈ m, moment i (e i+1)
  let Y := ∏ i ∈ m, geom i (e i+1)
  let Z := ∏ i ∈ m, scale i (e i)
  let x (t : ℕ) := ∏ i ∈ m, numer i (e i) t
  let y (t : ℕ) := ∏ i ∈ m, numerG i (e i) t
  let D (t : ℕ) := ∏ i ∈ m, denom i (e i) t
  X < 2*Z → p*(2*Z) ≤ p*X+3*Z →
  p*X < 2*(p-1)*Z → g*(2*(p-1)*Z) ≤ g*(p*X)+p*Y →
  C*X+(p-1)*Y=2*W*Z →
  (∀ t, g < t → (∃ i ∈ m, t ≤ i^e i) → C*x t+(p-1)*y t ≠ 2*W*D t) →
  ∀ t, t ≤ g ∨ (∃ i ∈ m, t ≤ i^e i) →
    t ≤ 3*m.card*D t * (if p<t then p else 1) * (if g<t then g else 1) := by
  intro moment geom scale numer numerG denom X Y Z x y D hx hu hi hj eq regular t event
  have zh : 0 < Z := prod_pos fun i h => local_facts.2.1 (pr i h) _
  have yz : Y ≤ Z := prod_le_prod (fun _ _ => Nat.zero_le _) fun i h =>
    (local_facts.2.2.1 (pr i h) (pe i h)).2.2
  have dp : 0 < D t := prod_pos fun i h =>
    local_facts.2.2.2.2.2.2.2.2.2 (pr i h) _ _
  have u := two_errors m
    (fun i => moment i (e i+1)*denom i (e i) t)
    (fun i => numer i (e i) t*scale i (e i))
    (fun i => moment i (e i+1)*denom i (e i) t) t
    (fun i h => (local_facts.2.2.2.2.1 (pr i h) (pe i h) t).1)
  have f : x t*Z ≤ X*D t := by
    unfold x Z X D
    rw [← prod_mul_distrib,← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i h =>
      (local_facts.2.2.2.2.1 (pr i h) (pe i h) t).1.2.1
  simp only [prod_mul_distrib] at u
  change t*(X*D t) ≤ t*(x t*Z)+m.card*(X*D t) ∧
    t*(x t*Z) ≤ t*(X*D t)+m.card*(X*D t) at u
  have cheap : 2*m.card+3 ≤ 3*m.card := by omega
  by_cases a : t ≤ p
  · rw [if_neg (not_lt.mpr a),if_neg (not_lt.mpr (a.trans pg)),mul_one,mul_one]
    have b : t*(2*Z) ≤ t*(1*X)+3*1*Z := by
      obtain ⟨r,k⟩ := Nat.exists_eq_add_of_le a
      rw [k] at hu
      linarith only [hu,Nat.mul_le_mul_left r hx.le]
    have w := one_gap zh dp (b:=1) (by rwa [one_mul]) (by decide) b f u.1
    rw [mul_one] at w
    exact w.trans (Nat.mul_le_mul_right _ cheap)
  rw [if_pos (lt_of_not_ge a)]
  by_cases b : t ≤ g
  · rw [if_neg (not_lt.mpr b),mul_one]
    have l : t*(2*(p-1)*Z) ≤ t*(p*X)+3*p*Z := by
      obtain ⟨r,k⟩ := Nat.exists_eq_add_of_le b
      rw [k] at hj
      linarith only [hj,Nat.mul_le_mul_left r hi.le,Nat.mul_le_mul_left p yz,Nat.zero_le (p*Z)]
    have w := one_gap zh dp hi (by omega) l f u.1
    rw [mul_right_comm _ (D t)]
    exact w.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cheap))
  rw [if_pos (lt_of_not_ge b)]
  have w := two_errors m
    (fun i => geom i (e i+1)*denom i (e i) t)
    (fun i => numerG i (e i) t*scale i (e i))
    (fun i => scale i (e i)*denom i (e i) t) t
    (fun i h => (local_facts.2.2.2.2.1 (pr i h) (pe i h) t).2)
  simp only [prod_mul_distrib] at w
  have l : p-1 ≤ p*g := le_trans (Nat.sub_le _ _) (Nat.le_mul_of_pos_right _ (by omega))
  have z := weighted_gap zh hx.le hc l eq (regular t (lt_of_not_ge b) (event.resolve_left b))
    u.1 u.2 w.1 w.2
  exact z.trans_eq (by ring)

/- The original truncated equation cannot hold while two middle terms
   remain. If the only middle term is p, the strict increase on m
   already precludes equality after the terms for p are cancelled. -/
set_option maxHeartbeats 2000000 in
lemma late_cut {s m : Finset ℕ} {e : ℕ → ℕ} {p v : ℕ}
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (ps : p ∈ s) (hv : e p+1=p*v) (sub : m ⊆ s.erase p)
    (early : ∀ i ∈ m, i^e i < p^e p)
    (late : ∀ i ∈ (s.erase p) \ m, p^(e p+1) ≤ i) :
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  let X := ∏ i ∈ m, moment i (e i+1)
  let Y := ∏ i ∈ m, geom i (e i+1)
  let Z := ∏ i ∈ m, scale i (e i)
  let x (t : ℕ) := ∏ i ∈ m, numer i (e i) t
  let y (t : ℕ) := ∏ i ∈ m, numerG i (e i) t
  let D (t : ℕ) := ∏ i ∈ m, denom i (e i) t
  let H := ∏ i ∈ (s.erase p) \ m, (e i+1)
  let C := ((e p+1)*(p-1)-1)*H
  let W := v*(p-1)^2*H
  (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
    2*(∏ i ∈ s, scale i (e i)) →
  C*X+(p-1)*Y=2*W*Z →
  ∀ t, p < t → (∃ i ∈ m, t ≤ i^e i) → C*x t+(p-1)*y t ≠ 2*W*D t := by
  intro moment geom scale numer numerG denom X Y Z x y D H C W eq full t pt ht bal
  have two (i : ℕ) (h : i ∈ s) := (pr i h).1.two_le
  have ep (i : ℕ) (h : i ∈ s) := (pr i h).2.2
  have member (i : ℕ) (h : i ∈ m) : i ∈ s := mem_of_mem_erase (sub h)
  have pl := (pr p ps).2.1
  obtain ⟨j,hj,tj⟩ := ht
  have tp := tj.trans (early j hj).le
  have far (i : ℕ) (hi : i ∈ (s.erase p) \ m) : t ≤ i :=
    tp.trans ((Nat.pow_le_pow_right (pr p ps).1.pos (Nat.le_succ _)).trans (late i hi))
  have factors (a : ℕ → ℕ) :
      (∏ i ∈ s, a i) = a p * (∏ i ∈ m, a i) * (∏ i ∈ (s.erase p) \ m, a i) := by
    rw [← mul_prod_erase s a ps,← prod_sdiff sub, mul_assoc]
    ring
  have sat : (∏ i ∈ s, numer i (e i) t)+(∏ i ∈ s, numerG i (e i) t) =
      2*(∏ i ∈ s, denom i (e i) t) := by
    have ax : (∏ i ∈ (s.erase p) \ m, numer i (e i) t)=H := by
      exact prod_congr rfl fun i h => by simp only [numer,if_pos (far i h)]
    have ay : (∏ i ∈ (s.erase p) \ m, numerG i (e i) t)=1 :=
      prod_eq_one fun i h => by simp only [numerG,if_pos (far i h)]
    have az : (∏ i ∈ (s.erase p) \ m, denom i (e i) t)=H := by
      exact prod_congr rfl fun i h => by simp only [denom,if_pos (far i h)]
    rw [factors,factors (fun i => numerG i (e i) t),factors (fun i => denom i (e i) t),ax,ay,az]
    change numer p (e p) t*x t*H + numerG p (e p) t*y t*1 = 2*(denom p (e p) t*D t*H)
    simp only [numer,numerG,denom,if_neg (not_le.mpr pt),if_pos tp]
    unfold C W at bal
    rw [hv] at bal ⊢
    linarith only [congrArg (fun z : ℕ => p*z) bal]
  obtain ⟨k,ks,_,mid,_,avoid,_⟩ := exact_cut.1 two (fun i h => (pr i h).1) ep
    ⟨p,ps,by omega⟩ ⟨p,ps,tp⟩ eq sat
  have same : k=p := by
    by_contra h
    exact (avoid p (mem_erase.mpr ⟨Ne.symm h,ps⟩)).2 ⟨pt,tp⟩
  subst k
  have both (i : ℕ) (hi : i ∈ m) :=
    local_facts.2.2.2.2.2.2.2.2.1 (two i (member i hi)) (ep i (member i hi)) (avoid i (sub hi)).2
  have ay : y t*Z ≤ Y*D t := by
    unfold y Z Y D
    rw [← prod_mul_distrib,← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i h => (both i h).2
  have ax : x t*Z < X*D t := by
    unfold x Z X D
    rw [← prod_mul_distrib,← prod_mul_distrib]
    refine prod_lt_prod ?_ (fun i h => (both i h).1) ⟨j,hj,?_⟩
    · intro i h
      have u := exact_cut.2.2.1 (two i (member i h)) (e i) t
      exact Nat.mul_pos ((Nat.mul_pos (ep i (member i h)) u.1).trans_le u.2.1)
        (local_facts.2.1 (two i (member i h)) _)
    · have l : t ≤ j := le_of_not_gt (fun z => (avoid j (sub hj)).2 ⟨z,tj⟩)
      exact (local_facts.2.2.2.2.2.2.2.1 (two j (member j hj)) (ep j (member j hj)) l).1
  have cp : 0 < C := by
    have ht : 0 < H := prod_pos fun _ _ => Nat.succ_pos _
    have u := Nat.le_mul_of_pos_left (p-1) (Nat.succ_pos (e p))
    exact Nat.mul_pos (Nat.sub_pos_of_lt ((show 1 < p-1 by omega).trans_le u)) ht
  linarith only [Nat.mul_lt_mul_of_pos_left ax cp,Nat.mul_le_mul_left (p-1) ay,
    congrArg (fun z : ℕ => z*D t) full,congrArg (fun z : ℕ => z*Z) bal]

/- Combining both scales with any weighted list of integer parameters. -/
set_option maxHeartbeats 1300000 in
lemma add_two {ι : Type*} (s : Finset ι) (v w : ι → ℕ)
    {k p g : ℕ} (hk : 0 < k) (hp : 0 < p) (pg : p ≤ g)
    (pos : ∀ i ∈ s, 0 < v i)
    (h : ∀ t, t ≤ g ∨ (∃ i ∈ s, t ≤ v i) →
      t ≤ k * (∏ i ∈ s.filter (fun i => v i<t), v i ^ w i) *
        (if p<t then p else 1) * (if g<t then g else 1)) :
    let E := ∏ i ∈ s, (w i+1)
    p ≤ k^E ∧ g ≤ k^(2*E) ∧ k*(∏ i ∈ s, v i^w i)*p*g ≤ k^(4*E) ∧
    ∀ t, t ≤ g ∨ (∃ i ∈ s, t ≤ v i) →
      t ≤ k^((∏ i ∈ s.filter (fun i => v i<t), (w i+1)) *
        (if p<t then 2 else 1) * (if g<t then 2 else 1)) := by
  classical
  intro E
  let R := s.disjSum ({false,true} : Finset Bool)
  let V := Sum.elim v (fun z : Bool => if z then g else p)
  let W := Sum.elim w (fun _ : Bool => 1)
  have good (i : ι ⊕ Bool) (hi : i ∈ R) : 0 < V i := by
    cases i with
    | inl a => exact pos a (by simpa [R] using hi)
    | inr b => cases b <;> simp [V,hp,hp.trans_le pg]
  have at_cut (t : ℕ) (ht : t ≤ g ∨ ∃ i ∈ s, t ≤ v i) :
      t ≤ k * ∏ j ∈ R.filter (fun i => V i<t), V j ^ W j := by
    have r := h t ht
    rw [prod_filter] at r ⊢
    unfold R
    rw [prod_disjSum]
    simpa [V,W,mul_assoc] using! r
  have cut (i : ι ⊕ Bool) (hi : i ∈ R) :
      V i ≤ k * ∏ j ∈ R.filter (fun a => V a < V i), V j^W j := by
    apply at_cut
    cases i with
    | inl a => exact Or.inr ⟨a,by simpa [R] using hi,le_rfl⟩
    | inr b => left;cases b <;> simp [V,pg]
  have total := sorted_bound R V W k good cut
  have ranks (t : ℕ) (ht : t ≤ g ∨ ∃ i ∈ s, t ≤ v i) :
      t ≤ k^((∏ i ∈ s.filter (fun i => v i<t), (w i+1)) *
        (if p<t then 2 else 1) * (if g<t then 2 else 1)) := by
    let a := R.filter (fun i => V i<t)
    have each (i : ι ⊕ Bool) (hi : i ∈ a) :
        V i ≤ k * ∏ j ∈ a.filter (fun j => V j < V i), V j^W j := by
      obtain ⟨r,l⟩ := mem_filter.mp hi
      have z : a.filter (fun j => V j < V i) = R.filter (fun j => V j < V i) := by
        ext j
        simp only [a,mem_filter]
        exact ⟨fun u => ⟨u.1.1,u.2⟩,fun u => ⟨⟨u.1,u.2.trans l⟩,u.2⟩⟩
      rw [z]
      exact cut i r
    have b := (at_cut t ht).trans (sorted_bound a V W k (fun i hi => good i (mem_filter.mp hi).1) each)
    unfold a R at b
    rw [prod_filter,prod_disjSum] at b
    rw [prod_filter]
    simpa [V,W,mul_assoc] using! b
  refine ⟨?_,?_,?_,ranks⟩
  · have u := ranks p (.inl pg)
    rw [if_neg (lt_irrefl p),if_neg (not_lt.mpr pg),mul_one,mul_one] at u
    exact u.trans (Nat.pow_le_pow_right hk (prod_le_prod_of_subset_of_one_le
      (filter_subset _ _) (fun _ _ => Nat.zero_le _) fun _ _ _ => Nat.succ_pos _))
  · have u := ranks g (.inl le_rfl)
    rw [if_neg (lt_irrefl g),mul_one] at u
    rw [Nat.mul_comm 2 E]
    apply u.trans (Nat.pow_le_pow_right hk (Nat.mul_le_mul ?_ (by split <;> decide)))
    exact prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun _ _ => Nat.zero_le _)
      fun _ _ _ => Nat.succ_pos _
  · unfold R at total
    rw [prod_disjSum,prod_disjSum] at total
    rw [Nat.mul_comm 4 E]
    simpa [V,W,E,mul_assoc] using total

/- The seven small primes can be treated as known throughout the argument.
   This adapts the weights in seven_markers to the two new scales. -/
set_option maxHeartbeats 1700000 in
lemma charge_seven {s b : Finset ℕ} {e : ℕ → ℕ} {k p g : ℕ}
    (hk : 0 < k) (pp : 0 < p) (pg : p ≤ g)
    (hp : ∀ i ∈ s, 2 ≤ i) (he : ∀ i ∈ s, 0 < e i)
    (sub : b ⊆ s) (hb : b.card=7) :
  let scale (p e : ℕ) := (e+1)*p^e
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  (∀ t, t ≤ g ∨ (∃ i ∈ s, t ≤ i^(e i)) →
    t ≤ k * (∏ i ∈ s, denom i (e i) t) * (if p<t then p else 1) * (if g<t then g else 1)) →
  let K := k*(∏ i ∈ s, (e i+1))*(∏ i ∈ b, i)^2
  let E := 2^s.card*3^(s.card-7)
  p ≤ K^E ∧ g ≤ K^(2*E) ∧ K*(∏ i ∈ s, i^e i)*p*g ≤ K^(4*E) ∧
  (b=s → ∀ i ∈ s, i^e i ≤ K^(4*2^(s.filter (fun j => j^e j < i^e i)).card)) := by
  intro scale denom h K E
  have upper_denom : ∀ {p : ℕ} (_hp : 2 ≤ p) (e t : ℕ),
      denom p e t ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1)) := local_facts.2.2.2.2.2.2.1
  let r := s ×ˢ ({false,true} : Finset Bool)
  let v : ℕ × Bool → ℕ := fun i => if i.2 then i.1 ^ (e i.1) else i.1
  let w : ℕ × Bool → ℕ := fun i => if i.2 then 1 else if i.1 ∈ b then 0 else 2
  let d (i : ℕ) := if i ∈ b then i^2 else 1
  have pos (i : ℕ × Bool) (hi : i ∈ r) : 0 < v i := by
    have := hp i.1 (mem_product.mp hi).1
    unfold v
    split <;> positivity
  have ds : (∏ i ∈ b, i)^2=∏ i ∈ s, d i := by
    have a : s.filter (fun i => i ∈ b) = b := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp fun hi => sub hi)
    unfold d
    rw [← prod_filter,a,prod_pow]
  have wide (t : ℕ) : k * (∏ i ∈ s, denom i (e i) t) ≤
      K * ∏ i ∈ r.filter (fun i => v i < t), v i ^ w i := by
    unfold K r
    rw [ds,prod_filter,prod_product,mul_assoc (k*_),
      mul_assoc k,← prod_mul_distrib,← prod_mul_distrib]
    apply Nat.mul_le_mul_left
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    apply (upper_denom (hp i hi) (e i) t).trans
    have b0 := hp i hi
    by_cases h : i ∈ b
    · by_cases lt : i < t
      · simp [w,v,d,h,lt]
      have lg : ¬ i^e i < t := not_lt.mpr ((le_of_not_gt lt).trans
        (Nat.le_self_pow (he _ hi).ne' _))
      simpa [w,v,d,h,lt,lg] using Nat.le_mul_of_pos_right (e i+1)
        (by positivity : 0 < i^2)
    · simp [w,v,d,h]
  have cut (t : ℕ) (ht : t ≤ g ∨ (∃ i ∈ r, t ≤ v i)) :
      t ≤ K * (∏ i ∈ r.filter (fun i => v i<t), v i^w i) * (if p<t then p else 1) *
        (if g<t then g else 1) := by
    refine le_trans (h t (ht.imp_right ?_)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (wide t)))
    rintro ⟨i,hi,lt⟩
    have m := (mem_product.mp hi).1
    refine ⟨i.1,m,lt.trans ?_⟩
    unfold v
    split
    · exact le_rfl
    · exact Nat.le_self_pow (he _ m).ne' _
  have small : 0 < ∏ i ∈ b, i := prod_pos fun i hi => by have := hp i (sub hi); omega
  have pk : 0 < K := Nat.mul_pos (Nat.mul_pos hk (tau_pos s e)) (pow_pos small _)
  have bd := add_two r v w pk pp pg pos cut
  dsimp only at bd
  have right : (∏ j ∈ r, (w j+1)) = 2^s.card*3^(s.card-7) := by
    unfold r
    rw [prod_product,← prod_sdiff sub]
    have a : (∏ x ∈ s \ b, ∏ y ∈ ({false,true} : Finset Bool), (w (x,y)+1)) =
        ∏ _x ∈ s \ b, (3*2 : ℕ) :=
      prod_congr rfl fun x hx => by simp [w,(mem_sdiff.mp hx).2]
    have f : (∏ x ∈ b, ∏ y ∈ ({false,true} : Finset Bool), (w (x,y)+1)) =
        ∏ _x ∈ b, (2 : ℕ) :=
      prod_congr rfl fun x hx => by simp [w,hx]
    rw [a,f,prod_const,prod_const,mul_pow,card_sdiff_of_subset sub,hb]
    have le := card_le_card sub
    rw [hb] at le
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel le,mul_comm]
  rw [right] at bd
  refine ⟨bd.1,bd.2.1,?_,?_⟩
  · apply le_trans _ bd.2.2.1
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
    unfold r
    rw [prod_product]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    have := hp i hi
    by_cases m : i ∈ b
    · simp [v,w,m]
    simpa [v,w,m] using Nat.le_mul_of_pos_left (i^e i) (by positivity : 0 < i^2)
  intro same i hi
  have event : ∃ a ∈ r, i^e i ≤ v a := ⟨(i,true),by simp [r,hi],le_rfl⟩
  have L := bd.2.2.2 (i^e i) (.inr event)
  have f : (∏ a ∈ r.filter (fun a => v a < i^e i), (w a+1)) =
      2^(s.filter (fun j => j^e j < i^e i)).card := by
    unfold r
    rw [prod_filter,prod_product,← prod_const,prod_filter]
    refine prod_congr rfl fun j hj => ?_
    have a : j ∈ b := same.symm ▸ hj
    simp [v,w,a]
  rw [f] at L
  apply L.trans (Nat.pow_le_pow_right pk ?_)
  rw [mul_assoc, mul_comm 4]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by split <;> decide : (if p < i^e i then 2 else 1) ≤ 2)
    (by split <;> decide : (if g < i^e i then 2 else 1) ≤ 2))

/- In particular, even if the remaining portion has arbitrarily
   many primes, the bounds depend only on the size of m. -/
set_option maxHeartbeats 1300000 in
lemma finite_prefix {m : Finset ℕ} {e : ℕ → ℕ} {p g : ℕ}
    (pr : ∀ i ∈ m, Nat.Prime i ∧ 5 ≤ i) (he : ∀ i ∈ m, 0 < e i)
    (hs : 7 ≤ m.card) (pp : 0 < p) (pg : p ≤ g)
    (tot : 2*(∏ i ∈ m, (i-1)) < (∏ i ∈ m, i)) :
  let scale (p e : ℕ) := (e+1)*p^e
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  (∀ t, t ≤ g ∨ (∃ i ∈ m, t ≤ i^(e i)) →
    t ≤ 3*m.card*(∏ i ∈ m, denom i (e i) t) * (if p<t then p else 1) * (if g<t then g else 1)) →
  let k := m.card
  let T := ∏ i ∈ m, (e i+1)
  let N := ∏ i ∈ m, i^e i
  let E := 2^k*3^(k-7)
  let a := (k+15)*(4*E)*2
  let b₀ := 2*(Nat.log 3 (3*a)+1)*a
  let L := (1658880*(k-6)-1)/42265
  let B := 3*k*b₀^k*L^14
  ∃ b ⊆ m, b.card=7 ∧
  let K := 3*k*T*(∏ i ∈ b, i)^2
  T ≤ b₀^k ∧ K ≤ B ∧ p ≤ K^E ∧ g ≤ K^(2*E) ∧ K*N*p*g ≤ K^(4*E) ∧
  (k=7 → ∀ i ∈ m, i^e i ≤ K^(4*2^(m.filter (fun j => j^e j < i^e i)).card)) := by
  intro scale denom h k T N E a b₀ L B
  obtain ⟨b,sub,hb,low⟩ := seven_small hs pr tot
  have hp (i : ℕ) (hi : i ∈ m) := (pr i hi).1.two_le
  have small := charge_seven (e:=e) (show 0 < 3*m.card by omega) pp pg hp he sub hb h
  refine ⟨b,sub,hb,?_⟩
  intro K
  have u : (∏ i ∈ b, i)^2 ≤ L^14 := by
    have le : (∏ i ∈ b, i) ≤ ∏ _i ∈ b, L :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => by
        have := low i hi
        unfold L k
        omega
    rw [prod_const,hb] at le
    exact (Nat.pow_le_pow_left le 2).trans_eq (by rw [← pow_mul])
  have kp : 0 < K := Nat.mul_pos (Nat.mul_pos (by unfold k;omega) (tau_pos m e))
    (pow_pos (prod_pos fun i hi => (pr i (sub hi)).1.pos) _)
  have nx : N ≤ K^(4*E) := calc
    _ ≤ K*N := Nat.le_mul_of_pos_left _ kp
    _ ≤ K*N*p := Nat.le_mul_of_pos_right _ pp
    _ ≤ K*N*p*g := Nat.le_mul_of_pos_right _ (pp.trans_le pg)
    _ ≤ _ := small.2.2.1
  have n0 : N ≤ (3*k*T*L^14)^(4*E) :=
    nx.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ u) _)
  have ge : 2^m.card ≤ 4*E := by
    apply le_trans _ (Nat.le_mul_of_pos_left E (by decide : 0<4))
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have length := marked_height (prod_power_pos hp) hs ge
    (show L ≤ 40*m.card by unfold L k; omega) (partial_tau hp le_rfl) n0
  have tau : T ≤ b₀^k := (partial_tau hp le_rfl).trans (Nat.pow_le_pow_left length _)
  refine ⟨tau,Nat.mul_le_mul (Nat.mul_le_mul_left _ tau) u,small.1,small.2.1,small.2.2.1,?_⟩
  intro l
  exact small.2.2.2 (eq_of_subset_of_card_le sub (le_trans l.le hb.ge))

set_option maxHeartbeats 2400000 in
lemma exceptional_prefix {s m : Finset ℕ} {e : ℕ → ℕ} {p v : ℕ}
  (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
  (ps : p ∈ s) (hv : e p+1=p*v) (hm : p ≤ e p+1)
  (lower : ∀ i ∈ s.erase p, e i+1 < p)
  (sub : m ⊆ s.erase p) (hs : 7 ≤ m.card)
  (early : ∀ i ∈ m, i^e i < p^e p)
  (late : ∀ i ∈ (s.erase p) \ m, p^(e p+1) ≤ i)
  (tot : 2*(∏ i ∈ m, (i-1)) < (∏ i ∈ m, i)) :
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let X := ∏ i ∈ m, moment i (e i+1)
  let Y := ∏ i ∈ m, geom i (e i+1)
  let Z := ∏ i ∈ m, scale i (e i)
  let H := ∏ i ∈ (s.erase p) \ m, (e i+1)
  let g := (e p+1)*H
  (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
    2*(∏ i ∈ s, scale i (e i)) →
  X*H ≤ (p-1)*Y →
  p*((e p+1)*(p-1)-1)*(X*H)+p*(p-1)*Y=2*((e p+1)*(p-1)^2)*(Z*H) →
  let k := m.card
  let T := ∏ i ∈ m, (e i+1)
  let N := ∏ i ∈ m, i^e i
  let E := 2^k*3^(k-7)
  let a := (k+15)*(4*E)*2
  let b₀ := 2*(Nat.log 3 (3*a)+1)*a
  let L := (1658880*(k-6)-1)/42265
  let B := 3*k*b₀^k*L^14
  p*X < 2*(p-1)*Z ∧ p*(2*Z) ≤ p*X+3*Z ∧
  g*(2*(p-1)*Z) ≤ g*(p*X)+p*Y ∧
  (∃ U V : ℕ, 0 < U ∧ 0 < V ∧ (p-1)*U=H*X ∧ p*U+V=2*H*Z ∧ Y=U+v*(p-1)*V ∧
    H*(2*Z-X)=U+V ∧ Y-H*(2*Z-X)=(v*(p-1)-1)*V ∧
    v=(Y-U)/((p-1)*V)) ∧
  ∃ b ⊆ m, b.card=7 ∧
  let K := 3*k*T*(∏ i ∈ b, i)^2
  T ≤ b₀^k ∧ K ≤ B ∧ p ≤ K^E ∧ g ≤ K^(2*E) ∧ K*N*p*g ≤ K^(4*E) ∧
  (k=7 → ∀ i ∈ m, i^e i ≤ K^(4*2^(m.filter (fun j => j^e j < i^e i)).card)) := by
  intro moment geom scale X Y Z H g eq up sat k T N E a b₀ L B
  have sm (i : ℕ) (hi : i ∈ m) := pr i (mem_of_mem_erase (sub hi))
  have hi (i : ℕ) (hi : i ∈ m) := (sm i hi).1.two_le
  have he (i : ℕ) (hi : i ∈ m) := (sm i hi).2.2
  have hp := (pr p ps).2.1
  have hp3 : 3 ≤ p := by omega
  have pp := (pr p ps).1
  have hH : 0 < H := tau_pos _ e
  have pg : p ≤ g := hm.trans (Nat.le_mul_of_pos_right _ hH)
  have indivisible {s : Finset ℕ} {e : ℕ → ℕ} {p : ℕ} (hp : 3 ≤ p) (pp : Nat.Prime p)
      (pr : ∀ i ∈ s, Nat.Prime i) (hl : ∀ i ∈ s, i ≠ p ∧ e i+1 < p) :
      ¬ p ∣ 2*(p-1)*(∏ i ∈ s, scale i (e i)) := by
    intro hd
    rcases pp.dvd_mul.mp hd with d|d
    · rcases pp.dvd_mul.mp d with w|w
      · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p) w
      exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-1) (by omega : p-1 < p) w
    obtain ⟨i,hi,di⟩ := (pp.prime.dvd_finsetProd_iff _).mp d
    obtain ⟨ne,lt⟩ := hl i hi
    rcases pp.dvd_mul.mp di with v|v
    · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) lt v
    exact ne ((Nat.prime_dvd_prime_iff_eq pp (pr i hi)).mp (pp.dvd_of_dvd_pow v)).symm
  have yb : Y ≤ Z := prod_le_prod (fun _ _ => Nat.zero_le _) fun i h =>
    (local_facts.2.2.1 (hi i h) (he i h)).2.2
  have nd : ¬ p ∣ 2*(p-1)*Z := indivisible hp3 pp (fun i h => (sm i h).1)
    (fun i h => ⟨(mem_erase.mp (sub h)).1,lower i (sub h)⟩)
  obtain ⟨px,_,xx,pu⟩ := saturated_gaps hp3 hm hH up yb nd sat
  obtain ⟨full,gg,U,V,vp,hu,hV,hy,sy,su,sv⟩ :=
    balance_split hp3 (Nat.sub_add_cancel (by omega : 1 ≤ p)) hv hm hH px sat
  have u : 0 < U := by
    have xp : 0 < X := prod_pos fun i h => (local_facts.2.1 (hi i h) _).trans
      (local_facts.2.2.1 (hi i h) (he i h)).1
    exact Nat.pos_of_mul_pos_left (hu.symm ▸ Nat.mul_pos hH xp : 0 < (p-1)*U)
  refine ⟨px,pu,gg,⟨U,V,u,vp,hu,hV,hy,sy,su,sv⟩,?_⟩
  have c : ((e p+1)*(p-1)-1)*H ≤ p*g := by
    apply (Nat.mul_le_mul_right H (Nat.sub_le _ 1)).trans
    unfold g
    rw [mul_comm (e p+1),mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have cut := three_scales (e:=e) hp3 pg c hi he hs xx pu px gg full
    (fun t l h => late_cut pr ps hv sub early late eq full t (pg.trans_lt l) h)
  exact finite_prefix (fun i h => ⟨(sm i h).1,(sm i h).2.1⟩) he hs pp.pos pg tot cut

/- The exceptional power is now known. Beyond it no truncation
   can be exact before the very end. -/
set_option maxHeartbeats 2300000 in
lemma finite_tail {s m : Finset ℕ} {e : ℕ → ℕ} {p : ℕ}
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (ps : p ∈ s) (hm : p ≤ e p+1)
    (lower : ∀ i ∈ s.erase p, e i+1 < p)
    (sub : m ⊆ s.erase p) (early : ∀ i ∈ m, i^e i < p^e p) :
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
    2*(∏ i ∈ s, scale i (e i)) →
  let r := (s.erase p) \ m
  let H := ∏ i ∈ r, (e i+1)
  let T := ∏ i ∈ m, (e i+1)
  let N := ∏ i ∈ m, i^e i
  let g := (e p+1)*H
  let J := 3*s.card*T*g*N*p^e p
  s.card=m.card+1+r.card ∧ 2^r.card ≤ H ∧
  (∏ i ∈ r, i^e i) ≤ J^(6^r.card) := by
  intro moment geom scale eq r H T N g J
  let numer (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then p*((e+1)*(p-1)-1)
    else moment p (e+1)
  let numerG (p e t : ℕ) :=
    if t ≤ p then 1
    else if t ≤ p^e then p*(p-1)
    else geom p (e+1)
  let denom (p e t : ℕ) :=
    if t ≤ p then e+1
    else if t ≤ p^e then (e+1)*(p-1)^2
    else scale p e
  have two (i : ℕ) (h : i ∈ s) := (pr i h).1.two_le
  have ep (i : ℕ) (h : i ∈ s) := (pr i h).2.2
  have pp := (pr p ps).1
  have pl := (pr p ps).2.1
  have wide (i : ℕ) (h : i ∈ r) := mem_of_mem_erase (mem_sdiff.mp h).1
  have low (i : ℕ) (h : i ∈ m) := mem_of_mem_erase (sub h)
  have size := card_pos.mpr (show s.Nonempty from ⟨p,ps⟩)
  have ns : s.card=m.card+1+r.card := by
    unfold r
    rw [card_sdiff_of_subset sub,card_erase_of_mem ps]
    have := card_le_card sub
    rw [card_erase_of_mem ps] at this
    omega
  have many : 2^r.card ≤ H := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i h => by have := ep i (wide i h);omega
  refine ⟨ns,many,?_⟩
  let nt := ∏ i ∈ r, i^e i
  let k := 3*s.card*T*(e p+1)*N*p^e p
  have kp : 0 < 3*s.card*T*(e p+1)*N :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (tau_pos _ _)) (Nat.succ_pos _))
      (prod_power_pos fun i h => two i (low i h))
  have pk : 0 < k := Nat.mul_pos kp (pow_pos pp.pos _)
  have dt (i t : ℕ) (hi : i ∈ s) (lt : i^e i < t) :
      denom i (e i) t = scale i (e i) := by
    have le := Nat.le_self_pow (ep i hi).ne' i
    simp only [denom,if_neg (not_le.mpr (le.trans_lt lt)),if_neg (not_le.mpr lt)]
  have cut (t : ℕ) (ht : t < nt+1) : t ≤ k * ∏ i ∈ r, denom i (e i) t := by
    by_cases small : t ≤ p^e p
    · exact (small.trans (Nat.le_mul_of_pos_left _ kp)).trans
        (Nat.le_mul_of_pos_right _ (prod_pos fun i h =>
          local_facts.2.2.2.2.2.2.2.2.2 (two i (wide i h)) _ _))
    have tl := lt_of_not_ge small
    by_cases last : ∃ i ∈ r, t ≤ i^e i
    · obtain ⟨j,hj,tj⟩ := last
      have nsat : (∏ i ∈ s, numer i (e i) t)+(∏ i ∈ s, numerG i (e i) t) ≠
          2*(∏ i ∈ s, denom i (e i) t) := by
        intro a
        obtain ⟨q,hq,_,mid,qe,hl,_⟩ := exact_cut.1 two (fun i h => (pr i h).1) ep
          ⟨p,ps,by omega⟩ ⟨j,wide j hj,tj⟩ eq a
        by_cases z : q=p
        · subst q;exact small mid.2
        have u := (hl p (mem_erase.mpr ⟨Ne.symm z,ps⟩)).1
        have l := lower q (mem_erase.mpr ⟨z,hq⟩)
        omega
      have b := thresholds.2.1 two ep eq nsat
      change t ≤ 3*s.card*(∏ i ∈ s, denom i (e i) t) at b
      have first : (∏ i ∈ m, denom i (e i) t)=T*N := by
        unfold T N
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i h => dt _ _ (low i h) ((early i h).trans tl)
      rw [← mul_prod_erase s _ ps,← prod_sdiff sub,dt p t ps tl,first] at b
      exact b.trans_eq (by unfold k r scale; ring)
    push Not at last
    have d : nt ≤ ∏ i ∈ r, denom i (e i) t := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro i hi
      rw [dt i t (wide i hi) (last i hi)]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact (Nat.le_of_lt_succ ht).trans (d.trans (Nat.le_mul_of_pos_left _ pk))
  have z := (thresholds.1 (s:=r) (e:=e) pk (fun i h => two i (wide i h)) cut).2
  have full : r.filter (fun i => i^e i < nt+1) = r := by
    apply filter_true_of_mem
    intro i hi
    exact Nat.lt_succ_of_le (Nat.le_of_dvd (prod_power_pos fun j h => two j (wide j h))
      (dvd_prod_of_mem _ hi))
  rw [full] at z
  exact z.trans_eq (by unfold J k g H;ring)

/- The ranks of the seven powers give a much smaller bound on
   their heights than bounding each of them by the total length. -/
set_option maxHeartbeats 1500000 in
lemma seven_bits {s : Finset ℕ} {e : ℕ → ℕ} {K : ℕ}
    (hs : s.card = 7) (q : ℕ) (hq : q ∈ ({23,29,31,37} : Finset ℕ))
    (shape : s={5,7,11,13,17,19,q})
    (key : K=3*7*(∏ i ∈ s, (e i+1))*(∏ i ∈ s, i)^2)
    (loose : K ≤ 2^220)
    (ranked : ∀ i ∈ s, i^e i ≤ K^(4*2^(s.filter (fun j => j^e j < i^e i)).card)) :
    K ≤ 2^128 ∧ (∏ i ∈ s, (e i+1)) ≤ 2^72 := by
  let T := ∏ i ∈ s, (e i+1)
  let w (i : ℕ) := Nat.log 2 (i^16)
  let x (i : ℕ) := i^e i
  let rank (i : ℕ) := (s.filter fun j => x j < x i).card
  have limits : (∏ i ∈ s, i) ≤ 59814755 ∧ 1656493581600 ≤ ∏ i ∈ s, w i := by
    rw [shape]
    unfold w
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel
  have step (a : ℕ) (ka : K ≤ 2^a) : T*1656493581600 ≤ (64*a+84)^7*2^21 := by
    have aux (i : ℕ) (hi : i ∈ s) : (e i+1)*w i ≤ (64*a+84)*2^rank i := by
      have u : 0 < i ∧ i ≤ 37 := by
        rw [shape] at hi
        simp only [mem_insert,mem_singleton] at hq hi
        omega
      have h : (2^w i)^e i ≤ ((2^a)^(4*2^rank i))^16 := by
        apply (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (pow_ne_zero 16 u.1.ne')) (e i)).trans
        rw [← pow_mul,mul_comm 16,pow_mul]
        exact Nat.pow_le_pow_left ((ranked i hi).trans (Nat.pow_le_pow_left ka _)) 16
      rw [← pow_mul,← pow_mul,← pow_mul] at h
      have t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
      have upper : w i < 84 := Nat.log_lt_of_lt_pow (pow_ne_zero 16 u.1.ne')
        ((Nat.pow_le_pow_left u.2 16).trans_lt (by decide))
      have one : 0 < 2^rank i := by positivity
      have b : w i * e i ≤ 64*a*2^rank i := t.trans_eq (by ring)
      rw [add_mul,add_mul,mul_comm (e i),one_mul]
      omega
    have z : (∏ i ∈ s, (e i+1)*w i) ≤ ∏ i ∈ s, (64*a+84)*2^rank i :=
      prod_le_prod (fun _ _ => Nat.zero_le _) aux
    rw [prod_mul_distrib,prod_mul_distrib,prod_const,Finset.prod_pow_eq_pow_sum,hs] at z
    have b : 2*(∑ i ∈ s, rank i)+s.card ≤ s.card*s.card := total_rank s x
    rw [hs] at b
    exact (Nat.mul_le_mul_left T limits.2).trans (z.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
  have lower : K ≤ 3*7*T*59814755^2 := key.le.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left limits.1 2))
  have small := step 220 loose
  have first : K ≤ 2^133 := by omega
  have final := step 133 first
  constructor <;> omega

set_option maxHeartbeats 1500000 in
lemma power_window {m : Finset ℕ} {e : ℕ → ℕ} {p g q : ℕ}
    (pr : ∀ i ∈ m, 5 ≤ i) (hs : m.card=7) (pp : 0 < p) (pg : p ≤ g)
    (hq : q ∈ ({23,29,31,37} : Finset ℕ)) (shape : m={5,7,11,13,17,19,q}) :
  let k := m.card
  let T := ∏ i ∈ m, (e i+1)
  let N := ∏ i ∈ m, i^e i
  let E := 2^k*3^(k-7)
  let a := (k+15)*(4*E)*2
  let b₀ := 2*(Nat.log 3 (3*a)+1)*a
  let L := (1658880*(k-6)-1)/42265
  let B := 3*k*b₀^k*L^14
  (∃ b ⊆ m, b.card=7 ∧
  let K := 3*k*T*(∏ i ∈ b, i)^2
  T ≤ b₀^k ∧ K ≤ B ∧ p ≤ K^E ∧ g ≤ K^(2*E) ∧ K*N*p*g ≤ K^(4*E) ∧
  (k=7 → ∀ i ∈ m, i^e i ≤ K^(4*2^(m.filter (fun j => j^e j < i^e i)).card))) →
  T ≤ 2^72 ∧ p ≤ 2^16384 ∧ g ≤ 2^32768 ∧ N ≤ 2^65536 ∧
  (∀ i ∈ m, i^e i ≤ 2^(512*2^(m.filter (fun j => j^e j < i^e i)).card)) ∧
  (∀ i ∈ m, e i ≤ 16384) := by
  intro k T N E a b₀ L B h
  have top : B ≤ 2^220 := by
    unfold B L b₀ a E k
    rw [hs]
    decide +kernel
  obtain ⟨b,sub,hb,r⟩ := h
  have same := eq_of_subset_of_card_le sub (le_trans hs.le hb.ge)
  subst b
  let K := 3*k*T*(∏ i ∈ m, i)^2
  obtain ⟨_,small,px,gx,tot,ranked⟩ := r
  have key : K=3*7*(∏ i ∈ m, (e i+1))*(∏ i ∈ m, i)^2 := by unfold K k T;rw [hs]
  obtain ⟨bK,bT⟩ := seven_bits hs q hq shape key (small.trans top) (ranked hs)
  have ex : E=128 := by unfold E k;rw [hs];decide
  change p ≤ K^E at px
  change g ≤ K^(2*E) at gx
  change K*N*p*g ≤ K^(4*E) at tot
  rw [ex] at px gx tot
  have kp : 0 < K := Nat.mul_pos (Nat.mul_pos (by unfold k;omega) (tau_pos m e))
    (pow_pos (prod_pos fun i hi => by have := pr i hi;omega) _)
  have n : N ≤ K^(4*128) := calc
    _ ≤ K*N := Nat.le_mul_of_pos_left _ kp
    _ ≤ K*N*p := Nat.le_mul_of_pos_right _ pp
    _ ≤ K*N*p*g := Nat.le_mul_of_pos_right _ (pp.trans_le pg)
    _ ≤ _ := tot
  have bound (i : ℕ) (hi : i ∈ m) :
      i^e i ≤ 2^(512*2^(m.filter (fun j => j^e j < i^e i)).card) := by
    refine ((ranked hs i hi).trans (Nat.pow_le_pow_left bK _)).trans_eq ?_
    rw [← pow_mul,← mul_assoc,show 128*4=512 by decide]
  refine ⟨bT,?_,?_,?_,bound,?_⟩
  · exact (px.trans (Nat.pow_le_pow_left bK _)).trans_eq (by rw [← pow_mul])
  · exact (gx.trans (Nat.pow_le_pow_left bK _)).trans_eq (by rw [← pow_mul])
  · have dn (a : ℕ) : K^a ≤ 2^(128*a) := (Nat.pow_le_pow_left bK a).trans_eq
      (pow_mul 2 128 a).symm
    have b := n.trans (dn (4*128))
    rw [show 128*(4*128)=65536 by decide] at b
    exact b
  intro i hi
  have s : m.filter (fun j => j^e j < i^e i) ⊆ m.erase i := by
    intro j h
    obtain ⟨jj,lt⟩ := mem_filter.mp h
    exact mem_erase.mpr ⟨by rintro rfl;exact lt_irrefl _ lt,jj⟩
  have l := card_le_card s
  rw [card_erase_of_mem hi,hs] at l
  have y := ((Nat.pow_le_pow_left (show 2^2 ≤ i by have := pr i hi;omega) (e i)).trans
    (bound i hi)).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l)))
  rw [← pow_mul] at y
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp y
  omega

/- The moment comparisons and the one-coordinate quotient are from
   the reduction for eight primes, PR 407751. Here the input to the
   comparison is the strict inequality on the seven-prime prefix. -/
/- Ordering normalized moments without rational division. -/

lemma fraction_chain {a b d m n k : ℕ} (p : 0 < n)
    (u : a*n ≤ b*m) (v : b*k ≤ d*n) : a*k ≤ d*m := by
  apply Nat.le_of_mul_le_mul_right _ p
  linarith only [Nat.mul_le_mul_right k u,Nat.mul_le_mul_right m v]

lemma ordered_moments {p i j : ℕ} (hp : 2 ≤ p) (le : i ≤ j) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let Z (p d : ℕ) := (d+1)*p^d
    M p i*Z p j ≤ M p j*Z p i := by
  intro M Z
  let G (d : ℕ) := ∑ x ∈ range (d+1),p^x
  have pos := show 0 < p by omega
  have geom (d : ℕ) : (p-1)*G d+1=p*p^d := (local_facts.1 hp _).1
  have mom (d : ℕ) : (p-1)*M p d+G d=p*Z p d := (local_facts.1 hp _).2
  have step (d : ℕ) : M p d*Z p (d+1) ≤ M p (d+1)*Z p d := by
    have recg : G (d+1)=p*G d+1 := by
      have g := geom (d+1)
      rw [pow_succ] at g
      apply Nat.eq_of_mul_eq_mul_left (show 0<p-1 by omega)
      linarith only [g,Nat.sub_add_cancel (by omega : 1 ≤ p),congrArg (fun x : ℕ => p*x) (geom d)]
    have sm : d+1 ≤ G d := by
      calc
        _ = ∑ _x ∈ range (d+1), 1 := by simp
        _ ≤ _ := sum_le_sum fun x _ => Nat.one_le_pow _ _ pos
    have v : G (d+1)*Z p d ≤ G d*Z p (d+1) := by
      have z := sm.trans (Nat.le_mul_of_pos_left _ pos)
      unfold Z
      rw [recg,pow_succ]
      linarith only [Nat.mul_le_mul_right (p^d) z]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
    linarith only [v,congrArg (fun x : ℕ => x*Z p d) (mom (d+1)),
      congrArg (fun x : ℕ => x*Z p (d+1)) (mom d)]
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact fraction_chain (show 0 < Z p j from local_facts.2.1 hp _) ih (step j)

lemma upper_moment {p : ℕ} (hp : 2 ≤ p) (i : ℕ) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let Z (p d : ℕ) := (d+1)*p^d
    M p i*(p-1) ≤ p*Z p i := by
  intro M Z
  rw [mul_comm]
  exact le_of_add_le_left (local_facts.1 hp i).2.le

/- Finite comparisons for an infinite pair of sequences of moments. -/

lemma scale_mono {a b m n : ℕ} (h : a*n ≤ b*m) (k : ℕ) : k*a*n ≤ k*b*m := by
  rw [mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ h

lemma separation_test {p q i j c : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hi : 0 < i) :
    let V (p d : ℕ) := (p*((d+1)*(p-1)-1)*p^d+1)/(p-1)^2
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let Z (p d : ℕ) := (d+1)*p^d
    40000000000*q*Z p c ≤ 39999999999*V p c*(q-1) →
    (∀ x : ℕ, 1 ≤ x → x < c → ∃ k : ℕ,
      40000000000*V q k*Z p x ≤ 39999999999*V p x*Z q k ∧
      40000000000*V p x*Z q (k+1) ≤ 39999999999*V q (k+1)*Z p x) →
    40000000000*M q j*Z p i ≤ 39999999999*M p i*Z q j ∨
    40000000000*M p i*Z q j ≤ 39999999999*M q j*Z p i := by
  intro V M Z high sep
  have eq {p : ℕ} (h : 2 ≤ p) (x : ℕ) : V p x=M p x := by
    have e : (p-1)^2*M p x=p*((x+1)*(p-1)-1)*p^x+1 := (local_facts.2.2.2.1 h x).1
    unfold V
    rw [← e,Nat.mul_div_cancel_left _ (pow_pos (show 0<p-1 by omega) _)]
  have jp (x : ℕ) : 0 < Z q x := local_facts.2.1 hq x
  by_cases y : c ≤ i
  · left
    rw [eq hp] at high
    have u := fraction_chain (show 0 < q-1 by omega)
      (scale_mono (upper_moment hq j) 40000000000) high
    exact fraction_chain (show 0 < Z p c from local_facts.2.1 hp c)
      u (scale_mono (ordered_moments hp y) 39999999999)
  obtain ⟨k,l,r⟩ := sep i hi (not_le.mp y)
  rw [eq hq,eq hp] at l
  rw [eq hp,eq hq] at r
  rcases le_or_gt j k with u|u
  · exact Or.inl (fraction_chain (jp k) (scale_mono (ordered_moments hq u) 40000000000) l)
  exact Or.inr (fraction_chain (jp (k+1)) r
    (scale_mono (ordered_moments hq (show k+1 ≤ j from u)) 39999999999))

/- The gaps between the four possible seventh primes exceed the error in the truncated equation. -/

set_option maxHeartbeats 3200000 in
lemma disjoint_moments {p q i j : ℕ} (hp : p ∈ ({23,29,31,37} : Finset ℕ))
    (hq : q ∈ ({23,29,31,37} : Finset ℕ)) (lt : p < q) (hi : 0 < i) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let Z (p d : ℕ) := (d+1)*p^d
    40000000000*M q j*Z p i ≤ 39999999999*M p i*Z q j ∨
    40000000000*M p i*Z q j ≤ 39999999999*M q j*Z p i := by
  simp only [mem_insert,mem_singleton] at hp hq
  rcases hp with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl <;> try omega
  · refine separation_test (c:=4) (by decide) (by decide) hi (by decide +kernel) ?_
    intro x h l
    interval_cases x
    · exact ⟨1,by decide +kernel,by decide +kernel⟩
    · exact ⟨5,by decide +kernel,by decide +kernel⟩
    · exact ⟨16,by decide +kernel,by decide +kernel⟩
  · refine separation_test (c:=3) (by decide) (by decide) hi (by decide +kernel) ?_
    intro x h l
    interval_cases x
    · exact ⟨1,by decide +kernel,by decide +kernel⟩
    · exact ⟨8,by decide +kernel,by decide +kernel⟩
  · refine separation_test (c:=2) (by decide) (by decide) hi (by decide +kernel) ?_
    intro x h l
    interval_cases x
    · exact ⟨3,by decide +kernel,by decide +kernel⟩
  · refine separation_test (c:=15) (by decide) (by decide) hi (by decide +kernel) ?_
    intro x h l
    interval_cases x
    · exact ⟨1,by decide +kernel,by decide +kernel⟩
    · exact ⟨2,by decide +kernel,by decide +kernel⟩
    · exact ⟨4,by decide +kernel,by decide +kernel⟩
    · exact ⟨5,by decide +kernel,by decide +kernel⟩
    · exact ⟨8,by decide +kernel,by decide +kernel⟩
    · exact ⟨10,by decide +kernel,by decide +kernel⟩
    · exact ⟨14,by decide +kernel,by decide +kernel⟩
    · exact ⟨18,by decide +kernel,by decide +kernel⟩
    · exact ⟨25,by decide +kernel,by decide +kernel⟩
    · exact ⟨34,by decide +kernel,by decide +kernel⟩
    · exact ⟨48,by decide +kernel,by decide +kernel⟩
    · exact ⟨73,by decide +kernel,by decide +kernel⟩
    · exact ⟨130,by decide +kernel,by decide +kernel⟩
    · exact ⟨404,by decide +kernel,by decide +kernel⟩
  · refine separation_test (c:=4) (by decide) (by decide) hi (by decide +kernel) ?_
    intro x h l
    interval_cases x
    · exact ⟨1,by decide +kernel,by decide +kernel⟩
    · exact ⟨5,by decide +kernel,by decide +kernel⟩
    · exact ⟨20,by decide +kernel,by decide +kernel⟩
  · refine separation_test (c:=6) (by decide) (by decide) hi (by decide +kernel) ?_
    intro x h l
    interval_cases x
    · exact ⟨1,by decide +kernel,by decide +kernel⟩
    · exact ⟨3,by decide +kernel,by decide +kernel⟩
    · exact ⟨8,by decide +kernel,by decide +kernel⟩
    · exact ⟨20,by decide +kernel,by decide +kernel⟩
    · exact ⟨153,by decide +kernel,by decide +kernel⟩

/- Determine the seventh prime by at most three exact comparisons. -/

lemma reject_cross {a b m n x y : ℕ} (p : 0 < n)
    (hi : 39999999999*(a*n) ≤ 40000000000*(b*m)) (lo : b*x < a*y)
    (u : 40000000000*m*y ≤ 39999999999*x*n) : False := by
  linarith only [Nat.mul_le_mul_right y hi,Nat.mul_le_mul_left b u,
    Nat.mul_lt_mul_of_pos_right lo p]

lemma select_prime {a b q : ℕ} (hq : q ∈ ({23,29,31,37} : Finset ℕ)) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let Z (p d : ℕ) := (d+1)*p^d
    let j (p : ℕ) := p*b/((p-1)*(p*b-(p-1)*a))-1
    let fit (p : ℕ) := 0 < j p ∧ b*M p (j p) < a*Z p (j p) ∧
      39999999999*(a*Z p (j p)) ≤ 40000000000*(b*M p (j p))
    fit q → q = (if fit 23 then 23 else if fit 29 then 29 else if fit 31 then 31 else 37) := by
  intro M Z j fit valid
  have pos (p : ℕ) (u : p ∈ ({23,29,31,37} : Finset ℕ)) :
      0 < Z p (j p) := by
    simp only [mem_insert,mem_singleton] at u
    exact local_facts.2.1 (by omega : 2 ≤ p) _
  have no (p : ℕ) (u : p ∈ ({23,29,31,37} : Finset ℕ)) (lt : p < q) :
      ¬fit p := by
    intro w
    have d := disjoint_moments (i:=j p) (j:=j q) u hq lt w.1
    rcases d with x|x
    · exact reject_cross (pos _ hq) valid.2.2 w.2.1 x
    exact reject_cross (pos _ u) w.2.2 valid.2.1 x
  simp only [mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · rw [if_pos valid]
  · rw [if_neg (no 23 (by decide) (by decide)),if_pos valid]
  · rw [if_neg (no 23 (by decide) (by decide)),if_neg (no 29 (by decide) (by decide)),if_pos valid]
  rw [if_neg (no 23 (by decide) (by decide)),if_neg (no 29 (by decide) (by decide)),
    if_neg (no 31 (by decide) (by decide))]

/- Recovery of a further exponent from either side of an asymptotic ratio. -/

set_option maxHeartbeats 1400000 in
lemma pivot_division {p d x h m a b : ℕ}
    (dp : 0 < d) (bp : 0 < b) (extra : h+1 ≤ x) (pe : p=d+1)
    (w : d^2*m+p*x=p*d*h*x+1)
    (lo : b*m < a*h*x) (hi : 39999999999*(a*h*x) ≤ 40000000000*(b*m))
    (small : p*h*(h+1) < 40000000000) :
    d*a < p*b ∧ h=p*b/(d*(p*b-d*a)) := by
  have xp : 0 < x := by omega
  have good : (h+1)*d*(d*a)+p*b < (h+1)*d*(p*b) := by
    by_contra! h₁
    have g := Nat.mul_le_mul_right (39999999999*h*x) h₁
    have s := Nat.mul_lt_mul_of_pos_right small (show 0 < d*b*x by positivity)
    have t : d*x+(h+1) ≤ p*x := by rw [pe,add_mul,one_mul];omega
    linarith only [g,s,Nat.mul_le_mul_right ((h+1)*d^2) hi,
      congrArg (fun y : ℕ => 40000000000*b*(h+1)*y) w,
      Nat.mul_le_mul_left (40000000000*b) t,Nat.zero_le (p*b*h*x)]
  have score : d*a < p*b :=
    lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ (p*b)) good) (Nat.zero_le _)
  let L := p*b-d*a
  have t : L+d*a=p*b := Nat.sub_add_cancel score.le
  have y : h*(d*L) ≤ p*b := by
    apply Nat.le_of_mul_le_mul_right _ xp
    linarith only [congrArg (fun z : ℕ => h*d*x*z) t,
      congrArg (fun z : ℕ => b*z) w,Nat.mul_lt_mul_of_pos_left lo (pow_pos dp 2),bp]
  have z : p*b < (h+1)*(d*L) := by
    linarith only [good,congrArg (fun z : ℕ => (h+1)*d*z) t]
  have pos := Nat.mul_pos dp (Nat.sub_pos_of_lt score)
  exact ⟨score,le_antisymm ((Nat.le_div_iff_mul_le pos).mpr y)
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr z))⟩

lemma enough_space {p : ℕ} (hp : 5 ≤ p) {e : ℕ} (he : 0 < e) :
    (e+1)+1 ≤ p^e := by
  induction e with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [pow_one];omega
    | succ k =>
      have t := Nat.mul_le_mul (ih (Nat.succ_pos k)) hp
      rw [pow_succ]
      omega

/- A seven-factor product in the projected range determines every single exponent given the other six. -/

lemma narrow_estimate {s : Finset ℕ} {e : ℕ → ℕ} {q : ℕ}
    (hs : s.card=7) (hp : ∀ i ∈ s,5 ≤ i ∧ 0 < e i)
    (hq : q ∈ ({23,29,31,37} : Finset ℕ)) (row : s={5,7,11,13,17,19,q}) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let G (p d : ℕ) := ∑ j ∈ range (d+1),p^j
    let Z (p d : ℕ) := (d+1)*p^d
    let a := 2*(∏ i ∈ s,Z i (e i))
    let b := ∏ i ∈ s,M i (e i)
    let c := ∏ i ∈ s,G i (e i)
    a ≤ b+c → 39999999999*a ≤ 40000000000*b ∧ 54000000000 ≤ ∏ i ∈ s,(e i+1) := by
  intro M G Z a b c high
  have two (i : ℕ) (hi : i ∈ s) : 2 ≤ i := le_trans (by decide) (hp _ hi).1
  let R := ∏ i ∈ s,i
  let F := ∏ i ∈ s,(i-1)
  let N := ∏ i ∈ s,i^e i
  let T := ∏ i ∈ s,(e i+1)
  have f : 0 < F := prod_pos fun i hi => by have := hp i hi;omega
  have y : F*c ≤ R*N := by
    unfold F c R N
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    exact le_of_add_le_left (local_facts.1 (two i hi) (e i)).1.le
  obtain ⟨low,_,_,_,w⟩ := divisor_weight.1 (s:=s) (e:=e) two (fun i hi => (hp i hi).2) hs hq row high
  change 106000000000*R ≤ 4*F*T at w
  have z : a=2*(T*N) := by unfold a Z;rw [prod_mul_distrib]
  have u : 40000000000*c ≤ a := by
    rw [z]
    apply Nat.le_of_mul_le_mul_left _ f
    linarith only [y,Nat.mul_le_mul_right N w,Nat.zero_le (F*c)]
  exact ⟨by omega,low⟩

lemma one_missing {s : Finset ℕ} {e : ℕ → ℕ} {p : ℕ} (hm : p ∈ s)
    (hp : ∀ i ∈ s,5 ≤ i ∧ 0 < e i) (top : p ≤ 37) (ex : e p ≤ 28224) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let Z (p d : ℕ) := (d+1)*p^d
    let a := 2*(∏ i ∈ s.erase p,Z i (e i))
    let b := ∏ i ∈ s.erase p,M i (e i)
    b*M p (e p) < a*Z p (e p) →
    39999999999*(a*Z p (e p)) ≤ 40000000000*(b*M p (e p)) →
    (p-1)*a < p*b ∧ e p+1=p*b/((p-1)*(p*b-(p-1)*a)) := by
  intro M Z a b lo hi
  have h := hp p hm
  have bp : 0 < b := by
    refine prod_pos ?_
    intro i v
    have facts := hp i (mem_of_mem_erase v)
    exact (Nat.zero_le _).trans_lt (local_facts.2.2.1 (p:=i) (by omega) facts.2).1
  have gap : (p-1)^2*M p (e p)+p*p^e p=p*(p-1)*(e p+1)*p^e p+1 := by
    have m : (p-1)^2*M p (e p) = p*((e p+1)*(p-1)-1)*p^e p + 1 :=
      (local_facts.2.2.2.1 (p:=p) (by omega) (e p)).1
    have g : 1 ≤ (e p+1)*(p-1) := Nat.mul_pos (Nat.succ_pos _) (by omega)
    linarith only [m,congrArg (fun x : ℕ => p*x*p^e p) (Nat.sub_add_cancel g)]
  have l : p*(e p+1)*(e p+1+1)<40000000000 :=
    (Nat.mul_le_mul (Nat.mul_le_mul top (Nat.succ_le_succ ex)) (Nat.succ_le_succ
      (Nat.succ_le_succ ex))).trans_lt (by decide)
  unfold Z at lo hi
  rw [← mul_assoc a] at lo hi
  exact pivot_division (by omega : 0 < p-1) bp (enough_space h.1 h.2) (by omega) gap lo hi l

set_option maxHeartbeats 1300000 in
lemma six_values {s : Finset ℕ} {e : ℕ → ℕ} {q : ℕ}
    (hs : s.card=7) (hp : ∀ i ∈ s,5 ≤ i ∧ 0 < e i)
    (hq : q ∈ ({23,29,31,37} : Finset ℕ)) (row : s={5,7,11,13,17,19,q})
    (ex : ∀ i ∈ s,e i ≤ 16384) :
    let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
    let G (p d : ℕ) := ∑ j ∈ range (d+1),p^j
    let Z (p d : ℕ) := (d+1)*p^d
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    let a := 2*(∏ i ∈ t,Z i (e i))
    let b := ∏ i ∈ t,M i (e i)
    let c := ∏ i ∈ t,G i (e i)
    let j (p : ℕ) := p*b/((p-1)*(p*b-(p-1)*a))-1
    let fit (p : ℕ) := 0 < j p ∧ b*M p (j p) < a*Z p (j p) ∧
      39999999999*(a*Z p (j p)) ≤ 40000000000*(b*M p (j p))
    let Q := if fit 23 then 23 else if fit 29 then 29 else if fit 31 then 31 else 37
    let l := j Q
    let A := a*Z Q l
    let B := b*M Q l
    let C := c*G Q l
    (∏ i ∈ s,M i (e i)) < 2*(∏ i ∈ s,Z i (e i)) →
    2*(∏ i ∈ s,Z i (e i)) ≤ (∏ i ∈ s,M i (e i)) + (∏ i ∈ s,G i (e i)) →
    q=Q ∧ e q=l ∧ 2*(∏ i ∈ s,Z i (e i))=A ∧
      (∏ i ∈ s,M i (e i))=B ∧ (∏ i ∈ s,G i (e i))=C ∧ fit Q ∧
      s=insert Q t ∧ (∀ i ∈ s, (if i=Q then l else e i)=e i) ∧
      54000000000 ≤ ∏ i ∈ s,(e i+1) := by
  intro M G Z t a b c j fit Q l A B C le high
  have pq : q ∈ s := by rw [row];simp
  have miss : s.erase q=t := by
    rw [row]
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨sharp,many⟩ := narrow_estimate (e:=e) hs hp hq row high
  have va : 2*(∏ i ∈ s,Z i (e i))=a*Z q (e q) := by
    unfold a
    rw [← miss,mul_assoc,prod_erase_mul _ _ pq]
  have vb : (∏ i ∈ s,M i (e i))=b*M q (e q) := by
    unfold b
    rw [← miss,prod_erase_mul _ _ pq]
  have vc : (∏ i ∈ s,G i (e i))=c*G q (e q) := by
    unfold c
    rw [← miss,prod_erase_mul _ _ pq]
  change (∏ i ∈ s,M i (e i)) < 2*(∏ i ∈ s,Z i (e i)) at le
  change 39999999999*(2*(∏ i ∈ s,Z i (e i))) ≤ 40000000000*(∏ i ∈ s,M i (e i)) at sharp
  rw [va,vb] at le sharp
  have top : q ≤ 37 := by simp only [mem_insert,mem_singleton] at hq;omega
  have sj : (q-1)*a < q*b ∧ e q+1=q*b/((q-1)*(q*b-(q-1)*a)) := by
    have r := one_missing (e:=e) pq hp top ((ex _ pq).trans (by decide))
    rw [miss] at r
    exact r le sharp
  have jq : j q=e q := by unfold j;rw [← sj.2,Nat.add_sub_cancel]
  have ok : fit q := by
    unfold fit
    rw [jq]
    exact ⟨(hp _ pq).2,le,sharp⟩
  have choose : q=Q := select_prime (a:=a) (b:=b) hq ok
  have jl : l=e q := by unfold l;rw [← choose,jq]
  have aa : 2*(∏ i ∈ s,Z i (e i))=A := by unfold A;rw [← choose,jl,va]
  have bb : (∏ i ∈ s,M i (e i))=B := by unfold B;rw [← choose,jl,vb]
  have cc : (∏ i ∈ s,G i (e i))=C := by unfold C;rw [← choose,jl,vc]
  refine ⟨choose,jl.symm,aa,bb,cc,choose ▸ ok,?_,?_,many⟩
  · rw [← choose,← miss,insert_erase pq]
  · intro i _
    rw [← choose,jl]
    split <;> simp_all only

/- Pairing with the smallest possible primes does not decrease either
   normalized sum. There is no ordering assumption on the exponents. -/
lemma prime_pairing {s t : Finset ℕ} (size : t.card=s.card)
    (low : ∀ i ∈ t, ∀ j ∈ s, j ∉ t → i ≤ j) :
    ∃ f : ℕ → ℕ, (∀ i ∈ t, f i ∈ s ∧ i ≤ f i) ∧
      ∀ a : ℕ → ℕ, (∏ i ∈ t, a (f i))=∏ i ∈ s,a i := by
  let r : (t \ s : Finset ℕ) ≃ (s \ t : Finset ℕ) :=
    Finset.equivOfCardEq (card_sdiff_comm size)
  let f (i : ℕ) := if h : i ∈ t \ s then (r ⟨i,h⟩).val else i
  have inside (i : ℕ) (h : i ∈ t) : f i ∈ s ∧ i ≤ f i := by
    unfold f
    split
    · rename_i u
      obtain ⟨l,m⟩ := mem_sdiff.mp (r ⟨i,u⟩).property
      exact ⟨l,low i h _ l m⟩
    · rename_i u
      exact ⟨by_contra fun m => u (mem_sdiff.mpr ⟨h,m⟩),le_rfl⟩
  refine ⟨f,inside,?_⟩
  intro a
  refine prod_bij (fun i _ => f i) (fun i h => (inside i h).1) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj eq
    change f i=f j at eq
    by_cases v : i ∈ t \ s
    · rw [show f i=_ from dif_pos v] at eq
      by_cases w : j ∈ t \ s
      · rw [show f j=_ from dif_pos w] at eq
        exact congrArg Subtype.val (r.injective (Subtype.ext eq))
      rw [show f j=j from dif_neg w] at eq
      exact False.elim ((mem_sdiff.mp (r ⟨i,v⟩).property).2 (eq.symm ▸ hj))
    rw [show f i=i from dif_neg v] at eq
    by_cases w : j ∈ t \ s
    · rw [show f j=_ from dif_pos w] at eq
      exact False.elim ((mem_sdiff.mp (r ⟨j,w⟩).property).2 (eq ▸ hi))
    rwa [show f j=j from dif_neg w] at eq
  · intro j hj
    by_cases w : j ∈ t
    · exact ⟨j,w,dif_neg (fun h => (mem_sdiff.mp h).2 hj)⟩
    obtain ⟨⟨i,u⟩,eq⟩ := r.surjective ⟨j,mem_sdiff.mpr ⟨hj,w⟩⟩
    refine ⟨i,(mem_sdiff.mp u).1,?_⟩
    rw [show f i=_ from dif_pos u]
    exact congrArg Subtype.val eq

set_option maxHeartbeats 1300000 in
lemma move_to_first {s t : Finset ℕ} {e : ℕ → ℕ} (size : t.card=s.card)
    (hp : ∀ i ∈ t, 2 ≤ i)
    (low : ∀ i ∈ t, ∀ j ∈ s, j ∉ t → i ≤ j) (he : ∀ i ∈ s, 0 < e i) :
  let M (i f : ℕ) := ∑ j ∈ range (f+1), i^j*(j+1)
  let G (i f : ℕ) := ∑ j ∈ range (f+1), i^j
  let Z (i f : ℕ) := (f+1)*i^f
  2*(∏ i ∈ s, Z i (e i)) ≤ (∏ i ∈ s, M i (e i))+(∏ i ∈ s, G i (e i)) →
  ∃ x : ℕ → ℕ, (∀ i ∈ t, 0 < x i) ∧ (∏ i ∈ t, (x i+1))=(∏ i ∈ s, (e i+1)) ∧
    2*(∏ i ∈ t, Z i (x i)) ≤ (∏ i ∈ t, M i (x i))+(∏ i ∈ t, G i (x i)) ∧
    (∏ i ∈ s, G i (e i))*(∏ i ∈ t, Z i (x i)) ≤
      (∏ i ∈ t, G i (x i))*(∏ i ∈ s, Z i (e i)) := by
  intro M G Z high
  obtain ⟨f,hf,prod⟩ := prime_pairing size low
  let x (i : ℕ) := e (f i)
  have both (i : ℕ) (hi : i ∈ t) (j : ℕ) (hj : j ∈ range (x i+1)) :
      f i^j*i^x i ≤ i^j*f i^x i := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (mem_range.mp hj))
    rw [hu,pow_add,pow_add]
    simpa only [← mul_assoc,mul_comm (f i^j) (i^j)] using
      Nat.mul_le_mul_left (i^j*f i^j) (Nat.pow_le_pow_left (hf i hi).2 u)
  have upper (a : ℕ → ℕ → ℕ)
      (w : ∀ i ∈ t, a (f i) (x i)*Z i (x i) ≤ a i (x i)*Z (f i) (x i)) :
      (∏ i ∈ s, a i (e i))*(∏ i ∈ t, Z i (x i)) ≤
        (∏ i ∈ t, a i (x i))*(∏ i ∈ s, Z i (e i)) := by
    rw [← prod (fun i => a i (e i)),← prod (fun i => Z i (e i)),
      ← prod_mul_distrib,← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) w
  have g := upper G (by
    intro i hi
    unfold G Z
    rw [sum_mul,sum_mul]
    exact sum_le_sum fun j hj => by
      rw [mul_left_comm _ (x i+1),mul_left_comm (i^j) (x i+1)]
      exact Nat.mul_le_mul_left _ (both i hi j hj))
  have m := upper M (by
    intro i hi
    unfold M Z
    rw [sum_mul,sum_mul]
    exact sum_le_sum fun j hj => by
      linarith only [Nat.mul_le_mul_left ((j+1)*(x i+1)) (both i hi j hj)])
  refine ⟨x,fun i h => he _ (hf i h).1,prod (fun i => e i+1),?_,g⟩
  have zp : 0 < ∏ i ∈ s, Z i (e i) := by
    rw [← prod (fun i => Z i (e i))]
    exact prod_pos fun i h => local_facts.2.1 ((hp i h).trans (hf i h).2) _
  apply Nat.le_of_mul_le_mul_right _ zp
  linarith only [Nat.mul_le_mul_right (∏ i ∈ t, Z i (x i)) high,m,g]

/- The two applications of the integer mean bound first use the
   trivial height bound, then use the improvement obtained from it.
   The loss estimate below is the one in divisor_weight. -/
set_option maxHeartbeats 2600000 in
lemma minimum_weight {s t : Finset ℕ} {e : ℕ → ℕ} {a c : ℕ}
    (size : t.card=s.card) (hp : ∀ i ∈ t, 2 ≤ i)
    (low : ∀ i ∈ t, ∀ j ∈ s, j ∉ t → i ≤ j) (he : ∀ i ∈ s, 0 < e i)
    (tab : ∀ T : ℕ, 2^t.card ≤ T →
      (∀ w k : ℕ, w ≤ T →
        (∀ z : ℕ, 2*(1000000000+z)*w*(∏ i ∈ t, (i-1)) ≤
          (1000000000*w+1000000000+z)*(∏ i ∈ t, i) → z+t.card ≤ t.card*k) →
        1000000000^t.card ≤ (∏ i ∈ t, (i-1))*T*k^t.card) →
      a ≤ T ∧ c*(∏ i ∈ t, i) ≤ 2*(∏ i ∈ t, (i-1))*T) :
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  2*(∏ i ∈ s, scale i (e i)) ≤
    (∏ i ∈ s, moment i (e i+1))+(∏ i ∈ s, geom i (e i+1)) →
  a ≤ (∏ i ∈ s, (e i+1)) ∧ c*(∏ i ∈ s, geom i (e i+1)) ≤ 2*(∏ i ∈ s, scale i (e i)) := by
  intro moment geom scale big
  have telescoping : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      (p-1)*geom p (e+1) + 1 = p*p^e ∧
      (p-1)*moment p (e+1) + geom p (e+1) = p*scale p e := local_facts.1
  have scale_pos : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      0 < scale p e := local_facts.2.1

  have moment_loss {s : Finset ℕ} {e : ℕ → ℕ} {U Z W : ℕ}
      (hp : ∀ i ∈ s, 2 ≤ i)
      (eq : 2*(∏ i ∈ s, scale i (e i)) ≤
        (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)))
      (hz : Z ≤ ∑ i ∈ s, U/((i-1)*(e i+1))) (hw : W ≤ ∏ i ∈ s, (e i+1)) :
      2*(U+Z)*W*(∏ i ∈ s, (i-1)) ≤ (U*W+U+Z)*(∏ i ∈ s, i) := by
    have cmp (i : ℕ) (hi : i ∈ s) : (i-1)*moment i (e i+1) ≤ i*scale i (e i) := by
      have := (telescoping (hp i hi) (e i)).2
      omega
    have p := additive_loss s (fun i => (i-1)*moment i (e i+1)) (fun i => i*scale i (e i))
      (fun i => U/((i-1)*(e i+1))) U cmp (by
        intro i hi
        have z := (telescoping (hp i hi) (e i)).2
        have low : moment i (e i+1) ≤ (e i+1)*geom i (e i+1) := by
          unfold moment geom
          rw [mul_sum]
          apply sum_le_sum
          intro j hj
          rw [mul_comm (e i+1)]
          exact Nat.mul_le_mul_left _ (mem_range.mp hj)
        let w := U/((i-1)*(e i+1))
        have v := Nat.mul_le_mul_left (w*(i-1)) low
        have g := Nat.mul_le_mul_right (geom i (e i+1))
          (show w*((i-1)*(e i+1)) ≤ U from Nat.div_mul_le_self _ _)
        change (U+w)*_ ≤ _
        linarith only [v,g,congrArg (fun x : ℕ => U*x) z])
    have a := (Nat.mul_le_mul_right _ (Nat.add_le_add_left hz U)).trans p
    have b : (∏ i ∈ s, (e i+1)*((i-1)*geom i (e i+1))) ≤ ∏ i ∈ s, i*scale i (e i) := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro i hi
      have z := (telescoping (hp i hi) (e i)).1
      unfold scale
      rw [mul_left_comm i]
      exact Nat.mul_le_mul_left _ (by omega)
    simp only [prod_mul_distrib] at a b
    have c := (Nat.mul_le_mul_right _ hw).trans b
    apply Nat.le_of_mul_le_mul_right _ (show 0 < ∏ i ∈ s, scale i (e i) from
      prod_pos fun i hi => scale_pos (hp i hi) _)
    linarith only [Nat.mul_le_mul_left W a,Nat.mul_le_mul_left (U+Z) c,
      Nat.mul_le_mul_left ((U+Z)*W*(∏ i ∈ s, (i-1))) eq]
  obtain ⟨x,xe,xt,eq,ratio⟩ := move_to_first size hp low he big
  let T := ∏ i ∈ t, (x i+1)
  have init : 2^t.card ≤ T := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => Nat.succ_le_succ (xe i hi)
  have step (w k : ℕ) (ww : w ≤ T)
      (cap : ∀ z : ℕ, 2*(1000000000+z)*w*(∏ i ∈ t, (i-1)) ≤
        (1000000000*w+1000000000+z)*(∏ i ∈ t, i) → z+t.card ≤ t.card*k) :
      1000000000^t.card ≤ (∏ i ∈ t, (i-1))*T*k^t.card := by
    have z := moment_loss (e:=x) (U:=1000000000) hp eq le_rfl ww
    exact factor_mean (e:=x) hp (cap _ z)
  obtain ⟨l,r⟩ := tab T init step
  refine ⟨l.trans_eq xt,?_⟩
  let F := ∏ i ∈ t, (i-1)
  let N := ∏ i ∈ t, i^x i
  have bound : F*(∏ i ∈ t, geom i (x i+1)) ≤ (∏ i ∈ t, i)*N := by
    unfold F N
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    exact le_of_add_le_left (telescoping (hp i hi) (x i)).1.le
  have pos : 0 < F := prod_pos fun i hi => by have := hp i hi;omega
  have good : c*(∏ i ∈ t, geom i (x i+1)) ≤ 2*(∏ i ∈ t, scale i (x i)) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    change c*(∏ i ∈ t, i) ≤ 2*F*T at r
    have z : (∏ i ∈ t, scale i (x i))=T*N := prod_mul_distrib
    rw [z]
    linarith only [Nat.mul_le_mul_right N r,Nat.mul_le_mul_left c bound]
  change (∏ i ∈ s, geom i (e i+1))*(∏ i ∈ t, scale i (x i)) ≤
    (∏ i ∈ t, geom i (x i+1))*(∏ i ∈ s, scale i (e i)) at ratio
  apply Nat.le_of_mul_le_mul_right _
    (show 0 < ∏ i ∈ t, scale i (x i) from prod_pos fun i h => scale_pos (hp i h) _)
  linarith only [Nat.mul_le_mul_left c ratio,Nat.mul_le_mul_right (∏ i ∈ s, scale i (e i)) good]

set_option maxHeartbeats 1000000 in
lemma mass_7 {s : Finset ℕ} {e : ℕ → ℕ} (size : s.card=7)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) :
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  2*(∏ i ∈ s, scale i (e i)) ≤
    (∏ i ∈ s, moment i (e i+1))+(∏ i ∈ s, geom i (e i+1)) →
  54000162897 ≤ (∏ i ∈ s, (e i+1)) ∧
  53002735183*(∏ i ∈ s, geom i (e i+1)) ≤ 2*(∏ i ∈ s, scale i (e i)) := by
  let t : Finset ℕ := {5,7,11,13,17,19,23}
  have tc : t.card=7 := by unfold t;decide +kernel
  have hp : ∀ i ∈ t, 2 ≤ i ∧ i ≤ 23 := by unfold t;decide +kernel
  have low (i : ℕ) (hi : i ∈ t) (j : ℕ) (hj : j ∈ s) (h : j ∉ t) : i ≤ j := by
    have chk : ∀ x : Fin 23, Nat.Prime x.val → 5 ≤ x.val → x.val ∈ t := by unfold t;decide +kernel
    by_contra! a
    exact h (chk ⟨j,a.trans_le (hp i hi).2⟩ (pr j hj).1 (pr j hj).2.1)
  apply minimum_weight (e:=e) (tc.trans size.symm) (fun i h => (hp i h).1) low
    (fun i h => (pr i h).2.2)
  have f : (∏ i ∈ t, (i-1))=18247680 := by unfold t;decide +kernel
  have r : (∏ i ∈ t, i)=37182145 := by unfold t;decide +kernel
  intro T hl step
  rw [tc] at hl
  rw [tc,f,r] at step
  rw [r,f]
  have first := step 128 3856114 hl (by intro z hz;omega)
  have second := step 4322582502 2688347 (by omega) (by intro z hz;omega)
  omega

set_option maxHeartbeats 1000000 in
lemma mass_8 {s : Finset ℕ} {e : ℕ → ℕ} (size : s.card=8)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) :
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  2*(∏ i ∈ s, scale i (e i)) ≤
    (∏ i ∈ s, moment i (e i+1))+(∏ i ∈ s, geom i (e i+1)) →
  380661521 ≤ (∏ i ∈ s, (e i+1)) ∧
  360746581*(∏ i ∈ s, geom i (e i+1)) ≤ 2*(∏ i ∈ s, scale i (e i)) := by
  let t : Finset ℕ := {5,7,11,13,17,19,23,29}
  have tc : t.card=8 := by unfold t;decide +kernel
  have hp : ∀ i ∈ t, 2 ≤ i ∧ i ≤ 29 := by unfold t;decide +kernel
  have low (i : ℕ) (hi : i ∈ t) (j : ℕ) (hj : j ∈ s) (h : j ∉ t) : i ≤ j := by
    have chk : ∀ x : Fin 29, Nat.Prime x.val → 5 ≤ x.val → x.val ∈ t := by unfold t;decide +kernel
    by_contra! a
    exact h (chk ⟨j,a.trans_le (hp i hi).2⟩ (pr j hj).1 (pr j hj).2.1)
  apply minimum_weight (e:=e) (tc.trans size.symm) (fun i h => (hp i h).1) low
    (fun i h => (pr i h).2.2)
  have f : (∏ i ∈ t, (i-1))=510935040 := by unfold t;decide +kernel
  have r : (∏ i ∈ t, i)=1078282205 := by unfold t;decide +kernel
  intro T hl step
  rw [tc] at hl
  rw [tc,f,r] at step
  rw [r,f]
  have first := step 256 7446531 hl (by intro z hz;omega)
  have second := step 207015231 6900601 (by omega) (by intro z hz;omega)
  omega

set_option maxHeartbeats 1000000 in
lemma mass_9 {s : Finset ℕ} {e : ℕ → ℕ} (size : s.card=9)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) :
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  2*(∏ i ∈ s, scale i (e i)) ≤
    (∏ i ∈ s, moment i (e i+1))+(∏ i ∈ s, geom i (e i+1)) →
  62822772 ≤ (∏ i ∈ s, (e i+1)) ∧
  57615575*(∏ i ∈ s, geom i (e i+1)) ≤ 2*(∏ i ∈ s, scale i (e i)) := by
  let t : Finset ℕ := {5,7,11,13,17,19,23,29,31}
  have tc : t.card=9 := by unfold t;decide +kernel
  have hp : ∀ i ∈ t, 2 ≤ i ∧ i ≤ 31 := by unfold t;decide +kernel
  have low (i : ℕ) (hi : i ∈ t) (j : ℕ) (hj : j ∈ s) (h : j ∉ t) : i ≤ j := by
    have chk : ∀ x : Fin 31, Nat.Prime x.val → 5 ≤ x.val → x.val ∈ t := by unfold t;decide +kernel
    by_contra! a
    exact h (chk ⟨j,a.trans_le (hp i hi).2⟩ (pr j hj).1 (pr j hj).2.1)
  apply minimum_weight (e:=e) (tc.trans size.symm) (fun i h => (hp i h).1) low
    (fun i h => (pr i h).2.2)
  have f : (∏ i ∈ t, (i-1))=15328051200 := by unfold t;decide +kernel
  have r : (∏ i ∈ t, i)=33426748355 := by unfold t;decide +kernel
  intro T hl step
  rw [tc] at hl
  rw [tc,f,r] at step
  rw [r,f]
  have first := step 512 10300597 hl (by intro z hz;omega)
  have second := step 49974850 10042036 (by omega) (by intro z hz;omega)
  omega

set_option maxHeartbeats 1000000 in
lemma mass_10 {s : Finset ℕ} {e : ℕ → ℕ} (size : s.card=10)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) :
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  2*(∏ i ∈ s, scale i (e i)) ≤
    (∏ i ∈ s, moment i (e i+1))+(∏ i ∈ s, geom i (e i+1)) →
  27691006 ≤ (∏ i ∈ s, (e i+1)) ∧
  24709406*(∏ i ∈ s, geom i (e i+1)) ≤ 2*(∏ i ∈ s, scale i (e i)) := by
  let t : Finset ℕ := {5,7,11,13,17,19,23,29,31,37}
  have tc : t.card=10 := by unfold t;decide +kernel
  have hp : ∀ i ∈ t, 2 ≤ i ∧ i ≤ 37 := by unfold t;decide +kernel
  have low (i : ℕ) (hi : i ∈ t) (j : ℕ) (hj : j ∈ s) (h : j ∉ t) : i ≤ j := by
    have chk : ∀ x : Fin 37, Nat.Prime x.val → 5 ≤ x.val → x.val ∈ t := by unfold t;decide +kernel
    by_contra! a
    exact h (chk ⟨j,a.trans_le (hp i hi).2⟩ (pr j hj).1 (pr j hj).2.1)
  apply minimum_weight (e:=e) (tc.trans size.symm) (fun i h => (hp i h).1) low
    (fun i h => (pr i h).2.2)
  have f : (∏ i ∈ t, (i-1))=551809843200 := by unfold t;decide +kernel
  have r : (∏ i ∈ t, i)=1236789689135 := by unfold t;decide +kernel
  intro T hl step
  rw [tc] at hl
  rw [tc,f,r] at step
  rw [r,f]
  have first := step 1024 12189439 hl (by intro z hz;omega)
  have second := step 25024959 12066663 (by omega) (by intro z hz;omega)
  omega

set_option maxHeartbeats 1000000 in
lemma mass_11 {s : Finset ℕ} {e : ℕ → ℕ} (size : s.card=11)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) :
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  2*(∏ i ∈ s, scale i (e i)) ≤
    (∏ i ∈ s, moment i (e i+1))+(∏ i ∈ s, geom i (e i+1)) →
  16465875 ≤ (∏ i ∈ s, (e i+1)) ∧
  14334565*(∏ i ∈ s, geom i (e i+1)) ≤ 2*(∏ i ∈ s, scale i (e i)) := by
  let t : Finset ℕ := {5,7,11,13,17,19,23,29,31,37,41}
  have tc : t.card=11 := by unfold t;decide +kernel
  have hp : ∀ i ∈ t, 2 ≤ i ∧ i ≤ 41 := by unfold t;decide +kernel
  have low (i : ℕ) (hi : i ∈ t) (j : ℕ) (hj : j ∈ s) (h : j ∉ t) : i ≤ j := by
    have chk : ∀ x : Fin 41, Nat.Prime x.val → 5 ≤ x.val → x.val ∈ t := by unfold t;decide +kernel
    by_contra! a
    exact h (chk ⟨j,a.trans_le (hp i hi).2⟩ (pr j hj).1 (pr j hj).2.1)
  apply minimum_weight (e:=e) (tc.trans size.symm) (fun i h => (hp i h).1) low
    (fun i h => (pr i h).2.2)
  have f : (∏ i ∈ t, (i-1))=22072393728000 := by unfold t;decide +kernel
  have r : (∏ i ∈ t, i)=50708377254535 := by unfold t;decide +kernel
  intro T hl step
  rw [tc] at hl
  rw [tc,f,r] at step
  rw [r,f]
  have first := step 2048 13575262 hl (by intro z hz;omega)
  have second := step 15700741 13516667 (by omega) (by intro z hz;omega)
  omega

/- The exceptional power dominates the square of the geometric
   product through eleven retained primes. -/
set_option maxHeartbeats 1500000 in
lemma power_gap {m : Finset ℕ} {e : ℕ → ℕ} {p g H : ℕ}
    (pr : ∀ i ∈ m, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (lo : 7 ≤ m.card) (hi : m.card ≤ 11)
    (pp : 0 < p) (pg : p ≤ g) (ht : 2 ≤ H) :
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let X := ∏ i ∈ m, moment i (e i+1)
  let Y := ∏ i ∈ m, geom i (e i+1)
  let Z := ∏ i ∈ m, scale i (e i)
  let k := m.card
  let T := ∏ i ∈ m, (e i+1)
  let N := ∏ i ∈ m, i^e i
  let E := 2^k*3^(k-7)
  let a := (k+15)*(4*E)*2
  let b₀ := 2*(Nat.log 3 (3*a)+1)*a
  let L := (1658880*(k-6)-1)/42265
  let B := 3*k*b₀^k*L^14
  (∃ b ⊆ m, b.card=7 ∧
  let K := 3*k*T*(∏ i ∈ b, i)^2
  T ≤ b₀^k ∧ K ≤ B ∧ p ≤ K^E ∧ g ≤ K^(2*E) ∧ K*N*p*g ≤ K^(4*E) ∧
  (k=7 → ∀ i ∈ m, i^e i ≤ K^(4*2^(m.filter (fun j => j^e j < i^e i)).card))) →
  2*Z*H < X*H+Y → X*H ≤ (p-1)*Y →
  let w := if k=7 then 54000162897 else if k=8 then 380661521 else
    if k=9 then 62822772 else if k=10 then 27691006 else 16465875
  let c := if k=7 then 53002735183 else if k=8 then 360746581 else
    if k=9 then 57615575 else if k=10 then 24709406 else 14334565
  w ≤ T ∧ c*Y ≤ 2*Z ∧ c*H < p ∧ 28000000 ≤ p ∧
  p ≤ 2^(444*E) ∧ g ≤ 2^(888*E) ∧ N ≤ 2^(1776*E) ∧ Y^2 < p^p := by
  intro moment geom scale X Y Z k T N E a b₀ L B data near neg w c
  have two (i : ℕ) (h : i ∈ m) := (pr i h).1.two_le
  have yb : Y ≤ Z := prod_le_prod (fun _ _ => Nat.zero_le _)
    fun i h => (local_facts.2.2.1 (two i h) (pr i h).2.2).2.2
  have high : 2*Z ≤ X+Y := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < H)
    rw [add_mul]
    exact near.le.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _)
  have lower : w ≤ T ∧ c*Y ≤ 2*Z ∧ 14000000 ≤ c ∧
      E ≤ 165888 ∧ b₀^k ≤ 2^444 ∧ B ≤ 2^444 := by
    unfold B L b₀ a E w c k
    interval_cases z : m.card
    · have l := mass_7 z pr high
      refine ⟨l.1,l.2,?_⟩
      decide +kernel
    · have l := mass_8 z pr high
      refine ⟨l.1,l.2,?_⟩
      decide +kernel
    · have l := mass_9 z pr high
      refine ⟨l.1,l.2,?_⟩
      decide +kernel
    · have l := mass_10 z pr high
      refine ⟨l.1,l.2,?_⟩
      decide +kernel
    · have l := mass_11 z pr high
      refine ⟨l.1,l.2,?_⟩
      decide +kernel
  obtain ⟨wT,cz,c₀,ee,u,bb⟩ := lower
  have ch : c*H < p := by
    by_contra! h
    have d := Nat.sub_add_cancel pp
    linarith only [Nat.mul_le_mul_right H cz,Nat.mul_le_mul_right Y h,near,neg,
      congrArg (fun z : ℕ => z*Y) d]
  have huge : 28000000 ≤ p := (Nat.mul_le_mul c₀ ht).trans ch.le
  obtain ⟨b,sub,_,data⟩ := data
  let K := 3*k*T*(∏ i ∈ b, i)^2
  obtain ⟨t,kt,p₀,g₀,n₀,_⟩ := data
  have kp : 0 < K := Nat.mul_pos (Nat.mul_pos (by unfold k;omega) (tau_pos m e))
    (pow_pos (prod_pos fun i h => (pr i (sub h)).1.pos) _)
  have up (d : ℕ) : K^d ≤ 2^(444*d) := (Nat.pow_le_pow_left (kt.trans bb) d).trans_eq
    (pow_mul _ _ _).symm
  have n : N ≤ 2^(1776*E) := calc
    _ ≤ K*N := Nat.le_mul_of_pos_left _ kp
    _ ≤ K*N*p := Nat.le_mul_of_pos_right _ pp
    _ ≤ K*N*p*g := Nat.le_mul_of_pos_right _ (pp.trans_le pg)
    _ ≤ K^(4*E) := n₀
    _ ≤ _ := (up (4*E)).trans_eq (by rw [← mul_assoc,show 444*4=1776 by decide])
  refine ⟨wT,cz,ch,huge,p₀.trans (up E),g₀.trans ?_,n,?_⟩
  · exact (up (2*E)).trans_eq (by rw [← mul_assoc,show 444*2=888 by decide])
  · have z : Z=T*N := prod_mul_distrib
    rw [z] at yb
    have step := Nat.pow_le_pow_left (yb.trans (Nat.mul_le_mul (t.trans u) n)) 2
    rw [← pow_add,← pow_mul] at step
    have bound : 2^24 ≤ p := by omega
    apply step.trans_lt
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left bound p)
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)

/- The carry argument from two_carries only needs Y² below the
   exceptional power. We first keep the prefix size unrestricted. -/
set_option maxHeartbeats 2300000 in
lemma single_tail {s m : Finset ℕ} {e : ℕ → ℕ} {p : ℕ}
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (ps : p ∈ s) (hm : p ≤ e p+1) (sub : m ⊆ s.erase p)
    (late : ∀ i ∈ (s.erase p) \ m, p^(e p+1) ≤ i)
    (one : ((s.erase p) \ m).card=1) :
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let X := ∏ i ∈ m, moment i (e i+1)
  let Y := ∏ i ∈ m, geom i (e i+1)
  let Z := ∏ i ∈ m, scale i (e i)
  let H := ∏ i ∈ (s.erase p) \ m, (e i+1)
  (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
    2*(∏ i ∈ s, scale i (e i)) →
  p*((e p+1)*(p-1)-1)*(X*H)+p*(p-1)*Y=2*((e p+1)*(p-1)^2)*(Z*H) →
  Y^2 < p^p →
  H=2 ∧ ∃ q D : ℕ, Nat.Prime q ∧ p^(e p+1) ≤ q ∧ 0 < D ∧
    (p-1)^2*D+2*X=(p-1)*Y ∧ D*q=X*moment p (e p+1)+Y*geom p (e p+1) := by
  intro moment geom scale X Y Z H eq sat gap
  have closed : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      (p-1)^2*moment p (e+1) = p*((e+1)*(p-1)-1)*p^e + 1 ∧
      (p-1)^2*geom p (e+1) + (p-1) = p*(p-1)*p^e := local_facts.2.2.2.1
  have ratio_real : ∀ {p : ℕ} (_hp : 2 ≤ p) (e : ℕ),
      e * geom p (e+1) < moment p (e+1) := exact_cut.2.1
  have shorten_moment (q l : ℕ) :
      q*moment q l < moment q (l+1) ∧ q*geom q l < geom q (l+1) := by
    constructor
    · unfold moment
      rw [sum_range_succ',mul_sum]
      refine lt_of_le_of_lt (sum_le_sum ?_) (Nat.lt_add_of_pos_right (by simp))
      intro j _
      rw [pow_succ',← mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    · unfold geom
      rw [sum_range_succ',mul_sum]
      simp only [pow_succ',pow_zero]
      omega

  have strip_digit {q l D A B : ℕ} (hq : 0 < q) (ha : 0 < A)
      (ht : D*q^(l+1) = A*moment q (l+1) + B*geom q (l+1)) :
      ∃ a : ℕ, a < D ∧ D*q=(l+1)*A+B+a ∧ a*q^l=A*moment q l+B*geom q l := by
    have large := ht
    have m : moment q (l+1) = moment q l + q^l*(l+1) := sum_range_succ _ _
    have g : geom q (l+1) = geom q l + q^l := sum_range_succ _ _
    rw [m,g,pow_succ'] at ht
    have le : (l+1)*A+B ≤ D*q := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < q^l)
      linarith only [ht,Nat.zero_le (A*moment q l),Nat.zero_le (B*geom q l)]
    obtain ⟨a,r⟩ := Nat.exists_eq_add_of_le le
    have t : a*q^l=A*moment q l+B*geom q l := by
      linarith only [ht,congrArg (fun z : ℕ => z*q^l) r]
    refine ⟨a,?_,r,t⟩
    apply Nat.lt_of_mul_lt_mul_right (a:=q^(l+1))
    rw [large,pow_succ,← mul_assoc a,t]
    obtain ⟨u,v⟩ := shorten_moment q l
    linarith only [Nat.mul_lt_mul_of_pos_left u ha,Nat.mul_le_mul_left B v.le]

  have tail_remainder {q f A B W : ℕ} (hq : 0 < q)
      (eq : A*moment q (f+1) + B*geom q (f+1) = 2*W*scale q f) :
      ∃ D : ℕ, D+((f+1)*A+B)=2*W*(f+1) ∧ D*q^f=A*moment q f+B*geom q f := by
    have m : moment q (f+1) = moment q f + q^f*(f+1) := sum_range_succ _ _
    have g : geom q (f+1) = geom q f + q^f := sum_range_succ _ _
    rw [m,g] at eq
    dsimp only [scale] at eq
    have le : (f+1)*A+B ≤ 2*W*(f+1) := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < q^f)
      linarith only [eq,Nat.zero_le (A*moment q f),Nat.zero_le (B*geom q f)]
    obtain ⟨D,h⟩ := Nat.exists_eq_add_of_le le
    refine ⟨D,by omega,?_⟩
    linarith only [eq,congrArg (fun z : ℕ => z*q^f) h]

  have residual_equation {p m f X Y Z D A B W : ℕ}
      (hh : D+((f+1)*A+B)=2*W*(f+1))
      (ha : (p-1)^2*A=((m+1)*(p-1)-1)*X*p^(m+1)+X)
      (hb : (p-1)^2*B+(p-1)*Y=(p-1)*Y*p^(m+1))
      (hw : W=Z*scale p m)
      (sat : p*((m+1)*(p-1)-1)*(X*(f+1)) + p*(p-1)*Y =
        2*((m+1)*(p-1)^2)*(Z*(f+1))) :
      (p-1)^2*D+(f+1)*X=(p-1)*Y := by
    rw [pow_succ' p m] at ha hb
    rw [hw] at hh
    dsimp only [scale] at hh
    linarith only [congrArg (fun z : ℕ => (p-1)^2*z) hh,
      congrArg (fun z : ℕ => (f+1)*z) ha,hb,congrArg (fun z : ℕ => p^m*z) sat]

  have terminal_prime {p q m f X Y Z : ℕ} (hp : 2 ≤ p) (hq : 0 < q)
      (hx : 0 < X) (hf : 0 < f)
      (eq : (X*moment p (m+1))*moment q (f+1) + (Y*geom p (m+1))*geom q (f+1) =
        2*(Z*scale p m)*scale q f)
      (sat : p*((m+1)*(p-1)-1)*(X*(f+1)) + p*(p-1)*Y =
        2*((m+1)*(p-1)^2)*(Z*(f+1))) :
      (f=1 ∧ ∃ D : ℕ, 0 < D ∧ (p-1)^2*D+2*X=(p-1)*Y ∧
        D*q=X*moment p (m+1)+Y*geom p (m+1)) ∨ p^(m+1) ≤ Y^2 := by
    let A := X*moment p (m+1)
    let B := Y*geom p (m+1)
    have ap : 0 < A := Nat.mul_pos hx (lt_of_le_of_lt (Nat.zero_le _) (ratio_real hp m))
    obtain ⟨D,hh,r⟩ := tail_remainder hq eq
    obtain ⟨u,v⟩ := closed hp m
    have ha : (p-1)^2*A=((m+1)*(p-1)-1)*X*p^(m+1)+X := by
      unfold A
      rw [pow_succ' p m]
      linarith only [congrArg (fun z : ℕ => X*z) u]
    have hb : (p-1)^2*B+(p-1)*Y=(p-1)*Y*p^(m+1) := by
      unfold B
      rw [pow_succ' p m]
      linarith only [congrArg (fun z : ℕ => Y*z) v]
    have h := residual_equation hh ha hb rfl sat
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
    cases l with
    | zero =>
      left
      rw [pow_one,show moment q 1=1 by simp [moment],
        show geom q 1=1 by simp [geom],mul_one,mul_one] at r
      have d : 0 < D := by
        by_contra! h
        rw [show D=0 by omega,zero_mul] at r
        unfold A at ap
        omega
      exact ⟨rfl,D,d,h,r⟩
    | succ l =>
      right
      obtain ⟨a,ad,h1,r1⟩ := strip_digit hq ap r
      obtain ⟨b,ba,h2,_⟩ := strip_digit hq ap r1
      exact carry_pressure (by omega : 0 < p-1) ad ba h ha hb h1 h2
  obtain ⟨q,hq⟩ := card_eq_one.mp one
  have qr : q ∈ (s.erase p) \ m := hq.symm ▸ mem_singleton_self q
  have qs : q ∈ s := mem_of_mem_erase (mem_sdiff.mp qr).1
  have f (a : ℕ → ℕ) :
      (∏ i ∈ s, a i)=(∏ i ∈ m, a i)*a p*a q := by
    rw [← mul_prod_erase s a ps,← prod_sdiff sub,hq,prod_singleton]
    ring
  rw [f,f (fun i => geom i (e i+1)),f (fun i => scale i (e i)),← mul_assoc 2] at eq
  have ht : H=e q+1 := by unfold H;rw [hq,prod_singleton]
  rw [ht] at sat
  have xp : 0 < X := prod_pos fun i h => (Nat.zero_le _).trans_lt
    (ratio_real (pr i (mem_of_mem_erase (sub h))).1.two_le (e i))
  have small := gap.trans_le (Nat.pow_le_pow_right (pr p ps).1.pos hm)
  obtain ⟨z,D,dp,d,b⟩ := (terminal_prime (pr p ps).1.two_le (pr q qs).1.pos xp
    (pr q qs).2.2 eq sat).resolve_right (not_le_of_gt small)
  exact ⟨by omega,q,D,(pr q qs).1,late q qr,dp,d,b⟩

/- In the one-prime case the entire test is a single power,
   one exact division and primality. A common factor may be removed
   from the divisor search as well. -/
set_option maxHeartbeats 1700000 in
lemma single_quotient {p h f A B C U V v q D c : ℕ} (hp : 3 ≤ p)
    (hf : h=f+1) (cy : c*C ≤ A) (yp : 0 < C) (le : A ≤ B+C)
    (u : (p-1)*U=2*B) (y : C=U+v*(p-1)*V) (sy : C^2 < p^h)
    (pr : Nat.Prime q) (large : p^h ≤ q) (dp : 0 < D)
    (de : (p-1)^2*D+2*B=(p-1)*C)
    (e : D*q=B*(∑ i ∈ range (f+1),p^i*(i+1))+C*(∑ i ∈ range (f+1),p^i)) :
  let J := (p-1)^2*(v*V)
  let W := (h*(p-1)+1)*B+J
  let Q := (W*p^h-B)/J-1
  Nat.gcd B C ∣ U ∧ 0 < J ∧ J*(Q+1)+B=W*p^h ∧ Nat.Prime Q ∧
  (c-1)*h*p^h ≤ Q := by
  intro J W Q
  have lp : 0 < p-1 := by omega
  have eq : D=v*V := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (p-1)^2 by positivity)
    linarith only [de,u,congrArg (fun z : ℕ => (p-1)*z) y]
  have jd : J=(p-1)^2*D := by unfold J;rw [eq]
  have jp : 0 < J := by rw [jd];positivity
  have div : Nat.gcd B C ∣ U := by
    have low : C < q := (Nat.le_self_pow (by decide : 2 ≠ 0) C).trans_lt (sy.trans_le large)
    have nd : ¬ q ∣ Nat.gcd B C := Nat.not_dvd_of_pos_of_lt
      (Nat.gcd_pos_of_pos_right _ yp) ((Nat.gcd_le_right _ yp).trans_lt low)
    have c0 := (pr.coprime_iff_not_dvd.mpr nd).symm
    have cd : Nat.gcd B C ∣ D := by
      apply c0.dvd_of_dvd_mul_right
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
    have t : Nat.gcd B C ∣ U+(p-1)*D := by
      rw [eq,show (p-1)*(v*V)=v*(p-1)*V by ring,← y]
      exact Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right cd (p-1))).mpr t
  obtain ⟨aa,bb⟩ := local_facts.2.2.2.1 (p:=p) (by omega) f
  have edge : J*(q+1)+B=W*p^h := by
    unfold W
    rw [jd,hf,pow_succ' p f]
    have shift := Nat.sub_add_cancel (show 1 ≤ (f+1)*(p-1) from Nat.mul_pos (Nat.succ_pos f) lp)
    linarith only [congrArg (fun z : ℕ => (p-1)^2*z) e,congrArg (fun z : ℕ => B*z) aa,
      congrArg (fun z : ℕ => C*z) bb,de,congrArg (fun z : ℕ => p*p^f*z) de,
      congrArg (fun z : ℕ => p*p^f*B*z) shift]
  have found : Q=q := by
    unfold Q
    rw [← edge,Nat.add_sub_cancel, Nat.mul_div_cancel_left _ jp,Nat.add_sub_cancel]
  rw [found]
  refine ⟨div,jp,edge,pr,?_⟩
  have rise : (c-1)*C ≤ B := by rw [Nat.sub_mul,one_mul];omega
  have bound : (p-1)*D ≤ C := by
    apply Nat.le_of_mul_le_mul_left _ lp
    linarith only [de,Nat.zero_le B]
  have paid := (Nat.mul_le_mul_left (c-1) bound).trans rise
  have one : 1 ≤ p^h := Nat.one_le_pow _ _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ jp
  unfold W at edge
  linarith only [edge,congrArg (fun z : ℕ => z*((c-1)*h*p^h)) jd,
    Nat.mul_le_mul_right (h*(p-1)*p^h) paid,
    Nat.mul_le_mul_left (B+J) one]

/- The last quotient uses the one-prime argument of PRs 405142 and 407751. -/
lemma sum_bounds {q b c f : ℕ} (hq : 1 < q) (hb : 0 < b) (hf : 0 < f) :
    let l := f*b+c
    let s := ∑ j ∈ range f, q^j*((j+1)*b+c)
    l*q^(f-1) ≤ s ∧ (q-1)*s < l*q^f := by
  dsimp only
  constructor
  · have h := Finset.single_le_sum (f:=fun j => q^j*((j+1)*b+c))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show f-1 < f by omega))
    rw [Nat.sub_add_cancel hf, mul_comm (q^(f-1))] at h
    exact h
  · have lim : (∑ j ∈ range f, q^j*((j+1)*b+c)) ≤
        (∑ j ∈ range f, q^j)*(f*b+c) := by
      rw [sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Finset.mem_range.mp hj)) _)
    have geom : (q-1)*(∑ j ∈ range f, q^j) + 1 = q^f := by
      clear lim hf
      induction f with
      | zero => simp
      | succ f ih =>
        rw [sum_range_succ,pow_succ]
        have e := congrArg (fun z : ℕ => z*q^f)
          (Nat.sub_add_cancel (show 1 ≤ q by omega))
        linarith only [ih,e]
    have eq := congrArg (fun z : ℕ => z*(f*b+c)) geom
    have pos : 0 < f*b+c := by positivity
    linarith only [Nat.mul_le_mul_left (q-1) lim,eq,pos]

lemma force_last {q f a b c : ℕ} (hq : 1 < q) (hb : 0 < b) (hf : 0 < f)
    (e : a*(q^f*(f+1)) =
      b*(∑ j ∈ range (f+1),q^j*(j+1)) + c*(∑ j ∈ range (f+1),q^j)) :
    let h := (f+1)*a-((f+1)*b+c)
    0 < h ∧ q = (f*b+c-1)/h+1 := by
  let h := (f+1)*a-((f+1)*b+c)
  let r := ∑ j ∈ range f, q^j*((j+1)*b+c)
  have he : h*q^f = r := by
    have shift : (f+1)*a*q^f = ((f+1)*b+c)*q^f + r := by
      have er : r = (∑ j ∈ range f,q^j*(j+1))*b + (∑ j ∈ range f,q^j)*c := by
        unfold r
        rw [sum_mul,sum_mul,← sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [sum_range_succ,sum_range_succ] at e
      linarith only [e,er]
    unfold h
    rw [Nat.sub_mul,shift,Nat.add_sub_cancel_left]
  have low : (f*b+c)*q^(f-1) ≤ r := (sum_bounds hq hb hf).1
  have high : (q-1)*r < (f*b+c)*q^f := (sum_bounds hq hb hf).2
  rw [← he] at low high
  have qpos : 0 < q := by omega
  have lh : (q-1)*h < f*b+c := by
    apply (Nat.mul_lt_mul_right (show 0 < q^f by positivity)).mp
    rwa [mul_assoc]
  have rh : f*b+c ≤ q*h := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q^(f-1) by positivity)
    rw [mul_comm q h, mul_assoc, ← pow_succ', Nat.sub_add_cancel hf]
    exact low
  have pos : 0 < f*b+c := by positivity
  have hp : 0 < h := by by_contra! h0; rw [show h = 0 by omega,mul_zero] at rh; omega
  have upper := (Nat.div_lt_iff_lt_mul hp).mpr (show f*b+c-1 < q*h by omega)
  have lower := (Nat.le_div_iff_mul_le hp).mpr (show (q-1)*h ≤ f*b+c-1 by omega)
  exact ⟨hp,show q = (f*b+c-1)/h+1 by omega⟩

set_option maxHeartbeats 1400000 in
lemma omit_largest {s m : Finset ℕ} {e : ℕ → ℕ} {p v : ℕ}
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (ps : p ∈ s) (hv : e p+1=p*v) (sub : m ⊆ s.erase p) :
  let M (i f : ℕ) := ∑ j ∈ range (f+1), i^j*(j+1)
  let G (i f : ℕ) := ∑ j ∈ range (f+1), i^j
  let Z (i f : ℕ) := (f+1)*i^f
  let r := (s.erase p) \ m
  let H := ∏ i ∈ r, (e i+1)
  let A := 2*(∏ i ∈ m, Z i (e i))
  let B := ∏ i ∈ m, M i (e i)
  let C := ∏ i ∈ m, G i (e i)
  2 ≤ H →
  (∏ i ∈ s, M i (e i)) + (∏ i ∈ s, G i (e i)) = 2*(∏ i ∈ s, Z i (e i)) →
  ∃ l : Finset ℕ,
  let h := p*v
  let A₁ := A*Z p (h-1)*(∏ i ∈ l, Z i (e i))
  let B₁ := B*M p (h-1)*(∏ i ∈ l, M i (e i))
  let C₁ := C*G p (h-1)*(∏ i ∈ l, G i (e i))
  let F := ∏ i ∈ l, (e i+1)
  let f := H/F-1
  let D := (f+1)*A₁-((f+1)*B₁+C₁)
  let q := (f*B₁+C₁-1)/D+1
  l ⊆ r ∧ l.card+1=r.card ∧ q ∈ r ∧ f=e q ∧ (f+1)*F=H ∧
  0 < D ∧ (∀ i ∈ l, i < q) ∧ B₁*M q f+C₁*G q f=A₁*Z q f := by
  intro M G Z r H A B C two eq
  have ne : r.Nonempty := by
    rcases r.eq_empty_or_nonempty with u|u
    · simp [H,u] at two
    exact u
  let z := r.max' ne
  have zr : z ∈ r := max'_mem r ne
  have zs : z ∈ s := mem_of_mem_erase (mem_sdiff.mp zr).1
  have rs : r ⊆ s := fun i h => mem_of_mem_erase (mem_sdiff.mp h).1
  refine ⟨r.erase z,?_⟩
  intro h A₁ B₁ C₁ F f D q
  have height : h-1=e p := by unfold h;omega
  have prod (a : ℕ → ℕ) :
      (∏ i ∈ s, a i)=(∏ i ∈ m, a i)*a p*(∏ i ∈ r.erase z, a i)*a z := by
    rw [← mul_prod_erase s a ps,← prod_sdiff sub,← prod_erase_mul r a zr]
    ring
  have total : H=(e z+1)*F := (mul_prod_erase r (fun i => e i+1) zr).symm
  have fp : 0 < F := tau_pos _ e
  have fe : f=e z := by
    unfold f
    rw [total,Nat.mul_div_cancel _ fp,Nat.add_sub_cancel]
  have mm : 0 < B₁ := by
    have pos (i : ℕ) (u : i ∈ s) : 0 < M i (e i) :=
      (Nat.zero_le _).trans_lt (local_facts.2.2.1 (pr i u).1.two_le (pr i u).2.2).1
    unfold B₁
    rw [height]
    exact Nat.mul_pos (Nat.mul_pos (prod_pos fun i u => pos i (mem_of_mem_erase (sub u))) (pos p ps))
      (prod_pos fun i u => pos i (rs (mem_of_mem_erase u)))
  have final : B₁*M z f+C₁*G z f=A₁*Z z f := by
    rw [prod,prod (fun i => G i (e i)),prod (fun i => Z i (e i))] at eq
    unfold B₁ C₁ A₁ B C A
    rw [height,fe]
    exact eq.trans (by ring)
  have fz : 0 < f := fe.symm ▸ (pr z zs).2.2
  have qa := force_last (q:=z) (f:=f) (a:=A₁) (b:=B₁) (c:=C₁)
    (pr z zs).1.one_lt mm fz (by rw [mul_comm (z^f)];exact final.symm)
  have qq : z=q := qa.2
  rw [← qq]
  refine ⟨erase_subset _ _,?_,zr,fe,by rw [fe,total],qa.1,?_,final⟩
  · rw [card_erase_of_mem zr]
    exact Nat.sub_add_cancel (card_pos.mpr ne)
  · intro i hi
    exact lt_of_le_of_ne (le_max' r i (mem_of_mem_erase hi)) (mem_erase.mp hi).1

def H1 : Prop :=
  ∀ e : ℕ → ℕ,
  let M (p d : ℕ) := ∑ j ∈ range (d+1),p^j*(j+1)
  let G (p d : ℕ) := ∑ j ∈ range (d+1),p^j
  let Z (p d : ℕ) := (d+1)*p^d
  let t := ({5,7,11,13,17,19} : Finset ℕ)
  let a := 2*(∏ i ∈ t,Z i (e i))
  let b := ∏ i ∈ t,M i (e i)
  let c := ∏ i ∈ t,G i (e i)
  let j (p : ℕ) := p*b/((p-1)*(p*b-(p-1)*a))-1
  let fit (p : ℕ) := 0 < j p ∧ b*M p (j p) < a*Z p (j p) ∧
    39999999999*(a*Z p (j p)) ≤ 40000000000*(b*M p (j p))
  let Q := if fit 23 then 23 else if fit 29 then 29 else if fit 31 then 31 else 37
  let l := j Q
  let A := a*Z Q l
  let B := b*M Q l
  let C := c*G Q l
  let m := insert Q t
  let x (i : ℕ) := if i=Q then l else e i
  (∀ i ∈ t, 0 < e i ∧ e i ≤ 16384) →
  (fit Q ∧ l ≤ 16384 ∧ B < A ∧ A*2 < B*2+C ∧ 53002735183*C ≤ A) →
  (54000162897 ≤ (∏ i ∈ m, (x i+1)) ∧ (∏ i ∈ m, (x i+1)) ≤ 2^72 ∧
    (∏ i ∈ m, i^x i) ≤ 2^65536) →
  ∀ U : ℕ,
  let p := 2*B/U+1
  let V := 2*(A-B)-U
  let v := (C-U)/((p-1)*V)
  let h := p*v
  let J := (p-1)^2*(v*V)
  let W := (h*(p-1)+1)*B+J
  let q := (W*p^h-B)/J-1
  (0 < U ∧ U ∣ 2*B ∧ Nat.gcd B C ∣ U) →
  (Nat.Prime p ∧ 2*53002735183 < p ∧ p ≤ 2^16384 ∧ 2*h ≤ 2^32768) →
  (0 < V ∧ 0 < v ∧ p*U+V=2*A ∧ C=U+v*(p-1)*V ∧ C-2*(A-B)=(v*(p-1)-1)*V) →
  (p ∉ m ∧ ∀ i ∈ m, x i+1 < p ∧ i^x i < p^(h-1)) →
  (0 < J ∧ J*(q+1)+B=W*p^h ∧ (53002735183-1)*h*p^h ≤ q) → ¬Nat.Prime q

def H2 : Prop :=
  ∀ (m : Finset ℕ) (e : ℕ → ℕ),
  let M (i f : ℕ) := ∑ j ∈ range (f+1), i^j*(j+1)
  let G (i f : ℕ) := ∑ j ∈ range (f+1), i^j
  let Z (i f : ℕ) := (f+1)*i^f
  let A := 2*(∏ i ∈ m, Z i (e i))
  let B := ∏ i ∈ m, M i (e i)
  let C := ∏ i ∈ m, G i (e i)
  let k := m.card
  let T := ∏ i ∈ m, (e i+1)
  let N := ∏ i ∈ m, i^e i
  let E := 2^k*3^(k-7)
  let w := if k=7 then 54000162897 else if k=8 then 380661521 else
    if k=9 then 62822772 else if k=10 then 27691006 else 16465875
  let c := if k=7 then 53002735183 else if k=8 then 360746581 else
    if k=9 then 57615575 else if k=10 then 24709406 else 14334565
  (8 ≤ k ∧ k ≤ 11) →
  (∀ i ∈ m, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) →
  (w ≤ T ∧ T ≤ 2^444 ∧ N ≤ 2^(1776*E)) →
  (B < A ∧ A*2 < B*2+C ∧ c*C ≤ A) →
  ∀ U : ℕ,
  let p := 2*B/U+1
  let V := 2*(A-B)-U
  let v := (C-U)/((p-1)*V)
  let h := p*v
  let J := (p-1)^2*(v*V)
  let W := (h*(p-1)+1)*B+J
  let q := (W*p^h-B)/J-1
  (0 < U ∧ U ∣ 2*B ∧ Nat.gcd B C ∣ U) →
  (Nat.Prime p ∧ 2*c < p ∧ p ≤ 2^(444*E) ∧ 2*h ≤ 2^(888*E)) →
  (0 < V ∧ 0 < v ∧ p*U+V=2*A ∧ C=U+v*(p-1)*V ∧ C-2*(A-B)=(v*(p-1)-1)*V) →
  (p ∉ m ∧ ∀ i ∈ m, e i+1 < p ∧ i^e i < p^(h-1)) →
  (0 < J ∧ J*(q+1)+B=W*p^h ∧ (c-1)*h*p^h ≤ q) → ¬Nat.Prime q

def H3 : Prop :=
  ∀ (m : Finset ℕ) (e : ℕ → ℕ),
  let M (i f : ℕ) := ∑ j ∈ range (f+1), i^j*(j+1)
  let G (i f : ℕ) := ∑ j ∈ range (f+1), i^j
  let Z (i f : ℕ) := (f+1)*i^f
  let A := 2*(∏ i ∈ m, Z i (e i))
  let B := ∏ i ∈ m, M i (e i)
  let C := ∏ i ∈ m, G i (e i)
  let k := m.card
  let T := ∏ i ∈ m, (e i+1)
  let N := ∏ i ∈ m, i^e i
  let E := 2^k*3^(k-7)
  let w := if k=7 then 54000162897 else if k=8 then 380661521 else
    if k=9 then 62822772 else if k=10 then 27691006 else 16465875
  let c := if k=7 then 53002735183 else if k=8 then 360746581 else
    if k=9 then 57615575 else if k=10 then 24709406 else 14334565
  (7 ≤ k ∧ k ≤ 11) →
  (∀ i ∈ m, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) →
  (w ≤ T ∧ T ≤ 2^444 ∧ N ≤ 2^(1776*E)) →
  (B < A ∧ c*C ≤ A ∧ 2*(∏ i ∈ m, (i-1)) < (∏ i ∈ m,i)) →
  ∀ (H U : ℕ) (l : Finset ℕ),
  let p := H*B/U+1
  let V := H*(A-B)-U
  let v := (C-U)/((p-1)*V)
  let h := p*v
  let A₁ := A*Z p (h-1)*(∏ i ∈ l, Z i (e i))
  let B₁ := B*M p (h-1)*(∏ i ∈ l, M i (e i))
  let C₁ := C*G p (h-1)*(∏ i ∈ l, G i (e i))
  let F := ∏ i ∈ l, (e i+1)
  let f := H/F-1
  let D := (f+1)*A₁-((f+1)*B₁+C₁)
  let q := (f*B₁+C₁-1)/D+1
  let J := 3*(k+1+(l.card+1))*T*(h*H)*N*p^(h-1)
  (1 ≤ l.card ∧ 2^(l.card+1) ≤ H ∧ c*H < p) →
  (A*H < B*H+C ∧ 0 < U ∧ U ∣ H*B ∧ U < H*(A-B)) →
  (0 < V ∧ 0 < v ∧ p*U+V=H*A ∧ C=U+v*(p-1)*V ∧ C-H*(A-B)=(v*(p-1)-1)*V) →
  (Nat.Prime p ∧ p ∉ m ∧ p ≤ 2^(444*E) ∧ h*H ≤ 2^(888*E)) →
  (∀ i ∈ m, e i+1 < p ∧ i^e i < p^(h-1)) →
  (∀ i ∈ l, Nat.Prime i ∧ p^h ≤ i ∧ i < q ∧ 0 < e i ∧ e i+1 < p) →
  (0 < f ∧ f+1 < p ∧ (f+1)*F=H ∧ 0 < D ∧ Nat.Prime q ∧ p^h ≤ q) →
  ((∏ i ∈ l, i^e i)*q^f ≤ J^(6^(l.card+1))) →
  B₁*M q f+C₁*G q f ≠ A₁*Z q f

def H4 : Prop :=
  ∀ (m : Finset ℕ) (e : ℕ → ℕ),
  let M (i f : ℕ) := ∑ j ∈ range (f+1), i^j*(j+1)
  let G (i f : ℕ) := ∑ j ∈ range (f+1), i^j
  let Z (i f : ℕ) := (f+1)*i^f
  let A := 2*(∏ i ∈ m, Z i (e i))
  let B := ∏ i ∈ m, M i (e i)
  let C := ∏ i ∈ m, G i (e i)
  let k := m.card
  let T := ∏ i ∈ m, (e i+1)
  let N := ∏ i ∈ m, i^e i
  let E := 2^k*3^(k-7)
  let a := (k+15)*(4*E)*2
  let b₀ := 2*(Nat.log 3 (3*a)+1)*a
  let L := (1658880*(k-6)-1)/42265
  let B₀ := 3*k*b₀^k*L^14
  12 ≤ k →
  (∀ i ∈ m, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) →
  (T ≤ b₀^k ∧ N ≤ B₀^(4*E)) →
  (B < A ∧ 2*(∏ i ∈ m, (i-1)) < (∏ i ∈ m,i)) →
  ∀ (H U : ℕ) (l : Finset ℕ),
  let p := H*B/U+1
  let V := H*(A-B)-U
  let v := (C-U)/((p-1)*V)
  let h := p*v
  let A₁ := A*Z p (h-1)*(∏ i ∈ l, Z i (e i))
  let B₁ := B*M p (h-1)*(∏ i ∈ l, M i (e i))
  let C₁ := C*G p (h-1)*(∏ i ∈ l, G i (e i))
  let F := ∏ i ∈ l, (e i+1)
  let f := H/F-1
  let D := (f+1)*A₁-((f+1)*B₁+C₁)
  let q := (f*B₁+C₁-1)/D+1
  let J := 3*(k+1+(l.card+1))*T*(h*H)*N*p^(h-1)
  (2^(l.card+1) ≤ H ∧ H < p) →
  (A*H < B*H+C ∧ 0 < U ∧ U ∣ H*B ∧ U < H*(A-B)) →
  (0 < V ∧ 0 < v ∧ p*U+V=H*A ∧ C=U+v*(p-1)*V ∧ C-H*(A-B)=(v*(p-1)-1)*V) →
  (Nat.Prime p ∧ p ∉ m ∧ p ≤ B₀^E ∧ h*H ≤ B₀^(2*E)) →
  (∀ i ∈ m, e i+1 < p ∧ i^e i < p^(h-1)) →
  (∀ i ∈ l, Nat.Prime i ∧ p^h ≤ i ∧ i < q ∧ 0 < e i ∧ e i+1 < p) →
  (0 < f ∧ f+1 < p ∧ (f+1)*F=H ∧ 0 < D ∧ Nat.Prime q ∧ p^h ≤ q) →
  ((∏ i ∈ l, i^e i)*q^f ≤ J^(6^(l.card+1))) →
  B₁*M q f+C₁*G q f ≠ A₁*Z q f

set_option maxHeartbeats 1300000 in
lemma apply_single {A B C c P G₀ p v U V : ℕ} {m : Finset ℕ} {e : ℕ → ℕ}
    (valid :
      ∀ U : ℕ,
      let p := 2*B/U+1
      let V := 2*(A-B)-U
      let v := (C-U)/((p-1)*V)
      let h := p*v
      let J := (p-1)^2*(v*V)
      let W := (h*(p-1)+1)*B+J
      let q := (W*p^h-B)/J-1
      (0 < U ∧ U ∣ 2*B ∧ Nat.gcd B C ∣ U) →
      (Nat.Prime p ∧ 2*c < p ∧ p ≤ P ∧ 2*h ≤ G₀) →
      (0 < V ∧ 0 < v ∧ p*U+V=2*A ∧ C=U+v*(p-1)*V ∧ C-2*(A-B)=(v*(p-1)-1)*V) →
      (p ∉ m ∧ ∀ i ∈ m, e i+1 < p ∧ i^e i < p^(h-1)) →
      (0 < J ∧ J*(q+1)+B=W*p^h ∧ (c-1)*h*p^h ≤ q) → ¬Nat.Prime q)
    (up : 0 < U) (vp : 0 < V) (pos : 0 < v)
    (du : (p-1)*U=2*B) (uv : p*U+V=2*A) (cy : C=U+v*(p-1)*V)
    (ab : 2*(A-B)=U+V) (cv : C-2*(A-B)=(v*(p-1)-1)*V) (vv : v=(C-U)/((p-1)*V))
    (prime : Nat.Prime p) (bound : 2*c < p ∧ p ≤ P ∧ 2*(p*v) ≤ G₀)
    (pn : p ∉ m) (small : ∀ i ∈ m, e i+1 < p ∧ i^e i < p^(p*v-1)) :
  let h := p*v
  let J := (p-1)^2*(v*V)
  let W := (h*(p-1)+1)*B+J
  let q := (W*p^h-B)/J-1
  Nat.gcd B C ∣ U ∧ 0 < J ∧ J*(q+1)+B=W*p^h ∧ Nat.Prime q ∧
  (c-1)*h*p^h ≤ q → False := by
  intro h J W q fact
  have pick : 2*B/U+1=p := by
    rw [← du,Nat.mul_div_cancel _ up,Nat.sub_add_cancel prime.pos]
  have z : 2*(A-B)-U=V := by rw [ab,Nat.add_sub_cancel_left]
  specialize valid U
  dsimp only at valid
  rw [pick,z,← vv] at valid
  exact valid ⟨up,⟨p-1,du.symm.trans (mul_comm _ _)⟩,fact.1⟩ ⟨prime,bound⟩
    ⟨vp,pos,uv,cy,cv⟩ ⟨pn,small⟩ ⟨fact.2.1,fact.2.2.1,fact.2.2.2.2⟩ fact.2.2.2.1

set_option maxHeartbeats 2700000 in
set_option maxRecDepth 3600 in
lemma first_tests (one : H1) (more : H2) {m : Finset ℕ} {e : ℕ → ℕ} {p g : ℕ}
    (pr : ∀ i ∈ m, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (lo : 7 ≤ m.card) (hi : m.card ≤ 11)
    (shape : m.card=7 → ∃ q ∈ ({23,29,31,37} : Finset ℕ), m={5,7,11,13,17,19,q})
    (pp : 0 < p) (pg : p ≤ g) :
  let M (i f : ℕ) := ∑ j ∈ range (f+1), i^j*(j+1)
  let G (i f : ℕ) := ∑ j ∈ range (f+1), i^j
  let Z (i f : ℕ) := (f+1)*i^f
  let A := 2*(∏ i ∈ m, Z i (e i))
  let B := ∏ i ∈ m, M i (e i)
  let C := ∏ i ∈ m, G i (e i)
  let k := m.card
  let T := ∏ i ∈ m, (e i+1)
  let N := ∏ i ∈ m, i^e i
  let E := 2^k*3^(k-7)
  let a := (k+15)*(4*E)*2
  let b₀ := 2*(Nat.log 3 (3*a)+1)*a
  let L := (1658880*(k-6)-1)/42265
  let B₀ := 3*k*b₀^k*L^14
  let w := if k=7 then 54000162897 else if k=8 then 380661521 else
    if k=9 then 62822772 else if k=10 then 27691006 else 16465875
  let c := if k=7 then 53002735183 else if k=8 then 360746581 else
    if k=9 then 57615575 else if k=10 then 24709406 else 14334565
  (∃ b ⊆ m, b.card=7 ∧
  let K := 3*k*T*(∏ i ∈ b, i)^2
  T ≤ b₀^k ∧ K ≤ B₀ ∧ p ≤ K^E ∧ g ≤ K^(2*E) ∧ K*N*p*g ≤ K^(4*E) ∧
  (k=7 → ∀ i ∈ m, i^e i ≤ K^(4*2^(m.filter (fun j => j^e j < i^e i)).card))) →
  w ≤ T → c*C ≤ A → p ≤ 2^(444*E) → g ≤ 2^(888*E) → N ≤ 2^(1776*E) →
  B < A → A*2 < B*2+C →
  ∃ P G₀ : ℕ, p ≤ P ∧ g ≤ G₀ ∧
  ∀ U : ℕ,
  let p := 2*B/U+1
  let V := 2*(A-B)-U
  let v := (C-U)/((p-1)*V)
  let h := p*v
  let J := (p-1)^2*(v*V)
  let W := (h*(p-1)+1)*B+J
  let q := (W*p^h-B)/J-1
  (0 < U ∧ U ∣ 2*B ∧ Nat.gcd B C ∣ U) →
  (Nat.Prime p ∧ 2*c < p ∧ p ≤ P ∧ 2*h ≤ G₀) →
  (0 < V ∧ 0 < v ∧ p*U+V=2*A ∧ C=U+v*(p-1)*V ∧ C-2*(A-B)=(v*(p-1)-1)*V) →
  (p ∉ m ∧ ∀ i ∈ m, e i+1 < p ∧ i^e i < p^(h-1)) →
  (0 < J ∧ J*(q+1)+B=W*p^h ∧ (c-1)*h*p^h ≤ q) → ¬Nat.Prime q := by
  intro M G Z A B C k T N E a b₀ L B₀ w c data tw ac pm gm nm gap close
  by_cases z : m.card=7
  · obtain ⟨q,hq,row⟩ := shape z
    obtain ⟨bT,bp,bg,bn,_,ex⟩ := power_window (e:=e) (fun i h => (pr i h).2.1) z pp pg hq row data
    refine ⟨2^16384,2^32768,bp,bg,?_⟩
    have high : A ≤ B+C := by omega
    obtain ⟨qQ,ql,eqA,eqB,eqC,fit,sh,_,_⟩ := six_values (e:=e) z
      (fun i h => (pr i h).2) hq row ex gap high
    let t := ({5,7,11,13,17,19} : Finset ℕ)
    have sub : t ⊆ m := by rw [row];simp [t]
    have qm : q ∈ m := by rw [row];simp
    have x : (fun i : ℕ => if i=q then e q else e i) = e := by
      funext i
      split
      · exact congrArg e (by omega)
      · rfl
    have ca : 53002735183*C ≤ A := by simpa [c,k,z] using ac
    have tm : 54000162897 ≤ T := by simpa [w,k,z] using tw
    have step := one e (fun i h => ⟨(pr i (sub h)).2.2,ex _ (sub h)⟩)
    have part := step ⟨fit,ql ▸ ex q qm,by rw [← eqA,← eqB];exact gap,
      by rw [← eqA,← eqB,← eqC];exact close,by rw [← eqA,← eqC];exact ca⟩
    rw [← sh,← eqA,← eqB,← eqC,← ql,← qQ] at part
    simp only [show ∀ i : ℕ, (if i=q then e q else e i)=e i from fun i => congrFun x i] at part
    simp only [c,k,z,if_true]
    exact part ⟨tm,bT,bn⟩
  have large : 8 ≤ k := by unfold k;omega
  have t : T ≤ 2^444 := by
    obtain ⟨b,_,_,tb,_,_⟩ := data
    refine tb.trans ?_
    unfold b₀ a E k
    interval_cases v : m.card <;> decide +kernel
  exact ⟨2^(444*E),2^(888*E),pm,gm,more m e ⟨large,hi⟩ pr ⟨tw,t,nm⟩ ⟨gap,close,ac⟩⟩

set_option maxHeartbeats 2700000 in
set_option maxRecDepth 3600 in
lemma no_single (one : H1) (more : H2) {s m : Finset ℕ} {e : ℕ → ℕ} {p v : ℕ}
  (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
  (ps : p ∈ s) (hv : e p+1=p*v) (hm : p ≤ e p+1)
  (lower : ∀ i ∈ s.erase p, e i+1 < p)
  (sub : m ⊆ s.erase p) (hs : 7 ≤ m.card)
  (early : ∀ i ∈ m, i^e i < p^e p)
  (late : ∀ i ∈ (s.erase p) \ m, p^(e p+1) ≤ i)
  (tot : 2*(∏ i ∈ m, (i-1)) < (∏ i ∈ m, i))
  (shape : m.card=7 → ∃ q ∈ ({23,29,31,37} : Finset ℕ), m={5,7,11,13,17,19,q})
  (hi : m.card ≤ 11)
  (last : ((s.erase p) \ m).card=1) :
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let X := ∏ i ∈ m, moment i (e i+1)
  let Y := ∏ i ∈ m, geom i (e i+1)
  let Z := ∏ i ∈ m, scale i (e i)
  let H := ∏ i ∈ (s.erase p) \ m, (e i+1)
  (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
    2*(∏ i ∈ s, scale i (e i)) →
  2 ≤ H → X < 2*Z → 2*Z*H < X*H+Y →
  X*H ≤ (p-1)*Y →
  p*((e p+1)*(p-1)-1)*(X*H)+p*(p-1)*Y=2*((e p+1)*(p-1)^2)*(Z*H) → False := by
  intro moment geom scale X Y Z H eq ht gap near up sat
  have sm (i : ℕ) (h : i ∈ m) := pr i (mem_of_mem_erase (sub h))
  have pp := (pr p ps).1
  have pg := hm.trans (Nat.le_mul_of_pos_right _ (show 0 < H by omega))
  obtain ⟨_,_,_,⟨U,V,u₀,v₀,du,uv,cy,ab,cv,vv⟩,data⟩ :=
    exceptional_prefix pr ps hv hm lower sub hs early late tot eq up sat
  obtain ⟨wT,cz,ch,_,pm,gm,nm,big⟩ := power_gap (e:=e) sm hs hi pp.pos pg ht data near up
  obtain ⟨two,q,D,pq,large,dp,de,dq⟩ := single_tail pr ps hm sub late last eq sat big
  change H=2 at two
  obtain ⟨P,G₀,pb,gb,valid⟩ := first_tests (e:=e) one more sm hs hi shape pp.pos pg data
    wT cz pm gm nm gap (two ▸ near)
  have cp : 0 < Y := prod_pos fun i h => (Nat.zero_le _).trans_lt
    (local_facts.2.2.1 (sm i h).1.two_le (sm i h).2.2).2.1
  have pos : 0 < v := Nat.pos_of_ne_zero (by intro w;rw [w,mul_zero] at hv;omega)
  have pn : p ∉ m := fun h => (mem_erase.mp (sub h)).1 rfl
  have small (i : ℕ) (hi : i ∈ m) : e i+1 < p ∧ i^e i < p^(p*v-1) := by
    rw [← hv,Nat.add_sub_cancel]
    exact ⟨lower i (sub hi),early i hi⟩
  have du' : (p-1)*U=2*X := two ▸ du
  have uv' : p*U+V=2*(2*Z) := by
    change p*U+V=2*H*Z at uv
    rw [two,mul_assoc] at uv
    exact uv
  have ab' : 2*(2*Z-X)=U+V := two ▸ ab
  have cv' : Y-2*(2*Z-X)=(v*(p-1)-1)*V := two ▸ cv
  have gb' : 2*(p*v) ≤ G₀ := by
    rw [mul_comm,← hv,← two]
    exact gb
  have cs : 2*Z ≤ X+Y := by rw [two] at near;omega
  have sy := big.trans_le (Nat.pow_le_pow_right pp.pos hm)
  refine apply_single valid u₀ v₀ pos du' uv' cy ab' cv' vv pp ⟨?_,pb,gb'⟩ pn small ?_
  · rw [mul_comm 2,← two]
    exact ch
  · rw [← hv]
    exact single_quotient (f:=e p) (by have := (pr p ps).2.1;omega) rfl cz cp cs du' cy
      sy pq large dp de dq

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 3600 in
lemma later_tests (short : H3) (long : H4) {m : Finset ℕ} {e : ℕ → ℕ} {p g H t : ℕ}
    (pr : ∀ i ∈ m, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (lo : 7 ≤ m.card) (tot : 2*(∏ i ∈ m, (i-1)) < (∏ i ∈ m, i))
    (casesize : m.card ≤ 11 → 2 ≤ t) (ht : 2 ≤ H) (ts : 1 ≤ t)
    (pp : 0 < p) (pg : p ≤ g) :
  let M (i f : ℕ) := ∑ j ∈ range (f+1), i^j*(j+1)
  let G (i f : ℕ) := ∑ j ∈ range (f+1), i^j
  let Z (i f : ℕ) := (f+1)*i^f
  let A := 2*(∏ i ∈ m, Z i (e i))
  let B := ∏ i ∈ m, M i (e i)
  let C := ∏ i ∈ m, G i (e i)
  let k := m.card
  let T := ∏ i ∈ m, (e i+1)
  let N := ∏ i ∈ m, i^e i
  let E := 2^k*3^(k-7)
  let a := (k+15)*(4*E)*2
  let b₀ := 2*(Nat.log 3 (3*a)+1)*a
  let L := (1658880*(k-6)-1)/42265
  let B₀ := 3*k*b₀^k*L^14
  (∃ b ⊆ m, b.card=7 ∧
  let K := 3*k*T*(∏ i ∈ b, i)^2
  T ≤ b₀^k ∧ K ≤ B₀ ∧ p ≤ K^E ∧ g ≤ K^(2*E) ∧ K*N*p*g ≤ K^(4*E) ∧
  (k=7 → ∀ i ∈ m, i^e i ≤ K^(4*2^(m.filter (fun j => j^e j < i^e i)).card))) →
  B < A → A*H < B*H+C → B*H ≤ (p-1)*C →
  ∃ d c P R : ℕ, d < t ∧ c*H < p ∧ p ≤ P ∧ g ≤ R ∧
  ∀ (H U : ℕ) (l : Finset ℕ),
  let p := H*B/U+1
  let V := H*(A-B)-U
  let v := (C-U)/((p-1)*V)
  let h := p*v
  let A₁ := A*Z p (h-1)*(∏ i ∈ l, Z i (e i))
  let B₁ := B*M p (h-1)*(∏ i ∈ l, M i (e i))
  let C₁ := C*G p (h-1)*(∏ i ∈ l, G i (e i))
  let F := ∏ i ∈ l, (e i+1)
  let f := H/F-1
  let D := (f+1)*A₁-((f+1)*B₁+C₁)
  let q := (f*B₁+C₁-1)/D+1
  let J := 3*(k+1+(l.card+1))*T*(h*H)*N*p^(h-1)
  (d ≤ l.card ∧ 2^(l.card+1) ≤ H ∧ c*H < p) →
  (A*H < B*H+C ∧ 0 < U ∧ U ∣ H*B ∧ U < H*(A-B)) →
  (0 < V ∧ 0 < v ∧ p*U+V=H*A ∧ C=U+v*(p-1)*V ∧ C-H*(A-B)=(v*(p-1)-1)*V) →
  (Nat.Prime p ∧ p ∉ m ∧ p ≤ P ∧ h*H ≤ R) →
  (∀ i ∈ m, e i+1 < p ∧ i^e i < p^(h-1)) →
  (∀ i ∈ l, Nat.Prime i ∧ p^h ≤ i ∧ i < q ∧ 0 < e i ∧ e i+1 < p) →
  (0 < f ∧ f+1 < p ∧ (f+1)*F=H ∧ 0 < D ∧ Nat.Prime q ∧ p^h ≤ q) →
  ((∏ i ∈ l, i^e i)*q^f ≤ J^(6^(l.card+1))) →
  B₁*M q f+C₁*G q f ≠ A₁*Z q f := by
  intro M G Z A B C k T N E a b₀ L B₀ data gap near up
  by_cases hi : m.card ≤ 11
  · obtain ⟨wT,cz,ch,_,pm,gm,nm,_⟩ := power_gap (e:=e) pr lo hi pp pg ht data near up
    have low : 1 < t := casesize hi
    have cap : T ≤ 2^444 := by
      obtain ⟨b,_,_,tb,_,_⟩ := data
      refine tb.trans ?_
      unfold b₀ a E k
      interval_cases j : m.card <;> decide +kernel
    exact ⟨1,_,_,_,low,ch,pm,gm,short m e ⟨lo,hi⟩ pr ⟨wT,cap,nm⟩ ⟨gap,cz,tot⟩⟩
  have large : 12 ≤ k := by unfold k;omega
  have low : H < p := by
    have cb : C ≤ B := prod_le_prod (fun _ _ => Nat.zero_le _) fun i h => by
      have u := local_facts.2.2.1 (pr i h).1.two_le (pr i h).2.2
      exact u.2.2.trans u.1.le
    have pos : 0 < C := prod_pos fun i h => (Nat.zero_le _).trans_lt
      (local_facts.2.2.1 (pr i h).1.two_le (pr i h).2.2).2.1
    have le := Nat.le_of_mul_le_mul_right (show H*C ≤ (p-1)*C from
      (mul_comm H C).le.trans ((Nat.mul_le_mul_right H cb).trans up)) pos
    omega
  obtain ⟨b,sub,_,tb,cap,px,gx,all,_⟩ := data
  let K := 3*k*T*(∏ i ∈ b, i)^2
  have kp : 0 < K := Nat.mul_pos (Nat.mul_pos (by unfold k;omega) (tau_pos m e))
    (pow_pos (prod_pos fun i h => (pr i (sub h)).1.pos) _)
  have nx : N ≤ B₀^(4*E) := calc
    _ ≤ K*N := Nat.le_mul_of_pos_left _ kp
    _ ≤ K*N*p := Nat.le_mul_of_pos_right _ pp
    _ ≤ K*N*p*g := Nat.le_mul_of_pos_right _ (pp.trans_le pg)
    _ ≤ K^(4*E) := all
    _ ≤ _ := Nat.pow_le_pow_left cap _
  refine ⟨0,1,B₀^E,B₀^(2*E),ts,by simpa only [one_mul] using low,
    px.trans (Nat.pow_le_pow_left cap _),gx.trans (Nat.pow_le_pow_left cap _),?_⟩
  intro y u l
  have aux := long m e large pr ⟨tb,nx⟩ ⟨gap,tot⟩ y u l
  intro p' V v h A₁ B₁ C₁ F f D q J limits
  exact aux ⟨limits.2.1,(one_mul y).symm.le.trans_lt limits.2.2⟩

set_option maxHeartbeats 2700000 in
set_option maxRecDepth 3600 in
lemma no_later (short : H3) (long : H4) {s m : Finset ℕ} {e : ℕ → ℕ} {p v : ℕ}
  (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
  (ps : p ∈ s) (hv : e p+1=p*v) (hm : p ≤ e p+1)
  (lower : ∀ i ∈ s.erase p, e i+1 < p)
  (sub : m ⊆ s.erase p) (hs : 7 ≤ m.card)
  (early : ∀ i ∈ m, i^e i < p^e p)
  (late : ∀ i ∈ (s.erase p) \ m, p^(e p+1) ≤ i)
  (tot : 2*(∏ i ∈ m, (i-1)) < (∏ i ∈ m, i))
  (casesize : m.card ≤ 11 → 2 ≤ ((s.erase p) \ m).card) :
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let X := ∏ i ∈ m, moment i (e i+1)
  let Y := ∏ i ∈ m, geom i (e i+1)
  let Z := ∏ i ∈ m, scale i (e i)
  let H := ∏ i ∈ (s.erase p) \ m, (e i+1)
  (∏ i ∈ s, moment i (e i+1)) + (∏ i ∈ s, geom i (e i+1)) =
    2*(∏ i ∈ s, scale i (e i)) →
  2 ≤ H → X < 2*Z → 2*Z*H < X*H+Y →
  X*H ≤ (p-1)*Y →
  p*((e p+1)*(p-1)-1)*(X*H)+p*(p-1)*Y=2*((e p+1)*(p-1)^2)*(Z*H) → False := by
  intro moment geom scale X Y Z H eq ht gap near up sat
  let r := (s.erase p) \ m
  have sm (i : ℕ) (h : i ∈ m) := pr i (mem_of_mem_erase (sub h))
  have pp := (pr p ps).1
  have pg := hm.trans (Nat.le_mul_of_pos_right _ (show 0 < H by omega))
  obtain ⟨_,_,_,⟨U,V,u₀,v₀,du,uv,cy,ab,cv,vv⟩,data⟩ :=
    exceptional_prefix pr ps hv hm lower sub hs early late tot eq up sat
  obtain ⟨size,many,total⟩ := finite_tail pr ps hm lower sub early eq
  have ts : 1 ≤ r.card := by
    rcases r.eq_empty_or_nonempty with z|z
    · change 2 ≤ ∏ i ∈ r, (e i+1) at ht
      simp [z] at ht
    exact card_pos.mpr z
  obtain ⟨d,c,P,R,dc,ch,px,gx,valid⟩ := later_tests short long sm hs tot casesize ht ts pp.pos pg
    data gap near up
  obtain ⟨l,lr,count,qr,fe,hf,dp,mx,bal⟩ := omit_largest pr ps hv sub ht eq
  have pos : 0 < v := Nat.pos_of_ne_zero (by intro w;rw [w,mul_zero] at hv;omega)
  have pn : p ∉ m := fun h => (mem_erase.mp (sub h)).1 rfl
  have small (i : ℕ) (hi : i ∈ m) : e i+1 < p ∧ i^e i < p^(p*v-1) := by
    rw [← hv,Nat.add_sub_cancel]
    exact ⟨lower i (sub hi),early i hi⟩
  have pick : H*X/U+1=p := by
    rw [← du,Nat.mul_div_cancel _ u₀,Nat.sub_add_cancel pp.pos]
  have z : H*(2*Z-X)-U=V := by rw [ab,Nat.add_sub_cancel_left]
  specialize valid H U l
  dsimp only at valid
  rw [pick,z,← vv] at valid
  have big (i : ℕ) (hi : i ∈ r) := pr i (mem_of_mem_erase (mem_sdiff.mp hi).1)
  have far (i : ℕ) (hi : i ∈ r) : p^(p*v) ≤ i := by rw [← hv];exact late i hi
  have less (i : ℕ) (hi : i ∈ r) := lower i (mem_sdiff.mp hi).1
  have size' : l.card+1=r.card := count
  have join (q : ℕ) (hq : q ∈ r) (maxi : ∀ i ∈ l, i < q) :
      l=r.erase q := by
    have le : l ⊆ r.erase q := fun i h => mem_erase.mpr ⟨(maxi i h).ne,lr h⟩
    exact eq_of_subset_of_card_le le (by rw [card_erase_of_mem hq];omega)
  have prod (q f : ℕ) (hq : q ∈ r) (maxi : ∀ i ∈ l,i < q) (eql : f=e q) :
      (∏ i ∈ l, i^e i)*q^f ≤
        (3*(m.card+1+(l.card+1))*(∏ i ∈ m, (e i+1))*((p*v)*H)*
          (∏ i ∈ m, i^e i)*p^(p*v-1))^(6^(l.card+1)) := by
    rw [size',join q hq maxi,eql,prod_erase_mul _ _ hq,← hv,Nat.add_sub_cancel]
    change s.card=m.card+1+r.card at size
    rw [← size]
    exact total
  refine valid ⟨by omega,by rw [size'];exact many,ch⟩
    ⟨near,u₀,⟨p-1,du.symm.trans (mul_comm _ _)⟩,ab.symm ▸ Nat.lt_add_of_pos_right v₀⟩
    ⟨v₀,pos,?_,cy,cv⟩ ⟨pp,pn,px,by rw [← hv];exact gx⟩ small
    (fun i h => ⟨(big i (lr h)).1,far i (lr h),mx i h,(big i (lr h)).2.2,less i (lr h)⟩)
    ⟨fe.symm ▸ (big _ qr).2.2,fe.symm ▸ less _ qr,hf,dp,(big _ qr).1,far _ qr⟩
    (prod _ _ qr mx fe) bal
  exact uv.trans (by ring)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 3600 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2.H4 := by
  intro one more short long s e _ pr h M G X Y Z n r R F K _ _ _ jump _ eq
  obtain ⟨p,ps,⟨v,hv⟩,hm,_,lower,m,sub,hs,sz,early,late,tot,shape,tail⟩ := jump
  obtain ⟨ht,gap,near,up,sat⟩ := tail
  by_cases z : m.card ≤ 11 ∧ ((s.erase p) \ m).card=1
  · exact no_single one more pr ps hv hm lower sub hs early late tot shape
      z.1 z.2 eq ht gap near up sat
  have large (u : m.card ≤ 11) : 2 ≤ ((s.erase p) \ m).card := by
    by_contra! bad
    apply z
    refine ⟨u,?_⟩
    rw [card_sdiff_of_subset sub,card_erase_of_mem ps] at bad ⊢
    unfold r at sz
    omega
  exact no_later short long pr ps hv hm lower sub hs early late tot large eq ht gap near up sat

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H4_R1
