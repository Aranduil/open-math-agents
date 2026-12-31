import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- Reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1 of step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H2
-- Credit: @a458312

/-!
Order the support as 3,5,r,p,q. Counting p and q as two extra events
gives a uniform bound of 19584 bits, even when r is 11 or 13. The first
step asks for a sharper box. Recover q by integer division from the
other parameters and split the bounded search by the third prime.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7f514bb94f4cd77f89835d2b3794e2bb38efb309/reductions/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H3.R1.lean
-- Credit: @a458312

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1

lemma ordered_support {s : Finset ℕ} (h : s.card = 5)
    (hs : ∀ i ∈ s, Nat.Prime i ∧ Odd i)
    (h3 : 3 ∈ s) (h5 : 5 ∈ s) (h7 : 7 ∉ s)
    (hf : 2*(∏ x ∈ s, (x-1)) < (∏ x ∈ s, x)) :
    ∃ r p q : ℕ, 11 ≤ r ∧ r < p ∧ p < q ∧
      s = {3,5,r,p,q} ∧ 16*(r-1)*(p-1)*(q-1)<15*r*p*q := by
  obtain ⟨a,b,r,p,q,ab,br,rp,pq,eq,w,v⟩ := ordered h
  have ap := hs a (by rw [eq];simp)
  have bp := hs b (by rw [eq];simp)
  have rr := hs r (by rw [eq];simp)
  rw [eq] at h3 h7 h5
  simp only [mem_insert,mem_singleton] at h3 h7 h5
  obtain ⟨x,hx⟩ := ap.2
  obtain ⟨y,hy⟩ := bp.2
  obtain ⟨z,hz⟩ := rr.2
  have h0 := ap.1.two_le
  have n9 : r ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ rr.1)
  have aa : a = 3 := by omega
  have bb : b = 5 := by omega
  subst aa bb
  refine ⟨r,p,q,by omega,rp,pq,eq,?_⟩
  rw [w,v] at hf
  norm_num only [Nat.reduceSub] at hf
  linarith only [hf]

lemma abundance_lower {r p q a b c : ℕ} (h : 16*(r-1)*(p-1)*(q-1)<15*r*p*q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ar : a ≤ r) (bp : b ≤ p) (cq : c ≤ q) :
    (16*(a-1)*(b-1)*(c-1)<15*a*b*c) := by
  have z := Nat.mul_le_mul (Nat.mul_le_mul (ratio_step ha ar) (ratio_step hb bp))
    (ratio_step hc cq)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (r*p*q))
  have pos : 0 < a*b*c := by positivity
  linarith only [Nat.mul_lt_mul_of_pos_right h pos,Nat.mul_le_mul_left 16 z]

lemma gap {x a b : ℕ} (p : x.Prime) (lo : a ≤ x)
    (test : ∀ i : Fin (b-a), ¬Nat.Prime (a+i.val)) : b ≤ x := by
  by_contra! h
  have t := test ⟨x-a,by omega⟩
  simp only [Nat.add_sub_of_le lo] at t
  exact t p

set_option maxHeartbeats 600000 in
lemma floor_pair {r p q : ℕ} (h : 16*(r-1)*(p-1)*(q-1)<15*r*p*q) (hr : 11 ≤ r)
    (rp : r < p) (pq : p < q) (r0 : r.Prime) (p0 : p.Prime) (q0 : q.Prime) :
    (r=11 ∨ r=13 ∨ (r=17 ∧ p≤503) ∨ (r=19 ∧ p≤181) ∨ (r=23 ∧ p≤97) ∨
    (r=29 ∧ p≤61) ∨ (r=31 ∧ p≤59) ∨ (r=37 ∧ p≤47) ∨ (r=41 ∧ p≤47)) := by
  have limited {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
      (no : ¬(16*(a-1)*(b-1)*(c-1)<15*a*b*c)) (ar : a ≤ r) (bp : b ≤ p) (cq : c ≤ q) : False :=
    no (abundance_lower h ha hb hc ar bp cq)
  have rb : r < 43 := by
    by_contra! h
    have pb : 47 ≤ p := gap (a:=44) p0 (by omega) (by decide +kernel)
    have qb : 53 ≤ q := gap (a:=48) q0 (by omega) (by decide +kernel)
    exact limited (by decide : 1 ≤ 43) (by decide : 1 ≤ 47) (by decide : 1 ≤ 53)
      (by decide) h pb qb
  have list : r ∈ [11,13,17,19,23,29,31,37,41] := by
    have t : ∀ i : Fin 43, 11 ≤ i.val → i.val.Prime →
        i.val ∈ [11,13,17,19,23,29,31,37,41] := by decide +kernel
    exact t ⟨r,rb⟩ hr r0
  simp at list
  rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp
  · simp
  · have v : p ≤ 503 := by
      by_contra! z
      have pb : 509 ≤ p := gap (a:=504) p0 (by omega) (by decide +kernel)
      have qb : 521 ≤ q := gap (a:=510) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 17) (by decide : 1 ≤ 509) (by decide : 1 ≤ 521)
        (by decide) le_rfl pb qb
    simp [v]
  · have v : p ≤ 181 := by
      by_contra! z
      have pb : 191 ≤ p := gap (a:=182) p0 (by omega) (by decide +kernel)
      have qb : 193 ≤ q := gap (a:=192) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 19) (by decide : 1 ≤ 191) (by decide : 1 ≤ 193)
        (by decide) le_rfl pb qb
    simp [v]
  · have v : p ≤ 97 := by
      by_contra! z
      have pb : 101 ≤ p := gap (a:=98) p0 (by omega) (by decide +kernel)
      have qb : 103 ≤ q := gap (a:=102) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 23) (by decide : 1 ≤ 101) (by decide : 1 ≤ 103)
        (by decide) le_rfl pb qb
    simp [v]
  · have v : p ≤ 61 := by
      by_contra! z
      have pb : 67 ≤ p := gap (a:=62) p0 (by omega) (by decide +kernel)
      have qb : 71 ≤ q := gap (a:=68) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 29) (by decide : 1 ≤ 67) (by decide : 1 ≤ 71)
        (by decide) le_rfl pb qb
    simp [v]
  · have v : p ≤ 59 := by
      by_contra! z
      have pb : 61 ≤ p := gap (a:=60) p0 (by omega) (by decide +kernel)
      have qb : 67 ≤ q := gap (a:=62) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 31) (by decide : 1 ≤ 61) (by decide : 1 ≤ 67)
        (by decide) le_rfl pb qb
    simp [v]
  · have v : p ≤ 47 := by
      by_contra! z
      have pb : 53 ≤ p := gap (a:=48) p0 (by omega) (by decide +kernel)
      have qb : 59 ≤ q := gap (a:=54) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 37) (by decide : 1 ≤ 53) (by decide : 1 ≤ 59)
        (by decide) le_rfl pb qb
    simp [v]
  · have v : p ≤ 47 := by
      by_contra! z
      have pb : 53 ≤ p := gap (a:=48) p0 (by omega) (by decide +kernel)
      have qb : 59 ≤ q := gap (a:=54) q0 (by omega) (by decide +kernel)
      exact limited (by decide : 1 ≤ 41) (by decide : 1 ≤ 53) (by decide : 1 ≤ 59)
        (by decide) le_rfl pb qb
    simp [v]

lemma split_five {s : Finset ℕ} {r p q : ℕ} (hr : 11 ≤ r) (rp : r < p) (pq : p < q)
    (he : s = {3,5,r,p,q}) (a : ℕ → ℕ) :
    (∏ i ∈ s, a i) = a 3*(a 5*(a r*(a p*a q))) := by
  rw [he,prod_insert,prod_insert,prod_insert,prod_insert,prod_singleton] <;> simp <;> omega

lemma begin_size {v : ℕ} (h : v < 3^(2*(Nat.log 3 (3*(5*(6^5-1)))+1)*(5*(6^5-1)))) :
    v < 2^2000000 := by
  have sm : 2*(Nat.log 3 (3*(5*(6^5-1)))+1)*(5*(6^5-1))=855250 := by decide +kernel
  have aux (k L : ℕ) (hk : 2*k ≤ L) : 3^k ≤ 2^L := by
    have f := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) k
    rw [←pow_mul] at f
    exact f.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact h.trans_le (aux _ _ (by rw [sm];decide))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a458312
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed939af22be439c6938c9f09b60c04cd2819d8f1/proofs/OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- Credit: @a458312
lemma upper_denom {p : ℕ} (hp : 3 ≤ p) (e t : ℕ) :
    (if t ≤ p then e+1 else if t ≤ p^e then (e+1)*(p-1)^2 else (e+1)*p^e) ≤ (e+1)*((if p < t then p^2 else 1)*(if p^e < t then p^e else 1)) := by
  have h (z : ℕ) (hz : 1 ≤ z) : 1 ≤ if z < t then z else 1 := by split <;> omega
  have p1 : 1 ≤ p^e := Nat.one_le_pow _ _ (by omega)
  by_cases ht : t ≤ p
  · rw [if_pos ht,if_neg (not_lt.mpr ht),one_mul]
    exact Nat.le_mul_of_pos_right _ (h _ p1)
  rw [if_neg ht,if_pos (lt_of_not_ge ht)]
  split
  · exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.sub_le p 1) _).trans
      (Nat.le_mul_of_pos_right _ (h _ p1)))
  · rename_i h'
    rw [if_pos (lt_of_not_ge h')]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))

lemma smaller {p t e : ℕ} (h : 3 ≤ p) :
    (if t ≤ p then e+1 else if t ≤ p^e then (e+1)*(p-1)^2 else (e+1)*p^e) ≤ ((e+1)*(p-1)^2)*(if p^e < t then p^e else 1) := by
  have one : 1 ≤ (p-1)^2 := Nat.one_le_pow _ _ (by omega)
  have he : 1 ≤ if p^e < t then p^e else 1 := by
    split
    · exact Nat.one_le_pow _ _ (by omega)
    exact le_rfl
  split
  · exact (Nat.le_mul_of_pos_right _ one).trans (Nat.le_mul_of_pos_right _ he)
  split
  · exact Nat.le_mul_of_pos_right _ he
  rename_i h'
  rw [if_pos (lt_of_not_ge h')]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ one)

lemma six_events {x y z u p g k : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : 0 < u)
    (hp : 3 ≤ p) (hg : 8 ≤ g) (hk : 0 < k)
    (bound : ∀ t : ℕ, (t ≤ x ∨ t ≤ y ∨ t ≤ z ∨ t ≤ u ∨ t ≤ p^g) →
      t ≤ k * ((if x < t then x else 1)*(if y < t then y else 1)*
        (if z < t then z else 1)*(if u < t then u else 1)*
        (if p^g < t then p^g else 1)*(if p < t then p^2 else 1))) :
    x*y*z*u*p^g*p^2 ≤ k^95 := by
  let v : ℕ → ℕ
    | 0 => x
    | 1 => y
    | 2 => z
    | 3 => u
    | 4 => p^g
    | _ => p
  let w : ℕ → ℕ := fun i => if i=5 then 2 else 1
  have hh (i : ℕ) (hi : i ∈ range 6) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
    rw [mem_range] at hi
    omega
  have pos (i : ℕ) (hi : i ∈ range 6) : 0 < v i := by
    rcases hh i hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [v] <;> positivity
  have cut (i : ℕ) (hi : i ∈ range 6) :
      v i ≤ k * ∏ j ∈ (range 6).filter (fun j => v j < v i), v j ^ w j := by
    have le : p ≤ p^g := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < p by omega)
        (show 1 ≤ g by omega)
    have h : v i ≤ x ∨ v i ≤ y ∨ v i ≤ z ∨ v i ≤ u ∨ v i ≤ p^g := by
      rcases hh i hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [v] <;> omega
    rw [prod_filter]
    simpa [prod_range_succ,v,w] using bound (v i) h
  have sz := OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1.sorted_bound (range 6) v w k pos cut
  have left : (∏ i ∈ range 6, v i^w i) = x*y*z*u*p^g*p^2 := by
    simp [prod_range_succ,v,w]
  have right : (∏ i ∈ range 6, (w i+1)) = 96 := by simp [prod_range_succ,w]
  rw [left,right] at sz
  exact Nat.le_of_mul_le_mul_left (by rw [← pow_succ']; exact sz) hk

lemma weighted_bound {r p q a b j i f : ℕ} (hr : 11 ≤ r) (rp : r < p) (pq : p < q)
    (hf : 8 ≤ f) (h : (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D 5 b t*(D r j t*(D p i t*D q f t)))))) :
    3^a*5^b*r^j*p^i*q^f*q^2 ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2))^95 := by
  have r1 : 0 < r-1 := by omega
  have p1 : 0 < p-1 := by omega
  have hr0 : 0 < r := by omega
  have hp0 : 0 < p := by omega
  apply six_events (by positivity) (by positivity) (by positivity) (by positivity)
    (by omega) hf (by positivity)
  intro t le
  have lim := Nat.mul_le_mul_left 15
    (Nat.mul_le_mul (smaller (e:=a) (t:=t) (by decide : 3 ≤ 3))
      (Nat.mul_le_mul (smaller (e:=b) (t:=t) (by decide : 3 ≤ 5))
        (Nat.mul_le_mul (smaller (e:=j) (t:=t) (show 3 ≤ r by omega))
          (Nat.mul_le_mul (smaller (e:=i) (t:=t) (show 3 ≤ p by omega))
            (upper_denom (by omega : 3 ≤ q) f t)))))
  norm_num only [Nat.reduceSub] at lim
  exact (h t le).trans (lim.trans_eq (by ring))

lemma mean_two (x y : ℕ) : 4*(x*y) ≤ (x+y)^2 := by
  zify
  linarith only [sq_nonneg ((x:ℤ)-y)]

lemma mean_four (a b c d : ℕ) : 256*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  have zz := Nat.mul_le_mul (mean_two a b) (mean_two c d)
  rw [← mul_pow] at zz
  have mm := Nat.pow_le_pow_left (mean_two (a+b) (c+d)) 2
  rw [mul_pow,←pow_mul] at mm
  exact le_trans (le_of_eq (by ring))
    ((Nat.mul_le_mul_left _ zz).trans (mm.trans_eq (by ring)))

lemma mean_five {a b c d e u : ℕ} (up : 0 < u)
    (h : a+b+c+d+e ≤ 5*u) : a*b*c*d*e ≤ u^5 := by
  have v := Nat.mul_le_mul (mean_four a b c d) (mean_four e u u u)
  rw [← mul_pow] at v
  have q : (a+b+c+d)*(e+u+u+u) ≤ 16*u^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    exact (mean_two _ _).trans ((Nat.pow_le_pow_left
      (show a+b+c+d+(e+u+u+u) ≤ 8*u by omega) 2).trans_eq (by ring))
  have z := v.trans (Nat.pow_le_pow_left q 4)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 65536*u^3 by positivity)
  exact le_trans (le_of_eq (by ring)) (z.trans_eq (by ring))

lemma counted {r p q a b j i f L : ℕ} (hr : 11 ≤ r) (hp : 13 ≤ p) (hq : 17 ≤ q)
    (h : 3^a*5^b*r^j*p^i*q^f < 2^L) :
    3*a+4*b+6*j+7*i+8*f < 2*L := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  have u := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2^3 ≤ 3^2) a)
      (Nat.pow_le_pow_left (by decide : 2^4 ≤ 5^2) b))
      (Nat.pow_le_pow_left ((by decide : 2^6 ≤ 11^2).trans (Nat.pow_le_pow_left hr 2)) j))
      (Nat.pow_le_pow_left ((by decide : 2^7 ≤ 13^2).trans (Nat.pow_le_pow_left hp 2)) i))
      (Nat.pow_le_pow_left ((by decide : 2^8 ≤ 17^2).trans (Nat.pow_le_pow_left hq 2)) f)
  have t := Nat.pow_lt_pow_left h (show 2 ≠ 0 by decide)
  simp only [← pow_mul,← pow_add] at u
  rw [mul_comm 2 a,mul_comm 2 b,mul_comm 2 j,mul_comm 2 i,mul_comm 2 f] at u
  simp only [pow_mul _ _ 2, ← mul_pow] at u
  rw [mul_comm 2 L,pow_mul 2 L 2]
  exact u.trans_lt t

lemma tau_by_size {r p q a b j i f L : ℕ} (hr : 11 ≤ r) (hp : 13 ≤ p) (hq : 17 ≤ q)
    (h : 3^a*5^b*r^j*p^i*q^f < 2^L) :
    ((a+1)*(b+1)*(j+1)*(i+1)*(f+1)) ≤ ((2*L+32)/5)^5/4032 := by
  have z := counted hr hp hq h
  have u := mean_five (a:=3*(a+1)) (b:=4*(b+1)) (c:=6*(j+1)) (d:=7*(i+1)) (e:=8*(f+1))
    (u:=(2*L+32)/5) (by omega) (by omega)
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  exact le_trans (le_of_eq (by ring)) u

lemma seven_events {x y z p i q f k : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hi : 8 ≤ i) (hf : 8 ≤ f) (hk : 0 < k)
    (bound : ∀ t : ℕ, (t ≤ x ∨ t ≤ y ∨ t ≤ z ∨ t ≤ p^i ∨ t ≤ q^f) →
      t ≤ k * ((if x < t then x else 1)*(if y < t then y else 1)*
        (if z < t then z else 1)*(if p^i < t then p^i else 1)*(if q^f < t then q^f else 1)*
        (if p < t then p^2 else 1)*(if q < t then q^2 else 1))) :
    x*y*z*p^i*q^f*p^2*q^2 ≤ k^287 := by
  let v : ℕ → ℕ
    | 0 => x
    | 1 => y
    | 2 => z
    | 3 => p^i
    | 4 => q^f
    | 5 => p
    | _ => q
  let w : ℕ → ℕ := fun a => if a<5 then 1 else 2
  have hh (a : ℕ) (ha : a ∈ range 7) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by
    rw [mem_range] at ha
    omega
  have pos (a : ℕ) (ha : a ∈ range 7) : 0 < v a := by
    rcases hh a ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [v] <;> positivity
  have cut (a : ℕ) (ha : a ∈ range 7) :
      v a ≤ k * ∏ j ∈ (range 7).filter (fun j => v j < v a), v j ^ w j := by
    have le : p ≤ p^i := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < p by omega)
        (show 1 ≤ i by omega)
    have lq : q ≤ q^f := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < q by omega)
        (show 1 ≤ f by omega)
    have h : v a ≤ x ∨ v a ≤ y ∨ v a ≤ z ∨ v a ≤ p^i ∨ v a ≤ q^f := by
      rcases hh a ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [v] <;> omega
    rw [prod_filter]
    simpa [prod_range_succ,v,w] using bound (v a) h
  have sz := OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1.sorted_bound (range 7) v w k pos cut
  have left : (∏ a ∈ range 7, v a^w a) = x*y*z*p^i*q^f*p^2*q^2 := by
    simp [prod_range_succ,v,w]
  have right : (∏ a ∈ range 7, (w a+1)) = 288 := by simp [prod_range_succ,w]
  rw [left,right] at sz
  exact Nat.le_of_mul_le_mul_left (by rw [← pow_succ']; exact sz) hk

lemma weighted_seven {r p q a b j i f : ℕ} (hr : 11 ≤ r) (rp : r < p) (pq : p < q)
    (hi : 8 ≤ i) (hf : 8 ≤ f) (h : (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D 5 b t*(D r j t*(D p i t*D q f t)))))) :
    3^a*5^b*r^j*p^i*q^f*p^2*q^2 ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1))^2))^287 := by
  have r1 : 0 < r-1 := by omega
  have hr0 : 0 < r := by omega
  apply seven_events (by positivity) (by positivity) (by positivity)
    (by omega) (by omega) hi hf (by  positivity)
  intro t le
  have lim := Nat.mul_le_mul_left 15
    (Nat.mul_le_mul (smaller (e:=a) (t:=t) (by decide : 3 ≤ 3))
      (Nat.mul_le_mul (smaller (e:=b) (t:=t) (by decide : 3 ≤ 5))
        (Nat.mul_le_mul (smaller (e:=j) (t:=t) (show 3 ≤ r by omega))
          (Nat.mul_le_mul (upper_denom (by omega : 3 ≤ p) i t)
            (upper_denom (by omega : 3 ≤ q) f t)))))
  norm_num only [Nat.reduceSub] at lim
  exact (h t le).trans (lim.trans_eq (by ring))

lemma pressure {n k q : ℕ} (qp : 0 < q)
    (a : n*q^2 ≤ k^95) (b : n ≤ (k*(q-1)^2)^31) :
    n ≤ k^93 := by
  have c := b.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left k
    (Nat.pow_le_pow_left (Nat.sub_le q 1) 2)) 31)
  rw [mul_pow] at c
  have t := Nat.pow_le_pow_left a 31
  rw [mul_pow] at t
  apply (Nat.pow_le_pow_iff_left (by decide : (32:ℕ) ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (q^2)^31 by positivity)
  calc
    _ = n*(n^31*(q^2)^31) := by rw [← mul_assoc,← pow_succ']
    _ ≤ (k^31*(q^2)^31)*(k^95)^31 := Nat.mul_le_mul c t
    _ = (k^93)^32*(q^2)^31 := by
      rw [mul_right_comm,← pow_mul,← pow_add,← pow_mul k 93 32]

lemma squeeze {n k t : ℕ} (tp : 0 < t)
    (a : n*t ≤ k^287) (b : n ≤ (k*t)^31) :
    n ≤ k^279 := by
  rw [mul_pow] at b
  have u := Nat.pow_le_pow_left a 31
  rw [mul_pow] at u
  apply (Nat.pow_le_pow_iff_left (by decide : (32:ℕ) ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t^31 by positivity)
  calc
    _ = n*(n^31*t^31) := by rw [← mul_assoc,← pow_succ']
    _ ≤ (k^31*t^31)*(k^287)^31 := Nat.mul_le_mul b u
    _ = (k^279)^32*t^31 := by
      rw [mul_right_comm,← pow_mul,← pow_add,← pow_mul k 279 32]

set_option maxHeartbeats 850000 in
lemma uniform {r p q a b j i f : ℕ} (hr : 11 ≤ r) (rp : r < p) (pq : p < q)
    (hp : 13 ≤ p) (hq : 17 ≤ q) (hi : 8 ≤ i) (hf : 8 ≤ f)
    (pair : (r=11 ∨ r=13 ∨ (r=17 ∧ p≤503) ∨ (r=19 ∧ p≤181) ∨ (r=23 ∧ p≤97) ∨
    (r=29 ∧ p≤61) ∨ (r=31 ∧ p≤59) ∨ (r=37 ∧ p≤47) ∨ (r=41 ∧ p≤47)))
    (t : (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D 5 b t*(D r j t*(D p i t*D q f t))))))
    (s : 3^a*5^b*r^j*p^i*q^f < 2^2000000)
    (bnd : 3^a*5^b*r^j*p^i*q^f ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)*(q-1)^2)^31) :
    3^a*5^b*r^j*p^i*q^f < 2^19584 ∧ (17 ≤ r → 3^a*5^b*r^j*p^i*q^f < 2^7680) := by
  by_cases u : r ≤ 13
  · have n := weighted_seven hr rp pq hi hf t
    rw [mul_assoc] at n
    have d : (15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)*(q-1)^2 ≤
        (15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1))^2)*(p^2*q^2) := by
      rw [mul_pow (8*(r-1)),← mul_assoc _ ((8*(r-1))^2) ((p-1)^2),← mul_assoc _ (p^2) (q^2)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le p 1) 2))
        (Nat.pow_le_pow_left (Nat.sub_le q 1) 2)
    have z := squeeze (by positivity : 0 < p^2*q^2) n (bnd.trans (Nat.pow_le_pow_left d 31))
    have step {L H : ℕ} (v : 3^a*5^b*r^j*p^i*q^f < 2^L)
        (c : (15*(((2*L+32)/5)^5/4032)*96^2)^279 < 2^H) :
        3^a*5^b*r^j*p^i*q^f < 2^H := by
      apply lt_of_le_of_lt z
      apply lt_of_le_of_lt _ c
      apply Nat.pow_le_pow_left
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 15 (tau_by_size hr hp hq v))
        (Nat.pow_le_pow_left (show 8*(r-1)≤96 by omega) 2)
    have v := step (H:=29000) s (by decide +kernel)
    have w := step (H:=20300) v (by decide +kernel)
    exact ⟨step w (by decide +kernel),fun x => False.elim (by omega)⟩
  have cap : (r-1)*(p-1) ≤ 8032 := by
    rcases pair with _|_|⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩ <;> omega
  have pr := pressure (by omega : 0 < q) (weighted_bound hr rp pq hf t) bnd
  have step {L H : ℕ} (v : 3^a*5^b*r^j*p^i*q^f < 2^L)
      (c : (15*(((2*L+32)/5)^5/4032)*(8*8032)^2)^93 < 2^H) :
      3^a*5^b*r^j*p^i*q^f < 2^H := by
    apply lt_of_le_of_lt pr
    apply lt_of_le_of_lt _ c
    apply Nat.pow_le_pow_left
    rw [mul_assoc 8]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 15 (tau_by_size hr hp hq v))
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 cap) 2)
  have v := step (H:=11400) s (by decide +kernel)
  have w := step (H:=7900) v (by decide +kernel)
  have z := step (H:=7680) w (by decide +kernel)
  exact ⟨z.trans_le (Nat.pow_le_pow_right (by decide) (by decide)),fun _ => z⟩

def H1 : Prop := ∀ r p q a b j i f : ℕ,
  (r=11 ∨ r=13 ∨ (r=17 ∧ p≤503) ∨ (r=19 ∧ p≤181) ∨ (r=23 ∧ p≤97) ∨
    (r=29 ∧ p≤61) ∨ (r=31 ∧ p≤59) ∨ (r=37 ∧ p≤47) ∨ (r=41 ∧ p≤47)) →
  let M := fun x k : ℕ => ∑ t ∈ range (k+1), x^t*(t+1)
  let G := fun x k : ℕ => ∑ t ∈ range (k+1), x^t
  let S := fun x k : ℕ => (k+1)*x^k
  let A := M 3 a*M 5 b*M r j*M p i
  let B := G 3 a*G 5 b*G r j*G p i
  let Z := S 3 a*S 5 b*S r j*S p i
  11 ≤ r → r < p → p < q → r.Prime → p.Prime → q.Prime →
  16*(r-1)*(p-1)*(q-1) < 15*r*p*q →
  0 < a → 4 ∣ a → 8 ≤ b → 4 ∣ b → (b%12=0 ∨ b%12=8) →
  8 ≤ j → 4 ∣ j → (j%12=0 ∨ j%12=8 ∧ r%9≠7) →
  8 ≤ i → 4 ∣ i → (i%12=0 ∨ i%12=8 ∧ p%9≠7) →
  8 ≤ f → 4 ∣ f → (f%12=0 ∨ f%12=8 ∧ q%9≠7) →
  ((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1)*(f/2+1))%8 = 1 →
  3^a*5^b*r^j*p^i*q^f < 2^19584 →
  (17 ≤ r → 3^a*5^b*r^j*p^i*q^f < 2^7680) →
  3^a*5^b*r^j*p^i*q^f ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)*(q-1)^2)^31 →
  (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D 5 b t*(D r j t*(D p i t*D q f t))))) →
  A*M q f + B*G q f = 2*(Z*S q f) →
  r ≤ 29 ∧ p < 2^30 ∧ 3^a*5^b*r^j*p^i*q^f < 2^11776

def H2 : Prop := ∀ r p a b j i f : ℕ,
  ((r=17 ∧ p≤503) ∨ (r=19 ∧ p≤181) ∨ (r=23 ∧ p≤97) ∨ (r=29 ∧ p≤61)) →
  let M := fun x k : ℕ => ∑ t ∈ range (k+1), x^t*(t+1)
  let G := fun x k : ℕ => ∑ t ∈ range (k+1), x^t
  let S := fun x k : ℕ => (k+1)*x^k
  let A := M 3 a*M 5 b*M r j*M p i
  let B := G 3 a*G 5 b*G r j*G p i
  let Z := S 3 a*S 5 b*S r j*S p i
  let T := (f+1)*(2*Z)-((f+1)*A+B)
  let q := (f*A+B-1)/T+1
  0 < T →
  11 ≤ r → r < p → p < q → r.Prime → p.Prime → q.Prime →
  16*(r-1)*(p-1)*(q-1) < 15*r*p*q →
  0 < a → 4 ∣ a → 8 ≤ b → 4 ∣ b → (b%12=0 ∨ b%12=8) →
  8 ≤ j → 4 ∣ j → (j%12=0 ∨ j%12=8 ∧ r%9≠7) →
  8 ≤ i → 4 ∣ i → (i%12=0 ∨ i%12=8 ∧ p%9≠7) →
  8 ≤ f → 4 ∣ f → (f%12=0 ∨ f%12=8 ∧ q%9≠7) →
  ((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1)*(f/2+1))%8 = 1 →
  3^a*5^b*r^j*p^i*q^f < 2^7680 →
  3^a*5^b*r^j*p^i*q^f ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)*(q-1)^2)^31 →
  (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D 5 b t*(D r j t*(D p i t*D q f t))))) →
  A*M q f + B*G q f ≠ 2*(Z*S q f)

def H3 : Prop := ∀ r p a b j i f : ℕ,
  (r=11 ∧ p < 2^30) →
  let M := fun x k : ℕ => ∑ t ∈ range (k+1), x^t*(t+1)
  let G := fun x k : ℕ => ∑ t ∈ range (k+1), x^t
  let S := fun x k : ℕ => (k+1)*x^k
  let A := M 3 a*M 5 b*M r j*M p i
  let B := G 3 a*G 5 b*G r j*G p i
  let Z := S 3 a*S 5 b*S r j*S p i
  let T := (f+1)*(2*Z)-((f+1)*A+B)
  let q := (f*A+B-1)/T+1
  0 < T →
  11 ≤ r → r < p → p < q → r.Prime → p.Prime → q.Prime →
  16*(r-1)*(p-1)*(q-1) < 15*r*p*q →
  0 < a → 4 ∣ a → 8 ≤ b → 4 ∣ b → (b%12=0 ∨ b%12=8) →
  8 ≤ j → 4 ∣ j → (j%12=0 ∨ j%12=8 ∧ r%9≠7) →
  8 ≤ i → 4 ∣ i → (i%12=0 ∨ i%12=8 ∧ p%9≠7) →
  8 ≤ f → 4 ∣ f → (f%12=0 ∨ f%12=8 ∧ q%9≠7) →
  ((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1)*(f/2+1))%8 = 1 →
  3^a*5^b*r^j*p^i*q^f < 2^11776 →
  3^a*5^b*r^j*p^i*q^f ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)*(q-1)^2)^31 →
  (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D 5 b t*(D r j t*(D p i t*D q f t))))) →
  A*M q f + B*G q f ≠ 2*(Z*S q f)

def H4 : Prop := ∀ r p a b j i f : ℕ,
  (r=13 ∧ p < 2^30) →
  let M := fun x k : ℕ => ∑ t ∈ range (k+1), x^t*(t+1)
  let G := fun x k : ℕ => ∑ t ∈ range (k+1), x^t
  let S := fun x k : ℕ => (k+1)*x^k
  let A := M 3 a*M 5 b*M r j*M p i
  let B := G 3 a*G 5 b*G r j*G p i
  let Z := S 3 a*S 5 b*S r j*S p i
  let T := (f+1)*(2*Z)-((f+1)*A+B)
  let q := (f*A+B-1)/T+1
  0 < T →
  11 ≤ r → r < p → p < q → r.Prime → p.Prime → q.Prime →
  16*(r-1)*(p-1)*(q-1) < 15*r*p*q →
  0 < a → 4 ∣ a → 8 ≤ b → 4 ∣ b → (b%12=0 ∨ b%12=8) →
  8 ≤ j → 4 ∣ j → (j%12=0 ∨ j%12=8 ∧ r%9≠7) →
  8 ≤ i → 4 ∣ i → (i%12=0 ∨ i%12=8 ∧ p%9≠7) →
  8 ≤ f → 4 ∣ f → (f%12=0 ∨ f%12=8 ∧ q%9≠7) →
  ((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1)*(f/2+1))%8 = 1 →
  3^a*5^b*r^j*p^i*q^f < 2^11776 →
  3^a*5^b*r^j*p^i*q^f ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)*(q-1)^2)^31 →
  (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D 5 b t*(D r j t*(D p i t*D q f t))))) →
  A*M q f + B*G q f ≠ 2*(Z*S q f)

set_option maxHeartbeats 850000 in
lemma apply_cases (c1 : H1) (c2 : H2) (c3 : H3) (c4 : H4)
    {r p q a b j i f : ℕ} (support : (r=11 ∨ r=13 ∨ (r=17 ∧ p≤503) ∨ (r=19 ∧ p≤181) ∨ (r=23 ∧ p≤97) ∨
    (r=29 ∧ p≤61) ∨ (r=31 ∧ p≤59) ∨ (r=37 ∧ p≤47) ∨ (r=41 ∧ p≤47))) :
  let M := fun x k : ℕ => ∑ t ∈ range (k+1), x^t*(t+1)
  let G := fun x k : ℕ => ∑ t ∈ range (k+1), x^t
  let S := fun x k : ℕ => (k+1)*x^k
  let A := M 3 a*M 5 b*M r j*M p i
  let B := G 3 a*G 5 b*G r j*G p i
  let Z := S 3 a*S 5 b*S r j*S p i
  11 ≤ r → r < p → p < q → r.Prime → p.Prime → q.Prime →
  16*(r-1)*(p-1)*(q-1) < 15*r*p*q →
  0 < a → 4 ∣ a → 8 ≤ b → 4 ∣ b → (b%12=0 ∨ b%12=8) →
  8 ≤ j → 4 ∣ j → (j%12=0 ∨ j%12=8 ∧ r%9≠7) →
  8 ≤ i → 4 ∣ i → (i%12=0 ∨ i%12=8 ∧ p%9≠7) →
  8 ≤ f → 4 ∣ f → (f%12=0 ∨ f%12=8 ∧ q%9≠7) →
  ((a/2+1)*(b/2+1)*(j/2+1)*(i/2+1)*(f/2+1))%8 = 1 →
  (3^a*5^b*r^j*p^i*q^f < 2^19584 ∧ (17 ≤ r → 3^a*5^b*r^j*p^i*q^f < 2^7680)) →
  3^a*5^b*r^j*p^i*q^f ≤ ((15*((a+1)*(b+1)*(j+1)*(i+1)*(f+1))*(8*(r-1)*(p-1))^2)*(q-1)^2)^31 →
  (let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^a ∨ t ≤ 5^b ∨ t ≤ r^j ∨ t ≤ p^i ∨ t ≤ q^f) →
        t ≤ 15*(D 3 a t*(D 5 b t*(D r j t*(D p i t*D q f t))))) →
  A*M q f + B*G q f ≠ 2*(Z*S q f) := by
  intro M G S A B Z hr rp pq r0 p0 q0 ab ap a4 bl b4 bm jl j4 jm il i4 im fl f4 fm v8 nlim height th eq
  let T := (f+1)*(2*Z)-((f+1)*A+B)
  obtain ⟨rb,pb,sharp⟩ := c1 r p q a b j i f support hr rp pq r0 p0 q0 ab ap a4 bl b4 bm jl j4 jm
      il i4 im fl f4 fm v8 nlim.1 nlim.2 height th eq
  have split : ((r=17 ∧ p≤503) ∨ (r=19 ∧ p≤181) ∨ (r=23 ∧ p≤97) ∨ (r=29 ∧ p≤61)) ∨
      (r=11 ∧ p < 2^30) ∨
      (r=13 ∧ p < 2^30) := by
    rcases support with _|_|_|_|_|_|_|_|_ <;> omega
  have pos (x g : ℕ) (u : 0 < x) : 0 < M x g := by
    unfold M
    rw [sum_range_succ]
    exact Nat.add_pos_right _ (Nat.mul_pos (Nat.pow_pos u) (Nat.succ_pos _))
  have pA : 0 < A := Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (pos 3 a (by decide)) (pos 5 b (by decide))) (pos r j r0.pos))
    (pos p i p0.pos)
  have last : (2*Z)*(q^f*(f+1)) = A*M q f + B*G q f := by
    rw [eq]
    unfold S
    ring
  obtain ⟨v,qeq⟩ := force_last q0.one_lt pA (by omega : 0 < f) last
  change 0 < T at v
  change q=(f*A+B-1)/T+1 at qeq
  subst q
  rcases split with w|w|w
  · have lo : 17 ≤ r := by omega
    exact c2 r p a b j i f w v hr rp pq r0 p0 q0 ab ap a4 bl b4 bm jl j4 jm
      il i4 im fl f4 fm v8 (nlim.2 lo) height th eq
  · exact c3 r p a b j i f w v hr rp pq r0 p0 q0 ab ap a4 bl b4 bm jl j4 jm
      il i4 im fl f4 fm v8 sharp height th eq
  · exact c4 r p a b j i f w v hr rp pq r0 p0 q0 ab ap a4 bl b4 bm jl j4 jm
      il i4 im fl f4 fm v8 sharp height th eq

set_option maxHeartbeats 1150000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro c1 c2 c3 c4 s e hc h3 h5 h7 hv md _ v8 d R F n k c hf lim bd _ _ th eq
  unfold R F at hf
  unfold n d at lim
  unfold n k F at bd
  obtain ⟨r,p,q,hr,rp,pq,rw0,wide⟩ :=
    ordered_support hc (fun z hz => ⟨(hv z hz).1,(hv z hz).2.1⟩) h3 h5 h7 hf
  have rm : r ∈ s := by rw [rw0];simp
  have pm : p ∈ s := by rw [rw0];simp
  have qm : q ∈ s := by rw [rw0];simp
  have r0 := (hv r rm).1
  have p0 := (hv p pm).1
  have q0 := (hv q qm).1
  have ps := floor_pair wide hr rp pq r0 p0 q0
  have aux := split_five hr rp pq rw0
  have t {z : ℕ} (m : z ∈ s) (ne : z ≠ 3) :
      8 ≤ e z ∧ 4 ∣ e z ∧ (e z%12=0 ∨ e z%12=8 ∧ z%9≠7) := by
    have g := md z m ne
    have hl := (hv z m).2.2.1
    exact ⟨by omega,(hv z m).2.2.2,g⟩
  have gb := t h5 (by decide)
  have gj := t rm (by omega)
  have gi := t pm (by omega)
  have gf := t qm (by omega)
  have bm : e 5%12=0 ∨ e 5%12=8 := by have t := gb.2.2;omega
  have hp : 13 ≤ p := by
    have t : p ≠ 12 := fun h => (by decide : ¬ Nat.Prime 12) (h ▸ p0)
    omega
  have hq : 17 ≤ q := by
    by_contra! h
    have low : 14 ≤ q := by omega
    interval_cases q <;> norm_num at q0
  have size : 3^e 3*5^e 5*r^e r*p^e p*q^e q < 2^2000000 := by
    rw [aux,hc] at lim
    apply begin_size
    simpa only [mul_assoc] using lim
  have height : 3^e 3*5^e 5*r^e r*p^e p*q^e q ≤
      (15*((e 3+1)*(e 5+1)*(e r+1)*(e p+1)*(e q+1))*(8*(r-1)*(p-1))^2*(q-1)^2)^31 := by
    rw [hc,aux,aux,aux] at bd
    norm_num only [Nat.reducePow,Nat.reduceSub,Nat.reduceMul] at bd
    convert bd using 1
    · ring
    congr 1
    ring
  have threshold : let D := fun x e t : ℕ => if t ≤ x then e+1
      else if t ≤ x^e then (e+1)*(x-1)^2 else (e+1)*x^e
      ∀ t : ℕ, (t ≤ 3^e 3 ∨ t ≤ 5^e 5 ∨ t ≤ r^e r ∨ t ≤ p^e p ∨ t ≤ q^e q) →
        t ≤ 15*(D 3 (e 3) t*(D 5 (e 5) t*(D r (e r) t*(D p (e p) t*D q (e q) t)))) := by
    intro D t le
    have m : ∃ z ∈ s, t ≤ z^e z := by
      rcases le with z|z|z|z|z
      · exact ⟨3,h3,z⟩
      · exact ⟨5,h5,z⟩
      · exact ⟨r,rm,z⟩
      · exact ⟨p,pm,z⟩
      exact ⟨q,qm,z⟩
    have u := th t m
    rw [hc,aux] at u
    exact u
  have cut := uniform hr rp pq hp hq gi.1 gf.1 ps threshold size height
  have stop := apply_cases c1 c2 c3 c4 (a:=e 3) (b:=e 5) (j:=e r) (i:=e p) (f:=e q)
    ps hr rp pq r0 p0 q0 wide (hv 3 h3).2.2.1 (hv 3 h3).2.2.2 gb.1 gb.2.1 bm
    gj.1 gj.2.1 gj.2.2 gi.1 gi.2.1 gi.2.2 gf.1 gf.2.1 gf.2.2
  rw [aux] at v8
  rw [aux,aux,aux] at eq
  exact stop (by simpa only [← mul_assoc] using v8) cut height threshold
    (by simpa only [← mul_assoc] using eq)

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1
