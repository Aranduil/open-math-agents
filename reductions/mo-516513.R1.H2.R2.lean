import OMAReductions.R_mo_516513_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
A prefix m carries an interval of sums on proper divisors. Keeping m
unused permits a second join, by the divisor mp, when two primes are
adjoined at once. The deficiency bounds leave a numerical obstruction
only with at least four primes still to come.

For at most nine primes a finite search compares each unseeded branch
with its most abundant completion. The exceptional branch beginning
with 5 and the near-perfect prefix 1155 are treated separately.
-/

namespace OMA.R_mo_516513_R1_H2_R2

open OMA.S_mo_516513

private def Rep (m z : ℕ) := ∃ s ⊆ m.properDivisors, ∑ d ∈ s, d = z

private def Band (m A W : ℕ) := ∀ i ≤ W, Rep m (A+i)

private def wt (xs : List ℕ) := (xs.map (·+1)).prod

-- A bit at i records a sum of distinct entries equal to i.
private def bits : List ℕ → ℕ
  | [] => 1
  | d :: ds => let z := bits ds; z ||| (z <<< d)

private theorem decode {ds : List ℕ} (nd : ds.Nodup) {k : ℕ}
    (hk : (bits ds).testBit k) : ∃ s ⊆ ds.toFinset, ∑ d ∈ s, d = k := by
  induction ds generalizing k with
  | nil =>
    have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hk
    exact ⟨∅, Finset.empty_subset _, by simp [this]⟩
  | cons d ds ih =>
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp nd
    simp only [bits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hk
    rw [List.toFinset_cons]
    rcases hk with hk | ⟨le,hk⟩
    · obtain ⟨s,hs,e⟩ := ih nd hk
      exact ⟨s, hs.trans (Finset.subset_insert ..), e⟩
    · obtain ⟨s,hs,e⟩ := ih nd hk
      have h : d ∉ s := fun t => hn (List.mem_toFinset.mp (hs t))
      exact ⟨insert d s, Finset.insert_subset_insert d hs, by rw [Finset.sum_insert h,e]; omega⟩

private theorem certify (ds : List ℕ) {m A W : ℕ}
    (nd : ds.Nodup) (valid : ds.all (fun d => decide (d ∣ m ∧ d < m)))
    (check : let v := ((1 <<< (W+1) : ℕ)-1) <<< A; bits ds &&& v = v) :
    Band m A W := by
  intro i hi
  let v := ((1 <<< (W+1) : ℕ)-1) <<< A
  have hv : v.testBit (A+i) := by
    unfold v
    rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    simp [hi]
  have hb : (bits ds).testBit (A+i) := by
    have e := congrArg (fun n : ℕ => n.testBit (A+i)) (show bits ds &&& v = v from check)
    simpa [Nat.testBit_and, hv] using e
  obtain ⟨s,hs,e⟩ := decode nd hb
  exact ⟨s, fun _ h => Nat.mem_properDivisors.mpr (of_decide_eq_true
    (List.all_eq_true.mp valid _ (List.mem_toFinset.mp (hs h)))), e⟩


-- Combine the unscaled and scaled layers. The larger variant allows
-- the unscaled layer to contain m itself.
private theorem layers {m p a b : ℕ} (hp : p.Prime) (fresh : ¬p ∣ m)
    (x : ∃ s ⊆ m.divisors, ∑ d ∈ s, d = a) (y : Rep m b) : Rep (m*p) (a+p*b) := by
  obtain ⟨s,hs,ha⟩ := x
  obtain ⟨u,hu,hb⟩ := y
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => fresh (h ▸ dvd_zero p)
  refine ⟨s ∪ u.image (fun i => p*i), ?_, ?_⟩
  · intro d hd
    apply Nat.mem_properDivisors.mpr
    rcases Finset.mem_union.mp hd with h|h
    · have e := (Nat.mem_divisors.mp (hs h)).1
      exact ⟨e.trans (dvd_mul_right ..), (Nat.le_of_dvd hm e).trans_lt
        (by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hm)⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨e,l⟩ := Nat.mem_properDivisors.mp (hu hj)
      rw [Nat.mul_comm m p]
      exact ⟨Nat.mul_dvd_mul_left _ e, Nat.mul_lt_mul_of_pos_left l hp.pos⟩
  · have dj : Disjoint s (u.image (fun i => p*i)) := by
      apply Finset.disjoint_left.mpr
      intro d hd h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact fresh ((dvd_mul_right p j).trans (Nat.mem_divisors.mp (hs hd)).1)
    rw [Finset.sum_union dj,Finset.sum_image,←Finset.mul_sum,ha,hb]
    exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp.pos e

private theorem full {m a : ℕ} (h : Rep m a) :
    ∃ s ⊆ m.divisors, ∑ d ∈ s, d = a := by
  obtain ⟨s,hs,e⟩ := h
  exact ⟨s,hs.trans Nat.properDivisors_subset_divisors,e⟩

private theorem reserve {m a r : ℕ} (hm : 0 < m) (h : Rep m a) (hr : r ≤ 1) :
    ∃ s ⊆ m.divisors, ∑ d ∈ s, d = a+m*r := by
  interval_cases r
  · simpa using full h
  obtain ⟨s,hs,e⟩ := h
  have hn : m ∉ s := fun t => (lt_irrefl m) (Nat.mem_properDivisors.mp (hs t)).2
  exact ⟨insert m s, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩)
    (hs.trans Nat.properDivisors_subset_divisors), by rw [Finset.sum_insert hn,e,mul_one,add_comm]⟩

private theorem digits {p W v z : ℕ} (pos : 0 < p) (link : p ≤ W+1)
    (lim : z ≤ W+p*v) : ∃ a ≤ W, ∃ b ≤ v, z = a+p*b := by
  by_cases h : z ≤ p*v
  · exact ⟨z%p, by have := Nat.mod_lt z pos; omega, z/p,
      (Nat.div_le_div_right h).trans (by simp [pos.ne']), (Nat.mod_add_div ..).symm⟩
  exact ⟨z-p*v,by omega,v,le_rfl,by omega⟩

private theorem single {m A W p : ℕ} (h : Band m A W) (hp : p.Prime)
    (fresh : ¬p ∣ m) (link : p ≤ W+1) : Band (m*p) (A*(p+1)) (W*(p+1)) := by
  intro z hz
  obtain ⟨a,ha,b,hb,e⟩ := digits (v:=W) hp.pos link
    (show z ≤ W+p*W by convert hz using 1; ring)
  rw [e, show A*(p+1)+(a+p*b) = (A+a)+p*(A+b) by ring]
  exact layers hp fresh (full (h a ha)) (h b hb)


private def Triple (w p q z : ℕ) :=
  ∃ a ≤ w, ∃ b ≤ w, ∃ c ≤ w, z = a+p*b+q*c

-- Work below the middle diagonal b+c=w. For a fixed diagonal
-- j, exchanging one p for one q moves the origin by q-p.
private theorem lowerTriangle {w p q h z : ℕ} (hp : 0 < p) (lt : p < q)
    (gap : q-p ≤ w+1) (hw : h ≤ w) (link : p ≤ w+1+h*(q-p))
    (lo : p*h ≤ z) (hi : z ≤ q*w+w) : Triple w p q z := by
  let j := min w (z/p)
  have hj : h ≤ j := le_min hw ((Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm]))
  have jw : j ≤ w := min_le_left ..
  have pj : p*j ≤ z := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp (min_le_right ..)
  have up : z ≤ q*j+w := by
    by_cases he : j = w
    · rwa [he]
    have eq : j = z/p := by unfold j at *; omega
    have r := Nat.mod_add_div z p
    rw [← eq] at r
    have t := Nat.mul_le_mul_right (q-p) hj
    rw [Nat.mul_sub j, Nat.mul_comm j q, Nat.mul_comm j p] at t
    have := Nat.mod_lt z hp
    have := Nat.mul_le_mul_right j lt.le
    omega
  have lim : z-p*j ≤ w+(q-p)*j := by rw [Nat.sub_mul]; omega
  obtain ⟨a,ha,c,hc,e⟩ := digits (by omega : 0 < q-p) gap lim
  refine ⟨a,ha,j-c,by omega,c,by omega,?_⟩
  rw [Nat.sub_mul] at e
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left p hc
  have := Nat.mul_le_mul_right c lt.le
  omega

private theorem triangle {w p q h z : ℕ} (hp : 0 < p) (lt : p < q)
    (gap : q-p ≤ w+1) (hw : h ≤ w) (link : p ≤ w+1+h*(q-p))
    (lo : p*h ≤ z) (hi : z+p*h ≤ w*(1+p+q)) : Triple w p q z := by
  by_cases hz : z ≤ q*w+w
  · exact lowerTriangle hp lt gap hw link lo hz
  rw [show w*(1+p+q) = w+p*w+q*w by ring] at hi
  have := Nat.mul_le_mul_right w lt.le
  obtain ⟨a,ha,b,hb,c,hc,e⟩ := lowerTriangle (z:=w+p*w+q*w-z) hp lt gap hw link
    (by omega) (by omega)
  refine ⟨w-a,by omega,w-b,by omega,w-c,by omega,?_⟩
  rw [Nat.mul_sub,Nat.mul_sub]
  have := Nat.mul_le_mul_left p hb
  have := Nat.mul_le_mul_left q hc
  omega

private def Test (m w p q : ℕ) :=
  q-p ≤ w+1 ∧ ∃ h : ℕ, 2*h ≤ m ∧ h ≤ w ∧ p ≤ w+1+h*(q-p) ∧
    m*p+2*p*h ≤ w*(1+p+q)+1 ∧ p*q+2*p*h ≤ w*(1+p+q)+m*p+1

private theorem pairBand {m A w p q : ℕ} (hm : 0 < m) (b : Band m A w)
    (hp : p.Prime) (hq : q.Prime) (lt : p < q) (fp : ¬p ∣ m) (fq : ¬q ∣ m*p)
    (test : Test m w p q) : ∃ L, Band (m*p*q) L (w*((p+1)*(q+1))) := by
  obtain ⟨gap,h,half,hw,link,first,last⟩ := test
  let B := w*(1+p+q)-2*p*h
  have cut : 2*p*h ≤ m*p := by
    rw [show 2*p*h = 2*h*p by ring]
    exact Nat.mul_le_mul_right p half
  have pos := Nat.mul_pos hm hp.pos
  have eq : B+2*p*h = w*(1+p+q) := by unfold B; omega
  refine ⟨A*((p+1)*(q+1))+p*h, ?_⟩
  intro z hz
  rw [show w*((p+1)*(q+1)) = w*(1+p+q)+p*q*w by ring] at hz
  obtain ⟨x,hx,d,hd,e⟩ := digits (v:=w) (Nat.mul_pos hp.pos hq.pos)
    (show p*q ≤ B+m*p+1 by omega) (show z ≤ B+m*p+p*q*w by omega)
  obtain ⟨y,hy,r,hr,f⟩ := digits (v:=1) pos (show m*p ≤ B+1 by omega)
    (show x ≤ B+m*p*1 by omega)
  obtain ⟨a,ha,u,hu,c,hc,g⟩ := triangle (z:=p*h+y) hp.pos lt gap hw link
    (by omega) (by rw [show 2*p*h = p*h+p*h by ring] at eq; omega)
  have lhs := layers hp fp (full (b a ha)) (b u hu)
  have rhs := layers hp fp (full (b c hc)) (b d hd)
  have result := layers hq fq (reserve pos lhs hr) rhs
  rw [e,f,show A*((p+1)*(q+1))+p*h+(y+m*p*r+p*q*d) =
      A*((p+1)*(q+1))+(p*h+y)+m*p*r+p*q*d by ring,g]
  convert result using 1
  ring


-- The relative loss in the product of r/(r+1) is at most t/p.
private theorem loss {xs : List ℕ} {p : ℕ} (low : ∀ r ∈ xs, p ≤ r) :
    p * wt xs ≤ p * xs.prod + xs.length * wt xs := by
  induction xs with
  | nil => simp [wt]
  | cons r rs ih =>
    have pr := low r (by simp)
    have tail := ih fun x h => low x (by simp [h])
    have h := Nat.mul_le_mul_left r tail
    have e := Nat.mul_le_mul_right (wt rs) pr
    rw [show wt (r::rs) = (r+1)*wt rs by rfl, List.prod_cons, List.length_cons]
    linarith only [h,e,Nat.zero_le (rs.length * wt rs),Nat.zero_le (wt rs)]

private theorem limitPrime {xs : List ℕ} {m s p : ℕ} (pos : 0 < p)
    (low : ∀ r ∈ xs, p ≤ r) (small : s ≤ 2*m) (rich : 2*m*xs.prod < s*wt xs) :
    p*(2*m-s) < 2*m*xs.length := by
  have h := Nat.mul_le_mul_left (2*m) (loss low)
  have g := Nat.mul_lt_mul_of_pos_left rich pos
  apply Nat.lt_of_mul_lt_mul_left (a:=wt xs)
  have e := Nat.sub_add_cancel small
  linarith only [h,g,congrArg (fun v => p*v*wt xs) e]

private theorem force {m D p t : ℕ} (big : 7*m < 10*p)
    (lim : p*D < 2*m*t) : 7*D < 20*t := by
  apply Nat.lt_of_mul_lt_mul_left (a:=m)
  linarith only [Nat.mul_le_mul_right D big.le,lim]

private theorem threeTest {m w p q : ℕ} (hm : 1155 ≤ m) (wide : 7*m ≤ 10*w)
    (large : w+1 < p) (gap : p+2 ≤ q) (pm : p < m)
    (lim : q*(6*p-2*m) < 4*m*p) : Test m w p q := by
  have qm : 11*q < 14*m := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    rw [Nat.mul_sub] at lim
    have z := Nat.mul_le_mul_left q (show 2*m ≤ 6*p by omega)
    have le : q*(6*p) < 4*m*p+q*(2*m) := by omega
    linarith only [le,Nat.mul_le_mul_left q (show 7*m ≤ 10*p by omega)]
  let h := (4*m+24)/25
  have hh : 4*m ≤ 25*h ∧ 200*h ≤ 33*m := by unfold h; omega
  refine ⟨by omega,h,by omega,by omega,?_,?_,?_⟩
  · have := Nat.mul_le_mul_left h (show 2 ≤ q-p by omega)
    omega
  · linarith only [Nat.mul_le_mul_left p (show m+2*h ≤ 2*w by omega),
      Nat.mul_le_mul_left w (show p ≤ q by omega), Nat.zero_le w]
  · linarith only [Nat.mul_le_mul_left p (show q+2*h ≤ 2*w+m by omega),
      Nat.mul_le_mul_left w (show p ≤ q by omega), Nat.zero_le w]


private def rows : List (List ℕ) :=
  [[3,5,7,11],[3,5,7,13],[3,5,7,17],[3,5,7,19],[3,5,7,23],[3,5,7,29],
      [3,5,7,31],[3,5,7,37],[3,5,7,41],[3,5,7,43],[3,5,7,47],[3,5,7,53],
      [3,5,11,13],[3,5,11,17],[3,5,11,19],[3,5,11,23],[3,5,11,29],[3,5,11,31],
      [3,5,13,17],[3,5,13,19],[3,5,13,23],[3,5,13,29],[3,5,17,19,23],[3,5,17,19,29],
      [3,5,17,19,31],[3,5,17,23],[3,5,19,23,29],[3,7,11,13],[3,7,11,17],[3,7,11,19],
      [3,7,13,17],[3,7,13,19,23]]

private def special : List ℕ := [5,7,11,13,17,19,23,29,31]

private def Start (x : List ℕ) := ∃ a ∈ rows, ∃ ys, x = a ++ ys

private def Steps : ℕ → List ℕ → Prop
  | _, [] => True
  | b, p::ps => p.Prime ∧ b ≤ p ∧ Steps (p+1) ps

-- A short certificate for gaps between consecutive primes.
private def skipTo (b c : ℕ) : Bool :=
  (List.range (c-b)).all fun i =>
    [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47].any fun d =>
      decide (d ∣ b+i ∧ d ≠ 1 ∧ d ≠ b+i)

private theorem jump {b c p : ℕ} (h : skipTo b c) (hp : p.Prime) (lo : b ≤ p) :
    c ≤ p := by
  by_contra! l
  have e := List.all_eq_true.mp h (p-b) (List.mem_range.mpr (by omega))
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp e
  rw [Nat.add_sub_of_le lo] at hd
  obtain ⟨dv,n1,np⟩ := of_decide_eq_true hd
  exact Nat.not_prime_of_dvd_of_ne dv n1 np hp

private def floors : ℕ → List ℕ → Bool
  | _, [] => true
  | b, p::ps => decide (0 < p) && skipTo b p && floors (p+1) ps

private theorem wt_le (xs : List ℕ) : xs.prod ≤ wt xs := by
  induction xs with
  | nil => exact le_rfl
  | cons p ps ih => exact Nat.mul_le_mul (Nat.le_succ p) ih

private theorem lowerFactor {m s p q : ℕ} (qp : q ≤ p) (pos : 0 < p)
    (rich : 2*m*p < s*(p+1)) : 2*m*q < s*(q+1) := by
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  have sp : 0 < s := Nat.pos_of_mul_pos_right (by omega : 0 < s*(p+1))
  by_cases h : q = 0
  · subst q; simp [Nat.mul_pos pos sp]
  linarith only [Nat.mul_lt_mul_of_pos_left rich (Nat.pos_of_ne_zero h),Nat.mul_le_mul_left s qp]

private theorem best {b m s : ℕ} {xs ys : List ℕ} (st : Steps b xs)
    (len : xs.length ≤ ys.length) (fl : floors b ys)
    (rich : 2*m*xs.prod < s*wt xs) : 2*m*ys.prod < s*wt ys := by
  induction ys generalizing b xs m s with
  | nil =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
    subst xs; exact rich
  | cons q qs ih =>
    simp only [floors,Bool.and_eq_true,decide_eq_true_eq] at fl
    obtain ⟨⟨pos,h⟩,f⟩ := fl
    cases xs with
    | nil =>
      change 2*m*1 < s*1 at rich
      have pw : 0 < (q::qs).prod := by
        have aux : ∀ (b : ℕ) (l : List ℕ), floors b l → 0 < l.prod := by
          intro b l
          induction l generalizing b with
          | nil => intro; decide
          | cons a l ih =>
            simp only [floors,Bool.and_eq_true,decide_eq_true_eq]
            exact fun t => Nat.mul_pos t.1.1 (ih _ t.2)
        exact Nat.mul_pos pos (aux _ _ f)
      exact (Nat.mul_lt_mul_of_pos_right (by omega : 2*m < s) pw).trans_le
        (Nat.mul_le_mul_left s (wt_le _))
    | cons p ps =>
      obtain ⟨hp,lo,tail⟩ := st
      have qp := jump h hp lo
      have next : Steps (q+1) ps := by
        cases ps with
        | nil => trivial
        | cons r rs => exact ⟨tail.1,le_trans (Nat.succ_le_succ qp) tail.2.1,tail.2.2⟩
      have e := lowerFactor (m:=m*ps.prod) (s:=s*wt ps) qp hp.pos (by
        change 2*m*(p*ps.prod) < s*((p+1)*wt ps) at rich
        linarith only [rich])
      have r := ih (m:=m*q) (s:=s*(q+1)) next (by simpa using len) f (by linarith only [e])
      change 2*m*(q*qs.prod) < s*((q+1)*wt qs)
      linarith only [r]

-- Search only until a row is reached. The last branch at each node
-- bounds every completion by the smallest available primes.
private def Node (x : List ℕ) (b : ℕ) :=
  ∀ xs, Steps b xs → x.length + xs.length ≤ 9 →
    2*x.prod*xs.prod < wt x*wt xs → Start (x++xs) ∨ x++xs = special

private theorem stop (x : List ℕ) (b : ℕ) (ys : List ℕ) (len : x.length+ys.length = 9)
    (f : floors b ys) (h : wt x*wt ys ≤ 2*x.prod*ys.prod) : Node x b := by
  intro xs st l r
  exact False.elim (not_lt.mpr h (best st (by omega) f r))

private theorem branch {x : List ℕ} {b : ℕ} (q : ℕ) (h : skipTo b q)
    (takeQ : Node (x++[q]) (q+1)) (skipQ : Node x (q+1)) : Node x b := by
  intro xs st len rich
  cases xs with
  | nil => exact skipQ [] trivial len rich
  | cons p ps =>
    obtain ⟨hp,lo,tail⟩ := st
    have qp := jump h hp lo
    by_cases eq : q = p
    · subst p
      rw [show x++q::ps = (x++[q])++ps by simp]
      apply takeQ ps tail
      · simp only [List.length_append,List.length_cons,List.length_nil] at *
        omega
      · rw [List.prod_append,show wt (x++[q]) = wt x*(q+1) by simp [wt]]
        change 2*x.prod*(q*ps.prod) < wt x*((q+1)*wt ps) at rich
        rw [List.prod_singleton]
        linarith only [rich]
    exact skipQ _ ⟨hp,by omega,tail⟩ len rich

private theorem leaf {x : List ℕ} {b : ℕ} (h : x ∈ rows) : Node x b :=
  fun xs _ _ _ => Or.inl ⟨x,h,xs,rfl⟩

private theorem leafFive : Node special 32 := by
  intro xs _ len _
  have e : xs = [] := List.eq_nil_of_length_eq_zero (by change 9+xs.length ≤ 9 at len; omega)
  exact Or.inr (by simp [e])


private theorem node5_7_11_13_17_19_23_29 : Node [5,7,11,13,17,19,23,29] 30 := by
  refine branch 31 (by decide +kernel) ?_ ?_
  · exact leafFive
  exact stop _ _ [37] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node5_7_11_13_17_19_23 : Node [5,7,11,13,17,19,23] 24 := by
  refine branch 29 (by decide +kernel) ?_ ?_
  · exact node5_7_11_13_17_19_23_29
  exact stop _ _ [31,37] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node5_7_11_13_17_19 : Node [5,7,11,13,17,19] 20 := by
  refine branch 23 (by decide +kernel) ?_ ?_
  · exact node5_7_11_13_17_19_23
  exact stop _ _ [29,31,37] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node5_7_11_13_17 : Node [5,7,11,13,17] 18 := by
  refine branch 19 (by decide +kernel) ?_ ?_
  · exact node5_7_11_13_17_19
  exact stop _ _ [23,29,31,37] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node5_7_11_13 : Node [5,7,11,13] 14 := by
  refine branch 17 (by decide +kernel) ?_ ?_
  · exact node5_7_11_13_17
  exact stop _ _ [19,23,29,31,37] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node3_5_7 : Node [3,5,7] 8 := by
  refine branch 11 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 13 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 17 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 19 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 23 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 29 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 31 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 37 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 41 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 43 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 47 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 53 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  exact stop _ _ [59,61,67,71,73,79] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node3_5_11 : Node [3,5,11] 12 := by
  refine branch 13 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 17 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 19 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 23 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 29 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 31 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  exact stop _ _ [37,41,43,47,53,59] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node3_5_13 : Node [3,5,13] 14 := by
  refine branch 17 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 19 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 23 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 29 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  exact stop _ _ [31,37,41,43,47,53] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node3_5_17_19 : Node [3,5,17,19] 20 := by
  refine branch 23 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 29 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 31 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  exact stop _ _ [37,41,43,47,53] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node3_5_17 : Node [3,5,17] 18 := by
  refine branch 19 (by decide +kernel) ?_ ?_
  · exact node3_5_17_19
  refine branch 23 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  exact stop _ _ [29,31,37,41,43,47] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node3_5_19_23 : Node [3,5,19,23] 24 := by
  refine branch 29 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  exact stop _ _ [31,37,41,43,47] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node3_5_19 : Node [3,5,19] 20 := by
  refine branch 23 (by decide +kernel) ?_ ?_
  · exact node3_5_19_23
  exact stop _ _ [29,31,37,41,43,47] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node3_5 : Node [3,5] 6 := by
  refine branch 7 (by decide +kernel) ?_ ?_
  · exact node3_5_7
  refine branch 11 (by decide +kernel) ?_ ?_
  · exact node3_5_11
  refine branch 13 (by decide +kernel) ?_ ?_
  · exact node3_5_13
  refine branch 17 (by decide +kernel) ?_ ?_
  · exact node3_5_17
  refine branch 19 (by decide +kernel) ?_ ?_
  · exact node3_5_19
  exact stop _ _ [23,29,31,37,41,43,47] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node3_7_11 : Node [3,7,11] 12 := by
  refine branch 13 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 17 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 19 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  exact stop _ _ [23,29,31,37,41,43] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node3_7_13_19 : Node [3,7,13,19] 20 := by
  refine branch 23 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  exact stop _ _ [29,31,37,41,43] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node3_7_13 : Node [3,7,13] 14 := by
  refine branch 17 (by decide +kernel) ?_ ?_
  · exact leaf (by decide +kernel)
  refine branch 19 (by decide +kernel) ?_ ?_
  · exact node3_7_13_19
  exact stop _ _ [23,29,31,37,41,43] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node3_7 : Node [3,7] 8 := by
  refine branch 11 (by decide +kernel) ?_ ?_
  · exact node3_7_11
  refine branch 13 (by decide +kernel) ?_ ?_
  · exact node3_7_13
  exact stop _ _ [17,19,23,29,31,37,41] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node3 : Node [3] 4 := by
  refine branch 5 (by decide +kernel) ?_ ?_
  · exact node3_5
  refine branch 7 (by decide +kernel) ?_ ?_
  · exact node3_7
  exact stop _ _ [11,13,17,19,23,29,31,37] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node5_7_11 : Node [5,7,11] 12 := by
  refine branch 13 (by decide +kernel) ?_ ?_
  · exact node5_7_11_13
  exact stop _ _ [17,19,23,29,31,37] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node5_7 : Node [5,7] 8 := by
  refine branch 11 (by decide +kernel) ?_ ?_
  · exact node5_7_11
  exact stop _ _ [13,17,19,23,29,31,37] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node5 : Node [5] 6 := by
  refine branch 7 (by decide +kernel) ?_ ?_
  · exact node5_7
  exact stop _ _ [11,13,17,19,23,29,31,37] (by decide) (by decide +kernel) (by decide +kernel)

private theorem node : Node [] 3 := by
  refine branch 3 (by decide +kernel) ?_ ?_
  · exact node3
  refine branch 5 (by decide +kernel) ?_ ?_
  · exact node5
  exact stop _ _ [7,11,13,17,19,23,29,31,37] (by decide) (by decide +kernel) (by decide +kernel)

private theorem band1155 : Band 1155 3 1143 :=
  certify [1,3,5,7,11,15,21,33,35,55,77,105,165,231,385] (by decide) (by decide) (by decide +kernel)

private theorem band1365 : Band 1365 3 1317 :=
  certify [1,3,5,7,13,15,21,35,39,65,91,105,195,273,455] (by decide) (by decide) (by decide +kernel)

private theorem band1785 : Band 1785 15 1641 :=
  certify [1,3,5,7,15,17,21,35,51,85,105,119,255,357,595] (by decide) (by decide) (by decide +kernel)

private theorem band1995 : Band 1995 18 1809 :=
  certify [1,3,5,7,15,19,21,35,57,95,105,133,285,399,665] (by decide) (by decide) (by decide +kernel)

private theorem band2415 : Band 2415 18 2157 :=
  certify [1,3,5,7,15,21,23,35,69,105,115,161,345,483,805] (by decide) (by decide) (by decide +kernel)

private theorem band3045 : Band 3045 18 2679 :=
  certify [1,3,5,7,15,21,29,35,87,105,145,203,435,609,1015] (by decide) (by decide) (by decide +kernel)

private theorem band3255 : Band 3255 18 2853 :=
  certify [1,3,5,7,15,21,31,35,93,105,155,217,465,651,1085] (by decide) (by decide) (by decide +kernel)

private theorem band3885 : Band 3885 108 3195 :=
  certify [1,3,5,7,15,21,35,37,105,111,185,259,555,777,1295] (by decide) (by decide) (by decide +kernel)

private theorem band4305 : Band 4305 18 3723 :=
  certify [1,3,5,7,15,21,35,41,105,123,205,287,615,861,1435] (by decide) (by decide) (by decide +kernel)

private theorem band4515 : Band 4515 18 3897 :=
  certify [1,3,5,7,15,21,35,43,105,129,215,301,645,903,1505] (by decide) (by decide) (by decide +kernel)

private theorem band4935 : Band 4935 18 4245 :=
  certify [1,3,5,7,15,21,35,47,105,141,235,329,705,987,1645] (by decide) (by decide) (by decide +kernel)

private theorem band5565 : Band 5565 71 4661 :=
  certify [1,3,5,7,15,21,35,53,105,159,265,371,795,1113,1855] (by decide) (by decide) (by decide +kernel)

private theorem band2145 : Band 2145 11 1865 :=
  certify [1,3,5,11,13,15,33,39,55,65,143,165,195,429,715] (by decide) (by decide) (by decide +kernel)

private theorem band2805 : Band 2805 14 2351 :=
  certify [1,3,5,11,15,17,33,51,55,85,165,187,255,561,935] (by decide) (by decide) (by decide +kernel)

private theorem band3135 : Band 3135 14 2597 :=
  certify [1,3,5,11,15,19,33,55,57,95,165,209,285,627,1045] (by decide) (by decide) (by decide +kernel)

private theorem band3795 : Band 3795 26 3065 :=
  certify [1,3,5,11,15,23,33,55,69,115,165,253,345,759,1265] (by decide) (by decide) (by decide +kernel)

private theorem band4785 : Band 4785 29 3797 :=
  certify [1,3,5,11,15,29,33,55,87,145,165,319,435,957,1595] (by decide) (by decide) (by decide +kernel)

private theorem band5115 : Band 5115 78 3945 :=
  certify [1,3,5,11,15,31,33,55,93,155,165,341,465,1023,1705] (by decide) (by decide) (by decide +kernel)

private theorem band3315 : Band 3315 28 2677 :=
  certify [1,3,5,13,15,17,39,51,65,85,195,221,255,663,1105] (by decide) (by decide) (by decide +kernel)

private theorem band3705 : Band 3705 50 2915 :=
  certify [1,3,5,13,15,19,39,57,65,95,195,247,285,741,1235] (by decide) (by decide) (by decide +kernel)

private theorem band4485 : Band 4485 65 3449 :=
  certify [1,3,5,13,15,23,39,65,69,115,195,299,345,897,1495] (by decide) (by decide) (by decide +kernel)

private theorem band5655 : Band 5655 65 4295 :=
  certify [1,3,5,13,15,29,39,65,87,145,195,377,435,1131,1885] (by decide) (by decide) (by decide +kernel)

private theorem band111435 : Band 111435 54 95817 :=
  certify [1,3,5,15,17,19,23,51,57,69,85,95,115,255,285,323,345,391,437,969,1173,1311,1615,1955,2185,4845,5865,6555,7429,22287,37145] (by decide) (by decide) (by decide +kernel)

private theorem band140505 : Band 140505 32 118631 :=
  certify [1,3,5,15,17,19,29,51,57,85,87,95,145,255,285,323,435,493,551,969,1479,1615,1653,2465,2755,4845,7395,8265,9367,28101,46835] (by decide) (by decide) (by decide +kernel)

private theorem band150195 : Band 150195 31 126223 :=
  certify [1,3,5,15,17,19,31,51,57,85,93,95,155,255,285,323,465,527,589,969,1581,1615,1767,2635,2945,4845,7905,8835,10013,30039,50065] (by decide) (by decide) (by decide +kernel)

private theorem band5865 : Band 5865 82 4339 :=
  certify [1,3,5,15,17,23,51,69,85,115,255,345,391,1173,1955] (by decide) (by decide) (by decide +kernel)

private theorem band190095 : Band 190095 60 155385 :=
  certify [1,3,5,15,19,23,29,57,69,87,95,115,145,285,345,435,437,551,667,1311,1653,2001,2185,2755,3335,6555,8265,10005,12673,38019,63365] (by decide) (by decide) (by decide +kernel)

private theorem band3003 : Band 3003 31 2311 :=
  certify [1,3,7,11,13,21,33,39,77,91,143,231,273,429,1001] (by decide) (by decide) (by decide +kernel)

private theorem band3927 : Band 3927 68 2849 :=
  certify [1,3,7,11,17,21,33,51,77,119,187,231,357,561,1309] (by decide) (by decide) (by decide +kernel)

private theorem band4389 : Band 4389 50 3191 :=
  certify [1,3,7,11,19,21,33,57,77,133,209,231,399,627,1463] (by decide) (by decide) (by decide +kernel)

private theorem band4641 : Band 4641 37 3349 :=
  certify [1,3,7,13,17,21,39,51,91,119,221,273,357,663,1547] (by decide) (by decide) (by decide +kernel)

private theorem band119301 : Band 119301 19 95701 :=
  certify [1,3,7,13,19,21,23,39,57,69,91,133,161,247,273,299,399,437,483,741,897,1311,1729,2093,3059,5187,5681,6279,9177,17043,39767] (by decide) (by decide) (by decide +kernel)

private theorem band5005 : Band 5005 58 2943 :=
  certify [1,5,7,11,13,35,55,65,77,91,143,385,455,715,1001] (by decide) (by decide) (by decide +kernel)


private def Seed (x : List ℕ) :=
  let m := x.prod
  let s := wt x
  let D := 2*m-s
  4 ≤ x.length ∧ 1155 ≤ m ∧ m%6 = 3 ∧ 12 ∣ s ∧
  (D = 6 → m = 1155 ∧ s = 2304) ∧
  (D ∣ s+6 → (s+6)/D ∣ m) ∧
  ∃ A W, Band m A W ∧ 7*m ≤ 10*W ∧ 2*A ≤ m ∧ (m = 1155 → 1143 ≤ W)

private theorem initSeed {x : List ℕ} (hx : x ∈ rows) : Seed x := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      3,1143,band1155,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      3,1317,band1365,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      15,1641,band1785,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      18,1809,band1995,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      18,2157,band2415,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      18,2679,band3045,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      18,2853,band3255,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      108,3195,band3885,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      18,3723,band4305,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      18,3897,band4515,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      18,4245,band4935,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      71,4661,band5565,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      11,1865,band2145,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      14,2351,band2805,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      14,2597,band3135,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      26,3065,band3795,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      29,3797,band4785,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      78,3945,band5115,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      28,2677,band3315,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      50,2915,band3705,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      65,3449,band4485,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      65,4295,band5655,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      54,95817,band111435,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      32,118631,band140505,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      31,126223,band150195,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      82,4339,band5865,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      60,155385,band190095,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      31,2311,band3003,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      68,2849,band3927,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      50,3191,band4389,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      37,3349,band4641,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      19,95701,band119301,by decide +kernel,by decide +kernel,by decide +kernel⟩


private def Ordered (P : List ℕ) :=
  P.Pairwise (· < ·) ∧ ∀ p ∈ P, p.Prime ∧ 3 ≤ p

private theorem stepsOf {P : List ℕ} (ord : Ordered P) {b : ℕ} (lo : ∀ p ∈ P, b ≤ p) :
    Steps b P := by
  induction P generalizing b with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨a,r⟩ := List.pairwise_cons.mp ord.1
    exact ⟨(ord.2 p (by simp)).1,lo p (by simp),
      ih ⟨r,fun q h => ord.2 q (by simp [h])⟩ a⟩

private theorem sigmaList {P : List ℕ} (ord : Ordered P) :
    wt P = (∑ d ∈ P.prod.properDivisors, d) + P.prod := by
  have f := OMA.R_mo_516513_R1.fresh_of_order (n:=1) ord.1
    (fun p h => (ord.2 p h).1) (fun p h => (ord.2 p h).1.not_dvd_one)
  have e := OMA.R_mo_516513_R1.sigma_chain f
  rw [one_mul, show ArithmeticFunction.sigma 1 1 = 1 by
    rw [ArithmeticFunction.sigma_one_apply]; decide, one_mul,
    ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at e
  exact e.symm

private theorem splitOrd {u v : List ℕ} (ord : Ordered (u++v)) :
    Ordered u ∧ Ordered v := by
  obtain ⟨l,r,_⟩ := List.pairwise_append.mp ord.1
  exact ⟨⟨l,fun p h => ord.2 p (List.mem_append_left _ h)⟩,
    ⟨r,fun p h => ord.2 p (List.mem_append_right _ h)⟩⟩

private theorem nextPrime {u ps : List ℕ} {p : ℕ} (ord : Ordered (u++p::ps)) :
    p.Prime ∧ 3 ≤ p ∧ ¬p ∣ u.prod := by
  obtain ⟨hp,lo⟩ := (splitOrd ord).2.2 p (by simp)
  have all := (List.pairwise_append.mp ord.1).2.2
  suffices aux : ∀ l : List ℕ, (∀ q ∈ l, 0 < q ∧ q < p) → ¬p ∣ l.prod by
    exact ⟨hp,lo,aux u (fun q h => ⟨((splitOrd ord).1.2 q h).1.pos,all q h p (by simp)⟩)⟩
  intro l
  induction l with
  | nil => exact fun _ => hp.not_dvd_one
  | cons q qs ih =>
    intro h dvd
    obtain ⟨pos,lt⟩ := h q (by simp)
    rcases hp.dvd_mul.mp dvd with d|d
    · exact (not_le.mpr lt) (Nat.le_of_dvd pos d)
    exact ih (fun r hr => h r (by simp [hr])) d

private theorem wt_append (x y : List ℕ) : wt (x++y) = wt x * wt y := by
  simp [wt]

private def DataOK (P : List ℕ) :=
  Ordered P ∧ 2*P.prod < wt P ∧
    ∀ u p ps, P = u++p::ps → wt u ≤ 2*u.prod

private theorem facts {P : List ℕ} (ord : Ordered P) (ab : IsAbundant P.prod)
    (prim : ∀ d ∈ P.prod.properDivisors, ¬ IsAbundant d) : DataOK P := by
  refine ⟨ord,by rw [sigmaList ord]; unfold IsAbundant at ab; omega,?_⟩
  intro u p ps e
  subst P
  obtain ⟨l,r⟩ := splitOrd ord
  have pos := List.prod_pos (s:=u) (fun p h => (l.2 p h).1.pos)
  have tail := List.prod_pos (s:=ps) (fun q h => (r.2 q (by simp [h])).1.pos)
  have lt : 1 < (p::ps).prod := by
    have := (r.2 p (by simp)).2
    rw [List.prod_cons]
    have := Nat.mul_le_mul_left p tail
    omega
  rw [List.prod_append] at prim
  have h := prim u.prod (Nat.mem_properDivisors.mpr ⟨dvd_mul_right ..,
    by simpa using Nat.mul_lt_mul_of_pos_left lt pos⟩)
  unfold IsAbundant at h
  rw [sigmaList l]
  omega

private theorem budget {P u ps : List ℕ} {p : ℕ} (ok : DataOK P) (e : P = u++p::ps) :
    p*(2*u.prod-wt u) < 2*u.prod*(p::ps).length := by
  have small := ok.2.2 u p ps e
  subst P
  have ord := (splitOrd ok.1).2
  have rich := ok.2.1
  rw [List.prod_append,wt_append,← mul_assoc] at rich
  apply limitPrime (ord.2 p (by simp)).1.pos _ small rich
  intro q h
  rcases List.mem_cons.mp h with rfl|h
  · exact le_rfl
  exact (List.pairwise_cons.mp ord.1).1 q h |>.le


-- Only 1155 can have deficiency six at a cut of length at most five.
-- An additional prime would have to equal (s+6)/D, already a divisor.
private theorem shortCut {x y : List ℕ} (hx : x ∈ rows) (ord : Ordered (x++y))
    (len : (x++y).length ≤ 5) (six : 2*(x++y).prod-wt (x++y) = 6) :
    (x++y).prod = 1155 ∧ wt (x++y) = 2304 := by
  obtain ⟨l,_,_,_,eq,div,_⟩ := initSeed hx
  cases y with
  | nil => simp only [List.append_nil] at six ⊢; exact eq six
  | cons p ps =>
    simp only [List.length_append,List.length_cons] at len
    have e : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ps
    obtain ⟨_,_,fp⟩ := nextPrime ord
    rw [List.prod_append, List.prod_singleton, wt_append,
        show wt [p] = p+1 by simp [wt]] at six
    have mul : (2*x.prod-wt x)*p = wt x+6 := by
      rw [Nat.sub_mul, mul_assoc]
      rw [mul_add, mul_one] at six
      omega
    have pos : 0 < 2*x.prod-wt x := Nat.pos_of_mul_pos_right (by omega : 0 < (2*x.prod-wt x)*p)
    have h := div ⟨p,mul.symm⟩
    rw [←mul,Nat.mul_div_cancel_left _ pos] at h
    exact False.elim (fp h)

private theorem specialGap {p q : ℕ} {ps : List ℕ} (hp : p.Prime) (large : 1144 < p)
    (st : Steps 3 (q::ps)) (len : (q::ps).length ≤ 4)
    (rich : 2*1155*(p*(q::ps).prod) < 2304*((p+1)*wt (q::ps))) :
    q-p ≤ 1144 := by
  have low := jump (b:=1145) (c:=1151) (by decide +kernel) hp large
  by_contra! gap
  have tail : Steps 2296 (q::ps) := ⟨st.1,by omega,st.2.2⟩
  have r := lowerFactor (m:=1155*(q::ps).prod) (s:=2304*wt (q::ps))
    low hp.pos (by linarith only [rich])
  have e := best (m:=1155*1151) (s:=2304*1152) (ys:=[2297,2309,2311,2333])
    tail len (by decide +kernel) (by linarith only [r])
  exact (by decide +kernel : ¬2*(1155*1151)*([2297,2309,2311,2333] : List ℕ).prod <
    2304*1152*wt [2297,2309,2311,2333]) e

private theorem specialTest {p q : ℕ} (large : 1144 < p) (diff : p+2 ≤ q)
    (gap : q-p ≤ 1144) (hi : p < 1925) (lim : q*(6*p-2304) < 9240*p) :
    Test 1155 1143 p q := by
  have qm : q ≤ 2400 := by
    by_contra! h
    have := Nat.mul_le_mul_right (6*p-2304) h.le
    omega
  refine ⟨gap,400,by decide,by decide,?_,?_,?_⟩
  · have := Nat.mul_le_mul_left 400 (show 2 ≤ q-p by omega)
    omega
  · omega
  · have := Nat.mul_le_mul_left p qm
    omega


private def Cut (P : List ℕ) :=
  10 ≤ P.length ∧ ∃ x ∈ rows, ∃ (y : List ℕ) (p q : ℕ) (rs : List ℕ),
    P = (x++y)++p::q::rs ∧
    let m := (x++y).prod
    let D := 2*m-wt (x++y)
    let w := (7*m+9)/10
    let t := rs.length+2
    4 ≤ t ∧ w+1 < p ∧ D%12 = 6 ∧ p*D < 2*m*t ∧ 7*D < 20*t ∧ ¬Test m w p q

private theorem nextBudget {P u rs : List ℕ} {p q : ℕ} (ok : DataOK P)
    (e : P = u++p::q::rs) (six : 2*u.prod-wt u = 6) :
    q*(6*p-wt u) < 2*(u.prod*p)*(rs.length+1) := by
  have h := budget (u:=u++[p]) (p:=q) (ps:=rs) ok (by simpa using e)
  rw [List.prod_append,List.prod_singleton,wt_append,show wt [p] = p+1 by simp [wt],
    List.length_cons] at h
  have z : 2*(u.prod*p)-wt u*(p+1) = 6*p-wt u := by
    rw [← Nat.mul_assoc, mul_add, mul_one, ← Nat.sub_sub, ← Nat.sub_mul, six]
  rwa [z] at h

private theorem pickPair {P u rs : List ℕ} {p q W : ℕ} (ok : DataOK P) (nc : ¬ Cut P)
    (e : P = u++p::q::rs) (start : Start u) (hm : 1155 ≤ u.prod)
    (wide : 7*u.prod ≤ 10*W) (extra : u.prod = 1155 → 1143 ≤ W)
    (large : W+1 < p) (diff : p+2 ≤ q) (modD : (2*u.prod-wt u)%12 = 6)
    (low : 7*(2*u.prod-wt u) < 20*(rs.length+2)) :
    ∃ w ≤ W, 7*u.prod ≤ 10*w ∧ Test u.prod w p q := by
  have hi := budget ok e
  simp only [List.length_cons] at hi
  let w := (7*u.prod+9)/10
  have ww : w ≤ W ∧ 7*u.prod ≤ 10*w := by unfold w; omega
  have ord : Ordered (u++p::q::rs) := e ▸ ok.1
  obtain ⟨x,hx,y,rfl⟩ := start
  by_cases l : rs.length+2 = 3
  · have six : 2*(x++y).prod-wt (x++y) = 6 := by omega
    rw [six,l] at hi
    refine ⟨w,ww.1,ww.2,threeTest hm ww.2 (by omega) diff (by omega) ?_⟩
    have h := nextBudget ok e six
    have le := Nat.mul_le_mul_left q
      (show 6*p-2*(x++y).prod ≤ 6*p-wt (x++y) by omega)
    rw [show rs.length+1 = 2 by omega] at h
    linarith only [le,h]
  by_cases k : 10 ≤ P.length
  · refine ⟨w,ww.1,ww.2,?_⟩
    by_contra bad
    exact nc ⟨k,x,hx,y,p,q,rs,e,by omega,by change w+1 < p; omega,modD,hi,low,bad⟩
  have len := congrArg List.length e
  simp only [List.length_append,List.length_cons] at len
  have lx : 4 ≤ x.length := (initSeed hx).1
  have six : 2*(x++y).prod-wt (x++y) = 6 := by omega
  obtain ⟨m,s⟩ := shortCut hx (splitOrd ord).1 (by rw [List.length_append]; omega) six
  have qw := nextBudget ok e six
  rw [six,m] at hi
  rw [s,m] at qw
  have bound := Nat.mul_le_mul_left (2*(1155*p)) (show rs.length+1 ≤ 4 by omega)
  have b := Nat.mul_le_mul_left (2*1155) (show rs.length+2 ≤ 5 by omega)
  have big : 1144 < p := by have := extra m; omega
  rw [m]
  refine ⟨1143, extra m, by decide, specialTest big diff ?_ (by omega) (by omega)⟩
  have tail := (splitOrd ord).2
  have sub : Ordered (q::rs) :=
    ⟨(List.pairwise_cons.mp tail.1).2,fun a ha => tail.2 a (by simp [ha])⟩
  apply specialGap (tail.2 p (by simp)).1 big (stepsOf sub (fun r h => (sub.2 r h).2))
    (by rw [List.length_cons]; omega)
  have rich := ok.2.1
  rw [e,List.prod_append,wt_append,m,s,← Nat.mul_assoc] at rich
  exact rich


private theorem lowerBound {u : List ℕ} {A W : ℕ} (ord : Ordered u)
    (small : wt u ≤ 2*u.prod) (band : Band u.prod A W) (wide : 7*u.prod ≤ 10*W) :
    10*A ≤ 3*u.prod := by
  obtain ⟨s,hs,e⟩ := band W le_rfl
  have h : (∑ d ∈ s, d) ≤ ∑ d ∈ u.prod.properDivisors, d :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => Nat.zero_le i)
  rw [sigmaList ord] at small
  omega

private theorem grow {u : List ℕ} {p : ℕ} (start : Start u)
    (hm : 1155 ≤ u.prod) (md : u.prod%6 = 3) (dv : 12 ∣ wt u)
    (hp : p.Prime) (lo : 3 ≤ p) :
    Start (u++[p]) ∧ 1155 < (u++[p]).prod ∧ (u++[p]).prod%6 = 3 ∧ 12 ∣ wt (u++[p]) := by
  obtain ⟨x,hx,y,rfl⟩ := start
  rw [List.prod_append,List.prod_singleton,wt_append]
  refine ⟨⟨x,hx,y++[p],List.append_assoc ..⟩,?_,?_,dvd_mul_of_dvd_left dv _⟩
  · have := Nat.mul_le_mul_left (x++y).prod lo
    omega
  · obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    rw [hk, Nat.mul_add, mul_one, show (x++y).prod*(2*k) = 2*((x++y).prod*k) by ring]
    have e : 3 ∣ (x++y).prod := by omega
    obtain ⟨a,ha⟩ := dvd_mul_of_dvd_left e k
    rw [ha]
    omega

private def Goal (n : ℕ) := ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n+1)/2

private theorem finish {m A W : ℕ} (band : Band m A W) (lo : 2*A ≤ m)
    (hi : (m+1)/2 ≤ A+W) : Goal m := by
  have h := full (band ((m+1)/2-A) (by omega))
  rw [Nat.add_sub_of_le (by omega : A ≤ (m+1)/2)] at h
  exact h

private theorem walk {P : List ℕ} (ok : DataOK P) (nc : ¬Cut P)
    (k : ℕ) (u xs : List ℕ) (len : xs.length = k) (e : P = u++xs)
    (start : Start u) (hm : 1155 ≤ u.prod) (md : u.prod%6 = 3) (dv : 12 ∣ wt u)
    (A W : ℕ) (b : Band u.prod A W) (wide : 7*u.prod ≤ 10*W)
    (extra : u.prod = 1155 → 1143 ≤ W) (lo : xs = [] → 2*A ≤ u.prod) : Goal P.prod := by
  induction k using Nat.strong_induction_on generalizing u xs A W with
  | h k ih =>
    cases xs with
    | nil =>
      rw [e,List.append_nil]
      exact finish b (lo rfl) (by omega)
    | cons p ps =>
      have ord : Ordered (u++p::ps) := e ▸ ok.1
      obtain ⟨hp,lp,fp⟩ := nextPrime ord
      obtain ⟨st,mt,dt,vt⟩ := grow start hm md dv hp lp
      have sm := ok.2.2 u p ps e
      by_cases link : p ≤ W+1
      · have low := lowerBound (splitOrd ord).1 sm b wide
        refine ih ps.length (by simp only [List.length_cons] at len; omega)
          (u++[p]) ps rfl (by simpa using e) st mt.le dt vt
          (A*(p+1)) (W*(p+1)) ?_ ?_ (by omega) ?_
        · rw [List.prod_append,List.prod_singleton]
          exact single b hp fp link
        · rw [List.prod_append,List.prod_singleton]
          linarith only [Nat.mul_le_mul_right p wide,Nat.zero_le W]
        · intro _
          rw [List.prod_append,List.prod_singleton]
          linarith only [Nat.mul_le_mul_right p low,Nat.mul_le_mul_left u.prod lp,low]
      have modD : (2*u.prod-wt u)%12 = 6 := by omega
      have low := force (show 7*u.prod < 10*p by omega) (budget ok e)
      cases ps with
      | nil => simp only [List.length_cons,List.length_nil] at low; omega
      | cons q rs =>
        have eq : P = (u++[p])++q::rs := by simpa using e
        obtain ⟨hq,lq,fq⟩ := nextPrime (show Ordered ((u++[p])++q::rs) from eq ▸ ok.1)
        have lt := (List.pairwise_cons.mp (splitOrd ord).2.1).1 q (by simp)
        have diff : p+2 ≤ q := by
          obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
          obtain ⟨c,hc⟩ := hq.odd_of_ne_two (by omega)
          omega
        obtain ⟨w,ww,hw,test⟩ := pickPair ok nc e start hm wide extra (by omega) diff modD low
        rw [List.prod_append,List.prod_singleton] at fq
        obtain ⟨L,hL⟩ := pairBand (by omega : 0 < u.prod)
          (show Band u.prod A w from fun i hi => b i (hi.trans ww)) hp hq lt fp fq test
        obtain ⟨s2,m2,d2,v2⟩ := grow st mt.le dt vt hq lq
        refine ih rs.length (by simp only [List.length_cons] at len; omega)
          ((u++[p])++[q]) rs rfl (by simpa using eq) s2 m2.le d2 v2 L
          (w*((p+1)*(q+1))) ?_ ?_ (by omega) ?_
        · simpa only [List.prod_append,List.prod_singleton] using hL
        · simp only [List.prod_append,List.prod_singleton]
          have h := Nat.mul_le_mul hw (Nat.mul_le_mul (Nat.le_succ p) (Nat.le_succ q))
          linarith only [h]
        · intro empty
          subst rs
          simp only [List.length_cons,List.length_nil] at low
          omega


private theorem seeded {P : List ℕ} (ok : DataOK P) (nc : ¬ Cut P)
    (start : Start P) : Goal P.prod := by
  obtain ⟨x,hx,xs,e⟩ := start
  obtain ⟨_,hm,md,dv,_,_,A,W,b,wide,lo,extra⟩ := initSeed hx
  exact walk ok nc xs.length x xs rfl e ⟨x,hx,[],by simp⟩ hm md dv A W b wide extra
    (fun _ => lo)

private theorem fiveCase : Goal special.prod := by
  have a := single band5005 (by decide : Nat.Prime 17) (by decide) (by decide)
  have b := single a (by decide : Nat.Prime 19) (by decide) (by decide)
  have c := single b (by decide : Nat.Prime 23) (by decide) (by decide)
  have d := single c (by decide : Nat.Prime 29) (by decide) (by decide)
  have e := single d (by decide : Nat.Prime 31) (by decide) (by decide)
  exact finish e (by decide) (by decide)

private theorem factorData {n : ℕ} (sq : Squarefree n) (odd : Odd n)
    (ab : IsAbundant n) (prim : ∀ d ∈ n.properDivisors, ¬ IsAbundant d) :
    DataOK n.primeFactorsList := by
  have nz := sq.ne_zero
  have eq := Nat.prod_primeFactorsList nz
  apply facts _ (by rwa [eq]) (by rwa [eq])
  constructor
  · have nd := (Nat.squarefree_iff_nodup_primeFactorsList nz).mp sq
    exact (List.pairwise_and_iff.mpr ⟨(Nat.primeFactorsList_sorted n).pairwise,
      show n.primeFactorsList.Pairwise (· ≠ ·) from nd⟩).imp
        (fun h => lt_of_le_of_ne h.1 h.2)
  intro p hp
  have pr := Nat.prime_of_mem_primeFactorsList hp
  refine ⟨pr,?_⟩
  have dv := List.dvd_prod hp
  rw [eq] at dv
  have := pr.two_le
  have ho := Nat.odd_iff.mp odd
  by_contra! l
  have e : p = 2 := by omega
  rw [e] at dv
  omega

-- No exclusion of the parent's growth family is needed here.
private theorem atMostNine {n : ℕ} (sq : Squarefree n) (odd : Odd n)
    (ab : IsAbundant n) (prim : ∀ d ∈ n.properDivisors, ¬ IsAbundant d)
    (len : n.primeFactorsList.length ≤ 9) : Goal n := by
  have ok := factorData sq odd ab prim
  have st := stepsOf ok.1 (b:=3) (fun p h => (ok.1.2 p h).2)
  have c := node _ st (by simpa using len) (by
    simpa only [List.prod_nil,show wt [] = 1 by rfl,mul_one,one_mul] using ok.2.1)
  rw [List.nil_append] at c
  suffices Goal n.primeFactorsList.prod by rwa [Nat.prod_primeFactorsList sq.ne_zero] at this
  rcases c with h|h
  · exact seeded ok (fun cut => by have := cut.1; omega) h
  rw [h]
  exact fiveCase


/-- At least ten prime factors, with no listed initial segment. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → ¬ (∃ ps : List ℕ, ps.Pairwise (· < ·) ∧ (∀ p ∈ ps, p.Prime ∧ 7 < p) ∧
        (ps.foldr (fun (p : ℕ) rest x => p≤51*x+1 ∧ rest (x*(p+1))) (fun _ : ℕ => True)) 1 ∧
        n = 105*ps.prod) →
    Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    10 ≤ n.primeFactorsList.length →
    ¬ (∃ x ∈ [[3,5,7,11],[3,5,7,13],[3,5,7,17],[3,5,7,19],[3,5,7,23],[3,5,7,29],
      [3,5,7,31],[3,5,7,37],[3,5,7,41],[3,5,7,43],[3,5,7,47],[3,5,7,53],
      [3,5,11,13],[3,5,11,17],[3,5,11,19],[3,5,11,23],[3,5,11,29],[3,5,11,31],
      [3,5,13,17],[3,5,13,19],[3,5,13,23],[3,5,13,29],[3,5,17,19,23],[3,5,17,19,29],
      [3,5,17,19,31],[3,5,17,23],[3,5,19,23,29],[3,7,11,13],[3,7,11,17],[3,7,11,19],
      [3,7,13,17],[3,7,13,19,23]], ∃ ys, n.primeFactorsList = x ++ ys) →
    (∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n+1)/2)

/-- A seeded input with a cut at which both interval extensions fail. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → ¬ (∃ ps : List ℕ, ps.Pairwise (· < ·) ∧ (∀ p ∈ ps, p.Prime ∧ 7 < p) ∧
        (ps.foldr (fun (p : ℕ) rest x => p≤51*x+1 ∧ rest (x*(p+1))) (fun _ : ℕ => True)) 1 ∧
        n = 105*ps.prod) →
    Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    10 ≤ n.primeFactorsList.length →
    (∃ x ∈ [[3,5,7,11],[3,5,7,13],[3,5,7,17],[3,5,7,19],[3,5,7,23],[3,5,7,29],
      [3,5,7,31],[3,5,7,37],[3,5,7,41],[3,5,7,43],[3,5,7,47],[3,5,7,53],
      [3,5,11,13],[3,5,11,17],[3,5,11,19],[3,5,11,23],[3,5,11,29],[3,5,11,31],
      [3,5,13,17],[3,5,13,19],[3,5,13,23],[3,5,13,29],[3,5,17,19,23],[3,5,17,19,29],
      [3,5,17,19,31],[3,5,17,23],[3,5,19,23,29],[3,7,11,13],[3,7,11,17],[3,7,11,19],
      [3,7,13,17],[3,7,13,19,23]],
      ∃ (y : List ℕ) (p q : ℕ) (rs : List ℕ),
      n.primeFactorsList = (x++y)++p::q::rs ∧
      let m := (x++y).prod
      let D := 2*m-((x++y).map (·+1)).prod
      let w := (7*m+9)/10
      let t := rs.length+2
      4 ≤ t ∧ w+1 < p ∧ D%12 = 6 ∧ p*D < 2*m*t ∧ 7*D < 20*t ∧
      ¬ (q-p ≤ w+1 ∧ ∃ h : ℕ, 2*h ≤ m ∧ h ≤ w ∧ p ≤ w+1+h*(q-p) ∧
        m*p+2*p*h ≤ w*(1+p+q)+1 ∧ p*q+2*p*h ≤ w*(1+p+q)+m*p+1)) →
    (∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n+1)/2)

theorem main : H1 → H2 → OMA.R_mo_516513_R1.H2 := by
  intro outside stuck n sq ex odd ab prim
  by_cases len : 10 ≤ n.primeFactorsList.length
  · by_cases start : Start n.primeFactorsList
    · by_cases cut : Cut n.primeFactorsList
      · exact stuck n sq ex odd ab prim len cut.2
      have h := seeded (factorData sq odd ab prim) cut start
      rw [Nat.prod_primeFactorsList sq.ne_zero] at h
      exact h
    exact outside n sq ex odd ab prim len start
  exact atMostNine sq odd ab prim (by omega)

end OMA.R_mo_516513_R1_H2_R2
